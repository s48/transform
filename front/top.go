// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Converting Go ASTs into CPS.

package front

import (
	"fmt"
	"go/ast"
	"go/build"
	"go/constant"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"

	"golang.org/x/tools/go/packages"

	. "github.com/s48/transform/cps"
	"github.com/s48/transform/simplify"
	. "github.com/s48/transform/util"
)

// 'builtinPackage' means a package whose functions are implemented
// as primops.

type FrontEndT struct {
	Packages        []*PackageT // each pkg appears before all its imports
	BuiltinPackages []*PackageT
	FileSet         *token.FileSet
	TypesInfo       *types.Info

	defaultImporter types.ImporterFrom
	buildContext    build.Context
	builtinPackages []string
	builtinDirs     SetT[string]
	packageMap      map[string]*PackageT
	// Packages that are loaded from other directories, by import path.
	substitutes map[string]string

	Bindings BindingsT
	// The variables of the entry point and of (init), or nil if there
	// are none.  Set by ConvertFuncs.
	packageFuncVars []*VariableT
	// The package variables of the package being compiled, in source
	// order (see PackageVarT).
	PackageVars []PackageVarT
	// The name of the entry point, or "" if the package is not a
	// program's main one (see SetEntryPoint).
	entryPointName string
	// The variables of the entry point and of (init), or nil if there
	// are none.  Set by ConvertFuncs.
	entryPoint *VariableT
	initProc   *VariableT
	// The variables bound to the 'init' functions of the package
	// being compiled, in source order.
	initFuncVars []*VariableT
	// The parts of a value of a type, which are the types of the CPS
	// values that represent it, in order, such as the data pointer, the
	// length and the capacity of a slice.  Most types have one part, the
	// type itself.  A local variable has a variable for each part, as do
	// a procedure's parameters and results and a primop's inputs and
	// outputs.
	parts func(types.Type) []types.Type
}

// 'parts' gives the parts of a value of a type (see FrontEndT.parts).
func MakeFrontEnd(
	builtinPackages []string,
	buildTags []string,
	parts func(types.Type) []types.Type,
) *FrontEndT {
	buildContext := build.Default
	buildContext.BuildTags = buildTags
	return &FrontEndT{
		parts:           parts,
		defaultImporter: importer.Default().(types.ImporterFrom),
		buildContext:    buildContext,
		builtinPackages: builtinPackages,
		builtinDirs:     NewSet[string](),
		packageMap:      map[string]*PackageT{},
		substitutes:     map[string]string{},
		FileSet:         token.NewFileSet(),
		Bindings:        BindingsT{},
		TypesInfo: &types.Info{
			Types:      map[ast.Expr]types.TypeAndValue{},
			Defs:       map[*ast.Ident]types.Object{},
			Uses:       map[*ast.Ident]types.Object{},
			Selections: map[*ast.SelectorExpr]*types.Selection{},
			Instances:  map[*ast.Ident]types.Instance{}}}
}

// This is our representation of a package, which contains both go/build
// and go/types packages.

type PackageT struct {
	PackagePath  string
	BuildPackage *build.Package
	AstFiles     []*ast.File
	TypesPackage *types.Package
	TypesChecker *types.Checker // in case someone wants to add more code
	// The package variables' initializers in the order they are done.
	// go/types puts them in Info.InitOrder, which each package's check
	// starts again.
	InitOrder []*types.Initializer
}

// Makes 'importPath' load the package in 'directory' instead, such as
// the compiler's own version of a standard package.  The substitute
// package keeps the import path, so its declarations are named as the
// original's are.  It must be called before any package is loaded.
func (frontEnd *FrontEndT) AddSubstituteDirectory(importPath, directory string) {
	absolute, err := filepath.Abs(directory)
	if err != nil {
		panic(fmt.Sprintf("bad substitute directory '%s': %s", directory, err))
	}
	frontEnd.substitutes[importPath] = absolute
}

// Load a package for compilation, along with whatever it imports.

func (frontEnd *FrontEndT) LoadPackage(sourceDir string) {
	buildPkg, err := frontEnd.buildContext.ImportDir(sourceDir, 0)
	if err != nil {
		panic(fmt.Sprintf("Error importing from directory '%s': %s", sourceDir, err))
	}
	if frontEnd.FindPackage(buildPkg.Name, buildPkg.Dir) != nil {
		return
	}
	packagePath := getPackagePath(sourceDir)
	for importPath, dir := range frontEnd.substitutes {
		if dir == buildPkg.Dir {
			packagePath = importPath
		}
	}
	frontEnd.addPackage(packagePath, buildPkg)
	frontEnd.loadImports(buildPkg)
	// addPackage puts each package after all of its imports.
	slices.Reverse(frontEnd.Packages)
}

func getPackagePath(directory string) string {
	mode := packages.NeedName
	// fmt.Printf("load package %s\n", directory)
	// "." is the package in 'directory'.  The directory itself would be
	// taken as an import path, which works only when it happens to be
	// one, as for a module named for its directory.
	packageConf := &packages.Config{Mode: mode, Dir: directory}
	pkgs, err := packages.Load(packageConf, ".")
	if err != nil {
		panic(err)
	}
	if 0 < packages.PrintErrors(pkgs) {
		panic("packages had errors")
	}
	return pkgs[0].PkgPath
}

func (frontEnd *FrontEndT) addPackage(pkgPath string, buildPkg *build.Package) {
	pkg := &PackageT{PackagePath: pkgPath, BuildPackage: buildPkg}
	// fmt.Printf("Adding package %s from %s\n", buildPkg.Name, buildPkg.Dir)
	frontEnd.packageMap[buildPkg.Name+"#"+buildPkg.Dir] = pkg
	if slices.Contains(frontEnd.builtinPackages, pkgPath) {
		frontEnd.BuiltinPackages = append(frontEnd.BuiltinPackages, pkg)
		frontEnd.builtinDirs.Add(buildPkg.Dir)
	} else {
		// The imports are added first, so that the package comes after
		// all of them.
		frontEnd.loadImports(buildPkg)
		frontEnd.Packages = append(frontEnd.Packages, pkg)
	}
}

func (frontEnd *FrontEndT) loadImports(buildPkg *build.Package) {
	for _, imported := range buildPkg.Imports {
		sourceDir, pkg := frontEnd.findImportPackage(imported, buildPkg.Dir)
		if pkg == nil {
			importedPkg, err := frontEnd.buildContext.ImportDir(sourceDir, 0)
			if err != nil {
				panic(fmt.Sprintf("Could not import package from '%s'", sourceDir))
			}
			frontEnd.addPackage(imported, importedPkg)
		}
	}
}

func (frontEnd *FrontEndT) FindPackage(
	packagePath string,
	sourceDir string,
) *PackageT {
	return frontEnd.packageMap[packagePath+"#"+sourceDir]
}

// Returns the source directory for the package and the package
// itself, if we have it.

func (frontEnd *FrontEndT) findImportPackage(
	packagePath string,
	importDir string,
) (string, *PackageT) {
	name := path.Base(packagePath)
	substitute, isSubstitute := frontEnd.substitutes[packagePath]
	if isSubstitute {
		return substitute, frontEnd.packageMap[name+"#"+substitute]
	}
	importDir, _ = filepath.Abs(importDir)
	context := build.Default
	context.Dir = importDir
	dirPkg, err := context.Import(packagePath, importDir, build.FindOnly)
	if err != nil {
		panic(fmt.Sprintf("Could not find package '%s' imported from '%s'",
			packagePath, importDir))
	}
	return dirPkg.Dir, frontEnd.packageMap[name+"#"+dirPkg.Dir]
}

//----------------------------------------------------------------
// These methods make this a types.Importer (old style) and a
// types.ImporterFrom (new style)

// They're supposed to call 'ImportFrom' instead.
func (frontEnd *FrontEndT) Import(path string) (*types.Package, error) {
	panic("Someone called FrontEndT's 'import' method")
}

// Returns the package for 'path' imported by a file in 'dir'.
// 'mode' is reserved for future use.
func (frontEnd *FrontEndT) ImportFrom(path string,
	importDir string,
	mode types.ImportMode) (*types.Package, error) {

	_, pkg := frontEnd.findImportPackage(path, importDir)
	if pkg != nil {
		return pkg.TypesPackage, nil
	} else if frontEnd.builtinDirs.Contains(importDir) {
		return frontEnd.defaultImporter.ImportFrom(path, importDir, mode)
	}
	panic(fmt.Sprintf("No package loaded for '%s' imported from '%s'", path,
		importDir))
}

//----------------------------------------------------------------

func (frontEnd *FrontEndT) ParseAndTypeCheck() {
	frontEnd.readFiles(frontEnd.BuiltinPackages)
	frontEnd.readFiles(frontEnd.Packages)
	conf := &types.Config{Importer: frontEnd}
	for _, pkg := range frontEnd.BuiltinPackages {
		frontEnd.typeCheckPackage(pkg, conf)
	}
	for _, pkg := range frontEnd.Packages {
		frontEnd.typeCheckPackage(pkg, conf)
	}
}

func (frontEnd *FrontEndT) readFiles(pkgs []*PackageT) {
	for _, pkg := range pkgs {
		for _, file := range pkg.BuildPackage.GoFiles {
			file = pkg.BuildPackage.Dir + "/" + file
			contents, err := os.ReadFile(file)
			if err != nil {
				if os.IsNotExist(err) {
					panic(fmt.Sprintf("%s: File not found.\n", file))
				} else {
					panic(fmt.Sprintf("Error reading file '%s': %v", file, err))
				}
			}
			// fmt.Printf("Read file '%s'.\n", file)
			astFile := frontEnd.ParseFile(file, contents)
			pkg.AstFiles = append(pkg.AstFiles, astFile)
		}
	}
}

func (frontEnd *FrontEndT) ParseFile(filename string, contents []byte) *ast.File {
	// As recommended in the docs, we skip the old, pre-Generic type checking.
	parseOpts := parser.SkipObjectResolution | parser.ParseComments
	TheFileSet = frontEnd.FileSet
	astFile, err := parser.ParseFile(frontEnd.FileSet, filename, contents, parseOpts)
	if err != nil {
		panic(err)
	}
	return astFile
}

func (frontEnd *FrontEndT) typeCheckPackage(pkg *PackageT, conf *types.Config) {
	if pkg.TypesPackage != nil {
		return
	}
	// Imports must be checked first.
	for _, imported := range pkg.BuildPackage.Imports {
		_, pkg := frontEnd.findImportPackage(imported, pkg.BuildPackage.Dir)
		if pkg != nil {
			frontEnd.typeCheckPackage(pkg, conf)
		}
	}
	typesPackage, err :=
		conf.Check(pkg.PackagePath, frontEnd.FileSet, pkg.AstFiles,
			frontEnd.TypesInfo)
	if err != nil {
		panic(err)
	}
	pkg.TypesPackage = typesPackage
	pkg.InitOrder = slices.Clone(frontEnd.TypesInfo.InitOrder)
	// So any added code can be type checked.
	pkg.TypesChecker =
		types.NewChecker(conf, frontEnd.FileSet, typesPackage, frontEnd.TypesInfo)
}

// ----------------------------------------------------------------

func (frontEnd *FrontEndT) ProcessDecls() {
	for i, pkg := range frontEnd.Packages {
		for _, astFile := range pkg.AstFiles {
			for _, decl := range astFile.Decls {
				frontEnd.processPackageDecl(decl, i != 0)
			}
		}
	}
}

// 'isImported' is true if 'rawDecl' is in one of the imports of the
// package being compiled and false if it is in that package itself.
func (frontEnd *FrontEndT) processPackageDecl(rawDecl ast.Decl, isImported bool) {
	switch decl := rawDecl.(type) {
	case *ast.GenDecl:
		switch decl.Tok {
		case token.VAR:
			frontEnd.processVarDecl(decl, isImported)
		case token.IMPORT, token.CONST, token.TYPE:
			// IMPORT, CONST, and TYPE are handled by Go.
		default:
			panic(fmt.Sprintf("have unhandled ast.GenDecl '%v'", decl.Tok))
		}
	case *ast.FuncDecl:
		frontEnd.checkErrorMethod(decl)
		vart := frontEnd.bindPackageIdent(decl.Name)
		if isImported {
			break
		}
		PackageBinding(vart).Decl = decl
		// A package can have several 'init' functions.  They are
		// numbered in the order they are declared, as Go's linker does.
		if decl.Recv == nil && decl.Name.Name == "init" {
			PackageBinding(vart).Name = fmt.Sprintf("init.%d",
				len(frontEnd.initFuncVars))
			frontEnd.initFuncVars = append(frontEnd.initFuncVars, vart)
		}
		frontEnd.packageFuncVars = append(frontEnd.packageFuncVars, vart)
	default:
		panic(fmt.Sprintf("unrecognized top-level declaration %v", decl))
	}
}

// Adds 'vart', a package variable of the package being compiled whose
// initializer is 'value', or nil for none or a shared one, to the
// package variables.  Declarations are processed in source order.

func (frontEnd *FrontEndT) processVarDecl(decl *ast.GenDecl, isImported bool) {
	for _, rawSpec := range decl.Specs {
		spec := rawSpec.(*ast.ValueSpec)
		for i, name := range spec.Names {
			vart := frontEnd.bindPackageIdent(name)
			if isImported {
				continue
			}
			// Several variables can share one initializer, a call.
			var value ast.Expr
			if len(spec.Values) == len(spec.Names) {
				value = spec.Values[i]
			}
			packageVar := PackageVarT{Var: vart}
			if value != nil {
				typeAndValue := frontEnd.TypesInfo.Types[value]
				if typeAndValue.Value != nil {
					packageVar.Value = typeAndValue.Value
				} else {
					elements, isStatic := frontEnd.staticLiteral(value)
					if isStatic {
						packageVar.Elements = elements
					}
				}
			}
			frontEnd.PackageVars = append(frontEnd.PackageVars, packageVar)
		}
	}
}

// A package variable is a static location.  packageAddress(x) is the
// address of the package variable 'x', and reads and writes go through
// it with pointerRef and pointerSet, as for any other pointer.  An
// aggregate's address is its value, as for local aggregates (see
// PointerLhsT).  The variable 'x' itself has the variable's Go type, and
// is only an input to packageAddress.
//
// A variable whose initializer is a constant, or nil, or a composite
// literal of integer constants (see staticLiteral), or that has none,
// starts with that value in its static location.  The others are
// initialized by the package initialization procedure, '(init)', in the
// order that go/types gives, which then calls the package's 'init'
// functions.
//
// A package variable and the value it starts with: a constant, or the
// constants in a composite literal, or neither for zero.

type PackageVarT struct {
	Var      *VariableT
	Value    constant.Value
	Elements []LiteralElementT
}

// A constant in a composite literal and where it goes: the index of its
// element or field in the literal, then in that, and so on, as for
// makeLiteral.  The back end lays out the bytes.
type LiteralElementT struct {
	Path  []int
	Value constant.Value
}

func (frontEnd *FrontEndT) bindPackageIdent(ident *ast.Ident) *VariableT {
	obj := frontEnd.TypesInfo.ObjectOf(ident)
	if obj == nil {
		panic("no type object for identifier '" + ident.Name + "'")
	}
	vart := MakeVariable(ident.Name, obj.Type(), ident.Pos())
	name := objectName(obj)
	vart.Flags[PackageFlag] = &PackageBindingT{
		Path:   obj.Pkg().Path(),
		Name:   name,
		Kind:   packageKind(obj),
		Object: obj,
	}
	frontEnd.Bindings[obj] = vart
	return vart
}

// What the package-level 'obj' is.  The back end gives methods an entry
// point for method values, and does not give them closures.  This is
// known for methods in other packages, which are not converted.
func packageKind(obj types.Object) PackageKindT {
	switch obj := obj.(type) {
	case *types.Var:
		return PackageVariable
	case *types.Func:
		if obj.Signature().Recv() != nil {
			return PackageMethod
		}
		return PackageFunction
	}
	panic(fmt.Sprintf("package-level %s is not a variable or a function", obj))
}

// The name of 'obj' within its package: its own name or, for a method,
// 'T.name', where T is the receiver's named type.
func objectName(obj types.Object) string {
	function, isFunction := obj.(*types.Func)
	if !isFunction || function.Signature().Recv() == nil {
		return obj.Name()
	}
	recvType := function.Signature().Recv().Type()
	pointer, isPointer := recvType.(*types.Pointer)
	if isPointer {
		recvType = pointer.Elem()
	}
	return recvType.(*types.Named).Obj().Name() + "." + obj.Name()
}

// The package being compiled, the one loaded first.  The procedures and
// variables of the packages that it imports are referred to, but they
// are compiled separately.
func (frontEnd *FrontEndT) CompiledPackage() *PackageT {
	return frontEnd.Packages[0]
}

// The compiled package's height in the import graph: 0 if it imports no
// other compiled packages, and otherwise one more than the greatest
// height of those it imports.  Every package is initialized after the
// packages that it imports, as they have lower heights.  Each
// compilation finds the same heights, as it has the same packages.
func (frontEnd *FrontEndT) ImportHeight() int {
	compiled := NewSet[string]() // the packages that are compiled, not built in
	for _, pkg := range frontEnd.Packages {
		compiled.Add(pkg.TypesPackage.Path())
	}
	heights := map[*types.Package]int{}
	var height func(pkg *types.Package) int
	height = func(pkg *types.Package) int {
		result, found := heights[pkg]
		if found {
			return result
		}
		for _, imported := range pkg.Imports() {
			if compiled.Contains(imported.Path()) {
				result = max(result, height(imported)+1)
			}
		}
		heights[pkg] = result
		return result
	}
	return height(frontEnd.CompiledPackage().TypesPackage)
}

// ----------------------------------------------------------------

// Makes the package being compiled a program's main one, whose entry
// point is the function 'name'.  ConvertFuncs then converts only the
// procedures that the entry point and (init) need.  Otherwise it
// converts all of the package's functions, which other packages may
// call.
func (frontEnd *FrontEndT) SetEntryPoint(name string) {
	frontEnd.entryPointName = name
}

// The variable of the entry point, or nil if there is none.  Set by
// ConvertFuncs.
func (frontEnd *FrontEndT) EntryPoint() *VariableT {
	return frontEnd.entryPoint
}

// The variable of (init), or nil if there is nothing for it to do.  Set
// by ConvertFuncs.
func (frontEnd *FrontEndT) InitProc() *VariableT {
	return frontEnd.initProc
}

// Converts the entry point, or, if there is none, all of the package's
// functions, and its (init), and anything else in the package that they
// refer to.  The entry point comes first.  Also returns the variables of
// the forwarders for method expressions used as values, in order of
// name, whose code the back end makes (see ForwarderT).
func (frontEnd *FrontEndT) ConvertFuncs(
	debug bool,
) ([]PackageProcT, []*VariableT) {
	env := MakeEnv(frontEnd)
	procs := []PackageProcT{}
	converted := NewSet[*VariableT]()
	addFunc := func(vart *VariableT, val *CallNodeT) {
		if debug {
			fmt.Printf("%s CPS ================", vart)
			PpCps(val)
		}
		converted.Add(vart)
		Push(&procs, PackageProcT{Var: vart, Val: val})
	}
	convertFunc := func(vart *VariableT) {
		binding := PackageBinding(vart)
		if converted.Contains(vart) || binding == nil || binding.Decl == nil {
			return
		}
		addFunc(vart, frontEnd.convertFunc(binding.Decl, env))
	}
	entryName := frontEnd.entryPointName
	for _, root := range frontEnd.packageFuncVars {
		if entryName == "" {
			convertFunc(root)
		} else if root.Name == entryName && !IsMethod(root) {
			convertFunc(root)
			frontEnd.entryPoint = root
			break
		}
	}
	if entryName != "" && len(procs) == 0 {
		panic(fmt.Sprintf("entry point '%s' not found", entryName))
	}
	initProc, initVal := frontEnd.makeInitProc(env)
	if initProc != nil {
		frontEnd.initProc = initProc
		addFunc(initProc, initVal)
	}
	// Keep adding functions as they are referenced.
	for 0 < len(env.newPackageVars) {
		new := env.newPackageVars
		env.newPackageVars = nil
		for _, vart := range new {
			convertFunc(vart)
		}
	}
	forwarders := []*VariableT{}
	for _, name := range slices.Sorted(maps.Keys(env.forwarders)) {
		Push(&forwarders, env.forwarders[name])
	}
	return procs, forwarders
}

// Convert a FuncDecl into CPS.
func (frontEnd *FrontEndT) convertFunc(
	funcDecl *ast.FuncDecl,
	env *envT,
) *CallNodeT {
	funcType := frontEnd.TypesInfo.Defs[funcDecl.Name].Type()
	name := funcDecl.Name.Name
	if funcDecl.Recv != nil {
		// T.m, so that methods of different types have different names.
		recvType := funcType.(*types.Signature).Recv().Type()
		pointer, isPointer := recvType.(*types.Pointer)
		if isPointer {
			recvType = pointer.Elem()
		}
		name = recvType.(*types.Named).Obj().Name() + "." + name
	}
	env.findNilTypes(funcDecl)
	env.findAddressTaken(funcDecl)
	val := CpsFunc(name, funcDecl.Recv, funcDecl.Type, funcDecl.Body, funcType, env)
	SetLambdaScopes(val)
	CheckNode(val)
	return val
}

func SimplifyTopLevel(lambda *CallNodeT) {
	CheckNode(lambda)
	TopLambda = lambda
	simplify.SimplifyNext(lambda)
	CheckNode(lambda)

	// Put cell variables in SSA form.
	simplify.SimplifyCells(lambda)
	CheckNode(lambda)

	// Clean up - this may not be necessary here.
	simplify.SimplifyNext(lambda)
	CheckNode(lambda)

	// Simplifications that depend on what is known from the code above.
	simplify.SimplifyWithContext(lambda)
	CheckNode(lambda)

	// Removing any unused inputs to jump lambdas.
	simplify.RemoveUnusedInputs(lambda)
	CheckNode(lambda)

	// Removing copies of newly made aggregates.
	simplify.RemoveFreshCopies(lambda)
	CheckNode(lambda)

	/*
		blocks := FindBasicBlocks[*BlockT](lambda, MakeBlock)
		for _, block := range blocks {
			fmt.Printf("%s_%d:", block.Start.Name, block.Start.Id)
			for _, prev := range block.Previous {
				fmt.Printf(" %s_%d", prev.Start.Name, prev.Start.Id)
			}
			fmt.Printf("\n")
		}
	*/
}

// Convert a token position to a file and line number
func source(pos token.Pos) string {
	return TheFileSet.Position(pos).String()
}

// Handy debugging utility.

func printAst(tag string, node any) {
	fmt.Printf("%s\n", tag)
	ast.Fprint(os.Stdout, nil, node, nil)
}
