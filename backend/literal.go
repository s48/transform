// Copyright 2024 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Binding literals to variables where needed for code generation.

package backend

import (
	"fmt"
	"slices"

	"github.com/s48/transform/cps"
)

// Add explicit calls to assign literals to variables for those
// primops that need their inputs in registers.

// For the lambdas of 'procs': the procedures and the jump lambdas in
// them.  A procedure inside one of them is one of 'procs' itself.
func MakeVarsForLiterals(procs []*cps.CallNodeT) {
	lambdas := []*cps.CallNodeT{}
	for _, proc := range procs {
		cps.Push(&lambdas, proc)
		findJumpLambdas(proc, &lambdas)
	}
	// Sort to get deterministic behavior.
	slices.SortFunc(lambdas, func(x, y *cps.CallNodeT) int { return x.Id - y.Id })
	for _, lambda := range lambdas {
		varsForLiterals(lambda, map[string]*cps.VariableT{})
	}
}

// Adds the jump lambdas in 'call' and the calls after it, other than
// those in procedures.
func findJumpLambdas(call *cps.CallNodeT, lambdas *[]*cps.CallNodeT) {
	for _, input := range call.Inputs {
		if cps.IsJumpLambdaNode(input) {
			lambda := input.(*cps.CallNodeT)
			cps.Push(lambdas, lambda)
			findJumpLambdas(lambda, lambdas)
		}
	}
	for _, next := range call.Next {
		findJumpLambdas(next, lambdas)
	}
}

// Do we need to worry about register types?  Yes.

func varsForLiterals(call *cps.CallNodeT, vars map[string]*cps.VariableT) {
	inputs, _ := call.Primop.RegisterUsage(call)
	addedValues := []string{}
	if inputs != nil {
		if len(inputs) != len(call.Inputs) {
			panic(fmt.Sprintf("Primop %s returned %d input registers but has %d inputs. %s",
				call.Primop.Name(), len(inputs), len(call.Inputs), call))
		}
		for i, input := range call.Inputs {
			if inputs[i] == nil || !cps.IsLiteralNode(input) {
				continue
			}
			literal := input.(*cps.LiteralNodeT)
			typeString := ""
			if literal.Type != nil {
				typeString = literal.Type.String()
			}
			value := literal.Value.ExactString() + "$" + typeString
			vart := vars[value]
			if vart != nil {
				cps.ReplaceInput(input, cps.MakeReferenceNode(vart))
				continue
			}
			vart = cps.MakeVariable("v", literal.Type, literal.Source())
			loadCall := cps.MakeCall(cps.LookupPrimop("loadReg"), []*cps.VariableT{vart}, cps.DetachInput(literal))
			loadCall.SetSource(call.Source())
			cps.InsertCallParent(call, loadCall)
			cps.AttachInput(call, i, cps.MakeReferenceNode(vart))
			vars[value] = vart
			addedValues = append(addedValues, value)
		}
	}
	for _, next := range call.Next {
		varsForLiterals(next, vars)
	}
	for _, value := range addedValues {
		delete(vars, value)
	}
}
