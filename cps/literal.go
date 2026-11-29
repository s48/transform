// Copyright 2024 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Binding literals to variables where needed for code generation.

package cps

import (
	"fmt"
	"slices"
)

// Add explicit calls to assign literals to variables for those
// primops that need their inputs in registers.

// For the lambdas of 'procs': the procedures and the jump lambdas in
// them.  A procedure inside one of them is one of 'procs' itself.
func makeVarsForLiterals(procs []*CallNodeT) {
	lambdas := []*CallNodeT{}
	for _, proc := range procs {
		Push(&lambdas, proc)
		findJumpLambdas(proc, &lambdas)
	}
	// Sort to get deterministic behavior.
	slices.SortFunc(lambdas, func(x, y *CallNodeT) int { return x.Id - y.Id })
	for _, lambda := range lambdas {
		varsForLiterals(lambda, map[string]*VariableT{})
	}
}

// Adds the jump lambdas in 'call' and the calls after it, other than
// those in procedures.
func findJumpLambdas(call *CallNodeT, lambdas *[]*CallNodeT) {
	for _, input := range call.Inputs {
		if IsJumpLambdaNode(input) {
			lambda := input.(*CallNodeT)
			Push(lambdas, lambda)
			findJumpLambdas(lambda, lambdas)
		}
	}
	for _, next := range call.Next {
		findJumpLambdas(next, lambdas)
	}
}

// Do we need to worry about register types?  Yes.

func varsForLiterals(call *CallNodeT, vars map[string]*VariableT) {
	inputs, _ := call.Primop.RegisterUsage(call)
	addedValues := []string{}
	if inputs != nil {
		if len(inputs) != len(call.Inputs) {
			panic(fmt.Sprintf("Primop %s returned %d input registers but has %d inputs. %s",
				call.Primop.Name(), len(inputs), len(call.Inputs), call))
		}
		for i, input := range call.Inputs {
			if inputs[i] == nil || !IsLiteralNode(input) {
				continue
			}
			literal := input.(*LiteralNodeT)
			typeString := ""
			if literal.Type != nil {
				typeString = literal.Type.String()
			}
			value := literal.Value.ExactString() + "$" + typeString
			vart := vars[value]
			if vart != nil {
				ReplaceInput(input, MakeReferenceNode(vart))
				continue
			}
			vart = MakeVariable("v", literal.Type, literal.source)
			loadCall := MakeCall(LookupPrimop("loadReg"), []*VariableT{vart}, DetachInput(literal))
			loadCall.SetSource(call.Source())
			InsertCallParent(call, loadCall)
			AttachInput(call, i, MakeReferenceNode(vart))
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
