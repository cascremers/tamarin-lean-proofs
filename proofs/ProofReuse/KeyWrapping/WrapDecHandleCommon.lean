import Distribution.Shared.SharedProofCommands

namespace HandleChecks
open Lean Elab Command

/-- This export locks a handle rather than the whole store. The handle
    equality obtained from the unique initial insertion now identifies the
    lock's object. The initial states also put the lock token first. -/
elab "#handle_store" : command => do
  let [start,rest] := (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecInvariant.lean").splitOn "def initLive" | throwError "expected initial states"
  let [_,checks] := rest.splitOn "theorem initCheck" | throwError "expected linear checks"
  let [budget,rest] := checks.splitOn "def paths" | throwError "expected lock paths"
  let [_,walk] := rest.splitOn "def lockSource" | throwError "expected path check"
  let fields := "
def initLive : Fields := [(state 12,2),(state 13,2)]
def initOut : Fields := [(state 14,2)]
def lockLive : Fields := [19,20,22,24,32,33,35,37].map (fun n => (state n,0))
def lockOut : Fields := [(state 25,0),(state 38,0)]
"
  let paths := "
def paths : Fields :=
  [11,12,13,14,15,25,26,38,44,45,47,49,51,52,59,60,62,64,65,71,72,74,76,78,80,81,89,90,92,94,96,97,98,99].map
    (fun n => (state n,0)) ++ [(\"Unlock\",0)]

"
  SharedProofCommands.check "handle paths" (start ++ fields ++ "theorem initCheck" ++ budget ++ paths ++ "def lockSource" ++ walk)
  let store := (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecStore.lean").replace "def device (_ : V) : V := .pub \"device\"" "def device (h : V) : V := h"
  SharedProofCommands.check "handle lock exclusion" (store.replace "cls (device H').term := rfl" "cls (device H').term := hh")
  let alg := ((include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecAlgebra.lean").replace "state 11" "state 12").replace "state 28" "state 32"
  let laws := (alg.replace "E[6]] at he" "E[6],E[7],E[8]] at he").replace "|rfl <;> first | rfl | apply roundtrip" "|rfl|rfl|rfl <;> first | rfl | apply roundtrip"
  SharedProofCommands.check "handle algebra" laws
  SharedProofCommands.check "handle store" (((include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecFlow.lean").replace "state 17" "state 19").replace "state 28" "state 32")

end HandleChecks

namespace HandleChecks
open Lean Elab Command

/-- Recheck a preservation proof after renumbering the transition and
    renaming its handle and lock variables in the per-handle translation. -/
elab "#handle_step " source:num " as " target:num : command => do
  let src := toString source.getNat
  let dst := toString target.getNat
  let [_,tail] := (include_str "../../Distribution/examples/sapic/manual_proofs/encWrapDecUnwrap/Shared/WrapDecSteps.lean").splitOn ("theorem step" ++ src ++ " ") | throwError "expected source step"
  let body := ((tail.splitOn "\n\n").headD "").replace ("(R " ++ src ++ ")") ("(R " ++ dst ++ ")")
  let body := if source.getNat < 100 then body.replace "\"h" "\"L_h" else body
  let body := if source.getNat == 17 then body.replace "\"lock7\"" "\"lock8\""
    else if source.getNat == 28 then body.replace "\"lock6\"" "\"lock7\"" else body
  SharedProofCommands.check ("handle step " ++ dst) ("theorem step" ++ dst ++ " " ++ body)

end HandleChecks
