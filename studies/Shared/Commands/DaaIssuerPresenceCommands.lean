import Distribution.Shared.SharedProofCommands

namespace DaaIssuerPresenceCommands
open Lean Elab Command

private def proof := include_str "../../Distribution/examples/asiaccs20_eccDAA/CERTIFY/TPM_DAA_JoinCertify_with_fix_noBSN/DaaCertifyNoBsnIssuerPresence.lean"
private def conclusion := include_str "../../Distribution/examples/asiaccs20_eccDAA/CERTIFY/TPM_DAA_JoinCertify_with_fix_noBSN/DaaCertifyNoBsnIssuerParticipationProofs.lean"
private def normal := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyNoBsnNormal.lean"
private def identity := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyNoBsnIdentity.lean"
private def verification := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyNoBsnVerification.lean"

private def between (src start stop : String) : CommandElabM String := do
  let [_, tail] := src.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  return start ++ body

private def check := SharedProofCommands.check "ECC-DAA issuer participation"

private def entries (n len : Nat) (head : String) : String :=
  String.intercalate ", " ((List.range' n len).map fun i => s!"{head}[{i}]")

private def casesText (n : Nat) : String :=
  String.intercalate " | " (List.replicate n "rfl")

/-- Interpret the source equations. Each left-hand side has a distinct root.
The variable check ensures the resulting value is independent of the matcher. -/
def algebra (roots : List String) : CommandElabM Unit := do
  check (← between normal "abbrev E :=" "noncomputable def reduce")
  let branches := roots.zipIdx.map fun (name,i) =>
    s!"  | {repr name} => rewriteRoot E[{i}] (.app f xs)"
  check ("noncomputable def reduce (f : FunctionSymbolName) (xs : List M) : M :=\n  match f.text with\n" ++
    String.intercalate "\n" branches ++ "\n  | _ => .app f xs")
  check (← between normal "noncomputable def model" "theorem determines0")
  check "private theorem scopedMatch (e : Equation) (scope : e.rhs.vars.all (fun v => e.lhs.vars.contains v) = true) : Determined e := by
    intro α β h
    apply EquationTerm.inst_congr
    intro n hn
    exact EquationTerm.inst_eq_vars e.lhs h n (List.contains_iff_mem.mp (List.all_eq_true.mp scope n hn))"
  let branches := roots.zipIdx.map fun (_,i) =>
    s!"  · exact matched E[{i}] (scopedMatch _ (by decide +kernel)) (fun n => norm (σ n))"
  check ("theorem respects : model.Respects E := by\n  intro e he σ\n  change e ∈ [" ++
    entries 0 roots.length "E" ++ "] at he\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at he\n  rcases he with " ++
    casesText roots.length ++ "\n" ++ String.intercalate "\n" branches)
  check (← between normal "noncomputable abbrev view" "end TPM")
  check (← between identity "abbrev V " "structure Context")
  check (← between identity "theorem clean " "theorem sameNonce")
  check (← between verification "theorem ok2 " "theorem ok6 ")

/-- The join prefix is common to these variants. Recheck it with the local
credential equation and include the states used for randomized credentials. -/
def join (credentialEquation : Nat) : CommandElabM Unit := do
  let body ← between proof "/-- An execution" "private theorem later"
  check (body.replace "E[9]" s!"E[{credentialEquation}]" |>.replace
    "| \"Host_State_08\" |" "| \"Host_State_RNDCreds\" | \"Host_Join_Complete\" | \"Host_Random_Credentials\" | \"Host_BaseName\" | \"Host_State_08\" |")

/-- Enumerate each protocol and deduction rule, including the variant's
signature operations, and prove that every firing preserves the invariant. -/
def finish (protocolSize total : Nat) (equationOrder : List Nat) : CommandElabM Unit := do
  let later ← between proof "private theorem later" "private theorem operations"
  let old := "[R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]]"
  let new := "[" ++ entries 29 (protocolSize - 29) "R" ++ "]"
  let later := later.replace old new |>.replace (casesText 10) (casesText (protocolSize - 29))
  let [later,_] := later.splitOn "\n    | exact freshAllowed" | throwError "expected final certificate cases"
  check later
  let ops ← between proof "private theorem operations" "private theorem functions"
  check (ops.replace (entries 39 12 "R") (entries protocolSize 12 "R"))
  let funcs ← between proof "private theorem functions" "  · change Allowed H (rewriteRoot E[4]"
  let fsz := total - (protocolSize + 12)
  let funcs := funcs.replace (entries 51 48 "R") (entries (protocolSize + 12) fsz "R") |>.replace
    (casesText 49) (casesText (fsz + 1))
  let reductions := equationOrder.map fun i =>
    s!"  · change Allowed H (rewriteRoot E[{i}] _)\n    unfold rewriteRoot\n    split <;> exact True.intro"
  check (funcs ++ "\n" ++ String.intercalate "\n" reductions)
  let endProof ← between proof "theorem preserves" "end TPM"
  check (endProof.replace old new |>.replace (entries 39 12 "R") (entries protocolSize 12 "R")
    |>.replace (entries 51 48 "R") (entries (protocolSize + 12) fsz "R"))

def conclude : CommandElabM Unit := do
  let decl ← between conclusion "theorem oracle_auth_aliveness_host_proof" "end TPM"
  check (decl.replace "theorem oracle_auth_aliveness_host_proof : oracle_auth_aliveness_host" "theorem participation : (oracle_auth_aliveness_host)")

end DaaIssuerPresenceCommands
