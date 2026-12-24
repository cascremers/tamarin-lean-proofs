import ProofReuse.Commands
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace CodeFlowProofCommands
open Lean Elab Command

/-- The printed export repeats the pairing equations and rearranges the public
functions. Elaborate every affected equation and deduction rule in its own theory. -/
private def printedEquations (source : String) : String := Id.run do
  let mut s := source.replace "E[5]] at he" "E[5],E[6],E[7]] at he"
  s := s.replace "rcases he with rfl | rfl" "rcases he with rfl | rfl | rfl | rfl"
  for (original,printed) in [(2,6),(3,2),(4,3),(5,4)] do
    s := s.replace s!"(n := {original})" s!"(n := index_{printed})"
  return s.replace "index_" ""

private def printedRules (source : String) : CommandElabM String := do
  let [head,functions] := source.splitOn "  · -- App_sign_u" | throwError "expected the signature rule"
  let [body,tail] := functions.splitOn "  · -- Fresh\n" | throwError "expected the fresh rule"
  let cases := ("  · -- App_sign_u" ++ body).splitOn "  · -- " |>.drop 1
  let mut s := head
  for name in ["App_false","App_mangle","App_pk","App_sign_u","App_true"] do
    let some proof := cases.find? (·.startsWith (name ++ "\n")) | throwError "missing case {name}"
    s := s ++ "  · -- " ++ proof
  return s ++ "  · -- Fresh\n" ++ tail

private def printedFormula (source : String) : String :=
  source.replace "⟨⟨seen,noIdp,noRp⟩,noRegister⟩" "⟨⟨⟨seen,noIdp⟩,noRp⟩,noRegister⟩"
    |>.replace "⟨consent,start,account,gotCode,browser,linked,lt,finishAfter,earlier⟩"
      "⟨⟨⟨⟨⟨⟨⟨⟨consent,start⟩,account⟩,gotCode⟩,browser⟩,linked⟩,lt⟩,finishAfter⟩,earlier⟩"

def check (printed thesis : Bool) (clientSecret := false) : CommandElabM Unit := do
  let sessions := include_str "../../Distribution/Shared/POIDC/CodeFlow/Sessions.lean"
  let messages := include_str "../../Distribution/Shared/POIDC/CodeFlow/Messages.lean"
  let invariant := include_str "../../Distribution/Shared/POIDC/CodeFlow/Invariant.lean"
  let conclusion := include_str "../../Distribution/examples/asiaccs20_POIDC/OIDC_CodeFlow_no_ClientSecret/Proofs.lean"
  let inModel := fun (source : String) => if clientSecret then
    source.replace "OIDC_CodeFlow_no_ClientSecret" "OIDC_CodeFlow_with_ClientSecret" else source
  let checkHere := fun name source => SharedProofCommands.check name (inModel source)
  checkHere "code-flow sessions" (if printed then printedEquations sessions else sessions)
  checkHere "code-flow messages" messages
  checkHere "code-flow invariant" (← if printed then printedRules invariant else pure invariant)
  let result := conclusion.replace "Intent_Consent_and_Correct_Browser_proof" "authorizationCodeLogin"
  let result := if thesis then result.replace "Intent_Consent_and_Correct_Browser" "User_Authentication" else result
  checkHere "code-flow authentication" (if printed then printedFormula result else result)

end CodeFlowProofCommands
