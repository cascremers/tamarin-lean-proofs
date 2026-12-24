import ProofReuse.POIDC.PrivateEncryption
import TamarinDyLean.ProtocolProofs.FiringFresh
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace PrivateLoginProofCommands
open Lean Elab Command

/-- The printed theory lists its public functions alphabetically. Check the
corresponding deduction cases in that order. -/
private def deductionRules (printed encrypted : Bool) (source : String) : CommandElabM String := do
  let [head,remaining] := source.splitOn "  · -- App_h\n" | throwError "expected hash rule"
  let [cases,tail] := remaining.splitOn "\nopen Execution in" | throwError "expected induction"
  let [hash,sign,mangle] := cases.splitOn "  · -- " | throwError "expected three deduction cases"
  let proofs := [("App_h","  · -- App_h\n" ++ hash),("App_sign_u","  · -- " ++ sign),("App_mangle","  · -- " ++ mangle)]
    ++ (if encrypted then PrivateLoginEncryption.encryptionRules else [])
  let ordered := if printed then proofs.mergeSort (fun a b => a.1 ≤ b.1) else proofs
  return head ++ String.join (ordered.map Prod.snd) ++ "\nopen Execution in" ++ tail

/-- Elaborate the authentication proof against the selected source or printed theory. -/
def check (printed thesis : Bool) (mode : PrivateLoginEncryption.Mode := .hash) : CommandElabM Unit := do
  let encrypted := mode != .hash
  let checkHere := fun name (source : String) => SharedProofCommands.check name (if thesis then
    source.replace "POIDC.Login" (mode.theory ++ ".Login") |>.replace "namespace POIDC\n" ("namespace " ++ mode.theory ++ "\n")
      |>.replace "end POIDC\n" ("end " ++ mode.theory ++ "\n") |>.replace "\"rp_nonce\"" "\"nonce\""
      |>.replace "\"user_nonce\"" "\"rnd\"" |>.replace "Intent_Consent_and_Correct_Browser" "User_Authentication"
    else source)
  let sessions := include_str "../../Distribution/Shared/POIDC/PrivateLogin/Sessions.lean"
  let sessions := if encrypted then PrivateLoginEncryption.sessions sessions else sessions
  let count := (if printed then 8 else 6) + (if encrypted then 1 else 0)
  let eqs := (List.range count).map fun i => s!"E[{i}]"
  let sessions := sessions.replace "E[0],E[1],E[2],E[3],E[4],E[5]" (String.intercalate "," eqs)
    |>.replace "rcases he with rfl | rfl | rfl | rfl | rfl | rfl" ("rcases he with " ++ String.intercalate " | " (List.replicate count "rfl"))
  checkHere "session origins" sessions
  let signatures := include_str "../../Distribution/Shared/POIDC/PrivateLogin/Signatures.lean"
  checkHere "signatures and registration" (if encrypted then PrivateLoginEncryption.signatures mode signatures else signatures)
  let verify := include_str "../../Distribution/Shared/POIDC/PrivateLogin/Verification.lean"
  checkHere "signature verification" (if encrypted then PrivateLoginEncryption.verification mode verify else verify)
  checkHere "browser consent" (include_str "../../Distribution/Shared/POIDC/PrivateLogin/Evidence.lean")
  let invariant := include_str "../../Distribution/Shared/POIDC/PrivateLogin/Invariant.lean"
  let invariant ← if encrypted then PrivateLoginEncryption.invariant mode invariant else pure invariant
  checkHere "rule preservation" (← deductionRules printed encrypted invariant)
  let proof := (include_str "../../Distribution/examples/asiaccs20_POIDC/POIDC/Proofs.lean").replace "Intent_Consent_and_Correct_Browser_proof" "privateLogin"
  let proof := if encrypted then PrivateLoginEncryption.conclusion mode proof else proof
  let proof := if printed then proof.replace "⟨⟨seen,noIdp,noRp⟩,noRegister⟩" "⟨⟨⟨seen,noIdp⟩,noRp⟩,noRegister⟩"
    |>.replace "⟨consent,start,account,?_,br,session,lt,earlier⟩" "⟨⟨⟨⟨⟨⟨⟨consent,start⟩,account⟩,?_⟩,br⟩,session⟩,lt⟩,earlier⟩"
    else proof
  checkHere "authentication" proof

end PrivateLoginProofCommands
