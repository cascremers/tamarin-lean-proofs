import ProofReuse.POIDC.PairwiseEncryption
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace PairwiseLoginProofCommands
open Lean Elab Command

/-- ASIACCS omits the explicit re-signing rule. Its other protocol and deduction
rules use the same order as the thesis model, shifted by one. -/
private def asiaRules (s : String) : String := Id.run do
  let mut s := s.replace "change r ∈ [R[0], R[1]," "change r ∈ [R[1],"
  for i in [1:44] do
    s := s.replace s!"R[{i}]" s!"R[{i-1}]"
  return s

private def equations (s : String) (encrypted : Bool) : String := Id.run do
  let mut s := s.replace (if encrypted then "E[7]] at he" else "E[6]] at he") (if encrypted then "E[7],E[8],E[9]] at he" else "E[6],E[7],E[8]] at he")
    |>.replace "rcases he with rfl | rfl" "rcases he with rfl | rfl | rfl | rfl"
  let order := [(2,6),(3,2),(4,3),(5,4)] ++ (if encrypted then [(6,7),(7,9)] else [(6,8)])
  for (original,printed) in order do
    s := s.replace s!"(n := {original})" s!"(n := index_{printed})"
  return s.replace "index_" ""

private def ruleOrder (s : String) (printed asia : Bool) : CommandElabM String := do
  let [head,ded] := s.splitOn "  · -- App_h\n" | throwError "expected hash rule"
  let [cases,tail] := ded.splitOn "\nopen Execution in" | throwError "expected induction"
  let pieces := ("App_h\n" ++ cases).splitOn "  · -- "
  let pieces := if printed then pieces.mergeSort (fun a b => a ≤ b) else pieces
  let mut head := head
  if asia then
    let [h,sig] := head.splitOn "  · -- reSign\n" | throwError "expected re-signing"
    let [_,body] := sig.splitOn "  · -- Get_pk\n" | throwError "expected public keys"
    head := h.replace "rcases hr with rfl | rfl | " "rcases hr with rfl | " ++ "  · -- Get_pk\n" ++ body
  return head ++ String.join (pieces.map ("  · -- " ++ ·)) ++ "\nopen Execution in" ++ tail

def check (printed asia : Bool) (encrypted := false) : CommandElabM Unit := do
  let here := fun name source => SharedProofCommands.check name (if asia then
    asiaRules (source.replace "Pairwise_POIDC_H" "POIDC_pairwise" |>.replace "\"nonce\"" "\"rp_nonce\""
      |>.replace "\"rnd\"" "\"user_nonce\"" |>.replace "\"rnd_2\"" "\"user_nonce_2\""
      |>.replace "User_Authentication" "Intent_Consent_and_Correct_Browser") else if encrypted then source.replace "Pairwise_POIDC_H" "Pairwise_POIDC_enc_A" else source)
  let model := include_str "../../Distribution/Shared/POIDC/PairwiseLogin/Model.lean"
  let model := if encrypted then PairwiseLoginEncrypted.model model else model
  here "pairwise subject interpretation" (if printed then equations model encrypted else model)
  here "session origins" (PairwiseLoginCommon.localize (← PairwiseLoginCommon.sessions))
  let signs := PairwiseLoginCommon.signatures
  here "signature origins" (PairwiseLoginCommon.localize (if encrypted then PairwiseLoginEncrypted.signatures signs else signs))
  let verify := PairwiseLoginCommon.verification
  here "signature verification" (PairwiseLoginCommon.localize (if encrypted then PrivateLoginEncryption.verification .aggregator verify else verify))
  here "pairwise consent" (include_str "../../Distribution/Shared/POIDC/PairwiseLogin/Evidence.lean")
  let inv ← PairwiseLoginRules.invariant
  here "rule preservation" (PairwiseLoginCommon.localize (← ruleOrder (if encrypted then PairwiseLoginEncrypted.invariant inv else inv) printed asia))
  let proof := (include_str "../../Distribution/examples/thesis_SvenHammann_POIDC/Pairwise_POIDC_H/Proofs.lean").replace "User_Authentication_proof" "pairwiseLogin"
  let proof := if printed then proof.replace "⟨⟨seen,noIdp,noRp⟩,noRegister⟩" "⟨⟨⟨seen,noIdp⟩,noRp⟩,noRegister⟩"
    |>.replace "⟨consent,start,account,?_,br,session,lt,earlier⟩" "⟨⟨⟨⟨⟨⟨⟨consent,start⟩,account⟩,?_⟩,br⟩,session⟩,lt⟩,earlier⟩"
    else proof
  here "user authentication" (if encrypted then PairwiseLoginEncrypted.conclusion proof else proof)

end PairwiseLoginProofCommands
