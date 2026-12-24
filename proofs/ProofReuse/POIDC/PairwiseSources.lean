import ProofReuse.POIDC.PrivateLogin

namespace PairwiseLoginCommon
open Lean Elab Command

def sessions : CommandElabM String := do
  let [_,body] := (include_str "../../Distribution/Shared/POIDC/PrivateLogin/Sessions.lean").splitOn "abbrev pub (σ" | throwError "expected substitution definitions"
  let body := body.replace "  uid : V" "  uidTerm : M"
    |>.replace "¬ ∃ t, event ex \"AdversaryRegisters\" [uid] t"
      "¬ ∃ t, ex.trace.actionOccursAt ⟨\"AdversaryRegisters\",false,[Q uidTerm]⟩ t\n\nnoncomputable abbrev Context.uid (ctx : Context) := v ctx.uidTerm"
  return "namespace POIDC.Login\nopen Tamarin.Semantics\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 8192\nabbrev pub (σ" ++ body

def signatures : String :=
  (include_str "../../Distribution/Shared/POIDC/PrivateLogin/Signatures.lean").replace "def TargetToken" ("def TargetSubject (ctx : Context) (sub : V) := ∃ c n, sub = maskedSubject ctx.uid c n\n\ndef TargetToken")
    |>.replace "∃ fields aud, m = token ctx.idp ctx.uid fields ∧" "∃ fields aud sub, m = token ctx.idp sub fields ∧ TargetSubject ctx sub ∧"
    |>.replace "| .name _ | .other |" "| .name _ | .other _ |"
    |>.replace "| .digest x => Safe ctx x" "| .digest x | .proof x => Safe ctx x"

def verification : String := (include_str "../../Distribution/Shared/POIDC/PrivateLogin/Verification.lean").replace "restrictions[8]" "restrictions[9]"

def localize (s : String) := s.replace "POIDC.Login" "Pairwise_POIDC_H.Login"
  |>.replace "\"rp_nonce\"" "\"nonce\"" |>.replace "\"user_nonce\"" "\"rnd\"" |>.replace "\"user_nonce_2\"" "\"rnd_2\""

end PairwiseLoginCommon
