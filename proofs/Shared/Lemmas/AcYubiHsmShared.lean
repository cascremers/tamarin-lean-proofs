import Distribution.Shared.SharedProofCommands

namespace AcYubiHsmShared
open Lean Elab Command

private def proofText := include_str "../../Distribution/examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset/YubikeyHSMMultisetDYProofs.lean"

/-- Recheck the HSM invariant against the printed theory with the user-defined counter. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := proofText.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  let mut decls := start ++ body
  for lemma in ["tuple_args_Invariant", "tuple_args_publishable", "tuple_corrupt", "tuple_Invariant", "app_publishable"] do
    decls := decls.replace (lemma ++ " sig_known ") (lemma ++ "AC sig_knownAC ")
  decls := decls.replace "tuple_inj sig_known rfl" "Tamarin.tuple_inj_of_free pair_free"
    |>.replace "tuple_cons sig_known rfl" "Tamarin.tuple_cons_of_free pair_free"
    -- The printed counter is add("1", tc), and the setup rule inlines its two let-bindings.
    |>.replace "exact ⟨htc, pub_publishable _ _⟩" "exact ⟨pub_publishable _ _, htc⟩"
    |>.replace "BuyANewYubikey.aead, BuyANewYubikey.ks, " ""
  SharedProofCommands.check "YubikeyHSMMultisetDYProofs.lean" decls

end AcYubiHsmShared
