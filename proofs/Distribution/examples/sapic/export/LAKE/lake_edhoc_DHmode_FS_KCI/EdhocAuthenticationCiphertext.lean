import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationFlow

namespace edhoc.Authentication
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- Opening the initiator's second flight identifies the public key in the
plaintext. The ciphertext is later included in the hash signed in flight 3. -/
theorem flightTwoRecipient {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 35) σ) (p other k : M)
    (received : Q (V σ "cypher_2.1") = Q (enc (pair p other) k)) : Q (V σ "pkR.1") = Q p := by
  obtain ⟨_,s34,_,f34,h34⟩ := previous 34 35 valid fire (.head _) rfl
  obtain ⟨_,s32,_,f32,h32⟩ := previous 32 34 valid f34 (.head _) rfl
  obtain ⟨_,s31,_,f31,h31⟩ := previous 31 32 valid f32 (.head _) rfl
  obtain ⟨_,s30,_,f30,h30⟩ := previous 30 31 valid f31 (.head _) rfl
  obtain ⟨_,s29,_,f29,h29⟩ := previous 29 30 valid f30 (.head _) rfl
  obtain ⟨_,s28,_,f28,h28⟩ := previous 28 29 valid f29 (.head _) rfl
  obtain ⟨_,s27,_,_,h27⟩ := previous 27 28 valid f28 (.head _) rfl
  let c := mv "cypher_2.1"
  let r := mv "pkR.1"
  let z := mv "plaintext_2.1"
  have sameCipher : Q (s27 c) = Q (σ c) :=
    (carriesValue h27 (v := c) (by decide +kernel)).trans <|
    (carriesValue h28 (v := c) (by decide +kernel)).trans <|
    (carriesValue h29 (v := c) (by decide +kernel)).trans <|
    (carriesValue h30 (v := c) (by decide +kernel)).trans <|
    (carriesValue h31 (v := c) (by decide +kernel)).trans <|
    (carriesValue h32 (v := c) (by decide +kernel)).trans (carriesValue h34 (by decide +kernel))
  have sameKey : Q (s31 r) = Q (σ r) :=
    (carriesValue h31 (v := r) (by decide +kernel)).trans <|
    (carriesValue h32 (v := r) (by decide +kernel)).trans (carriesValue h34 (by decide +kernel))
  have opened : Q (s27 c) = Q (enc (V s28 "x.5") (V s28 "x.6")) := (pairParts (congrArg (field 0) h27)).1
  have plaintext : Q (V s28 "x.5") = Q (s29 z) := congrArg (field 0) h28
  have parsed : Q (s30 z) = Q (pair (s31 r) (pair (V s31 "signed.1") (V s31 "rAD_2.1"))) := congrArg (field 0) h30
  have left := (encParts ((opened.symm.trans sameCipher).trans received)).1
  have left' := (plaintext.trans (carriesValue h29 (v := z) (by decide +kernel))).trans parsed
  exact sameKey.symm.trans (pairParts (left'.symm.trans left)).1

theorem hashRecipient {ex i τ σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 35) τ)
    (data : Q ((signedData false).inst τ) = Q ((wanted false).inst σ)) : ground 34 1 τ = ground 84 1 σ := by
  have encrypted := (pairParts (pairParts (hashPart (pairParts (pairParts data).2).1)).2).1
  exact flightTwoRecipient valid fire _ _ _ encrypted

end
end edhoc.Authentication
