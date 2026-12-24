import External.Shared.ProSeAKA.TrafficPolicy

namespace CorpusLarge.Prose.Derivation
open Tamarin.Semantics ConstructorOccurrence Exposure TupleTags
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

variable {m : Variant} {ex : m.Exe} (C : Context m ex) (clean : NoChannelLeak m ex)

def checkedRules (m : Variant) (stage : Stage) (prev : Rule → TheoryTerm → Bool) :=
  (allRules m).all fun r => skipChannel r || (policy m stage).check (observe "KDF") (checkedInputs prev 0) r

private noncomputable def extend (L : Layer m.theory ex) (stage : Stage) (cert : checkedRules m stage L.check = true) :
    Layer m.theory ex :=
  (policy m stage).layer C.valid (observe "KDF") (guardedBy L.symbol L.guard L.laws 0 [])
    (cryptoLaws m _ (by decide) _) (packetLaws m) (checkedInputs L.check 0) (fun fire => L.clearSite fire _ 0 [])
    (fun fire member => by
      have h := List.all_eq_true.mp cert _ member
      simpa only [noSkip C.valid clean fire member,Bool.false_or] using h)

noncomputable def Context.master : Layer m.theory ex := by
  cases m with
  | cp => exact extend C clean C.ausf .master (by change checkedRules .cp .master ausfCheck = true; decide +kernel)
  | up => exact C.seed

theorem Context.masterCheckEq : (C.master clean).check = masterCheck m := by cases m <;> rfl

noncomputable def Context.network : Layer m.theory ex :=
  extend C clean (C.master clean) .network (by
    rw [C.masterCheckEq clean]
    cases m <;> decide +kernel)

theorem Context.networkCheckEq : (C.network clean).check = networkCheck m := by
  change (policy m .network).checkTerm _ (checkedInputs (C.master clean).check 0) = _
  rw [C.masterCheckEq clean]
  rfl

noncomputable def Context.session : Layer m.theory ex :=
  extend C clean (C.network clean) .session (by
    rw [C.networkCheckEq clean]
    cases m <;> decide +kernel)

theorem Context.sessionCheckEq : (C.session clean).check = sessionCheck m := by
  change (policy m .session).checkTerm _ (checkedInputs (C.network clean).check 0) = _
  rw [C.networkCheckEq clean]
  rfl

noncomputable def Context.traffic : Layer m.theory ex :=
  extend C clean (C.session clean) .traffic (by
    rw [C.sessionCheckEq clean]
    cases m <;> decide +kernel)

noncomputable def Context.layer (stage : Stage) := match stage with
  | .master => C.master clean
  | .network => C.network clean
  | .session => C.session clean
  | .traffic => C.traffic clean

theorem Context.privateAt (stage : Stage) {x : M} {t} (marked : bit (C.layer clean stage) (m.cls x) = true)
    (known : ex.trace.actionOccursAt (row "K" [m.cls x]) t) : False := by
  have zero := publicClear C.valid (C.layer clean stage) (by cases m <;> cases stage <;> rfl) known
  exact Bool.noConfusion (marked.symm.trans zero)

abbrev formatPurpose (sub : M) := pair (lit "EAPAKA") (pair sub (lit "K_ausf"))
abbrev cpMaster (k n info sub last : M) := deriveKey (deriveKey (deriveKey (cipherPair k n) info) (formatPurpose sub)) last
abbrev upMaster (k n info : M) := deriveKey (cipherPair k n) info

theorem Context.controlMaster {ex : Variant.cp.Exe} (C : Context .cp ex) (clean : NoChannelLeak .cp ex)
    (nonce info sub last : M) :
    bit (C.master clean) (Variant.cp.cls (cpMaster (fr C.owner "k") nonce info sub last)) = true := by
  classical
  change ((model (observe "KDF") _).eval (deriveKey _ last)).2 [] = true
  rw [observedApplication (observe "KDF") _ _]
  change bit C.ausf (Variant.cp.cls (deriveKey (deriveKey (cipherPair (fr C.owner "k") nonce) info) (formatPurpose sub))) = true
  change ((model (observe "KDF") C.ausf.guard).eval (deriveKey (deriveKey (cipherPair (fr C.owner "k") nonce) info) (formatPurpose sub))).2 [] = true
  rw [observedApplication (observe "KDF") _ _]
  change (_ && decide (ausfTag.holds [_,Variant.cp.cls (formatPurpose sub)])) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨C.seedMarked nonce info,decide_eq_true ?_⟩
  change some (field [.right,.right] (Variant.cp.cls (formatPurpose sub))) = some (Variant.cp.cls (lit "K_ausf"))
  simp only [field,formatPurpose,CP_5G_Prose_authentication_protocol.Path.sndPair]

theorem Context.userMaster {ex : Variant.up.Exe} (C : Context .up ex) (clean : NoChannelLeak .up ex) (n b : M) :
    bit (C.master clean) (Variant.up.cls (upMaster (fr C.owner "k") n b)) = true :=
  C.seedMarked n b

theorem Context.networkMarked {k : M} (h : bit (C.master clean) (m.cls k) = true) (fields : M) :
    bit (C.network clean) (m.cls (deriveKey k fields)) = true := by
  change ((model (observe "KDF") _).eval (deriveKey k fields)).2 [] = true
  rw [observedApplication (observe "KDF") _ _]
  exact h

theorem Context.sessionMarked {k : M} (h : bit (C.network clean) (m.cls k) = true) (fields : M) :
    bit (C.session clean) (m.cls (deriveKey k fields)) = true := by
  change ((model (observe "KDF") _).eval (deriveKey k fields)).2 [] = true
  rw [observedApplication (observe "KDF") _ _]
  exact h

theorem Context.trafficMarked {k : M} (h : bit (C.session clean) (m.cls k) = true) (fields : M) :
    bit (C.traffic clean) (m.cls (deriveKey k fields)) = true := by
  change ((model (observe "KDF") _).eval (deriveKey k fields)).2 [] = true
  rw [observedApplication (observe "KDF") _ _]
  exact h

end CorpusLarge.Prose.Derivation
