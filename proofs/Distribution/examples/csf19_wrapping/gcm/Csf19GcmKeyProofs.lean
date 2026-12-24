/-
  Design document §16 (D70, D89): `Key_UniqueLevelandHandle` of `examples/csf19-wrapping/gcm.spthy`,
  proven with Bob DyLean's methodology and origin reasoning, without hypotheses.

  The theory's `senc/4` (renamed `senc_u`, D72) is an authenticated encryption whose nonce and
  associated data (the tag) the projections `getIV` and `getTag` read off the ciphertext: the role
  `aead4` (D89) makes it public, with an invariant that asks for a publishable nonce and tag, and
  for the AEAD predicate of the key (or a publishable plaintext and key). `sdecSuc(…) = true` is a
  user test.

  A stored key is corrupt exactly when a check failed (`badLabel`: an `IsTrue(x)` with `x ≠ true`,
  an `Eq(x, y)` with `x ≠ y`, or a `Neq(x, x)`, which the restrictions exclude at the end), and,
  unless a check failed, it was created with its handle and level (`CreateKey`). The AEAD
  predicate of a key `wk` says that `senc(wk, iv, tag, m)` is an encryption of a known message
  with the tag `<'1', 'none'>` (`Encrypt`), or a wrapping of a stored key `m` with the tag
  `<l, h>` of its level and fresh handle (`Wrap`). `Decrypt` checks the tag `<'1', 'none'>`, so it
  outputs only known messages (a fresh handle is not `'none'`); `Unwrap` checks `fst(tag) ≠ '1'`,
  so it imports only wrapped keys, with the handle and level of their creation. Hence every
  `InitKey(d, k, h, l)` has `CreateKey(k, h, l)`, and a key is created once (its fresh value, or
  the fresh value under `kdf`), with one handle and level.
-/
import Distribution.examples.csf19_wrapping.gcm.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

/- In a namespace of its own: `Csf19GcmProofs.lean` proves the theory's other lemmas in `PKCS11_aead`. -/
namespace PKCS11_aead.KeyProofs

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and predicates -/

/-- An action that a restriction excludes: a failed check. -/
def Viol : Action → Prop
  | .IsTrue x => x ≠ true()
  | .Eq x y => x ≠ y
  | .Neq x y => x = y
  | _ => False

/-- Corrupt once a check failed. -/
def badLabel : Label where
  IsCorrupt tr := ∃ i a, ActionAt tr i (LAction.user a) ∧ Viol a
  isCorrupt_mono _ _ hle := fun ⟨i, a, h, hv⟩ => ⟨i, a, actionAt_later hle h, hv⟩

/-- A key's label is corrupt exactly when a check failed. -/
@[reducible] def keyLab [Bytes.label.Def] (k : Bytes) (tr : ProofTrace) : Prop :=
  ∀ trL, tr.erase ≤ trL → ((k.label tr).IsCorrupt trL ↔ badLabel.IsCorrupt trL)

/-- `CreateKey(k, h, l)` was logged. -/
@[reducible] def created (k h l : Bytes) (tr : ProofTrace) : Prop :=
  ∃ i, ActionAt tr.erase i (LAction.user (Action.CreateKey k h l))

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  aeadPred _ ad m tr :=
    (∃ iv, ad = [iv, ⟪pub "1", pub "none"⟫] ∧ (m.label tr).CanFlow Label.pub tr.erase) ∨
    (∃ iv l h, ad = [iv, ⟪l, h⟫] ∧ isFresh h = true ∧ keyLab m tr ∧
      (¬ badLabel.IsCorrupt tr.erase → created m h l tr))

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  aeadPred_later := by
    intro _ _ _ _ ad m tr1 tr2 _ _ hm hle h
    have he := Trace.erase.mono _ _ hle
    rcases h with ⟨iv, rfl, hf⟩ | ⟨iv, l, h, rfl, hfr, hkl, hc⟩
    · exact .inl ⟨iv, rfl, by rw [← Bytes.label.mono m tr1 tr2 hle hm]; exact Label.CanFlow.mono _ _ _ _ he hf⟩
    · refine .inr ⟨iv, l, h, rfl, hfr, fun trL hL => ?_, fun hnb => ?_⟩
      · rw [← Bytes.label.mono m tr1 tr2 hle hm]; exact hkl trL (Trace.le_trans _ _ _ he hL)
      · obtain ⟨i, hi⟩ := hc (fun hb => hnb (badLabel.isCorrupt_mono _ _ he hb))
        exact ⟨i, actionAt_later he hi⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A stored key: its invariant, its label, and its creation unless a check failed. -/
@[reducible] def keyOk (k h l : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ keyLab k tr ∧ (¬ badLabel.IsCorrupt tr.erase → created k h l tr)

theorem keyOk_later {k h l : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (hk : keyOk k h l tr1) :
    keyOk k h l tr2 := by
  have he := Trace.erase.mono _ _ hle
  refine ⟨Bytes.Invariant.mono_fast k tr1 tr2 hle hk.1, fun trL hL => ?_, fun hnb => ?_⟩
  · rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 hk.1)]
    exact hk.2.1 trL (Trace.le_trans _ _ _ he hL)
  · obtain ⟨i, hi⟩ := hk.2.2 (fun hb => hnb (badLabel.isCorrupt_mono _ _ he hb))
    exact ⟨i, actionAt_later he hi⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Integer n => n.Publishable tr
    | .Device d => d.Publishable tr
    | .DCtr d c => d.Publishable tr ∧ c.Publishable tr
    | .Store d h k l => d.Publishable tr ∧ h.Publishable tr ∧ l.Publishable tr ∧ keyOk k h l tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Integer n => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | Device d => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | DCtr d c => exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | Store d h k l =>
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2.1,
        Bytes.Publishable.mono_fast _ _ _ hle h.2.2.1, keyOk_later hle h.2.2.2⟩

/-- `InitKey(d, k, h, l)`: if the step's checks hold, a check failed before, or `CreateKey(k, h, l)`
    is logged (by this step, or before). -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .InitKey _ k h l => (∀ b, LAction.user b ∈ acts → ¬ Viol b) →
        badLabel.IsCorrupt tr.erase ∨ LAction.user (Action.CreateKey k h l) ∈ acts ∨ created k h l tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## The equations -/

theorem hsenc (k n a m : Bytes) : senc_u(k, n, a, m) = node "senc_u" [k, n, a, m] :=
  app_free sig_known rfl (by decide)
theorem htrue : true() = node "true" [] := app_free sig_known rfl (by decide)
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_node sig_known rfl a b
theorem hkdf (a b : Bytes) : kdf(a, b) = node "kdf" [a, b] := app_free sig_known rfl (by decide)

theorem sig_rules : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "sdec_u" [.var 0, .var 1, .var 2, .app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .var 3⟩,
    ⟨.app "sdecSuc" [.var 0, .var 1, .var 2, .app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .app "true" []⟩,
    ⟨.app "getIV" [.app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .var 1⟩,
    ⟨.app "getTag" [.app "senc_u" [.var 0, .var 1, .var 2, .var 3]], .var 2⟩] := rfl

/-- `f(args)` is a node, or the result of an equation. -/
theorem app_cases (f : String) (args : List Bytes) (h1 : (sig.multiset && decide (f = "union")) = false)
    (h2 : (sig.dh && Semantics.Signature.dhSyms.contains f) = false) (h3 : (sig.xor && decide (f = "xor")) = false) :
    app sig f args = node f args ∨ ∃ r ∈ sig.rules, r.rewrite? f args = some (app sig f args) := by
  unfold Tamarin.app
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl rfl
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

theorem rewrite_sdecSuc {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "sdecSuc" [.var 0, .var 1, .var 2, .app "senc_u" [.var 0, .var 1, .var 2, .var 3]],
      .app "true" []⟩ f args = some b) :
    ∃ k n a m, args = [k, n, a, node "senc_u" [k, n, a, m]] := by
  simp only [Semantics.RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [k, n, a, x], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain ⟨s3, h5, h6⟩ := matchEquationTerms_cons h4
      obtain ⟨s4, h7, h8⟩ := matchEquationTerms_cons h6
      obtain rfl := matchEquationTerms_nil h8
      rcases matchEquationTerm_var h1 with ⟨hl1, -⟩ | ⟨-, rfl⟩
      · simp at hl1
      rcases matchEquationTerm_var h3 with ⟨hl3, -⟩ | ⟨-, rfl⟩
      · simp [List.lookup] at hl3
      rcases matchEquationTerm_var h5 with ⟨hl5, -⟩ | ⟨-, rfl⟩
      · simp [List.lookup] at hl5
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h7
      have hl1 := matchEquationTerms_length hxs
      match xs, hl1, hxs with
      | [k', n', a', m], _, hxs =>
        obtain ⟨t1, g1, g2⟩ := matchEquationTerms_cons hxs
        obtain ⟨t2, g3, g4⟩ := matchEquationTerms_cons g2
        obtain ⟨t3, g5, g6⟩ := matchEquationTerms_cons g4
        obtain ⟨t4, g7, g8⟩ := matchEquationTerms_cons g6
        obtain rfl := matchEquationTerms_nil g8
        rcases matchEquationTerm_var g1 with ⟨hk, rfl⟩ | ⟨hk, -⟩
        rotate_left
        · simp [List.lookup] at hk
        rcases matchEquationTerm_var g3 with ⟨hn, rfl⟩ | ⟨hn, -⟩
        rotate_left
        · simp [List.lookup] at hn
        rcases matchEquationTerm_var g5 with ⟨ha, rfl⟩ | ⟨ha, -⟩
        rotate_left
        · simp [List.lookup] at ha
        simp [List.lookup] at hk hn ha
        subst hk; subst hn; subst ha
        exact ⟨_, _, _, m, rfl⟩
  · simp at h

theorem app_sdecSuc_true {k n a c : Bytes} (h : sdecSuc(k, n, a, c) = node "true" []) :
    ∃ m, c = node "senc_u" [k, n, a, m] := by
  rcases app_cases "sdecSuc" [k, n, a, c] (by decide) (by decide) (by decide) with h' | ⟨r, hr, hrw⟩
  · rw [h'] at h; exact absurd (node_inj h).1 (by decide)
  rw [sig_rules] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have := rewrite_root rfl hrw; simp at this; done)
  obtain ⟨k', n', a', m, he⟩ := rewrite_sdecSuc hrw
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact ⟨m, rfl⟩

theorem app_sdec4 (k n a m : Bytes) : sdec_u(k, n, a, node "senc_u" [k, n, a, m]) = m := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup,
    Semantics.Signature.dhSyms]

theorem app_fst (x y : Bytes) : fst(node "pair" [x, y]) = x := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup,
    Semantics.Signature.dhSyms]

theorem app_snd (x y : Bytes) : snd(node "pair" [x, y]) = y := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup,
    Semantics.Signature.dhSyms]

/-- **A ciphertext whose check holds** is an encryption under the key, with the nonce and tag
    that the projections read, and decrypts to its plaintext. -/
theorem check_shape {k c : Bytes} (h : sdecSuc(k, getIV(c), getTag(c), c) = true()) :
    ∃ n a m, c = node "senc_u" [k, n, a, m] ∧ getIV(c) = n ∧ getTag(c) = a ∧
      sdec_u(k, getIV(c), getTag(c), c) = m := by
  rw [htrue] at h
  obtain ⟨m, hc⟩ := app_sdecSuc_true h
  generalize getIV(c) = n at hc ⊢
  generalize getTag(c) = a at hc ⊢
  subst hc
  exact ⟨n, a, m, rfl, rfl, rfl, app_sdec4 k n a m⟩

/-! ## Ciphertexts and keys -/

theorem senc_role : AppRoles.role "senc_u" = some .aead4 := rfl

theorem senc_shape (k n a m : Bytes) : shape "senc_u" [k, n, a, m] = .aeadP k m [n, a] := by
  rw [shape_role senc_role (by decide)]; rfl

/-- An honest ciphertext with a publishable nonce and tag, or one of a publishable plaintext and
    key, is publishable. -/
theorem senc_pub {k n a m : Bytes} {tr : ProofTrace} (hk : k.Invariant tr) (hm : m.Invariant tr)
    (hn : n.Publishable tr) (ha : a.Publishable tr)
    (h : ((m.label tr).CanFlow (k.label tr) tr.erase ∧ AppPreds.aeadPred k [n, a] m tr) ∨
      (m.Publishable tr ∧ k.Publishable tr)) : (node "senc_u" [k, n, a, m]).Publishable tr := by
  refine ⟨(node_Invariant _ _ _).2 ⟨by simp [hk, hm, hn.1, ha.1], ?_⟩, ?_⟩
  · rw [senc_shape]
    refine ⟨fun x hx => ?_, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hn
    · exact ha
  · rw [node_label]
    unfold labelRule
    split
    · exact absurd ‹_› (by decide)
    · rw [senc_shape]; exact Label.canFlow_refl _ _

/-- **A publishable ciphertext**: its plaintext has its invariant, its nonce and tag are publishable,
    and it is honest, or of a publishable plaintext and key. -/
theorem senc_inv {k n a m : Bytes} {tr : ProofTrace} (h : (node "senc_u" [k, n, a, m]).Publishable tr) :
    m.Invariant tr ∧ n.Publishable tr ∧ a.Publishable tr ∧
    (((m.label tr).CanFlow (k.label tr) tr.erase ∧ AppPreds.aeadPred k [n, a] m tr) ∨
      (m.Publishable tr ∧ k.Publishable tr)) := by
  have hi := (node_Invariant _ _ _).1 h.1
  rw [senc_shape] at hi
  obtain ⟨hargs, hpub, hx⟩ := hi
  exact ⟨hargs m (by simp), hpub n (by simp), hpub a (by simp), hx⟩

theorem kdf_shape (a b : Bytes) : shape "kdf" [a, b] = .other := rfl

theorem kdf_inv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (node "kdf" [a, b]).Invariant tr :=
  (node_Invariant _ _ _).2 ⟨by simp [ha, hb], by rw [kdf_shape]; trivial⟩

theorem kdf_label (a b : Bytes) (tr : ProofTrace) :
    (node "kdf" [a, b]).label tr = (a.label tr).meet ((b.label tr).meet Label.pub) := by
  rw [node_label]
  unfold labelRule
  split
  · exact absurd ‹_› (by decide)
  · rw [kdf_shape]; rfl

/-- A stored key is publishable once a check failed. -/
theorem key_pub {k h l : Bytes} {tr : ProofTrace} (hk : keyOk k h l tr) (hb : badLabel.IsCorrupt tr.erase) :
    k.Publishable tr :=
  ⟨hk.1, fun trL hL _ => (hk.2.1 trL hL).2 (badLabel.isCorrupt_mono _ _ hL hb)⟩

/-- A publishable stored key: a check failed. -/
theorem bad_of_pub {k h l : Bytes} {tr : ProofTrace} (hk : keyOk k h l tr) (hp : k.Publishable tr) :
    badLabel.IsCorrupt tr.erase :=
  (hk.2.1 tr.erase (Trace.le_refl _)).1 (corrupt_of_canFlow hp.2)

/-- Once a check failed, a publishable value may be stored as a key. -/
theorem keyOk_of_bad {k h l : Bytes} {tr : ProofTrace} (hb : badLabel.IsCorrupt tr.erase)
    (hp : k.Publishable tr) : keyOk k h l tr :=
  ⟨hp.1, fun trL hL => ⟨fun _ => badLabel.isCorrupt_mono _ _ hL hb, fun _ => hp.2 trL hL (Label.isCorrupt_pub trL)⟩,
    fun hnb => (hnb hb).elim⟩

/-- A value with the public label is publishable. -/
theorem pub_of_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

theorem lab_iff {x : Bytes} {tr : ProofTrace} {L : Label} (h : x.label tr = L) (trL : ExecTrace) :
    (x.label tr).IsCorrupt trL ↔ L.IsCorrupt trL := by rw [h]

theorem pub_not_fresh (s : String) : isFresh (pub s) = false := by
  simp [isFresh, pub, bytes_disjoint.rnd_lit]

/-! ## The rules keep the invariant -/

/-- The labels of a step's fresh values: the first (a key, or the random part of one) is corrupt
    once a check failed, the second (a handle) is public. -/
def keyLabels : Nat → (Bytes → Label) × Usage
  | 0 => (fun _ => badLabel, Usage.nothing)
  | _ => (fun _ => Label.pub, Usage.nothing)

theorem one_ok : RuleInvF One (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, One, ActInv.inv], fun tr' _ _ _ => ⟨?_, by simp [One]⟩⟩
  rule_concs One
  exact pub_publishable _ _⟩

theorem suc_ok : RuleInvF Suc (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hn : σ.n.Publishable tr := hprems (Prem.linear (LFact.In σ.n)) (by simp [Suc])
  refine ⟨by simp [eventInv_mkInstance, Suc, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Suc]⟩⟩
  rule_concs Suc
  have hn' := Bytes.Publishable.mono_fast _ _ _ hle hn
  exact app_publishable sig_known "union" _ (by simp [hn', pub_publishable])⟩

theorem device_ok : RuleInvF Device (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Device, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have hd : (Device.device fr).Publishable tr' := pub_of_label h0.1 h0.2.1
  refine ⟨?_, ?_⟩
  · rule_concs Device
    · exact hd
    · exact ⟨hd, pub_publishable _ _⟩
  · intro m hm
    simp only [Device, List.mem_singleton] at hm
    subst hm
    exact tuple_pub (by simp) (by simp [hd, pub_publishable])⟩

theorem key_ok : RuleInvF Key (fun _ i => keyLabels i) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have hd : σ.device.Publishable tr := hprems (Prem.persistent (LFact.user (Fact.Device σ.device))) (by simp [Key])
  have hl : σ.lvl.Publishable tr := hprems (Prem.persistent (LFact.user (Fact.Integer σ.lvl))) (by simp [Key])
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Key, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · intro _; exact .inr (.inl (by simp [Key]))
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have hh : (Key.handle fr).Publishable tr' := pub_of_label h1.1 h1.2.1
  have hd' := Bytes.Publishable.mono_fast _ _ _ hle hd
  have hl' := Bytes.Publishable.mono_fast _ _ _ hle hl
  refine ⟨?_, ?_⟩
  · rule_concs Key
    exact ⟨hd', hh, hl', h0.1, fun trL _ => lab_iff h0.2.1 trL, fun _ => ⟨j, hj _ (by simp [Key])⟩⟩
  · intro m hm
    simp only [Key, List.mem_singleton] at hm
    subst hm
    exact tuple_pub (by simp) (by simp [hh, hl'])⟩

theorem sharedKey_ok : RuleInvF SharedKey (fun _ i => keyLabels i) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have hd : σ.device.Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Device σ.device))) (by simp [SharedKey])
  have he : σ.ecived.Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Device σ.ecived))) (by simp [SharedKey])
  have hl : σ.lvl.Publishable tr := hprems (Prem.persistent (LFact.user (Fact.Integer σ.lvl))) (by simp [SharedKey])
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [SharedKey, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | (intro _; exact .inr (.inl (by simp [SharedKey])))
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have hh : (SharedKey.h fr).Publishable tr' := pub_of_label h1.1 h1.2.1
  have hd' := Bytes.Publishable.mono_fast _ _ _ hle hd
  have he' := Bytes.Publishable.mono_fast _ _ _ hle he
  have hl' := Bytes.Publishable.mono_fast _ _ _ hle hl
  have hk : keyOk (SharedKey.key fr) (SharedKey.h fr) σ.lvl tr' :=
    ⟨h0.1, fun trL _ => lab_iff h0.2.1 trL, fun _ => ⟨j, hj _ (by simp [SharedKey])⟩⟩
  refine ⟨?_, ?_⟩
  · rule_concs SharedKey
    · exact ⟨hd', hh, hl', hk⟩
    · exact ⟨he', hh, hl', hk⟩
  · intro m hm
    simp only [SharedKey, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
    subst hm
    exact tuple_pub (by simp) (by simp [hh, hl'])⟩

theorem encrypt_ok : RuleInvF Encrypt (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hn : (Encrypt.nctr σ fr).Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Integer (Encrypt.nctr σ fr)))) (by simp [Encrypt])
  have hd : σ.device.Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Device σ.device))) (by simp [Encrypt])
  have hk : FactInv.inv (Fact.Store σ.device σ.H σ.key σ.lvl) tr :=
    hprems (Prem.persistent (LFact.user (Fact.Store σ.device σ.H σ.key σ.lvl))) (by simp [Encrypt])
  have hc : FactInv.inv (Fact.DCtr σ.device σ.ctr) tr :=
    hprems (Prem.linear (LFact.user (Fact.DCtr σ.device σ.ctr))) (by simp [Encrypt])
  have hm : σ.msg.Publishable tr := hprems (Prem.linear (LFact.In σ.msg)) (by simp [Encrypt])
  refine ⟨by simp [eventInv_mkInstance, Encrypt, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs Encrypt
    exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hd, Bytes.Publishable.mono_fast _ _ _ hle hn⟩
  · intro o ho
    simp only [Encrypt, List.mem_singleton] at ho
    subst ho
    have hko := keyOk_later hle hk.2.2.2
    have hm' := Bytes.Publishable.mono_fast _ _ _ hle hm
    have hiv : ⟪σ.device, σ.ctr⟫.Publishable tr' := tuple_pub (by simp) (by
      simp [Bytes.Publishable.mono_fast _ _ _ hle hd, Bytes.Publishable.mono_fast _ _ _ hle hc.2])
    have htag : ⟪pub "1", pub "none"⟫.Publishable tr' := tuple_pub (by simp) (by simp [pub_publishable])
    show (senc_u(σ.key, ⟪σ.device, σ.ctr⟫, ⟪pub "1", pub "none"⟫, σ.msg)).Publishable tr'
    rw [hsenc]
    exact senc_pub hko.1 hm'.1 hiv htag (.inl ⟨publishable_canFlow hm' _, .inl ⟨_, rfl, hm'.2⟩⟩)⟩

theorem wrap_ok : RuleInvF Wrap (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hn : (Wrap.nctr σ fr).Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Integer (Wrap.nctr σ fr)))) (by simp [Wrap])
  have hd : σ.device.Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Device σ.device))) (by simp [Wrap])
  have hw : FactInv.inv (Fact.Store σ.device σ.h σ.wk σ.wl) tr :=
    hprems (Prem.persistent (LFact.user (Fact.Store σ.device σ.h σ.wk σ.wl))) (by simp [Wrap])
  have he : FactInv.inv (Fact.Store σ.device σ.eh σ.ek σ.el) tr :=
    hprems (Prem.persistent (LFact.user (Fact.Store σ.device σ.eh σ.ek σ.el))) (by simp [Wrap])
  have hc : FactInv.inv (Fact.DCtr σ.device σ.ctr) tr :=
    hprems (Prem.linear (LFact.user (Fact.DCtr σ.device σ.ctr))) (by simp [Wrap])
  refine ⟨by simp [eventInv_mkInstance, Wrap, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs Wrap
    exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hd, Bytes.Publishable.mono_fast _ _ _ hle hn⟩
  · intro o ho
    simp only [Wrap, List.mem_singleton] at ho
    subst ho
    have hwo := keyOk_later hle hw.2.2.2
    have heo := keyOk_later hle he.2.2.2
    have hiv : ⟪σ.device, σ.ctr⟫.Publishable tr' := tuple_pub (by simp) (by
      simp [Bytes.Publishable.mono_fast _ _ _ hle hd, Bytes.Publishable.mono_fast _ _ _ hle hc.2])
    have htag : ⟪σ.el, σ.eh⟫.Publishable tr' := tuple_pub (by simp) (by
      simp [Bytes.Publishable.mono_fast _ _ _ hle he.2.1, Bytes.Publishable.mono_fast _ _ _ hle he.2.2.1])
    have hflow : (σ.ek.label tr').CanFlow (σ.wk.label tr') tr'.erase :=
      fun trL hL hcw => (heo.2.1 trL hL).2 ((hwo.2.1 trL hL).1 hcw)
    show (senc_u(σ.wk, ⟪σ.device, σ.ctr⟫, ⟪σ.el, σ.eh⟫, σ.ek)).Publishable tr'
    rw [hsenc]
    exact senc_pub hwo.1 heo.1 hiv htag
      (.inl ⟨hflow, .inr ⟨_, σ.el, σ.eh, rfl, hwf.2.2.2.2.2.1, heo.2.1, heo.2.2⟩⟩)⟩

theorem decrypt_ok : RuleInvF Decrypt (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk : FactInv.inv (Fact.Store σ.device σ.H σ.key σ.lvl) tr :=
    hprems (Prem.persistent (LFact.user (Fact.Store σ.device σ.H σ.key σ.lvl))) (by simp [Decrypt])
  have hc : σ.c.Publishable tr := hprems (Prem.linear (LFact.In σ.c)) (by simp [Decrypt])
  refine ⟨by simp [eventInv_mkInstance, Decrypt, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Decrypt], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [Decrypt, List.mem_singleton] at ho
  subst ho
  have hko := keyOk_later hle hk.2.2.2
  have hc' := Bytes.Publishable.mono_fast _ _ _ hle hc
  have hiv : getIV(σ.c).Publishable tr' := app_publishable sig_known "getIV" _ (by simp [hc'])
  have htg : getTag(σ.c).Publishable tr' := app_publishable sig_known "getTag" _ (by simp [hc'])
  show (sdec_u(σ.key, getIV(σ.c), getTag(σ.c), σ.c)).Publishable tr'
  -- once a check failed, the key is publishable, and so is the output
  have hbad : badLabel.IsCorrupt tr'.erase → (sdec_u(σ.key, getIV(σ.c), getTag(σ.c), σ.c)).Publishable tr' :=
    fun hb => app_publishable sig_known "sdec_u" _ (by simp [key_pub hko hb, hiv, htg, hc'])
  by_cases hT : sdecSuc(σ.key, getIV(σ.c), getTag(σ.c), σ.c) = true()
  rotate_left
  · exact hbad ⟨j, Action.IsTrue _, hj _ (by simp [Decrypt]), hT⟩
  by_cases hE : getTag(σ.c) = ⟪pub "1", pub "none"⟫
  rotate_left
  · exact hbad ⟨j, Action.Eq _ _, hj _ (by simp [Decrypt]), hE⟩
  obtain ⟨n, a, m, hceq, -, ha, hmsg⟩ := check_shape hT
  rw [hmsg]
  rw [hceq] at hc'
  obtain ⟨hmi, -, -, hx⟩ := senc_inv hc'
  rcases hx with ⟨-, ⟨iv, -, hmf⟩ | ⟨iv, l, h, had, hfr, -⟩⟩ | ⟨hmp, -⟩
  · exact ⟨hmi, hmf⟩
  · -- a wrapping has the tag `<l, h>` with a fresh `h`, not `'none'`
    exfalso
    simp only [List.cons.injEq, and_true] at had
    rw [ha, had.2, hpair, hpair] at hE
    have he := (node_inj hE).2
    simp only [List.cons.injEq, and_true] at he
    rw [he.2, pub_not_fresh] at hfr
    cases hfr
  · exact hmp⟩

theorem unwrap_ok : RuleInvF Unwrap (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hel : (Unwrap.el σ fr).Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Integer (Unwrap.el σ fr)))) (by simp [Unwrap])
  have hd : σ.device.Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Device σ.device))) (by simp [Unwrap])
  have hw : FactInv.inv (Fact.Store σ.device σ.h σ.wk σ.wl) tr :=
    hprems (Prem.persistent (LFact.user (Fact.Store σ.device σ.h σ.wk σ.wl))) (by simp [Unwrap])
  have hc : σ.c.Publishable tr := hprems (Prem.linear (LFact.In σ.c)) (by simp [Unwrap])
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [Unwrap]⟩⟩
  · rw [eventInv_mkInstance]
    intro b hb
    simp only [Unwrap, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    -- `InitKey`: the checks hold, so the key was wrapped, with the handle and level of its creation
    intro hnv
    have hT : sdecSuc(σ.wk, getIV(σ.c), getTag(σ.c), σ.c) = true() :=
      Classical.byContradiction fun hT => hnv (Action.IsTrue _) (by simp [Unwrap]) hT
    obtain ⟨n, a, m, hceq, -, ha, hmsg⟩ := check_shape hT
    have hc0 := hc
    rw [hceq] at hc0
    obtain ⟨-, -, -, hx⟩ := senc_inv hc0
    rcases hx with ⟨-, ⟨iv, had, -⟩ | ⟨iv, l, h, had, -, -, hcr⟩⟩ | ⟨-, hwp⟩
    · exfalso
      simp only [List.cons.injEq, and_true] at had
      refine hnv (Action.Neq (Unwrap.el σ fr) (pub "1")) (by simp [Unwrap]) ?_
      show fst(getTag(σ.c)) = pub "1"
      rw [ha, had.2, hpair, app_fst]
    · by_cases hb : badLabel.IsCorrupt tr.erase
      · exact .inl hb
      · right; right
        simp only [List.cons.injEq, and_true] at had
        show created (sdec_u(σ.wk, getIV(σ.c), getTag(σ.c), σ.c)) (snd(getTag(σ.c))) (fst(getTag(σ.c))) tr
        rw [hmsg, ha, had.2, hpair, app_fst, app_snd]
        exact hcr hb
    · exact .inl (bad_of_pub hw.2.2.2 hwp)
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hwo := keyOk_later hle hw.2.2.2
  have hc' := Bytes.Publishable.mono_fast _ _ _ hle hc
  have hiv : getIV(σ.c).Publishable tr' := app_publishable sig_known "getIV" _ (by simp [hc'])
  have htg : getTag(σ.c).Publishable tr' := app_publishable sig_known "getTag" _ (by simp [hc'])
  have heh : (snd(getTag(σ.c))).Publishable tr' := app_publishable sig_known "snd" _ (by simp [htg])
  rule_concs Unwrap
  refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hd, heh, Bytes.Publishable.mono_fast _ _ _ hle hel, ?_⟩
  show keyOk (sdec_u(σ.wk, getIV(σ.c), getTag(σ.c), σ.c)) (snd(getTag(σ.c))) (fst(getTag(σ.c))) tr'
  by_cases hb : badLabel.IsCorrupt tr'.erase
  · exact keyOk_of_bad hb (app_publishable sig_known "sdec_u" _ (by simp [key_pub hwo hb, hiv, htg, hc']))
  have hT : sdecSuc(σ.wk, getIV(σ.c), getTag(σ.c), σ.c) = true() :=
    Classical.byContradiction fun hT => hb ⟨j, Action.IsTrue _, hj _ (by simp [Unwrap]), hT⟩
  obtain ⟨n, a, m, hceq, -, ha, hmsg⟩ := check_shape hT
  rw [hceq] at hc'
  obtain ⟨hmi, -, -, hx⟩ := senc_inv hc'
  rcases hx with ⟨-, ⟨iv, had, -⟩ | ⟨iv, l, h, had, -, hkl, hcr⟩⟩ | ⟨-, hwp⟩
  · exfalso
    simp only [List.cons.injEq, and_true] at had
    refine hb ⟨j, Action.Neq (Unwrap.el σ fr) (pub "1"), hj _ (by simp [Unwrap]), ?_⟩
    show fst(getTag(σ.c)) = pub "1"
    rw [ha, had.2, hpair, app_fst]
  · simp only [List.cons.injEq, and_true] at had
    rw [hmsg, ha, had.2, hpair, app_fst, app_snd]
    exact ⟨hmi, hkl, hcr⟩
  · exact absurd (bad_of_pub hwo hwp) hb⟩

theorem derive_ok : RuleInvF Derive (fun _ i => keyLabels i) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have hd : σ.device.Publishable tr :=
    hprems (Prem.persistent (LFact.user (Fact.Device σ.device))) (by simp [Derive])
  have hk : FactInv.inv (Fact.Store σ.device σ.h σ.k (Derive.l σ fr)) tr :=
    hprems (Prem.persistent (LFact.user (Fact.Store σ.device σ.h σ.k (Derive.l σ fr)))) (by simp [Derive])
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Derive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · intro _; exact .inr (.inl (by simp [Derive]))
    · trivial
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hko := keyOk_later hle hk.2.2.2
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have hr : (Derive.r fr).label tr' = badLabel := h0.2.1
  have hnh : (Derive.nh fr).Publishable tr' := pub_of_label h1.1 h1.2.1
  refine ⟨?_, ?_⟩
  · rule_concs Derive
    refine ⟨Bytes.Publishable.mono_fast _ _ _ hle hd, hnh, Bytes.Publishable.mono_fast _ _ _ hle hk.2.2.1,
      ?_, fun trL hL => ?_, fun _ => ⟨j, hj _ (by simp [Derive])⟩⟩
    · rw [hkdf]; exact kdf_inv hko.1 h0.1
    · rw [hkdf, kdf_label, hr]
      simp only [Label.isCorrupt_meet, Label.isCorrupt_pub, and_true]
      exact ⟨fun h => h.2, fun hb => ⟨(hko.2.1 trL hL).2 hb, hb⟩⟩
  · intro m hm
    simp only [Derive, List.mem_singleton] at hm
    subst hm
    exact hnh⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, one_ok⟩
  · exact ⟨_, suc_ok⟩
  · exact ⟨_, device_ok⟩
  · exact ⟨_, key_ok⟩
  · exact ⟨_, sharedKey_ok⟩
  · exact ⟨_, encrypt_ok⟩
  · exact ⟨_, wrap_ok⟩
  · exact ⟨_, decrypt_ok⟩
  · exact ⟨_, unwrap_ok⟩
  · exact ⟨_, derive_ok⟩

/-! ## A key is created once -/

section

variable {es : List (Entry Fact Action)}

theorem fresh_ne_node (t : Nat) (f : String) (args : List Bytes) : freshValue t 32 ≠ node f args := by
  intro e
  have h := bytes_disjoint.rnd_node f args
  rw [← e] at h
  simp [freshValue, BytesView.view?_pack] at h

/-- **The step that logged `CreateKey(k, h, l)`**: it logged no other `CreateKey(k, …)`, and `k` is its
    first fresh value (`Key`, `SharedKey`), or `kdf` of a value and its first fresh value (`Derive`). -/
theorem create_step (hes : ReachableE rules es) {x : Nat} {k h l : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.CreateKey k h l))) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ x = pre.length + r.nFresh ∧ 0 < r.nFresh ∧
      (∀ H L, ActionAt (build es) x (LAction.user (Action.CreateKey k H L)) → H = h ∧ L = l) ∧
      (k = freshValue (pre.length + 0) 32 ∨ ∃ a, k = node "kdf" [a, freshValue (pre.length + 0) 32]) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  refine ⟨pre, r, σ, hs, hstep, rfl, ?_⟩
  have hsame : ∀ H L, ActionAt (build es) (pre.length + r.nFresh) (LAction.user (Action.CreateKey k H L)) →
      Action.CreateKey k H L ∈ r.actions σ (freshVec pre.length r.nFresh) := by
    intro H L hy
    obtain ⟨ri', hri', hmem'⟩ := (actionAt_build trace_disjoint es _ _).1 hy
    rw [hri] at hri'
    simp only [Option.some.injEq, Entry.ev.injEq] at hri'
    subst hri'
    simpa [Rule.instAt, mkInstance] using hmem'
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [One, Suc, Device, Encrypt, Wrap, Decrypt, Unwrap] at hact; done)
  · simp only [Key, List.mem_cons, List.not_mem_nil, or_false, Action.CreateKey.injEq, reduceCtorEq,
      or_false] at hact
    obtain ⟨rfl, rfl, rfl⟩ := hact
    refine ⟨by decide, fun H L hy => ?_, .inl (hstep.fresh 0 (by decide))⟩
    have := hsame H L hy
    simp only [Key, List.mem_cons, List.not_mem_nil, or_false, Action.CreateKey.injEq, reduceCtorEq,
      or_false] at this
    exact ⟨this.2.1, this.2.2⟩
  · simp only [SharedKey, List.mem_cons, List.not_mem_nil, or_false, Action.CreateKey.injEq, reduceCtorEq,
      or_false] at hact
    obtain ⟨rfl, rfl, rfl⟩ := hact
    refine ⟨by decide, fun H L hy => ?_, .inl (hstep.fresh 0 (by decide))⟩
    have := hsame H L hy
    simp only [SharedKey, List.mem_cons, List.not_mem_nil, or_false, Action.CreateKey.injEq, reduceCtorEq,
      or_false] at this
    exact ⟨this.2.1, this.2.2⟩
  · simp only [Derive, List.mem_cons, List.not_mem_nil, or_false, Action.CreateKey.injEq, reduceCtorEq,
      false_or] at hact
    obtain ⟨rfl, rfl, rfl⟩ := hact
    refine ⟨by decide, fun H L hy => ?_, .inr ⟨σ.k, by rw [hkdf]; exact congrArg (fun x => node "kdf" [σ.k, x]) (hstep.fresh 0 (by decide))⟩⟩
    have := hsame H L hy
    simp only [Derive, List.mem_cons, List.not_mem_nil, or_false, Action.CreateKey.injEq, reduceCtorEq,
      false_or] at this
    exact ⟨this.2.1, this.2.2⟩

/-- **A key is created once**, with one handle and level. -/
theorem create_unique {tr : ExecTrace} (hr : tr.Reachable transition) {x y : Nat} {k h l H L : Bytes}
    (hx : ActionAt tr x (LAction.user (Action.CreateKey k h l)))
    (hy : ActionAt tr y (LAction.user (Action.CreateKey k H L))) : h = H ∧ l = L := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pre, r, σ, hs, hst, rfl, h0, huniq, hw⟩ := create_step hes hx
  obtain ⟨pre', r', σ', hs', hst', rfl, h0', -, hw'⟩ := create_step hes hy
  have hsame : pre.length = pre'.length ∧ r = r' := by
    rcases hw with hk | ⟨a, hk⟩ <;> rcases hw' with hk' | ⟨a', hk'⟩
    · obtain ⟨hp, hr, -⟩ := hst.fresh_unique rule_names_nodup hst' h0 h0' (hk.symm.trans hk')
      exact ⟨hp, hr⟩
    · exact absurd (hk.symm.trans hk') (fresh_ne_node _ _ _)
    · exact absurd (hk'.symm.trans hk) (fresh_ne_node _ _ _)
    · have he := (node_inj (hk.symm.trans hk')).2
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨hp, hr, -⟩ := hst.fresh_unique rule_names_nodup hst' h0 h0' he.2
      exact ⟨hp, hr⟩
  obtain ⟨hp, rfl⟩ := hsame
  obtain ⟨e1, e2⟩ := huniq H L (by rw [hp]; exact hy)
  exact ⟨e1.symm, e2.symm⟩

end

/-! ## The lemma -/

/-- **`Key_UniqueLevelandHandle`**, proven with Bob DyLean's methodology and origin reasoning, without
    hypotheses: the restrictions hold, so no check failed, and both `InitKey`s have the `CreateKey`
    of their key, handle and level; a key is created once. -/
theorem Key_UniqueLevelandHandle_proof : Key_UniqueLevelandHandle := by
  intro tr h _ hres d D k l L hh H i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have hnv : ∀ x a, ActionAt trP.erase x (LAction.user a) → ¬ Viol a := by
    intro x a hx hv
    cases a with
    | IsTrue y => exact hv (hres.2.2.1 y x hx)
    | Eq y z => exact hv (hres.2.2.2.1 y z x hx)
    | Neq y z => simp only [Viol] at hv; subst hv; exact hres.2.2.2.2.1 y x hx
    | _ => exact hv
  have hnb : ¬ badLabel.IsCorrupt trP.erase := fun ⟨x, a, hx, hv⟩ => hnv x a hx hv
  have hcr : ∀ {i d k h l}, ActionAt trP.erase i (LAction.user (Action.InitKey d k h l)) →
      ∃ x, ActionAt trP.erase x (LAction.user (Action.CreateKey k h l)) := by
    intro i d k h l hi
    obtain ⟨ri, hri, hmem, hI⟩ := act_inv hinv hi
    rcases hI (fun b hb => hnv i b ⟨ri, hri, hb⟩) with hb | hc | ⟨x, hx⟩
    · exact (hnb (badLabel.isCorrupt_mono _ _ (prefix_erase_le trP i) hb)).elim
    · exact ⟨i, ri, hri, hc⟩
    · exact ⟨x, actionAt_later (prefix_erase_le trP i) hx⟩
  obtain ⟨x, hx⟩ := hcr hi
  obtain ⟨y, hy⟩ := hcr hj
  obtain ⟨e1, e2⟩ := create_unique h hx hy
  exact ⟨e2, e1⟩

end PKCS11_aead.KeyProofs
