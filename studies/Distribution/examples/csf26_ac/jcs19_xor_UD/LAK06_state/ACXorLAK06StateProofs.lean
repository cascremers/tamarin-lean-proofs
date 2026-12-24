/-
  Design document §14 item 38 (D204, D205): `helpingStackHash` and `helpingUpdateKey` of
  `examples/csf26-ac/jcs19-xor-UD/LAK06_state.spthy`, the copy whose exclusive or is the user-defined AC
  symbol `xorr` with unit `zeroo`, with Bob DyLean's labels: the proof of
  `TamarinTestsAlt5/XorLAK06StateCsf18Proofs.lean` ported (a sum of `xorr` is a generic node,
  `mkAC_Invariant`; the `_ac` proof setup; the original's `let`s `acceptreaderNew.x` and `acceptreaderOld.x`
  defined, written out as the printed rules have them). Every `TamarinTestsAlt*` library already has a theory
  named `LAK06_state`, so this copy is in `TamarinTests5G`, whose modules are built on their own and never
  imported together. The original's description follows.
-/
/-
  Design document §16: the lemmas `helpingStackHash` and `helpingUpdateKey` of `examples/csf18-xor/LAK06_state.spthy`, a copy of
  `examples/features/xor/LAK06_state.spthy` (the paper's copy, whose lemmas differ only in their attributes), proven as for `LAK06_state`
  (`TamarinTests/XorLAK06StateProofs.lean`), without hypotheses.

  No secret is needed: every fresh value has the public label and every hash is publishable (the
  hash predicate holds of every value). The invariant is that the stored keys (`TagK`, `ReaderK`,
  `TagState1`) are hashes: `setup` stores `h(~k)` and `h(h(~k))`, and the updates store `h(k)`.
  The actions `Key` and `Update` name a stored key or a hash. For `helpingUpdateKey`, each stored
  key also carries the `Update` that was logged for it (in the step that stored it, or before), and
  `Key(k, r)` names a stored key whose `Update(k, r)` came before.
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06_state.ACXorLAK06State
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace LAK06_state

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred _ _ := True

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A hash. -/
def IsHash (k : Bytes) : Prop := ∃ k0, k = h(k0)

/-- A stored key: a hash with the invariant. -/
def key (k : Bytes) (tr : ProofTrace) : Prop := k.Invariant tr ∧ IsHash k

theorem key_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : key k tr1) : key k tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, h.2⟩

/-- `Update(k, r)` was logged. -/
def upd (k r : Bytes) (tr : ExecTrace) : Prop := ∃ j, ActionAt tr j (LAction.user (Action.Update k r))

theorem upd_later {k r : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : upd k r tr1.erase) :
    upd k r tr2.erase := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, actionAt_later (Trace.erase.mono tr1 tr2 hle) hj⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .ReaderK _ k0 k => key k0 tr ∧ key k tr ∧ upd k0 (pub "R1") tr.erase ∧ upd k (pub "R2") tr.erase
    | .TagK _ k => key k tr ∧ upd k (pub "T") tr.erase
    | .ReaderState1 _ r0 => r0.Invariant tr
    | .TagState1 _ k r1 r0 _ => key k tr ∧ r1.Invariant tr ∧ r0.Invariant tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | ReaderK _ k0 k =>
      exact ⟨key_later hle h.1, key_later hle h.2.1, upd_later hle h.2.2.1, upd_later hle h.2.2.2⟩
    | TagK _ k => exact ⟨key_later hle h.1, upd_later hle h.2⟩
    | ReaderState1 _ r0 => exact Bytes.Invariant.mono_fast _ _ _ hle h
    | TagState1 _ k r1 r0 _ =>
      exact ⟨key_later hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
        Bytes.Invariant.mono_fast _ _ _ hle h.2.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Key k r => IsHash k ∧ upd k r tr.erase
    | .Update k _ => IsHash k
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

theorem hh (x : Bytes) : h(x) = node "h" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- Every hash of a value with the invariant is publishable. -/
theorem h_pub {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (h(x)).Publishable tr := by
  rw [hh]; exact hash_publishable hx trivial trivial

theorem h_key {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : key (h(x)) tr :=
  ⟨(h_pub hx).1, x, rfl⟩

/-! ## Sums of values with the invariant -/

/-- The user exclusive or `xorr` of values with the invariant has the invariant (`mkAC_Invariant`). -/
theorem xorr_Invariant {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Invariant tr) :
    (app sig "xorr" args).Invariant tr := by
  have hs : sig.acSym? "xorr" = some { name := "xorr", unit := some "zeroo" } := by decide
  rw [(app_acSym sig_knownAC hs args).2]
  obtain ⟨hunit, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (List.mem_of_find?_eq_some hs)
  exact mkAC_Invariant hres hrole hpriv hunit h

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xorr(a, b)).Invariant tr :=
  xorr_Invariant (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-! The `let`s of the original rules, which the printed rules write out (`@[simp]`). -/

@[simp] def acceptreaderNew.x (σ : acceptreaderNew.Vars) (_ : Vector Bytes acceptreaderNew.nFresh) : Bytes :=
  h(xorr(xorr(σ.r0, σ.k), σ.r1))
@[simp] def acceptreaderOld.x (σ : acceptreaderOld.Vars) (_ : Vector Bytes acceptreaderOld.nFresh) : Bytes :=
  h(xorr(xorr(σ.r0, σ.k0), σ.r1))

/-! ## The rules keep the invariant -/

theorem setup_ok : RuleInvF setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    have hk := hfr 0 (by decide)
    refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [setup]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · trivial
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · trivial
    · have hk' := (lift3 hle hk).1
      obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
      intro c hc
      simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · exact ⟨h_key hk', h_key (h_pub hk').1, ⟨j, hj _ (by simp [setup])⟩, ⟨j, hj _ (by simp [setup])⟩⟩
      · exact ⟨h_key (h_pub hk').1, ⟨j, hj _ (by simp [setup])⟩⟩⟩

theorem initiatereader_ok : RuleInvF initiatereader (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    have h0 := hfr 0 (by decide)
    refine ⟨by simp [eventInv_mkInstance, initiatereader, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [initiatereader, List.mem_singleton] at hc
      subst hc
      exact (lift3 hle h0).1
    · intro o ho
      simp only [initiatereader, List.mem_singleton] at ho
      subst ho
      have h0' := lift3 hle h0
      exact pub_label h0'.1 h0'.2.1⟩

theorem tag1_ok : RuleInvF tag1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.TagK σ.id σ.k))) (by simp [tag1])
    have h2 := hprems (Prem.linear (LFact.In σ.r0)) (by simp [tag1])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : key σ.k tr ∧ upd σ.k (pub "T") tr.erase := h1
    have h0 := hfr 0 (by decide)
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [tag1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · trivial
      · exact ⟨h1.1.2, h1.2⟩
      · trivial
    · have hk := key_later hle h1.1
      have h0' := (lift3 hle h0).1
      have hr0 := (Bytes.Publishable.mono_fast _ _ _ hle h2).1
      intro c hc
      simp only [tag1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨hk, h0', hr0⟩
      · exact ⟨hk, upd_later hle h1.2⟩
    · intro o ho
      simp only [tag1, List.mem_singleton] at ho
      subst ho
      have h0' := lift3 hle h0
      have hk := key_later hle h1.1
      have hr0 := Bytes.Publishable.mono_fast _ _ _ hle h2
      refine tuple_pub (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_label h0'.1 h0'.2.1, h_pub (xor_Invariant (xor_Invariant h0'.1 hk.1) hr0.1)⟩⟩

theorem acceptreaderNew_ok : RuleInvF acceptreaderNew (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.ReaderState1 σ.id σ.r0))) (by simp [acceptreaderNew])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.r1, acceptreaderNew.x σ fr⟫)) (by simp [acceptreaderNew])
    have h3 := hprems (Prem.linear (LFact.user (Fact.ReaderK σ.id σ.k0 σ.k))) (by simp [acceptreaderNew])
    simp only [Prem.fact, stateInv_user] at h1 h3
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.r0.Invariant tr := h1
    have h3 : key σ.k0 tr ∧ key σ.k tr ∧ upd σ.k0 (pub "R1") tr.erase ∧ upd σ.k (pub "R2") tr.erase := h3
    refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [acceptreaderNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · exact ⟨h3.1.2, h3.2.2.1⟩
      · exact ⟨h3.2.1.2, h3.2.2.2⟩
      · exact h3.2.1.2
      · exact ⟨_, rfl⟩
      · trivial
    · have hk := key_later hle h3.2.1
      obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
      intro c hc
      simp only [acceptreaderNew, List.mem_singleton] at hc
      subst hc
      exact ⟨hk, h_key hk.1, ⟨j, hj _ (by simp [acceptreaderNew])⟩, ⟨j, hj _ (by simp [acceptreaderNew])⟩⟩
    · intro o ho
      simp only [acceptreaderNew, List.mem_singleton] at ho
      subst ho
      have hk := key_later hle h3.2.1
      have hr0 := Bytes.Invariant.mono_fast _ _ _ hle h1
      have hm := Bytes.Publishable.mono_fast _ _ _ hle h2
      have hx := tuple_args_publishableAC sig_knownAC rfl hm (by simp) (acceptreaderNew.x σ fr) (by simp)
      exact h_pub (xor_Invariant (xor_Invariant hr0 hk.1) hx.1)⟩

theorem acceptreaderOld_ok : RuleInvF acceptreaderOld (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.ReaderState1 σ.id σ.r0))) (by simp [acceptreaderOld])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.r1, acceptreaderOld.x σ fr⟫)) (by simp [acceptreaderOld])
    have h3 := hprems (Prem.linear (LFact.user (Fact.ReaderK σ.id σ.k0 σ.k))) (by simp [acceptreaderOld])
    simp only [Prem.fact, stateInv_user] at h1 h3
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.r0.Invariant tr := h1
    have h3 : key σ.k0 tr ∧ key σ.k tr ∧ upd σ.k0 (pub "R1") tr.erase ∧ upd σ.k (pub "R2") tr.erase := h3
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [acceptreaderOld, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · exact ⟨h3.1.2, h3.2.2.1⟩
      · exact ⟨h3.2.1.2, h3.2.2.2⟩
      · trivial
    · intro c hc
      simp only [acceptreaderOld, List.mem_singleton] at hc
      subst hc
      exact ⟨key_later hle h3.1, key_later hle h3.2.1, upd_later hle h3.2.2.1, upd_later hle h3.2.2.2⟩
    · intro o ho
      simp only [acceptreaderOld, List.mem_singleton] at ho
      subst ho
      have hk := key_later hle h3.1
      have hr0 := Bytes.Invariant.mono_fast _ _ _ hle h1
      have hm := Bytes.Publishable.mono_fast _ _ _ hle h2
      have hx := tuple_args_publishableAC sig_knownAC rfl hm (by simp) (acceptreaderOld.x σ fr) (by simp)
      exact h_pub (xor_Invariant (xor_Invariant hr0 hk.1) hx.1)⟩

theorem accepttag_ok : RuleInvF accepttag (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h3 := hprems (Prem.linear (LFact.user (Fact.TagK σ.id σ.k))) (by simp [accepttag])
    simp only [Prem.fact, stateInv_user] at h3
    have h3 : key σ.k tr ∧ upd σ.k (pub "T") tr.erase := h3
    refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [accepttag]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [accepttag, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · exact ⟨h3.1.2, h3.2⟩
      · exact ⟨_, rfl⟩
    · obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
      intro c hc
      simp only [accepttag, List.mem_singleton] at hc
      subst hc
      exact ⟨h_key (key_later hle h3.1).1, ⟨j, hj _ (by simp [accepttag])⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, initiatereader_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, acceptreaderNew_ok⟩
  · exact ⟨_, acceptreaderOld_ok⟩
  · exact ⟨_, accepttag_ok⟩

/-! ## The lemma -/

/-- **`helpingStackHash`**, proven with Bob DyLean's methodology: the keys of `Key` and `Update`
    are hashes, by the action invariant. -/
theorem helpingStackHash_proof : helpingStackHash := by
  intro tr h _ _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  refine ⟨fun k r i hi => ?_, fun k r i hi => ?_⟩
  · obtain ⟨ri, -, -, hk⟩ := act_inv hinv hi
    exact hk.1
  · obtain ⟨ri, -, -, hk⟩ := act_inv hinv hi
    exact hk

/-- **`helpingUpdateKey`**, proven with Bob DyLean's methodology: `Key(k, r)` names a stored key,
    whose `Update(k, r)` was logged before (the action invariant). -/
theorem helpingUpdateKey_proof : helpingUpdateKey := by
  intro tr h _ _ k r i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, -, -, hk⟩ := act_inv hinv hi
  obtain ⟨j, hj⟩ := hk.2
  rw [Trace.erase_prefix] at hj
  obtain ⟨hji, hj'⟩ := actionAt_prefix hj
  exact ⟨j, hj', hji⟩

end LAK06_state
