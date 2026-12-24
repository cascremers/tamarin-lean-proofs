/-
  Design document §14 item 38 (D204, D205): `helpingSecrecy` of
  `examples/csf26-ac/jcs19-xor-UD/LAK06.spthy`, the copy whose exclusive or is the user-defined AC symbol
  `xorr` with unit `zeroo` (`xorr/2 [AC]` with the equations of an exclusive or), with Bob DyLean's labels:
  the proof of `Distribution/examples/csf18_xor/LAK06/XorLAK06Proofs.lean` ported, with the label theory for user AC symbols
  (`TamarinDyLean/ProtocolProofs/ACLabels.lean`: a sum of `xorr` is a generic node, the meet of its elements' labels, as
  the builtin `xor` without pads; `mkAC_Invariant`; the `_ac` proof setup). The printed rules' flat sums
  (`xorr(~k, ~r1, r0)`) are nested binary sums in the generated theory. The original's description follows.
-/
/-
  Design document §16: the lemma `helpingSecrecy` of `examples/features/xor/LAK06.spthy`, an RFID
  protocol with exclusive or, proven with Bob DyLean's methodology, without hypotheses.

  The key of `setup` is secret. The protocol sends it only inside hashes of sums
  (`h(r0 ⊕ r1 ⊕ k)` and `h(h(…) ⊕ k ⊕ r0)`), and every hash is publishable (the hash predicate
  holds of every value), so the attacker never learns the key: a sum is a generic node, whose
  label is the meet of its elements' labels.
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace LAK06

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

/-- The key of `setup`. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k => ltk k tr
    | .Tag k => ltk k tr
    | .ReaderState1 k r0 => ltk k tr ∧ r0.Invariant tr
    | .TagState1 k r1 r0 => ltk k tr ∧ r1.Invariant tr ∧ r0.Invariant tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k => exact lift3 hle h
    | Tag k => exact lift3 hle h
    | ReaderState1 k r0 => exact ⟨lift3 hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2⟩
    | TagState1 k r1 r0 =>
      exact ⟨lift3 hle h.1, Bytes.Invariant.mono_fast _ _ _ hle h.2.1,
        Bytes.Invariant.mono_fast _ _ _ hle h.2.2⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Create k => k.Invariant tr ∧ k.label tr = Label.secret
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

theorem hh (x : Bytes) : h(x) = node "h" [x] := TamarinDyLean.app_of_freeSym sig (by decide) [x]

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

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

/-! ## The rules keep the invariant -/

theorem setup_ok : RuleInvF setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    have h0 := hfr 0 (by decide)
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [setup]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · trivial
      · exact ⟨h0.1, h0.2.1⟩
    · have h0' := lift3 hle h0
      intro c hc
      simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h0'
      · exact h0'⟩

theorem initiatereader_ok : RuleInvF initiatereader (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Reader σ.k))) (by simp [initiatereader])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : ltk σ.k tr := h1
    have h0 := hfr 0 (by decide)
    refine ⟨by simp [eventInv_mkInstance, initiatereader, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [initiatereader, List.mem_singleton] at hc
      subst hc
      exact ⟨lift3 hle h1, (lift3 hle h0).1⟩
    · intro o ho
      simp only [initiatereader, List.mem_singleton] at ho
      subst ho
      have h0' := lift3 hle h0
      exact pub_label h0'.1 h0'.2.1⟩

theorem tag1_ok : RuleInvF tag1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Tag σ.k))) (by simp [tag1])
    have h2 := hprems (Prem.linear (LFact.In σ.r0)) (by simp [tag1])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : ltk σ.k tr := h1
    have h0 := hfr 0 (by decide)
    refine ⟨by simp [eventInv_mkInstance, tag1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [tag1, List.mem_singleton] at hc
      subst hc
      exact ⟨lift3 hle h1, (lift3 hle h0).1, (Bytes.Publishable.mono_fast _ _ _ hle h2).1⟩
    · intro o ho
      simp only [tag1, List.mem_singleton] at ho
      subst ho
      have h0' := lift3 hle h0
      have hk := lift3 hle h1
      have hr0 := Bytes.Publishable.mono_fast _ _ _ hle h2
      refine tuple_pub (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨pub_label h0'.1 h0'.2.1, ?_⟩
      rw [hh]
      exact hash_publishable (xor_Invariant (xor_Invariant hk.1 h0'.1) hr0.1) trivial trivial⟩

theorem acceptreader_ok : RuleInvF acceptreader (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.ReaderState1 σ.k σ.r0))) (by simp [acceptreader])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.r1, h(xorr(xorr(σ.k, σ.r0), σ.r1))⟫)) (by simp [acceptreader])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : ltk σ.k tr ∧ σ.r0.Invariant tr := h1
    refine ⟨by simp [eventInv_mkInstance, acceptreader, ActInv.inv], fun tr' hle _ _ => ⟨by simp [acceptreader], ?_⟩⟩
    intro o ho
    simp only [acceptreader, List.mem_singleton] at ho
    subst ho
    have hk := lift3 hle h1.1
    have hr0 := Bytes.Invariant.mono_fast _ _ _ hle h1.2
    have hm := Bytes.Publishable.mono_fast _ _ _ hle h2
    have hh0 := tuple_args_publishableAC sig_knownAC rfl hm (by simp) (h(xorr(xorr(σ.k, σ.r0), σ.r1))) (by simp)
    rw [hh]
    exact hash_publishable (xor_Invariant (xor_Invariant hk.1 hr0) hh0.1) trivial trivial⟩

theorem accepttag_ok : RuleInvF accepttag (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ _
    exact ⟨by simp [eventInv_mkInstance, accepttag, ActInv.inv],
      fun _ _ _ _ => ⟨by simp [accepttag], by simp [accepttag]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, initiatereader_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, acceptreader_ok⟩
  · exact ⟨_, accepttag_ok⟩

/-! ## The lemma -/

/-- **`helpingSecrecy`**, proven with Bob DyLean's methodology: the key of `Create(k)` has the
    secret label, and a value the attacker knows has a corrupt one. -/
theorem helpingSecrecy_proof : helpingSecrecy := by
  intro tr h _ _ k i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkd, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkd),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact Label.not_isCorrupt_secret _ hc

end LAK06
