/-
  Design document §16 (D70): the lemma `secretSskD` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_SmHh_functional.spthy`, proven with Bob DyLean's
  methodology, without hypotheses. The long-term key of `X` (rule `publickeyinfrastructure`)
  has the label that is corrupt iff `X = 'S'`: the malicious server's key is published by `Setup`. The devices' keys are fresh values of
  `Setup` with the label `secret`; they sign the ballots, and the signature predicate allows any
  signature, but the keys themselves are only stored in the devices' states, so the attacker
  cannot know them.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.ThAletheaDVotSmHhF
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace aletheaD_vot_SmHh_functional

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := True
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of the long-term keys of `X`: corrupt iff `X` is the server `'S'`. -/
def ltkLabel (X : Bytes) : Label := Label.ofProp (X = pub "S")

/-- A long-term key of `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S _ _ m => m.Publishable tr
    | .Sec _ _ m => m.Publishable tr
    | .In_S _ _ m => m.Publishable tr
    | .Out_A _ m => m.Publishable tr
    | .Auth _ m => m.Publishable tr
    | .In_A _ m => m.Publishable tr
    | .Ltk X l => keyOf X l tr
    | .AgSt_D0 _ x => ∀ H S pkS sk, x = ⟪H, S, pkS, sk⟫ → pkS.Publishable tr ∧ sk.Invariant tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | exact lift3 hle h
      | exact fun H S pkS sk hx => (h H S pkS sk hx).imp (Bytes.Publishable.mono_fast _ _ _ hle)
          (Bytes.Invariant.mono_fast _ _ _ hle)
      | exact h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SecretKeyD k => k.Invariant tr ∧ k.label tr = Label.secret
    | .Randomness r => r.Invariant tr ∧ r.label tr = Label.secret
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsg (m k : Bytes) : sg(m, k) = node "sg" [m, k] := app_free sig_known rfl (by decide)

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- With the encryption predicate `False`, a publishable `encp(v, r, p)` has a publishable
    message `v`. -/
theorem encp_msg {tr : ProofTrace} {v r p : Bytes} (h : (node "encp" [v, r, p]).Publishable tr) :
    v.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_role (ρ := .penc) (by decide) (by decide)] at hi
  simp only [roleShape, invExtra] at hi
  have he := hi.2.1
  split at he
  · rcases he.2 with ⟨-, hf⟩ | hp
    · exact hf.elim
    · exact hp
  · exact he

/-- **An encryption `encp(v, r, p)` is publishable** if its vote `v` and key `p` are; its
    randomness `r` need not be (the label of an encryption is `pub`, and `decp` returns `v`). -/
theorem encp_pub {tr : ProofTrace} {v r p : Bytes} (hv : v.Publishable tr) (hr : r.Invariant tr)
    (hp : p.Publishable tr) : (node "encp" [v, r, p]).Publishable tr := by
  have hsh : shape "encp" [v, r, p] = .aenc v p := by
    rw [shape_role (ρ := .penc) (by decide) (by decide)]; rfl
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hv.1
    · exact hr
    · exact hp.1
  · rw [hsh]
    simp only [invExtra]
    refine ⟨?_, .inr hp⟩
    cases hk : pkKey? p with
    | some k =>
      have hpi := hp.1
      rw [pkKey?_some hk, node_Invariant] at hpi
      exact ⟨Bytes.wellFormed_of_invariant k tr (hpi.1 k (by simp)), .inr hv⟩
    | none => exact hv
  · rw [node_label]
    have : labelRule tr "encp" [v, r, p] (·.label tr) = Label.pub := by
      unfold labelRule
      rw [hsh]
      simp [destructors]
    rw [this]
    exact fun _ _ c => c

/-- A multiset union of publishable values is publishable. -/
theorem union_pub {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (app sig "union" args).Publishable tr := by
  unfold Tamarin.app
  simp only [show sig.multiset = true from rfl, Bool.true_and, decide_true, ↓reduceIte]
  exact mkUnion_publishable h

/-! ## The rules keep the invariant -/

theorem chanOutS_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem chanInS_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem chanOutA_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_A, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h' := Bytes.Publishable.mono_fast _ _ _ hle h
  refine ⟨fun c hc => by simp only [ChanOut_A, List.mem_singleton] at hc; subst hc; exact h', ?_⟩
  intro o ho
  simp only [ChanOut_A, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', h'])⟩

theorem chanInA_ok : RuleInv ChanIn_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Auth σ.A σ.x))) (by simp [ChanIn_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_A]⟩⟩
  intro c hc
  simp only [ChanIn_A, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem pki_ok : RuleInv publickeyinfrastructure (fun σ _ => (fun _ => ltkLabel σ.X, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [publickeyinfrastructure, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · trivial
  · intro o ho
    simp only [publickeyinfrastructure, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS
  have hS : keyOf (pub "S") σ.skS tr := hS
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact ⟨h0.1, h0.2.1⟩ | exact ⟨h1.1, h1.2.1⟩
  have hS' := lift3 hle hS
  have h0' := lift3 hle h0
  have h1' := lift3 hle h1
  have hskS : σ.skS.Publishable tr' := ⟨hS'.1, by rw [hS'.2.1]; exact fun _ _ _ => rfl⟩
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpk0 : pk(fr[0]).Publishable tr' := by rw [hpk]; exact pk_publishable h0'.1
  have hpk1 : pk(fr[1]).Publishable tr' := by rw [hpk]; exact pk_publishable h1'.1
  have hU : union(pk(fr[0]), pk(fr[1])).Publishable tr' :=
    union_pub (by simp [hpk0, hpk1])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | (intro H S pkS sk hx; obtain ⟨-, -, rfl, rfl⟩ := tuple4_inj hx; exact ⟨hpkS, h0'.1⟩)
      | (intro H S pkS sk hx; obtain ⟨-, -, rfl, rfl⟩ := tuple4_inj hx; exact ⟨hpkS, h1'.1⟩)
      | (intro sk p hx
         have := tuple_inj sig_known rfl (by simp) hx
         simp only [List.cons.injEq, and_true] at this
         rw [← this.1]
         exact hskS)
      | (refine tuple_pub (by simp) ?_
         simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
         exact ⟨pub_publishable _ _, hU⟩)
  · intro o ho
    simp only [Setup, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hskS, hU⟩⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], fun tr' _ _ _ => ⟨?_, by simp [H_1]⟩⟩
  intro c hc
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact isPub_publishable hwf.2.2.2 tr'⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫))) (by simp [D_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D σ.v))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hpkS, hsk⟩ := h1 σ.H σ.S σ.pkS σ.sskD rfl
  have hr0 := hfr 0 (by decide)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [D_1]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [D_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    exact ⟨hr0.1, hr0.2.1⟩
  have hr := lift3 hle hr0
  intro c hc
  simp only [D_1, List.mem_singleton] at hc
  subst hc
  show sg(encp(σ.v, _, σ.pkS), σ.sskD).Publishable tr'
  rw [hsg, app_free sig_known rfl (by decide)]
  refine recSig_publishable (by decide) (by decide) ?_ (Bytes.Invariant.mono_fast _ _ _ hle hsk) (.inl trivial)
  exact encp_pub (Bytes.Publishable.mono_fast _ _ _ hle h2) hr.1 (Bytes.Publishable.mono_fast _ _ _ hle hpkS)⟩

theorem h2_ok : RuleInv H_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H σ.b))) (by simp [H_2])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, H_2, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [H_2, List.mem_singleton] at hc
    subst hc
    trivial
  · intro o ho
    simp only [H_2, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "b", union(σ.ba, σ.bbb)⟫)) (by simp [BB])
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "bPrime", union(σ.bPrimea, σ.bPrimeb)⟫)) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "v", union(σ.va, σ.vb)⟫)) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "zkp", σ.p⟫)) (by simp [BB])
  simp only [Prem.fact, stateInv_In] at h0 h1 h2 h3
  have g0 := tuple_args_publishable sig_known rfl h0 (by simp)
  have g1 := tuple_args_publishable sig_known rfl h1 (by simp)
  have g2 := tuple_args_publishable sig_known rfl h2 (by simp)
  have g3 := tuple_args_publishable sig_known rfl h3 (by simp)
  refine ⟨by simp [eventInv_mkInstance, BB, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BB]⟩⟩
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact tuple_pub (by simp) (fun a ha => Bytes.Publishable.mono_fast _ _ _ hle (g0 a (List.mem_cons_of_mem _ ha)))
  · exact tuple_pub (by simp) (fun a ha => Bytes.Publishable.mono_fast _ _ _ hle (g1 a (List.mem_cons_of_mem _ ha)))
  · exact tuple_pub (by simp) (fun a ha => Bytes.Publishable.mono_fast _ _ _ hle (g2 a (List.mem_cons_of_mem _ ha)))
  · exact tuple_pub (by simp) (fun a ha => Bytes.Publishable.mono_fast _ _ _ hle (g3 a (List.mem_cons_of_mem _ ha)))⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, A_1, ActInv.inv], fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩⟩

theorem h3_ok : RuleInv H_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_3, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_3], by simp [H_3]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutS_ok⟩
  · exact ⟨_, chanInS_ok⟩
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, d1_ok⟩
  · exact ⟨_, h2_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, a1_ok⟩
  · exact ⟨_, h3_ok⟩

/-! ## The lemma -/

/-- **`secretSskD`**, proven with Bob DyLean's methodology: a known device key would have a
    corrupt label, but its label is `secret`. -/
theorem secretSskD_proof : secretSskD := by
  intro tr h _ _ sskD i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkj, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkj),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact Label.not_isCorrupt_secret _ hc

/-- **`secretRandomness`**, proven with Bob DyLean's methodology: the randomness of the
    device's encryption has the label `secret` (an encryption is publishable without it). -/
theorem secretRandomness_proof : secretRandomness := by
  intro tr h _ _ r i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkj, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkj),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact Label.not_isCorrupt_secret _ hc

end aletheaD_vot_SmHh_functional

