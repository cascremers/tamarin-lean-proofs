/-
  Design document §16 (D70): the lemma `secretSskD` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_ShHm.spthy`, proven with Bob DyLean's
  methodology, without hypotheses. The long-term key of `X` (rule `publickeyinfrastructure`)
  has the label that is corrupt iff `X = 'S'`: the server is honest, but no lemma needs its key to be secret. The voter's device `'D1'` signs its
  ballots with `sskD1`, and the signature predicate allows any signature; `sskD1` itself is
  only stored in the device's state, so a known `sskD1` would make `'D1' = 'S'`.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_ShHm.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace aletheaDR_ShHm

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
    | .Out_IR_HP _ _ m => m.Publishable tr
    | .In_IR_HP _ _ m => m.Publishable tr
    | .Out_IR_PS _ _ m => m.Publishable tr
    | .In_IR_PS _ _ m => m.Publishable tr
    | .Out_IR_SP _ _ m => m.Publishable tr
    | .In_IR_SP _ _ m => m.Publishable tr
    | .Out_IR_PH _ _ m => m.Publishable tr
    | .In_IR_PH _ _ m => m.Publishable tr
    | .Out_A _ m => m.Publishable tr
    | .Auth _ m => m.Publishable tr
    | .In_A _ m => m.Publishable tr
    | .Ltk X l => keyOf X l tr
    | .AgSt_D0 _ x => ∀ H S pkS sk, x = ⟪H, S, pkS, sk⟫ → pkS.Publishable tr ∧ sk.Invariant tr
    | .AgSt_S0 _ x => ∀ sk p, x = ⟪sk, p⟫ → sk.Publishable tr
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
      | exact fun sk p hx => Bytes.Publishable.mono_fast _ _ _ hle (h sk p hx)
      | exact h

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SecretKeyD k => k.Invariant tr ∧ k.label tr = ltkLabel (pub "D1")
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

theorem chanoutirhp_ok : RuleInv ChanOut_IR_HP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_HP σ.A σ.B σ.m))) (by simp [ChanOut_IR_HP])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_HP, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_HP], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_HP, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirhp_ok : RuleInv ChanIn_IR_HP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_HP])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_HP, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_HP]⟩⟩
  intro c hc
  simp only [ChanIn_IR_HP, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanoutirps_ok : RuleInv ChanOut_IR_PS (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_PS σ.A σ.B σ.m))) (by simp [ChanOut_IR_PS])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_PS, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_PS], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_PS, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirps_ok : RuleInv ChanIn_IR_PS (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_PS])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_PS, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_PS]⟩⟩
  intro c hc
  simp only [ChanIn_IR_PS, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanoutirsp_ok : RuleInv ChanOut_IR_SP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_SP σ.A σ.B σ.m))) (by simp [ChanOut_IR_SP])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_SP, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_SP], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_SP, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirsp_ok : RuleInv ChanIn_IR_SP (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_SP])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_SP, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_SP]⟩⟩
  intro c hc
  simp only [ChanIn_IR_SP, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem chanoutirph_ok : RuleInv ChanOut_IR_PH (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_IR_PH σ.A σ.B σ.m))) (by simp [ChanOut_IR_PH])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_IR_PH, ActInv.inv], fun tr' hle _ _ => ⟨by simp [ChanOut_IR_PH], ?_⟩⟩
  intro o ho
  simp only [ChanOut_IR_PH, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr',
    Bytes.Publishable.mono_fast _ _ _ hle h])⟩

theorem chaninirph_ok : RuleInv ChanIn_IR_PH (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.m⟫)) (by simp [ChanIn_IR_PH])
  simp only [Prem.fact, stateInv_In] at h
  have hm := tuple_args_publishable sig_known rfl h (by simp) σ.m (by simp)
  refine ⟨by simp [eventInv_mkInstance, ChanIn_IR_PH, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_IR_PH]⟩⟩
  intro c hc
  simp only [ChanIn_IR_PH, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle hm⟩

theorem fakeEvidence_ok : RuleInv fakeEvidence (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, fakeEvidence, ActInv.inv], fun _ _ _ _ => ⟨by simp [fakeEvidence], by simp [fakeEvidence]⟩⟩⟩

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

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  have hD := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "D1") σ.sskD1))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS hD
  have hS : keyOf (pub "S") σ.skS tr := hS
  have hD : keyOf (pub "D1") σ.sskD1 tr := hD
  refine ⟨?_, fun tr' hle _ _ => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact ⟨hD.1, hD.2.1⟩
  have hS' := lift3 hle hS
  have hD' := lift3 hle hD
  have hskS : σ.skS.Publishable tr' := ⟨hS'.1, by rw [hS'.2.1]; exact fun _ _ _ => rfl⟩
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpkD : pk(σ.sskD1).Publishable tr' := by rw [hpk]; exact pk_publishable hD'.1
  have hH0 : ⟪pub "D1", pub "P", pub "BB", σ.v1⟫.Publishable tr' :=
    tuple_pub (by simp) (by simp [pub_publishable, isPub_publishable hwf.2.2 tr'])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | trivial
      | (intro H S pkS sk hx; obtain ⟨-, -, rfl, rfl⟩ := tuple4_inj hx; exact ⟨hpkS, hD'.1⟩)
      | (intro sk p hx
         have := tuple_inj sig_known rfl (by simp) hx
         simp only [List.cons.injEq, and_true] at this
         rw [← this.1]
         exact hskS)
      | exact tuple_pub (by simp) (by simp [pub_publishable, hpkS, hpkD])
  · intro o ho
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl
    all_goals exact tuple_pub (by simp) (by simp [pub_publishable, hH0])⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫))) (by simp [D_1])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.H, σ.D, σ.v⟫)) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have hv := tuple_args_publishable sig_known rfl h2 (by simp) σ.v (by simp)
  obtain ⟨hpkS, hsk⟩ := h1 σ.H σ.S σ.pkS σ.sskD rfl
  refine ⟨by simp [eventInv_mkInstance, D_1, ActInv.inv], fun tr' hle _ _ => ⟨by simp [D_1], ?_⟩⟩
  have hr := lift3 hle (hfr 0 (by decide))
  intro o ho
  simp only [D_1, List.mem_singleton] at ho
  subst ho
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨isPub_publishable hwf.1 tr', isPub_publishable hwf.2.1 tr', ?_⟩
  rw [hsg, app_free sig_known rfl (by decide)]
  refine recSig_publishable (by decide) (by decide) ?_ (Bytes.Invariant.mono_fast _ _ _ hle hsk) (.inl trivial)
  refine node_publishable ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨Bytes.Publishable.mono_fast _ _ _ hle hv, pub_label hr.1 hr.2.1,
    Bytes.Publishable.mono_fast _ _ _ hle hpkS⟩⟩

theorem p_ok : RuleInv P (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IR_HP σ.H σ.P σ.b))) (by simp [P])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, P, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [P]⟩⟩
  intro c hc
  simp only [P, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem p2_ok : RuleInv P_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_IR_SP σ.S σ.P σ.c))) (by simp [P_2])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, P_2, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [P_2]⟩⟩
  intro c hc
  simp only [P_2, List.mem_singleton] at hc
  subst hc
  exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem s1a_ok : RuleInv S_1a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S ⟪σ.skS, pk(σ.sskDa)⟫))) (by simp [S_1a])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_IR_PS σ.P σ.S
    sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa)))) (by simp [S_1a])
  simp only [Prem.fact, stateInv_user] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, S_1a, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [S_1a]⟩⟩
  have hsk := Bytes.Publishable.mono_fast _ _ _ hle (h1 σ.skS _ rfl)
  have hb := Bytes.Publishable.mono_fast _ _ _ hle h2
  have he : encp(σ.va, σ.ra, pk(σ.skS)).Publishable tr' := by
    have hb' := hb
    rw [hsg] at hb'
    exact (recSig_inv (by decide) (by decide) hb').1
  have hva : σ.va.Publishable tr' := by
    have he' := he
    rw [app_free sig_known rfl (by decide)] at he'
    exact encp_msg he'
  have hz : zkp(⟪encp(σ.va, σ.ra, pk(σ.skS))⟫, ⟪σ.va⟫,
      σ.skS).Publishable tr' := by
    rw [app_free sig_known rfl (by decide)]
    refine node_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨tuple_pub (by simp) (by simp [he]), tuple_pub (by simp) (by simp [hva]), hsk⟩
  intro c hc
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · show sg(sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa), σ.skS).Publishable tr'
    rw [hsg (app sig "sg" _) σ.skS]
    exact recSig_publishable (by decide) (by decide) hb hsk.1 (.inl trivial)
  · exact tuple_pub (by simp) (by simp [pub_publishable, hb])
  · exact tuple_pub (by simp) (by simp [pub_publishable, he])
  · exact tuple_pub (by simp) (by simp [pub_publishable, hva])
  · exact tuple_pub (by simp) (by simp [pub_publishable, hz])⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "b", σ.ba⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bPrime", σ.bPrimea⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "v", σ.va⟫))) (by simp [BB])
  have h4 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "zkp", σ.p⟫))) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3 h4
  refine ⟨by simp [eventInv_mkInstance, BB, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BB]⟩⟩
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact Bytes.Publishable.mono_fast _ _ _ hle h1
  · exact Bytes.Publishable.mono_fast _ _ _ hle h2
  · exact Bytes.Publishable.mono_fast _ _ _ hle h3
  · exact Bytes.Publishable.mono_fast _ _ _ hle h4⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, A_1, ActInv.inv], fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutS_ok⟩
  · exact ⟨_, chanInS_ok⟩
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, chanoutirhp_ok⟩
  · exact ⟨_, chaninirhp_ok⟩
  · exact ⟨_, chanoutirps_ok⟩
  · exact ⟨_, chaninirps_ok⟩
  · exact ⟨_, chanoutirsp_ok⟩
  · exact ⟨_, chaninirsp_ok⟩
  · exact ⟨_, chanoutirph_ok⟩
  · exact ⟨_, chaninirph_ok⟩
  · exact ⟨_, fakeEvidence_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, d1_ok⟩
  · exact ⟨_, p_ok⟩
  · exact ⟨_, s1a_ok⟩
  · exact ⟨_, p2_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, a1_ok⟩

/-! ## The lemma -/

/-- **`secretSskD`**, proven with Bob DyLean's methodology: a known `sskD1` has a corrupt
    label, `ltkLabel 'D1'`, so `'D1' = 'S'`. -/
theorem secretSskD_proof : secretSskD := by
  intro tr h _ _ sskD i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkj, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkj),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact pub_ne (by decide) hc

end aletheaDR_ShHm

