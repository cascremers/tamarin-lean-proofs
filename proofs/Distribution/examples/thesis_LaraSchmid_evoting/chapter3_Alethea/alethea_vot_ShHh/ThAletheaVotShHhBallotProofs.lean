/-
  Design document §16 (D70, D81): the lemma `ballotsFromVoters` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_ShHh.spthy`, proven with Bob
  DyLean's methodology, without hypotheses (as for `aletheaD_vot_ShHh` in
  `ThAletheaDVotShHhEligProofs`).

  The device keys are hashes `h(<'H1', ~x1>)`, `h(<'H2', ~x2>)` of secret fresh values of `Setup`, so
  they have no usage of their own; the signature predicate sees the key (`signPredK`, design document
  §17 item 8): a ballot `sg(m, k)` under a device key `h(<H, x>)` was made public by a voter's `H_2`
  step, which logged `Comm_H_ballot(H', S, sg(m, k))`. The device's ballot travels to the voter over
  the secure channel without being publishable; the voter's step makes it public. The server's
  state holds the union of the two device keys, so the keys `sskDa`, `sskDb` of its pattern are the
  device keys (`union2_eq`, the witnesses are normal), whose hashes are secret: a publishable ballot
  under them satisfies the signature predicate.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_ShHh.Theory
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace alethea_vot_ShHh

namespace Ballot

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels and predicates -/

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  signPredK k _ m tr := ∀ H x, k = h(⟪H, x⟫) →
    ∃ Hc S j, ActionAt tr.erase j (LAction.user (Action.Comm_H_ballot Hc S sg(m, k)))
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  signPredK_later := .inr (by
    intro _ _ _ k u m tr1 tr2 _ _ hle h H x hk
    obtain ⟨Hc, S, j, hj⟩ := h H x hk
    exact ⟨Hc, S, j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The device key `k = h(<H, x>)` of the voter `H`: `x` is a secret value. -/
def devKey (k H : Bytes) (tr : ProofTrace) : Prop :=
  ∃ x, k = h(⟪H, x⟫) ∧ isPub H = true ∧ x.Invariant tr ∧ x.label tr = Label.secret


/-- The label of the long-term keys of `X`: corrupt iff `X` is the server `'S'`. -/
def ltkLabel (X : Bytes) : Label := Label.ofProp (X = pub "S")

/-- A long-term key of `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage Usage.nothing tr

theorem devKey_later {k H : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : devKey k H tr1) :
    devKey k H tr2 := by
  obtain ⟨x, hk, hH, hi, hl⟩ := h
  exact ⟨x, hk, hH, Bytes.Invariant.mono_fast _ _ _ hle hi,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hi)]; exact hl⟩

def isVoter (H : Bytes) : Prop := H = pub "H1" ∨ H = pub "H2"

/-- A message `x` on the secure channel from `A` to `B`: publishable; or, from a device, a ballot
    `sg(m, k)` under a device key, with a publishable `m`. -/
def chanS (A x : Bytes) (tr : ProofTrace) : Prop :=
  x.Publishable tr ∨ ((A = pub "D1" ∨ A = pub "D2") ∧ ∃ m k H, x = sg(m, k) ∧ m.Publishable tr ∧ devKey k H tr)

theorem chanS_later {A x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanS A x tr1) :
    chanS A x tr2 := by
  rcases h with h | ⟨hA, m, k, H, hx, hm, hk⟩
  · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle h)
  · exact .inr ⟨hA, m, k, H, hx, Bytes.Publishable.mono_fast _ _ _ hle hm, devKey_later hle hk⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S A _ x => chanS A x tr
    | .Sec A _ x => chanS A x tr
    | .In_S A _ x => chanS A x tr
    | .Out_A _ m => m.Publishable tr
    | .Auth _ m => m.Publishable tr
    | .In_A _ m => m.Publishable tr
    | .Ltk X l => keyOf X l tr
    | .AgSt_D0 D x => (D = pub "D1" ∨ D = pub "D2") ∧
        ∀ H S pkS sk, x = ⟪H, S, pkS, sk⟫ → isVoter H ∧ pkS.Publishable tr ∧ devKey sk H tr
    | .AgSt_S0 _ x => ∀ sk p, x = ⟪sk, p⟫ → sk.Publishable tr ∧
        ∀ ka kb, IsNormal sig ka → IsNormal sig kb → p = union(ka, kb) →
          (∃ Ha, devKey ka Ha tr) ∧ ∃ Hb, devKey kb Hb tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact chanS_later hle h
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | exact lift3 hle h
      | exact ⟨h.1, fun H S pkS sk hx => let ⟨a, b, c⟩ := h.2 H S pkS sk hx;
          ⟨a, Bytes.Publishable.mono_fast _ _ _ hle b, devKey_later hle c⟩⟩
      | exact fun sk p hx => ⟨Bytes.Publishable.mono_fast _ _ _ hle (h sk p hx).1, fun ka kb hna hnb hk =>
          let ⟨⟨Ha, ha⟩, ⟨Hb, hb⟩⟩ := (h sk p hx).2 ka kb hna hnb hk
          ⟨⟨Ha, devKey_later hle ha⟩, ⟨Hb, devKey_later hle hb⟩⟩⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Learn_S_ballot _ b => ∃ Hc S j, ActionAt tr.erase j (LAction.user (Action.Comm_H_ballot Hc S b))
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Terms -/

theorem app_union (args : List Bytes) : app sig "union" args = mkUnion args := by
  simp [Tamarin.app, sig_multiset]

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsg (m k : Bytes) : sg(m, k) = node "sg" [m, k] := app_free sig_known rfl (by decide)
theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem tuple3_inj {a b c d e f : Bytes} (h : ⟪a, b, c⟫ = ⟪d, e, f⟫) :
    a = d ∧ b = e ∧ c = f := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem union_arity : (sig.funs.filter (fun s => s.name == "union")).all (fun s => s.arity == 2) = true := by
  decide

theorem sig_union_arity (n : Nat) (h : sig.hasSym "union" n = true) : 2 ≤ n := by
  unfold Semantics.Signature.hasSym at h
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  have := List.all_eq_true.1 union_arity s (List.mem_filter.2 ⟨hs, by simp [hsn.1]⟩)
  simp only [beq_iff_eq] at this
  omega

theorem rhs_simple : sig.rules.all (fun r => rhsSimple r.rhs) = true := by decide

theorem ugood {b : Bytes} (h : IsNormal sig b) : UGood b :=
  normal_ugood bytes_disjoint sig_multiset sig_dh sig_xor sig_union_arity rhs_simple h

/-- A multiset union of publishable values is publishable. -/
theorem union_pub {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (app sig "union" args).Publishable tr := by
  rw [app_union]
  exact mkUnion_publishable h

/-- With the encryption predicate `False`, a publishable `encp(v, r, p)` has a publishable `v`. -/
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

/-- **An encryption `encp(v, r, p)` is publishable** if its vote `v` and key `p` are. -/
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

theorem hash_Inv {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩

/-- A device key's invariant. -/
theorem devKey_Inv {k H : Bytes} {tr : ProofTrace} (hk : devKey k H tr) : k.Invariant tr := by
  obtain ⟨x, rfl, hH, hx, -⟩ := hk
  rw [eh]
  exact hash_Inv (tuple_Invariant sig_known rfl (by simp) (by simp [hx, (isPub_publishable hH tr).1]))

/-- **A device key is not publishable**: its hash input contains a secret value. -/
theorem devKey_secret {k H : Bytes} {tr : ProofTrace} (hk : devKey k H tr) (hp : k.Publishable tr) : False := by
  obtain ⟨x, rfl, -, hx, hl⟩ := hk
  have hc := corrupt_of_canFlow hp.2
  rw [eh, node_label] at hc
  unfold labelRule at hc
  rw [if_neg (by decide)] at hc
  rcases hc with (h | h) | h
  · exact h.elim
  · have h' : ((⟪H, x⟫ : Bytes).label tr).IsCorrupt (Trace.erase tr) := h
    have hx' := tuple_corrupt sig_known rfl h' x (by simp)
    rw [hl] at hx'
    exact hx'.elim
  · exact h.elim

/-! ## The rules keep the invariant -/

theorem chanOutS_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact chanS_later hle h⟩

theorem chanInS_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact chanS_later hle h⟩

theorem chanOutA_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.x.Publishable tr := h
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

theorem setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS
  have hS : keyOf (pub "S") σ.skS tr := hS
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0' := lift3 hle h0
  have h1' := lift3 hle h1
  have hd0 : devKey h(⟪pub "H1", Setup.x1 fr⟫) (pub "H1") tr' := ⟨_, rfl, isPub_pub _, h0'.1, h0'.2.1⟩
  have hd1 : devKey h(⟪pub "H2", Setup.x2 fr⟫) (pub "H2") tr' := ⟨_, rfl, isPub_pub _, h1'.1, h1'.2.1⟩
  have hS' := lift3 hle hS
  have hskS : σ.skS.Publishable tr' := ⟨hS'.1, by rw [hS'.2.1]; exact fun _ _ _ => rfl⟩
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpk0 : pk(h(⟪pub "H1", Setup.x1 fr⟫)).Publishable tr' := by rw [hpk]; exact pk_publishable (devKey_Inv hd0)
  have hpk1 : pk(h(⟪pub "H2", Setup.x2 fr⟫)).Publishable tr' := by rw [hpk]; exact pk_publishable (devKey_Inv hd1)
  have hU : union(pk(h(⟪pub "H1", Setup.x1 fr⟫)), pk(h(⟪pub "H2", Setup.x2 fr⟫))).Publishable tr' := by
    refine union_pub ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hpk0, hpk1⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · refine ⟨Or.inl rfl, fun H S pkS sk hx => ?_⟩
      have := tuple_inj sig_known rfl (by simp) hx
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, -, rfl, rfl⟩ := this
      exact ⟨Or.inl rfl, hpkS, hd0⟩
    · refine ⟨Or.inr rfl, fun H S pkS sk hx => ?_⟩
      have := tuple_inj sig_known rfl (by simp) hx
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, -, rfl, rfl⟩ := this
      exact ⟨Or.inr rfl, hpkS, hd1⟩
    · trivial
    · trivial
    · exact tuple_pub (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hU⟩)
    · intro sk p hx
      obtain ⟨rfl, rfl⟩ := tuple2_inj hx
      refine ⟨hskS, fun ka kb hna hnb hk => ?_⟩
      rw [app_union, app_union] at hk
      have hh0 : unionArgs h(⟪pub "H1", Setup.x1 fr⟫) = [h(⟪pub "H1", Setup.x1 fr⟫)] := by
        rw [eh]; exact unionArgs_node (by decide)
      have hh1 : unionArgs h(⟪pub "H2", Setup.x2 fr⟫) = [h(⟪pub "H2", Setup.x2 fr⟫)] := by
        rw [eh]; exact unionArgs_node (by decide)
      rcases union2_eq (ugood hna) (ugood hnb) hh0 hh1 hk.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨_, hd0⟩, ⟨_, hd1⟩⟩
      · exact ⟨⟨_, hd1⟩, ⟨_, hd0⟩⟩
  · intro o ho
    simp [Setup] at ho⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], fun tr' _ _ _ => ⟨?_, by simp [H_1]⟩⟩
  intro c hc
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact .inl (isPub_publishable hwf.2.2.2 tr')⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫))) (by simp [D_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D σ.v))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : (σ.D = pub "D1" ∨ σ.D = pub "D2") ∧ ∀ H S pkS sk, ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫ =
      ⟪H, S, pkS, sk⟫ → isVoter H ∧ pkS.Publishable tr ∧ devKey sk H tr := h1
  have h2 : chanS σ.H σ.v tr := h2
  obtain ⟨hD, h1⟩ := h1
  obtain ⟨hH, hpkS, hdev⟩ := h1 σ.H σ.S σ.pkS σ.sskD rfl
  have hv : σ.v.Publishable tr := by
    rcases h2 with h2 | ⟨hA, -⟩
    · exact h2
    · rcases hH with h | h <;> rcases hA with h' | h' <;> exact absurd (h.symm.trans h') (pub_ne (by decide))
  have hr0 := hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, D_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [D_1]⟩⟩
  have hr := lift3 hle hr0
  have hdev' := devKey_later hle hdev
  intro c hc
  simp only [D_1, List.mem_singleton] at hc
  subst hc
  refine Or.inr ⟨hD, _, σ.sskD, σ.H, rfl, ?_, hdev'⟩
  rw [app_free (f := "encp") sig_known rfl (by decide)]
  exact encp_pub (Bytes.Publishable.mono_fast _ _ _ hle hv) hr.1 (Bytes.Publishable.mono_fast _ _ _ hle hpkS)⟩

theorem h2_ok : RuleInv H_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H σ.b))) (by simp [H_2])
  simp only [Prem.fact, stateInv_user] at h
  have h : chanS σ.D σ.b tr := h
  refine ⟨by simp [eventInv_mkInstance, H_2, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [H_2, List.mem_singleton] at hc
    subst hc
    trivial
  · obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    intro o ho
    simp only [H_2, List.mem_singleton] at ho
    subst ho
    rcases h with h | ⟨-, m, k, H, hb, hm, hk⟩
    · exact Bytes.Publishable.mono_fast _ _ _ hle h
    · have hk' := devKey_later hle hk
      have hc : ActionAt tr'.erase j (LAction.user (Action.Comm_H_ballot σ.H σ.S σ.b)) := hj _ (by simp [H_2])
      rw [hb] at hc
      rw [hb, hsg]
      exact recSig_publishable (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle hm)
        (devKey_Inv hk') (.inl fun _ _ _ => ⟨σ.H, σ.S, j, hc⟩)⟩

theorem h3_ok : RuleInv H_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_3, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_3], by simp [H_3]⟩⟩⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, A_1, ActInv.inv], fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "b", union(σ.ba, σ.bbb)⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bPrime", union(σ.bPrimea, σ.bPrimeb)⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "v", union(σ.va, σ.vb)⟫))) (by simp [BB])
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

theorem s1_ok : RuleInv S_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, -, hna, hnb, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S
    ⟪σ.skS, union(σ.sskDa, σ.sskDb)⟫))) (by simp [S_1])
  have ha := hprems (Prem.linear (LFact.In sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa))) (by simp [S_1])
  have hb := hprems (Prem.linear (LFact.In sg(encp(σ.vb, σ.rb, pk(σ.skS)), σ.sskDb))) (by simp [S_1])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at ha hb
  have h1 : ∀ sk p, ⟪σ.skS, union(σ.sskDa, σ.sskDb)⟫ = ⟪sk, p⟫ → sk.Publishable tr ∧
      ∀ ka kb, IsNormal sig ka → IsNormal sig kb → p = union(ka, kb) →
        (∃ Ha, devKey ka Ha tr) ∧ ∃ Hb, devKey kb Hb tr := h1
  obtain ⟨⟨Ha, hda⟩, ⟨Hb, hdb⟩⟩ := (h1 σ.skS _ rfl).2 σ.sskDa σ.sskDb hna hnb rfl
  -- a publishable ballot under a device key was made public by a voter
  have fwd : ∀ {m k H : Bytes}, devKey k H tr → sg(m, k).Publishable tr →
      ∃ Hc S j, ActionAt tr.erase j (LAction.user (Action.Comm_H_ballot Hc S sg(m, k))) := by
    intro m k H hk h
    rw [hsg] at h
    rcases (recSig_inv (by decide) (by decide) h).2 with h' | h'
    · obtain ⟨x, hx, -⟩ := hk
      obtain ⟨Hc, S, j, hj⟩ := h' H x hx
      exact ⟨Hc, S, j, by rw [hsg]; exact hj⟩
    · exact (devKey_secret hk h').elim
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [S_1]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha'
    simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact fwd hda ha
    · exact fwd hdb hb
  have hsk := Bytes.Publishable.mono_fast _ _ _ hle (h1 σ.skS _ rfl).1
  have ha' := Bytes.Publishable.mono_fast _ _ _ hle ha
  have hb' := Bytes.Publishable.mono_fast _ _ _ hle hb
  have hea : encp(σ.va, σ.ra, pk(σ.skS)).Publishable tr' := by
    have h := ha'
    rw [hsg] at h
    exact (recSig_inv (by decide) (by decide) h).1
  have heb : encp(σ.vb, σ.rb, pk(σ.skS)).Publishable tr' := by
    have h := hb'
    rw [hsg] at h
    exact (recSig_inv (by decide) (by decide) h).1
  have hva : σ.va.Publishable tr' := by
    have h := hea
    rw [app_free sig_known rfl (by decide)] at h
    exact encp_msg h
  have hvb : σ.vb.Publishable tr' := by
    have h := heb
    rw [app_free sig_known rfl (by decide)] at h
    exact encp_msg h
  have hz : zkp(⟪encp(σ.va, σ.ra, pk(σ.skS)), encp(σ.vb, σ.rb, pk(σ.skS))⟫, ⟪σ.va, σ.vb⟫, σ.skS).Publishable tr' := by
    rw [app_free sig_known rfl (by decide)]
    refine node_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨tuple_pub (by simp) (by simp [hea, heb]), tuple_pub (by simp) (by simp [hva, hvb]), hsk⟩
  intro c hc
  simp only [S_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · trivial
  · refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, union_pub (by simp [ha', hb'])⟩
  · refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, union_pub (by simp [hea, heb])⟩
  · refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, union_pub (by simp [hva, hvb])⟩
  · refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hz⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, chanOutS_ok.toF⟩
  · exact ⟨_, chanInS_ok.toF⟩
  · exact ⟨_, chanOutA_ok.toF⟩
  · exact ⟨_, chanInA_ok.toF⟩
  · exact ⟨_, pki_ok.toF⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok.toF⟩
  · exact ⟨_, d1_ok.toF⟩
  · exact ⟨_, h2_ok.toF⟩
  · exact ⟨_, s1_ok.toF⟩
  · exact ⟨_, bb_ok.toF⟩
  · exact ⟨_, a1_ok.toF⟩
  · exact ⟨_, h3_ok.toF⟩

/-! ## The lemma -/

/-- **`ballotsFromVoters`**, proven with Bob DyLean's methodology: a ballot the server learnt is
    publishable and under a device key, whose hash input is secret, so the signature predicate of
    the key holds: a voter made the ballot public (`Comm_H_ballot`). -/
theorem ballotsFromVoters_proof : ballotsFromVoters := by
  intro tr h _ _ S b i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, -, -, Hc, S', j, hj⟩ := act_inv hinv hi
  rw [Trace.erase_prefix] at hj
  exact ⟨Hc, S', j, (actionAt_prefix hj).2⟩

end Ballot

end alethea_vot_ShHh
