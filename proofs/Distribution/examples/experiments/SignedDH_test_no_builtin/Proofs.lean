/-
  Design document §16 (D56): `Perfect_Forward_Secrecy` of
  `examples/experiments/SignedDH_test_no_builtin.spthy`: signed Diffie-Hellman with the signature
  equation as a user equation (the builtin's, `verify(sign(m, sk), m, pk(sk)) = true`), and the
  initiator's check as an action `Eq(verify(SIG, <'2', R, I, Y>, pkR), true)` with the
  restriction `Eq(x, y) ==> x = y` as the lemma's premise. The proof is that of
  `SignedDHPFSProofs.lean`; the invariant of `SessionKey` holds if the sibling equality checks
  of its rule instance pass, which the lemma's premise gives.

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` (design document §17, item 2), for `g^x`.
-/
import Distribution.examples.experiments.SignedDH_test_no_builtin.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace SignedDH

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of `X`'s long-term keys: corrupt once `LtkReveal(X)` is logged. -/
def ltkLabel (X : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkReveal X))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (X : Bytes) : Usage := { type := "SignedDHLtk", tag := "", data := some X }
def ekIUsage : Usage := { type := "SignedDHekI", tag := "", data := none }
def ekRUsage : Usage := { type := "SignedDHekR", tag := "", data := none }

section Forms

variable [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]

/-- An exponent of an honest party: secret, with usage `u`. -/
def ephOk (u : Usage) (x : Bytes) (tr : ProofTrace) : Prop :=
  x.WellFormed tr ∧ x.label tr = Label.secret ∧ x.HasUsage u tr

/-- Message 1 signed by `A`: `<'1', A, R, g^x>` with an initiator's exponent `x`. -/
def form1 (A m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ R x, m = ⟪pub "1", A, R, pub "g" ^ₜ x⟫ ∧ ephOk ekIUsage x tr

/-- Message 2 signed by `A`: `<'2', A, I, g^y>` with a responder's exponent `y`. -/
def form2 (A m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ I y, m = ⟪pub "2", A, I, pub "g" ^ₜ y⟫ ∧ ephOk ekRUsage y tr

end Forms

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ A, u = ltkUsage A → form1 A m tr ∨ form2 A m tr
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA
    have heph : ∀ v x, ephOk v x tr1 → ephOk v x tr2 := fun v x ⟨hw, hlb, hu⟩ =>
      ⟨Bytes.WellFormed.mono _ _ _ hle hw, by rw [← Bytes.label.mono x tr1 tr2 hle hw]; exact hlb,
        Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩
    rcases h A hA with ⟨R, x, rfl, hx⟩ | ⟨I, y, rfl, hy⟩
    · exact .inl ⟨R, x, rfl, heph _ _ hx⟩
    · exact .inr ⟨I, y, rfl, heph _ _ hy⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk X l => l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .Pk X p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .Init_1 _ _ x => x.Invariant tr ∧ x.label tr = Label.secret ∧ x.HasUsage ekIUsage tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk X l => exact lift3 hle h
    | Pk X p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | Init_1 I R x => exact lift3 hle h

/-- A session key is secret, unless a long-term key of one of its parties is corrupt. -/
def keyInv (I R k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ (k.label tr = Label.secret ∨ (ltkLabel I).IsCorrupt tr.erase ∨ (ltkLabel R).IsCorrupt tr.erase)

/-- `SessionKey(I, R, k)`: if the equality checks of its rule instance pass, the key invariant. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .SessionKey I R k => (∀ v t, LAction.user (Action.Eq v t) ∈ acts → v = t) → keyInv I R k tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages -/

theorem es (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

theorem ekI_ne : ekIUsage ≠ Usage.nothing := by simp [ekIUsage, Usage.nothing]
theorem ekR_ne : ekRUsage ≠ Usage.nothing := by simp [ekRUsage, Usage.nothing]
theorem ekRI_ne : ekRUsage ≠ ekIUsage := by simp [ekRUsage, ekIUsage]

/-- The usage of an honest exponent is exact: its label is secret. -/
theorem ephOk_usage {u : Usage} {x : Bytes} {tr : ProofTrace} (h : ephOk u x tr) : x.usage tr = u := by
  rcases h.2.2 with h' | h'
  · exact h'
  · rw [h.2.1] at h'; exact (secret_not_pub h').elim

theorem pub_view (hbd : BytesDisjoint) (s : String) : (pub s).view? AppF = none := hbd.app_lit _

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : x.view? AppF = none) :
    pub "g" ^ₜ x = node "exp" [pub "g", x] := by
  rw [ex]; exact mkExp_atom (pub_view hbd "g") (ne_one_of_view hx)

/-- `g^x` is publishable: one atom. -/
theorem gx_publishable (hbd : BytesDisjoint) {x : Bytes} {tr : ProofTrace} (hxi : x.Invariant tr)
    (hxv : x.view? AppF = none) : (pub "g" ^ₜ x).Publishable tr := by
  rw [gx_eq hbd hxv]
  exact exp_atom_publishable (pub_publishable "g" tr) hxi (dhFactors_of_none hxv)

/-- **The key of two honest exponents is secret**: `(g^y)^x = g^(y*x)`, and the label of
    `g^(y*x)` asks for all atoms but one, `x` or `y`, both secret. -/
theorem honest_key (hbd : BytesDisjoint) {x y : Bytes} {u v : Usage} {tr : ProofTrace}
    (hx : ephOk u x tr) (hy : ephOk v y tr) (huv : v ≠ u) (hu : u ≠ Usage.nothing) (hv : v ≠ Usage.nothing)
    (hxi : x.Invariant tr) (hyi : (pub "g" ^ₜ y).Invariant tr) (I R : Bytes) :
    keyInv I R ((pub "g" ^ₜ y) ^ₜ x) tr := by
  have hxv := view_of_usage (ephOk_usage hx) hu
  have hyv := view_of_usage (ephOk_usage hy) hv
  have hne : y ≠ x := fun h => huv (by rw [← ephOk_usage hy, ← ephOk_usage hx, h])
  rw [gx_eq hbd hyv] at hyi ⊢
  have hyi' := (exp_Invariant.1 hyi).2
  obtain ⟨a, b, hm, hab⟩ := mkMult_two hxv hyv hne
  rw [ex, mkExp_exp (ne_one_of_view hxv) (by rw [hm]; exact node_ne_one_of (by decide))]
  refine ⟨exp_Invariant.2 ⟨(pub_publishable "g" tr).1, mkMult_Invariant ?_⟩, .inl ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hyi'
    · exact hxi
  · exact exp_mult_secret (fw_mkMult2 y x) (dhFactors_of_none hyv) (dhFactors_of_none hxv) hy.2.1 hx.2.1

/-- A corrupt long-term key: `LtkReveal` was logged. -/
theorem ltk_corrupt {l X : Bytes} {tr : ProofTrace} (hl : l.label tr = ltkLabel X)
    (h : (l.label tr).CanFlow Label.pub tr.erase) : (ltkLabel X).IsCorrupt tr.erase := by
  rw [← hl]; exact corrupt_of_canFlow h

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨fr[0], ep _, h0⟩
  · intro m hm
    simp [Register_pk] at hm⟩

theorem getpk_ok : RuleInv Get_pk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Pk σ.A σ.pk))) (by simp [Get_pk])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨l, hpk, hl⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Get_pk], ?_⟩
  intro tr' hle _ _
  refine ⟨by simp [Get_pk], ?_⟩
  intro m hm
  simp only [Get_pk, List.mem_singleton] at hm
  subst hm
  rw [hpk]
  exact pk_publishable (lift3 hle hl).1⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltk))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkReveal σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem init1_ok (hbd : BytesDisjoint) : RuleInv Init_1 (fun _ _ => (fun _ => Label.secret, ekIUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨hI, -, hR⟩ := hwf
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.ltkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  obtain ⟨hli, -, hlu⟩ := lift3 hle hp
  obtain ⟨hxi, hxl, hxu⟩ := lift3 hle (hfr 0 (by decide))
  have hxl' : fr[0].label tr' = Label.secret := hxl
  have hx : ephOk ekIUsage fr[0] tr' := ⟨Bytes.wellFormed_of_invariant _ _ hxi, hxl', hxu⟩
  have hxv := view_of_usage (ephOk_usage hx) ekI_ne
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hxi, hxl', hxu⟩
  intro o ho
  simp only [Init_1, List.mem_singleton] at ho
  subst ho
  have hgx := gx_publishable hbd hxi hxv
  have hIp := isPub_publishable hI tr'
  have hRp := isPub_publishable hR tr'
  have hm : ⟪pub "1", σ.I, σ.R, pub "g" ^ₜ (fr[0])⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable "1" tr').1, hIp.1, hRp.1, hgx.1⟩)
  rw [es]
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hIp, hRp, hgx, sign_publishable hm hli ?_⟩
  rcases hlu with hu | hu
  · left
    rw [hu]
    intro A hA
    obtain rfl := ltkUsage_inj hA
    exact .inl ⟨σ.R, fr[0], rfl, hx⟩
  · exact .inr ⟨hli, hu⟩⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.I σ.R σ.ekI))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hxi, hxl, hxu⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨l, hpk, hli, hll, hlu⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.R, σ.I, σ.Y, σ.SIG⟫)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h3
  have hargs := tuple_args_publishable sig_known rfl h3 (by simp)
  have hY := hargs σ.Y (by simp)
  have hSIG := hargs σ.SIG (by simp)
  have hx : ephOk ekIUsage σ.ekI tr := ⟨Bytes.wellFormed_of_invariant _ _ hxi, hxl, hxu⟩
  have hkI : ((σ.Y) ^ₜ (σ.ekI)).Invariant tr := by rw [ex]; exact mkExp_Invariant hY.1 hxi
  -- the check `verify(SIG, <'2', R, I, Y>, pkR) = true`
  have key : verify(σ.SIG, ⟪pub "2", σ.R, σ.I, σ.Y⟫, σ.pkR) = true() →
      keyInv σ.I σ.R ((σ.Y) ^ₜ (σ.ekI)) tr := by
    intro hvt
    have ht : true() = node "true" [] := app_free sig_known rfl (by decide)
    rw [ht] at hvt
    rcases app_verify sig_known rfl σ.SIG ⟪pub "2", σ.R, σ.I, σ.Y⟫ σ.pkR with ⟨k, hs, hp, -⟩ | hv
    · rw [hpk] at hp
      obtain rfl : l = k := by have := (node_inj hp).2; simpa using this
      rw [hs] at hSIG
      rcases sign_inv hSIG with hp | hc
      · rcases hlu with hu | hu
        · rw [hu] at hp
          rcases hp σ.R rfl with ⟨R', x, he, -⟩ | ⟨I', y, he, hy⟩
          · exact absurd (tuple_head he) (pub_ne (by decide))
          · have := tuple_inj sig_known rfl (by simp) he
            simp only [List.cons.injEq, and_true] at this
            obtain ⟨-, -, -, hYe⟩ := this
            rw [hYe] at hY ⊢
            exact honest_key hbd hx hy ekRI_ne ekI_ne ekR_ne hxi hY.1 σ.I σ.R
        · exact ⟨hkI, .inr (.inr (ltk_corrupt hll hu))⟩
      · exact ⟨hkI, .inr (.inr (ltk_corrupt hll hc.2))⟩
    · rw [hv] at hvt
      exact absurd (node_inj hvt).1 (by decide)
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [Init_2], by simp [Init_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · intro hall
    exact key (hall _ _ (by simp [Init_2]))
  · trivial⟩

theorem resp_ok (hbd : BytesDisjoint) : RuleInv Resp (fun _ _ => (fun _ => Label.secret, ekRUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨hI, -, hR, -, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I pk(σ.ltkI)))) (by simp [Resp])
  simp only [Prem.fact, stateInv_user, ep] at h1
  obtain ⟨l, hpk, hli, hll, hlu⟩ := h1
  have hl : σ.ltkI = l := by have := (node_inj hpk).2; simpa using this
  subst hl
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [Resp])
  simp only [Prem.fact, stateInv_user] at h2
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.I, σ.R, σ.X,
    sign(⟪pub "1", σ.I, σ.R, σ.X⟫, σ.ltkI)⟫)) (by simp [Resp])
  simp only [Prem.fact, stateInv_In, es] at h3
  have hargs := tuple_args_publishable sig_known rfl h3 (by simp)
  have hX := hargs σ.X (by simp)
  have hsig := sign_inv (hargs (node "sign" [⟪pub "1", σ.I, σ.R, σ.X⟫, σ.ltkI]) (by simp))
  obtain ⟨hyi, hyl, hyu⟩ := hfr 0 (by decide)
  have hyl' : fr[0].label tr = Label.secret := hyl
  have hy : ephOk ekRUsage fr[0] tr := ⟨Bytes.wellFormed_of_invariant _ _ hyi, hyl', hyu⟩
  have hkI : ((σ.X) ^ₜ (fr[0])).Invariant tr := by rw [ex]; exact mkExp_Invariant hX.1 hyi
  have key : keyInv σ.I σ.R ((σ.X) ^ₜ (fr[0])) tr := by
    rcases hsig with hp | hc
    · rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp σ.I rfl with ⟨R', x, he, hx⟩ | ⟨I', y, he, -⟩
        · have := tuple_inj sig_known rfl (by simp) he
          simp only [List.cons.injEq, and_true] at this
          obtain ⟨-, -, -, hXe⟩ := this
          rw [hXe] at hX ⊢
          exact honest_key hbd hy hx ekRI_ne.symm ekR_ne ekI_ne hyi hX.1 σ.I σ.R
        · exact absurd (tuple_head he) (pub_ne (by decide))
      · exact ⟨hkI, .inr (.inl (ltk_corrupt hll hu))⟩
    · exact ⟨hkI, .inr (.inl (ltk_corrupt hll hc.2))⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp, List.mem_singleton] at ha
    subst ha
    exact fun _ => key
  intro tr' hle _ _
  obtain ⟨hri, -, hru⟩ := lift3 hle h2
  have hy' : ephOk ekRUsage fr[0] tr' :=
    ⟨Bytes.WellFormed.mono _ _ _ hle hy.1, by rw [← Bytes.label.mono _ tr tr' hle hy.1]; exact hyl',
      Bytes.HasUsage.mono _ _ _ _ hy.1 hle hyu⟩
  have hyi' := Bytes.Invariant.mono_fast _ tr tr' hle hyi
  have hyv := view_of_usage (ephOk_usage hy') ekR_ne
  refine ⟨by simp [Resp], ?_⟩
  intro o ho
  simp only [Resp, List.mem_singleton] at ho
  subst ho
  have hgy := gx_publishable hbd hyi' hyv
  have hIp := isPub_publishable hI tr'
  have hRp := isPub_publishable hR tr'
  have hm : ⟪pub "2", σ.R, σ.I, pub "g" ^ₜ (fr[0])⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable "2" tr').1, hRp.1, hIp.1, hgy.1⟩)
  rw [es]
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hRp, hIp, hgy, sign_publishable hm hri ?_⟩
  rcases hru with hu | hu
  · left
    rw [hu]
    intro A hA
    obtain rfl := ltkUsage_inj hA
    exact .inr ⟨σ.I, fr[0], rfl, hy'⟩
  · exact .inr ⟨hri, hu⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, getpk_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, init2_ok hbd⟩
  · exact ⟨_, resp_ok hbd⟩

/-! ## The lemma -/

/-- **`Perfect_Forward_Secrecy`**, proven with Bob DyLean's methodology: the invariant of
    `SessionKey(I, R, k)`, whose sibling equality checks pass by the lemma's premise, gives a
    secret `k`, which `K(k)` would make publishable, or a long-term key of `I` or `R` revealed
    before the session key. -/
theorem Perfect_Forward_Secrecy_proof : Perfect_Forward_Secrecy := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ hEq I R k i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hki, hk⟩ := hev (fun v t hvt => hEq i v t ⟨ri, hri, hvt⟩)
  rcases hk with hs | ⟨r, hr⟩ | ⟨r, hr⟩
  · exact (not_K_of_secret hinv hki hs hj).elim
  · rw [Trace.erase_prefix] at hr
    obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
    exact .inl ⟨r, hr', hlt⟩
  · rw [Trace.erase_prefix] at hr
    obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
    exact .inr ⟨r, hr', hlt⟩

end SignedDH
