/-
  Design document §16 (D58): `KI_Perfect_Forward_Secrecy_I` and `KI_Perfect_Forward_Secrecy_R`
  of `examples/csf12/STS_MAC_fix2.spthy` (Station-to-Station, MAC variant, with names and tags
  in the signatures), proven with Bob DyLean's methodology.

  The labels, usages and predicates:
  * long-term keys are never revealed (the clone rule gives the attacker a copy of a public key
    under its own name, not the key): secret, with usage `ltkUsage A` of their owner;
  * an initiator's exponent is secret, with usage `ekIUsage I R`; a responder's with usage
    `ekRUsage I R X`, which records the half-key `X` it received;
  * the signature predicate of `A`'s key: message 1 `<'1', I, A, g^y, X>` with a responder's
    exponent `y` for `X`, or message 2 `<'2', A, R, g^x, Y>` with an initiator's exponent `x`;
  * `mac` is a MAC (any MAC is honest), `KDF` a key derivation whose label is corrupt once a
    session that accepted this key revealed it (`SesskRev`).
  A session key is `KDF(g^(y*x))` for an initiator's `x` and a responder's `y`, as the
  signatures authenticate both half-keys. If the attacker knows it, a session that accepted the
  same key revealed it: the same two exponents, so the test session itself or its partner, by
  their usages.

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` (design document §17, item 2), for `g^x`: the name `'g'` is not an
  application node.
-/
import Distribution.examples.csf12.STS_MAC_fix2.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace STS_MAC_fix2

#tamarin_proof_traces roles [("mac", Tamarin.Role.mac), ("KDF", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

def ltkUsage (A : Bytes) : Usage := { type := "STSLtk", tag := "", data := some A }
def ekIUsage (I R : Bytes) : Usage := { type := "STSekI", tag := "", data := some (node "pair" [I, R]) }
def ekRUsage (I R X : Bytes) : Usage :=
  { type := "STSekR", tag := "", data := some (node "pair" [I, node "pair" [R, X]]) }

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i j I R a b, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧
    (ActionAt tr j (LAction.user (Action.AcceptedI tid I R a b k)) ∨
     ActionAt tr j (LAction.user (Action.AcceptedR tid I R a b k)))
  isCorrupt_mono _ _ hle := fun ⟨tid, i, j, I, R, a, b, hi, hj⟩ =>
    ⟨tid, i, j, I, R, a, b, actionAt_later hle hi, hj.imp (actionAt_later hle) (actionAt_later hle)⟩

section Forms

variable [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]

/-- An honest exponent: secret, with usage `u`. -/
def ephOk (u : Usage) (x : Bytes) (tr : ProofTrace) : Prop :=
  x.WellFormed tr ∧ x.label tr = Label.secret ∧ x.HasUsage u tr

/-- Message 1 signed by `R`: `<'1', I, R, g^y, X>` with a responder's exponent `y` for `X`. -/
def form1 (R m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ I X y, m = ⟪pub "1", I, R, pub "g" ^ₜ y, X⟫ ∧ ephOk (ekRUsage I R X) y tr

/-- Message 2 signed by `I`: `<'2', I, R, g^x, Y>` with an initiator's exponent `x`. -/
def form2 (I m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ R x Y, m = ⟪pub "2", I, R, pub "g" ^ₜ x, Y⟫ ∧ ephOk (ekIUsage I R) x tr

end Forms

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred u m tr := ∀ A, u = ltkUsage A → form1 A m tr ∨ form2 A m tr
  commit _ := False
  hashPred _ _ := False
  macPred _ _ _ := True
  kdfLabel _ args := revLabel (node "KDF" args)

theorem ephOk_later [Bytes.Invariants.Def] [Bytes.WellFormed.mono.Proof] [Bytes.usage.mono.Proof]
    [Bytes.label.mono.Proof] {u : Usage} {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : ephOk u x tr1) : ephOk u x tr2 :=
  ⟨Bytes.WellFormed.mono _ _ _ hle h.1, by rw [← Bytes.label.mono x tr1 tr2 hle h.1]; exact h.2.1,
    Bytes.HasUsage.mono _ _ _ _ h.1 hle h.2.2⟩

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA
    rcases h A hA with ⟨I, X, y, rfl, hy⟩ | ⟨R, x, Y, rfl, hx⟩
    · exact .inl ⟨I, X, y, rfl, ephOk_later hle hy⟩
    · exact .inr ⟨R, x, Y, rfl, ephOk_later hle hx⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  macPred_later := by intro _ _ _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- `KDF(g^(y*x))` with the two exponents of a run. -/
def keyOf (x y : Bytes) : Bytes := KDF((pub "g" ^ₜ y) ^ₜ x)

/-- An initiator accepted `k` with `hki = g^x` and the authenticated `hkr = g^y`. -/
def accI (x I R hki hkr k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ y, hki = pub "g" ^ₜ x ∧ hkr = pub "g" ^ₜ y ∧ k = keyOf x y ∧
    ephOk (ekIUsage I R) x tr ∧ ephOk (ekRUsage I R hki) y tr

/-- A responder accepted `k` with the authenticated `X = g^x` and `hkr = g^y`. -/
def accR (y I R X hkr k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ∃ x, X = pub "g" ^ₜ x ∧ hkr = pub "g" ^ₜ y ∧ k = keyOf y x ∧
    ephOk (ekIUsage I R) x tr ∧ ephOk (ekRUsage I R X) y tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => l.Invariant tr ∧ l.label tr = Label.secret ∧ l.HasUsage (ltkUsage A) tr
    | .Pk _ p => ∃ l A, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = Label.secret ∧ l.HasUsage (ltkUsage A) tr
    | .Init_1 I R l x => (l.Invariant tr ∧ l.label tr = Label.secret ∧ l.HasUsage (ltkUsage I) tr) ∧
        x.Invariant tr ∧ x.label tr = Label.secret ∧ x.HasUsage (ekIUsage I R) tr
    | .Resp_1 I R _ y X => X.Invariant tr ∧ y.Invariant tr ∧ y.label tr = Label.secret ∧ y.HasUsage (ekRUsage I R X) tr
    | .SessionKey tid I R k => k.Invariant tr ∧ (∃ km, k = node "KDF" [km]) ∧ ∃ j a b,
        ActionAt tr.erase j (LAction.user (Action.AcceptedI tid I R a b k)) ∨
        ActionAt tr.erase j (LAction.user (Action.AcceptedR tid I R a b k))
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk X p => obtain ⟨l, A, rfl, h⟩ := h; exact ⟨l, A, rfl, lift3 hle h⟩
    | Init_1 I R l x => exact ⟨lift3 hle h.1, lift3 hle h.2⟩
    | Resp_1 I R l y X => exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, lift3 hle h.2⟩
    | SessionKey tid I R k =>
      obtain ⟨hk, hkm, j, a, b, hj⟩ := h
      have he := Trace.erase.mono tr1 tr2 hle
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hkm, j, a, b, hj.imp (actionAt_later he) (actionAt_later he)⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .AcceptedI x I R hki hkr k => accI x I R hki hkr k tr
    | .AcceptedR y I R X hkr k => accR y I R X hkr k tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages and Diffie-Hellman values -/

theorem es (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)
theorem em (xs : List Bytes) : app sig "mac" xs = node "mac" xs := app_free sig_known rfl (by decide)
theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem mac_role : AppRoles.role "mac" = some .mac := rfl
theorem kdf_role : AppRoles.role "KDF" = some .kdf := rfl
theorem mac_nr : "mac" ∉ reserved := by decide
theorem kdf_nr : "KDF" ∉ reserved := by decide

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

theorem ekIUsage_inj {I R I' R' : Bytes} (h : ekIUsage I R = ekIUsage I' R') : I = I' ∧ R = R' := by
  simp only [ekIUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := (node_inj h).2
  simpa using this

theorem ekRUsage_inj {I R X I' R' X' : Bytes} (h : ekRUsage I R X = ekRUsage I' R' X') :
    I = I' ∧ R = R' ∧ X = X' := by
  simp only [ekRUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem ekIR_ne {I R I' R' X : Bytes} : ekIUsage I R ≠ ekRUsage I' R' X := by simp [ekIUsage, ekRUsage]
theorem ekI_ne {I R : Bytes} : ekIUsage I R ≠ Usage.nothing := by simp [ekIUsage, Usage.nothing]
theorem ekR_ne {I R X : Bytes} : ekRUsage I R X ≠ Usage.nothing := by simp [ekRUsage, Usage.nothing]

theorem ephOk_usage {u : Usage} {x : Bytes} {tr : ProofTrace} (h : ephOk u x tr) : x.usage tr = u := by
  rcases h.2.2 with h' | h'
  · exact h'
  · rw [h.2.1] at h'; exact (secret_not_pub h').elim

/-- The usage of an honest exponent, on a later trace. -/
theorem ephOk_usage_at {u : Usage} {x : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr') (h : ephOk u x tr) :
    x.usage tr' = u := by
  rw [← Bytes.usage.mono x tr tr' hle h.1]; exact ephOk_usage h

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : x.view? AppF = none) :
    pub "g" ^ₜ x = node "exp" [pub "g", x] := by
  rw [ex]; exact mkExp_atom (hbd.app_lit _) (ne_one_of_view hx)

theorem gx_publishable (hbd : BytesDisjoint) {x : Bytes} {tr : ProofTrace} (hxi : x.Invariant tr)
    (hxv : x.view? AppF = none) : (pub "g" ^ₜ x).Publishable tr := by
  rw [gx_eq hbd hxv]
  exact exp_atom_publishable (pub_publishable "g" tr) hxi (dhFactors_of_none hxv)

theorem gx_inj (hbd : BytesDisjoint) {x x' : Bytes} (hx : x.view? AppF = none) (hx' : x'.view? AppF = none)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ x') : x = x' := by
  rw [gx_eq hbd hx, gx_eq hbd hx'] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

/-- `(g^y)^x = g^(y*x)`, the product node of the two different atoms. -/
theorem dh_eq (hbd : BytesDisjoint) {x y : Bytes} (hx : x.view? AppF = none) (hy : y.view? AppF = none)
    (hne : y ≠ x) : ∃ a b, (pub "g" ^ₜ y) ^ₜ x = node "exp" [pub "g", node "mult" [a, b]] ∧
      ((a = y ∧ b = x) ∨ (a = x ∧ b = y)) := by
  obtain ⟨a, b, hm, hab⟩ := mkMult_two hx hy hne
  refine ⟨a, b, ?_, hab⟩
  rw [gx_eq hbd hy, ex, mkExp_exp (ne_one_of_view hx) (by rw [hm]; exact node_ne_one_of (by decide)), hm]

/-- Two runs with the same key have the same two exponents. -/
theorem dh_inj (hbd : BytesDisjoint) {x y x' y' : Bytes} (hx : x.view? AppF = none) (hy : y.view? AppF = none)
    (hx' : x'.view? AppF = none) (hy' : y'.view? AppF = none) (hne : y ≠ x) (hne' : y' ≠ x')
    (h : (pub "g" ^ₜ y) ^ₜ x = (pub "g" ^ₜ y') ^ₜ x') :
    (y = y' ∧ x = x') ∨ (y = x' ∧ x = y') := by
  obtain ⟨a, b, he, hab⟩ := dh_eq hbd hx hy hne
  obtain ⟨c, d, he', hcd⟩ := dh_eq hbd hx' hy' hne'
  rw [he, he'] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at h1
  have h2 := (node_inj h1).2
  simp only [List.cons.injEq, and_true] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact .inl ⟨h3, h4⟩
  · exact .inr ⟨h3, h4⟩
  · exact .inr ⟨h4, h3⟩
  · exact .inl ⟨h4, h3⟩

/-- The key material of two honest exponents is secret. -/
theorem dh_secret (hbd : BytesDisjoint) {x y : Bytes} {tr : ProofTrace} {u v : Usage}
    (hx : ephOk u x tr) (hy : ephOk v y tr) (hu : u ≠ Usage.nothing) (hv : v ≠ Usage.nothing) (hne : y ≠ x) :
    ((pub "g" ^ₜ y) ^ₜ x).label tr = Label.secret := by
  have hxv := view_of_usage (ephOk_usage hx) hu
  have hyv := view_of_usage (ephOk_usage hy) hv
  obtain ⟨a, b, he, hab⟩ := dh_eq hbd hxv hyv hne
  rw [he]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exp_mult_secret (fw_multNode2 _ _) (dhFactors_of_none hyv) (dhFactors_of_none hxv) hy.2.1 hx.2.1
  · exact exp_mult_secret (fw_multNode2 _ _) (dhFactors_of_none hxv) (dhFactors_of_none hyv) hx.2.1 hy.2.1

/-- A signature by a long-term key, received: the signature predicate of its owner's key. -/
theorem recv_sig {m l : Bytes} {A : Bytes} {tr : ProofTrace} (h : (node "sign" [m, l]).Publishable tr)
    (hl : l.label tr = Label.secret) (hu : l.HasUsage (ltkUsage A) tr) : form1 A m tr ∨ form2 A m tr := by
  rcases sign_inv h with hp | hk
  · rcases hu with hu | hu
    · rw [hu] at hp; exact hp A rfl
    · rw [hl] at hu; exact (secret_not_pub hu).elim
  · have := hk.2; rw [hl] at this; exact (secret_not_pub this).elim

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInv Register_pk_clone (fun σ _ => (fun _ => Label.secret, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk_clone, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk_clone, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h0
    · exact ⟨fr[0], σ.A, ep _, h0⟩
    · exact ⟨fr[0], σ.A, ep _, h0⟩
  · intro m hm
    simp only [Register_pk_clone, List.mem_singleton] at hm
    subst hm
    rw [ep]
    exact pk_publishable h0.1⟩

theorem init1_ok (hbd : BytesDisjoint) : RuleInv Init_1 (fun σ _ => (fun _ => Label.secret, ekIUsage σ.I σ.R)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨hI, -, hR⟩ := hwf
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.ltkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  have hx := lift3 hle (hfr 0 (by decide))
  have hxl : fr[0].label tr' = Label.secret := hx.2.1
  have hxu : fr[0].HasUsage (ekIUsage σ.I σ.R) tr' := hx.2.2
  have hxv := view_of_usage (ephOk_usage (⟨Bytes.wellFormed_of_invariant _ _ hx.1, hxl, hxu⟩ :
    ephOk (ekIUsage σ.I σ.R) fr[0] tr')) ekI_ne
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_singleton] at hc
    subst hc
    exact ⟨lift3 hle hp, hx.1, hxl, hxu⟩
  · intro o ho
    simp only [Init_1, List.mem_singleton] at ho
    subst ho
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isPub_publishable hI tr', isPub_publishable hR tr', gx_publishable hbd hx.1 hxv⟩⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hI, hR, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.I σ.R σ.ltkI σ.ekI))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨hli, hll, hlu⟩, hxi, hxl, hxu⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R pk(σ.ltkR)))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user, ep] at h2
  obtain ⟨l, A, hpk, -, hrl, hru⟩ := h2
  have hl : σ.ltkR = l := by have := (node_inj hpk).2; simpa using this
  subst hl
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.R, σ.I, σ.Y,
    sign(⟪pub "1", σ.I, σ.R, σ.Y, pub "g" ^ₜ (σ.ekI)⟫, σ.ltkR),
    mac((σ.Y) ^ₜ (σ.ekI),
      sign(⟪pub "1", σ.I, σ.R, σ.Y, pub "g" ^ₜ (σ.ekI)⟫, σ.ltkR))⟫)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In, es, em] at h3
  have hargs := tuple_args_publishable sig_known rfl h3 (by simp)
  have hY := hargs σ.Y (by simp)
  have hsig := recv_sig (hargs (node "sign" [⟪pub "1", σ.I, σ.R, σ.Y, pub "g" ^ₜ (σ.ekI)⟫,
    σ.ltkR]) (by simp)) hrl hru
  have hx : ephOk (ekIUsage σ.I σ.R) σ.ekI tr := ⟨Bytes.wellFormed_of_invariant _ _ hxi, hxl, hxu⟩
  have hxv := view_of_usage (ephOk_usage hx) ekI_ne
  -- message 1 gives an honest `Y = g^y`
  obtain ⟨y, hYe, hy⟩ : ∃ y, σ.Y = pub "g" ^ₜ y ∧
      ephOk (ekRUsage σ.I σ.R (pub "g" ^ₜ (σ.ekI))) y tr := by
    rcases hsig with ⟨I', X', y, he, hy⟩ | ⟨_, _, _, he, -⟩
    · have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, rfl, hYe, rfl⟩ := this
      exact ⟨y, hYe, hy⟩
    · exact absurd (tuple_head he) (pub_ne (by decide))
  have hyv := view_of_usage (ephOk_usage hy) ekR_ne
  have hne : y ≠ σ.ekI := fun h => ekIR_ne (by rw [← ephOk_usage hx, ← h, ephOk_usage hy])
  have hkm : ((σ.Y) ^ₜ (σ.ekI)).Invariant tr := by rw [ex]; exact mkExp_Invariant hY.1 hxi
  have hk : KDF((σ.Y) ^ₜ (σ.ekI)).Invariant tr := by
    rw [ek]; exact (node_Invariant_kdf kdf_role kdf_nr _ tr).2 (by simpa using hkm)
  have hacc : accI σ.ekI σ.I σ.R (pub "g" ^ₜ (σ.ekI)) σ.Y
      KDF((σ.Y) ^ₜ (σ.ekI)) tr :=
    ⟨hk, y, rfl, hYe, by rw [hYe]; rfl, hx, hy⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.AcceptedI σ.ekI σ.I σ.R (pub "g" ^ₜ (σ.ekI))
    σ.Y KDF((σ.Y) ^ₜ (σ.ekI))) (by simp [Init_2])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_2, List.mem_singleton] at hc
    subst hc
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, ek _⟩, j, _, _, .inl hj⟩
  · intro o ho
    simp only [Init_2, List.mem_singleton] at ho
    subst ho
    have hIp := isPub_publishable hI tr'
    have hRp := isPub_publishable hR tr'
    have hx' := ephOk_later hle hx
    have hgx := gx_publishable hbd (Bytes.Invariant.mono_fast _ _ _ hle hxi) hxv
    have hY' := Bytes.Publishable.mono_fast _ _ _ hle hY
    have hm : ⟪pub "2", σ.I, σ.R, pub "g" ^ₜ (σ.ekI), σ.Y⟫.Invariant tr' :=
      tuple_Invariant sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable "2" tr').1, hIp.1, hRp.1, hgx.1, hY'.1⟩)
    have hli' := lift3 hle ⟨hli, hll, hlu⟩
    have hs : (node "sign" [⟪pub "2", σ.I, σ.R, pub "g" ^ₜ (σ.ekI), σ.Y⟫, σ.ltkI]).Publishable tr' :=
      sign_publishable hm hli'.1 (by
        rcases hli'.2.2 with hu | hu
        · left; rw [hu]; intro B hB; obtain rfl := ltkUsage_inj hB; exact .inr ⟨σ.R, σ.ekI, σ.Y, rfl, hx'⟩
        · right; exact ⟨hli'.1, hu⟩)
    (try dsimp only [Init_2.epkI, Init_2.key, Init_2.keymat, Init_2.sigI, Init_2.sigR]; rw [es, em])
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hIp, hRp, hs, mac_publishable mac_role mac_nr (Bytes.Invariant.mono_fast _ _ _ hle hkm) hs.1 (.inl trivial)⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) :
    RuleInv Resp_1 (fun σ _ => (fun _ => Label.secret, ekRUsage σ.I σ.R σ.X)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨hR, -, hI, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.I, σ.R, σ.X⟫)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h2
  have hX := tuple_args_publishable sig_known rfl h2 (by simp) σ.X (by simp)
  refine ⟨by simp [eventInv_mkInstance, Resp_1], ?_⟩
  intro tr' hle _ _
  have hy := lift3 hle (hfr 0 (by decide))
  have hyl : fr[0].label tr' = Label.secret := hy.2.1
  have hyu : fr[0].HasUsage (ekRUsage σ.I σ.R σ.X) tr' := hy.2.2
  have hy' : ephOk (ekRUsage σ.I σ.R σ.X) fr[0] tr' := ⟨Bytes.wellFormed_of_invariant _ _ hy.1, hyl, hyu⟩
  have hyv := view_of_usage (ephOk_usage hy') ekR_ne
  have hX' := Bytes.Publishable.mono_fast _ _ _ hle hX
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hX'.1, hy.1, hyl, hyu⟩
  · intro o ho
    simp only [Resp_1, List.mem_singleton] at ho
    subst ho
    have hIp := isPub_publishable hI tr'
    have hRp := isPub_publishable hR tr'
    have hgy := gx_publishable hbd hy.1 hyv
    have hm : ⟪pub "1", σ.I, σ.R, pub "g" ^ₜ (fr[0]), σ.X⟫.Invariant tr' :=
      tuple_Invariant sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(pub_publishable "1" tr').1, hIp.1, hRp.1, hgy.1, hX'.1⟩)
    have hl := lift3 hle h1
    have hs : (node "sign" [⟪pub "1", σ.I, σ.R, pub "g" ^ₜ (fr[0]), σ.X⟫, σ.ltkR]).Publishable tr' :=
      sign_publishable hm hl.1 (by
        rcases hl.2.2 with hu | hu
        · left; rw [hu]; intro B hB; obtain rfl := ltkUsage_inj hB; exact .inl ⟨σ.I, σ.X, fr[0], rfl, hy'⟩
        · right; exact ⟨hl.1, hu⟩)
    have hkm : ((σ.X) ^ₜ (fr[0])).Invariant tr' := by rw [ex]; exact mkExp_Invariant hX'.1 hy.1
    (try dsimp only [Resp_1.ekR, Resp_1.epkR, Resp_1.keymat, Resp_1.sigR]; rw [es, em])
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hRp, hIp, hgy, hs, mac_publishable mac_role mac_nr hkm hs.1 (.inl trivial)⟩⟩

theorem resp2_ok (hbd : BytesDisjoint) : RuleInv Resp_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I pk(σ.ltkI)))) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_user, ep] at h1
  obtain ⟨l, A, hpk, -, hil, hiu⟩ := h1
  have hl : σ.ltkI = l := by have := (node_inj hpk).2; simpa using this
  subst hl
  have h2 := hprems (Prem.linear (LFact.user (Fact.Resp_1 σ.I σ.R σ.ltkR σ.ekR σ.X))) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨hXi, hyi, hyl, hyu⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.I, σ.R,
    sign(⟪pub "2", σ.I, σ.R, σ.X, pub "g" ^ₜ (σ.ekR)⟫, σ.ltkI),
    mac((σ.X) ^ₜ (σ.ekR),
      sign(⟪pub "2", σ.I, σ.R, σ.X, pub "g" ^ₜ (σ.ekR)⟫, σ.ltkI))⟫)) (by simp [Resp_2])
  simp only [Prem.fact, stateInv_In, es, em] at h3
  have hargs := tuple_args_publishable sig_known rfl h3 (by simp)
  have hsig := recv_sig (hargs (node "sign" [⟪pub "2", σ.I, σ.R, σ.X, pub "g" ^ₜ (σ.ekR)⟫,
    σ.ltkI]) (by simp)) hil hiu
  have hy : ephOk (ekRUsage σ.I σ.R σ.X) σ.ekR tr := ⟨Bytes.wellFormed_of_invariant _ _ hyi, hyl, hyu⟩
  -- message 2 gives an honest `X = g^x`
  obtain ⟨x, hXe, hx⟩ : ∃ x, σ.X = pub "g" ^ₜ x ∧ ephOk (ekIUsage σ.I σ.R) x tr := by
    rcases hsig with ⟨_, _, _, he, -⟩ | ⟨R', x, Y', he, hx⟩
    · exact absurd (tuple_head he) (pub_ne (by decide))
    · have := tuple_inj sig_known rfl (by simp) he
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, hA, rfl, hXe, -⟩ := this
      subst hA
      exact ⟨x, hXe, hx⟩
  have hkm : ((σ.X) ^ₜ (σ.ekR)).Invariant tr := by rw [ex]; exact mkExp_Invariant hXi hyi
  have hk : KDF((σ.X) ^ₜ (σ.ekR)).Invariant tr := by
    rw [ek]; exact (node_Invariant_kdf kdf_role kdf_nr _ tr).2 (by simpa using hkm)
  have hacc : accR σ.ekR σ.I σ.R σ.X (pub "g" ^ₜ (σ.ekR))
      KDF((σ.X) ^ₜ (σ.ekR)) tr :=
    ⟨hk, x, hXe, rfl, by rw [hXe]; rfl, hx, hy⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_2, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.AcceptedR σ.ekR σ.I σ.R σ.X
    (pub "g" ^ₜ (σ.ekR)) KDF((σ.X) ^ₜ (σ.ekR))) (by simp [Resp_2])
  refine ⟨?_, by simp [Resp_2]⟩
  intro c hc
  simp only [Resp_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, ek _⟩, j, _, _, .inr hj⟩⟩

theorem reveal_ok : RuleInv Sessionkey_Reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.tid σ.I σ.R σ.k))) (by simp [Sessionkey_Reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨km, hkm⟩, j, a, b, hj⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Sessionkey_Reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Sessionkey_Reveal], ?_⟩
  intro m hm
  simp only [Sessionkey_Reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.tid) (by simp [Sessionkey_Reveal])
  have he := Trace.erase.mono tr tr' hle
  rw [hkm, node_label_kdf kdf_role kdf_nr]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "KDF" [km])).IsCorrupt trL
  rw [← hkm]
  exact ⟨σ.tid, i, j, σ.I, σ.R, a, b, actionAt_later hleL hi,
    hj.imp (fun h => actionAt_later hleL (actionAt_later he h)) (fun h => actionAt_later hleL (actionAt_later he h))⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, init2_ok hbd⟩
  · exact ⟨_, resp1_ok hbd⟩
  · exact ⟨_, resp2_ok hbd⟩
  · exact ⟨_, reveal_ok⟩

/-! ## The lemmas -/

theorem kdf_key {x y : Bytes} : keyOf x y = node "KDF" [(pub "g" ^ₜ y) ^ₜ x] := by
  rw [keyOf, ek]

/-- The key material of an accepted session, on the whole trace: not corrupt. -/
theorem km_not_corrupt (hbd : BytesDisjoint) {trP : ProofTrace} {i k : Nat} {x y : Bytes} {U V : Usage}
    (hx : ephOk U x (trP.prefix i)) (hy : ephOk V y (trP.prefix i)) (hU : U ≠ Usage.nothing) (hV : V ≠ Usage.nothing)
    (hne : y ≠ x) (hwf : ((pub "g" ^ₜ y) ^ₜ x).WellFormed (trP.prefix i))
    (hwf' : ((pub "g" ^ₜ y) ^ₜ x).WellFormed (trP.prefix k))
    (hc : (((pub "g" ^ₜ y) ^ₜ x).label (trP.prefix k)).IsCorrupt trP.erase) : False := by
  have e1 := Bytes.label.mono _ _ _ (Trace.prefix_le trP i) hwf
  have e2 := Bytes.label.mono _ _ _ (Trace.prefix_le trP k) hwf'
  rw [e2, ← e1, dh_secret hbd hx hy hU hV hne] at hc
  exact Label.not_isCorrupt_secret _ hc

theorem km_wf {tr : ProofTrace} {km : Bytes} (h : (node "KDF" [km]).Invariant tr) : km.WellFormed tr :=
  Bytes.wellFormed_of_invariant _ _ ((node_Invariant_kdf kdf_role kdf_nr _ tr).1 h km (by simp))

/-- **`KI_Perfect_Forward_Secrecy_I`**, proven with Bob DyLean's methodology: the initiator's key is
    `KDF(g^(y*x))` for two secret exponents; a session that accepted the same key and revealed it
    has the same exponents, so it is the test session or its partner. -/
theorem KI_Perfect_Forward_Secrecy_I_proof : KI_Perfect_Forward_Secrecy_I := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ ⟨ttest, I, R, sk, i1, k, hki, hkr, hi, _, _, hK, hnt, hnp⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI ttest I R hki hkr sk (trP.prefix i1) := Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨hski, y, hkie, hkre, hske, hx, hy⟩ := hev
  obtain ⟨hskk, hc⟩ := known_corrupt hinv hK
  have hxv := view_of_usage (ephOk_usage hx) ekI_ne
  have hyv := view_of_usage (ephOk_usage hy) ekR_ne
  have hne : y ≠ ttest := fun h => ekIR_ne (by rw [← ephOk_usage hx, ← h, ephOk_usage hy])
  rw [hske, kdf_key] at hc hski hskk
  rcases kdf_corrupt kdf_role kdf_nr hc with hrev | hall
  · obtain ⟨tid, i, j, I', R', a, b, hi', hj'⟩ := hrev
    rcases hj' with ⟨rj, hrj, hmj⟩ | ⟨rj, hrj, hmj⟩
    · -- an initiator with the same key: the test session
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, y', -, -, hke', hx', hy'⟩ := hev'
      rw [kdf_key] at hke'
      have heq := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at heq
      have hx'v := view_of_usage (ephOk_usage hx') ekI_ne
      have hy'v := view_of_usage (ephOk_usage hy') ekR_ne
      have hne' : y' ≠ tid := fun h => ekIR_ne (by rw [← ephOk_usage hx', ← h, ephOk_usage hy'])
      rcases dh_inj hbd hxv hyv hx'v hy'v hne hne' heq with ⟨-, htid⟩ | ⟨hyt, -⟩
      · exact hnt ⟨i, htid ▸ hi'⟩
      · have h1 := ephOk_usage_at (Trace.prefix_le trP i1) hy
        have h2 := ephOk_usage_at (Trace.prefix_le trP j) hx'
        rw [hyt, h2] at h1
        exact ekIR_ne h1
    · -- a responder with the same key: the partner
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, x', hae, hbe, hke', hx', hy'⟩ := hev'
      rw [kdf_key] at hke'
      have heq := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at heq
      have hx'v := view_of_usage (ephOk_usage hx') ekI_ne
      have hy'v := view_of_usage (ephOk_usage hy') ekR_ne
      have hne' : x' ≠ tid := fun h => ekIR_ne (by rw [← ephOk_usage hx', h, ephOk_usage hy'])
      rcases dh_inj hbd hxv hyv hy'v hx'v hne hne' heq with ⟨hyx, -⟩ | ⟨hyt, htx⟩
      · have h1 := ephOk_usage_at (Trace.prefix_le trP i1) hy
        have h2 := ephOk_usage_at (Trace.prefix_le trP j) hx'
        rw [hyx, h2] at h1
        exact ekIR_ne h1
      · -- `x' = ttest` and `tid = y`: the same names and half-keys
        have h1 := ephOk_usage_at (Trace.prefix_le trP i1) hx
        have h2 := ephOk_usage_at (Trace.prefix_le trP j) hx'
        rw [htx, h2] at h1
        obtain ⟨rfl, rfl⟩ := ekIUsage_inj h1
        have ha : hki = a := by rw [hkie, hae, htx]
        have hb : hkr = b := by rw [hkre, hbe, hyt]
        exact hnp ⟨i, j, tid, _, hi', by rw [ha, hb]; exact ⟨rj, hrj, hmj⟩⟩
  · exact km_not_corrupt hbd hx hy ekI_ne ekR_ne hne (km_wf hski) (km_wf hskk) (hall _ (by simp))

/-- **`KI_Perfect_Forward_Secrecy_R`**, the same argument from the responder's side. -/
theorem KI_Perfect_Forward_Secrecy_R_proof : KI_Perfect_Forward_Secrecy_R := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ ⟨ttest, I, R, sk, i1, k, hki, hkr, hi, _, _, hK, hnt, hnp⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accR ttest I R hki hkr sk (trP.prefix i1) := Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨hski, x, hkie, hkre, hske, hx, hy⟩ := hev
  obtain ⟨hskk, hc⟩ := known_corrupt hinv hK
  have hxv := view_of_usage (ephOk_usage hx) ekI_ne
  have hyv := view_of_usage (ephOk_usage hy) ekR_ne
  have hne : x ≠ ttest := fun h => ekIR_ne (by rw [← ephOk_usage hx, h, ephOk_usage hy])
  rw [hske, kdf_key] at hc hski hskk
  rcases kdf_corrupt kdf_role kdf_nr hc with hrev | hall
  · obtain ⟨tid, i, j, I', R', a, b, hi', hj'⟩ := hrev
    rcases hj' with ⟨rj, hrj, hmj⟩ | ⟨rj, hrj, hmj⟩
    · -- an initiator with the same key: the partner
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, y', hae, hbe, hke', hx', hy'⟩ := hev'
      rw [kdf_key] at hke'
      have heq := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at heq
      have hx'v := view_of_usage (ephOk_usage hx') ekI_ne
      have hy'v := view_of_usage (ephOk_usage hy') ekR_ne
      have hne' : y' ≠ tid := fun h => ekIR_ne (by rw [← ephOk_usage hx', ← h, ephOk_usage hy'])
      rcases dh_inj hbd hyv hxv hx'v hy'v hne hne' heq with ⟨hxy, -⟩ | ⟨hxt, hty⟩
      · have h1 := ephOk_usage_at (Trace.prefix_le trP i1) hx
        have h2 := ephOk_usage_at (Trace.prefix_le trP j) hy'
        rw [hxy, h2] at h1
        exact ekIR_ne h1.symm
      · -- `tid = x` and `y' = ttest`: the same names and half-keys
        have h1 := ephOk_usage_at (Trace.prefix_le trP i1) hx
        have h2 := ephOk_usage_at (Trace.prefix_le trP j) hx'
        rw [hxt, h2] at h1
        obtain ⟨rfl, rfl⟩ := ekIUsage_inj h1
        have ha : hki = a := by rw [hkie, hae, hxt]
        have hb : hkr = b := by rw [hkre, hbe, hty]
        exact hnp ⟨i, j, tid, _, hi', by rw [ha, hb]; exact ⟨rj, hrj, hmj⟩⟩
    · -- a responder with the same key: the test session
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, x', -, -, hke', hx', hy'⟩ := hev'
      rw [kdf_key] at hke'
      have heq := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at heq
      have hx'v := view_of_usage (ephOk_usage hx') ekI_ne
      have hy'v := view_of_usage (ephOk_usage hy') ekR_ne
      have hne' : x' ≠ tid := fun h => ekIR_ne (by rw [← ephOk_usage hx', h, ephOk_usage hy'])
      rcases dh_inj hbd hyv hxv hy'v hx'v hne hne' heq with ⟨-, htid⟩ | ⟨hxt, -⟩
      · exact hnt ⟨i, htid ▸ hi'⟩
      · have h1 := ephOk_usage_at (Trace.prefix_le trP i1) hx
        have h2 := ephOk_usage_at (Trace.prefix_le trP j) hy'
        rw [hxt, h2] at h1
        exact ekIR_ne h1.symm
  · exact km_not_corrupt hbd hy hx ekR_ne ekI_ne hne (km_wf hski) (km_wf hskk) (hall _ (by simp))

end STS_MAC_fix2
