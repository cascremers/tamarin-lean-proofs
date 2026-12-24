/-
  Design document §14 item 33 (bilinear pairing, D153, D210) and §16: `key_secrecy_WPFS` of
  `examples/ake/bilinear/RYY.spthy` (the identity-based key exchange RYY, UM-like), proven with
  Bob DyLean's methodology and the base-aware label rule of pairing powers.

  The protocol: the key generation center creates master keys `msk` (`!MSK`) and gives each agent `ID`
  the key `pmult(msk, hp(ID))` (`!LTK`). The initiator `A` sends `X = 'g'^~ex`, receives `Y` and
  accepts `kdf(<Y^~ex, em(hp(B), skA), A, B, X, Y>)`; the responder `B` receives `X`, sends
  `Y = 'g'^~ey` and accepts `kdf(<X^~ey, em(skB, hp(A)), A, B, X, Y>)`. Both static keys are the
  pairing power `em(hp(A), hp(B))^msk`.

  The labels, usages and predicates:
  * a master key is corrupt once `MskRev()` is logged (any master key: `MskRev()` names none);
    ephemeral exponents are secret (the theory has no ephemeral reveal);
  * points (`AppPreds.ptPub`, D153): the public scalars of the base point `hp(X)` are the single atoms
    once `LtkRev(X)` is logged (`condPub`), as `Reveal_ltk` sends `pmult(msk, hp(X))`;
  * powers by their base (`AppPreds.dhPubB`, D210, `bpPowB`): a pairing base `em(P, Q)` has the
    products of public scalars of `P` and `Q`, every other base (here `'g'`) the default public
    powers. So `em(hp(A), hp(B))^msk` is corrupt only if `msk` is, or `LtkRev(A)` or `LtkRev(B)` is
    logged (`dhPartB_em_atom`), although the attacker may know `em(hp(C), hp(D))^msk` for others;
  * `kdf` is a key derivation (role `kdf`): its label is corrupt once a session that accepted the key
    revealed it (`revLabel`), or when all components of its argument are.
  A revealed key gives a session with the same `kdf` argument, hence the test itself or a matching
  session (`Sid` with the roles swapped). Otherwise both components are corrupt: with a matching
  session the first is `'g'^(ex*ey)` of two secret exponents, which is not; without one, the second
  gives `MskRev()`, `LtkRev(A)` or `LtkRev(B)`.

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` and
  `TraceDisjoint` (design document §17).
-/
import Distribution.examples.ake.bilinear.RYY.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BPLabels

open DY Tamarin
open Tamarin.Notation

namespace RYY

#tamarin_proof_traces roles [("kdf", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of master keys: corrupt once `MskRev()` is logged. -/
def mskLabel : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user Action.MskRev)
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def mskUsage : Usage := { type := "RYYMsk", tag := "", data := none }

def ephUsage : Usage := { type := "RYYEph", tag := "", data := none }

/-- The session `tid` accepted the key `k`. -/
def derived (tr : ExecTrace) (tid k : Bytes) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Accept tid k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {tid k : Bytes} (h : derived tr1 tid k) :
    derived tr2 tid k :=
  let ⟨j, h⟩ := h; ⟨j, actionAt_later hle h⟩

/-- Corrupt once a session that accepted the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, hi, hd⟩ => ⟨tid, i, actionAt_later hle hi, derived_later hle hd⟩

/-- A base point `hp(X)` of an agent `X` whose long-term key was revealed. -/
def ltkPt (q : Bytes) : Label where
  IsCorrupt tr := ∃ X, q = node "hp" [X] ∧ ∃ i, ActionAt tr i (LAction.user (Action.LtkRev X))
  isCorrupt_mono _ _ hle := fun ⟨X, hq, i, h⟩ => ⟨X, hq, i, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ args := revLabel (node "kdf" args)
  ptPub := some (condPub ltkPt)
  dhPubB := bpPowB (condPub ltkPt) (fun _ f => Label.ofProp (DefaultPub f))

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

section Forms

variable [Bytes.Invariants.Def]

/-- A master key: its label and usage; a fresh value. -/
def mskOk (s : Bytes) (tr : ProofTrace) : Prop :=
  (s.Invariant tr ∧ s.label tr = mskLabel ∧ s.HasUsage mskUsage tr) ∧ isFresh s = true

/-- An ephemeral exponent: secret; a fresh value. -/
def ephOk (x : Bytes) (tr : ProofTrace) : Prop :=
  (x.Invariant tr ∧ x.label tr = Label.secret ∧ x.HasUsage ephUsage tr) ∧ isFresh x = true

/-- The half-key `'g'^x`. -/
def gx (x : Bytes) : Bytes := node "exp" [pub "g", x]

/-- The long-term key `pmult(s, hp(X))` of `X`. -/
def ltkOf (s X : Bytes) : Bytes := node "pmult" [s, node "hp" [X]]

/-- The static key of the initiator `I` and the responder `R`: `em(hp(I), hp(R))^s`. -/
def statOf (I R s : Bytes) : Bytes := node "exp" [emNode (node "hp" [R]) (node "hp" [I]), s]

/-- The session key: `kdf(<dh, em(hp(I), hp(R))^s, I, R, XI, XR>)`. -/
def keyOf (dh I R XI XR s : Bytes) : Bytes := node "kdf" [⟪dh, statOf I R s, I, R, XI, XR⟫]

/-- The session string of the initiator (`init`) or the responder. -/
def sidOf (init : Bool) (I R XI XR : Bytes) : Bytes :=
  if init then ⟪I, R, XI, XR, pub "Init"⟫ else ⟪R, I, XR, XI, pub "Resp"⟫

/-- The session `tid` accepted `k`: as initiator (`XI = 'g'^tid`, the first component `XR^tid`) or
    responder (`XR = 'g'^tid`, `XI^tid`); its instance logs `Sid` with its session string only. -/
def accOk (tid k : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ ephOk tid tr ∧ ∃ (init : Bool) (I R XI XR s : Bytes), mskOk s tr ∧
    (if init then XI = gx tid ∧ k = keyOf (mkExp XR tid) I R XI XR s
     else XR = gx tid ∧ k = keyOf (mkExp XI tid) I R XI XR s) ∧
    LAction.user (Action.Sid tid (sidOf init I R XI XR)) ∈ acts ∧
    ∀ s', LAction.user (Action.Sid tid s') ∈ acts → s' = sidOf init I R XI XR

/-- A session string names the session's own half-key third. -/
def sidOk (tid s : Bytes) (tr : ProofTrace) : Prop :=
  ephOk tid tr ∧ ∃ P Q Z r, s = ⟪P, Q, gx tid, Z, r⟫

end Forms

theorem mskOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {s : Bytes} (h : mskOk s tr1) : mskOk s tr2 :=
  ⟨lift3 hle h.1, h.2⟩

theorem ephOk_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {x : Bytes} (h : ephOk x tr1) : ephOk x tr2 :=
  ⟨lift3 hle h.1, h.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .MSK s => mskOk s tr
    | .LTK A sk => ∃ s, sk = ltkOf s A ∧ mskOk s tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "kdf" [x]) ∧ derived tr.erase tid k
    | .Init x _ _ => ephOk x tr
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | MSK s => exact mskOk_later hle h
    | LTK A sk => obtain ⟨s, rfl, h⟩ := h; exact ⟨s, rfl, mskOk_later hle h⟩
    | Sessk tid k =>
      obtain ⟨hk, hx, hd⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, derived_later he hd⟩
    | Init x A B => exact ephOk_later hle h

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Accept tid k => accOk tid k acts tr
    | .Sid tid s => sidOk tid s tr
    | _ => True

#tamarin_proof_trace_invariant

/-- The public powers by the base are closed under dropping known atoms (D210). -/
instance : Tamarin.DHDrop := ⟨fun _ _ => Tamarin.dhDropAt_bpPowB (fun _ _ => rfl) (condPub_down _)
  (fun _ _ _ hf hd => .inr (defaultPub_drop hf fun a ha => (hd a ha).1))⟩

/-- The public scalars of points and their pairings are closed (D153, D210). -/
instance : Tamarin.BPDrop := ⟨fun tr _ => .inr (Tamarin.bpDropAt_bpPowB rfl (fun _ _ => rfl) (condPub_down _) tr)⟩

#tamarin_proof_attacker_bp

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## Messages -/

theorem ek (xs : List Bytes) : app sig "kdf" xs = node "kdf" xs := app_free sig_known rfl (by decide)
theorem eh (xs : List Bytes) : app sig "hp" xs = node "hp" xs := app_free sig_known rfl (by decide)
theorem kdf_role : AppRoles.role "kdf" = some .kdf := rfl

theorem pub_view (hbd : BytesDisjoint) (s : String) : (pub s).view? AppF = none := hbd.app_lit _

theorem atom_of_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : dhFactors x = [(x, 1)] :=
  dhFactors_of_none (view_of_fresh hbd h)

theorem dhAtom_of_fresh (hbd : BytesDisjoint) {x : Bytes} (h : isFresh x = true) : DHAtom x :=
  DHAtom.of_view (view_of_fresh hbd h)

theorem exp_eq (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp sig_dh x e
theorem em_eq (p q : Bytes) : em(p, q) = mkEm p q := app_em sig_dh sig_bp p q

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : isFresh x = true) : pub "g" ^ₜ x = gx x := by
  rw [exp_eq]; exact mkExp_atom (pub_view hbd "g") (ne_one_of_view (view_of_fresh hbd hx))

theorem gx_mkExp (hbd : BytesDisjoint) {x : Bytes} (hx : isFresh x = true) : gx x = mkExp (pub "g") x :=
  (mkExp_atom (pub_view hbd "g") (ne_one_of_view (view_of_fresh hbd hx))).symm

theorem gx_inj {x y : Bytes} (h : gx x = gx y) : x = y := by
  have := (node_inj h).2; simpa using this

theorem mkMult_one_right {x : Bytes} (hx : dhFactors x = [(x, 1)]) : mkMult [x, node "one" []] = x := by
  have : mkMult [x, node "one" []] = mkMult [x] := mkMult_eq_of_fw fun a => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_one]
  rw [this, mkMult_atom hx]

theorem mkMult_one_left {x : Bytes} (hx : dhFactors x = [(x, 1)]) : mkMult [node "one" [], x] = x := by
  have : mkMult [node "one" [], x] = mkMult [x] := mkMult_eq_of_fw fun a => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dhFactors_one, List.nil_append]
  rw [this, mkMult_atom hx]

theorem bpSplit_hp (X : Bytes) : bpSplit (node "hp" [X]) = (node "one" [], node "hp" [X]) := by
  simp [bpSplit, view_node]

/-- `pmult(s, hp(X))` of a fresh `s`. -/
theorem pmult_hp (hbd : BytesDisjoint) {s X : Bytes} (hs : isFresh s = true) : pmult(s, hp(X)) = ltkOf s X := by
  show app sig "pmult" [s, app sig "hp" [X]] = _
  rw [eh, app_pmult sig_dh sig_bp]
  unfold mkPMult
  rw [bpSplit_hp]
  simp only [mkMult_one_right (atom_of_fresh hbd hs), ne_one_of_view (view_of_fresh hbd hs), ↓reduceIte]
  rfl

theorem mkExp_em {args : List Bytes} {s : Bytes} (hs : s ≠ node "one" []) :
    mkExp (node "em" args) s = node "exp" [node "em" args, s] := by
  unfold mkExp; simp [hs, view_node]

theorem emNode_exp {p q s : Bytes} (hs : s ≠ node "one" []) :
    mkExp (emNode p q) s = node "exp" [emNode p q, s] := by
  unfold emNode; split <;> exact mkExp_em hs

/-- The initiator's static key `em(hp(R), pmult(s, hp(I)))`. -/
theorem stat_init (hbd : BytesDisjoint) {s I R : Bytes} (hs : isFresh s = true) :
    mkEm (node "hp" [R]) (ltkOf s I) = statOf I R s := by
  unfold mkEm ltkOf
  rw [bpSplit_hp, bpSplit_pmult]
  show mkExp (emNode (node "hp" [R]) (node "hp" [I])) (mkMult [node "one" [], s]) = _
  rw [mkMult_one_left (atom_of_fresh hbd hs)]
  exact emNode_exp (ne_one_of_view (view_of_fresh hbd hs))

/-- The responder's static key `em(pmult(s, hp(R)), hp(I))`. -/
theorem stat_resp (hbd : BytesDisjoint) {s I R : Bytes} (hs : isFresh s = true) :
    mkEm (ltkOf s R) (node "hp" [I]) = statOf I R s := by
  unfold mkEm ltkOf
  rw [bpSplit_hp, bpSplit_pmult]
  show mkExp (emNode (node "hp" [R]) (node "hp" [I])) (mkMult [s, node "one" []]) = _
  rw [mkMult_one_right (atom_of_fresh hbd hs)]
  exact emNode_exp (ne_one_of_view (view_of_fresh hbd hs))

theorem emArgs_pub (hbd : BytesDisjoint) (s : String) : emArgs? (pub s) = none := by
  unfold emArgs?; rw [pub_view hbd]

/-- The base `'g'` has the default public powers. -/
theorem defaultG (hbd : BytesDisjoint) : DefaultDHPubAt (pub "g") := fun f => by
  show bpPowB (condPub ltkPt) (fun _ f => Label.ofProp (DefaultPub f)) (pub "g") f = _
  rw [bpPowB_of_none (emArgs_pub hbd "g")]

theorem defaultPub_atom {x : Bytes} (hx : dhFactors x = [(x, 1)]) : DefaultPub x := by
  refine ⟨x, fun a ha => ?_⟩
  rw [fw_atomic hx] at ha ⊢
  by_cases h : x = a
  · subst h; simp
  · simp [h] at ha

theorem hp_publishable (X : Bytes) (tr : ProofTrace) (hX : isPub X = true) : (node "hp" [X]).Publishable tr :=
  node_publishable fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact isPub_publishable hX tr

theorem gx_publishable (hbd : BytesDisjoint) {x : Bytes} {tr : ProofTrace} (h : ephOk x tr) :
    (gx x).Publishable tr :=
  exp_atom_publishable (pub_publishable "g" tr) h.1.1 (atom_of_fresh hbd h.2) (defaultG hbd)

theorem stat_Invariant {I R s : Bytes} {tr : ProofTrace} (hI : isPub I = true) (hR : isPub R = true)
    (hs : s.Invariant tr) : (statOf I R s).Invariant tr := by
  refine exp_Invariant.2 ⟨?_, hs⟩
  unfold emNode
  split
  · exact node_Invariant_other (shape_em _) fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (hp_publishable _ tr hR).1
      · exact (hp_publishable _ tr hI).1
  · exact node_Invariant_other (shape_em _) fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (hp_publishable _ tr hI).1
      · exact (hp_publishable _ tr hR).1

theorem key_Invariant {dh I R XI XR s : Bytes} {tr : ProofTrace} (hdh : dh.Invariant tr) (hI : isPub I = true)
    (hR : isPub R = true) (hXI : XI.Invariant tr) (hXR : XR.Invariant tr) (hs : s.Invariant tr) :
    (keyOf dh I R XI XR s).Invariant tr := by
  unfold keyOf
  rw [node_Invariant_kdf kdf_role (by decide)]
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha
  refine tuple_Invariant sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hdh, stat_Invariant hI hR hs, (isPub_publishable hI tr).1, (isPub_publishable hR tr).1, hXI, hXR⟩

/-! ## The rules keep the invariant -/

theorem setup_ok : RuleInvF KGC_Setup (fun _ _ => (fun _ => mskLabel, mskUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, KGC_Setup], ?_⟩
  intro tr' hle _ _
  have hok : mskOk fr[0] tr' := ⟨lift3 hle (hfr 0 (by decide)), (hfresh 0 (by decide)).1⟩
  refine ⟨?_, by simp [KGC_Setup]⟩
  intro c hc
  simp only [KGC_Setup, List.mem_singleton] at hc
  subst hc
  exact hok⟩

theorem request_ok (hbd : BytesDisjoint) : RuleInv KGC_request (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.MSK σ.s))) (by simp [KGC_request])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, KGC_request], ?_⟩
  intro tr' hle _ _
  refine ⟨?_, by simp [KGC_request]⟩
  intro c hc
  simp only [KGC_request, List.mem_singleton] at hc
  subst hc
  exact ⟨σ.s, pmult_hp hbd h1.2, mskOk_later hle h1⟩⟩

theorem reveal_ltk_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.LTK σ.ID σ.skID))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨s, hsk, hs⟩ := hp
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  rw [hsk]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.ID) (by simp [Reveal_ltk])
  have hs' := mskOk_later hle hs
  have hhp := hp_publishable σ.ID tr' hwf.1
  refine ⟨pmult_Invariant.2 ⟨hs'.1.1, hhp.1⟩, ?_⟩
  unfold ltkOf
  rw [pmult_label, pmultLabel_some rfl, Label.meet_canFlow]
  refine ⟨hhp.2, fun trL hleL _ => ⟨s, fun a ha => mem_dhAtoms_of_fw ha, .inr ?_, fun a _ hne => absurd rfl hne⟩⟩
  exact ⟨defaultPub_atom (atom_of_fresh bytes_disjoint hs.2), σ.ID, rfl, i, actionAt_later hleL hi⟩⟩

theorem reveal_msk_ok : RuleInv Reveal_master_key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.MSK σ.msk))) (by simp [Reveal_master_key])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [eventInv_mkInstance, Reveal_master_key, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_master_key], ?_⟩
  intro m hm
  simp only [Reveal_master_key, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.MskRev) (by simp [Reveal_master_key])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem reveal_sessk_ok : RuleInv Reveal_session_key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.ey σ.sek))) (by simp [Reveal_session_key])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hx⟩, hd⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Reveal_session_key, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_session_key], ?_⟩
  intro m hm
  simp only [Reveal_session_key, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.ey) (by simp [Reveal_session_key])
  have he := Trace.erase.mono tr tr' hle
  rw [hx] at hd ⊢
  rw [node_label_kdf kdf_role (by decide)]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  left
  show (revLabel (node "kdf" [x])).IsCorrupt trL
  exact ⟨σ.ey, i, actionAt_later hleL hi, derived_later hleL (derived_later he hd)⟩⟩

theorem init1_ok (hbd : BytesDisjoint) :
    RuleInvF Init_1 (fun _ _ => (fun _ => Label.secret, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ _
  have hok : ephOk fr[0] tr := ⟨hfr 0 (by decide), (hfresh 0 (by decide)).1⟩
  refine ⟨by simp [eventInv_mkInstance, Init_1], ?_⟩
  intro tr' hle _ _
  have hok' := ephOk_later hle hok
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_singleton] at hc
    subst hc
    exact hok'
  · intro m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    show (pub "g" ^ₜ fr[0]).Publishable tr'
    rw [gx_eq hbd hok.2]
    exact gx_publishable hbd hok'⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hA, hB, -, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init σ.ex σ.A σ.B))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.LTK σ.A σ.skA))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨s, hsk, hs⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h3
  have hX : Init_2.X σ fr = gx σ.ex := gx_eq hbd h1.2
  have hkey : Init_2.sessKey σ fr = keyOf (mkExp σ.Y σ.ex) σ.A σ.B (gx σ.ex) σ.Y s := by
    show kdf(⟪σ.Y ^ₜ σ.ex, em(hp(σ.B), σ.skA), σ.A, σ.B, Init_2.X σ fr, σ.Y⟫) = _
    rw [hX, ek, exp_eq, em_eq, eh, hsk, stat_init hbd hs.2]
    rfl
  have hki : (Init_2.sessKey σ fr).Invariant tr := by
    rw [hkey]
    exact key_Invariant (mkExp_Invariant h3.1 h1.1.1) hA hB (gx_publishable hbd h1).1 h3.1 hs.1.1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨hki, h1, true, σ.A, σ.B, gx σ.ex, σ.Y, s, hs, ⟨rfl, hkey⟩, ?_, ?_⟩
      · simp [Init_2, sidOf, hX]
      · intro s' hs'
        simp [Init_2] at hs'
        rw [hs', hX]; rfl
    · refine ⟨h1, σ.A, σ.B, σ.Y, pub "Init", ?_⟩
      rw [hX]
  · intro tr' hle _ hlog
    refine ⟨?_, by simp [Init_2]⟩
    intro c hc
    simp only [Init_2, List.mem_singleton] at hc
    subst hc
    obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Accept σ.ex (Init_2.sessKey σ fr)) (by simp [Init_2])
    exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hki, ⟨_, hkey⟩, i, hi⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) :
    RuleInvF Resp_1 (fun _ _ => (fun _ => Label.secret, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨hB, -, -, hA⟩ := hwf
  have hok : ephOk fr[0] tr := ⟨hfr 0 (by decide), (hfresh 0 (by decide)).1⟩
  have h2 := hprems (Prem.persistent (LFact.user (Fact.LTK σ.B σ.skB))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨s, hsk, hs⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h3
  have hY : Resp_1.Y σ fr = gx fr[0] := gx_eq hbd hok.2
  have hkey : Resp_1.sessKey σ fr = keyOf (mkExp σ.X fr[0]) σ.A σ.B σ.X (gx fr[0]) s := by
    show kdf(⟪σ.X ^ₜ fr[0], em(σ.skB, hp(σ.A)), σ.A, σ.B, σ.X, Resp_1.Y σ fr⟫) = _
    rw [hY, ek, exp_eq, em_eq, eh, hsk, stat_resp hbd hs.2]
    rfl
  have hki : (Resp_1.sessKey σ fr).Invariant tr := by
    rw [hkey]
    exact key_Invariant (mkExp_Invariant h3.1 hok.1.1) hA hB h3.1 (gx_publishable hbd hok).1 hs.1.1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨hki, hok, false, σ.A, σ.B, σ.X, gx fr[0], s, hs, ⟨rfl, hkey⟩, ?_, ?_⟩
      · simp [Resp_1, sidOf, hY]
      · intro s' hs'
        simp [Resp_1] at hs'
        rw [hs', hY]; rfl
    · refine ⟨hok, σ.B, σ.A, σ.X, pub "Resp", ?_⟩
      rw [hY]; rfl
  · intro tr' hle _ hlog
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [Resp_1, List.mem_singleton] at hc
      subst hc
      have hi := actionAt_of_loggedAt hlog (a := Action.Accept fr[0] (Resp_1.sessKey σ fr)) (by simp [Resp_1]; rfl)
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hki, ⟨_, hkey⟩, _, hi⟩
    · intro m hm
      simp only [Resp_1, List.mem_singleton] at hm
      subst hm
      rw [hY]
      exact gx_publishable hbd (ephOk_later hle hok)⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, (request_ok hbd).toF⟩
  · exact ⟨_, reveal_ltk_ok.toF⟩
  · exact ⟨_, reveal_msk_ok.toF⟩
  · exact ⟨_, reveal_sessk_ok.toF⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, (init2_ok hbd).toF⟩
  · exact ⟨_, resp1_ok hbd⟩

/-! ## The lemma -/

theorem msk_rev {T : ProofTrace} {j : Nat} {s : Bytes} {E : ExecTrace} (h1 : mskOk s (T.prefix j))
    (h : (s.label T).IsCorrupt E) : ∃ i, ActionAt E i (LAction.user Action.MskRev) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h1.1.1), h1.1.2.1] at h; exact h

theorem eph_secret {T : ProofTrace} {j : Nat} {x : Bytes} {E : ExecTrace} (h1 : ephOk x (T.prefix j))
    (h : (x.label T).IsCorrupt E) : False := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h1.1.1), h1.1.2.1] at h
  exact Label.not_isCorrupt_secret _ h

/-- **The static key `em(hp(I), hp(R))^s` is corrupt only if the master key is, or the long-term key
    of `I` or `R` was revealed** (the base-aware rule, D210): the public powers of the base
    `em(hp(I), hp(R))` are the products of public scalars of `hp(I)` and `hp(R)`. -/
theorem stat_corrupt (hbd : BytesDisjoint) {T : ProofTrace} {E : ExecTrace} {I R s : Bytes} {j : Nat}
    (hs : mskOk s (T.prefix j)) (h : ((statOf I R s).label T).IsCorrupt E) :
    (∃ i, ActionAt E i (LAction.user Action.MskRev)) ∨ (∃ i, ActionAt E i (LAction.user (Action.LtkRev I))) ∨
      ∃ i, ActionAt E i (LAction.user (Action.LtkRev R)) := by
  unfold statOf at h
  have hd := (exp_corrupt_iff.1 h).2
  have hx := atom_of_fresh hbd hs.2
  -- a public scalar with atoms of `hp(I)` or `hp(R)`: its agent's key was revealed
  have hpt : ∀ p, (p = node "hp" [I] ∨ p = node "hp" [R]) → ∀ f, ((condPub ltkPt) p f).IsCorrupt E →
      (∃ i, ActionAt E i (LAction.user (Action.LtkRev I))) ∨ ∃ i, ActionAt E i (LAction.user (Action.LtkRev R)) := by
    rintro p hp f ⟨-, X, hX, i, hi⟩
    rcases hp with rfl | rfl
    · have := (node_inj hX).2; simp only [List.cons.injEq, and_true] at this; subst this; exact .inl ⟨i, hi⟩
    · have := (node_inj hX).2; simp only [List.cons.injEq, and_true] at this; subst this; exact .inr ⟨i, hi⟩
  unfold emNode at hd
  split at hd
  · rcases dhPartB_em_atom (fun _ _ => rfl) hx hd with h' | ⟨f, -, hc⟩ | ⟨f, -, hc⟩
    · exact .inl (msk_rev hs h')
    · exact .inr (hpt _ (.inr rfl) f hc)
    · exact .inr (hpt _ (.inl rfl) f hc)
  · rcases dhPartB_em_atom (fun _ _ => rfl) hx hd with h' | ⟨f, -, hc⟩ | ⟨f, -, hc⟩
    · exact .inl (msk_rev hs h')
    · exact .inr (hpt _ (.inl rfl) f hc)
    · exact .inr (hpt _ (.inr rfl) f hc)

/-- **`key_secrecy_WPFS`**, proven with Bob DyLean's methodology: a known session key
    `kdf(<Y^test, em(hp(I), hp(R))^msk, I, R, XI, XR>)` was revealed by a session with the same `kdf`
    argument (the test itself, or a matching session), or all components are corrupt. With a matching
    session, `Y = 'g'^m` and `Y^test = 'g'^(m*test)` of two secret exponents is not; without one, the
    static key gives `MskRev()`, `LtkRev(A)` or `LtkRev(B)`. -/
theorem key_secrecy_WPFS_proof : key_secrecy_WPFS := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ i1 i2 test A B X Y role1 k ⟨hi, hK, hS⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hacc : accOk test k ri.actions (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, hex, init, I, R, XI, XR, s, hs, hcase, -, hsiduniq⟩ := hacc
  obtain ⟨riS, hriS, hmS⟩ := hS
  obtain rfl := eventLoggedAt_unique hriS hri
  have hsid := hsiduniq _ hmS
  -- the test's view: `X` is its own half-key, `Y` its peer's, and `Y^test` the first component
  have hview : X = gx test ∧ k = keyOf (mkExp Y test) I R XI XR s ∧
      ((A = I ∧ B = R ∧ X = XI ∧ Y = XR ∧ role1 = pub "Init" ∧ init = true) ∨
       (A = R ∧ B = I ∧ X = XR ∧ Y = XI ∧ role1 = pub "Resp" ∧ init = false)) := by
    cases init
    · simp only [sidOf, Bool.false_eq_true, ↓reduceIte] at hsid hcase
      obtain ⟨hA, hB, hX, hY, hr⟩ := tuple5_inj hsid
      refine ⟨hX.trans hcase.1, ?_, .inr ⟨hA, hB, hX, hY, hr, rfl⟩⟩
      rw [hcase.2, hY]
    · simp only [sidOf, ↓reduceIte] at hsid hcase
      obtain ⟨hA, hB, hX, hY, hr⟩ := tuple5_inj hsid
      refine ⟨hX.trans hcase.1, ?_, .inl ⟨hA, hB, hX, hY, hr, rfl⟩⟩
      rw [hcase.2, hY]
  obtain ⟨hX, hk, hroles⟩ := hview
  -- the key is known, so its label is corrupt
  obtain ⟨hki, hkc⟩ := known_corrupt hinv hK
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), hk] at hkc
  unfold keyOf at hkc
  rcases kdf_corrupt kdf_role (by decide) hkc with ⟨tid, n, hn, j', hj'⟩ | hargs
  · -- a session `tid` that accepted the key revealed it: the test, or a matching session
    obtain ⟨ri', hri', hm'⟩ := hj'
    have hacc' : accOk tid _ ri'.actions (trP.prefix j') :=
      Trace.eventInv_of_eventLoggedAt ri' j' trP hinv hri' _ hm'
    obtain ⟨-, -, init', I', R', XI', XR', s', -, hcase', hsid', -⟩ := hacc'
    have hsame : ∀ dh', node "kdf" [⟪mkExp Y test, statOf I R s, I, R, XI, XR⟫] = keyOf dh' I' R' XI' XR' s' →
        I' = I ∧ R' = R ∧ XI' = XI ∧ XR' = XR := by
      intro dh' he
      have ha := (node_inj he).2
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨-, -, h3, h4, h5, h6⟩ := tuple6_inj ha
      exact ⟨h3.symm, h4.symm, h5.symm, h6.symm⟩
    have hSid : ActionAt trP.erase j' (LAction.user (Action.Sid tid (sidOf init' I' R' XI' XR'))) := ⟨ri', hri', hsid'⟩
    cases init'
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcase'
      obtain ⟨hgt, hk'⟩ := hcase'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hsame _ hk'
      simp only [sidOf, Bool.false_eq_true, ↓reduceIte] at hSid
      rcases hroles with ⟨hA, hB, hXI, hYR, hr, -⟩ | ⟨hA, hB, hXR, hYI, hr, -⟩
      · -- the test is the initiator: `tid` is a matching responder
        right; left
        refine ⟨tid, j', pub "Resp", ⟨?_, by rw [hr]; exact pub_ne (by decide)⟩, .inl ⟨n, hn⟩⟩
        rw [hA, hB, hXI, hYR]; exact hSid
      · -- the test is the responder: `tid` has its half-key, so it is the test
        left
        have : tid = test := gx_inj (hgt.symm.trans (hXR.symm.trans hX))
        subst this
        exact ⟨n, hn⟩
    · simp only [↓reduceIte] at hcase'
      obtain ⟨hgt, hk'⟩ := hcase'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hsame _ hk'
      simp only [sidOf, ↓reduceIte] at hSid
      rcases hroles with ⟨hA, hB, hXI, hYR, hr, -⟩ | ⟨hA, hB, hXR, hYI, hr, -⟩
      · left
        have : tid = test := gx_inj (hgt.symm.trans (hXI.symm.trans hX))
        subst this
        exact ⟨n, hn⟩
      · right; left
        refine ⟨tid, j', pub "Init", ⟨?_, by rw [hr]; exact pub_ne (by decide)⟩, .inl ⟨n, hn⟩⟩
        rw [hA, hB, hXR, hYI]; exact hSid
  · -- all components of the argument are corrupt
    have hm := hargs _ (List.mem_singleton.2 rfl)
    have hK1 := tuple_corrupt sig_known rfl hm (mkExp Y test) (by simp)
    have hK2 := tuple_corrupt sig_known rfl hm (statOf I R s) (by simp)
    by_cases hmatch : ∃ matching i3 role2,
        ActionAt trP.erase i3 (LAction.user (Action.Sid matching ⟪B, A, Y, X, role2⟫)) ∧ ¬role1 = role2
    · -- a matching session: `Y = 'g'^m`, and `Y^test = 'g'^(m*test)` is secret
      exfalso
      obtain ⟨m, i3, role2, ⟨riM, hriM, hmM⟩, -⟩ := hmatch
      have hsm : sidOk m ⟪B, A, Y, X, role2⟫ (trP.prefix i3) :=
        Trace.eventInv_of_eventLoggedAt riM i3 trP hinv hriM _ hmM
      obtain ⟨hmOk, P, Q, Z, r, he⟩ := hsm
      obtain ⟨-, -, hYm, -, -⟩ := tuple5_inj he
      rw [hYm, gx_mkExp hbd hmOk.2] at hK1
      rcases exp_exp_corrupt (pub_view hbd "g") (dhAtom_of_fresh hbd hex.2) (dhAtom_of_fresh hbd hmOk.2) hK1
        (defaultG hbd) with h' | h'
      · exact eph_secret hex h'
      · exact eph_secret hmOk h'
    · -- no matching session: the static key gives a reveal
      right; right
      refine ⟨hmatch, ?_⟩
      rcases stat_corrupt hbd hs hK2 with h' | h' | h'
      · exact .inr (.inr h')
      · rcases hroles with ⟨hA, hB, -⟩ | ⟨hA, hB, -⟩
        · exact .inr (.inl (by rw [hA]; exact h'))
        · exact .inl (by rw [hB]; exact h')
      · rcases hroles with ⟨hA, hB, -⟩ | ⟨hA, hB, -⟩
        · exact .inl (by rw [hB]; exact h')
        · exact .inr (.inl (by rw [hA]; exact h'))

end RYY
