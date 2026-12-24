/-
  Design document §16 (D70): the lemma `CK_secure` of `examples/ake/dh/UM_one_pass_fix.spthy` (the
  one-pass Unified Model with session expiry), proven with Bob DyLean's methodology, without
  hypotheses.

  The labels: a long-term key of `A` is corrupt once `Corrupt(A)` is logged; ephemeral exponents are
  never corrupt: the session-state reveals never fire, as their premise `!SessionState(sid, ~x, $A)`
  swaps the actor and the exponent of the stored fact, so its second argument would be public and
  fresh. The hash of a session key is also corrupt once a session that derived it logged
  `BeforeExpire` (both reveals of a session key log it, the corrupting one with `Corrupt` of the
  session's actor). A registered long-term key is the fresh value of the position before its
  `KeyReg` (D62), so `keyreg_unique` makes an agent's long-term keys one.

  A known key of a session: its component `(g^eb)^ex` (initiator) or `(g^ea)^eb` (responder) is
  corrupt, so a long-term key is (an ephemeral exponent is not); or a session with the same key
  revealed it. That session is the test session or its partner: the components of the keys give
  the agents, the peer's long-term key and, with `half_key` or `mkExp_right_cancel`, the half-key.
  `corrupt_and_reveal_not_too_early` puts the reveal before the expiry.
-/
import Distribution.examples.ake.dh.UM_one_pass_fix.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace UM_one_pass_fix

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels and usages -/

/-- The label of `A`'s long-term keys: corrupt once `Corrupt(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Corrupt A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "UMLtk", tag := "", data := some A }
def ephUsage : Usage := { type := "UMEph", tag := "", data := none }

/-- The session `tid` derived the key `k`, at `j`. -/
def derived (tr : ExecTrace) (j : Nat) (tid k : Bytes) : Prop :=
  ∃ role, ActionAt tr j (LAction.user (Action.Complete tid role k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {j : Nat} {tid k : Bytes}
    (h : derived tr1 j tid k) : derived tr2 j tid k :=
  let ⟨r, h⟩ := h; ⟨r, actionAt_later hle h⟩

/-- Corrupt once a session that derived the key `k` logged `BeforeExpire` (a reveal of its key). -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i j, ActionAt tr i (LAction.user (Action.BeforeExpire tid)) ∧ derived tr j tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, j, hi, hj⟩ => ⟨tid, i, j, actionAt_later hle hi, derived_later hle hj⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  hashLabel x := revLabel (node "h" [x])

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A long-term key of `A`: its label and usage. -/
def ltkOk (l A : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr

/-- An ephemeral exponent: never corrupt. -/
def ephOk (e : Bytes) (tr : ProofTrace) : Prop :=
  e.Invariant tr ∧ e.label tr = Label.secret ∧ e.HasUsage ephUsage tr

/-- `l` is the fresh value of the position before a `KeyReg(A)` action. -/
def keyReg (A l : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.KeyReg A)) ∧ l = freshAt (j - 1)

theorem keyReg_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {A l : Bytes} (h : keyReg A l tr1) :
    keyReg A l tr2 :=
  let ⟨j, hj, hl⟩ := h; ⟨j, actionAt_later hle hj, hl⟩

/-- A registered long-term key of `A`. -/
def ltkR (l A : Bytes) (tr : ProofTrace) : Prop := isFresh l = true ∧ ltkOk l A tr ∧ keyReg A l tr.erase

theorem ltkR_later {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) {l A : Bytes} (h : ltkR l A tr1) : ltkR l A tr2 :=
  ⟨h.1, lift3 hle h.2.1, keyReg_later (Trace.erase.mono _ _ hle) h.2.2⟩

/-- An initiator's session `sid` derived `k = h(<(g^eb)^ex, (g^eb)^ea, A, B>)`. -/
def accI (sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ A B ex ea eb, sid = ⟪A, B, pub "g" ^ₜ ex⟫ ∧ isFresh ex = true ∧ ephOk ex tr ∧ ltkR ea A tr ∧
    ltkR eb B tr ∧ k = h(⟪(pub "g" ^ₜ eb) ^ₜ ex, (pub "g" ^ₜ eb) ^ₜ ea, A, B⟫)

/-- A responder's session `sid = <B, A, X>` derived `k = h(<X^eb, (g^ea)^eb, A, B>)`. -/
def accR (sid k : Bytes) (tr : ProofTrace) : Prop :=
  ∃ B A X ea eb, sid = ⟪B, A, X⟫ ∧ IsNormal sig X ∧ X.Publishable tr ∧ ltkR ea A tr ∧ ltkR eb B tr ∧
    k = h(⟪X ^ₜ eb, (pub "g" ^ₜ ea) ^ₜ eb, A, B⟫)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkR l A tr
    | .Pk A p => ∃ l, p = pub "g" ^ₜ l ∧ ltkR l A tr
    | .I_Act ex _ _ => isFresh ex = true ∧ ephOk ex tr
    | .SessionState _ A _ => isPub A = true
    | .SessionKey sid A k => k.Invariant tr ∧ (∃ x, k = node "h" [x]) ∧ (∃ j, derived tr.erase j sid k) ∧
        ∃ B X, sid = ⟪A, B, X⟫
    | .I_Comp _ => True
    | .R_Comp _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact ltkR_later hle h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, ltkR_later hle h⟩
    | I_Act ex _ _ => exact ⟨h.1, lift3 hle h.2⟩
    | SessionState _ A _ => exact h
    | SessionKey sid A k =>
      obtain ⟨hk, hx, ⟨j, hj⟩, hs⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, ⟨j, derived_later he hj⟩, hs⟩
    | I_Comp _ => trivial
    | R_Comp _ => trivial

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Complete sid role k => k.Invariant tr ∧ ((role = pub "I" ∧ accI sid k tr) ∨ (role = pub "R" ∧ accR sid k tr))
    | .BeforeExpire sid => LAction.user (Action.SessionKeyReveal sid) ∈ acts ∨
        ∃ A B X, sid = ⟪A, B, X⟫ ∧ LAction.user (Action.Corrupt A) ∈ acts
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## Messages and Diffie-Hellman values (as in `KEAplusProofs`) -/

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem eexp (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem ltk_ne : ∀ {A : Bytes}, ltkUsage A ≠ Usage.nothing := by intro A; simp [ltkUsage, Usage.nothing]
theorem eph_ne : ephUsage ≠ Usage.nothing := by simp [ephUsage, Usage.nothing]

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : x.view? AppF = none) :
    pub "g" ^ₜ x = node "exp" [pub "g", x] := by
  rw [eexp]; exact mkExp_atom (hbd.app_lit _) (ne_one_of_view hx)

/-- `g^l` is publishable for a key `l` with an exact usage, or itself publishable. -/
theorem gx_publishable (hbd : BytesDisjoint) {l : Bytes} {L : Label} {u : Usage} {tr : ProofTrace}
    (h : l.Invariant tr ∧ l.label tr = L ∧ l.HasUsage u tr) (hu : u ≠ Usage.nothing) :
    (pub "g" ^ₜ l).Publishable tr := by
  rcases h.2.2 with hu' | hp
  · have hlv := view_of_usage hu' hu
    rw [gx_eq hbd hlv]
    exact exp_atom_publishable (pub_publishable "g" tr) h.1 (dhFactors_of_none hlv)
  · rw [eexp]; exact mkExp_publishable (dhDropAt_default (fun _ => rfl) tr) (pub_publishable "g" tr) ⟨h.1, hp⟩

/-- `(g^a)^b = g^(a*b)` for atoms. -/
theorem dhOf_eq (hbd : BytesDisjoint) {a b : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none) :
    (pub "g" ^ₜ a) ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  obtain ⟨x, y, hM⟩ := mult_node_of_atoms ha hb
  rw [gx_eq hbd ha, eexp, mkExp_exp (ne_one_of_view hb) (by rw [hM]; exact node_ne_one_of (by decide))]

/-- `(g^l)^x = (g^l)^y` gives `x = y`, for atoms. -/
theorem dh_right_inj (hbd : BytesDisjoint) {l x y : Bytes} (hl : l.view? AppF = none) (hx : x.view? AppF = none)
    (hy : y.view? AppF = none) (h : (pub "g" ^ₜ l) ^ₜ x = (pub "g" ^ₜ l) ^ₜ y) : x = y := by
  rw [dhOf_eq hbd hl hx, dhOf_eq hbd hl hy] at h
  have h' := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at h'
  rw [mkMult_comm l x, mkMult_comm l y] at h'
  have := mkMult_cancel h'
  rwa [mkMult_atom (dhFactors_of_none hx), mkMult_atom (dhFactors_of_none hy)] at this

/-- A received half-key `X` with `X^l = (g^l)^e` is `g^e` (D59). -/
theorem half_key (hbd : BytesDisjoint) {X l e : Bytes} (hX : IsNormal sig X) (hl : l.view? AppF = none)
    (he : e.view? AppF = none) (h : X ^ₜ l = (pub "g" ^ₜ l) ^ₜ e) : X = pub "g" ^ₜ e := by
  rw [dhOf_eq hbd hl he, eexp] at h
  rw [exp_half_key (isNormal_dhc hbd sig_known rfl rfl hX) hl he h, gx_eq hbd he]

/-- Two received values with `X^l = Y^l` are equal. -/
theorem base_inj (hbd : BytesDisjoint) {X Y l : Bytes} (hX : IsNormal sig X) (hY : IsNormal sig Y)
    (hl : l.view? AppF = none) (h : X ^ₜ l = Y ^ₜ l) : X = Y := by
  rw [eexp, eexp] at h
  exact mkExp_right_cancel (isNormal_dhc hbd sig_known rfl rfl hX) (isNormal_dhc hbd sig_known rfl rfl hY) hl h

/-- `g^x = g^l` for an atom `x` gives `x = l`. -/
theorem gx_left (hbd : BytesDisjoint) {x l : Bytes} (hx : x.view? AppF = none)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ l) : x = l := by
  have hg : (pub "g").view? AppF = none := hbd.app_lit _
  rw [gx_eq hbd hx, eexp] at h
  by_cases hl : l = node "one" []
  · subst hl
    unfold mkExp at h
    simp only [↓reduceIte] at h
    have := congrArg (fun b => b.view? AppF) h
    simp only [view_node, hg] at this
    cases this
  · rw [mkExp_atom hg hl] at h
    have := (node_inj h).2
    simpa using this

/-- Two session keys are equal only with equal components. -/
theorem key_inj {xs ys : List Bytes} (hl : xs.length = ys.length) (h : h(tuple sig xs) = h(tuple sig ys)) :
    xs = ys := by
  rw [eh, eh] at h
  have h' := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h'
  exact tuple_inj sig_known rfl hl h'

theorem tuple3_inj {a b c a' b' c' : Bytes} (h : ⟪a, b, c⟫ = ⟪a', b', c'⟫) : a = a' ∧ b = b' ∧ c = c' := by
  have := tuple_inj sig_known rfl (by simp) h
  simp only [List.cons.injEq, and_true] at this
  exact this

theorem dhOf_Invariant {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by
  rw [eexp]; exact mkExp_Invariant ha hb

/-- A corrupt `(g^y)^x`: one of the two keys is corrupt. -/
theorem dh_corrupt (hbd : BytesDisjoint) {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (hx : x.view? AppF = none) (hy : y.view? AppF = none)
    (h : (((pub "g" ^ₜ y) ^ₜ x).label tr).IsCorrupt trL) :
    (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL := by
  rw [dhOf_eq hbd hy hx] at h
  exact exp_mult_corrupt (dhFactors_of_none hx) (dhFactors_of_none hy) h

theorem hash_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩

theorem hash_label (x : Bytes) (tr : ProofTrace) :
    (node "h" [x]).label tr = ((Label.ofProp (AppPreds.commit (x.usage tr))).join (x.label tr)).join
      (revLabel (node "h" [x])) := by
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide)]
  rfl

/-- A public name is not a fresh value. -/
theorem pub_fresh {b : Bytes} (hp : isPub b = true) (hf : isFresh b = true) : False := by
  cases hv : b.view? Random.BytesPart.Functor with
  | none => simp [isFresh, hv] at hf
  | some v =>
    have hb : b = freshValue v.timestamp v.size := by
      have := Bytes.pack_view? Random.BytesPart.Functor b
      rw [hv] at this
      simp only at this
      rw [← this]
      cases v; rfl
    rw [hb] at hp
    simp [isPub, bytes_disjoint.lit_rnd] at hp

theorem tp3 {a b c : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr)
    (hc : c.Publishable tr) : ⟪a, b, c⟫.Publishable tr := tuple_pub (by simp) (by simp [ha, hb, hc])

/-! ## The rules keep the invariant -/

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)

theorem reg_ok (hbd : BytesDisjoint) :
    RuleInvF Register_key_honest (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have p0 := hpos 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, Register_key_honest, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  have hk : keyReg σ.A fr[0] tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [Register_key_honest]),
      p0.2.trans (congrArg freshAt (by simp [Register_key_honest]))⟩
  have hl : ltkR fr[0] σ.A tr' := ⟨p0.1, lift3 hle h0, hk⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_key_honest, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hl
    · exact ⟨fr[0], rfl, hl⟩
  · intro m hm
    simp only [Register_key_honest, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd hl.2.1 ltk_ne⟩

theorem iact_ok : RuleInvF I_Activate (fun _ _ => (fun _ => Label.secret, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ _
  simp only [I_Activate] at hwf
  have h0 := hfr 0 (by decide)
  have p0 := hpos 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, I_Activate, ActInv.inv], fun tr' hle _ _ => ?_⟩
  refine ⟨?_, by simp [I_Activate]⟩
  intro c hc
  simp only [I_Activate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨p0.1, lift3 hle h0⟩
  · exact hwf.1⟩

theorem icomp_ok (hbd : BytesDisjoint) : RuleInvF I_Complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  simp only [I_Complete] at hwf
  obtain ⟨hexf, hA, hB, -, hebf⟩ := hwf
  simp only [I_Complete, I_Complete.pB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨⟨-, he⟩, hla, l, hpl, hlb⟩ := hprems
  obtain rfl := gx_left hbd (view_of_fresh hbd hebf) hpl
  have hgb := gx_publishable hbd hlb.2.1 ltk_ne
  have hx : ⟪(pub "g" ^ₜ σ.eb) ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hgb.1 he.1, dhOf_Invariant hgb.1 hla.2.1.1,
        (isPub_publishable hA tr).1, (isPub_publishable hB tr).1⟩)
  have hk : h(⟪(pub "g" ^ₜ σ.eb) ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accI ⟪σ.A, σ.B, pub "g" ^ₜ σ.ex⟫
      h(⟪(pub "g" ^ₜ σ.eb) ^ₜ σ.ex, (pub "g" ^ₜ σ.eb) ^ₜ σ.ea, σ.A, σ.B⟫) tr :=
    ⟨σ.A, σ.B, σ.ex, σ.ea, σ.eb, rfl, hexf, he, hla, hlb, rfl⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_Complete, List.mem_singleton] at ha
    subst ha
    exact ⟨hk, .inl ⟨rfl, hacc⟩⟩
  have hj := actionAt_of_loggedAt hlog
    (a := Action.Complete (I_Complete.sid σ fr) (pub "I") (I_Complete.k σ fr)) (by simp [I_Complete])
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_Complete, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · trivial
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, ⟨tr.length, _, hj⟩, σ.B, _, rfl⟩
  · intro m hm
    simp only [I_Complete, List.mem_singleton] at hm
    subst hm
    exact tp3 (isPub_publishable hB tr') (isPub_publishable hA tr') (gx_publishable hbd (lift3 hle he) eph_ne)⟩

theorem rcomp_ok (hbd : BytesDisjoint) : RuleInvF R_Complete (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  simp only [R_Complete] at hwf
  obtain ⟨hXn, hB, -, hA, heaf⟩ := hwf
  simp only [R_Complete, R_Complete.pA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Prem.fact, stateInv_user, stateInv_In, FactInv.inv] at hprems
  obtain ⟨hX, hlb, l, hpl, hla⟩ := hprems
  obtain rfl := gx_left hbd (view_of_fresh hbd heaf) hpl
  have hga := gx_publishable hbd hla.2.1 ltk_ne
  have hx : ⟪σ.X ^ₜ σ.eb, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hX.1 hlb.2.1.1, dhOf_Invariant hga.1 hlb.2.1.1,
        (isPub_publishable hA tr).1, (isPub_publishable hB tr).1⟩)
  have hk : h(⟪σ.X ^ₜ σ.eb, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accR ⟪σ.B, σ.A, σ.X⟫ h(⟪σ.X ^ₜ σ.eb, (pub "g" ^ₜ σ.ea) ^ₜ σ.eb, σ.A, σ.B⟫) tr :=
    ⟨σ.B, σ.A, σ.X, σ.ea, σ.eb, rfl, hXn, hX, hla, hlb, rfl⟩
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R_Complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact ⟨hk, .inr ⟨rfl, hacc⟩⟩
  have hj := actionAt_of_loggedAt hlog
    (a := Action.Complete (R_Complete.sid σ fr) (pub "R") (R_Complete.k σ fr)) (by simp [R_Complete])
  refine ⟨?_, by simp [R_Complete]⟩
  intro c hc
  simp only [R_Complete, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, ⟨tr.length, _, hj⟩, σ.A, σ.X, rfl⟩⟩

theorem iexp_ok : RuleInv I_Expire (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, I_Expire, ActInv.inv], fun _ _ _ _ => ⟨by simp [I_Expire], by simp [I_Expire]⟩⟩⟩

theorem rexp_ok : RuleInv R_Expire (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, R_Expire, ActInv.inv], fun _ _ _ _ => ⟨by simp [R_Expire], by simp [R_Expire]⟩⟩⟩

theorem cltk_ok : RuleInv Corrupt_Ltk (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Corrupt_Ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ea))) (by simp [Corrupt_Ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨-, ⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [Corrupt_Ltk], ?_⟩
  intro m hm
  simp only [Corrupt_Ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Corrupt σ.A) (by simp [Corrupt_Ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem css_ok : RuleInv Corrupt_SessionState (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.SessionState σ.sid σ.x σ.A)))
    (by simp [Corrupt_SessionState])
  simp only [Prem.fact, stateInv_user] at hp
  simp only [Corrupt_SessionState] at hwf
  exact (pub_fresh hp hwf.2.1).elim⟩

theorem rss_ok : RuleInv Reveal_SessionState (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.SessionState σ.sid σ.x σ.A)))
    (by simp [Reveal_SessionState])
  simp only [Prem.fact, stateInv_user] at hp
  simp only [Reveal_SessionState] at hwf
  exact (pub_fresh hp hwf.2.1).elim⟩

theorem csk_ok : RuleInv Corrupt_SessionKey (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.sid σ.A σ.k))) (by simp [Corrupt_SessionKey])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, ⟨j, hj⟩, B, X, hs⟩ := h
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Corrupt_SessionKey, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact .inr ⟨σ.A, B, X, hs, by simp [Corrupt_SessionKey]⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Corrupt_SessionKey], ?_⟩
  intro m hm
  simp only [Corrupt_SessionKey, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.BeforeExpire σ.sid) (by simp [Corrupt_SessionKey])
  have he := Trace.erase.mono tr tr' hle
  rw [hkx, hash_label]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  right
  rw [← hkx]
  exact ⟨σ.sid, i, j, actionAt_later hleL hi, derived_later hleL (derived_later he hj)⟩⟩

theorem rsk_ok : RuleInv Reveal_SessionKey (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.SessionKey σ.sid σ.A σ.k))) (by simp [Reveal_SessionKey])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, ⟨j, hj⟩, -⟩ := h
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Reveal_SessionKey, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact .inl (by simp [Reveal_SessionKey])
  intro tr' hle _ hlog
  refine ⟨by simp [Reveal_SessionKey], ?_⟩
  intro m hm
  simp only [Reveal_SessionKey, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.BeforeExpire σ.sid) (by simp [Reveal_SessionKey])
  have he := Trace.erase.mono tr tr' hle
  rw [hkx, hash_label]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  right
  rw [← hkx]
  exact ⟨σ.sid, i, j, actionAt_later hleL hi, derived_later hleL (derived_later he hj)⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, reg_ok hbd⟩
  · exact ⟨_, iact_ok⟩
  · exact ⟨_, icomp_ok hbd⟩
  · exact ⟨_, iexp_ok.toF⟩
  · exact ⟨_, rcomp_ok hbd⟩
  · exact ⟨_, rexp_ok.toF⟩
  · exact ⟨_, cltk_ok.toF⟩
  · exact ⟨_, css_ok.toF⟩
  · exact ⟨_, csk_ok.toF⟩
  · exact ⟨_, rss_ok.toF⟩
  · exact ⟨_, rsk_ok.toF⟩

/-! ## The lemma -/

theorem key_args_Invariant {xs : List Bytes} {tr : ProofTrace} (h : (node "h" [tuple sig xs]).Invariant tr) :
    ∀ a ∈ xs, a.Invariant tr :=
  tuple_args_Invariant sig_known rfl (((node_Invariant "h" _ tr).1 h).1 _ (by simp))

/-- A component of a known session key is corrupt, with its label on the whole trace. -/
theorem comp_corrupt {trP : ProofTrace} {k : Nat} {xs : List Bytes}
    (h2 : (node "h" [tuple sig xs]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) (d : Bytes) (hd : d ∈ xs) :
    (d.label trP).IsCorrupt trP.erase := by
  have h := tuple_corrupt sig_known rfl hc d hd
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ (key_args_Invariant h2 d hd))] at h

/-- A long-term key of an agent that is never corrupted is not corrupt. -/
theorem ltk_nc {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : ltkR l A (trP.prefix j))
    (hn : ¬ ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt A))) :
    ¬ (l.label trP).IsCorrupt trP.erase := fun hc => by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1.1), h.2.1.2.1] at hc
  exact hn hc

/-- A corrupt long-term key of `A`: `A` was corrupted. -/
theorem ltk_corrupted {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : ltkR l A (trP.prefix j))
    (hc : (l.label trP).IsCorrupt trP.erase) : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt A)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.2.1.1), h.2.1.2.1] at hc
  exact hc

/-- An ephemeral exponent is not corrupt. -/
theorem eph_nc {trP : ProofTrace} {j : Nat} {e : Bytes} (h : ephOk e (trP.prefix j)) :
    ¬ (e.label trP).IsCorrupt trP.erase := fun hc => by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ h.1), h.2.1] at hc
  exact Label.not_isCorrupt_secret _ hc

/-- `keyreg_unique`: an agent's registered long-term keys are one. -/
theorem ltk_unique {trP : ProofTrace} (hres : Restrictions trP.erase) {j j' : Nat} {A l l' : Bytes}
    (h1 : ltkR l A (trP.prefix j)) (h2 : ltkR l' A (trP.prefix j')) : l = l' := by
  obtain ⟨r, hr, rfl⟩ := keyReg_later (prefix_erase_le trP j) h1.2.2
  obtain ⟨r', hr', rfl⟩ := keyReg_later (prefix_erase_le trP j') h2.2.2
  rw [hres.2.1 r r' A ⟨hr, hr'⟩]

/-- A reveal of the key of `s` (`BeforeExpire(s)`) is before the expiry of `s`, if any
    (`corrupt_and_reveal_not_too_early`). -/
theorem before_expire {tr : ExecTrace} (hres : Restrictions tr) {s : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.BeforeExpire s))) :
    (∃ l, ActionAt tr l (LAction.user (Action.Expire s)) ∧ i < l) ∨
      ¬∃ l, ActionAt tr l (LAction.user (Action.Expire s)) := by
  by_cases h : ∃ l, ActionAt tr l (LAction.user (Action.Expire s))
  · obtain ⟨l, hl⟩ := h
    exact .inl ⟨l, hl, hres.2.2.1.2 i l s ⟨hi, hl⟩⟩
  · exact .inr h

/-- A `BeforeExpire(tid)`: a `SessionKeyReveal(tid)`, or `Corrupt` of the session's actor. -/
theorem reveal_cases {trP : ProofTrace} (hinv : trP.Invariant) {tid : Bytes} {i : Nat}
    (hi : ActionAt trP.erase i (LAction.user (Action.BeforeExpire tid))) :
    ActionAt trP.erase i (LAction.user (Action.SessionKeyReveal tid)) ∨
      ∃ A B X, tid = ⟪A, B, X⟫ ∧ ActionAt trP.erase i (LAction.user (Action.Corrupt A)) := by
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hi
  rcases hS with h | ⟨A, B, X, rfl, h⟩
  · exact .inl ⟨ri, hri, h⟩
  · exact .inr ⟨A, B, X, rfl, ri, hri, h⟩

/-- **`CK_secure`**, proven with Bob DyLean's methodology: a known session key has a corrupt
    Diffie-Hellman component, which needs a corrupt long-term key, or was revealed by a session that
    derived it, which is the test session or its partner. -/
theorem CK_secure_proof : CK_secure := by
  have hbd : BytesDisjoint := bytes_disjoint
  rintro tr h _ hres i j role A B X k s sp ⟨hi, hK, rfl, rfl⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨-, -, -, -, hC⟩ := act_inv hinv hi
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rcases hC with ⟨rfl, A', B', ex, ea, eb, hs, hexf, he, hla, hlb, rfl⟩ |
    ⟨rfl, B', A', X', ea, eb, hs, hXn, hXp, hla, hlb, rfl⟩
  · -- an initiator's session `<A, B, g^ex>`
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hs
    by_cases hB : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt B))
    · exact .inr (.inr (.inl ⟨rfl, .inr (.inr hB)⟩))
    have hbc := ltk_nc hlb hB
    rw [eh] at hc hk2
    rw [hash_label] at hc
    simp only [Label.isCorrupt_join] at hc
    rcases hc with (hc | hc) | ⟨tid, i', j', hi', role', hj'⟩
    · exact (show False from hc).elim
    · have hy := comp_corrupt hk2 hc ((pub "g" ^ₜ eb) ^ₜ ex) (by simp)
      rcases dh_corrupt hbd (view_of_fresh hbd hexf) (view_of_fresh hbd hlb.1) hy with h' | h'
      · exact (eph_nc he h').elim
      · exact (hbc h').elim
    obtain ⟨-, -, -, -, hC'⟩ := act_inv hinv hj'
    rcases hC' with ⟨-, A2, B2, ex2, ea2, eb2, rfl, hexf2, -, -, hlb2, hk'⟩ |
      ⟨-, B2, A2, X2, ea2, eb2, rfl, hXn2, -, -, hlb2, hk'⟩
    · -- an initiator's session with the same key: the test session
      have hl := key_inj (by simp) hk'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, rfl, rfl⟩ := hl
      obtain rfl := ltk_unique hres hlb2 hlb
      obtain rfl := dh_right_inj hbd (view_of_fresh hbd hlb.1) (view_of_fresh hbd hexf) (view_of_fresh hbd hexf2) h1
      rcases reveal_cases hinv hi' with hr | ⟨A3, B3, X3, h3, hc3⟩
      · exact .inl ⟨i', hr⟩
      · obtain ⟨rfl, -, -⟩ := tuple3_inj h3
        exact .inr (.inr (.inl ⟨rfl, .inl ⟨i', hc3, before_expire hres hi'⟩⟩))
    · -- a responder's session with the same key: the partner
      have hl := key_inj (by simp) hk'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, rfl, rfl⟩ := hl
      obtain rfl := ltk_unique hres hlb2 hlb
      obtain rfl := half_key hbd hXn2 (view_of_fresh hbd hlb.1) (view_of_fresh hbd hexf) h1.symm
      rcases reveal_cases hinv hi' with hr | ⟨A3, B3, X3, h3, hc3⟩
      · exact .inr (.inl ⟨i', hr⟩)
      · obtain ⟨rfl, -, -⟩ := tuple3_inj h3
        exact (hB ⟨i', hc3⟩).elim
  · -- a responder's session `<A, B, X>` (actor `A`, peer `B`)
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hs
    by_cases hA : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt A))
    · exact .inr (.inr (.inr (.inl ⟨rfl, hA⟩)))
    have hac := ltk_nc hlb hA
    rw [eh] at hc hk2
    rw [hash_label] at hc
    simp only [Label.isCorrupt_join] at hc
    rcases hc with (hc | hc) | ⟨tid, i', j', hi', role', hj'⟩
    · exact (show False from hc).elim
    · have hy1 := comp_corrupt hk2 hc (X ^ₜ eb) (by simp)
      have hy2 := comp_corrupt hk2 hc ((pub "g" ^ₜ ea) ^ₜ eb) (by simp)
      have hBc : ∃ c, ActionAt trP.erase c (LAction.user (Action.Corrupt B)) := by
        rcases dh_corrupt hbd (view_of_fresh hbd hlb.1) (view_of_fresh hbd hla.1) hy2 with h' | h'
        · exact (hac h').elim
        · exact ltk_corrupted hla h'
      by_cases hI : ∃ kt k_, ActionAt trP.erase kt (LAction.user (Action.Complete ⟪B, A, X⟫ (pub "I") k_))
      · exfalso
        obtain ⟨kt, k_, hI⟩ := hI
        obtain ⟨-, -, -, -, hC''⟩ := act_inv hinv hI
        rcases hC'' with ⟨-, A3, B3, ex3, -, -, h3, hexf3, he3, -⟩ | ⟨h3, -⟩
        · obtain ⟨-, -, rfl⟩ := tuple3_inj h3
          rcases dh_corrupt hbd (view_of_fresh hbd hlb.1) (view_of_fresh hbd hexf3) hy1 with h' | h'
          · exact hac h'
          · exact eph_nc he3 h'
        · exact absurd h3 (pub_ne (by decide))
      · exact .inr (.inr (.inr (.inr (.inr ⟨hI, hBc⟩))))
    obtain ⟨-, -, -, -, hC'⟩ := act_inv hinv hj'
    rcases hC' with ⟨rfl, A2, B2, ex2, ea2, eb2, rfl, hexf2, -, -, hlb2, hk'⟩ |
      ⟨-, B2, A2, X2, ea2, eb2, rfl, hXn2, -, -, hlb2, hk'⟩
    · -- an initiator's session with the same key: the partner
      have hl := key_inj (by simp) hk'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, rfl, rfl⟩ := hl
      obtain rfl := ltk_unique hres hlb2 hlb
      obtain rfl := half_key hbd hXn (view_of_fresh hbd hlb.1) (view_of_fresh hbd hexf2) h1
      rcases reveal_cases hinv hi' with hr | ⟨A3, B3, X3, h3, hc3⟩
      · exact .inr (.inl ⟨i', hr⟩)
      · obtain ⟨rfl, -, -⟩ := tuple3_inj h3
        exact .inr (.inr (.inr (.inr (.inl ⟨j', _, hj', .inl ⟨i', hc3, before_expire hres hi'⟩⟩))))
    · -- a responder's session with the same key: the test session
      have hl := key_inj (by simp) hk'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, rfl, rfl⟩ := hl
      obtain rfl := ltk_unique hres hlb2 hlb
      obtain rfl := base_inj hbd hXn hXn2 (view_of_fresh hbd hlb.1) h1
      rcases reveal_cases hinv hi' with hr | ⟨A3, B3, X3, h3, hc3⟩
      · exact .inl ⟨i', hr⟩
      · obtain ⟨rfl, -, -⟩ := tuple3_inj h3
        exact (hA ⟨i', hc3⟩).elim

end UM_one_pass_fix
