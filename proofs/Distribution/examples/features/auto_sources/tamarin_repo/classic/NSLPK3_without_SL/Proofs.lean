/-
  Beyond Tamarin (improvement item 20, D268): the proof below, copied unchanged from
  `Distribution/examples/classic/NSLPK3/Proofs.lean` except for this comment and the import, checked against
  `examples/features/auto-sources/tamarin-repo/classic/NSLPK3-without-SL.spthy`, which is `examples/features/auto-sources/tamarin-repo/classic/NSLPK3.spthy` without its sources lemma.
  Tamarin does not decide `injective_agree`, `nonce_secrecy` of this theory within the corpus's limits (60 s, 4 GB;
  `results/replay.tsv` status `tamarin-timeout`): without the sources lemma its backward search
  meets partial deconstructions that it cannot close (the theory is an input of Tamarin's
  `--auto-sources` tests). The translator omits sources lemmas (they mention `KU`), so the Lean
  theories differ only in that lemma's text, and the proof never used it: invariants on labels
  and stored facts do the work of a sources lemma. Listed in the historical `beyond.tsv` inventory; coverage
  counts in-scope lemmas only (D80).

  The sibling's comment follows.
-/
/-
  Design document §16, step 4 (D48): the lemmas `nonce_secrecy` and `injective_agree` of
  `examples/classic/NSLPK3.spthy` (Needham-Schroeder-Lowe), proven with Bob DyLean's
  methodology. (`NSLPK3Proofs.lean` proves `nonce_secrecy` with the safety invariant.)

  The labels, usages and predicates:
  * a long-term key of `X` is known to `X` (corrupt once `RevLtk(X)` is logged);
  * both nonces of a run between `I` and `R` are known to `I` and `R`; `nr`'s usage records
    the initiator `I` and the `ni` it answers;
  * the encryption predicate of `X`'s key has a form per message, told apart by its tag:
    message 1 carries a nonce of `I` and `X`; message 2 an `nr` for `X`'s `ni`, with
    `Running(X, R, <'init', ni, nr>)` logged; message 3 an `nr` answering some `I`'s `ni`,
    with `Running(X, I, <'resp', ni, nr>)` logged.
  When `R` receives message 3, the two usages of its `nr` agree, which gives `I` and `ni`
  without an argument on fresh values.
-/
import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace NSLPK3

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of `X`'s long-term keys: corrupt once `RevLtk(X)` is logged. -/
def ltkLabel (X : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.RevLtk X))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- The label of a run's nonces: known to `I` and `R`. -/
def runLabel (I R : Bytes) : Label := (ltkLabel I).join (ltkLabel R)

def ltkUsage (X : Bytes) : Usage := { type := "NSLPK3Ltk", tag := "", data := some X }

/-- The usage of the responder's nonce: it answers `ni` of `I`. -/
def nrUsage (I ni : Bytes) : Usage := { type := "NSLPK3nr", tag := "", data := some (node "pair" [I, ni]) }

section Forms

variable [Bytes.WellFormed.Def] [Bytes.usage.Def] [Bytes.label.Def]

/-- Message 1 for `X`: `<'1', ni, I>`, with a nonce of `I` and `X`. -/
def form1 (X m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ni I, m = ⟪pub "1", ni, I⟫ ∧ ni.WellFormed tr ∧ ni.label tr = runLabel I X

/-- Message 2 for `X`: `<'2', ni, nr, R>`, with `R`'s nonce for `X`'s `ni`. -/
def form2 (X m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ni nr R, m = ⟪pub "2", ni, nr, R⟫ ∧ nr.WellFormed tr ∧ nr.label tr = runLabel X R ∧
    nr.HasUsage (nrUsage X ni) tr ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Running X R ⟪pub "init", ni, nr⟫))

/-- Message 3 for `X`: `<'3', nr>`, answering the `ni` of some `I`. -/
def form3 (X m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ nr I ni, m = ⟪pub "3", nr⟫ ∧ ni.WellFormed tr ∧ nr.WellFormed tr ∧
    ni.label tr = runLabel I X ∧ nr.HasUsage (nrUsage I ni) tr ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Running X I ⟪pub "resp", ni, nr⟫))

end Forms

instance preds : AppPreds where
  encPred u m tr := ∀ X, u = ltkUsage X → form1 X m tr ∨ form2 X m tr ∨ form3 X m tr
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    have he := Trace.erase.mono tr1 tr2 hle
    have hl : ∀ b : Bytes, b.WellFormed tr1 → b.label tr2 = b.label tr1 := fun b hb =>
      (Bytes.label.mono b tr1 tr2 hle hb).symm
    rcases h X hX with ⟨ni, I, rfl, hw, hlb⟩ | ⟨ni, nr, R, rfl, hw, hlb, hu, j, hj⟩ |
        ⟨nr, I, ni, rfl, hw, hw', hlb, hu, j, hj⟩
    · exact .inl ⟨ni, I, rfl, Bytes.WellFormed.mono _ _ _ hle hw, by rw [hl ni hw]; exact hlb⟩
    · exact .inr (.inl ⟨ni, nr, R, rfl, Bytes.WellFormed.mono _ _ _ hle hw, by rw [hl nr hw]; exact hlb,
        Bytes.HasUsage.mono _ _ _ _ hw hle hu, j, actionAt_later he hj⟩)
    · exact .inr (.inr ⟨nr, I, ni, rfl, Bytes.WellFormed.mono _ _ _ hle hw,
        Bytes.WellFormed.mono _ _ _ hle hw', by rw [hl ni hw]; exact hlb,
        Bytes.HasUsage.mono _ _ _ _ hw' hle hu, j, actionAt_later he hj⟩)
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- `Secret(A, B, m)`: `m` is known to `A` and `B`, or one of them is corrupt. -/
def secretInv (A B m : Bytes) (tr : ProofTrace) : Prop :=
  m.Invariant tr ∧ (m.label tr = runLabel A B ∨ (runLabel A B).IsCorrupt tr.erase)

theorem secretInv_later {A B m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : secretInv A B m tr1) :
    secretInv A B m tr2 := by
  obtain ⟨hi, hl⟩ := h
  refine ⟨Bytes.Invariant.mono_fast m tr1 tr2 hle hi, hl.imp (fun h => ?_) (fun h => ?_)⟩
  · rw [← Bytes.label.mono m tr1 tr2 hle (Bytes.wellFormed_of_invariant m tr1 hi)]; exact h
  · exact Label.isCorrupt_mono _ _ _ (Trace.erase.mono tr1 tr2 hle) h

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk X l => l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .Pk X p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .St_I_1 I R ni => ni.Invariant tr ∧ ni.label tr = runLabel I R
    | .St_R_1 R I ni nr => ni.Invariant tr ∧ nr.Invariant tr ∧ nr.label tr = runLabel I R ∧
        nr.HasUsage (nrUsage I ni) tr
    | .Secret A B m => secretInv A B m tr
  inv_later := by
    intro f tr1 tr2 hle h
    have hl : ∀ b : Bytes, b.Invariant tr1 → b.label tr2 = b.label tr1 := fun b hb =>
      (Bytes.label.mono b tr1 tr2 hle (Bytes.wellFormed_of_invariant b tr1 hb)).symm
    cases f with
    | Ltk X l => exact lift3 hle h
    | Pk X p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | St_I_1 I R ni =>
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, by rw [hl ni h.1]; exact h.2⟩
    | St_R_1 R I ni nr =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h1, Bytes.Invariant.mono_fast _ _ _ hle h2,
        by rw [hl nr h2]; exact h3, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ h2) hle h4⟩
    | Secret A B m => exact secretInv_later hle h

/-- `Secret(A, B, m)` as for the fact; `Commit(A, B, p)`: `A` and `B` ran with `p`, or one
    of them is corrupt. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B m => secretInv A B m tr
    | .Commit A B p =>
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running A B p))) ∨ (runLabel A B).IsCorrupt tr.erase
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages -/

theorem ea (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

theorem usage_ltk {X : Bytes} {u : Usage} (h : u = ltkUsage X) : u = ltkUsage X := h

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

theorem nrUsage_inj {I ni I' ni' : Bytes} (h : nrUsage I ni = nrUsage I' ni') : I = I' ∧ ni = ni' := by
  simp only [nrUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := (node_inj h).2
  simpa using this

/-- What a received encryption under `X`'s key gives: the encryption predicate of `X`'s key,
    or a publishable message. -/
theorem recv {X m k : Bytes} {tr : ProofTrace} (h : (node "aenc" [m, node "pk" [k]]).Publishable tr)
    (hku : k.HasUsage (ltkUsage X) tr) :
    m.Invariant tr ∧ (AppPreds.encPred (ltkUsage X) m tr ∨ m.Publishable tr) := by
  obtain ⟨hmi, he⟩ := aenc_inv h
  refine ⟨hmi, ?_⟩
  rcases he with ⟨hflow, hpred⟩ | hpm
  · rcases hku with hu | hu
    · rw [hu] at hpred; exact .inl hpred
    · exact .inr ⟨hmi, Label.canFlow_trans _ _ _ _ hflow hu⟩
  · exact .inr hpm

/-- Message 1 for `X`, from the encryption predicate of `X`'s key. -/
theorem enc_m1 {X ni I : Bytes} {tr : ProofTrace}
    (h : AppPreds.encPred (ltkUsage X) ⟪pub "1", ni, I⟫ tr) :
    ni.WellFormed tr ∧ ni.label tr = runLabel I X := by
  rcases h X rfl with ⟨ni', I', he, hw, hl⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, _, he, -⟩
  · have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, rfl, rfl⟩ := this
    exact ⟨hw, hl⟩
  · exact absurd (tuple_head he) (pub_ne (by decide))
  · exact absurd (tuple_head he) (pub_ne (by decide))

/-- Message 2 for `X`, from the encryption predicate of `X`'s key. -/
theorem enc_m2 {X ni nr R : Bytes} {tr : ProofTrace}
    (h : AppPreds.encPred (ltkUsage X) ⟪pub "2", ni, nr, R⟫ tr) :
    nr.WellFormed tr ∧ nr.label tr = runLabel X R ∧ nr.HasUsage (nrUsage X ni) tr ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running X R ⟪pub "init", ni, nr⟫)) := by
  rcases h X rfl with ⟨_, _, he, -⟩ | ⟨ni', nr', R', he, hw, hl, hu, hr⟩ | ⟨_, _, _, he, -⟩
  · exact absurd (tuple_head he) (pub_ne (by decide))
  · have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, rfl, rfl, rfl⟩ := this
    exact ⟨hw, hl, hu, hr⟩
  · exact absurd (tuple_head he) (pub_ne (by decide))

/-- Message 3 for `X`, from the encryption predicate of `X`'s key. -/
theorem enc_m3 {X nr : Bytes} {tr : ProofTrace}
    (h : AppPreds.encPred (ltkUsage X) ⟪pub "3", nr⟫ tr) :
    ∃ I ni, ni.WellFormed tr ∧ ni.label tr = runLabel I X ∧ nr.HasUsage (nrUsage I ni) tr ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running X I ⟪pub "resp", ni, nr⟫)) := by
  rcases h X rfl with ⟨_, _, he, -⟩ | ⟨_, _, _, he, -⟩ | ⟨nr', I, ni, he, hw, -, hl, hu, hr⟩
  · exact absurd (tuple_head he) (pub_ne (by decide))
  · exact absurd (tuple_head he) (pub_ne (by decide))
  · have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, rfl⟩ := this
    exact ⟨I, ni, hw, hl, hu, hr⟩

theorem runLabel_canFlow_left (I R : Bytes) (tr : ExecTrace) : (runLabel I R).CanFlow (ltkLabel I) tr :=
  Label.join_canFlow_left _ _ _

theorem runLabel_canFlow_right (I R : Bytes) (tr : ExecTrace) : (runLabel I R).CanFlow (ltkLabel R) tr :=
  Label.join_canFlow_right _ _ _

theorem runLabel_pub_left {I R : Bytes} {tr : ExecTrace} (h : (ltkLabel I).CanFlow Label.pub tr) :
    (runLabel I R).CanFlow Label.pub tr := by
  intro trL hle hc
  simp only [runLabel, Label.isCorrupt_join]
  exact .inl (h trL hle hc)

theorem runLabel_pub_right {I R : Bytes} {tr : ExecTrace} (h : (ltkLabel R).CanFlow Label.pub tr) :
    (runLabel I R).CanFlow Label.pub tr := join_canFlow_pub _ h

theorem runLabel_comm (I R : Bytes) : runLabel I R = runLabel R I := Label.join_comm _ _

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
    simp only [Register_pk, List.mem_singleton] at hm
    subst hm
    rw [ep]
    exact pk_publishable h0.1⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.RevLtk σ.A) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem i1_ok : RuleInv I_1 (fun σ _ => (fun _ => runLabel σ.I σ.R, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, -, hI⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, I_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have hp := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [I_1])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨l, hpk, hl⟩ := hp
  obtain ⟨hli, hll, hlu⟩ := lift3 hle hl
  obtain ⟨hni, hnl, -⟩ := lift3 hle (hfr 0 (by decide))
  have hnl' : fr[0].label tr' = runLabel σ.I σ.R := hnl
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hni, hnl'⟩
  intro o ho
  simp only [I_1, List.mem_singleton] at ho
  subst ho
  (try dsimp only [I_1.m1, I_1.ni]; rw [ea, hpk])
  have hIp := isPub_publishable hI tr'
  have h1p := pub_publishable "1" tr'
  have hmi : ⟪pub "1", fr[0], σ.I⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h1p.1, hni, hIp.1⟩)
  refine aenc_publishable hmi hli (Bytes.wellFormed_of_invariant _ _ hli) ?_
  by_cases hc : (ltkLabel σ.R).CanFlow Label.pub tr'.erase
  · right
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h1p, ⟨hni, (congrArg (fun L => L.CanFlow Label.pub tr'.erase) hnl').mpr (runLabel_pub_right hc)⟩, hIp⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [hll]
      refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨publishable_canFlow h1p _,
        (congrArg (fun L => L.CanFlow (ltkLabel σ.R) tr'.erase) hnl').mpr (runLabel_canFlow_right _ _ _),
        publishable_canFlow hIp _⟩
    · intro X hX
      have hu : l.usage tr' = ltkUsage σ.R := by
        rcases hlu with h | h
        · exact h
        · exact absurd (by rw [← hll]; exact h) hc
      rw [hu] at hX
      obtain rfl := ltkUsage_inj hX
      exact .inl ⟨fr[0], σ.I, rfl, Bytes.wellFormed_of_invariant _ _ hni, hnl'⟩⟩

theorem r1_ok : RuleInv R_1 (fun σ _ => (fun _ => runLabel σ.I σ.R, nrUsage σ.I σ.ni)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨hR, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [R_1])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, -, hku⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪pub "1", σ.ni, σ.I⟫,
    pk(σ.ltkR)))) (by simp [R_1])
  simp only [Prem.fact, stateInv_In, ea, ep] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I σ.pkI))) (by simp [R_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨lI, hpk, hlI⟩ := h3
  -- what message 1 gives about `ni`
  obtain ⟨hmi, hm⟩ := recv h2 hku
  have hargs := tuple_args_Invariant sig_known rfl hmi
  have hnii : σ.ni.Invariant tr := hargs σ.ni (by simp)
  have hni : σ.ni.label tr = runLabel σ.I σ.R ∨ σ.ni.Publishable tr := by
    rcases hm with hp | hpm
    · exact .inl (enc_m1 hp).2
    · exact .inr (tuple_args_publishable sig_known rfl hpm (by simp) σ.ni (by simp))
  refine ⟨by simp [eventInv_mkInstance, R_1, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hnii' := Bytes.Invariant.mono_fast _ tr tr' hle hnii
  have hni' : σ.ni.label tr' = runLabel σ.I σ.R ∨ σ.ni.Publishable tr' := by
    rcases hni with h | h
    · left; rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ _ hnii)]; exact h
    · exact .inr (Bytes.Publishable.mono_fast _ tr tr' hle h)
  obtain ⟨hnri, hnrl, hnru⟩ := lift3 hle (hfr 0 (by decide))
  have hnrl' : fr[0].label tr' = runLabel σ.I σ.R := hnrl
  have hnru' : fr[0].HasUsage (nrUsage σ.I σ.ni) tr' := hnru
  obtain ⟨hlIi, hlIl, hlIu⟩ := lift3 hle hlI
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [R_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hnii', hnri, hnrl', hnru'⟩
  intro o ho
  simp only [R_1, List.mem_singleton] at ho
  subst ho
  (try dsimp only [R_1.m1, R_1.m2, R_1.nr]; rw [ea, hpk])
  have h2p := pub_publishable "2" tr'
  have hRp := isPub_publishable hR tr'
  have hmi2 : ⟪pub "2", σ.ni, fr[0], σ.R⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h2p.1, hnii', hnri, hRp.1⟩)
  refine aenc_publishable hmi2 hlIi (Bytes.wellFormed_of_invariant _ _ hlIi) ?_
  by_cases hc : (ltkLabel σ.I).CanFlow Label.pub tr'.erase
  · right
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨h2p, ?_, ⟨hnri, (congrArg (fun L => L.CanFlow Label.pub tr'.erase) hnrl').mpr (runLabel_pub_left hc)⟩, hRp⟩
    rcases hni' with h | h
    · exact ⟨hnii', by rw [h]; exact runLabel_pub_left hc⟩
    · exact h
  · left
    refine ⟨?_, ?_⟩
    · rw [hlIl]
      refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨publishable_canFlow h2p _, ?_,
        (congrArg (fun L => L.CanFlow (ltkLabel σ.I) tr'.erase) hnrl').mpr (runLabel_canFlow_left _ _ _),
        publishable_canFlow hRp _⟩
      rcases hni' with h | h
      · rw [h]; exact runLabel_canFlow_left _ _ _
      · exact publishable_canFlow h _
    · intro X hX
      have hu : lI.usage tr' = ltkUsage σ.I := by
        rcases hlIu with h | h
        · exact h
        · exact absurd (by rw [← hlIl]; exact h) hc
      rw [hu] at hX
      obtain rfl := ltkUsage_inj hX
      obtain ⟨j, hj⟩ := actionAt_of_logged hlog
        (a := Action.Running σ.I σ.R ⟪pub "init", σ.ni, fr[0]⟫)
        (by simp only [R_1, List.mem_cons]; exact .inr (.inr (.inl rfl)))
      exact .inr (.inl ⟨σ.ni, fr[0], σ.R, rfl, Bytes.wellFormed_of_invariant _ _ hnri, hnrl', hnru', j, hj⟩)⟩

theorem i2_ok : RuleInv I_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I_1 σ.I σ.R σ.ni))) (by simp [I_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hnii, hnil⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.ltkI))) (by simp [I_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, -, hku⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In aenc(⟪pub "2", σ.ni, σ.nr, σ.R⟫,
    pk(σ.ltkI)))) (by simp [I_2])
  simp only [Prem.fact, stateInv_In, ea, ep] at h3
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [I_2])
  simp only [Prem.fact, stateInv_user] at h4
  obtain ⟨lR, hpk, hlR⟩ := h4
  obtain ⟨hmi, hm⟩ := recv h3 hku
  have hnri : σ.nr.Invariant tr := tuple_args_Invariant sig_known rfl hmi σ.nr (by simp)
  -- what message 2 gives
  have key : (σ.nr.label tr = runLabel σ.I σ.R ∧ σ.nr.HasUsage (nrUsage σ.I σ.ni) tr ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.I σ.R ⟪pub "init", σ.ni, σ.nr⟫))) ∨
      (σ.nr.Publishable tr ∧ (runLabel σ.I σ.R).IsCorrupt tr.erase) := by
    rcases hm with hp | hpm
    · obtain ⟨-, hl, hu, hr⟩ := enc_m2 hp
      exact .inl ⟨hl, hu, hr⟩
    · have hc := tuple_args_publishable sig_known rfl hpm (by simp)
      refine .inr ⟨hc σ.nr (by simp), ?_⟩
      exact corrupt_of_canFlow (by rw [← hnil]; exact (hc σ.ni (by simp)).2)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · trivial
    · rcases key with ⟨-, -, hr⟩ | ⟨-, hc⟩
      · exact .inl hr
      · exact .inr hc
    · trivial
  intro tr' hle _ hlog
  have he := Trace.erase.mono tr tr' hle
  have lbl : ∀ b : Bytes, b.Invariant tr → b.label tr' = b.label tr := fun b hb =>
    (Bytes.label.mono b tr tr' hle (Bytes.wellFormed_of_invariant b tr hb)).symm
  have hnii' := Bytes.Invariant.mono_fast _ tr tr' hle hnii
  have hnri' := Bytes.Invariant.mono_fast _ tr tr' hle hnri
  obtain ⟨hlRi, hlRl, hlRu⟩ := lift3 hle hlR
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [I_2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨hnri', ?_⟩
      rcases key with ⟨hl, -, -⟩ | ⟨-, hc⟩
      · exact .inl (by rw [lbl _ hnri]; exact hl)
      · exact .inr (Label.isCorrupt_mono _ _ _ he hc)
    · exact ⟨hnii', .inl (by rw [lbl _ hnii]; exact hnil)⟩
  intro o ho
  simp only [I_2, List.mem_singleton] at ho
  subst ho
  (try dsimp only [I_2.m2, I_2.m3]; rw [ea, hpk])
  have h3p := pub_publishable "3" tr'
  have hmi3 : ⟪pub "3", σ.nr⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h3p.1, hnri'⟩)
  refine aenc_publishable hmi3 hlRi (Bytes.wellFormed_of_invariant _ _ hlRi) ?_
  rcases key with ⟨hl, hu, -⟩ | ⟨hnp, -⟩
  · have hl' : σ.nr.label tr' = runLabel σ.I σ.R := by rw [lbl _ hnri]; exact hl
    by_cases hc : (ltkLabel σ.R).CanFlow Label.pub tr'.erase
    · right
      refine tuple_publishable sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h3p, hnri', by rw [hl']; exact runLabel_pub_right hc⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [hlRl]
        refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨publishable_canFlow h3p _, by rw [hl']; exact runLabel_canFlow_right _ _ _⟩
      · intro X hX
        have hu' : lR.usage tr' = ltkUsage σ.R := by
          rcases hlRu with h | h
          · exact h
          · exact absurd (by rw [← hlRl]; exact h) hc
        rw [hu'] at hX
        obtain rfl := ltkUsage_inj hX
        obtain ⟨j, hj⟩ := actionAt_of_logged hlog
          (a := Action.Running σ.R σ.I ⟪pub "resp", σ.ni, σ.nr⟫)
          (by simp [I_2])
        exact .inr (.inr ⟨σ.nr, σ.I, σ.ni, rfl, Bytes.wellFormed_of_invariant _ _ hnii',
          Bytes.wellFormed_of_invariant _ _ hnri', by rw [lbl _ hnii]; exact hnil,
          Bytes.HasUsage.mono _ _ tr tr' (Bytes.wellFormed_of_invariant _ _ hnri) hle hu, j, hj⟩)
  · right
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h3p, Bytes.Publishable.mono_fast _ tr tr' hle hnp⟩⟩

theorem r2_ok : RuleInv R_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_R_1 σ.R σ.I σ.ni σ.nr))) (by simp [R_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hnii, hnri, hnrl, hnru⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [R_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, -, hku⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In aenc(⟪pub "3", σ.nr⟫,
    pk(σ.ltkR)))) (by simp [R_2])
  simp only [Prem.fact, stateInv_In, ea, ep] at h3
  obtain ⟨-, hm⟩ := recv h3 hku
  -- what message 3 gives: the two usages of `nr` agree
  have key : (σ.ni.label tr = runLabel σ.I σ.R ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running σ.R σ.I ⟪pub "resp", σ.ni, σ.nr⟫))) ∨
      (runLabel σ.I σ.R).IsCorrupt tr.erase := by
    rcases hm with hp | hpm
    · obtain ⟨I', ni', -, hl, hu, hr⟩ := enc_m3 hp
      rcases hnru with hu1 | hu1
      · rcases hu with hu2 | hu2
        · obtain ⟨rfl, rfl⟩ := nrUsage_inj (hu1.symm.trans hu2)
          exact .inl ⟨hl, hr⟩
        · exact .inr (corrupt_of_canFlow (by rw [← hnrl]; exact hu2))
      · exact .inr (corrupt_of_canFlow (by rw [← hnrl]; exact hu1))
    · have hnp := tuple_args_publishable sig_known rfl hpm (by simp) σ.nr (by simp)
      exact .inr (corrupt_of_canFlow (by rw [← hnrl]; exact hnp.2))
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R_2, List.mem_singleton] at ha
    subst ha
    rcases key with ⟨-, hr⟩ | hc
    · exact .inl hr
    · exact .inr (by rw [← runLabel_comm]; exact hc)
  intro tr' hle _ _
  have he := Trace.erase.mono tr tr' hle
  have lbl : ∀ b : Bytes, b.Invariant tr → b.label tr' = b.label tr := fun b hb =>
    (Bytes.label.mono b tr tr' hle (Bytes.wellFormed_of_invariant b tr hb)).symm
  refine ⟨?_, by simp [R_2]⟩
  intro c hc
  simp only [R_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨Bytes.Invariant.mono_fast _ tr tr' hle hnri, .inl (by rw [lbl _ hnri, hnrl, runLabel_comm])⟩
  · refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hnii, ?_⟩
    rcases key with ⟨hl, -⟩ | hc
    · exact .inl (by rw [lbl _ hnii, hl, runLabel_comm])
    · exact .inr (by rw [← runLabel_comm]; exact Label.isCorrupt_mono _ _ _ he hc)⟩

theorem claim_ok : RuleInv Secrecy_claim (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Secret σ.A σ.B σ.m))) (by simp [Secrecy_claim])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [Secrecy_claim], by simp [Secrecy_claim]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Secrecy_claim, List.mem_singleton] at ha
  subst ha
  exact h⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, i1_ok⟩
  · exact ⟨_, r1_ok⟩
  · exact ⟨_, i2_ok⟩
  · exact ⟨_, r2_ok⟩
  · exact ⟨_, claim_ok⟩

/-! ## The lemmas -/

/-- A corrupt run label: one of the two long-term keys was revealed. -/
theorem run_corrupt {A B : Bytes} {tr : ExecTrace} (h : (runLabel A B).IsCorrupt tr) :
    (∃ r, ActionAt tr r (LAction.user (Action.RevLtk A))) ∨
      ∃ r, ActionAt tr r (LAction.user (Action.RevLtk B)) := by
  simp only [runLabel, Label.isCorrupt_join] at h
  exact h

/-- **`nonce_secrecy`**, proven with Bob DyLean's methodology: `Secret(A, B, s)` gives `s` the
    label of the run between `A` and `B`, and `K(s)` would make it publishable. -/
theorem nonce_secrecy_proof : nonce_secrecy := by
  intro tr h _ _ ⟨A, B, s, i, hi, ⟨j, hj⟩, hA, hB⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : secretInv A B s (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  obtain ⟨hsi, hsl⟩ := hev
  have hc : (runLabel A B).IsCorrupt trP.erase := by
    rcases hsl with hl | hc
    · obtain ⟨rj, hrj, hmj⟩ := hj
      have hkp : s.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      have e1 := Bytes.label.mono s _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant s _ hsi)
      have e2 := Bytes.label.mono s _ _ (Trace.prefix_le trP j)
        (Bytes.wellFormed_of_invariant s _ hkp.1)
      have hflow := hkp.2
      rw [e2, ← e1, hl] at hflow
      exact hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP j)) (Label.isCorrupt_pub _)
    · exact Label.isCorrupt_mono _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hc
  rcases run_corrupt hc with h' | h'
  · exact hA h'
  · exact hB h'

/-- `Commit(A, B, p)` is logged once for each `p`. An initiator's `p = <'init', ni, nr>`
    consumes the linear `St_I_1(I, R, ni)`, which only the step of `I_1` that generated `ni`
    stores; a responder's `p = <'resp', ni, nr>` consumes `St_R_1(R, I, ni, nr)`, which only
    the step of `R_1` that generated `nr` stores. The tags tell the two kinds apart. -/
theorem commit_unique (hd : TraceDisjoint Fact Action) {tr : ExecTrace} (hr : tr.Reachable transition)
    (hlin : Linear Action tr) {A B A' B' p : Bytes} {a b : Nat}
    (ha : ActionAt tr a (LAction.user (Action.Commit A B p)))
    (hb : ActionAt tr b (LAction.user (Action.Commit A' B' p))) : a = b := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have stI : ∀ h I R ni, es[h]? = some (.st (.user (Fact.St_I_1 I R ni))) →
      ∃ t, ni = freshValue t 32 ∧ h = t + 2 := by
    intro h I R ni hh
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [Register_pk, Reveal_ltk, R_1, I_2, R_2, Secrecy_claim] at hm; done)
    simp only [I_1, List.length_cons, List.length_nil] at hc hf
    obtain rfl : c = 0 := by omega
    simp only [List.getElem_cons_zero, Fact.St_I_1.injEq] at hf
    refine ⟨pre.length, ?_, by simp [I_1]⟩
    (rw [← hf.2.2]; try dsimp only [I_1.m1, I_1.ni]; rw [freshVec_get _ _ 0 (by decide)])
    rfl
  have stR : ∀ h R I ni nr, es[h]? = some (.st (.user (Fact.St_R_1 R I ni nr))) →
      ∃ t, nr = freshValue t 32 ∧ h = t + 2 := by
    intro h R I ni nr hh
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hh
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [Register_pk, Reveal_ltk, I_1, I_2, R_2, Secrecy_claim] at hm; done)
    simp only [R_1, List.length_cons, List.length_nil] at hc hf
    obtain rfl : c = 0 := by omega
    simp only [List.getElem_cons_zero, Fact.St_R_1.injEq] at hf
    refine ⟨pre.length, ?_, by simp [R_1]⟩
    (rw [← hf.2.2.2]; try dsimp only [R_1.m1, R_1.m2, R_1.nr]; rw [freshVec_get _ _ 0 (by decide)])
    rfl
  -- the state fact a commit consumes first, and the fresh value it was stored with
  have key : ∀ x A B, ActionAt (build es) x (LAction.user (Action.Commit A B p)) →
      ∃ ri t, es[x]? = some (.ev ri) ∧ ri.linear[0]? = some (t + 2) ∧
        ((∃ ni nr, p = ⟪pub "init", ni, nr⟫ ∧ ni = freshValue t 32) ∨
         (∃ ni nr, p = ⟪pub "resp", ni, nr⟫ ∧ nr = freshValue t 32)) := by
    intro x A B hx
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es x _).1 hx
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [Register_pk, Reveal_ltk, I_1, R_1, Secrecy_claim] at hact; done)
    · simp [I_2] at hact
      obtain ⟨-, -, hp⟩ := hact
      have hl4 : hs.length = 4 := by have := hstep.checks.1; simpa [I_2] using this
      match hs, hl4 with
      | [h1, h2, h3, h4], _ =>
        have hf := (hstep.prem (Prem.linear (.user (Fact.St_I_1 σ.I σ.R σ.ni)), h1) (by simp [I_2])).2
        obtain ⟨t, hni, rfl⟩ := stI _ _ _ _ hf
        exact ⟨_, t, hri, by simp [Rule.instAt, mkInstance, I_2, Prem.isLinear], .inl ⟨σ.ni, σ.nr, hp, hni⟩⟩
    · simp [R_2] at hact
      obtain ⟨-, -, hp⟩ := hact
      have hl3 : hs.length = 3 := by have := hstep.checks.1; simpa [R_2] using this
      match hs, hl3 with
      | [h1, h2, h3], _ =>
        have hf := (hstep.prem (Prem.linear (.user (Fact.St_R_1 σ.R σ.I σ.ni σ.nr)), h1) (by simp [R_2])).2
        obtain ⟨t, hnr, rfl⟩ := stR _ _ _ _ _ hf
        exact ⟨_, t, hri, by simp [Rule.instAt, mkInstance, R_2, Prem.isLinear], .inr ⟨σ.ni, σ.nr, hp, hnr⟩⟩
  obtain ⟨ra, ta, hra, hla, hpa⟩ := key a A B ha
  obtain ⟨rb, tb, hrb, hlb, hpb⟩ := key b A' B' hb
  have ht : ta = tb := by
    rcases hpa with ⟨ni, nr, hp, hn⟩ | ⟨ni, nr, hp, hn⟩ <;>
      rcases hpb with ⟨ni', nr', hp', hn'⟩ | ⟨ni', nr', hp', hn'⟩
    · have := tuple_inj sig_known rfl (by simp) (hp.symm.trans hp')
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, rfl⟩ := this
      exact (freshValue_inj₂ (hn.symm.trans hn')).1
    · exact absurd (tuple_head (hp.symm.trans hp')) (pub_ne (by decide))
    · exact absurd (tuple_head (hp.symm.trans hp')) (pub_ne (by decide))
    · have := tuple_inj sig_known rfl (by simp) (hp.symm.trans hp')
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, rfl, rfl⟩ := this
      exact (freshValue_inj₂ (hn.symm.trans hn')).1
  subst ht
  exact (hl a b 0 0 (ta + 2) ra rb hra hrb hla hlb).1

/-- **`injective_agree`**, proven with Bob DyLean's methodology: the invariant of
    `Commit(A, B, p)` gives `Running(A, B, p)` or a corrupt run label, and `Commit` is logged
    once for each `p`. -/
theorem injective_agree_proof : injective_agree := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr h hlin _ A B p i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  have hi' := hi
  obtain ⟨ri, hri, hmem⟩ := hi'
  have hev : (∃ j, ActionAt (trP.prefix i).erase j (LAction.user (Action.Running A B p))) ∨
      (runLabel A B).IsCorrupt (trP.prefix i).erase :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rcases hev with ⟨j, hj⟩ | hc
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt, fun ⟨_, _, i2, hi2, hne⟩ => hne (commit_unique hd h hlin hi hi2)⟩
  · rcases run_corrupt (Label.isCorrupt_mono _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hc)
      with h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')

end NSLPK3
