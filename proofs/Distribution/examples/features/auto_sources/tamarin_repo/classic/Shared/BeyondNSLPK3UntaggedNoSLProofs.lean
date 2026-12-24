/-
  Beyond Tamarin (improvement item 20, D268): the proof below, copied unchanged from
  `Distribution/examples/classic/NSLPK3_untagged/Proofs.lean` except for this comment and the import, checked against
  `examples/features/auto-sources/tamarin-repo/classic/NSLPK3_untagged-without-SL.spthy`, which is `examples/features/auto-sources/tamarin-repo/classic/NSLPK3_untagged.spthy` without its sources lemma.
  Tamarin does not decide `nonce_secrecy` of this theory within the corpus's limits (60 s, 4 GB;
  `results/replay.tsv` status `tamarin-timeout`): without the sources lemma its backward search
  meets partial deconstructions that it cannot close (the theory is an input of Tamarin's
  `--auto-sources` tests). The translator omits sources lemmas (they mention `KU`), so the Lean
  theories differ only in that lemma's text, and the proof never used it: invariants on labels
  and stored facts do the work of a sources lemma. Listed in the historical `beyond.tsv` inventory; coverage
  counts in-scope lemmas only (D80).

  The sibling's comment follows.
-/
/-
  Design document §16 (D70): the lemma `nonce_secrecy` of `examples/classic/NSLPK3_untagged.spthy`
  (Needham-Schroeder-Lowe without tags), proven with Bob DyLean's methodology, without hypotheses.

  As for the tagged version (`NSLPK3DyLeanProofs`), without tags: the encryption predicate of
  `X`'s key has a form per message, told apart by their shapes instead of tags. Message 1 is a
  pair `<ni, I>` whose second component is a public name; message 2 a triple `<ni, nr, R>` whose
  `nr` is a fresh atom; message 3 a fresh atom `nr`. A public name is no pair, and a fresh atom
  is no pair (the agents check the names they receive against public keys, `!Pk(I, …)`, which
  exist for public names only).
-/
import Distribution.examples.features.auto_sources.tamarin_repo.classic.Shared.BeyondNSLPK3UntaggedNoSL
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace NSLPK3_untagged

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

/-- Message 1 for `X`: `<ni, I>` with a public name `I` and a nonce of `I` and `X`. -/
def form1 (X m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ni I, m = ⟪ni, I⟫ ∧ isPub I = true ∧ ni.WellFormed tr ∧ ni.label tr = runLabel I X

/-- Message 2 for `X`: `<ni, nr, R>`, with `R`'s fresh nonce for `X`'s `ni`. -/
def form2 (X m : Bytes) (tr : ProofTrace) : Prop :=
  ∃ ni nr R, m = ⟪ni, nr, R⟫ ∧ isFresh nr = true ∧ nr.WellFormed tr ∧ nr.label tr = runLabel X R ∧
    nr.HasUsage (nrUsage X ni) tr

/-- Message 3 for `X`: a fresh `nr`, answering the `ni` of some `I`. -/
def form3 (X m : Bytes) (tr : ProofTrace) : Prop :=
  isFresh m = true ∧ m.WellFormed tr ∧ ∃ I ni, ni.WellFormed tr ∧ ni.label tr = runLabel I X ∧
    m.HasUsage (nrUsage I ni) tr

end Forms

instance preds : AppPreds where
  encPred u m tr := ∀ X, u = ltkUsage X → form1 X m tr ∨ form2 X m tr ∨ form3 X m tr
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    have hl : ∀ b : Bytes, b.WellFormed tr1 → b.label tr2 = b.label tr1 := fun b hb =>
      (Bytes.label.mono b tr1 tr2 hle hb).symm
    rcases h X hX with ⟨ni, I, rfl, hI, hw, hlb⟩ | ⟨ni, nr, R, rfl, hf, hw, hlb, hu⟩ |
        ⟨hf, hw, I, ni, hw', hlb, hu⟩
    · exact .inl ⟨ni, I, rfl, hI, Bytes.WellFormed.mono _ _ _ hle hw, by rw [hl ni hw]; exact hlb⟩
    · exact .inr (.inl ⟨ni, nr, R, rfl, hf, Bytes.WellFormed.mono _ _ _ hle hw, by rw [hl nr hw]; exact hlb,
        Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩)
    · exact .inr (.inr ⟨hf, Bytes.WellFormed.mono _ _ _ hle hw, I, ni, Bytes.WellFormed.mono _ _ _ hle hw',
        by rw [hl ni hw']; exact hlb, Bytes.HasUsage.mono _ _ _ _ hw hle hu⟩)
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
    | .Pk X p => isPub X = true ∧
        ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .St_I_1 I R ni => ni.Invariant tr ∧ ni.label tr = runLabel I R
    | .St_R_1 R I ni nr => ni.Invariant tr ∧ nr.Invariant tr ∧ nr.label tr = runLabel I R ∧
        nr.HasUsage (nrUsage I ni) tr ∧ isFresh nr = true
    | .Secret A B m => secretInv A B m tr
  inv_later := by
    intro f tr1 tr2 hle h
    have hl : ∀ b : Bytes, b.Invariant tr1 → b.label tr2 = b.label tr1 := fun b hb =>
      (Bytes.label.mono b tr1 tr2 hle (Bytes.wellFormed_of_invariant b tr1 hb)).symm
    cases f with
    | Ltk X l => exact lift3 hle h
    | Pk X p => obtain ⟨hX, l, rfl, h⟩ := h; exact ⟨hX, l, rfl, lift3 hle h⟩
    | St_I_1 I R ni =>
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1, by rw [hl ni h.1]; exact h.2⟩
    | St_R_1 R I ni nr =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle h1, Bytes.Invariant.mono_fast _ _ _ hle h2,
        by rw [hl nr h2]; exact h3, Bytes.HasUsage.mono _ _ _ _ (Bytes.wellFormed_of_invariant _ _ h2) hle h4, h5⟩
    | Secret A B m => exact secretInv_later hle h

/-- `Secret(A, B, m)` as for the fact. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B m => secretInv A B m tr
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

/-- A pair is no public name. -/
theorem isPub_pair {a b : Bytes} {rest : List Bytes} : isPub (tuple sig (a :: b :: rest)) = false := by
  rw [tuple_cons sig_known rfl]; simp [isPub, bytes_disjoint.lit_node]

/-- A pair is no fresh atom. -/
theorem isFresh_pair {a b : Bytes} {rest : List Bytes} : isFresh (tuple sig (a :: b :: rest)) = false := by
  rw [tuple_cons sig_known rfl]; simp [isFresh, bytes_disjoint.rnd_node]

/-- A pair `<ni, I>` that is a triple `<ni', nr, R>` has a second component `I = <nr, R>`, no
    public name. -/
theorem pair_triple {ni I ni' nr R : Bytes} (h : ⟪ni, I⟫ = ⟪ni', nr, R⟫) :
    isPub I = false := by
  simp only [tuple_cons sig_known rfl] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := h1.2
  simp only [tuple] at h2
  rw [h2]
  simp [isPub, bytes_disjoint.lit_node]

/-- Message 1 for `X`, from the encryption predicate of `X`'s key. -/
theorem enc_m1 {X ni I : Bytes} {tr : ProofTrace} (hI : isPub I = true)
    (h : AppPreds.encPred (ltkUsage X) ⟪ni, I⟫ tr) :
    ni.WellFormed tr ∧ ni.label tr = runLabel I X := by
  rcases h X rfl with ⟨ni', I', he, -, hw, hl⟩ | ⟨_, _, _, he, -⟩ | ⟨hf, -⟩
  · have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨hw, hl⟩
  · rw [pair_triple he] at hI; cases hI
  · rw [isFresh_pair] at hf; cases hf

/-- Message 2 for `X`, from the encryption predicate of `X`'s key. -/
theorem enc_m2 {X ni nr R : Bytes} {tr : ProofTrace}
    (h : AppPreds.encPred (ltkUsage X) ⟪ni, nr, R⟫ tr) :
    isFresh nr = true ∧ nr.WellFormed tr ∧ nr.label tr = runLabel X R ∧ nr.HasUsage (nrUsage X ni) tr := by
  rcases h X rfl with ⟨_, _, he, hI, -⟩ | ⟨ni', nr', R', he, hf, hw, hl, hu⟩ | ⟨hf, -⟩
  · rw [pair_triple he.symm] at hI; cases hI
  · have := tuple_inj sig_known rfl (by simp) he
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨hf, hw, hl, hu⟩
  · rw [isFresh_pair] at hf; cases hf

/-- Message 3 for `X`, from the encryption predicate of `X`'s key. -/
theorem enc_m3 {X nr : Bytes} {tr : ProofTrace} (hf : isFresh nr = true)
    (h : AppPreds.encPred (ltkUsage X) nr tr) :
    ∃ I ni, ni.WellFormed tr ∧ ni.label tr = runLabel I X ∧ nr.HasUsage (nrUsage I ni) tr := by
  rcases h X rfl with ⟨_, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨-, -, I, ni, hw, hl, hu⟩
  · rw [isFresh_pair] at hf; cases hf
  · rw [isFresh_pair] at hf; cases hf
  · exact ⟨I, ni, hw, hl, hu⟩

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
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨hwf, fr[0], ep _, h0⟩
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
  obtain ⟨-, l, hpk, hl⟩ := hp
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
  have hmi : ⟪fr[0], σ.I⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hni, hIp.1⟩)
  refine aenc_publishable hmi hli (Bytes.wellFormed_of_invariant _ _ hli) ?_
  by_cases hc : (ltkLabel σ.R).CanFlow Label.pub tr'.erase
  · right
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hni, (congrArg (fun L => L.CanFlow Label.pub tr'.erase) hnl').mpr (runLabel_pub_right hc)⟩, hIp⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [hll]
      refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(congrArg (fun L => L.CanFlow (ltkLabel σ.R) tr'.erase) hnl').mpr (runLabel_canFlow_right _ _ _),
        publishable_canFlow hIp _⟩
    · intro X hX
      have hu : l.usage tr' = ltkUsage σ.R := by
        rcases hlu with h | h
        · exact h
        · exact absurd (by rw [← hll]; exact h) hc
      rw [hu] at hX
      obtain rfl := ltkUsage_inj hX
      exact .inl ⟨fr[0], σ.I, rfl, hI, Bytes.wellFormed_of_invariant _ _ hni, hnl'⟩⟩

theorem r1_ok : RuleInvF R_1 (fun σ _ => (fun _ => runLabel σ.I σ.R, nrUsage σ.I σ.ni)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨hR, -, -, -, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [R_1])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, -, hku⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪σ.ni, σ.I⟫,
    pk(σ.ltkR)))) (by simp [R_1])
  simp only [Prem.fact, stateInv_In, ea, ep] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I σ.pkI))) (by simp [R_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨hIpub, lI, hpk, hlI⟩ := h3
  -- what message 1 gives about `ni`
  obtain ⟨hmi, hm⟩ := recv h2 hku
  have hargs := tuple_args_Invariant sig_known rfl hmi
  have hnii : σ.ni.Invariant tr := hargs σ.ni (by simp)
  have hni : σ.ni.label tr = runLabel σ.I σ.R ∨ σ.ni.Publishable tr := by
    rcases hm with hp | hpm
    · exact .inl (enc_m1 hIpub hp).2
    · exact .inr (tuple_args_publishable sig_known rfl hpm (by simp) σ.ni (by simp))
  have hnrf := (hfresh 0 (by decide)).1
  refine ⟨by simp [eventInv_mkInstance, R_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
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
    exact ⟨hnii', hnri, hnrl', hnru', hnrf⟩
  intro o ho
  simp only [R_1, List.mem_singleton] at ho
  subst ho
  (try dsimp only [R_1.m1, R_1.m2, R_1.nr]; rw [ea, hpk])
  have hRp := isPub_publishable hR tr'
  have hmi2 : ⟪σ.ni, fr[0], σ.R⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hnii', hnri, hRp.1⟩)
  refine aenc_publishable hmi2 hlIi (Bytes.wellFormed_of_invariant _ _ hlIi) ?_
  by_cases hc : (ltkLabel σ.I).CanFlow Label.pub tr'.erase
  · right
    refine tuple_publishable sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ⟨hnri, (congrArg (fun L => L.CanFlow Label.pub tr'.erase) hnrl').mpr (runLabel_pub_left hc)⟩, hRp⟩
    rcases hni' with h | h
    · exact ⟨hnii', by rw [h]; exact runLabel_pub_left hc⟩
    · exact h
  · left
    refine ⟨?_, ?_⟩
    · rw [hlIl]
      refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, (congrArg (fun L => L.CanFlow (ltkLabel σ.I) tr'.erase) hnrl').mpr (runLabel_canFlow_left _ _ _),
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
      exact .inr (.inl ⟨σ.ni, fr[0], σ.R, rfl, hnrf, Bytes.wellFormed_of_invariant _ _ hnri, hnrl', hnru'⟩)⟩

theorem i2_ok : RuleInv I_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I_1 σ.I σ.R σ.ni))) (by simp [I_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hnii, hnil⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.ltkI))) (by simp [I_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, -, hku⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In aenc(⟪σ.ni, σ.nr, σ.R⟫,
    pk(σ.ltkI)))) (by simp [I_2])
  simp only [Prem.fact, stateInv_In, ea, ep] at h3
  have h4 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [I_2])
  simp only [Prem.fact, stateInv_user] at h4
  obtain ⟨-, lR, hpk, hlR⟩ := h4
  obtain ⟨hmi, hm⟩ := recv h3 hku
  have hnri : σ.nr.Invariant tr := tuple_args_Invariant sig_known rfl hmi σ.nr (by simp)
  -- what message 2 gives
  have key : (isFresh σ.nr = true ∧ σ.nr.label tr = runLabel σ.I σ.R ∧ σ.nr.HasUsage (nrUsage σ.I σ.ni) tr) ∨
      (σ.nr.Publishable tr ∧ (runLabel σ.I σ.R).IsCorrupt tr.erase) := by
    rcases hm with hp | hpm
    · obtain ⟨hf, -, hl, hu⟩ := enc_m2 hp
      exact .inl ⟨hf, hl, hu⟩
    · have hc := tuple_args_publishable sig_known rfl hpm (by simp)
      refine .inr ⟨hc σ.nr (by simp), ?_⟩
      exact corrupt_of_canFlow (by rw [← hnil]; exact (hc σ.ni (by simp)).2)
  refine ⟨by simp [eventInv_mkInstance, I_2, ActInv.inv], ?_⟩
  intro tr' hle _ _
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
      rcases key with ⟨-, hl, -⟩ | ⟨-, hc⟩
      · exact .inl (by rw [lbl _ hnri]; exact hl)
      · exact .inr (Label.isCorrupt_mono _ _ _ he hc)
    · exact ⟨hnii', .inl (by rw [lbl _ hnii]; exact hnil)⟩
  intro o ho
  simp only [I_2, List.mem_singleton] at ho
  subst ho
  (try dsimp only [I_2.m2, I_2.m3]; rw [ea, hpk])
  refine aenc_publishable hnri' hlRi (Bytes.wellFormed_of_invariant _ _ hlRi) ?_
  rcases key with ⟨hf, hl, hu⟩ | ⟨hnp, -⟩
  · have hl' : σ.nr.label tr' = runLabel σ.I σ.R := by rw [lbl _ hnri]; exact hl
    by_cases hc : (ltkLabel σ.R).CanFlow Label.pub tr'.erase
    · right
      exact ⟨hnri', by rw [hl']; exact runLabel_pub_right hc⟩
    · left
      refine ⟨by rw [hlRl, hl']; exact runLabel_canFlow_right _ _ _, ?_⟩
      intro X hX
      have hu' : lR.usage tr' = ltkUsage σ.R := by
        rcases hlRu with h | h
        · exact h
        · exact absurd (by rw [← hlRl]; exact h) hc
      rw [hu'] at hX
      obtain rfl := ltkUsage_inj hX
      exact .inr (.inr ⟨hf, Bytes.wellFormed_of_invariant _ _ hnri', σ.I, σ.ni,
        Bytes.wellFormed_of_invariant _ _ hnii', by rw [lbl _ hnii]; exact hnil,
        Bytes.HasUsage.mono _ _ tr tr' (Bytes.wellFormed_of_invariant _ _ hnri) hle hu⟩)
  · exact .inr (Bytes.Publishable.mono_fast _ tr tr' hle hnp)⟩

theorem r2_ok : RuleInv R_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_R_1 σ.R σ.I σ.ni σ.nr))) (by simp [R_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hnii, hnri, hnrl, hnru, hnrf⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.ltkR))) (by simp [R_2])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, -, hku⟩ := h2
  have h3 := hprems (Prem.linear (LFact.In aenc(σ.nr, pk(σ.ltkR)))) (by simp [R_2])
  simp only [Prem.fact, stateInv_In, ea, ep] at h3
  obtain ⟨-, hm⟩ := recv h3 hku
  -- what message 3 gives: the two usages of `nr` agree
  have key : σ.ni.label tr = runLabel σ.I σ.R ∨ (runLabel σ.I σ.R).IsCorrupt tr.erase := by
    rcases hm with hp | hnp
    · obtain ⟨I', ni', -, hl, hu⟩ := enc_m3 hnrf hp
      rcases hnru with hu1 | hu1
      · rcases hu with hu2 | hu2
        · obtain ⟨rfl, rfl⟩ := nrUsage_inj (hu1.symm.trans hu2)
          exact .inl hl
        · exact .inr (corrupt_of_canFlow (by rw [← hnrl]; exact hu2))
      · exact .inr (corrupt_of_canFlow (by rw [← hnrl]; exact hu1))
    · exact .inr (corrupt_of_canFlow (by rw [← hnrl]; exact hnp.2))
  refine ⟨by simp [eventInv_mkInstance, R_2, ActInv.inv], ?_⟩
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
    rcases key with hl | hc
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

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩
  · exact ⟨_, i1_ok.toF⟩
  · exact ⟨_, r1_ok⟩
  · exact ⟨_, i2_ok.toF⟩
  · exact ⟨_, r2_ok.toF⟩
  · exact ⟨_, claim_ok.toF⟩

/-! ## The lemma -/

theorem run_corrupt {A B : Bytes} {tr : ExecTrace} (h : (runLabel A B).IsCorrupt tr) :
    (∃ r, ActionAt tr r (LAction.user (Action.RevLtk A))) ∨
      ∃ r, ActionAt tr r (LAction.user (Action.RevLtk B)) := by
  simp only [runLabel, Label.isCorrupt_join] at h
  exact h

/-- **`nonce_secrecy`**, proven with Bob DyLean's methodology: `Secret(A, B, s)` gives `s` the
    label of the run between `A` and `B`, and `K(s)` would make it publishable. -/
theorem nonce_secrecy_proof : nonce_secrecy := by
  intro tr h _ _ ⟨A, B, s, i, hi, ⟨j, hj⟩, hA, hB⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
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

end NSLPK3_untagged
