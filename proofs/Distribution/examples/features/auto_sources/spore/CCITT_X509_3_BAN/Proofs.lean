/-
  The lemmas `Secrecy`, `agreement_A` and `agreement_B` of
  `examples/features/auto-sources/spore/CCITT_X509_3_BAN.spthy` (CCITT X.509, three messages, as
  corrected by BAN), proven with DyLean's methodology, without hypotheses.

  `A` sends `B` a fresh `Ya` encrypted under `B`'s public key, with a hash of the message's fields
  signed with `A`'s long-term key; `B` answers likewise with a fresh `Yb` for `A`; `A` signs
  `<B, nb>`. The labels, usages and predicates (as for `CCITT_X509_1`, `Distribution/examples/features/auto_sources/spore/CCITT_X509_1/Proofs.lean`):
  * a long-term key of `X` is known to `X`: its label is corrupt once `Reveal(X)` is logged;
  * `Ya` and `Yb` are known to `A` and `B` (`yaLabel A B`);
  * the signature predicate of `X`'s key has three cases: the first message
    `h(<na, B, xa, aenc(Ya, pkB)>)`, signed after `Running_A(X, B, <'A', 'B', xa, Ya>)`; the
    second `h(<X, nb, A, na, xb, aenc(Yb, pkA)>)`, signed after `Running_B(A, X, <'A', 'B', xb, Yb>)`;
    and the pairs of the third message. The cases do not overlap: a 4-tuple whose fourth
    component is an encryption is no 6-tuple, and a hash is no pair.
-/
import Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace CcittX509_3_BAN

#tamarin_proof_traces

/-! ## Labels, usages and predicates -/

/-- The label of `X`'s long-term keys: corrupt once `Reveal(X)` is logged. -/
def ltkLabel (X : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal X))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (X : Bytes) : Usage := { type := "CcittLtk", tag := "", data := some X }

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- `Ya` (`Yb`) of a run of `A` with `B`: known to both. -/
def yaLabel (A B : Bytes) : Label := (ltkLabel A).join (ltkLabel B)

/-- What `A` signs for `B` in the first message: `h(<na, B, xa, aenc(Ya, pkB)>)`. -/
def signedA (na B xa Ya pkB : Bytes) : Bytes := node "h" [⟪na, B, xa, node "aenc" [Ya, pkB]⟫]

/-- What `B` signs for `A` in the second message: `h(<B, nb, A, na, xb, aenc(Yb, pkA)>)`. -/
def signedB (B nb A na xb Yb pkA : Bytes) : Bytes :=
  node "h" [⟪B, nb, A, na, xb, node "aenc" [Yb, pkA]⟫]

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred u m tr := ∀ X, u = ltkUsage X →
    (∃ na B xa Ya pkB, m = signedA na B xa Ya pkB ∧
      (∃ i, ActionAt tr.erase i (LAction.user (Action.Running_A X B ⟪pub "A", pub "B", xa, Ya⟫))) ∧
      Ya.WellFormed tr ∧ Ya.label tr = yaLabel X B) ∨
    (∃ nb A na xb Yb pkA, m = signedB X nb A na xb Yb pkA ∧
      (∃ i, ActionAt tr.erase i (LAction.user (Action.Running_B A X ⟪pub "A", pub "B", xb, Yb⟫))) ∧
      Yb.WellFormed tr ∧ Yb.label tr = yaLabel A X) ∨
    ∃ a b, m = ⟪a, b⟫
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    rcases h X hX with ⟨na, B, xa, Ya, pkB, rfl, ⟨i, hi⟩, hwf, hl⟩ |
        ⟨nb, A, na, xb, Yb, pkA, rfl, ⟨i, hi⟩, hwf, hl⟩ | h
    · exact .inl ⟨na, B, xa, Ya, pkB, rfl, ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩,
        Bytes.WellFormed.mono Ya tr1 tr2 hle hwf, by rw [← Bytes.label.mono Ya tr1 tr2 hle hwf]; exact hl⟩
    · exact .inr (.inl ⟨nb, A, na, xb, Yb, pkA, rfl, ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩,
        Bytes.WellFormed.mono Yb tr1 tr2 hle hwf, by rw [← Bytes.label.mono Yb tr1 tr2 hle hwf]; exact hl⟩)
    · exact .inr (.inr h)
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk X l => X.Publishable tr ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .Pk X p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk X l => exact ⟨Bytes.Publishable.mono_fast X tr1 tr2 hle h.1, lift3 hle h.2⟩
    | Pk X p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | _ => trivial

/-- `Secret(A, B, m)`: `m` is known to `A` and `B` only, or `A` or `B` is corrupt.
    `Commit_B(A, B, t)`: `A` ran with `B` and `t`, or `A` is corrupt.
    `Commit_A(A, B, t)`: `B` ran with `A` and `t`, or `B` is corrupt. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B m => (m.Invariant tr ∧ m.label tr = yaLabel A B) ∨ (ltkLabel A).IsCorrupt tr.erase ∨
        (ltkLabel B).IsCorrupt tr.erase
    | .Commit_B A B t =>
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running_A A B t))) ∨ (ltkLabel A).IsCorrupt tr.erase
    | .Commit_A A B t =>
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running_B A B t))) ∨ (ltkLabel B).IsCorrupt tr.erase
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem ea (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_free sig_known rfl (by decide)
theorem es (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

/-- A 4-tuple whose fourth component is an encryption is no 6-tuple. -/
theorem t4_ne_t6 {a b c a' b' c' d' e' f' : Bytes} {xs : List Bytes}
    (h : ⟪a, b, c, node "aenc" xs⟫ = ⟪a', b', c', d', e', f'⟫) : False := by
  simp only [tuple_cons sig_known rfl] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  have h3 := (node_inj h2.2).2
  simp only [List.cons.injEq, and_true] at h3
  have h4 := h3.2
  simp only [tuple] at h4
  exact absurd (node_inj h4).1 (by decide)

/-- A hash is no pair. -/
theorem h_ne_pair {x a b : Bytes} (h : node "h" [x] = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  exact absurd (node_inj h).1 (by decide)

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.X, ltkUsage σ.X)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [Register_pk]⟩
  intro c hc
  simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨isPub_publishable hwf tr', h0⟩
  · exact ⟨fr[0], ep _, h0⟩⟩

theorem getpk_ok : RuleInv Get_pk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Get_pk], ?_⟩
  intro tr' hle _ _
  have hp := hprems (Prem.persistent (LFact.user (Fact.Pk σ.X σ.pubkey))) (by simp [Get_pk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨l, hpk, hl, -, -⟩ := hp
  refine ⟨by simp [Get_pk], ?_⟩
  intro m hm
  simp only [Get_pk, List.mem_singleton] at hm
  subst hm
  rw [hpk]
  exact pk_publishable (Bytes.Invariant.mono_fast l tr tr' hle hl)⟩

theorem reveal_ok : RuleInv Reveal_ltk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Reveal_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.U σ.ltk))) (by simp [Reveal_ltk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨-, hl, hlab, -⟩ := hp
  refine ⟨by simp [Reveal_ltk], ?_⟩
  intro m hm
  simp only [Reveal_ltk, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.Reveal σ.U) (by simp [Reveal_ltk])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

/-- The labels of `A_send_1`'s fresh values: `Ya` (the third) is known to `A` and `B`; the
    others are sent in clear. -/
def send1Labels (σ : A_send_1.Vars) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 2 then (fun _ => yaLabel σ.A σ.B, Usage.nothing) else (fun _ => Label.pub, Usage.nothing)

theorem send1_ok : RuleInv A_send_1 send1Labels := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨hB, -, hA, -⟩ := hwf
  have hYa := hfr 2 (by decide)
  simp only [send1Labels, ↓reduceIte] at hYa
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_send_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact .inl ⟨hYa.1, hYa.2.1⟩
  intro tr' hle _ hlog
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.B pk(σ.ltkB)))) (by simp [A_send_1])
  simp only [Prem.fact, stateInv_user, ep] at h1
  obtain ⟨lB, hpk, hlB⟩ := h1
  obtain rfl : σ.ltkB = lB := by have := (node_inj hpk).2; simpa using this
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [A_send_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, hlA⟩ := h2
  obtain ⟨hlBi, hlBl, -⟩ := lift3 hle hlB
  obtain ⟨hlAi, -, hlAu⟩ := lift3 hle hlA
  obtain ⟨hYi, hYl, -⟩ := lift3 hle hYa
  have hpub : ∀ i (hi : i < A_send_1.nFresh), i ≠ 2 → fr[i].Publishable tr' := by
    intro i hi h3
    have := lift3 hle (hfr i hi)
    simp only [send1Labels, h3, ↓reduceIte] at this
    exact ⟨this.1, by rw [this.2.1]; exact Label.canFlow_refl _ _⟩
  have haenc : (node "aenc" [fr[2], node "pk" [σ.ltkB]]).Publishable tr' := by
    refine aenc_publishable hYi hlBi (Bytes.wellFormed_of_invariant _ _ hlBi) (.inl ⟨?_, trivial⟩)
    rw [hYl, hlBl]
    intro trL _ hcor
    simp only [yaLabel, Label.isCorrupt_join]
    exact .inr hcor
  have hBp := isPub_publishable hB tr'
  have htup : ⟪fr[0], σ.B, fr[1], node "aenc" [fr[2], node "pk" [σ.ltkB]]⟫.Publishable tr' :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hpub 0 (by decide) (by decide), hBp, hpub 1 (by decide) (by decide), haenc⟩)
  have hh : (node "h" [⟪fr[0], σ.B, fr[1], node "aenc" [fr[2], node "pk" [σ.ltkB]]⟫]).Publishable tr' :=
    node_publishable (by simp [htup])
  have hsign : (node "sign" [node "h" [⟪fr[0], σ.B, fr[1], node "aenc" [fr[2], node "pk" [σ.ltkB]]⟫],
      σ.ltkA]).Publishable tr' := by
    refine sign_publishable hh.1 hlAi ?_
    rcases hlAu with hu | hu
    · left
      rw [hu]
      intro X hX
      obtain rfl := ltkUsage_inj hX
      obtain ⟨i, hi⟩ := actionAt_of_logged hlog
        (a := Action.Running_A σ.A σ.B ⟪pub "A", pub "B", fr[1], fr[2]⟫)
        (by simp only [A_send_1, List.mem_cons]; exact .inl rfl)
      exact .inl ⟨fr[0], σ.B, fr[1], fr[2], node "pk" [σ.ltkB], rfl, ⟨i, hi⟩,
        Bytes.wellFormed_of_invariant _ _ hYi, hYl⟩
    · exact .inr ⟨hlAi, hu⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [A_send_1, List.mem_singleton] at hc
    subst hc
    trivial
  intro o ho
  simp only [A_send_1, List.mem_singleton] at ho
  subst ho
  simp only [ea, eh, es, ep]
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨isPub_publishable hA tr', hpub 0 (by decide) (by decide), hBp, hpub 1 (by decide) (by decide),
    haenc, hh, hsign⟩⟩

/-- The labels of `B_receive_1`'s fresh values: `Yb` (the third) is known to `x` and `B`; the
    others are sent in clear. -/
def recv1Labels (σ : B_receive_1.Vars) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 2 then (fun _ => yaLabel σ.x σ.B, Usage.nothing) else (fun _ => Label.pub, Usage.nothing)

theorem recv1_ok : RuleInv B_receive_1 recv1Labels := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, -, hB, -⟩ := hwf
  have hYb := hfr 2 (by decide)
  simp only [recv1Labels, ↓reduceIte] at hYb
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.x pk(σ.ltkA)))) (by simp [B_receive_1])
  simp only [Prem.fact, stateInv_user, ep] at h1
  obtain ⟨l, hpk, hli, hll, hlu⟩ := h1
  obtain rfl : σ.ltkA = l := by have := (node_inj hpk).2; simpa using this
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.B σ.ltkB))) (by simp [B_receive_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨-, hlBi, hlBl, hlBu⟩ := h3
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.x, σ.na, σ.B, σ.xa,
    aenc(σ.Ya, pk(σ.ltkB)),
    h(⟪σ.na, σ.B, σ.xa, aenc(σ.Ya, pk(σ.ltkB))⟫),
    sign(h(⟪σ.na, σ.B, σ.xa, aenc(σ.Ya, pk(σ.ltkB))⟫),
      σ.ltkA)⟫)) (by simp [B_receive_1])
  simp only [Prem.fact, stateInv_In, ea, eh, es, ep] at h2
  have hc := tuple_args_publishable sig_known rfl h2 (by simp)
  have hsig := hc (node "sign" [node "h" [⟪σ.na, σ.B, σ.xa,
    node "aenc" [σ.Ya, node "pk" [σ.ltkB]]⟫], σ.ltkA]) (by simp)
  have haenc := hc (node "aenc" [σ.Ya, node "pk" [σ.ltkB]]) (by simp)
  have hna := hc σ.na (by simp)
  have hxp := hc σ.x (by simp)
  have hYi : σ.Ya.Invariant tr := ((node_Invariant _ _ _).1 haenc.1).1 σ.Ya (by simp)
  have hcor : (σ.ltkA.label tr).CanFlow Label.pub tr.erase → (ltkLabel σ.x).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hll]; exact h)
  -- what the signature gives
  have key : (σ.Ya.label tr = yaLabel σ.x σ.B ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running_A σ.x σ.B ⟪pub "A", pub "B", σ.xa, σ.Ya⟫))) ∨
      (ltkLabel σ.x).IsCorrupt tr.erase := by
    rcases sign_inv hsig with hp | hkp
    · rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp σ.x rfl with ⟨na, B, xa, Ya, pkB, he, hrun, -, hyl⟩ | ⟨nb, A, na, xb, Yb, pkA, he, -⟩ |
            ⟨a, b, he⟩
        · simp only [signedA] at he
          have he1 := (node_inj he).2
          simp only [List.cons.injEq, and_true] at he1
          have he2 := tuple_inj sig_known rfl (by simp) he1
          simp only [List.cons.injEq, and_true] at he2
          obtain ⟨rfl, rfl, rfl, he3⟩ := he2
          obtain ⟨rfl, -⟩ := List.cons.inj (node_inj he3).2
          exact .inl ⟨hyl, hrun⟩
        · simp only [signedB] at he
          have he1 := (node_inj he).2
          simp only [List.cons.injEq, and_true] at he1
          exact (t4_ne_t6 he1).elim
        · exact (h_ne_pair he).elim
      · exact .inr (hcor hu)
    · exact .inr (hcor hkp.2)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [B_receive_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rcases key with ⟨-, hrun⟩ | hc
      · exact .inl hrun
      · exact .inr hc
    · rcases key with ⟨hyl, -⟩ | hc
      · exact .inl ⟨hYi, hyl⟩
      · exact .inr (.inl hc)
    · trivial
  intro tr' hle _ hlog
  obtain ⟨hlAi', hlAl', -⟩ := lift3 hle ⟨hli, hll, hlu⟩
  obtain ⟨hlBi', -, hlBu'⟩ := lift3 hle ⟨hlBi, hlBl, hlBu⟩
  obtain ⟨hYbi, hYbl, -⟩ := lift3 hle hYb
  have hpub : ∀ i (hi : i < B_receive_1.nFresh), i ≠ 2 → fr[i].Publishable tr' := by
    intro i hi h3
    have := lift3 hle (hfr i hi)
    simp only [recv1Labels, h3, ↓reduceIte] at this
    exact ⟨this.1, by rw [this.2.1]; exact Label.canFlow_refl _ _⟩
  have hna' := Bytes.Publishable.mono_fast _ tr tr' hle hna
  have hxp' := Bytes.Publishable.mono_fast _ tr tr' hle hxp
  have haenc' : (node "aenc" [fr[2], node "pk" [σ.ltkA]]).Publishable tr' := by
    refine aenc_publishable hYbi hlAi' (Bytes.wellFormed_of_invariant _ _ hlAi') (.inl ⟨?_, trivial⟩)
    rw [hYbl, hlAl']
    intro trL _ hcor
    simp only [yaLabel, Label.isCorrupt_join]
    exact .inl hcor
  have hBp := isPub_publishable hB tr'
  have htup : ⟪σ.B, fr[0], σ.x, σ.na, fr[1], node "aenc" [fr[2], node "pk" [σ.ltkA]]⟫.Publishable tr' :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hBp, hpub 0 (by decide) (by decide), hxp', hna', hpub 1 (by decide) (by decide), haenc'⟩)
  have hh : (node "h" [⟪σ.B, fr[0], σ.x, σ.na, fr[1], node "aenc" [fr[2], node "pk" [σ.ltkA]]⟫]).Publishable
      tr' := node_publishable (by simp [htup])
  have hsign : (node "sign" [node "h" [⟪σ.B, fr[0], σ.x, σ.na, fr[1],
      node "aenc" [fr[2], node "pk" [σ.ltkA]]⟫], σ.ltkB]).Publishable tr' := by
    refine sign_publishable hh.1 hlBi' ?_
    rcases hlBu' with hu | hu
    · left
      rw [hu]
      intro X hX
      obtain rfl := ltkUsage_inj hX
      obtain ⟨i, hi⟩ := actionAt_of_logged hlog
        (a := Action.Running_B σ.x σ.B ⟪pub "A", pub "B", fr[1], fr[2]⟫)
        (by simp only [B_receive_1, List.mem_cons]; exact .inr (.inr (.inl rfl)))
      exact .inr (.inl ⟨fr[0], σ.x, σ.na, fr[1], fr[2], node "pk" [σ.ltkA], rfl, ⟨i, hi⟩,
        Bytes.wellFormed_of_invariant _ _ hYbi, hYbl⟩)
    · exact .inr ⟨hlBi', hu⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [B_receive_1, List.mem_singleton] at hc
    subst hc
    trivial
  intro o ho
  simp only [B_receive_1, List.mem_singleton] at ho
  subst ho
  simp only [ea, eh, es, ep]
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hBp, hpub 0 (by decide) (by decide), hxp', hna', hpub 1 (by decide) (by decide), haenc', hh, hsign⟩⟩

theorem send2_ok : RuleInv A_send_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hB, -, hA, -⟩ := hwf
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.B pk(σ.ltkB)))) (by simp [A_send_2])
  simp only [Prem.fact, stateInv_user, ep] at h1
  obtain ⟨l, hpk, hli, hll, hlu⟩ := h1
  obtain rfl : σ.ltkB = l := by have := (node_inj hpk).2; simpa using this
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [A_send_2])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨-, hlAi, hlAl, hlAu⟩ := h3
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.B, σ.nb, σ.A, σ.na, σ.xb,
    aenc(σ.Yb, pk(σ.ltkA)),
    h(⟪σ.B, σ.nb, σ.A, σ.na, σ.xb, aenc(σ.Yb, pk(σ.ltkA))⟫),
    sign(h(⟪σ.B, σ.nb, σ.A, σ.na, σ.xb,
      aenc(σ.Yb, pk(σ.ltkA))⟫), σ.ltkB)⟫)) (by simp [A_send_2])
  simp only [Prem.fact, stateInv_In, ea, eh, es, ep] at h2
  have hc := tuple_args_publishable sig_known rfl h2 (by simp)
  have hsig := hc (node "sign" [node "h" [⟪σ.B, σ.nb, σ.A, σ.na, σ.xb,
    node "aenc" [σ.Yb, node "pk" [σ.ltkA]]⟫], σ.ltkB]) (by simp)
  have haenc := hc (node "aenc" [σ.Yb, node "pk" [σ.ltkA]]) (by simp)
  have hnb := hc σ.nb (by simp)
  have hYi : σ.Yb.Invariant tr := ((node_Invariant _ _ _).1 haenc.1).1 σ.Yb (by simp)
  have hcor : (σ.ltkB.label tr).CanFlow Label.pub tr.erase → (ltkLabel σ.B).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hll]; exact h)
  -- what the signature gives
  have key : (σ.Yb.label tr = yaLabel σ.A σ.B ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running_B σ.A σ.B ⟪pub "A", pub "B", σ.xb, σ.Yb⟫))) ∨
      (ltkLabel σ.B).IsCorrupt tr.erase := by
    rcases sign_inv hsig with hp | hkp
    · rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp σ.B rfl with ⟨na, B, xa, Ya, pkB, he, -⟩ | ⟨nb, A, na, xb, Yb, pkA, he, hrun, -, hyl⟩ |
            ⟨a, b, he⟩
        · simp only [signedA] at he
          have he1 := (node_inj he).2
          simp only [List.cons.injEq, and_true] at he1
          exact (t4_ne_t6 he1.symm).elim
        · simp only [signedB] at he
          have he1 := (node_inj he).2
          simp only [List.cons.injEq, and_true] at he1
          have he2 := tuple_inj sig_known rfl (by simp) he1
          simp only [List.cons.injEq, and_true] at he2
          obtain ⟨-, rfl, rfl, rfl, rfl, he3⟩ := he2
          obtain ⟨rfl, -⟩ := List.cons.inj (node_inj he3).2
          exact .inl ⟨hyl, hrun⟩
        · exact (h_ne_pair he).elim
      · exact .inr (hcor hu)
    · exact .inr (hcor hkp.2)
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_send_2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases key with ⟨-, hrun⟩ | hc
      · exact .inl hrun
      · exact .inr hc
    · rcases key with ⟨hyl, -⟩ | hc
      · exact .inl ⟨hYi, hyl⟩
      · exact .inr (.inr hc)
  intro tr' hle _ _
  obtain ⟨hlAi', -, hlAu'⟩ := lift3 hle ⟨hlAi, hlAl, hlAu⟩
  have hnb' := Bytes.Publishable.mono_fast _ tr tr' hle hnb
  have hBp := isPub_publishable hB tr'
  have hpair : ⟪σ.B, σ.nb⟫.Publishable tr' :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hBp, hnb'⟩)
  have hsign : (node "sign" [⟪σ.B, σ.nb⟫, σ.ltkA]).Publishable tr' := by
    refine sign_publishable hpair.1 hlAi' ?_
    rcases hlAu' with hu | hu
    · left
      rw [hu]
      intro X _
      exact .inr (.inr ⟨σ.B, σ.nb, rfl⟩)
    · exact .inr ⟨hlAi', hu⟩
  refine ⟨by simp [A_send_2], ?_⟩
  intro o ho
  simp only [A_send_2, List.mem_singleton] at ho
  subst ho
  simp only [es]
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨isPub_publishable hA tr', hBp, hnb', hsign⟩⟩

theorem recv2_ok : RuleInv B_receive_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, B_receive_2, ActInv.inv],
    fun _ _ _ _ => ⟨by simp [B_receive_2], by simp [B_receive_2]⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, getpk_ok⟩
  · exact ⟨_, reveal_ok⟩
  · exact ⟨_, send1_ok⟩
  · exact ⟨_, recv1_ok⟩
  · exact ⟨_, send2_ok⟩
  · exact ⟨_, recv2_ok⟩

/-! ## The lemmas -/

/-- **`agreement_B`**, proven with DyLean's methodology. -/
theorem agreement_B_proof : agreement_B := by
  intro tr h _ _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (∃ j, _) ∨ _ at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt⟩
  · exact .inr (.inl ⟨r, (actionAt_prefix hr).2⟩)

/-- **`agreement_A`**, proven with DyLean's methodology. -/
theorem agreement_A_proof : agreement_A := by
  intro tr h _ _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (∃ j, _) ∨ _ at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt⟩
  · exact .inr (.inr ⟨r, (actionAt_prefix hr).2⟩)

/-- **`Secrecy`**, proven with DyLean's methodology: `K(m)` makes `m` publishable, so its
    label, `A`'s or `B`'s, is corrupt. -/
theorem secrecy_proof : Secrecy := by
  intro tr h _ _ ⟨A, B, m, i, hi, ⟨r, hr⟩, hnoB, hnoA⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (_ ∧ _) ∨ _ ∨ _ at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨hmi, hml⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
  · obtain ⟨rk, hrk, hmk⟩ := hr
    have hkp : m.Publishable (trP.prefix r) := Trace.eventInv_of_eventLoggedAt rk r trP hinv hrk _ hmk
    have e1 := Bytes.label.mono m _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant m _ hmi)
    have e2 := Bytes.label.mono m _ _ (Trace.prefix_le trP r)
      (Bytes.wellFormed_of_invariant m _ hkp.1)
    have hflow := hkp.2
    rw [e2, ← e1, hml] at hflow
    have := hflow trP.erase (Trace.erase.mono _ _ (Trace.prefix_le trP r)) (Label.isCorrupt_pub _)
    simp only [yaLabel, Label.isCorrupt_join] at this
    rcases this with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact hnoA ⟨q, hq⟩
    · exact hnoB ⟨q, hq⟩
  · exact hnoA ⟨q, (actionAt_prefix hq).2⟩
  · exact hnoB ⟨q, (actionAt_prefix hq).2⟩

end CcittX509_3_BAN

