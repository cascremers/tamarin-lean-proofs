/-
  The lemmas `Secrecy` and `agreement_B` of
  `examples/features/auto-sources/spore/CCITT_X509_1c.spthy` (CCITT X.509, one message, with `Ya`
  signed inside the encryption), proven with DyLean's methodology, without hypotheses.

  As for `CCITT_X509_1` (`Distribution/examples/features/auto_sources/spore/CCITT_X509_1/Proofs.lean`): `A` sends `B` a fresh `Ya`, here encrypted together
  with `h(Ya)` and `A`'s signature on `h(Ya)` under `B`'s public key, with a hash of the message's
  fields signed with `A`'s long-term key. The signature predicate of `A`'s key has two cases:
  * the outer signature: the signed value is `h(<ta, na, B, xa, aenc(<Ya, h(Ya), s>, pkB)>)`, `A`
    logged `Running_A(A, B, <'A', 'B', xa, Ya>)`, and `Ya` has the label `yaLabel A B`;
  * the inner signature: the signed value is `h(Ya)` for a fresh atom `Ya`. A fresh atom is no
    pair, so the outer signature that `B` checks is not an inner one.
-/
import Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace CcittX509_1c

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The label of `X`'s long-term keys: corrupt once `Reveal(X)` is logged. -/
def ltkLabel (X : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Reveal X))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (X : Bytes) : Usage := { type := "CcittLtk", tag := "", data := some X }

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- `Ya` of a run of `A` with `B`: known to both. -/
def yaLabel (A B : Bytes) : Label := (ltkLabel A).join (ltkLabel B)

/-- What `A` signs for `B`: `h(<ta, na, B, xa, aenc(<Ya, h(Ya), s>, pkB)>)`. -/
def signed (ta na B xa Ya s pkB : Bytes) : Bytes :=
  node "h" [⟪ta, na, B, xa, node "aenc" [⟪Ya, node "h" [Ya], s⟫, pkB]⟫]

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred u m tr := ∀ A, u = ltkUsage A →
    (∃ ta na B xa Ya s pkB, m = signed ta na B xa Ya s pkB ∧
      (∃ i, ActionAt tr.erase i (LAction.user (Action.Running_A A B ⟪pub "A", pub "B", xa, Ya⟫))) ∧
      Ya.WellFormed tr ∧ Ya.label tr = yaLabel A B) ∨
    ∃ Ya, m = node "h" [Ya] ∧ isFresh Ya = true
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h A hA
    rcases h A hA with ⟨ta, na, B, xa, Ya, s, pkB, rfl, ⟨i, hi⟩, hwf, hl⟩ | h
    · exact .inl ⟨ta, na, B, xa, Ya, s, pkB, rfl, ⟨i, actionAt_later (Trace.erase.mono tr1 tr2 hle) hi⟩,
        Bytes.WellFormed.mono Ya tr1 tr2 hle hwf, by rw [← Bytes.label.mono Ya tr1 tr2 hle hwf]; exact hl⟩
    · exact .inr h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk X l => X.Publishable tr ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
    | .Pk X p => ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage (ltkUsage X) tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk X l => exact ⟨Bytes.Publishable.mono_fast X tr1 tr2 hle h.1, lift3 hle h.2⟩
    | Pk X p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩

/-- `Secret(A, B, m)`: `m` is known to `A` and `B` only, or `A` is corrupt.
    `Commit_B(A, B, t)`: `A` ran with `B` and `t`, or `A` is corrupt. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Secret A B m => (m.Invariant tr ∧ m.label tr = yaLabel A B) ∨ (ltkLabel A).IsCorrupt tr.erase
    | .Commit_B A B t =>
      (∃ j, ActionAt tr.erase j (LAction.user (Action.Running_A A B t))) ∨ (ltkLabel A).IsCorrupt tr.erase
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem ea (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_free sig_known rfl (by decide)
theorem es (xs : List Bytes) : app sig "sign" xs = node "sign" xs := app_free sig_known rfl (by decide)
theorem ep (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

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

/-- The labels of `A_send`'s fresh values: `Ya` (the fourth) is known to `A` and `B`; the
    others are sent in clear. -/
def sendLabels (σ : A_send.Vars) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 3 then (fun _ => yaLabel σ.A σ.B, Usage.nothing) else (fun _ => Label.pub, Usage.nothing)

theorem send_ok : RuleInvF A_send sendLabels := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨hB, -, hA, -⟩ := hwf
  have hYa := hfr 3 (by decide)
  simp only [sendLabels, ↓reduceIte] at hYa
  have hYf := (hfresh 3 (by decide)).1
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A_send, A_send.Ya, A_send.c, A_send.ha, A_send.m, A_send.na, A_send.ta, A_send.xa, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · trivial
    · exact .inl ⟨hYa.1, hYa.2.1⟩
  intro tr' hle _ hlog
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.B σ.pkB))) (by simp [A_send, A_send.Ya, A_send.c, A_send.ha, A_send.m, A_send.na, A_send.ta, A_send.xa])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨lB, hpk, hlB⟩ := h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.ltkA))) (by simp [A_send, A_send.Ya, A_send.c, A_send.ha, A_send.m, A_send.na, A_send.ta, A_send.xa])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨-, hlA⟩ := h2
  obtain ⟨hlBi, hlBl, -⟩ := lift3 hle hlB
  obtain ⟨hlAi, hlAl, hlAu⟩ := lift3 hle hlA
  obtain ⟨hYi, hYl, -⟩ := lift3 hle hYa
  have hpub : ∀ i (hi : i < A_send.nFresh), i ≠ 3 → fr[i].Publishable tr' := by
    intro i hi h3
    have := lift3 hle (hfr i hi)
    simp only [sendLabels, h3, ↓reduceIte] at this
    exact ⟨this.1, by rw [this.2.1]; exact Label.canFlow_refl _ _⟩
  -- the inner signature, on `h(Ya)` for the fresh `Ya`
  have hhY : (node "h" [fr[3]]).Invariant tr' :=
    (node_Invariant _ _ _).2 ⟨by simpa using hYi, by rw [shape_hash_eq]; exact fun h => False.elim h⟩
  have hsignIn : (node "sign" [node "h" [fr[3]], σ.ltkA]).Publishable tr' := by
    refine sign_publishable hhY hlAi ?_
    rcases hlAu with hu | hu
    · left
      rw [hu]
      intro X _
      exact .inr ⟨fr[3], rfl, hYf⟩
    · exact .inr ⟨hlAi, hu⟩
  have hpt : ⟪fr[3], node "h" [fr[3]], node "sign" [node "h" [fr[3]], σ.ltkA]⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hYi, hhY, hsignIn.1⟩)
  have hYB : (fr[3].label tr').CanFlow (lB.label tr') tr'.erase := by
    rw [hYl, hlBl]
    intro trL _ hcor
    simp only [yaLabel, Label.isCorrupt_join]
    exact .inr hcor
  have hptl : (⟪fr[3], node "h" [fr[3]], node "sign" [node "h" [fr[3]], σ.ltkA]⟫.label tr').CanFlow
      (lB.label tr') tr'.erase := by
    refine tuple_canFlow sig_known rfl (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hYB, ?_, ?_⟩
    · rw [node_label]
      intro trL hle' hcor
      simp only [labelRule, shape_hash_eq]
      simp only [destructors] at *
      exact .inl (.inr (hYB trL hle' hcor))
    · rw [node_label]
      intro trL _ _
      simp [labelRule, shape_sign_eq _ _ (by decide : AppRoles.role "sign" ≠ some .recSig), destructors,
        Label.isCorrupt_pub]
  have haenc : (node "aenc" [⟪fr[3], node "h" [fr[3]], node "sign" [node "h" [fr[3]], σ.ltkA]⟫,
      node "pk" [lB]]).Publishable tr' :=
    aenc_publishable hpt hlBi (Bytes.wellFormed_of_invariant _ _ hlBi) (.inl ⟨hptl, trivial⟩)
  have hBp := isPub_publishable hB tr'
  have htup : ⟪fr[0], fr[1], σ.B, fr[2], node "aenc" [⟪fr[3], node "h" [fr[3]],
      node "sign" [node "h" [fr[3]], σ.ltkA]⟫, node "pk" [lB]]⟫.Publishable tr' :=
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hpub 0 (by decide) (by decide), hpub 1 (by decide) (by decide), hBp, hpub 2 (by decide) (by decide), haenc⟩)
  have hh : (node "h" [⟪fr[0], fr[1], σ.B, fr[2], node "aenc" [⟪fr[3], node "h" [fr[3]],
      node "sign" [node "h" [fr[3]], σ.ltkA]⟫, node "pk" [lB]]⟫]).Publishable tr' :=
    node_publishable (by simp [htup])
  have hsign : (node "sign" [node "h" [⟪fr[0], fr[1], σ.B, fr[2], node "aenc" [⟪fr[3],
      node "h" [fr[3]], node "sign" [node "h" [fr[3]], σ.ltkA]⟫, node "pk" [lB]]⟫], σ.ltkA]).Publishable tr' := by
    refine sign_publishable hh.1 hlAi ?_
    rcases hlAu with hu | hu
    · left
      rw [hu]
      intro X hX
      obtain rfl := ltkUsage_inj hX
      have hi := actionAt_of_loggedAt hlog
        (a := Action.Running_A σ.A σ.B ⟪pub "A", pub "B", fr[2], fr[3]⟫)
        (by simp only [A_send, A_send.Ya, A_send.c, A_send.ha, A_send.m, A_send.na, A_send.ta, A_send.xa, List.mem_cons]; exact .inl rfl)
      exact .inl ⟨fr[0], fr[1], σ.B, fr[2], fr[3], node "sign" [node "h" [fr[3]], σ.ltkA], node "pk" [lB], rfl,
        ⟨_, hi⟩, Bytes.wellFormed_of_invariant _ _ hYi, hYl⟩
    · exact .inr ⟨hlAi, hu⟩
  refine ⟨by simp [A_send, A_send.Ya, A_send.c, A_send.ha, A_send.m, A_send.na, A_send.ta, A_send.xa], ?_⟩
  intro o ho
  simp only [A_send, A_send.Ya, A_send.c, A_send.ha, A_send.m, A_send.na, A_send.ta, A_send.xa, List.mem_singleton] at ho
  subst ho
  simp only [ea, eh, es, hpk]
  refine tuple_publishable sig_known rfl (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨isPub_publishable hA tr', hpub 0 (by decide) (by decide), hpub 1 (by decide) (by decide), hBp,
    hpub 2 (by decide) (by decide), haenc, hh, hsign⟩⟩

theorem receive_ok : RuleInv B_receive (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.x pk(σ.ltkA)))) (by simp [B_receive])
  simp only [Prem.fact, stateInv_user, ep] at h1
  obtain ⟨l, hpk, hli, hll, hlu⟩ := h1
  obtain rfl : σ.ltkA = l := by have := (node_inj hpk).2; simpa using this
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.x, σ.ta, σ.na, σ.B, σ.xa,
    aenc(⟪σ.Ya, h(σ.Ya), sign(h(σ.Ya), σ.ltkA)⟫,
      pk(σ.ltkB)),
    h(⟪σ.ta, σ.na, σ.B, σ.xa, aenc(⟪σ.Ya, h(σ.Ya),
      sign(h(σ.Ya), σ.ltkA)⟫, pk(σ.ltkB))⟫),
    sign(h(⟪σ.ta, σ.na, σ.B, σ.xa, aenc(⟪σ.Ya,
      h(σ.Ya), sign(h(σ.Ya), σ.ltkA)⟫, pk(σ.ltkB))⟫),
      σ.ltkA)⟫)) (by simp [B_receive])
  simp only [Prem.fact, stateInv_In, ea, eh, es, ep] at h2
  have hc := tuple_args_publishable sig_known rfl h2 (by simp)
  have hsig := hc (node "sign" [node "h" [⟪σ.ta, σ.na, σ.B, σ.xa,
    node "aenc" [⟪σ.Ya, node "h" [σ.Ya], node "sign" [node "h" [σ.Ya], σ.ltkA]⟫,
      node "pk" [σ.ltkB]]⟫], σ.ltkA]) (by simp)
  have haenc := hc (node "aenc" [⟪σ.Ya, node "h" [σ.Ya], node "sign" [node "h" [σ.Ya], σ.ltkA]⟫,
    node "pk" [σ.ltkB]]) (by simp)
  have hpt := ((node_Invariant _ _ _).1 haenc.1).1
    ⟪σ.Ya, node "h" [σ.Ya], node "sign" [node "h" [σ.Ya], σ.ltkA]⟫ (by simp)
  have hYi : σ.Ya.Invariant tr := tuple_args_Invariant sig_known rfl hpt σ.Ya (by simp)
  have hcor : (σ.ltkA.label tr).CanFlow Label.pub tr.erase → (ltkLabel σ.x).IsCorrupt tr.erase := fun h =>
    corrupt_of_canFlow (by rw [← hll]; exact h)
  -- what the signature gives
  have key : (σ.Ya.label tr = yaLabel σ.x σ.B ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Running_A σ.x σ.B ⟪pub "A", pub "B", σ.xa, σ.Ya⟫))) ∨
      (ltkLabel σ.x).IsCorrupt tr.erase := by
    rcases sign_inv hsig with hp | hkp
    · rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp σ.x rfl with ⟨ta, na, B, xa, Ya, s, pkB, he, hrun, -, hyl⟩ | ⟨Ya, he, hf⟩
        · simp only [signed] at he
          have he1 := (node_inj he).2
          simp only [List.cons.injEq, and_true] at he1
          have he2 := tuple_inj sig_known rfl (by simp) he1
          simp only [List.cons.injEq, and_true] at he2
          obtain ⟨rfl, rfl, rfl, rfl, he3⟩ := he2
          obtain ⟨he4, -⟩ := List.cons.inj (node_inj he3).2
          have he5 := tuple_inj sig_known rfl (by simp) he4
          simp only [List.cons.injEq] at he5
          obtain ⟨rfl, -⟩ := he5
          exact .inl ⟨hyl, hrun⟩
        · have he1 := (node_inj he).2
          simp only [List.cons.injEq, and_true] at he1
          rw [← he1, tuple_cons sig_known rfl] at hf
          simp [isFresh, bytes_disjoint.rnd_node] at hf
      · exact .inr (hcor hu)
    · exact .inr (hcor hkp.2)
  refine ⟨?_, fun tr' _ _ _ => ⟨by simp [B_receive], by simp [B_receive]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [B_receive, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rcases key with ⟨-, hrun⟩ | hc
    · exact .inl hrun
    · exact .inr hc
  · rcases key with ⟨hyl, -⟩ | hc
    · exact .inl ⟨hYi, hyl⟩
    · exact .inr hc⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, getpk_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩
  · exact ⟨_, send_ok⟩
  · exact ⟨_, receive_ok.toF⟩

/-! ## The lemmas -/

/-- **`agreement_B`**, proven with DyLean's methodology. -/
theorem agreement_B_proof : agreement_B := by
  intro tr h _ _ A B t i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (∃ j, _) ∨ _ at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
    exact .inl ⟨j, hj', hlt⟩
  · exact .inr (.inl ⟨r, (actionAt_prefix hr).2⟩)

/-- **`Secrecy`**, proven with DyLean's methodology: `K(m)` makes `m` publishable, so its
    label, `A`'s or `B`'s, is corrupt. -/
theorem secrecy_proof : Secrecy := by
  intro tr h _ _ ⟨A, B, m, i, hi, ⟨r, hr⟩, hnoB, hnoA⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (_ ∧ _) ∨ _ at hev
  rw [Trace.erase_prefix] at hev
  rcases hev with ⟨hmi, hml⟩ | ⟨q, hq⟩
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

end CcittX509_1c
