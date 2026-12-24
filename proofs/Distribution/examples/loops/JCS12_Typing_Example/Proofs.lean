/-
  Design document §16 (D70): the lemmas `Client_session_key_secrecy` and `Client_auth` of
  `examples/loops/JCS12_Typing_Example.spthy` (the version whose server checks the client's name
  with `_restrict`), proven with Bob DyLean's methodology, without hypotheses: the proof of the copy
  in `auto-sources` (`Distribution/examples/features/auto_sources/tamarin_repo/loops/JCS12_Typing_Example/Proofs.lean`), whose text differs only in a `let`
  and the position of the restriction among the actions.

  As for the version without `_restrict` (`JCS12TypingExampleNoSLProofs`), with two changes:
  * the restriction `C = fst(snd(adec(request, ltkS)))` of `Serv_1` is an action
    `Restr_Serv_1_1(C, …)` and a restriction of the trace, not a check of the step. The labels of
    the clients' keys are joined with `badLabel`, corrupt once some `Restr_Serv_1_1(x, y)` with
    `x ≠ y` is logged: a server step that violates the restriction makes every client key
    publishable, and the trace's restriction excludes such steps at the end;
  * for `Client_auth`, the client's key has a usage naming the client and its server, and the
    encryption predicate of `<'2', k>` under `C`'s key records the server's
    `ReceivedKey(C, S, k)`.
-/
import Distribution.examples.loops.JCS12_Typing_Example.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace JCS12_Typing_Example

#tamarin_proof_traces

#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- The label of `A`'s long-term keys: corrupt once `LtkReveal(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkReveal A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "JCS12Ltk", tag := "", data := some A }

theorem ltkUsage_inj {A B : Bytes} (h : ltkUsage A = ltkUsage B) : A = B := by
  simp only [ltkUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

/-- Some server step violated its restriction `C = fst(snd(adec(request, ltkS)))`. -/
def badLabel : Label where
  IsCorrupt tr := ∃ i x y, ActionAt tr i (LAction.user (Action.Restr_Serv_1_1 x y)) ∧ x ≠ y
  isCorrupt_mono _ _ hle := fun ⟨i, x, y, h, hne⟩ => ⟨i, x, y, actionAt_later hle h, hne⟩

/-- The client's `k` for `C` and `S`: known to both, or to all on a trace that violates the
    restriction. -/
def keyLabel (C S : Bytes) : Label := ((ltkLabel C).join (ltkLabel S)).join badLabel

/-- The usage of the client's `k` for `C` and `S`. -/
def kUsage (C S : Bytes) : Usage := { type := "JCS12Key", tag := "", data := some (node "pair" [C, S]) }

theorem kUsage_inj {C S C' S' : Bytes} (h : kUsage C S = kUsage C' S') : C = C' ∧ S = S' := by
  simp only [kUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h
  have := (node_inj h).2
  simpa using this

instance preds : AppPreds where
  encPred u m tr := ∀ X, u = ltkUsage X →
    (∃ C k, m = ⟪pub "1", ⟪C, k⟫⟫ ∧ k.WellFormed tr ∧ k.label tr = keyLabel C X ∧
      k.HasUsage (kUsage C X) tr ∧ isFresh k = true) ∨
    (∃ k, m = ⟪pub "2", k⟫ ∧ isFresh k = true ∧ k.WellFormed tr ∧ ∃ S j,
      ActionAt tr.erase j (LAction.user (Action.ReceivedKey X S k)) ∧ k.HasUsage (kUsage X S) tr)
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h X hX
    rcases h X hX with ⟨C, k, hm, hwf, hl, hu, hf⟩ | ⟨k, hm, hf, hwf, S, j, hj, hu⟩
    · exact .inl ⟨C, k, hm, Bytes.WellFormed.mono k tr1 tr2 hle hwf,
        by rw [← Bytes.label.mono k tr1 tr2 hle hwf]; exact hl, Bytes.HasUsage.mono _ _ tr1 tr2 hwf hle hu, hf⟩
    · exact .inr ⟨k, hm, hf, Bytes.WellFormed.mono k tr1 tr2 hle hwf, S, j,
        actionAt_later (Trace.erase.mono tr1 tr2 hle) hj, Bytes.HasUsage.mono _ _ tr1 tr2 hwf hle hu⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Pk A p => isPub A = true ∧
        ∃ l, p = node "pk" [l] ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Client_1 C S k => k.Invariant tr ∧ k.label tr = keyLabel C S ∧ k.HasUsage (kUsage C S) tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨hA, l, rfl, h⟩ := h; exact ⟨hA, l, rfl, lift3 hle h⟩
    | Client_1 C S k => exact lift3 hle h

/-- `SessKeyC(C, S, k)`: `k` is known to `C` and `S`; and `S` received it, or it is corrupt. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SessKeyC C S k => (k.Invariant tr ∧ k.label tr = keyLabel C S) ∧
        ((∃ a, ActionAt tr.erase a (LAction.user (Action.ReceivedKey C S k))) ∨ (keyLabel C S).IsCorrupt tr.erase)
    | _ => True

#tamarin_proof_invariant

/-! ## The rules keep the invariant -/

theorem eaenc (xs : List Bytes) : app sig "aenc" xs = node "aenc" xs := app_free sig_known rfl (by decide)
theorem epk (xs : List Bytes) : app sig "pk" xs = node "pk" xs := app_free sig_known rfl (by decide)

theorem isPub_node {f : String} {args : List Bytes} : isPub (node f args) = false := by
  simp [isPub, bytes_disjoint.lit_node]

theorem register_ok : RuleInv Register_pk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, Register_pk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, by simp [Register_pk]⟩
  intro c hc
  simp only [Register_pk, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h0
  · exact ⟨hwf, fr[0], epk _, h0⟩⟩

theorem getpk_ok : RuleInv Get_pk (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Get_pk], ?_⟩
  intro tr' hle _ _
  have hp := hprems (Prem.persistent (LFact.user (Fact.Pk σ.A σ.pk))) (by simp [Get_pk])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨-, l, hpk, hl, -, -⟩ := hp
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

theorem client1_ok : RuleInvF Client_1 (fun σ _ => (fun _ => keyLabel σ.C σ.S, kUsage σ.C σ.S)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨-, -, hC⟩ := hwf
  refine ⟨by simp [eventInv_mkInstance, Client_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.S σ.pkS))) (by simp [Client_1])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, lS, hpk, hlS⟩ := h1
  obtain ⟨hlSi, hlSl, hlSu⟩ := lift3 hle hlS
  obtain ⟨hki, hkl, hku⟩ := lift3 hle (hfr 0 (by decide))
  have hkf := (hfresh 0 (by decide)).1
  have hCp := isPub_publishable hC tr'
  have hinner : ⟪σ.C, fr[0]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hCp.1, hki⟩)
  have hm : ⟪pub "1", ⟪σ.C, fr[0]⟫⟫.Invariant tr' :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(pub_publishable _ _).1, hinner⟩)
  have hout : (node "aenc" [⟪pub "1", ⟪σ.C, fr[0]⟫⟫, node "pk" [lS]]).Publishable tr' := by
    refine aenc_publishable hm hlSi (Bytes.wellFormed_of_invariant _ _ hlSi) ?_
    rcases hlSu with hu | hu
    · refine .inl ⟨?_, ?_⟩
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow (pub_publishable _ _) _, tuple_canFlow sig_known rfl (by simp) ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow hCp _, ?_⟩
        rw [hkl, hlSl]
        intro trL _ hc
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inl (.inr hc)
      · intro S' hS'
        obtain rfl := ltkUsage_inj (hu.symm.trans hS')
        exact .inl ⟨σ.C, fr[0], rfl, Bytes.wellFormed_of_invariant _ _ hki, hkl, hku, hkf⟩
    · -- `S`'s key is publishable, and so is `k`
      have hkp : fr[0].Publishable tr' := by
        refine ⟨hki, ?_⟩
        rw [hkl]
        intro trL hL hp
        have := hu trL hL hp
        rw [hlSl] at this
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inl (.inr this)
      refine .inr (tuple_publishable sig_known rfl (by simp) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨pub_publishable _ _, tuple_publishable sig_known rfl (by simp) ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hCp, hkp⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Client_1, List.mem_singleton] at hc
    subst hc
    exact ⟨hki, hkl, hku⟩
  · intro o ho
    simp only [Client_1, List.mem_singleton] at ho
    subst ho
    (try dsimp only [Client_1.k, Client_1.request]; rw [eaenc, hpk])
    exact hout⟩

theorem client2_ok : RuleInv Client_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Client_1 σ.C σ.S σ.k))) (by simp [Client_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hki, hkl, hku⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In aenc(⟪pub "2", σ.k⟫, pk(σ.ltkC))))
    (by simp [Client_2])
  simp only [Prem.fact, stateInv_In, eaenc, epk] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.C σ.ltkC))) (by simp [Client_2])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨-, hll, hlu⟩ := h3
  have hcor : ∀ {l : Bytes} {L : Label}, l.label tr = L → (l.label tr).CanFlow Label.pub tr.erase →
      L.IsCorrupt tr.erase := fun he h => corrupt_of_canFlow (by rw [← he]; exact h)
  have hkc : σ.k.Publishable tr → (keyLabel σ.C σ.S).IsCorrupt tr.erase := fun h => hcor hkl h.2
  have key : (∃ a, ActionAt tr.erase a (LAction.user (Action.ReceivedKey σ.C σ.S σ.k))) ∨
      (keyLabel σ.C σ.S).IsCorrupt tr.erase := by
    obtain ⟨-, henc | hmp⟩ := aenc_inv h2
    · obtain ⟨hflow, hp⟩ := henc
      rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp σ.C rfl with ⟨C, k, he, -⟩ | ⟨k, he, -, -, S', j, hj, hku'⟩
        · rw [pair_node sig_known rfl (pub "2") σ.k, pair_node sig_known rfl C k,
            pair_node sig_known rfl (pub "1") (node "pair" [C, k])] at he
          have := (node_inj he).2
          simp only [List.cons.injEq, and_true] at this
          exact absurd (pub_eq_pub.1 this.1) (by decide)
        · have := tuple_inj sig_known rfl (by simp) he
          simp only [List.cons.injEq, and_true] at this
          obtain ⟨-, rfl⟩ := this
          rcases Bytes.hasUsage_inj _ _ _ _ hku hku' with heq | hpub
          · obtain ⟨-, rfl⟩ := kUsage_inj heq
            exact .inl ⟨j, hj⟩
          · exact .inr (hcor hkl hpub)
      · -- `C`'s key is publishable, so the plaintext's label is corrupt
        have hf := Label.canFlow_trans _ _ _ _ hflow (by rw [hll] at hu ⊢; exact hu)
        have hkf : (σ.k.label tr).CanFlow Label.pub tr.erase := fun trL hL hp =>
          tuple_corrupt sig_known rfl (hf trL hL hp) σ.k (by simp)
        exact .inr (hcor hkl hkf)
    · exact .inr (hkc (tuple_args_publishable sig_known rfl hmp (by simp) σ.k (by simp)))
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [Client_2], by simp [Client_2]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [Client_2, List.mem_singleton] at ha
  subst ha
  exact ⟨⟨hki, hkl⟩, key⟩⟩

/-- A destructor applied to a publishable value. -/
theorem snd_pub {tr : ProofTrace} {d : Bytes} (h : d.Publishable tr) : snd(d).Publishable tr :=
  app_publishable sig_known _ _ (by simp only [List.mem_singleton, forall_eq]; exact h)

/-- `snd` of a fresh atom stays a node, which is publishable. -/
theorem snd_fresh {tr : ProofTrace} {k : Bytes} (hi : k.Invariant tr) (hf : isFresh k = true) :
    snd(k).Publishable tr := by
  rcases app_snd sig_known rfl k with ⟨x, y, rfl, -⟩ | h
  · simp [isFresh, bytes_disjoint.rnd_node] at hf
  · rw [h]; exact destructor_publishable (by decide) rfl (by simp [hi])

/-- The key that the server encrypts: publishable, or the honest client's `k` for the name the
    request carries (or that name is no public name). -/
theorem serv_key {S ltkS request : Bytes} {tr : ProofTrace}
    (hl : ltkS.Invariant tr ∧ ltkS.label tr = ltkLabel S ∧ ltkS.HasUsage (ltkUsage S) tr)
    (hreq : request.Publishable tr) :
    snd(snd(adec(request, ltkS))).Publishable tr ∨
    (snd(snd(adec(request, ltkS))).Invariant tr ∧
      isFresh snd(snd(adec(request, ltkS))) = true ∧
      ∃ C, snd(snd(adec(request, ltkS))).label tr = keyLabel C S ∧
        snd(snd(adec(request, ltkS))).HasUsage (kUsage C S) tr ∧
        (fst(snd(adec(request, ltkS))) = C ∨
          isPub fst(snd(adec(request, ltkS))) = false)) := by
  obtain ⟨hli, hll, hlu⟩ := hl
  rcases app_adec sig_known rfl request ltkS with ⟨m, hrq, hd⟩ | hd
  · rw [hd]
    rw [hrq] at hreq
    obtain ⟨hmi, henc | hmp⟩ := aenc_inv hreq
    · obtain ⟨hflow, hp⟩ := henc
      rcases hlu with hu | hu
      · rw [hu] at hp
        rcases hp S rfl with ⟨C, k, rfl, -, hkl, hku, hkf⟩ | ⟨k, rfl, hkf, -⟩
        · rw [pair_node sig_known rfl C k, pair_node sig_known rfl (pub "1") (node "pair" [C, k])] at hmi ⊢
          have hpi : (node "pair" [C, k]).Invariant tr := ((node_Invariant _ _ _).1 hmi).1 _ (by simp)
          have hki : k.Invariant tr := ((node_Invariant _ _ _).1 hpi).1 _ (by simp)
          rcases app_snd_pair sig_known rfl (pub "1") (node "pair" [C, k]) with h1 | h1
          · rw [h1]
            rcases app_snd_pair sig_known rfl C k with h2 | h2
            · rw [h2]
              refine .inr ⟨hki, hkf, C, hkl, hku, ?_⟩
              rcases app_fst_pair sig_known rfl C k with h3 | h3
              · exact .inl h3
              · exact .inr (by rw [h3]; exact isPub_node)
            · rw [h2]; exact .inl (destructor_publishable (by decide) rfl (by simp [hpi]))
          · rw [h1]
            exact .inl (snd_pub (destructor_publishable (by decide) rfl (by simp [hmi])))
        · rw [pair_node sig_known rfl (pub "2") k] at hmi ⊢
          have hki : k.Invariant tr := ((node_Invariant _ _ _).1 hmi).1 _ (by simp)
          rcases app_snd_pair sig_known rfl (pub "2") k with h1 | h1
          · rw [h1]; exact .inl (snd_fresh hki hkf)
          · rw [h1]
            exact .inl (snd_pub (destructor_publishable (by decide) rfl (by simp [hmi])))
      · -- the key is publishable, and so is the plaintext
        have hmp : m.Publishable tr := ⟨hmi, Label.canFlow_trans _ _ _ _ hflow (by rw [hll] at hu ⊢; exact hu)⟩
        exact .inl (snd_pub (snd_pub hmp))
    · exact .inl (snd_pub (snd_pub hmp))
  · rw [hd]
    have hdp : (node "adec" [request, ltkS]).Publishable tr :=
      destructor_publishable (by decide) rfl (by simp [hreq.1, hli])
    exact .inl (snd_pub (snd_pub hdp))

theorem serv1_ok : RuleInvF Serv_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.S σ.ltkS))) (by simp [Serv_1])
  simp only [Prem.fact, stateInv_user] at h1
  have h2 := hprems (Prem.linear (LFact.In σ.request)) (by simp [Serv_1])
  simp only [Prem.fact, stateInv_In] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.C σ.pkC))) (by simp [Serv_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨hCpub, lC, hpkC, hlC⟩ := h3
  have key := serv_key h1 h2
  refine ⟨by simp [eventInv_mkInstance, Serv_1, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Serv_1], ?_⟩
  intro o ho
  simp only [Serv_1, List.mem_singleton] at ho
  subst ho
  rw [eaenc, hpkC]
  obtain ⟨hlCi, hlCl, hlCu⟩ := lift3 hle hlC
  have hm2 : ∀ K : Bytes, K.Publishable tr' → ⟪pub "2", K⟫.Publishable tr' := fun K hK =>
    tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hK⟩)
  have hpubout : ∀ K : Bytes, K.Publishable tr' →
      (node "aenc" [⟪pub "2", K⟫, node "pk" [lC]]).Publishable tr' := fun K hK =>
    aenc_publishable (hm2 _ hK).1 hlCi (Bytes.wellFormed_of_invariant _ _ hlCi) (.inr (hm2 _ hK))
  rcases key with hK | ⟨hKi, hKf, C, hKl, hKu, hC⟩
  · exact hpubout _ (Bytes.Publishable.mono_fast _ tr tr' hle hK)
  have hKi' := Bytes.Invariant.mono_fast _ tr tr' hle hKi
  have hKwf := Bytes.wellFormed_of_invariant _ _ hKi
  have hKl' : snd(snd(adec(σ.request, σ.ltkS))).label tr' = keyLabel C σ.S := by
    rw [← Bytes.label.mono _ tr tr' hle hKwf]; exact hKl
  have hKu' := Bytes.HasUsage.mono _ _ tr tr' hKwf hle hKu
  by_cases hrs : σ.C = fst(snd(adec(σ.request, σ.ltkS))) ∧
      fst(snd(adec(σ.request, σ.ltkS))) = C
  · obtain ⟨h1', h2'⟩ := hrs
    have hCC : σ.C = C := h1'.trans h2'
    subst hCC
    rcases hlCu with hu | hu
    · refine aenc_publishable ?_ hlCi (Bytes.wellFormed_of_invariant _ _ hlCi) (.inl ⟨?_, ?_⟩)
      · exact tuple_Invariant sig_known rfl (by simp) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨(pub_publishable _ _).1, hKi'⟩)
      · refine tuple_canFlow sig_known rfl (by simp) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨publishable_canFlow (pub_publishable _ _) _, ?_⟩
        rw [hKl', hlCl]
        intro trL _ hc
        simp only [keyLabel, Label.isCorrupt_join]
        exact .inl (.inl hc)
      · intro X hX
        obtain rfl := ltkUsage_inj (hu.symm.trans hX)
        refine .inr ⟨_, rfl, hKf, Bytes.wellFormed_of_invariant _ _ hKi', σ.S, tr.length, ?_, hKu'⟩
        exact actionAt_of_loggedAt hlog (by simp [Serv_1])
    · refine hpubout _ ⟨hKi', ?_⟩
      rw [hKl']
      intro trL hL hp
      have := hu trL hL hp
      rw [hlCl] at this
      simp only [keyLabel, Label.isCorrupt_join]
      exact .inl (.inl this)
  · -- the step violates its restriction, or the name is no public name: every client key is
    -- corrupt after it
    have hne : σ.C ≠ fst(snd(adec(σ.request, σ.ltkS))) := by
      intro he
      rcases hC with hC | hC
      · exact hrs ⟨he, hC⟩
      · rw [← he] at hC; rw [hCpub] at hC; cases hC
    have hbad : badLabel.IsCorrupt tr'.erase :=
      ⟨tr.length, _, _, actionAt_of_loggedAt hlog (by simp [Serv_1]), hne⟩
    refine hpubout _ ⟨hKi', ?_⟩
    rw [hKl']
    intro trL hL _
    simp only [keyLabel, Label.isCorrupt_join]
    exact .inr (badLabel.isCorrupt_mono _ _ hL hbad)⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok.toF⟩
  · exact ⟨_, getpk_ok.toF⟩
  · exact ⟨_, reveal_ok.toF⟩
  · exact ⟨_, client1_ok⟩
  · exact ⟨_, client2_ok.toF⟩
  · exact ⟨_, serv1_ok⟩

/-! ## The lemmas -/

/-- A corrupt client key on a trace with the restriction: `C`'s or `S`'s key was revealed. -/
theorem corrupt_reveal {trP : ProofTrace} (hres : Restr_Serv_1_1 trP.erase) {C S : Bytes} {i : Nat}
    (hc : (keyLabel C S).IsCorrupt (trP.prefix i).erase) :
    (∃ r, ActionAt trP.erase r (LAction.user (Action.LtkReveal S)) ∧ r < i) ∨
      ∃ r, ActionAt trP.erase r (LAction.user (Action.LtkReveal C)) ∧ r < i := by
  rw [Trace.erase_prefix] at hc
  simp only [keyLabel, Label.isCorrupt_join] at hc
  rcases hc with (⟨r, hr⟩ | ⟨r, hr⟩) | ⟨r, x, y, hr, hne⟩
  · obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
    exact .inr ⟨r, hr', hlt⟩
  · obtain ⟨hlt, hr'⟩ := actionAt_prefix hr
    exact .inl ⟨r, hr', hlt⟩
  · exact (hne (hres x y r (actionAt_prefix hr).2)).elim

/-- **`Client_session_key_secrecy`**, proven with Bob DyLean's methodology: `K(k)` at `j` makes
    `k` publishable on the prefix before `j`, so `C`'s or `S`'s long-term key was revealed
    before `j` (the restriction excludes the violating server steps). -/
theorem Client_session_key_secrecy_proof : Client_session_key_secrecy := by
  intro tr h _ hres S C k i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (_ ∧ _) ∧ _ at hev
  obtain ⟨⟨hki, hkl⟩, -⟩ := hev
  obtain ⟨rk, hrk, hmk⟩ := hj
  have hkp : k.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rk j trP hinv hrk _ hmk
  have e1 := Bytes.label.mono k _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant k _ hki)
  have e2 := Bytes.label.mono k _ _ (Trace.prefix_le trP j) (Bytes.wellFormed_of_invariant k _ hkp.1)
  have hflow := hkp.2
  rw [e2, ← e1, hkl] at hflow
  exact corrupt_reveal hres.1 (corrupt_of_canFlow hflow)

/-- **`Client_auth`**, proven with Bob DyLean's methodology: the client's `k` came back under its
    key from a server that logged `ReceivedKey(C, S, k)`, or the key is corrupt before `i`. -/
theorem Client_auth_proof : Client_auth := by
  intro tr h _ hres _ C S k i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev := Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  change (_ ∧ _) ∧ _ at hev
  obtain ⟨-, ⟨a, ha⟩ | hc⟩ := hev
  · rw [Trace.erase_prefix] at ha
    exact .inl ⟨a, (actionAt_prefix ha).2⟩
  · exact .inr (corrupt_reveal hres.1 hc)

end JCS12_Typing_Example
