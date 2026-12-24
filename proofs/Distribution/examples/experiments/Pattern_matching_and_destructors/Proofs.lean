/-
  Design document §16 (D70): `Responder_secrecy` of
  `examples/experiments/Pattern_matching_and_destructors.spthy`, proven with Bob DyLean's
  methodology, without hypotheses. The theory's equations `isPair(pair(x, y)) = true`,
  `encSucc(senc(x, y), y) = true` and `and(true, true) = true` are user tests, which the label
  library accepts (`RRule.isTest`): their results are the public constant `true` or stuck nodes.

  A key `k` is corrupt once `Rev(k)` is logged, or once some `IsTrue(x)` with `x ≠ true` is logged
  (`badLabel`), which the restriction `True_is_true` excludes at the end. Its usage names it, and
  its encryption predicate says that `<s, p>` has `s` with the key's label and a publishable `p`
  (the initiator's `~sec` and `~pub`). A responder step whose checks hold received
  `senc(<s, p>, key)`: honest, so `s` has the key's label, or made under a publishable key. A step
  whose checks fail logs `IsTrue(x)` with `x ≠ true`, so the key is publishable from then on, and
  so is the step's output.
-/
import Distribution.examples.experiments.Pattern_matching_and_destructors.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

open DY Tamarin
open Tamarin.Notation

namespace Pattern_matching_and_Destructors

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and predicates -/

/-- Corrupt once `Rev(k)` is logged. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.Rev k))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

/-- Some check failed: `IsTrue(x)` with `x ≠ true` (excluded by the restriction). -/
def badLabel : Label where
  IsCorrupt tr := ∃ i x, ActionAt tr i (LAction.user (Action.IsTrue x)) ∧ x ≠ true()
  isCorrupt_mono _ _ hle := fun ⟨i, x, h, hne⟩ => ⟨i, x, actionAt_later hle h, hne⟩

/-- A key `k`: corrupt once revealed, or once a check failed. -/
def keyLabel (k : Bytes) : Label := (revLabel k).join badLabel

def keyUsage (k : Bytes) : Usage := { type := "PMKey", tag := "", data := some k }

theorem keyUsage_inj {a b : Bytes} (h : keyUsage a = keyUsage b) : a = b := by
  simp only [keyUsage, Usage.mk.injEq, Option.some.injEq, true_and] at h; exact h

instance preds : AppPreds where
  encPred u m tr := ∀ k, u = keyUsage k →
    ∃ s p, m = ⟪s, p⟫ ∧ s.WellFormed tr ∧ s.label tr = keyLabel k ∧ p.WellFormed tr ∧
      p.label tr = Label.pub
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by
    intro _ _ _ u m tr1 tr2 _ hle h k hk
    obtain ⟨s, p, hm, hwf, hl, hpw, hpl⟩ := h k hk
    exact ⟨s, p, hm, Bytes.WellFormed.mono s tr1 tr2 hle hwf,
      by rw [← Bytes.label.mono s tr1 tr2 hle hwf]; exact hl, Bytes.WellFormed.mono p tr1 tr2 hle hpw,
      by rw [← Bytes.label.mono p tr1 tr2 hle hpw]; exact hpl⟩
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def keyOk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = keyLabel k ∧ k.HasUsage (keyUsage k) tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Key k => keyOk k tr
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Key k => exact lift3 hle h

/-- `Secret(s, k)`: if the step's checks hold, `s` has the key's label, or the key is corrupt. -/
instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Secret s k => (∀ x, LAction.user (Action.IsTrue x) ∈ acts → x = true()) →
        (keyLabel k).IsCorrupt tr.erase ∨ (s.Invariant tr ∧ s.label tr = keyLabel k)
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

/-! ## The equations -/

theorem hsenc (m k : Bytes) : senc(m, k) = node "senc" [m, k] := app_free sig_known rfl (by decide)
theorem htrue : true() = node "true" [] := app_free sig_known rfl (by decide)
theorem hpair (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_node sig_known rfl a b

theorem sig_rules : sig.rules = [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
    ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
    ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩,
    ⟨.app "isPair" [.app "pair" [.var 0, .var 1]], .app "true" []⟩,
    ⟨.app "encSucc" [.app "senc" [.var 0, .var 1], .var 1], .app "true" []⟩,
    ⟨.app "and" [.app "true" [], .app "true" []], .app "true" []⟩] := rfl

/-- `f(args)` is a node, or the result of an equation. -/
theorem app_cases (f : String) (args : List Bytes)
    (hms : (sig.multiset && f == "union" || sig.dh && Semantics.Signature.dhSyms.contains f) = false) :
    app sig f args = node f args ∨ ∃ r ∈ sig.rules, r.rewrite? f args = some (app sig f args) := by
  obtain ⟨hms, hdh⟩ := Bool.or_eq_false_iff.1 hms
  unfold Tamarin.app
  simp only [not_union hms, hdh, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => exact .inl rfl
  | some b =>
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact .inr ⟨r, hr, hrw⟩

theorem rewrite_and {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "and" [.app "true" [], .app "true" []], .app "true" []⟩ f args = some b) :
    args = [node "true" [], node "true" []] := by
  simp only [Semantics.RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [x, y], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, -⟩ := matchEquationTerms_cons h2
      obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app h1
      obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app h3
      have hx := matchEquationTerms_length hxs
      have hy := matchEquationTerms_length hys
      match xs, ys, hx, hy with
      | [], [], _, _ => rfl
  · simp at h

theorem rewrite_encSucc {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "encSucc" [.app "senc" [.var 0, .var 1], .var 1], .app "true" []⟩ f args = some b) :
    ∃ m k, args = [node "senc" [m, k], k] := by
  simp only [Semantics.RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [c, key], _, hs =>
      obtain ⟨s1, h1, h2⟩ := matchEquationTerms_cons hs
      obtain ⟨s2, h3, h4⟩ := matchEquationTerms_cons h2
      obtain rfl := matchEquationTerms_nil h4
      obtain ⟨m, k, rfl, rfl⟩ := match_two h1
      rcases matchEquationTerm_var h3 with ⟨hl3, rfl⟩ | ⟨hl3, -⟩
      · simp [List.lookup] at hl3
        subst hl3
        exact ⟨m, k, rfl⟩
      · simp [List.lookup] at hl3
  · simp at h

theorem rewrite_isPair {f : String} {args : List Bytes} {b : Bytes}
    (h : Semantics.RRule.rewrite? ⟨.app "isPair" [.app "pair" [.var 0, .var 1]], .app "true" []⟩ f args = some b) :
    ∃ x y, args = [node "pair" [x, y]] := by
  simp only [Semantics.RRule.rewrite?] at h
  split at h
  · obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 h
    have hl := matchEquationTerms_length hs
    match args, hl, hs with
    | [d], _, hs =>
      obtain ⟨s1, h1, -⟩ := matchEquationTerms_cons hs
      obtain ⟨x, y, rfl, -⟩ := match_two h1
      exact ⟨x, y, rfl⟩
  · simp at h

theorem app_and_true {a b : Bytes} (h : and(a, b) = node "true" []) :
    a = node "true" [] ∧ b = node "true" [] := by
  rcases app_cases "and" [a, b] rfl with h' | ⟨r, hr, hrw⟩
  · rw [h'] at h; exact absurd (node_inj h).1 (by decide)
  rw [sig_rules] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have := rewrite_root rfl hrw; simp at this; done)
  have := rewrite_and hrw
  simp only [List.cons.injEq, and_true] at this
  exact this

theorem app_encSucc_true {m k : Bytes} (h : encSucc(m, k) = node "true" []) :
    ∃ x, m = node "senc" [x, k] := by
  rcases app_cases "encSucc" [m, k] rfl with h' | ⟨r, hr, hrw⟩
  · rw [h'] at h; exact absurd (node_inj h).1 (by decide)
  rw [sig_rules] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have := rewrite_root rfl hrw; simp at this; done)
  obtain ⟨x, k', he⟩ := rewrite_encSucc hrw
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨x, rfl⟩

theorem app_isPair_true {d : Bytes} (h : isPair(d) = node "true" []) :
    ∃ x y, d = node "pair" [x, y] := by
  rcases app_cases "isPair" [d] rfl with h' | ⟨r, hr, hrw⟩
  · rw [h'] at h; exact absurd (node_inj h).1 (by decide)
  rw [sig_rules] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have := rewrite_root rfl hrw; simp at this; done)
  obtain ⟨x, y, he⟩ := rewrite_isPair hrw
  simp only [List.cons.injEq, and_true] at he
  exact ⟨x, y, he⟩

theorem app_sdec (m k : Bytes) : sdec(node "senc" [m, k], k) = m := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup,
    Semantics.Signature.dhSyms]

theorem app_fst (x y : Bytes) : fst(node "pair" [x, y]) = x := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup,
    Semantics.Signature.dhSyms]

theorem app_snd' (x y : Bytes) : snd(node "pair" [x, y]) = y := by
  unfold Tamarin.app
  simp [sig_rules, Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, instEquationTerm, List.lookup,
    Semantics.Signature.dhSyms]

/-- A responder step whose checks hold received `senc(<s, p>, key)`. -/
theorem resp_shape {msg key : Bytes}
    (h : and(encSucc(msg, key), isPair(sdec(msg, key))) =
      true()) :
    ∃ s p, msg = node "senc" [node "pair" [s, p], key] ∧ fst(sdec(msg, key)) = s ∧
      snd(sdec(msg, key)) = p := by
  rw [htrue] at h
  obtain ⟨h1, h2⟩ := app_and_true h
  obtain ⟨x, rfl⟩ := app_encSucc_true h1
  rw [app_sdec] at h2 ⊢
  obtain ⟨s, p, rfl⟩ := app_isPair_true h2
  exact ⟨s, p, rfl, app_fst s p, app_snd' s p⟩

/-! ## The rules keep the invariant -/

theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A key whose label is corrupt is publishable. -/
theorem key_pub {k : Bytes} {tr : ProofTrace} (hk : keyOk k tr) (hc : (keyLabel k).IsCorrupt tr.erase) :
    k.Publishable tr :=
  ⟨hk.1, by rw [hk.2.1]; intro trL hL _; exact (keyLabel k).isCorrupt_mono _ _ hL hc⟩

theorem setup_ok : RuleInvU Setup_Key (fun _ _ => (fun v => keyLabel v, fun v => keyUsage v)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, Setup_Key, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Setup_Key]⟩⟩
  intro c hc
  simp only [Setup_Key, List.mem_singleton] at hc
  subst hc
  exact lift3 hle (hfr 0 (by decide))⟩

theorem reveal_ok : RuleInvF Reveal_Key (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Key σ.k))) (by simp [Reveal_Key])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOk σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, Reveal_Key, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [Reveal_Key], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro o ho
  simp only [Reveal_Key, List.mem_singleton] at ho
  subst ho
  refine key_pub (lift3 hle hk) ?_
  simp only [keyLabel, Label.isCorrupt_join]
  exact .inl ⟨j, hj _ (by simp [Reveal_Key])⟩⟩

theorem init_ok : RuleInvF Initiator
    (fun σ i => (if i = 0 then fun _ => keyLabel σ.k else fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Key σ.k))) (by simp [Initiator])
  simp only [Prem.fact, stateInv_user] at hk
  have hk : keyOk σ.k tr := hk
  refine ⟨by simp [eventInv_mkInstance, Initiator, ActInv.inv], fun tr' hle _ _ => ⟨by simp [Initiator], ?_⟩⟩
  have hk' := lift3 hle hk
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have hl0 : fr[0].label tr' = keyLabel σ.k := h0.2.1
  have hl1 : fr[1].label tr' = Label.pub := h1.2.1
  have hpub : fr[1].Publishable tr' := pub_label h1.1 hl1
  have hm : ⟪fr[0], fr[1]⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h0.1, h1.1⟩)
  intro o ho
  simp only [Initiator, List.mem_singleton] at ho
  subst ho
  (try dsimp only [Initiator.msg, Initiator.pub, Initiator.sec]; rw [hsenc])
  refine senc_publishable hm hk'.1 ?_
  rcases hk'.2.2 with hu | hu
  · refine .inl ⟨?_, ?_⟩
    · refine tuple_canFlow sig_known rfl (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have hf0 : (fr[0].label tr').CanFlow (σ.k.label tr') tr'.erase := by
        rw [hl0, hk'.2.1]; exact Label.canFlow_refl _ _
      exact ⟨hf0, publishable_canFlow hpub _⟩
    · rw [hu]
      intro k hk2
      obtain rfl := keyUsage_inj hk2
      exact ⟨fr[0], fr[1], rfl, Bytes.wellFormed_of_invariant _ _ h0.1, hl0,
        Bytes.wellFormed_of_invariant _ _ h1.1, hl1⟩
  · -- the key is publishable, and so is `~sec`
    have hkp : σ.k.Publishable tr' := ⟨hk'.1, hu⟩
    have hsp : fr[0].Publishable tr' := ⟨h0.1, by
      rw [h0.2.1]; show (keyLabel σ.k).CanFlow Label.pub tr'.erase; rw [← hk'.2.1]; exact hu⟩
    refine .inr ⟨tuple_pub (by simp) ?_, hkp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hsp, hpub⟩⟩

theorem resp_ok : RuleInvF Responder (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have hk := hprems (Prem.persistent (LFact.user (Fact.Key σ.key))) (by simp [Responder])
  have hmsg := hprems (Prem.linear (LFact.In σ.msg)) (by simp [Responder])
  simp only [Prem.fact, stateInv_user] at hk
  simp only [Prem.fact, stateInv_In] at hmsg
  have hk : keyOk σ.key tr := hk
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [Responder], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Responder, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals try trivial
    intro hT
    obtain ⟨s, p, hm, hfst, -⟩ := resp_shape (hT and(encSucc(σ.msg, σ.key),
      isPair(sdec(σ.msg, σ.key))) (by simp [Responder]))
    (try dsimp only [Responder.body, Responder.pub, Responder.sec]; rw [hfst])
    rw [hm] at hmsg
    obtain ⟨hxi, hok | ⟨-, hkp⟩⟩ := senc_inv hmsg
    · rcases hk.2.2 with hu | hu
      · obtain ⟨s', p', he, -, hl, -⟩ := hok.2 σ.key hu
        rw [hpair] at he
        have he' := (node_inj he).2
        simp only [List.cons.injEq, and_true] at he'
        obtain ⟨rfl, rfl⟩ := he'
        exact .inr ⟨((node_Invariant _ _ _).1 hxi).1 s (by simp), hl⟩
      · left; have := corrupt_of_canFlow hu; rwa [hk.2.1] at this
    · left; have := corrupt_of_canFlow hkp.2; rwa [hk.2.1] at this
  · obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    intro o ho
    simp only [Responder, List.mem_singleton] at ho
    subst ho
    have hk' := lift3 hle hk
    have hmsg' := Bytes.Publishable.mono_fast _ _ _ hle hmsg
    -- with a publishable key, the output is publishable
    have hkey : σ.key.Publishable tr' → snd(sdec(σ.msg, σ.key)).Publishable tr' :=
      fun hkp => app_publishable sig_known "snd" _ (by
        simp only [List.mem_singleton, forall_eq]
        exact app_publishable sig_known "sdec" _ (by simp [hmsg', hkp]))
    by_cases hT : and(encSucc(σ.msg, σ.key), isPair(sdec(σ.msg, σ.key))) =
        true()
    · obtain ⟨s, p, hm, -, hsnd⟩ := resp_shape hT
      rw [hm] at hmsg'
      obtain ⟨hxi, hok | ⟨-, hkp⟩⟩ := senc_inv hmsg'
      · rcases hk'.2.2 with hu | hu
        · obtain ⟨s', p', he, -, -, -, hpl⟩ := hok.2 σ.key hu
          rw [hpair] at he
          have he' := (node_inj he).2
          simp only [List.cons.injEq, and_true] at he'
          obtain ⟨rfl, rfl⟩ := he'
          (try dsimp only [Responder.body, Responder.pub, Responder.sec]; rw [hsnd])
          exact pub_label (((node_Invariant _ _ _).1 hxi).1 p (by simp)) hpl
        · exact hkey ⟨hk'.1, hu⟩
      · exact hkey hkp
    · -- the check failed: the key is publishable from now on
      refine hkey (key_pub hk' ?_)
      simp only [keyLabel, Label.isCorrupt_join]
      exact .inr ⟨_, _, hj _ (by simp [Responder]), hT⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, reveal_ok.toU⟩
  · exact ⟨_, init_ok.toU⟩
  · exact ⟨_, resp_ok.toU⟩

/-! ## The lemma -/

/-- **`Responder_secrecy`**, proven with Bob DyLean's methodology: the responder's `sec` has the
    key's label (its checks hold by the restriction), so `K(sec)` makes the key's label corrupt:
    `Rev(key)` was logged, or a check failed, which the restriction excludes. -/
theorem Responder_secrecy_proof : Responder_secrecy := by
  intro tr h _ hres sec key i j ⟨hi, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  have hbadF : ¬ badLabel.IsCorrupt trP.erase := fun ⟨i', x, hx, hne⟩ => hne (hres.1 x i' hx)
  obtain ⟨ri, hri, -, hS⟩ := act_inv hinv hi
  rcases hS (fun x hm => hres.1 x i ⟨ri, hri, hm⟩) with hc | ⟨hsi, hsl⟩
  · simp only [keyLabel, Label.isCorrupt_join] at hc
    rcases hc with ⟨r, hr⟩ | hb
    · rw [Trace.erase_prefix] at hr; exact ⟨r, (actionAt_prefix hr).2⟩
    · exact (hbadF (badLabel.isCorrupt_mono _ _ (prefix_erase_le trP i) hb)).elim
  · obtain ⟨hsj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hsj),
      ← label_trP (Bytes.wellFormed_of_invariant _ _ hsi), hsl] at hcj
    simp only [keyLabel, Label.isCorrupt_join] at hcj
    rcases hcj with ⟨r, hr⟩ | hb
    · exact ⟨r, hr⟩
    · exact (hbadF hb).elim

end Pattern_matching_and_Destructors
