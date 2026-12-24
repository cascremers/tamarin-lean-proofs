/-
  Design document §16 (D70): the lemmas `correct_dolevyao`, `force_nonce_ordering` and
  `matching_detects_prior_misuse` of
  `examples/csf17/iso-iec9798-modified.spthy`, proven with Bob DyLean's methodology, without
  hypotheses (as for `commitment-protocol`, `Csf17CommitmentDYProofs`).

  An agent key `k` has the label that is corrupt once `Compromise(pk(k))` is logged; tokens,
  nonces and identifiers are public. The signature predicate says that a signed message
  `<'2', pkB, pkA, nr, ni, proof, newcommit, nccsig>` is the responder's: `proof = pk(tok)`,
  `nccsig = sign(<ni, ic, nr, newcommit>, tok)`, and `Session('R', <pkA, pkB>, <ni, ic, nr, pk(tok),
  newcommit>)` was logged. The checks `Eq(verify(…), true)` are restrictions, so the action invariant
  of `Session('I', …)` is conditional on them.

  For `force_nonce_ordering`, as for `counter-protocol` (`CounterProtocolDYProofs`): a nonce `x` of
  `Gen(x)` has the label that is corrupt once `Gen(x)` is logged, so the first nonce of a session (and
  the responder's nonce of an initiator's session), publishable when the session is logged, was
  generated before. (`R` logs `Gen(~nr)` and `Session('R', …, <ni, …>)` with the received `ni`.)
  For `matching_detects_prior_misuse`, the premise is impossible: a responder's session holds the
  fresh `~nr` of its step, which an initiator's session logged earlier could not hold.

  (This proof uses its own copy of the theory. `Distribution/examples/csf17/iso_iec9798_modified/Csf17Iso9798Proofs.lean`
  proves other lemmas of the same theory, with the same generated proof setup.)
-/
import Distribution.examples.csf17.iso_iec9798_modified.DyLeanTheory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace ISO_IEC9798_3_3_Modified

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- A violated check `Eq(x, y)` was logged (excluded by the restriction `Eq_testing`). -/
def badEq (tr : ExecTrace) : Prop := ∃ x y j, ActionAt tr j (LAction.user (Action.Eq x y)) ∧ x ≠ y

theorem badEq_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : badEq tr1) : badEq tr2 :=
  let ⟨x, y, j, hj, hne⟩ := h; ⟨x, y, j, actionAt_later hle hj, hne⟩

/-- The responder sent `<'2', pkB, pkA, nr, ni, proof, newcommit, nccsig>`: `newcommit` signs
    `<'commit', pkB, pkA, ni>`, and the commitment `ic` it answered is signed with its token
    (unless a check `Eq` failed). -/
def respSigned (m : Bytes) (tr : ExecTrace) : Prop :=
  ∀ pkB pkA nr ni proof newcommit nccsig,
    m = ⟪pub "2", pkB, pkA, nr, ni, proof, newcommit, nccsig⟫ →
    ∃ ic tok t j, proof = pk(tok) ∧ nccsig = sign(⟪ni, ic, nr, newcommit⟫, tok) ∧
      newcommit = sign(⟪pub "commit", pkB, pkA, ni⟫, t) ∧
      ((∃ c, ic = sign(c, tok)) ∨ badEq tr) ∧
      ActionAt tr j (LAction.user (Action.Session (pub "R") ⟪pkA, pkB⟫
        ⟪ni, ic, nr, pk(tok), newcommit⟫))

theorem respSigned_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : respSigned m tr1) :
    respSigned m tr2 := by
  intro pkB pkA nr ni proof newcommit nccsig hm
  obtain ⟨ic, tok, t, j, h1, h2, h3, h4, hj⟩ := h pkB pkA nr ni proof newcommit nccsig hm
  exact ⟨ic, tok, t, j, h1, h2, h3, h4.imp id (badEq_later hle), actionAt_later hle hj⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ m tr := respSigned m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h
    exact respSigned_later (Trace.erase.mono tr1 tr2 hle) h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of an agent key `x`: corrupt once `Compromise(pk(x))` is logged. -/
def compLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Compromise pk(x)))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- The label of a nonce `x`: corrupt once `Gen(x)` is logged. -/
def genLabel (x : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Gen x))
  isCorrupt_mono _ _ hle := fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩

/-- The initiator's stored commitment signs its stored message, unless `B`'s key was compromised
    or a check `Eq` failed. -/
def commitOk (pkB commitmsg commit : Bytes) (tr : ExecTrace) : Prop :=
  (∃ t, commit = sign(commitmsg, t)) ∨
    (∃ j, ActionAt tr j (LAction.user (Action.Compromise pkB))) ∨ badEq tr

theorem commitOk_later {pkB commitmsg commit : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2)
    (h : commitOk pkB commitmsg commit tr1) : commitOk pkB commitmsg commit tr2 :=
  h.imp id (Or.imp (fun ⟨j, hj⟩ => ⟨j, actionAt_later hle hj⟩) (badEq_later hle))

/-- An agent key. -/
def agentKey (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = compLabel k ∧ k.HasUsage Usage.nothing tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .F_AgentKey k => agentKey k tr
    | .F_TokenState _ _ tok => tok.Publishable tr
    | .St_I _ ltkA pkB x commitmsg commit => agentKey ltkA tr ∧
        (∃ kB, pkB = pk(kB) ∧ agentKey kB tr) ∧
        (∀ ni, x = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧
        commitmsg.Publishable tr ∧ commit.Publishable tr ∧ commitOk pkB commitmsg commit tr.erase
    | .St_R _ ltkB pkA commit token => agentKey ltkB tr ∧ pkA.Publishable tr ∧ commit.Publishable tr ∧
        token.Publishable tr ∧ ∃ c, commit = sign(c, token)
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact lift3 hle h
      | exact Bytes.Publishable.mono_fast _ _ _ hle h
      | (obtain ⟨h1, ⟨kB, hkB, h2⟩, h3, h4, h5, h6⟩ := h
         exact ⟨lift3 hle h1, ⟨kB, hkB, lift3 hle h2⟩, fun ni hx => Bytes.Publishable.mono_fast _ _ _ hle (h3 ni hx),
           Bytes.Publishable.mono_fast _ _ _ hle h4, Bytes.Publishable.mono_fast _ _ _ hle h5,
           commitOk_later (Trace.erase.mono _ _ hle) h6⟩)
      | (obtain ⟨h1, h2, h3, h4, h5⟩ := h
         exact ⟨lift3 hle h1, Bytes.Publishable.mono_fast _ _ _ hle h2, Bytes.Publishable.mono_fast _ _ _ hle h3,
           Bytes.Publishable.mono_fast _ _ _ hle h4, h5⟩)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Gen x => x = freshAt (tr.length - 1) ∧ 1 ≤ tr.length ∧ x.Invariant tr ∧ x.label tr = genLabel x
    | .Session r k d => (∀ ni data, d = ⟪ni, data⟫ → ni.Publishable tr) ∧
        (r = pub "I" → ∀ ni c nr data, d = ⟪ni, c, nr, data⟫ → nr.Publishable tr) ∧
        (r = pub "R" → ∃ a b c e, d = ⟪a, b, freshAt (tr.length - 1), c, e⟫) ∧
        (r = pub "I" → (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
          (∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "R") k d))) ∨
          ∃ key j, ActionAt tr.erase j (LAction.user (Action.Compromise key)))
    | .Detect pks => (∀ x y, LAction.user (Action.Eq x y) ∈ acts → x = y) →
        (∀ x y, LAction.user (Action.InEq x y) ∈ acts → x ≠ y) →
        ∀ ki kr, pks = ⟪ki, kr⟫ →
          (∃ j, ActionAt tr.erase j (LAction.user (Action.Compromise kr))) ∨ badEq tr.erase
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsign (m k : Bytes) : sign(m, k) = node "sign" [m, k] := app_free sig_known rfl (by decide)
theorem htrue : true() = node "true" [] := app_free sig_known rfl (by decide)

theorem sig_verify_mem :
    (⟨.app "verify" [.app "sign" [.var 0, .var 1], .var 0, .app "pk" [.var 1]], .app "true" []⟩ : Semantics.RRule) ∈
      sig.rules :=
  List.mem_append_left _ (List.mem_append_right _ verifyRule_mem_signing)

/-- `verify(sign(m, k), m, pk(k)) = true`. -/
theorem verify_sign (m k : Bytes) :
    verify(sign(m, k), m, pk(k)) = true() := by
  rw [hsign, hpk, htrue]
  exact app_verify_sign sig_known rfl sig_verify_mem m k

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [hpk, hpk] at h; simpa using (node_inj h).2

theorem sign_inj {a b c d : Bytes} (h : sign(a, b) = sign(c, d)) : a = c ∧ b = d := by
  rw [hsign, hsign] at h; simpa using (node_inj h).2

theorem pub_ne_pair {s : String} {a b : Bytes} (h : pub s = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

/-- A nonce after its `Gen` is publishable. -/
theorem gen_pub {x : Bytes} {tr : ProofTrace} {j : Nat} (hi : x.Invariant tr) (hl : x.label tr = genLabel x)
    (hj : ActionAt tr.erase j (LAction.user (Action.Gen x))) : x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun trL hL _ => ⟨j, actionAt_later hL hj⟩⟩

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

theorem pk_pub {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr) : pk(x).Publishable tr := by
  rw [hpk]; exact pk_publishable h

/-- A signature under a publishable key is publishable. -/
theorem sign_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Publishable tr) :
    sign(m, k).Publishable tr := by
  rw [hsign]; exact sign_publishable hm.1 hk.1 (.inr hk)

/-- `verify(s, m, p) = true`: `s = sign(m, k)` and `p = pk(k)`. -/
theorem verify_true {s m p : Bytes} (h : verify(s, m, p) = true()) :
    ∃ k, s = sign(m, k) ∧ p = pk(k) := by
  rw [htrue] at h
  rcases app_verify sig_known rfl s m p with ⟨k, hs, hp, -⟩ | hv
  · exact ⟨k, by rw [hsign]; exact hs, by rw [hpk]; exact hp⟩
  · rw [hv] at h
    exact absurd (node_inj h).1 (by decide)

/-! ## The rules keep the invariant -/

theorem register_ok : RuleInvF RegisterKey (fun _ _ => (fun x => compLabel x, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    refine ⟨by simp [eventInv_mkInstance, RegisterKey, ActInv.inv], fun tr' hle _ _ => ?_⟩
    have h0 := lift3 hle (hfr 0 (by decide))
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [RegisterKey, List.mem_singleton] at hc
      subst hc
      exact h0
    · intro o ho
      simp only [RegisterKey, List.mem_singleton] at ho
      subst ho
      exact pk_pub h0.1⟩

theorem compromise_ok : RuleInvF CompromiseKey (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have hk := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltk))) (by simp [CompromiseKey])
    simp only [Prem.fact, stateInv_user] at hk
    have hk : agentKey σ.ltk tr := hk
    refine ⟨by simp [eventInv_mkInstance, CompromiseKey, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [CompromiseKey], ?_⟩⟩
    obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    have hk' := lift3 hle hk
    intro o ho
    simp only [CompromiseKey, List.mem_singleton] at ho
    subst ho
    refine ⟨hk'.1, ?_⟩
    rw [hk'.2.1]
    exact fun trL hL _ => ⟨j, actionAt_later hL (hj _ (by simp [CompromiseKey]))⟩⟩

theorem stateCompromise_ok : RuleInvF State_Compromise (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h := hprems (Prem.persistent (LFact.user (Fact.F_TokenState σ.pkA σ.pkB σ.curtok))) (by simp [State_Compromise])
    simp only [Prem.fact, stateInv_user] at h
    have h : σ.curtok.Publishable tr := h
    refine ⟨by simp [eventInv_mkInstance, State_Compromise, ActInv.inv], fun tr' hle _ _ => ⟨by simp [State_Compromise], ?_⟩⟩
    intro o ho
    simp only [State_Compromise, List.mem_singleton] at ho
    subst ho
    exact Bytes.Publishable.mono_fast _ _ _ hle h⟩

theorem uninit_pub {tr : ProofTrace} : sign(pub "uninitialized", pub "notoken").Publishable tr :=
  sign_pub (pub_publishable _ _) (pub_publishable _ _)

theorem bindInit_ok : RuleInvF BindState_Init (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have ha := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkA))) (by simp [BindState_Init])
    have hb := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkB))) (by simp [BindState_Init])
    simp only [Prem.fact, stateInv_user] at ha hb
    have ha : agentKey σ.ltkA tr := ha
    have hb : agentKey σ.ltkB tr := hb
    refine ⟨by simp [eventInv_mkInstance, BindState_Init, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BindState_Init]⟩⟩
    intro c hc
    simp only [BindState_Init, List.mem_singleton] at hc
    subst hc
    exact ⟨lift3 hle ha, ⟨σ.ltkB, rfl, lift3 hle hb⟩, fun ni hx => (pub_ne_pair hx).elim, pub_publishable _ _, uninit_pub,
      .inl ⟨_, rfl⟩⟩⟩

theorem bindResp_ok : RuleInvF BindState_Resp (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have ha := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkA))) (by simp [BindState_Resp])
    have hb := hprems (Prem.persistent (LFact.user (Fact.F_AgentKey σ.ltkB))) (by simp [BindState_Resp])
    simp only [Prem.fact, stateInv_user] at ha hb
    have ha : agentKey σ.ltkA tr := ha
    have hb : agentKey σ.ltkB tr := hb
    refine ⟨by simp [eventInv_mkInstance, BindState_Resp, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [BindState_Resp]⟩⟩
    intro c hc
    simp only [BindState_Resp, List.mem_singleton] at hc
    subst hc
    exact ⟨lift3 hle hb, pk_pub (lift3 hle ha).1, uninit_pub, pub_publishable _ _, ⟨_, rfl⟩⟩⟩

theorem i1_ok : RuleInvF I_1 (fun _ _ => (fun x => genLabel x, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkA σ.pkB (pub "m1") σ.commitmsg σ.commit))) (by simp [I_1])
  simp only [Prem.fact, stateInv_user] at h
  have h : agentKey σ.ltkA tr ∧ (∃ kB, σ.pkB = pk(kB) ∧ agentKey kB tr) ∧
      (∀ ni, pub "m1" = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧
      σ.commitmsg.Publishable tr ∧ σ.commit.Publishable tr ∧ commitOk σ.pkB σ.commitmsg σ.commit tr.erase := h
  obtain ⟨hA, ⟨kB, hkB, hB⟩, -, hcm, hc, hok⟩ := h
  have hf0 := hfr 0 (by decide)
  have hx0 : fr[0] = freshAt (tr.length - 1) := (hfresh 0 (by decide)).2
  have hlen : tr.length - 1 < tr.length := freshAt_wellFormed (hx0 ▸ Bytes.wellFormed_of_invariant _ _ hf0.1)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals try trivial
    exact ⟨hx0, by omega, hf0.1, hf0.2.1⟩
  have h0 := lift3 hle hf0
  have hni : (fr[0]).Publishable tr' := gen_pub h0.1 h0.2.1 (actionAt_of_loggedAt hlog (by simp [I_1] <;> rfl))
  have hA' := lift3 hle hA
  have hpkB : σ.pkB.Publishable tr' := by rw [hkB]; exact pk_pub (lift3 hle hB).1
  have hm1 : ⟪pub "1", pk(σ.ltkA), σ.pkB, fr[0], σ.commit⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hA'.1, hpkB, hni, Bytes.Publishable.mono_fast _ _ _ hle hc⟩
  refine ⟨?_, ?_⟩
  · intro c hc'
    simp only [I_1, List.mem_singleton] at hc'
    subst hc'
    refine ⟨hA', ⟨kB, hkB, lift3 hle hB⟩, fun ni hx => ?_, Bytes.Publishable.mono_fast _ _ _ hle hcm,
      Bytes.Publishable.mono_fast _ _ _ hle hc, commitOk_later (Trace.erase.mono _ _ hle) hok⟩
    have := tuple_inj sig_known rfl (by simp) hx
    simp only [List.cons.injEq, and_true, true_and] at this
    rw [← this]
    exact hni
  · intro o ho
    simp only [I_1, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm1, ?_⟩
    rw [hsign]
    refine sign_publishable hm1.1 hA'.1 (.inl fun pkB pkA nr ni proof newcommit nccsig hm => ?_)
    exact absurd (tuple_head hm) (pub_ne (by decide))⟩

theorem r_ok : RuleInvF R (fun _ i => (fun x => if i = 1 then genLabel x else Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_R σ.id σ.ltkB σ.pkA σ.commit σ.token))) (by simp [R])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "1", σ.pkA, pk(σ.ltkB), σ.ni,
    σ.icommit⟫, σ.sig⟫)) (by simp [R])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkB tr ∧ σ.pkA.Publishable tr ∧ σ.commit.Publishable tr ∧ σ.token.Publishable tr ∧
    ∃ c, σ.commit = sign(c, σ.token) := h1
  obtain ⟨hB, hpA, -, htok, c0, hc0⟩ := h1
  have hm1 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "1", σ.pkA, pk(σ.ltkB), σ.ni, σ.icommit⟫ (by simp)
  have hni := tuple_args_publishable sig_known rfl hm1 (by simp) σ.ni (by simp)
  have hic := tuple_args_publishable sig_known rfl hm1 (by simp) σ.icommit (by simp)
  have hf1 := hfr 1 (by decide)
  have hl1 : fr[1].label tr = genLabel fr[1] := hf1.2.1
  have hx1 : fr[1] = freshAt (tr.length - 1) := by
    have := (hfresh 1 (by decide)).2
    have hl := freshAt_wellFormed (this ▸ Bytes.wellFormed_of_invariant _ _ hf1.1)
    have hn : R.nFresh = 2 := rfl
    rw [this]
    congr 1
    omega
  have hlen : tr.length - 1 < tr.length := freshAt_wellFormed (hx1 ▸ Bytes.wellFormed_of_invariant _ _ hf1.1)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · exact ⟨hx1, by omega, hf1.1, hl1⟩
    · exact ⟨fun ni data hx => by rw [← tuple_head hx]; exact hni, fun hr => absurd hr (pub_ne (by decide)),
        fun _ => ⟨σ.ni, σ.icommit, pk(σ.token),
          sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0]), by rw [← hx1] <;> rfl⟩,
        fun hr => absurd hr (pub_ne (by decide))⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1' := lift3 hle hf1
  have htk : (fr[0]).Publishable tr' := pub_label h0.1 h0.2.1
  have hnr : (fr[1]).Publishable tr' := gen_pub h1'.1 (h1'.2.1.trans (by rfl)) (actionAt_of_loggedAt hlog (by simp [R] <;> rfl))
  have hB' := lift3 hle hB
  have hpA' := Bytes.Publishable.mono_fast _ _ _ hle hpA
  have hni' := Bytes.Publishable.mono_fast _ _ _ hle hni
  have hic' := Bytes.Publishable.mono_fast _ _ _ hle hic
  have htok' := Bytes.Publishable.mono_fast _ _ _ hle htok
  have hnc : sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0]).Publishable tr' := by
    refine sign_pub (tuple_pub (by simp) ?_) htk
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hB'.1, hpA', hni'⟩
  have hncc : sign(⟪σ.ni, σ.icommit, fr[1],
      sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0])⟫, σ.token).Publishable tr' := by
    refine sign_pub (tuple_pub (by simp) ?_) htok'
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hni', hic', hnr, hnc⟩
  have hm2 : ⟪pub "2", pk(σ.ltkB), σ.pkA, fr[1], σ.ni, pk(σ.token),
      sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0]),
      sign(⟪σ.ni, σ.icommit, fr[1],
        sign(⟪pub "commit", pk(σ.ltkB), σ.pkA, σ.ni⟫, fr[0])⟫, σ.token)⟫.Publishable tr' := by
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pk_pub hB'.1, hpA', hnr, hni', pk_pub htok'.1, hnc, hncc⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hB', hpA', hnc, htk, _, rfl⟩
    · exact htk
  · intro o ho
    simp only [R, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hm2, ?_⟩
    rw [hsign]
    refine sign_publishable hm2.1 hB'.1 (.inl fun pkB pkA nr ni proof newcommit nccsig hm => ?_)
    have := tuple_inj sig_known rfl (by simp) hm
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
    have hj : ∀ a ∈ R.actions σ fr, ActionAt tr'.erase tr.length (LAction.user a) :=
      fun a ha => actionAt_of_loggedAt hlog ha
    refine ⟨σ.icommit, σ.token, fr[0], tr.length, rfl, rfl, rfl, ?_, actionAt_of_loggedAt hlog (by simp [R] <;> rfl)⟩
    by_cases he : σ.icommit = σ.commit
    · exact .inl ⟨c0, he.trans hc0⟩
    · exact .inr ⟨_, _, tr.length, hj (Action.Eq σ.icommit σ.commit) (by simp [R]), he⟩⟩

/-- The responder's `m2`, accepted by the initiator: unless `B`'s key was compromised, `newcommit`
    signs `<'commit', pkB, pkA, ni>`, the initiator's commitment is signed with the token behind
    `proof` (unless a check `Eq` failed), and the responder logged the same session. -/
theorem m2_inv {tr : ProofTrace} {ltkA kB pkB nr proof newcommit nccsig sg ni commit : Bytes}
    (hkB : pkB = pk(kB)) (hB : agentKey kB tr) (hsg : sg.Publishable tr)
    (e1 : verify(sg, ⟪pub "2", pkB, pk(ltkA), nr, ni, proof, newcommit, nccsig⟫, pkB) =
      true())
    (e3 : verify(nccsig, ⟪ni, commit, nr, newcommit⟫, proof) = true()) :
    ((∃ t, newcommit = sign(⟪pub "commit", pkB, pk(ltkA), ni⟫, t)) ∧
      ((∃ c tok, proof = pk(tok) ∧ commit = sign(c, tok)) ∨ badEq tr.erase) ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "R") ⟪pk(ltkA), pkB⟫
        ⟪ni, commit, nr, proof, newcommit⟫))) ∨
    ∃ j, ActionAt tr.erase j (LAction.user (Action.Compromise pkB)) := by
  obtain ⟨k, hs, hp⟩ := verify_true e1
  rw [hkB] at hp
  obtain rfl := pk_inj hp
  rw [hs, hsign] at hsg
  rcases sign_inv hsg with hsp | hkp
  · obtain ⟨ic, tok, t, j, hpr, hnc, hnew, hic, hj⟩ := hsp pkB _ nr ni proof newcommit nccsig rfl
    obtain ⟨k2, hs2, hp2⟩ := verify_true e3
    rw [hpr] at hp2
    obtain rfl := pk_inj hp2
    rw [hnc] at hs2
    obtain ⟨h12, -⟩ := sign_inj hs2
    have := tuple_inj sig_known rfl (by simp) h12
    simp only [List.cons.injEq, and_true, true_and] at this
    obtain ⟨rfl, -⟩ := this
    left
    refine ⟨⟨t, hnew⟩, hic.imp (fun ⟨c, hc⟩ => ⟨c, _, hpr, hc⟩) id, ?_⟩
    rw [hpr]
    exact ⟨j, hj⟩
  · right
    have hc := corrupt_of_canFlow hkp.2
    rw [hB.2.1] at hc
    obtain ⟨j, hj⟩ := hc
    rw [hkB]
    exact ⟨j, hj⟩

/-- The initiator's session: unless a key was compromised, the responder logged the same session. -/
theorem session_I {tr : ProofTrace} {ltkA kB pkB nr proof newcommit nccsig sg ni commit : Bytes}
    (hkB : pkB = pk(kB)) (hB : agentKey kB tr) (hsg : sg.Publishable tr)
    (e1 : verify(sg, ⟪pub "2", pkB, pk(ltkA), nr, ni, proof, newcommit, nccsig⟫, pkB) =
      true())
    (e3 : verify(nccsig, ⟪ni, commit, nr, newcommit⟫, proof) = true()) :
    (∃ j, ActionAt tr.erase j (LAction.user (Action.Session (pub "R") ⟪pk(ltkA), pkB⟫
      ⟪ni, commit, nr, proof, newcommit⟫))) ∨
    ∃ key j, ActionAt tr.erase j (LAction.user (Action.Compromise key)) :=
  (m2_inv hkB hB hsg e1 e3).imp (fun ⟨_, _, h⟩ => h) (fun ⟨j, hj⟩ => ⟨_, j, hj⟩)

theorem icomplete_ok : RuleInvF I_2_complete (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkA σ.pkB ⟪pub "m2", σ.ni⟫ σ.commitmsg
    σ.commit))) (by simp [I_2_complete])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni,
    σ.proof, σ.newcommit, σ.nccsig⟫, σ.sig⟫)) (by simp [I_2_complete])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkA tr ∧ (∃ kB, σ.pkB = pk(kB) ∧ agentKey kB tr) ∧
      (∀ ni, ⟪pub "m2", σ.ni⟫ = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧
      σ.commitmsg.Publishable tr ∧ σ.commit.Publishable tr ∧ commitOk σ.pkB σ.commitmsg σ.commit tr.erase := h1
  obtain ⟨hA, ⟨kB, hkB, hB⟩, hn, -, -, -⟩ := h1
  have hni := hn σ.ni rfl
  have hm2 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof, σ.newcommit, σ.nccsig⟫ (by simp)
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
  have hnew := tuple_args_publishable sig_known rfl hm2 (by simp) σ.newcommit (by simp)
  have hnr := tuple_args_publishable sig_known rfl hm2 (by simp) σ.nr (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [I_2_complete]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_2_complete, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun ni data hx => by rw [← tuple_head hx]; exact hni,
      fun _ ni c nr data hx => by rw [← tuple_third (by simp) (by simp) hx]; exact hnr,
      fun hr => absurd hr (pub_ne (by decide)), ?_⟩
    intro _ heq
    exact session_I hkB hB hsg
      (heq verify(σ.sig, ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof,
        σ.newcommit, σ.nccsig⟫, σ.pkB) true() (by simp [I_2_complete]))
      (heq verify(σ.nccsig, ⟪σ.ni, σ.commit, σ.nr, σ.newcommit⟫, σ.proof) true()
        (by simp [I_2_complete]))
  intro c hc
  simp only [I_2_complete, List.mem_singleton] at hc
  subst hc
  have hpkB : σ.pkB.Publishable tr' := by rw [hkB]; exact pk_pub (lift3 hle hB).1
  refine ⟨lift3 hle hA, ⟨kB, hkB, lift3 hle hB⟩, fun ni hx => ?_, ?_, Bytes.Publishable.mono_fast _ _ _ hle hnew, ?_⟩
  · exact (pub_ne_pair hx).elim
  · refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hpkB, pk_pub (lift3 hle hA).1, Bytes.Publishable.mono_fast _ _ _ hle hni⟩
  · obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    by_cases e1 : verify(σ.sig, ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof,
        σ.newcommit, σ.nccsig⟫, σ.pkB) = true()
    · by_cases e3 : verify(σ.nccsig, ⟪σ.ni, σ.commit, σ.nr, σ.newcommit⟫, σ.proof) =
          true()
      · rcases m2_inv hkB hB hsg e1 e3 with ⟨⟨t, ht⟩, -, -⟩ | ⟨j', hj'⟩
        · exact .inl ⟨t, ht⟩
        · exact .inr (.inl ⟨j', actionAt_later (Trace.erase.mono _ _ hle) hj'⟩)
      · exact .inr (.inr ⟨_, _, j, hj (Action.Eq verify(σ.nccsig, ⟪σ.ni, σ.commit, σ.nr,
          σ.newcommit⟫, σ.proof) true()) (by simp [I_2_complete]), e3⟩)
    · exact .inr (.inr ⟨_, _, j, hj (Action.Eq verify(σ.sig, ⟪pub "2", σ.pkB, pk(σ.ltkA),
        σ.nr, σ.ni, σ.proof, σ.newcommit, σ.nccsig⟫, σ.pkB) true()) (by simp [I_2_complete]), e1⟩)⟩

theorem idetect_ok : RuleInvF I_2_detect (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_I σ.id σ.ltkA σ.pkB ⟪pub "m2", σ.ni⟫ σ.commitmsg
    σ.commit))) (by simp [I_2_detect])
  have h2 := hprems (Prem.linear (LFact.In ⟪⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni,
    σ.proof, σ.newcommit, σ.nccsig⟫, σ.sig⟫)) (by simp [I_2_detect])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : agentKey σ.ltkA tr ∧ (∃ kB, σ.pkB = pk(kB) ∧ agentKey kB tr) ∧
      (∀ ni, ⟪pub "m2", σ.ni⟫ = ⟪pub "m2", ni⟫ → ni.Publishable tr) ∧
      σ.commitmsg.Publishable tr ∧ σ.commit.Publishable tr ∧ commitOk σ.pkB σ.commitmsg σ.commit tr.erase := h1
  obtain ⟨-, ⟨kB, hkB, hB⟩, hn, -, -, hok⟩ := h1
  have hni := hn σ.ni rfl
  have hsg := tuple_args_publishable sig_known rfl h2 (by simp) σ.sig (by simp)
  have hm2 := tuple_args_publishable sig_known rfl h2 (by simp)
    ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof, σ.newcommit, σ.nccsig⟫ (by simp)
  have hnr := tuple_args_publishable sig_known rfl hm2 (by simp) σ.nr (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [I_2_detect]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [I_2_detect, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨fun ni data hx => by rw [← tuple_head hx]; exact hni,
      fun _ ni c nr data hx => by rw [← tuple_third (by simp) (by simp) hx]; exact hnr,
      fun hr => absurd hr (pub_ne (by decide)), ?_⟩
    intro _ heq
    exact session_I hkB hB hsg
      (heq verify(σ.sig, ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof,
        σ.newcommit, σ.nccsig⟫, σ.pkB) true() (by simp [I_2_detect]))
      (heq verify(σ.nccsig, ⟪σ.ni, σ.commit, σ.nr, σ.newcommit⟫, σ.proof) true()
        (by simp [I_2_detect]))
    · intro heq hineq ki kr hpks
      have hkr : kr = σ.pkB := by
        have := tuple_inj sig_known rfl (by simp) hpks
        simp only [List.cons.injEq, and_true] at this
        exact this.2.symm
      rw [hkr]
      rcases m2_inv hkB hB hsg
          (heq verify(σ.sig, ⟪pub "2", σ.pkB, pk(σ.ltkA), σ.nr, σ.ni, σ.proof,
            σ.newcommit, σ.nccsig⟫, σ.pkB) true() (by simp [I_2_detect]))
          (heq verify(σ.nccsig, ⟪σ.ni, σ.commit, σ.nr, σ.newcommit⟫, σ.proof)
            true() (by simp [I_2_detect])) with ⟨-, hc, -⟩ | hcomp
      · rcases hc with ⟨c, tok, hpr, hct⟩ | hbad
        · rcases hok with ⟨t, ht⟩ | hcomp | hbad
          · exfalso
            rw [ht] at hct
            obtain ⟨rfl, rfl⟩ := sign_inj hct
            refine hineq verify(σ.commit, σ.commitmsg, σ.proof) true()
              (by simp [I_2_detect]) ?_
            rw [ht, hpr]
            exact verify_sign _ _
          · exact .inl hcomp
          · exact .inr hbad
        · exact .inr hbad
      · exact .inl hcomp
  intro c hc
  simp only [I_2_detect, List.mem_singleton] at hc
  subst hc
  trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, register_ok⟩
  · exact ⟨_, compromise_ok⟩
  · exact ⟨_, stateCompromise_ok⟩
  · exact ⟨_, bindInit_ok⟩
  · exact ⟨_, bindResp_ok⟩
  · exact ⟨_, i1_ok⟩
  · exact ⟨_, r_ok⟩
  · exact ⟨_, icomplete_ok⟩
  · exact ⟨_, idetect_ok⟩

/-! ## The lemmas -/

/-- **`detect_sound`**, proven with Bob DyLean's methodology: unless `B`'s key was compromised, the
    responder's `m2` proves that the initiator's commitment is signed with the token behind `proof`,
    and the initiator's commitment signs its stored message (`commitOk`), so the check
    `verify(commit, commitmsg, proof)` succeeds, contradicting the `InEq` of `I_2_detect`. -/
theorem detect_sound_proof : detect_sound := by
  intro tr h _ hres ki kr t1 hd
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hD⟩ := act_inv hinv hd
  rcases hD (fun x y hm => hres.1 x y t1 ⟨ri, hri, hm⟩) (fun x y hm => hres.2.1 x y t1 ⟨ri, hri, hm⟩) ki kr rfl with
    ⟨j, hj⟩ | ⟨x, y, j, hj, hne⟩
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hjt, hj⟩ := actionAt_prefix hj
    exact ⟨j, hjt, hj⟩
  · rw [Trace.erase_prefix] at hj
    exact absurd (hres.1 x y j (actionAt_prefix hj).2) hne

/-- **`correct_dolevyao`**, proven with Bob DyLean's methodology: without compromised keys, the
    responder's signature on `m2` is honest, so the responder logged the same session before. -/
theorem correct_dolevyao_proof : correct_dolevyao := by
  intro tr h _ hres pks data t1 ⟨hs, hnc⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, -, -, -, hI⟩ := act_inv hinv hs
  rcases hI rfl (fun x y hm => hres.1 x y t1 ⟨ri, hri, hm⟩) with ⟨j, hj⟩ | ⟨k, j, hj⟩
  · rw [Trace.erase_prefix] at hj
    obtain ⟨hjt, hj⟩ := actionAt_prefix hj
    exact ⟨j, hjt, hj⟩
  · rw [Trace.erase_prefix] at hj
    exact absurd ⟨k, j, (actionAt_prefix hj).2⟩ hnc

/-- A value publishable at `i` whose `Gen` is logged at `j`: `j < i`. Its label is corrupt at `i`,
    so `Gen` was logged before `i`, and a nonce has one `Gen` (its timestamp). -/
theorem gen_before {trP : ProofTrace} (hinv : trP.Invariant) {x : Bytes} {i j : Nat}
    (hp : x.Publishable (trP.prefix i)) (hg : ActionAt trP.erase j (LAction.user (Action.Gen x))) : j < i := by
  obtain ⟨rj, hrj, -, hxj, hlj, hij, hlabj⟩ := act_inv hinv hg
  have hc := corrupt_of_canFlow hp.2
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hp.1),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hij), hlabj] at hc
  obtain ⟨k, hk⟩ := hc
  rw [Trace.erase_prefix] at hk
  obtain ⟨hki, hk⟩ := actionAt_prefix hk
  obtain ⟨rk, hrk, -, hxk, hlk, -, -⟩ := act_inv hinv hk
  have hjl := Trace.lt_length_of_eventLoggedAt _ _ _ hrj
  have hkl := Trace.lt_length_of_eventLoggedAt _ _ _ hrk
  rw [Trace.length_erase] at hjl hkl
  rw [hxj] at hxk
  have hjk := freshAt_inj hxk
  simp only [Trace.length_prefix] at hjk hlj hlk
  have : min trP.length j = j := by omega
  have : min trP.length k = k := by omega
  omega

/-- **`force_nonce_ordering`**, proven with Bob DyLean's methodology: the first nonce of a session,
    and the responder's nonce of an initiator's session, are publishable when the session is logged,
    so their `Gen` came before (`gen_before`). -/
theorem force_nonce_ordering_proof : force_nonce_ordering := by
  intro tr h _ _
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  refine ⟨fun role keys ni data i j ⟨hs, hg⟩ => ?_, fun keys ni c nr data i j ⟨hs, hg⟩ => ?_⟩
  · obtain ⟨_, _, _, hd, -, -, -⟩ := act_inv hinv hs
    exact gen_before hinv (hd ni data rfl) hg
  · obtain ⟨_, _, _, -, hd, -, -⟩ := act_inv hinv hs
    exact gen_before hinv (hd rfl ni c nr data rfl) hg

/-- **`matching_detects_prior_misuse`**, proven with Bob DyLean's methodology: its premise is
    impossible. The responder's session at `t3` holds the fresh `~nr` of its step
    (`freshAt (t3 - 1)`); the initiator's session with the same data at `t2 < t3` holds it
    publishable at `t2`, so `t3 - 1 < t2`. -/
theorem matching_detects_prior_misuse_proof : matching_detects_prior_misuse := by
  intro tr h _ _ pks data data2 t1 t2 t3 ⟨_, h23, hI, hR, _, _⟩
  exfalso
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨_, _, _, -, hIinv, -, -⟩ := act_inv hinv hI
  obtain ⟨rR, hrR, _, -, -, hRinv, -⟩ := act_inv hinv hR
  obtain ⟨a, b, c, e, hd⟩ := hRinv rfl
  have hn := hIinv rfl a b (freshAt ((trP.prefix t3).length - 1)) ⟪c, e⟫ (by rw [hd]; simp [tuple])
  have hlt := freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ hn.1)
  have hl3 := Trace.lt_length_of_eventLoggedAt _ _ _ hrR
  rw [Trace.length_erase] at hl3
  simp only [Trace.length_prefix] at hlt
  have : min trP.length t3 = t3 := by omega
  omega

end ISO_IEC9798_3_3_Modified
