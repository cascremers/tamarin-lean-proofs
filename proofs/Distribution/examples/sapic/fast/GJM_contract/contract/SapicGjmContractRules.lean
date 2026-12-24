/-
  The rule obligations for `SapicGjmContractProofs` (design document §14 item 31, §16, D152): every
  rule of Tamarin's translation of `examples/sapic/fast/GJM-contract/contract.spthy` keeps the
  invariant of `SapicGjmContractSetup`, in the transition system restricted by `predicate_eq`.
  Most rules pass their state on (`sapic_pass`) or have trivial invariants (`rule_triv`); the others
  are the TTP's key, its inputs and outputs, the `if` steps whose equations the state records, and
  the witnesses' `let` steps (the received value is the TTP's signature) and events.
-/
import Distribution.examples.sapic.fast.GJM_contract.contract.SapicGjmContractSetup

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace Contract

-- where the premise of an output step is stored (D82)
#tamarin_origin_kit outsignctpkpkysigskT_0_1111111112111.storedPrem_0
  outsignconvertpcsskTypcsysigskT_0_11112111111112111.storedPrem_0
  outsignysigconvertpcsskTypcsskT_0_1111212111111112111.storedPrem_0

/-- **The properties that the steps keep**: the restriction `predicate_eq`. -/
abbrev P (tr : ExecTrace) : Prop := predicate_eq tr

theorem P_closed : PrefixClosed P := fun tr1 tr2 hle h i a b hi => h i a b (actionAt_later hle hi)

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

abbrev LR (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage) :=
  fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)

set_option hygiene false in
/-- A rule that passes its state on: premise 0's invariant gives each conclusion's (or the
    conclusion's is trivial), and the rule has no actions with invariants and no outputs. -/
local macro "sapic_pass " r:ident : tactic => `(tactic| (
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [$r:ident]⟩⟩
  rule_concs $r
  all_goals first | trivial | exact FactInv.inv_later _ _ _ hle h))

/-! ### Rules that pass their state on, or have trivial invariants -/

theorem Init_ok : RuleInv Init (L0 _) := ⟨by rule_triv Init⟩
theorem p_0__ok : RuleInv p_0_ (L0 _) := ⟨by rule_triv p_0_⟩
theorem p_1__ok : RuleInv p_1_ (L0 _) := ⟨by rule_triv p_1_⟩
theorem p_0_111_ok : RuleInv p_0_111 (L0 _) := ⟨by sapic_pass p_0_111⟩
theorem p_1_111_ok : RuleInv p_1_111 (L0 _) := ⟨by sapic_pass p_1_111⟩
theorem p_0_1111_ok : RuleInv p_0_1111 (L0 _) := ⟨by sapic_pass p_0_1111⟩
theorem Abort_0_11111_ok : RuleInv Abort_0_11111 (L0 _) := ⟨by sapic_pass Abort_0_11111⟩
theorem ifcheckgetmsgysigpkctpkpk_0_1111111_ok : RuleInv ifcheckgetmsgysigpkctpkpk_0_1111111 (L0 _) := ⟨by sapic_pass ifcheckgetmsgysigpkctpkpk_0_1111111⟩
theorem ifcheckgetmsgysigpkctpkpk_1_1111111_ok : RuleInv ifcheckgetmsgysigpkctpkpk_1_1111111 (L0 _) := ⟨by rule_triv ifcheckgetmsgysigpkctpkpk_1_1111111⟩
theorem lockct_0_11111111_ok : RuleInv lockct_0_11111111 (L0 _) := ⟨by sapic_pass lockct_0_11111111⟩
theorem lookupctasstate_0_111111111_ok : RuleInv lookupctasstate_0_111111111 (L0 _) := ⟨by rule_triv lookupctasstate_0_111111111⟩
theorem lookupctasstate_1_111111111_ok : RuleInv lookupctasstate_1_111111111 (L0 _) := ⟨by sapic_pass lookupctasstate_1_111111111⟩
theorem unlockct_0_1111111111_ok : RuleInv unlockct_0_1111111111 (L0 _) := ⟨by rule_triv unlockct_0_1111111111⟩
theorem p_0_11111111111_ok : RuleInv p_0_11111111111 (L0 _) := ⟨by rule_triv p_0_11111111111⟩
theorem insertctaborted_0_1111111112_ok : RuleInv insertctaborted_0_1111111112 (L0 _) := ⟨by sapic_pass insertctaborted_0_1111111112⟩
theorem eventAbortct_0_11111111121_ok : RuleInv eventAbortct_0_11111111121 (L0 _) := ⟨by sapic_pass eventAbortct_0_11111111121⟩
theorem unlockct_0_111111111211_ok : RuleInv unlockct_0_111111111211 (L0 _) := ⟨by sapic_pass unlockct_0_111111111211⟩
theorem p_0_11111111121111_ok : RuleInv p_0_11111111121111 (L0 _) := ⟨by rule_triv p_0_11111111121111⟩
theorem p_0_11111112_ok : RuleInv p_0_11111112 (L0 _) := ⟨by rule_triv p_0_11111112⟩
theorem p_0_11112_ok : RuleInv p_0_11112 (L0 _) := ⟨by sapic_pass p_0_11112⟩
theorem p_1_11112_ok : RuleInv p_1_11112 (L0 _) := ⟨by sapic_pass p_1_11112⟩
theorem p_0_111121_ok : RuleInv p_0_111121 (L0 _) := ⟨by sapic_pass p_0_111121⟩
theorem Resolve_0_1111211_ok : RuleInv Resolve_0_1111211 (L0 _) := ⟨by sapic_pass Resolve_0_1111211⟩
theorem ifcheckgetmsgysigpkct_0_111121111_ok : RuleInv ifcheckgetmsgysigpkct_0_111121111 (L0 _) := ⟨by sapic_pass ifcheckgetmsgysigpkct_0_111121111⟩
theorem ifcheckgetmsgysigpkct_1_111121111_ok : RuleInv ifcheckgetmsgysigpkct_1_111121111 (L0 _) := ⟨by rule_triv ifcheckgetmsgysigpkct_1_111121111⟩
theorem ifcheckgetmsgconvertpcsskTypcspkct_0_1111211111_ok : RuleInv ifcheckgetmsgconvertpcsskTypcspkct_0_1111211111 (L0 _) := ⟨by sapic_pass ifcheckgetmsgconvertpcsskTypcspkct_0_1111211111⟩
theorem ifcheckgetmsgconvertpcsskTypcspkct_1_1111211111_ok : RuleInv ifcheckgetmsgconvertpcsskTypcspkct_1_1111211111 (L0 _) := ⟨by rule_triv ifcheckgetmsgconvertpcsskTypcspkct_1_1111211111⟩
theorem ifcheckpcsctpkpkpkskTypcstrue_1_11112111111_ok : RuleInv ifcheckpcsctpkpkpkskTypcstrue_1_11112111111 (L0 _) := ⟨by rule_triv ifcheckpcsctpkpkpkskTypcstrue_1_11112111111⟩
theorem lockct_0_111121111111_ok : RuleInv lockct_0_111121111111 (L0 _) := ⟨by sapic_pass lockct_0_111121111111⟩
theorem lookupctasstatus_0_1111211111111_ok : RuleInv lookupctasstatus_0_1111211111111 (L0 _) := ⟨by rule_triv lookupctasstatus_0_1111211111111⟩
theorem lookupctasstatus_1_1111211111111_ok : RuleInv lookupctasstatus_1_1111211111111 (L0 _) := ⟨by sapic_pass lookupctasstatus_1_1111211111111⟩
theorem unlockct_0_11112111111111_ok : RuleInv unlockct_0_11112111111111 (L0 _) := ⟨by rule_triv unlockct_0_11112111111111⟩
theorem p_0_111121111111111_ok : RuleInv p_0_111121111111111 (L0 _) := ⟨by rule_triv p_0_111121111111111⟩
theorem insertctresolved_0_11112111111112_ok : RuleInv insertctresolved_0_11112111111112 (L0 _) := ⟨by sapic_pass insertctresolved_0_11112111111112⟩
theorem eventResolvect_0_111121111111121_ok : RuleInv eventResolvect_0_111121111111121 (L0 _) := ⟨by sapic_pass eventResolvect_0_111121111111121⟩
theorem unlockct_0_1111211111111211_ok : RuleInv unlockct_0_1111211111111211 (L0 _) := ⟨by sapic_pass unlockct_0_1111211111111211⟩
theorem p_0_111121111111121111_ok : RuleInv p_0_111121111111121111 (L0 _) := ⟨by rule_triv p_0_111121111111121111⟩
theorem p_0_111121111112_ok : RuleInv p_0_111121111112 (L0 _) := ⟨by rule_triv p_0_111121111112⟩
theorem p_0_11112111112_ok : RuleInv p_0_11112111112 (L0 _) := ⟨by rule_triv p_0_11112111112⟩
theorem p_0_1111211112_ok : RuleInv p_0_1111211112 (L0 _) := ⟨by rule_triv p_0_1111211112⟩
theorem p_0_1111212_ok : RuleInv p_0_1111212 (L0 _) := ⟨by sapic_pass p_0_1111212⟩
theorem p_1_1111212_ok : RuleInv p_1_1111212 (L0 _) := ⟨by sapic_pass p_1_1111212⟩
theorem p_0_11112121_ok : RuleInv p_0_11112121 (L0 _) := ⟨by sapic_pass p_0_11112121⟩
theorem Resolve_0_111121211_ok : RuleInv Resolve_0_111121211 (L0 _) := ⟨by sapic_pass Resolve_0_111121211⟩
theorem ifcheckgetmsgysigpkct_1_11112121111_ok : RuleInv ifcheckgetmsgysigpkct_1_11112121111 (L0 _) := ⟨by rule_triv ifcheckgetmsgysigpkct_1_11112121111⟩
theorem ifcheckgetmsgconvertpcsskTypcspkct_0_111121211111_ok : RuleInv ifcheckgetmsgconvertpcsskTypcspkct_0_111121211111 (L0 _) := ⟨by sapic_pass ifcheckgetmsgconvertpcsskTypcspkct_0_111121211111⟩
theorem ifcheckgetmsgconvertpcsskTypcspkct_1_111121211111_ok : RuleInv ifcheckgetmsgconvertpcsskTypcspkct_1_111121211111 (L0 _) := ⟨by rule_triv ifcheckgetmsgconvertpcsskTypcspkct_1_111121211111⟩
theorem ifcheckpcsctpkpkpkskTypcstrue_1_1111212111111_ok : RuleInv ifcheckpcsctpkpkpkskTypcstrue_1_1111212111111 (L0 _) := ⟨by rule_triv ifcheckpcsctpkpkpkskTypcstrue_1_1111212111111⟩
theorem lockct_0_11112121111111_ok : RuleInv lockct_0_11112121111111 (L0 _) := ⟨by sapic_pass lockct_0_11112121111111⟩
theorem lookupctasstatus_0_111121211111111_ok : RuleInv lookupctasstatus_0_111121211111111 (L0 _) := ⟨by rule_triv lookupctasstatus_0_111121211111111⟩
theorem lookupctasstatus_1_111121211111111_ok : RuleInv lookupctasstatus_1_111121211111111 (L0 _) := ⟨by sapic_pass lookupctasstatus_1_111121211111111⟩
theorem unlockct_0_1111212111111111_ok : RuleInv unlockct_0_1111212111111111 (L0 _) := ⟨by rule_triv unlockct_0_1111212111111111⟩
theorem p_0_11112121111111111_ok : RuleInv p_0_11112121111111111 (L0 _) := ⟨by rule_triv p_0_11112121111111111⟩
theorem insertctresolved_0_1111212111111112_ok : RuleInv insertctresolved_0_1111212111111112 (L0 _) := ⟨by sapic_pass insertctresolved_0_1111212111111112⟩
theorem eventResolvect_0_11112121111111121_ok : RuleInv eventResolvect_0_11112121111111121 (L0 _) := ⟨by sapic_pass eventResolvect_0_11112121111111121⟩
theorem unlockct_0_111121211111111211_ok : RuleInv unlockct_0_111121211111111211 (L0 _) := ⟨by sapic_pass unlockct_0_111121211111111211⟩
theorem p_0_11112121111111121111_ok : RuleInv p_0_11112121111111121111 (L0 _) := ⟨by rule_triv p_0_11112121111111121111⟩
theorem p_0_11112121111112_ok : RuleInv p_0_11112121111112 (L0 _) := ⟨by rule_triv p_0_11112121111112⟩
theorem p_0_1111212111112_ok : RuleInv p_0_1111212111112 (L0 _) := ⟨by rule_triv p_0_1111212111112⟩
theorem p_0_111121211112_ok : RuleInv p_0_111121211112 (L0 _) := ⟨by rule_triv p_0_111121211112⟩
theorem p_0_111121212_ok : RuleInv p_0_111121212 (L0 _) := ⟨by sapic_pass p_0_111121212⟩
theorem p_1_111121212_ok : RuleInv p_1_111121212 (L0 _) := ⟨by sapic_pass p_1_111121212⟩
theorem p_0_1111212121_ok : RuleInv p_0_1111212121 (L0 _) := ⟨by sapic_pass p_0_1111212121⟩
theorem WitnessAbort_0_11112121211_ok : RuleInv WitnessAbort_0_11112121211 (L0 _) := ⟨by sapic_pass WitnessAbort_0_11112121211⟩
theorem ifctpkskpkcheckgetmsgsignedpksk_1_11112121211111_ok : RuleInv ifctpkskpkcheckgetmsgsignedpksk_1_11112121211111 (L0 _) := ⟨by rule_triv ifctpkskpkcheckgetmsgsignedpksk_1_11112121211111⟩
theorem p_0_1111212121111111_ok : RuleInv p_0_1111212121111111 (L0 _) := ⟨by rule_triv p_0_1111212121111111⟩
theorem p_0_111121212111112_ok : RuleInv p_0_111121212111112 (L0 _) := ⟨by rule_triv p_0_111121212111112⟩
theorem p_0_11112121212_ok : RuleInv p_0_11112121212 (L0 _) := ⟨by sapic_pass p_0_11112121212⟩
theorem p_1_11112121212_ok : RuleInv p_1_11112121212 (L0 _) := ⟨by sapic_pass p_1_11112121212⟩
theorem WitnessResolved_0_111121212121_ok : RuleInv WitnessResolved_0_111121212121 (L0 _) := ⟨by sapic_pass WitnessResolved_0_111121212121⟩
theorem ifverifyxsigpkcheckgetmsgxsigpktrue_1_111121212121111_ok : RuleInv ifverifyxsigpkcheckgetmsgxsigpktrue_1_111121212121111 (L0 _) := ⟨by rule_triv ifverifyxsigpkcheckgetmsgxsigpktrue_1_111121212121111⟩
theorem ifcheckgetmsgxsigpkcheckgetmsgxsigpk_1_1111212121211111_ok : RuleInv ifcheckgetmsgxsigpkcheckgetmsgxsigpk_1_1111212121211111 (L0 _) := ⟨by rule_triv ifcheckgetmsgxsigpkcheckgetmsgxsigpk_1_1111212121211111⟩
theorem p_0_111121212121111111_ok : RuleInv p_0_111121212121111111 (L0 _) := ⟨by rule_triv p_0_111121212121111111⟩
theorem p_0_11112121212111112_ok : RuleInv p_0_11112121212111112 (L0 _) := ⟨by rule_triv p_0_11112121212111112⟩
theorem p_0_1111212121211112_ok : RuleInv p_0_1111212121211112 (L0 _) := ⟨by rule_triv p_0_1111212121211112⟩

/-! ### The TTP's key -/

/-- `new skT`: a secret key, of usage `ttpU`. -/
theorem newskT_ok : RuleInv newskT_0_1 (fun _ _ => (fun _ => Label.secret, ttpU)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  refine ⟨by simp [eventInv_mkInstance, newskT_0_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newskT_0_1]⟩⟩
  rule_concs newskT_0_1
  exact lift3 hle (hfr 0 (by decide))⟩

/-- `out(pk(skT))`. -/
theorem outpk_ok : RuleInv outpkskT_0_11 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : keyOf σ.«skT.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outpkskT_0_11, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outpkskT_0_11
    exact keyOf_later hle h1
  · intro o ho
    simp only [outpkskT_0_11, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable (keyOf_later hle h1).1⟩

/-! ### Abort -/

/-- `in(<'abort', ct, pk1, pk2, ysig>)`: the received values are publishable. -/
theorem inabort_ok : RuleInv inabortctpkpkysig_0_111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : keyOf σ.«skT.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In ⟪pub "abort", σ.«ct.1», σ.«pk1.1», σ.«pk2.1», σ.«ysig.1»⟫))
    (by simp [inabortctpkpkysig_0_111111])
  simp only [Prem.fact, stateInv_In] at h2
  have hp := tuple_args_pub h2 (by simp)
  refine ⟨by simp [eventInv_mkInstance, inabortctpkpkysig_0_111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [inabortctpkpkysig_0_111111]⟩⟩
  rule_concs inabortctpkpkysig_0_111111
  exact ⟨keyOf_later hle h1, pub_later hle (hp _ (by simp)), pub_later hle (hp _ (by simp)),
    pub_later hle (hp _ (by simp)), pub_later hle (hp _ (by simp))⟩⟩

/-- **`out(sign(<<ct, pk1, pk2>, ysig>, skT))`**: the abort answer of a section whose state before
    the output is stored. -/
theorem outsignA_ok : RuleInvR P outsignctpkpkysigskT_0_1111111112111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst _
  have h1 : AbI σ.«ct.1» σ.«pk1.1» σ.«pk2.1» σ.«skT.1» σ.«ysig.1» tr := hprems _ (List.mem_cons_self ..)
  have hs1 : Stored tr.erase (Fact.State_1111111112111 σ.lock σ.«ct.1» σ.«pk1.1» σ.«pk2.1» σ.«skT.1» σ.«ysig.1») :=
    outsignctpkpkysigskT_0_1111111112111.storedPrem_0 hlen hst
  refine ⟨by simp [eventInv_mkInstance, outsignctpkpkysigskT_0_1111111112111, ActInv.inv], fun tr' hle _ _ _ =>
    ⟨?_, ?_⟩⟩
  · rule_concs outsignctpkpkysigskT_0_1111111112111
    trivial
  · intro o ho
    simp only [outsignctpkpkysigskT_0_1111111112111, List.mem_singleton] at ho
    subst ho
    have h := AbI_later hle h1
    exact sign_pub (pub2 (pub3 h.2.1 h.2.2.1 h.2.2.2.1) h.2.2.2.2) h.1
      (.inl ⟨_, _, _, _, _, rfl, hs1.later (Trace.erase.mono _ _ hle)⟩)⟩

/-! ### Resolve2 -/

/-- `in(<'resolve2', ct, pk1, pk2, ypcs1, ysig2>)`. -/
theorem inres2_ok : RuleInv inresolvectpkpkypcsysig_0_11112111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : keyOf σ.«skT.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In ⟪pub "resolve2", σ.«ct.2», σ.«pk1.2», σ.«pk2.2», σ.«ypcs1.1», σ.«ysig2.1»⟫))
    (by simp [inresolvectpkpkypcsysig_0_11112111])
  simp only [Prem.fact, stateInv_In] at h2
  have hp := tuple_args_pub h2 (by simp)
  refine ⟨by simp [eventInv_mkInstance, inresolvectpkpkypcsysig_0_11112111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [inresolvectpkpkypcsysig_0_11112111]⟩⟩
  rule_concs inresolvectpkpkypcsysig_0_11112111
  exact ⟨keyOf_later hle h1, pub_later hle (hp _ (by simp)), pub_later hle (hp _ (by simp))⟩⟩

/-- `if checkpcs(ct, pk1, pk2, pk(skT), ypcs1) = true` (`predicate_eq`). -/
theorem ifpcs2_ok : RuleInvR P ifcheckpcsctpkpkpkskTypcstrue_0_11112111111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h1 : R2I σ.«skT.1» σ.«ypcs1.1» σ.«ysig2.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifcheckpcsctpkpkpkskTypcstrue_0_11112111111, ActInv.inv],
    fun tr' hle _ hlog hP => ⟨?_, by simp [ifcheckpcsctpkpkpkskTypcstrue_0_11112111111]⟩⟩
  rule_concs ifcheckpcsctpkpkpkskTypcstrue_0_11112111111
  exact ⟨R2I_later hle h1,
    hP _ _ _ (actionAt_of_loggedAt hlog (by simp [ifcheckpcsctpkpkpkskTypcstrue_0_11112111111]))⟩⟩

/-- **`out(sign(<convertpcs(skT, ypcs1), ysig2>, skT))`**: the `Resolve2` answer of a section whose
    state before the output is stored, with its check. -/
theorem outsignR2_ok : RuleInvR P outsignconvertpcsskTypcsysigskT_0_11112111111112111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst _
  have h1 : R2C σ.«skT.1» σ.«ypcs1.1» σ.«ysig2.1» σ.«ct.2» σ.«pk1.2» σ.«pk2.2» tr := hprems _ (List.mem_cons_self ..)
  have hs1 : Stored tr.erase (Fact.State_11112111111112111 σ.«lock.1» σ.«skT.1» σ.«ypcs1.1» σ.«ysig2.1» σ.«ct.2»
      σ.«pk1.2» σ.«pk2.2») :=
    outsignconvertpcsskTypcsysigskT_0_11112111111112111.storedPrem_0 hlen hst
  refine ⟨by simp [eventInv_mkInstance, outsignconvertpcsskTypcsysigskT_0_11112111111112111, ActInv.inv],
    fun tr' hle _ _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsignconvertpcsskTypcsysigskT_0_11112111111112111
    trivial
  · intro o ho
    simp only [outsignconvertpcsskTypcsysigskT_0_11112111111112111, List.mem_singleton] at ho
    subst ho
    have h := R2C_later hle h1
    exact sign_pub (pub2 (conv_pub h.1.1.1 h.1.2.1) h.1.2.2) h.1.1
      (.inr (.inl ⟨_, _, _, _, _, _, rfl, h.2, hs1.later (Trace.erase.mono _ _ hle)⟩))⟩

/-! ### Resolve1 -/

/-- `in(<'resolve1', ct, pk1, pk2, ysig1, ypcs2>)`. -/
theorem inres1_ok : RuleInv inresolvectpkpkysigypcs_0_1111212111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : keyOf σ.«skT.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In ⟪pub "resolve1", σ.«ct.3», σ.«pk1.3», σ.«pk2.3», σ.«ysig1.1», σ.«ypcs2.1»⟫))
    (by simp [inresolvectpkpkysigypcs_0_1111212111])
  simp only [Prem.fact, stateInv_In] at h2
  have hp := tuple_args_pub h2 (by simp)
  refine ⟨by simp [eventInv_mkInstance, inresolvectpkpkysigypcs_0_1111212111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [inresolvectpkpkysigypcs_0_1111212111]⟩⟩
  rule_concs inresolvectpkpkysigypcs_0_1111212111
  exact ⟨keyOf_later hle h1, pub_later hle (hp _ (by simp)), pub_later hle (hp _ (by simp))⟩⟩

/-- `if check_getmsg(ysig1, pk1) = ct` (`predicate_eq`). -/
theorem ifgm1_ok : RuleInvR P ifcheckgetmsgysigpkct_0_11112121111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h1 : R1I σ.«skT.1» σ.«ypcs2.1» σ.«ysig1.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifcheckgetmsgysigpkct_0_11112121111, ActInv.inv],
    fun tr' hle _ hlog hP => ⟨?_, by simp [ifcheckgetmsgysigpkct_0_11112121111]⟩⟩
  rule_concs ifcheckgetmsgysigpkct_0_11112121111
  exact ⟨R1I_later hle h1,
    hP _ _ _ (actionAt_of_loggedAt hlog (by simp [ifcheckgetmsgysigpkct_0_11112121111]))⟩⟩

/-- `if checkpcs(ct, pk2, pk1, pk(skT), ypcs2) = true` (`predicate_eq`). -/
theorem ifpcs1_ok : RuleInvR P ifcheckpcsctpkpkpkskTypcstrue_0_1111212111111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h1 : R1G σ.«skT.1» σ.«ypcs2.1» σ.«ysig1.1» σ.«ct.3» σ.«pk1.3» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifcheckpcsctpkpkpkskTypcstrue_0_1111212111111, ActInv.inv],
    fun tr' hle _ hlog hP => ⟨?_, by simp [ifcheckpcsctpkpkpkskTypcstrue_0_1111212111111]⟩⟩
  rule_concs ifcheckpcsctpkpkpkskTypcstrue_0_1111212111111
  exact ⟨R1G_later hle h1,
    hP _ _ _ (actionAt_of_loggedAt hlog (by simp [ifcheckpcsctpkpkpkskTypcstrue_0_1111212111111]))⟩⟩

/-- **`out(sign(<ysig1, convertpcs(skT, ypcs2)>, skT))`**: the `Resolve1` answer of a section whose
    state before the output is stored, with its checks. -/
theorem outsignR1_ok : RuleInvR P outsignysigconvertpcsskTypcsskT_0_1111212111111112111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst _
  have h1 : R1C σ.«skT.1» σ.«ypcs2.1» σ.«ysig1.1» σ.«ct.3» σ.«pk1.3» σ.«pk2.3» tr := hprems _ (List.mem_cons_self ..)
  have hs1 : Stored tr.erase (Fact.State_1111212111111112111 σ.«skT.1» σ.«ypcs2.1» σ.«ysig1.1» σ.«lock.2» σ.«ct.3»
      σ.«pk1.3» σ.«pk2.3») :=
    outsignysigconvertpcsskTypcsskT_0_1111212111111112111.storedPrem_0 hlen hst
  refine ⟨by simp [eventInv_mkInstance, outsignysigconvertpcsskTypcsskT_0_1111212111111112111, ActInv.inv],
    fun tr' hle _ _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outsignysigconvertpcsskTypcsskT_0_1111212111111112111
    trivial
  · intro o ho
    simp only [outsignysigconvertpcsskTypcsskT_0_1111212111111112111, List.mem_singleton] at ho
    subst ho
    have h := R1C_later hle h1
    exact sign_pub (pub2 h.1.1.2.2 (conv_pub h.1.1.1.1 h.1.1.2.1)) h.1.1.1
      (.inr (.inr ⟨_, _, _, _, _, _, rfl, h.1.2, h.2, hs1.later (Trace.erase.mono _ _ hle)⟩))⟩

/-! ### WitnessAbort -/

/-- `in(signed)`. -/
theorem insigned_ok : RuleInv insigned_0_111121212111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : keyOf σ.«skT.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In σ.«signed.1»)) (by simp [insigned_0_111121212111])
  simp only [Prem.fact, stateInv_In] at h2
  refine ⟨by simp [eventInv_mkInstance, insigned_0_111121212111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [insigned_0_111121212111]⟩⟩
  rule_concs insigned_0_111121212111
  exact ⟨keyOf_later hle h1, pub_later hle h2⟩⟩

/-- `let … = check_getmsg(signed, pk(skT))`: the value to match. -/
theorem letA0_ok : RuleInv letctpkskpksignedcheckgetmsgsignedpkskT_0_1111212121111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : WA1 σ.«signed.1» σ.«skT.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, letctpkskpksignedcheckgetmsgsignedpkskT_0_1111212121111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [letctpkskpksignedcheckgetmsgsignedpkskT_0_1111212121111]⟩⟩
  rule_concs letctpkskpksignedcheckgetmsgsignedpkskT_0_1111212121111
  exact ⟨WA1_later hle h1, rfl⟩⟩

/-- **`let <<ct, pk(sk1), pk2>, signed2> = check_getmsg(signed, pk(skT))`**: `signed` is the TTP's
    signature of the pair, and publishable, so the signature predicate covers the pair. -/
theorem letA1_ok : RuleInv letctpkskpksignedcheckgetmsgsignedpkskT_1_1111212121111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : WAL ⟪⟪σ.«ct.4», pk(σ.«sk1.1»), σ.«pk2.4»⟫, σ.«signed2.1»⟫ σ.«signed.1» σ.«skT.1» tr :=
    hprems _ (List.mem_cons_self ..)
  have hs := getmsg_pair h1.2
  have hp := h1.1.2
  rw [hs] at hp
  have hok := sign_inv h1.1.1 hp
  refine ⟨by simp [eventInv_mkInstance, letctpkskpksignedcheckgetmsgsignedpkskT_1_1111212121111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [letctpkskpksignedcheckgetmsgsignedpkskT_1_1111212121111]⟩⟩
  rule_concs letctpkskpksignedcheckgetmsgsignedpkskT_1_1111212121111
  exact ⟨keyOf_later hle h1.1.1, ttpOK_later (Trace.erase.mono _ _ hle) hok⟩⟩

/-- `if <ct, pk(sk1), pk2> = check_getmsg(signed2, pk(sk1))` (`predicate_eq`). -/
theorem ifA_ok : RuleInvR P ifctpkskpkcheckgetmsgsignedpksk_0_11112121211111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h1 : WA2 σ.«signed2.1» σ.«sk1.1» σ.«skT.1» σ.«ct.4» σ.«pk2.4» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifctpkskpkcheckgetmsgsignedpksk_0_11112121211111, ActInv.inv],
    fun tr' hle _ hlog hP => ⟨?_, by simp [ifctpkskpkcheckgetmsgsignedpksk_0_11112121211111]⟩⟩
  rule_concs ifctpkskpkcheckgetmsgsignedpksk_0_11112121211111
  exact ⟨WA2_later hle h1,
    hP _ _ _ (actionAt_of_loggedAt hlog (by simp [ifctpkskpkcheckgetmsgsignedpksk_0_11112121211111]))⟩⟩

/-- `event AbortCert(ct)`. -/
theorem evA_ok : RuleInv eventAbortCertct_0_111121212111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : WA3 σ.«signed2.1» σ.«sk1.1» σ.«skT.1» σ.«ct.4» σ.«pk2.4» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ =>
    ⟨?_, by simp [eventAbortCertct_0_111121212111111]⟩⟩
  · simp only [eventAbortCertct_0_111121212111111, List.mem_singleton] at ha
    subst ha
    exact ⟨σ.«skT.1», σ.«sk1.1», σ.«pk2.4», σ.«signed2.1», h1.1.2, h1.2⟩
  · rule_concs eventAbortCertct_0_111121212111111
    trivial⟩

/-! ### WitnessResolved -/

/-- `in(<xsig, pk1, pk2>)`. -/
theorem inxsig_ok : RuleInv inxsigpkpk_0_1111212121211 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : keyOf σ.«skT.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.«xsig.1», σ.«pk1.4», σ.«pk2.5»⟫)) (by simp [inxsigpkpk_0_1111212121211])
  simp only [Prem.fact, stateInv_In] at h2
  have hp := tuple_args_pub h2 (by simp)
  refine ⟨by simp [eventInv_mkInstance, inxsigpkpk_0_1111212121211, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [inxsigpkpk_0_1111212121211]⟩⟩
  rule_concs inxsigpkpk_0_1111212121211
  exact ⟨keyOf_later hle h1, pub_later hle (hp _ (by simp))⟩⟩

/-- `let … = check_getmsg(xsig, pk(skT))`: the value to match. -/
theorem letR0_ok : RuleInv letxsigxsigcheckgetmsgxsigpkskT_0_11112121212111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : WR1 σ.«skT.1» σ.«xsig.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, letxsigxsigcheckgetmsgxsigpkskT_0_11112121212111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [letxsigxsigcheckgetmsgxsigpkskT_0_11112121212111]⟩⟩
  rule_concs letxsigxsigcheckgetmsgxsigpkskT_0_11112121212111
  exact ⟨WR1_later hle h1, rfl⟩⟩

/-- **`let <xsig1, xsig2> = check_getmsg(xsig, pk(skT))`**: `xsig` is the TTP's signature of the pair. -/
theorem letR1_ok : RuleInv letxsigxsigcheckgetmsgxsigpkskT_1_11112121212111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : WRL ⟪σ.«xsig1.1», σ.«xsig2.1»⟫ σ.«skT.1» σ.«xsig.1» tr := hprems _ (List.mem_cons_self ..)
  have hs := getmsg_pair h1.2
  have hp := h1.1.2
  rw [hs] at hp
  have hok := sign_inv h1.1.1 hp
  refine ⟨by simp [eventInv_mkInstance, letxsigxsigcheckgetmsgxsigpkskT_1_11112121212111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [letxsigxsigcheckgetmsgxsigpkskT_1_11112121212111]⟩⟩
  rule_concs letxsigxsigcheckgetmsgxsigpkskT_1_11112121212111
  exact ⟨keyOf_later hle h1.1.1, ttpOK_later (Trace.erase.mono _ _ hle) hok⟩⟩

/-- `if verify(xsig1, pk1, check_getmsg(xsig1, pk1)) = true` (`predicate_eq`). -/
theorem ifR1_ok : RuleInvR P ifverifyxsigpkcheckgetmsgxsigpktrue_0_111121212121111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h1 : WR2 σ.«skT.1» σ.«xsig1.1» σ.«xsig2.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifverifyxsigpkcheckgetmsgxsigpktrue_0_111121212121111, ActInv.inv],
    fun tr' hle _ hlog hP => ⟨?_, by simp [ifverifyxsigpkcheckgetmsgxsigpktrue_0_111121212121111]⟩⟩
  rule_concs ifverifyxsigpkcheckgetmsgxsigpktrue_0_111121212121111
  exact ⟨WR2_later hle h1,
    hP _ _ _ (actionAt_of_loggedAt hlog (by simp [ifverifyxsigpkcheckgetmsgxsigpktrue_0_111121212121111]))⟩⟩

/-- `if check_getmsg(xsig1, pk1) = check_getmsg(xsig2, pk2)` (`predicate_eq`). -/
theorem ifR2_ok : RuleInvR P ifcheckgetmsgxsigpkcheckgetmsgxsigpk_0_1111212121211111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems _ _
  have h1 : WR3 σ.«skT.1» σ.«xsig1.1» σ.«xsig2.1» σ.«pk1.4» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifcheckgetmsgxsigpkcheckgetmsgxsigpk_0_1111212121211111, ActInv.inv],
    fun tr' hle _ hlog hP => ⟨?_, by simp [ifcheckgetmsgxsigpkcheckgetmsgxsigpk_0_1111212121211111]⟩⟩
  rule_concs ifcheckgetmsgxsigpkcheckgetmsgxsigpk_0_1111212121211111
  exact ⟨WR3_later hle h1,
    hP _ _ _ (actionAt_of_loggedAt hlog (by simp [ifcheckgetmsgxsigpkcheckgetmsgxsigpk_0_1111212121211111]))⟩⟩

/-- `event ResolveCert(check_getmsg(xsig1, pk1))`. -/
theorem evR_ok : RuleInv eventResolveCertcheckgetmsgxsigpk_0_11112121212111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : WR4 σ.«skT.1» σ.«xsig1.1» σ.«xsig2.1» σ.«pk1.4» σ.«pk2.5» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ =>
    ⟨?_, by simp [eventResolveCertcheckgetmsgxsigpk_0_11112121212111111]⟩⟩
  · simp only [eventResolveCertcheckgetmsgxsigpk_0_11112121212111111, List.mem_singleton] at ha
    subst ha
    exact ⟨σ.«skT.1», σ.«xsig1.1», σ.«xsig2.1», σ.«pk1.4», σ.«pk2.5», rfl, h1.1.1.2, h1.1.2, h1.2⟩
  · rule_concs eventResolveCertcheckgetmsgxsigpk_0_11112121212111111
    trivial⟩

/-- **Every rule keeps the invariant** (in the system restricted by `predicate_eq`). -/
theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Init_ok.toR⟩
  · exact ⟨_, p_0__ok.toR⟩
  · exact ⟨_, p_1__ok.toR⟩
  · exact ⟨_, newskT_ok.toR⟩
  · exact ⟨_, outpk_ok.toR⟩
  · exact ⟨_, p_0_111_ok.toR⟩
  · exact ⟨_, p_1_111_ok.toR⟩
  · exact ⟨_, p_0_1111_ok.toR⟩
  · exact ⟨_, Abort_0_11111_ok.toR⟩
  · exact ⟨_, inabort_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgysigpkctpkpk_0_1111111_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgysigpkctpkpk_1_1111111_ok.toR⟩
  · exact ⟨_, lockct_0_11111111_ok.toR⟩
  · exact ⟨_, lookupctasstate_0_111111111_ok.toR⟩
  · exact ⟨_, lookupctasstate_1_111111111_ok.toR⟩
  · exact ⟨_, unlockct_0_1111111111_ok.toR⟩
  · exact ⟨_, p_0_11111111111_ok.toR⟩
  · exact ⟨_, insertctaborted_0_1111111112_ok.toR⟩
  · exact ⟨_, eventAbortct_0_11111111121_ok.toR⟩
  · exact ⟨_, unlockct_0_111111111211_ok.toR⟩
  · exact ⟨_, outsignA_ok⟩
  · exact ⟨_, p_0_11111111121111_ok.toR⟩
  · exact ⟨_, p_0_11111112_ok.toR⟩
  · exact ⟨_, p_0_11112_ok.toR⟩
  · exact ⟨_, p_1_11112_ok.toR⟩
  · exact ⟨_, p_0_111121_ok.toR⟩
  · exact ⟨_, Resolve_0_1111211_ok.toR⟩
  · exact ⟨_, inres2_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgysigpkct_0_111121111_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgysigpkct_1_111121111_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgconvertpcsskTypcspkct_0_1111211111_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgconvertpcsskTypcspkct_1_1111211111_ok.toR⟩
  · exact ⟨_, ifpcs2_ok⟩
  · exact ⟨_, ifcheckpcsctpkpkpkskTypcstrue_1_11112111111_ok.toR⟩
  · exact ⟨_, lockct_0_111121111111_ok.toR⟩
  · exact ⟨_, lookupctasstatus_0_1111211111111_ok.toR⟩
  · exact ⟨_, lookupctasstatus_1_1111211111111_ok.toR⟩
  · exact ⟨_, unlockct_0_11112111111111_ok.toR⟩
  · exact ⟨_, p_0_111121111111111_ok.toR⟩
  · exact ⟨_, insertctresolved_0_11112111111112_ok.toR⟩
  · exact ⟨_, eventResolvect_0_111121111111121_ok.toR⟩
  · exact ⟨_, unlockct_0_1111211111111211_ok.toR⟩
  · exact ⟨_, outsignR2_ok⟩
  · exact ⟨_, p_0_111121111111121111_ok.toR⟩
  · exact ⟨_, p_0_111121111112_ok.toR⟩
  · exact ⟨_, p_0_11112111112_ok.toR⟩
  · exact ⟨_, p_0_1111211112_ok.toR⟩
  · exact ⟨_, p_0_1111212_ok.toR⟩
  · exact ⟨_, p_1_1111212_ok.toR⟩
  · exact ⟨_, p_0_11112121_ok.toR⟩
  · exact ⟨_, Resolve_0_111121211_ok.toR⟩
  · exact ⟨_, inres1_ok.toR⟩
  · exact ⟨_, ifgm1_ok⟩
  · exact ⟨_, ifcheckgetmsgysigpkct_1_11112121111_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgconvertpcsskTypcspkct_0_111121211111_ok.toR⟩
  · exact ⟨_, ifcheckgetmsgconvertpcsskTypcspkct_1_111121211111_ok.toR⟩
  · exact ⟨_, ifpcs1_ok⟩
  · exact ⟨_, ifcheckpcsctpkpkpkskTypcstrue_1_1111212111111_ok.toR⟩
  · exact ⟨_, lockct_0_11112121111111_ok.toR⟩
  · exact ⟨_, lookupctasstatus_0_111121211111111_ok.toR⟩
  · exact ⟨_, lookupctasstatus_1_111121211111111_ok.toR⟩
  · exact ⟨_, unlockct_0_1111212111111111_ok.toR⟩
  · exact ⟨_, p_0_11112121111111111_ok.toR⟩
  · exact ⟨_, insertctresolved_0_1111212111111112_ok.toR⟩
  · exact ⟨_, eventResolvect_0_11112121111111121_ok.toR⟩
  · exact ⟨_, unlockct_0_111121211111111211_ok.toR⟩
  · exact ⟨_, outsignR1_ok⟩
  · exact ⟨_, p_0_11112121111111121111_ok.toR⟩
  · exact ⟨_, p_0_11112121111112_ok.toR⟩
  · exact ⟨_, p_0_1111212111112_ok.toR⟩
  · exact ⟨_, p_0_111121211112_ok.toR⟩
  · exact ⟨_, p_0_111121212_ok.toR⟩
  · exact ⟨_, p_1_111121212_ok.toR⟩
  · exact ⟨_, p_0_1111212121_ok.toR⟩
  · exact ⟨_, WitnessAbort_0_11112121211_ok.toR⟩
  · exact ⟨_, insigned_ok.toR⟩
  · exact ⟨_, letA0_ok.toR⟩
  · exact ⟨_, letA1_ok.toR⟩
  · exact ⟨_, ifA_ok⟩
  · exact ⟨_, ifctpkskpkcheckgetmsgsignedpksk_1_11112121211111_ok.toR⟩
  · exact ⟨_, evA_ok.toR⟩
  · exact ⟨_, p_0_1111212121111111_ok.toR⟩
  · exact ⟨_, p_0_111121212111112_ok.toR⟩
  · exact ⟨_, p_0_11112121212_ok.toR⟩
  · exact ⟨_, p_1_11112121212_ok.toR⟩
  · exact ⟨_, WitnessResolved_0_111121212121_ok.toR⟩
  · exact ⟨_, inxsig_ok.toR⟩
  · exact ⟨_, letR0_ok.toR⟩
  · exact ⟨_, letR1_ok.toR⟩
  · exact ⟨_, ifR1_ok⟩
  · exact ⟨_, ifverifyxsigpkcheckgetmsgxsigpktrue_1_111121212121111_ok.toR⟩
  · exact ⟨_, ifR2_ok⟩
  · exact ⟨_, ifcheckgetmsgxsigpkcheckgetmsgxsigpk_1_1111212121211111_ok.toR⟩
  · exact ⟨_, evR_ok.toR⟩
  · exact ⟨_, p_0_111121212121111111_ok.toR⟩
  · exact ⟨_, p_0_11112121212111112_ok.toR⟩
  · exact ⟨_, p_0_1111212121211112_ok.toR⟩

end Contract
