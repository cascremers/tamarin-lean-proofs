/-
  Design document §14 item 31, §16 (D70, D152): the lemma `secrecy` of
  `examples/sapic/fast/statVerifLeftRight/stateverif_left_right.spthy` (StatVerif's security
  device, with the device's status in the store), on Tamarin's translation of the processes, proven
  with Bob DyLean's methodology, without hypotheses.

  A device has a key `sk` and a cell `<'F_status', s>`, set to `'init'` when it is created. Its first
  section (`lock s`, `Lock_0`) sets the cell to the requested `'left'` or `'right'` if it reads
  `'init'`; its second section (`Lock_1`) decrypts a pair `aenc(<x, y>, pk(sk))` and sends `x` if the
  cell reads `'left'`, `y` if it reads `'right'`. A user sends `aenc(<lm, rm>, pk(sk))` and logs
  `Exclusive(lm, rm)`; the lemma says that the attacker never knows both.

  * **Labels** (§16). The device key is secret, with the usage `devUsage sk`; its encryption predicate
    says that an honest encryption is a user's pair `<lm, rm>` (the user's state `State_111121111(lm,
    rm, s, sk)` was stored). `lm` is corrupt once some cell of `sk` (`Cell s sk`: `State_111(s, sk)` was
    stored) was set to `'left'` (`lmLab sk`), `rm` once one was set to `'right'` (`rmLab sk`).
  * **The restricted transition system** (`TamarinDyLean/ProtocolProofs/Restricted.lean`, D152), with `P` = `set_in` and
    `predicate_eq`: the second section's `if status = 'left'` knows that its lookup read the last
    `Insert(<'F_status', s>, 'left')`, so `lm`'s label is corrupt when the section sends `x = lm`.
  * **The locks** (`TamarinDyLean/ProtocolProofs/SapicLocks.lean`). `K(lm)` and `K(rm)` make both labels corrupt: the
    cell (one per key, by the origin lemmas) was set to `'left'` and to `'right'`, by two first sections
    (one insert per section: `ins_unique`), each of which read `'init'` under the lock. The later one's
    lookup reads the last insert before it, which is the earlier one's insert or a later one, never
    `'init'` (the creation of the cell comes before every lock on `s`), unless the two sections
    overlap, which `locking_0` excludes (`Locking.unlock_between`).
-/
import Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.Theory
import Distribution.examples.sapic.fast.statVerifLeftRight.stateverif_left_right.SapicLkStatVerifSetup
import Distribution.Shared.SAPIC.FeatureTests
import TamarinDyLean.ProtocolProofs.SapicLocks

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace StatVerifSecurityDevice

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
theorem news_0_11_ok : RuleInv news_0_11 (L0 _) := ⟨by sapic_pass news_0_11⟩
theorem p_0_1111_ok : RuleInv p_0_1111 (L0 _) := ⟨by sapic_pass p_0_1111⟩
theorem Device_0_11111_ok : RuleInv Device_0_11111 (L0 _) := ⟨by sapic_pass Device_0_11111⟩
theorem p_0_111111_ok : RuleInv p_0_111111 (L0 _) := ⟨by sapic_pass p_0_111111⟩
theorem p_0_11111111_ok : RuleInv p_0_11111111 (L0 _) := ⟨by rule_triv p_0_11111111⟩
theorem p_0_1111112_ok : RuleInv p_0_1111112 (L0 _) := ⟨by sapic_pass p_0_1111112⟩
theorem p_1_1111112_ok : RuleInv p_1_1111112 (L0 _) := ⟨by sapic_pass p_1_1111112⟩
theorem p_0_11111121_ok : RuleInv p_0_11111121 (L0 _) := ⟨by sapic_pass p_0_11111121⟩
theorem locks_0_111111211_ok : RuleInv locks_0_111111211 (L0 _) := ⟨by rule_triv locks_0_111111211⟩
theorem inreq_0_1111112111_ok : RuleInv inreq_0_1111112111 (L0 _) := ⟨by rule_triv inreq_0_1111112111⟩
theorem lookupFstatussasstatus_0_11111121111_ok : RuleInv lookupFstatussasstatus_0_11111121111 (L0 _) := ⟨by rule_triv lookupFstatussasstatus_0_11111121111⟩
theorem lookupFstatussasstatus_1_11111121111_ok : RuleInv lookupFstatussasstatus_1_11111121111 (L0 _) := ⟨by rule_triv lookupFstatussasstatus_1_11111121111⟩
theorem ifstatusinit_0_111111211111_ok : RuleInv ifstatusinit_0_111111211111 (L0 _) := ⟨by rule_triv ifstatusinit_0_111111211111⟩
theorem ifstatusinit_1_111111211111_ok : RuleInv ifstatusinit_1_111111211111 (L0 _) := ⟨by rule_triv ifstatusinit_1_111111211111⟩
theorem ifreqleft_0_1111112111111_ok : RuleInv ifreqleft_0_1111112111111 (L0 _) := ⟨by rule_triv ifreqleft_0_1111112111111⟩
theorem ifreqleft_1_1111112111111_ok : RuleInv ifreqleft_1_1111112111111 (L0 _) := ⟨by rule_triv ifreqleft_1_1111112111111⟩
theorem eventInitDevices_0_11111121111111_ok : RuleInv eventInitDevices_0_11111121111111 (L0 _) := ⟨by rule_triv eventInitDevices_0_11111121111111⟩
theorem insertFstatussreq_0_111111211111111_ok : RuleInv insertFstatussreq_0_111111211111111 (L0 _) := ⟨by rule_triv insertFstatussreq_0_111111211111111⟩
theorem unlocks_0_1111112111111111_ok : RuleInv unlocks_0_1111112111111111 (L0 _) := ⟨by rule_triv unlocks_0_1111112111111111⟩
theorem p_0_11111121111111111_ok : RuleInv p_0_11111121111111111 (L0 _) := ⟨by rule_triv p_0_11111121111111111⟩
theorem ifreqright_0_11111121111112_ok : RuleInv ifreqright_0_11111121111112 (L0 _) := ⟨by rule_triv ifreqright_0_11111121111112⟩
theorem ifreqright_1_11111121111112_ok : RuleInv ifreqright_1_11111121111112 (L0 _) := ⟨by rule_triv ifreqright_1_11111121111112⟩
theorem eventInitDevices_0_111111211111121_ok : RuleInv eventInitDevices_0_111111211111121 (L0 _) := ⟨by rule_triv eventInitDevices_0_111111211111121⟩
theorem insertFstatussreq_0_1111112111111211_ok : RuleInv insertFstatussreq_0_1111112111111211 (L0 _) := ⟨by rule_triv insertFstatussreq_0_1111112111111211⟩
theorem unlocks_0_11111121111112111_ok : RuleInv unlocks_0_11111121111112111 (L0 _) := ⟨by rule_triv unlocks_0_11111121111112111⟩
theorem p_0_111111211111121111_ok : RuleInv p_0_111111211111121111 (L0 _) := ⟨by rule_triv p_0_111111211111121111⟩
theorem p_0_111111211111122_ok : RuleInv p_0_111111211111122 (L0 _) := ⟨by rule_triv p_0_111111211111122⟩
theorem p_0_1111112111112_ok : RuleInv p_0_1111112111112 (L0 _) := ⟨by rule_triv p_0_1111112111112⟩
theorem p_0_111111211112_ok : RuleInv p_0_111111211112 (L0 _) := ⟨by rule_triv p_0_111111211112⟩
theorem p_0_111111212_ok : RuleInv p_0_111111212 (L0 _) := ⟨by sapic_pass p_0_111111212⟩
theorem p_1_111111212_ok : RuleInv p_1_111111212 (L0 _) := ⟨by sapic_pass p_1_111111212⟩
theorem locks_0_1111112121_ok : RuleInv locks_0_1111112121 (L0 _) := ⟨by sapic_pass locks_0_1111112121⟩
theorem lookupFstatussasstatus_1_111111212111_ok : RuleInv lookupFstatussasstatus_1_111111212111 (L0 _) := ⟨by rule_triv lookupFstatussasstatus_1_111111212111⟩
theorem ifstatusleft_1_1111112121111_ok : RuleInv ifstatusleft_1_1111112121111 (L0 _) := ⟨by sapic_pass ifstatusleft_1_1111112121111⟩
theorem eventAccessx_0_11111121211111_ok : RuleInv eventAccessx_0_11111121211111 (L0 _) := ⟨by sapic_pass eventAccessx_0_11111121211111⟩
theorem unlocks_0_1111112121111111_ok : RuleInv unlocks_0_1111112121111111 (L0 _) := ⟨by rule_triv unlocks_0_1111112121111111⟩
theorem p_0_11111121211111111_ok : RuleInv p_0_11111121211111111 (L0 _) := ⟨by rule_triv p_0_11111121211111111⟩
theorem ifstatusright_1_11111121211112_ok : RuleInv ifstatusright_1_11111121211112 (L0 _) := ⟨by rule_triv ifstatusright_1_11111121211112⟩
theorem eventAccessy_0_111111212111121_ok : RuleInv eventAccessy_0_111111212111121 (L0 _) := ⟨by sapic_pass eventAccessy_0_111111212111121⟩
theorem unlocks_0_11111121211112111_ok : RuleInv unlocks_0_11111121211112111 (L0 _) := ⟨by rule_triv unlocks_0_11111121211112111⟩
theorem p_0_111111212111121111_ok : RuleInv p_0_111111212111121111 (L0 _) := ⟨by rule_triv p_0_111111212111121111⟩
theorem unlocks_0_111111212111122_ok : RuleInv unlocks_0_111111212111122 (L0 _) := ⟨by rule_triv unlocks_0_111111212111122⟩
theorem p_0_1111112121111221_ok : RuleInv p_0_1111112121111221 (L0 _) := ⟨by rule_triv p_0_1111112121111221⟩
theorem p_0_1111112121112_ok : RuleInv p_0_1111112121112 (L0 _) := ⟨by rule_triv p_0_1111112121112⟩
theorem p_0_11112_ok : RuleInv p_0_11112 (L0 _) := ⟨by sapic_pass p_0_11112⟩
theorem p_1_11112_ok : RuleInv p_1_11112 (L0 _) := ⟨by sapic_pass p_1_11112⟩
theorem User_0_111121_ok : RuleInv User_0_111121 (L0 _) := ⟨by sapic_pass User_0_111121⟩
theorem p_0_11112111111_ok : RuleInv p_0_11112111111 (L0 _) := ⟨by rule_triv p_0_11112111111⟩

/-! ### The device key and its cell -/

/-- `new sk`: a secret key, with the usage `devUsage sk`. -/
theorem newsk_ok : RuleInvR P newsk_0_1 (fun _ _ => (fun _ => Label.secret, fun x => devUsage x)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, newsk_0_1, ActInv.inv], fun tr' hle _ _ _ => ⟨?_, by simp [newsk_0_1]⟩⟩
  rule_concs newsk_0_1
  exact lift3 hle (hfr 0 (by decide))⟩

/-- `insert <'F_status', s>, 'init'`: the premise `State_111(s, sk)` is stored, so `s` is the cell of
    `sk`. -/
theorem insinit_ok : RuleInvR P insertFstatussinit_0_111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst _
  have h1 : skOk σ.«sk.1» tr := hprems _ (List.mem_cons_self ..)
  have hc : Cell σ.«s.1» σ.«sk.1» tr.erase := by
    obtain ⟨i, hi⟩ := insertFstatussinit_0_111.storedPrem_0 hlen hst
    exact ⟨i, hi⟩
  refine ⟨by simp [eventInv_mkInstance, insertFstatussinit_0_111, ActInv.inv], fun tr' hle _ _ _ =>
    ⟨?_, by simp [insertFstatussinit_0_111]⟩⟩
  -- (`rule_concs` is slow on this rule: the conclusion by hand)
  intro c hc'
  simp only [insertFstatussinit_0_111, List.mem_singleton] at hc'
  subst hc'
  show devOk σ.«s.1» σ.«sk.1» tr'
  exact ⟨skOk_later hle h1, Stored.later (Trace.erase.mono _ _ hle) hc⟩⟩

/-- `out(pk(sk))`. -/
theorem outpk_ok : RuleInv outpksk_0_1111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : devOk σ.«s.1» σ.«sk.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outpksk_0_1111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outpksk_0_1111111
    trivial
  · intro o ho
    simp only [outpksk_0_1111111, List.mem_singleton] at ho
    subst ho
    rw [ep]
    exact pk_publishable (skOk_later hle h1.1).1⟩

/-! ### The second section: decryption and output -/

/-- **`in(aenc(<x, y>, pk(sk)))`**: the attacker built the pair (both publishable), or it is an honest
    encryption under `sk`, a user's pair (`lm`, `rm`), whose labels the user's stored state gives. -/
theorem inaenc_ok : RuleInv inaencxypksk_0_11111121211 (L0 _) := ⟨by
  intro σ hs fr tr _ hinv _ _ hprems
  have h1 : devOk σ.«s.1» σ.«sk.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In (aenc(⟪σ.«x.1», σ.«y.1»⟫, pk(σ.«sk.1»)))))
    (by simp [inaencxypksk_0_11111121211])
  simp only [Prem.fact, stateInv_In, ea, ep] at h2
  refine ⟨by simp [eventInv_mkInstance, inaencxypksk_0_11111121211, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [inaencxypksk_0_11111121211]⟩⟩
  rule_concs inaencxypksk_0_11111121211
  refine ⟨devOk_later hle h1, accOk_later hle ?_⟩
  obtain ⟨hmi, he⟩ := aenc_inv h2
  rcases he with ⟨-, hpred⟩ | hpm
  · rw [skOk_usage h1.1] at hpred
    obtain ⟨lm, rm, s', he, i, hi⟩ := hpred σ.«sk.1» rfl
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    have hu : skOk σ.«sk.1» (tr.prefix i) ∧ lmOk σ.«sk.1» σ.«x.1» (tr.prefix i) ∧ rmOk σ.«sk.1» σ.«y.1» (tr.prefix i) :=
      stored_inv hinv hi
    exact .inr ⟨lmOk_later (Trace.prefix_le tr i) hu.2.1, rmOk_later (Trace.prefix_le tr i) hu.2.2⟩
  · have hp := tuple_args_publishable sig_known rfl hpm (by simp)
    exact .inl ⟨hp σ.«x.1» (by simp), hp σ.«y.1» (by simp)⟩⟩

/-- `lookup <'F_status', s> as status`: the lookup is logged. -/
theorem lookup_ok : RuleInv lookupFstatussasstatus_0_111111212111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : devOk σ.«s.1» σ.«sk.1» tr ∧ accOk σ.«sk.1» σ.«x.1» σ.«y.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, lookupFstatussasstatus_0_111111212111, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [lookupFstatussasstatus_0_111111212111]⟩⟩
  rule_concs lookupFstatussasstatus_0_111111212111
  exact ⟨devOk_later hle h1.1, accOk_later hle h1.2,
    actionAt_of_logged hlog (a := Action.IsIn ⟪pub "F_status", σ.«s.1»⟫ σ.«status.2»)
      (by simp [lookupFstatussasstatus_0_111111212111])⟩⟩

/-- **`if status = 'left'`** (`predicate_eq`): the lookup read `'left'`, the value of the last
    `Insert(<'F_status', s>, 'left')` (`set_in`). -/
theorem ifleft_ok : RuleInvR P ifstatusleft_0_1111112121111 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : devOk σ.«s.1» σ.«sk.1» tr ∧ accOk σ.«sk.1» σ.«x.1» σ.«y.1» tr ∧ Looked σ.«s.1» σ.«status.2» tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifstatusleft_0_1111112121111, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifstatusleft_0_1111112121111]⟩⟩
  rule_concs ifstatusleft_0_1111112121111
  have he : σ.«status.2» = pub "left" :=
    hP.2 _ _ _ (actionAt_of_loggedAt hlog (by simp [ifstatusleft_0_1111112121111]))
  obtain ⟨i, hi⟩ := h1.2.2.later (Trace.erase.mono _ _ hle)
  obtain ⟨t2, ⟨h2, -⟩, -⟩ := hP.1 _ _ _ hi
  rw [he] at h2
  exact ⟨devOk_later hle h1.1, accOk_later hle h1.2.1, ⟨t2, h2⟩⟩⟩

/-- `if status = 'right'` (`predicate_eq`, `set_in`). -/
theorem ifright_ok : RuleInvR P ifstatusright_0_11111121211112 (LR _) := ⟨by
  intro σ hs fr tr _ hinv _ _ _ hprems _ _
  have h1 : devOk σ.«s.1» σ.«sk.1» tr ∧ accOk σ.«sk.1» σ.«x.1» σ.«y.1» tr ∧ Looked σ.«s.1» σ.«status.2» tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, ifstatusright_0_11111121211112, ActInv.inv], fun tr' hle hinv' hlog hP =>
    ⟨?_, by simp [ifstatusright_0_11111121211112]⟩⟩
  rule_concs ifstatusright_0_11111121211112
  have he : σ.«status.2» = pub "right" :=
    hP.2 _ _ _ (actionAt_of_loggedAt hlog (by simp [ifstatusright_0_11111121211112]))
  obtain ⟨i, hi⟩ := h1.2.2.later (Trace.erase.mono _ _ hle)
  obtain ⟨t2, ⟨h2, -⟩, -⟩ := hP.1 _ _ _ hi
  rw [he] at h2
  exact ⟨devOk_later hle h1.1, accOk_later hle h1.2.1, ⟨t2, h2⟩⟩⟩

/-- **`out(x)`** after the cell of `sk` was set to `'left'`: `x` is publishable, or a user's `lm` under
    `sk`, whose label is then corrupt. -/
theorem outx_ok : RuleInv outx_0_111111212111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : devOk σ.«s.1» σ.«sk.1» tr ∧ accOk σ.«sk.1» σ.«x.1» σ.«y.1» tr ∧ SetTo σ.«s.1» (pub "left") tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outx_0_111111212111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outx_0_111111212111111
    trivial
  · intro o ho
    simp only [outx_0_111111212111111, List.mem_singleton] at ho
    subst ho
    have hle' := Trace.erase.mono _ _ hle
    rcases accOk_later hle h1.2.1 with ⟨hx, -⟩ | ⟨⟨hxi, hxl⟩, -⟩
    · exact hx
    · exact pub_of_corrupt hxi hxl ⟨σ.«s.1», h1.2.2.later hle', Stored.later hle' h1.1.2⟩⟩

/-- `out(y)` after the cell was set to `'right'`. -/
theorem outy_ok : RuleInv outy_0_1111112121111211 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : devOk σ.«s.1» σ.«sk.1» tr ∧ accOk σ.«sk.1» σ.«x.1» σ.«y.1» tr ∧ SetTo σ.«s.1» (pub "right") tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outy_0_1111112121111211, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outy_0_1111112121111211
    trivial
  · intro o ho
    simp only [outy_0_1111112121111211, List.mem_singleton] at ho
    subst ho
    have hle' := Trace.erase.mono _ _ hle
    rcases accOk_later hle h1.2.1 with ⟨-, hy⟩ | ⟨-, ⟨hyi, hyl⟩⟩
    · exact hy
    · exact pub_of_corrupt hyi hyl ⟨σ.«s.1», h1.2.2.later hle', Stored.later hle' h1.1.2⟩⟩

/-! ### The user -/

/-- `new lm`: label `lmLab sk`. -/
theorem newlm_ok : RuleInv newlm_0_1111211 (fun σ _ => (fun _ => lmLab σ.«sk.1», Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 : devOk σ.«s.1» σ.«sk.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newlm_0_1111211, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newlm_0_1111211]⟩⟩
  rule_concs newlm_0_1111211
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨skOk_later hle h1.1, hi, hl⟩⟩

/-- `new rm`: label `rmLab sk`. -/
theorem newrm_ok : RuleInv newrm_0_11112111 (fun σ _ => (fun _ => rmLab σ.«sk.1», Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h1 : skOk σ.«sk.1» tr ∧ lmOk σ.«sk.1» σ.«lm.1» tr := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, newrm_0_11112111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newrm_0_11112111]⟩⟩
  rule_concs newrm_0_11112111
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨skOk_later hle h1.1, lmOk_later hle h1.2, hi, hl⟩⟩

/-- `event Exclusive(lm, rm)`: the user's pair under `sk`; its state `State_111121111(lm, rm, s, sk)` is
    stored. -/
theorem excl_ok : RuleInvR P eventExclusivelmrm_0_111121111 (LR _) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst _
  have h1 : skOk σ.«sk.1» tr ∧ lmOk σ.«sk.1» σ.«lm.1» tr ∧ rmOk σ.«sk.1» σ.«rm.1» tr := hprems _ (List.mem_cons_self ..)
  have hs1 : Stored tr.erase (Fact.State_111121111 σ.«lm.1» σ.«rm.1» σ.«s.1» σ.«sk.1») :=
    eventExclusivelmrm_0_111121111.storedPrem_0 hlen hst
  refine ⟨eventInv_mkInstance.2 fun a ha => ?_, fun tr' hle _ _ _ => ⟨?_, by simp [eventExclusivelmrm_0_111121111]⟩⟩
  · simp only [eventExclusivelmrm_0_111121111, List.mem_singleton] at ha
    subst ha
    exact ⟨σ.«sk.1», h1.2.1, h1.2.2⟩
  · rule_concs eventExclusivelmrm_0_111121111
    exact ⟨skOk_later hle h1.1, lmOk_later hle h1.2.1, rmOk_later hle h1.2.2, Stored.later (Trace.erase.mono _ _ hle) hs1⟩⟩

/-- **`out(aenc(<lm, rm>, pk(sk)))`**: an honest encryption under `sk`, of the user's pair. -/
theorem outaenc_ok : RuleInv outaenclmrmpksk_0_1111211111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : skOk σ.«sk.1» tr ∧ lmOk σ.«sk.1» σ.«lm.1» tr ∧ rmOk σ.«sk.1» σ.«rm.1» tr ∧
      Stored tr.erase (Fact.State_111121111 σ.«lm.1» σ.«rm.1» σ.«s.1» σ.«sk.1») := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, outaenclmrmpksk_0_1111211111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outaenclmrmpksk_0_1111211111
    trivial
  · intro o ho
    simp only [outaenclmrmpksk_0_1111211111, List.mem_singleton] at ho
    subst ho
    rw [ea, ep]
    have hk := skOk_later hle h1.1
    have hl := lmOk_later hle h1.2.1
    have hr := rmOk_later hle h1.2.2.1
    have hmi : ⟪σ.«lm.1», σ.«rm.1»⟫.Invariant tr' := tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hl.1, hr.1⟩)
    refine aenc_publishable hmi hk.1 (Bytes.wellFormed_of_invariant _ _ hk.1) (.inl ⟨?_, ?_⟩)
    · rw [hk.2.1]; exact Label.canFlow_secret _ _
    · show AppPreds.encPred _ _ _
      rw [skOk_usage hk]
      intro k hu
      obtain rfl := devUsage_inj hu
      exact ⟨σ.«lm.1», σ.«rm.1», σ.«s.1», rfl, Stored.later (Trace.erase.mono _ _ hle) h1.2.2.2⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvR P r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Init_ok.toR⟩
  · exact ⟨_, p_0__ok.toR⟩
  · exact ⟨_, p_1__ok.toR⟩
  · exact ⟨_, newsk_ok⟩
  · exact ⟨_, news_0_11_ok.toR⟩
  · exact ⟨_, insinit_ok⟩
  · exact ⟨_, p_0_1111_ok.toR⟩
  · exact ⟨_, Device_0_11111_ok.toR⟩
  · exact ⟨_, p_0_111111_ok.toR⟩
  · exact ⟨_, outpk_ok.toR⟩
  · exact ⟨_, p_0_11111111_ok.toR⟩
  · exact ⟨_, p_0_1111112_ok.toR⟩
  · exact ⟨_, p_1_1111112_ok.toR⟩
  · exact ⟨_, p_0_11111121_ok.toR⟩
  · exact ⟨_, locks_0_111111211_ok.toR⟩
  · exact ⟨_, inreq_0_1111112111_ok.toR⟩
  · exact ⟨_, lookupFstatussasstatus_0_11111121111_ok.toR⟩
  · exact ⟨_, lookupFstatussasstatus_1_11111121111_ok.toR⟩
  · exact ⟨_, ifstatusinit_0_111111211111_ok.toR⟩
  · exact ⟨_, ifstatusinit_1_111111211111_ok.toR⟩
  · exact ⟨_, ifreqleft_0_1111112111111_ok.toR⟩
  · exact ⟨_, ifreqleft_1_1111112111111_ok.toR⟩
  · exact ⟨_, eventInitDevices_0_11111121111111_ok.toR⟩
  · exact ⟨_, insertFstatussreq_0_111111211111111_ok.toR⟩
  · exact ⟨_, unlocks_0_1111112111111111_ok.toR⟩
  · exact ⟨_, p_0_11111121111111111_ok.toR⟩
  · exact ⟨_, ifreqright_0_11111121111112_ok.toR⟩
  · exact ⟨_, ifreqright_1_11111121111112_ok.toR⟩
  · exact ⟨_, eventInitDevices_0_111111211111121_ok.toR⟩
  · exact ⟨_, insertFstatussreq_0_1111112111111211_ok.toR⟩
  · exact ⟨_, unlocks_0_11111121111112111_ok.toR⟩
  · exact ⟨_, p_0_111111211111121111_ok.toR⟩
  · exact ⟨_, p_0_111111211111122_ok.toR⟩
  · exact ⟨_, p_0_1111112111112_ok.toR⟩
  · exact ⟨_, p_0_111111211112_ok.toR⟩
  · exact ⟨_, p_0_111111212_ok.toR⟩
  · exact ⟨_, p_1_111111212_ok.toR⟩
  · exact ⟨_, locks_0_1111112121_ok.toR⟩
  · exact ⟨_, inaenc_ok.toR⟩
  · exact ⟨_, lookup_ok.toR⟩
  · exact ⟨_, lookupFstatussasstatus_1_111111212111_ok.toR⟩
  · exact ⟨_, ifleft_ok⟩
  · exact ⟨_, ifstatusleft_1_1111112121111_ok.toR⟩
  · exact ⟨_, eventAccessx_0_11111121211111_ok.toR⟩
  · exact ⟨_, outx_ok.toR⟩
  · exact ⟨_, unlocks_0_1111112121111111_ok.toR⟩
  · exact ⟨_, p_0_11111121211111111_ok.toR⟩
  · exact ⟨_, ifright_ok⟩
  · exact ⟨_, ifstatusright_1_11111121211112_ok.toR⟩
  · exact ⟨_, eventAccessy_0_111111212111121_ok.toR⟩
  · exact ⟨_, outy_ok.toR⟩
  · exact ⟨_, unlocks_0_11111121211112111_ok.toR⟩
  · exact ⟨_, p_0_111111212111121111_ok.toR⟩
  · exact ⟨_, unlocks_0_111111212111122_ok.toR⟩
  · exact ⟨_, p_0_1111112121111221_ok.toR⟩
  · exact ⟨_, p_0_1111112121112_ok.toR⟩
  · exact ⟨_, p_0_11112_ok.toR⟩
  · exact ⟨_, p_1_11112_ok.toR⟩
  · exact ⟨_, User_0_111121_ok.toR⟩
  · exact ⟨_, newlm_ok.toR⟩
  · exact ⟨_, newrm_ok.toR⟩
  · exact ⟨_, excl_ok⟩
  · exact ⟨_, outaenc_ok.toR⟩
  · exact ⟨_, p_0_11112111111_ok.toR⟩


/-! ## The locks: the cell is set once -/

namespace LkKit

attribute [local simp] Init p_0_ p_1_ newsk_0_1 news_0_11 insertFstatussinit_0_111 p_0_1111 Device_0_11111 p_0_111111
  outpksk_0_1111111 p_0_11111111 p_0_1111112 p_1_1111112 p_0_11111121 locks_0_111111211 inreq_0_1111112111
  lookupFstatussasstatus_0_11111121111 lookupFstatussasstatus_1_11111121111 ifstatusinit_0_111111211111
  ifstatusinit_1_111111211111 ifreqleft_0_1111112111111 ifreqleft_1_1111112111111 eventInitDevices_0_11111121111111
  insertFstatussreq_0_111111211111111 unlocks_0_1111112111111111 p_0_11111121111111111 ifreqright_0_11111121111112
  ifreqright_1_11111121111112 eventInitDevices_0_111111211111121 insertFstatussreq_0_1111112111111211
  unlocks_0_11111121111112111 p_0_111111211111121111 p_0_111111211111122 p_0_1111112111112 p_0_111111211112
  p_0_111111212 p_1_111111212 locks_0_1111112121 inaencxypksk_0_11111121211 lookupFstatussasstatus_0_111111212111
  lookupFstatussasstatus_1_111111212111 ifstatusleft_0_1111112121111 ifstatusleft_1_1111112121111
  eventAccessx_0_11111121211111 outx_0_111111212111111 unlocks_0_1111112121111111 p_0_11111121211111111
  ifstatusright_0_11111121211112 ifstatusright_1_11111121211112 eventAccessy_0_111111212111121
  outy_0_1111112121111211 unlocks_0_11111121211112111 p_0_111111212111121111 unlocks_0_111111212111122
  p_0_1111112121111221 p_0_1111112121112 p_0_11112 p_1_11112 User_0_111121 newlm_0_1111211 newrm_0_11112111
  eventExclusivelmrm_0_111121111 outaenclmrmpksk_0_1111211111 p_0_11112111111

set_option hygiene false in
/-- `back h => p σ hs h' e hu`: the step `h'` that stored the state fact (premise 0) consumed by step
    `h`, the equalities `e` of its terms with `h`'s, and the position `hu` of the stored fact. -/
local macro "back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, $hlt, _hstu⟩ := Tamarin.SapicR.prem0_stored $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111112 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_11111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111 hes _hstu
  clear _hstu))

/-- **A first-section insert step** at position `j`, with lock value `l`, cell `s` and value `v`, in the
    `'left'` or the `'right'` branch. -/
def InsS (es : List (Entry Fact Action)) (j : Nat) (l s v : Bytes) : Prop :=
  (∃ p σ hs, StepAt rules es p insertFstatussreq_0_111111211111111 σ hs ∧ p.length = j ∧
      σ.lock = l ∧ σ.«s.1» = s ∧ σ.«req.1» = v) ∨
  (∃ p σ hs, StepAt rules es p insertFstatussreq_0_1111112111111211 σ hs ∧ p.length = j ∧
      σ.lock = l ∧ σ.«s.1» = s ∧ σ.«req.1» = v)

section Steps

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- **A first-section insert, back to its lookup and its lock**: the section locked `s`
    (`Lock_0('0', l, s)`), looked up `'init'` (the `if` logged `Pred_Eq(status, 'init')`), and the value
    is the requested `'left'` or `'right'` (`Pred_Eq(req, ·)`). -/
theorem ins_back (hr : Restrictions (build es)) {j : Nat} {l s v : Bytes} (h : InsS es j l s v) :
    ∃ a k, a < k ∧ k < j ∧
      ActionAt (build es) a (LAction.user (Action.Lock_0 (pub "0") l s)) ∧
      ActionAt (build es) a (LAction.user (Action.Lock (pub "0") l s)) ∧
      ActionAt (build es) k (LAction.user (Action.IsIn ⟪pub "F_status", s⟫ (pub "init"))) ∧
      (v = pub "left" ∨ v = pub "right") := by
  rcases h with ⟨p, σ, hs, h, rfl, rfl, rfl, rfl⟩ | ⟨p, σ, hs, h, rfl, rfl, rfl, rfl⟩
  · back h => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    back h3 => p4 σ4 hs4 h4 e4 l4
    back h4 => p5 σ5 hs5 h5 e5 l5
    back h5 => p6 σ6 hs6 h6 e6 l6
    have hreq : σ2.«req.1» = pub "left" :=
      hr.2.2.1 _ _ _ (act_of_step trace_disjoint h2 (a := Action.Pred_Eq σ2.«req.1» (pub "left")) (by simp))
    have hst : σ3.«status.1» = pub "init" :=
      hr.2.2.1 _ _ _ (act_of_step trace_disjoint h3 (a := Action.Pred_Eq σ3.«status.1» (pub "init")) (by simp))
    have hk := act_of_step trace_disjoint h4 (a := Action.IsIn ⟪pub "F_status", σ4.«s.1»⟫ σ4.«status.1») (by simp)
    have ha0 := act_of_step trace_disjoint h6 (a := Action.Lock_0 (pub "0")
      (locks_0_111111211.lock (freshVec p6.length locks_0_111111211.nFresh)) σ6.«s.1») (by simp)
    have ha1 := act_of_step trace_disjoint h6 (a := Action.Lock (pub "0")
      (locks_0_111111211.lock (freshVec p6.length locks_0_111111211.nFresh)) σ6.«s.1») (by simp)
    rw [e6.1, e6.2.1, e5.1, e5.2.2.1, e4.1, e4.2.2.1, e3.1, e3.2.2.1, e2.1, e2.2.2.1, e1.1, e1.2.2.1] at ha0 ha1
    rw [e4.2.2.1, e4.2.2.2.2, hst, e3.2.2.1, e2.2.2.1, e1.2.2.1] at hk
    refine ⟨_, _, ?_, ?_, ha0, ha1, hk, .inl (by rw [← e1.2.1, ← e2.2.1, hreq])⟩ <;>
      simp at l1 l2 l3 l4 l5 l6 ⊢ <;> omega
  · back h => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    back h3 => p4 σ4 hs4 h4 e4 l4
    back h4 => p5 σ5 hs5 h5 e5 l5
    back h5 => p6 σ6 hs6 h6 e6 l6
    back h6 => p7 σ7 hs7 h7 e7 l7
    have hreq : σ2.«req.1» = pub "right" :=
      hr.2.2.1 _ _ _ (act_of_step trace_disjoint h2 (a := Action.Pred_Eq σ2.«req.1» (pub "right")) (by simp))
    have hst : σ4.«status.1» = pub "init" :=
      hr.2.2.1 _ _ _ (act_of_step trace_disjoint h4 (a := Action.Pred_Eq σ4.«status.1» (pub "init")) (by simp))
    have hk := act_of_step trace_disjoint h5 (a := Action.IsIn ⟪pub "F_status", σ5.«s.1»⟫ σ5.«status.1») (by simp)
    have ha0 := act_of_step trace_disjoint h7 (a := Action.Lock_0 (pub "0")
      (locks_0_111111211.lock (freshVec p7.length locks_0_111111211.nFresh)) σ7.«s.1») (by simp)
    have ha1 := act_of_step trace_disjoint h7 (a := Action.Lock (pub "0")
      (locks_0_111111211.lock (freshVec p7.length locks_0_111111211.nFresh)) σ7.«s.1») (by simp)
    rw [e7.1, e7.2.1, e6.1, e6.2.2.1, e5.1, e5.2.2.1, e4.1, e4.2.2.1, e3.1, e3.2.2.1, e2.1, e2.2.2.1, e1.1,
      e1.2.2.1] at ha0 ha1
    rw [e5.2.2.1, e5.2.2.2.2, hst, e4.2.2.1, e3.2.2.1, e2.2.2.1, e1.2.2.1] at hk
    refine ⟨_, _, ?_, ?_, ha0, ha1, hk, .inr (by rw [← e1.2.1, ← e2.2.1, hreq])⟩ <;>
      simp at l1 l2 l3 l4 l5 l6 l7 ⊢ <;> omega

/-- **One insert per section**: two first-section inserts with the same lock value are one step. In
    one branch, the insert step is unique (`unique_lock`); the two branches consume the same state
    (`State_1111112111111`, one per lock value) with `Pred_Eq(req, 'left')`, resp.
    `Pred_Not_Eq(req, 'left')`. -/
theorem ins_unique (hr : Restrictions (build es)) (hl : LinearE es) {j j' : Nat} {l s v s' v' : Bytes}
    (h : InsS es j l s v) (h' : InsS es j' l s' v') : j = j' := by
  -- the left branch, back to the state consumed by `if req = 'left'`
  have left : ∀ {p : List (Entry Fact Action)} {σ : insertFstatussreq_0_111111211111111.Vars} {hs : List Nat},
      StepAt rules es p insertFstatussreq_0_111111211111111 σ hs →
      ∃ (u : Nat) (r : Bytes), es[u]? = some (Entry.st (LFact.user (Fact.State_1111112111111 σ.lock r σ.«s.1» σ.«sk.1» σ.«status.1»))) ∧
        r = pub "left" := by
    intro p σ hs h
    back h => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    obtain ⟨u, -, hu⟩ := prem0_stored h2 rfl
    have hreq : σ2.«req.1» = pub "left" :=
      hr.2.2.1 _ _ _ (act_of_step trace_disjoint h2 (a := Action.Pred_Eq σ2.«req.1» (pub "left")) (by simp))
    refine ⟨u, σ2.«req.1», ?_, hreq⟩
    simp only [ifreqleft_0_1111112111111, Prem.fact] at hu
    rw [e2.1, e1.1, e2.2.2.1, e1.2.2.1, e2.2.2.2.1, e1.2.2.2.1, e2.2.2.2.2, e1.2.2.2.2] at hu
    exact hu
  -- the right branch, back to the state consumed by the `else` of `if req = 'left'`
  have right : ∀ {p : List (Entry Fact Action)} {σ : insertFstatussreq_0_1111112111111211.Vars} {hs : List Nat},
      StepAt rules es p insertFstatussreq_0_1111112111111211 σ hs →
      ∃ (u : Nat) (r : Bytes), es[u]? = some (Entry.st (LFact.user (Fact.State_1111112111111 σ.lock r σ.«s.1» σ.«sk.1» σ.«status.1»))) ∧
        r ≠ pub "left" := by
    intro p σ hs h
    back h => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    obtain ⟨u, -, hu⟩ := prem0_stored h3 rfl
    have hreq : ¬ σ3.«req.1» = pub "left" :=
      hr.2.2.2.1 _ _ _ (act_of_step trace_disjoint h3 (a := Action.Pred_Not_Eq σ3.«req.1» (pub "left")) (by simp))
    refine ⟨u, σ3.«req.1», ?_, hreq⟩
    simp only [ifreqleft_1_1111112111111, Prem.fact] at hu
    rw [e3.1, e2.1, e1.1, e3.2.2.1, e2.2.2.1, e1.2.2.1, e3.2.2.2.1, e2.2.2.2.1, e1.2.2.2.1, e3.2.2.2.2, e2.2.2.2.2,
      e1.2.2.2.2] at hu
    exact hu
  have cross : ∀ {p : List (Entry Fact Action)} {σ : insertFstatussreq_0_111111211111111.Vars} {hs : List Nat}
      {p' : List (Entry Fact Action)} {σ' : insertFstatussreq_0_1111112111111211.Vars} {hs' : List Nat},
      StepAt rules es p insertFstatussreq_0_111111211111111 σ hs →
      StepAt rules es p' insertFstatussreq_0_1111112111111211 σ' hs' → σ.lock = σ'.lock → False := by
    intro p σ hs p' σ' hs' h h' hk
    obtain ⟨u, r, hu, hr1⟩ := left h
    obtain ⟨u', r', hu', hr2⟩ := right h'
    rw [← hk] at hu'
    obtain rfl := same_State_1111112111111_0 hes hl hu hu'
    rw [hu] at hu'
    simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.State_1111112111111.injEq] at hu'
    exact hr2 (hu'.2.1 ▸ hr1)
  rcases h with ⟨p, σ, hs, h, rfl, rfl, -, -⟩ | ⟨p, σ, hs, h, rfl, rfl, -, -⟩ <;>
  rcases h' with ⟨p', σ', hs', h', rfl, hl2, -, -⟩ | ⟨p', σ', hs', h', rfl, hl2, -, -⟩
  · exact insertFstatussreq_0_111111211111111.unique_lock hes hl h h' hl2.symm
  · exact (cross h h' hl2.symm).elim
  · exact (cross h' h hl2).elim
  · exact insertFstatussreq_0_1111112111111211.unique_lock hes hl h h' hl2.symm

/-- **A first-section unlock comes after the section's insert**: the unlock step consumed the state
    that the insert stored. -/
theorem unlock_back {u : Nat} {pk l x : Bytes} (hU : ActionAt (build es) u (LAction.user (Action.Unlock_0 pk l x))) :
    ∃ j v, j < u ∧ InsS es j l x v := by
  obtain ⟨pU, rU, σU, hsU, hU', rfl, hmU⟩ := step_of trace_disjoint hes hU
  rule_cases mem_rules hU'.mem at hmU
  all_goals
    simp only [unlocks_0_1111112111111111, unlocks_0_11111121111112111, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, false_or, Action.Unlock_0.injEq] at hmU
    obtain ⟨-, rfl, rfl⟩ := hmU
    back hU' => p1 σ1 hs1 h1 e1 l1
  · exact ⟨_, _, by simp at l1 ⊢; omega, .inl ⟨p1, σ1, hs1, h1, rfl, e1.1, e1.2.2.1, rfl⟩⟩
  · exact ⟨_, _, by simp at l1 ⊢; omega, .inr ⟨p1, σ1, hs1, h1, rfl, e1.1, e1.2.2.1, rfl⟩⟩

/-- **The steps that insert into a cell**: its creation (`'init'`), or a first-section insert. -/
theorem insert_cases {j : Nat} {s v : Bytes}
    (h : ActionAt (build es) j (LAction.user (Action.Insert ⟪pub "F_status", s⟫ v))) :
    (∃ pc σc hsc, StepAt rules es pc insertFstatussinit_0_111 σc hsc ∧ pc.length = j ∧ σc.«s.1» = s ∧
      v = pub "init") ∨ ∃ l, InsS es j l s v := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes h
  rule_cases mem_rules hS.mem at hm
  all_goals
    simp only [insertFstatussinit_0_111, insertFstatussreq_0_111111211111111, insertFstatussreq_0_1111112111111211,
      List.mem_singleton, Action.Insert.injEq, pair_inj, true_and] at hm
  · exact .inl ⟨pS, σS, hsS, hS, by simp, hm.1.symm, hm.2⟩
  · exact .inr ⟨_, .inl ⟨pS, σS, hsS, hS, by simp, rfl, hm.1.symm, hm.2.symm⟩⟩
  · exact .inr ⟨_, .inr ⟨pS, σS, hsS, hS, by simp, rfl, hm.1.symm, hm.2.symm⟩⟩

/-- **A cell is created before every first-section lock on it** (`insert <'F_status', s>, 'init'`
    comes before the device's sections). -/
theorem creation_before (hl : LinearE es) {pc : List (Entry Fact Action)} {σc : insertFstatussinit_0_111.Vars}
    {hsc : List Nat} (hc : StepAt rules es pc insertFstatussinit_0_111 σc hsc) {a : Nat} {pk l : Bytes}
    (ha : ActionAt (build es) a (LAction.user (Action.Lock_0 pk l σc.«s.1»))) : pc.length < a := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes ha
  rule_cases mem_rules hS.mem at hm
  simp only [locks_0_111111211, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.Lock_0.injEq] at hm
  back hS => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  back h5 => p6 σ6 hs6 h6 e6 l6
  back h6 => p7 σ7 hs7 h7 e7 l7
  have := insertFstatussinit_0_111.«unique_s.1» hes hl hc h7
    (hm.2.2.trans (e7.1.trans (e6.1.trans (e5.1.trans (e4.1.trans (e3.1.trans (e2.1.trans e1.1)))))).symm)
  simp at l1 l2 l3 l4 l5 l6 l7 ⊢; omega

/-- One step logs one `Lock` action. -/
theorem lock_same {a : Nat} {p l x p' l' x' : Bytes}
    (h1 : ActionAt (build es) a (LAction.user (Action.Lock p l x)))
    (h2 : ActionAt (build es) a (LAction.user (Action.Lock p' l' x'))) : p = p' ∧ l = l' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm1⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  rule_cases mem_rules hS.mem at hm1
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Lock.injEq,
      locks_0_111111211, locks_0_1111112121] at hm1 hm2
    obtain ⟨rfl, rfl, -⟩ := hm1
    obtain ⟨rfl, rfl, -⟩ := hm2
    exact ⟨rfl, rfl⟩

/-- One step logs one `Insert` action. -/
theorem insert_same {j : Nat} {x v x' v' : Bytes}
    (h1 : ActionAt (build es) j (LAction.user (Action.Insert x v)))
    (h2 : ActionAt (build es) j (LAction.user (Action.Insert x' v'))) : v = v' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm1⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  rule_cases mem_rules hS.mem at hm1
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Insert.injEq,
      insertFstatussinit_0_111, insertFstatussreq_0_111111211111111, insertFstatussreq_0_1111112111111211] at hm1 hm2
    rw [hm1.2, hm2.2]

/-- No step logs both a lookup and an insert. -/
theorem isIn_insert {k : Nat} {x v x' v' : Bytes}
    (h1 : ActionAt (build es) k (LAction.user (Action.IsIn x v)))
    (h2 : ActionAt (build es) k (LAction.user (Action.Insert x' v'))) : False := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm1⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  rule_cases mem_rules hS.mem at hm1
  all_goals simp at hm2

/-- **One cell per device key**: `State_111(s, k)` is stored once for each `k` (the origin kit). -/
theorem cell_unique (hl : LinearE es) {s1 s2 k : Bytes} (h1 : Cell s1 k (build es)) (h2 : Cell s2 k (build es)) :
    s1 = s2 := by
  obtain ⟨u1, hu1⟩ := h1
  obtain ⟨u2, hu2⟩ := h2
  have e1 := es_of_build_at trace_disjoint hu1
  have e2 := es_of_build_at trace_disjoint hu2
  obtain rfl := same_State_111_1 hes hl e1 e2
  rw [e1] at e2
  simp only [Option.some.injEq, Entry.st.injEq, LFact.user.injEq, Fact.State_111.injEq] at e2
  exact e2.1

/-- **A cell is set at most once**: of two inserts of values other than `'init'` into the cell of `s`,
    at `iA < iB`, the later section looked up `'init'` before the earlier insert (`set_in`: the last
    insert before a lookup of `'init'` is no section's insert, and the creation of the cell comes
    before every lock on it), so the two sections overlap, which `locking_0` excludes. -/
theorem set_once_lt (hr : Restrictions (build es)) (hl : LinearE es) {s vA vB : Bytes} {iA iB : Nat}
    (hA : ActionAt (build es) iA (LAction.user (Action.Insert ⟪pub "F_status", s⟫ vA)))
    (hB : ActionAt (build es) iB (LAction.user (Action.Insert ⟪pub "F_status", s⟫ vB)))
    (hvA : vA ≠ pub "init") (hvB : vB ≠ pub "init") (hlt : iA < iB) : False := by
  have L0 : Locking Action.Lock_0 Action.Lock Action.Unlock_0 Action.Unlock (build es) := hr.2.2.2.2.2.1
  rcases insert_cases hes hA with ⟨pc, σc, hsc, hc, -, -, rfl⟩ | ⟨lA, hIA⟩
  · exact hvA rfl
  rcases insert_cases hes hB with ⟨pc, σc, hsc, hc, -, -, rfl⟩ | ⟨lB, hIB⟩
  · exact hvB rfl
  obtain ⟨aA, kA, hak, hki, hA0, hA1, hKA, -⟩ := ins_back hes hr hIA
  obtain ⟨aB, kB, hbk, hkj, hB0, hB1, hKB, -⟩ := ins_back hes hr hIB
  -- the later section's lookup of `'init'` comes before the earlier insert
  have hkB : kB < iA := by
    rcases Nat.lt_trichotomy kB iA with h | h | h
    · exact h
    · subst h; exact (isIn_insert hes hKB hA).elim
    · exfalso
      obtain ⟨j, ⟨hj, hjk⟩, hlast⟩ := hr.1 _ _ _ hKB
      rcases hlast iA vA hA with (h' | h') | h'
      · rcases insert_cases hes hj with ⟨pc, σc, hsc, hc, hpc, ecs, -⟩ | ⟨l', hI'⟩
        · rw [← ecs] at hA0
          have := creation_before hes hl hc hA0
          omega
        · obtain ⟨-, -, -, -, -, -, -, hv⟩ := ins_back hes hr hI'
          rcases hv with hv | hv <;> exact absurd (pub_inj hv) (by decide)
      · subst h'; exact hvA (insert_same hes hA hj)
      · omega
  rcases Nat.lt_trichotomy aA aB with h | h | h
  · obtain ⟨u, hu, -, hu2⟩ := L0.unlock_between hA0 hB1 h
    obtain ⟨j', v', hj', hI'⟩ := unlock_back hes hu
    have := ins_unique hes hr hl hIA hI'
    omega
  · subst h
    obtain ⟨-, rfl⟩ := lock_same hes hA1 hB1
    have := ins_unique hes hr hl hIA hIB
    omega
  · obtain ⟨u, hu, -, hu1⟩ := L0.unlock_between hB0 hA1 h
    obtain ⟨j', v', hj', hI'⟩ := unlock_back hes hu
    have := ins_unique hes hr hl hIB hI'
    omega

end Steps

end LkKit

/-! ## The lemma -/

/-- **A known value's label is corrupt**: `K(m)` makes `m` publishable (`known_corrupt`). -/
theorem corrupt_of_K {trP : ProofTrace} (hinv : trP.Invariant) {i j : Nat} {m : Bytes} {L : Label}
    (hmi : m.Invariant (trP.prefix i)) (hml : m.label (trP.prefix i) = L)
    (hj : ActionAt trP.erase j (LAction.K m : LAction Action)) : L.IsCorrupt trP.erase := by
  obtain ⟨hki, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hki), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmi),
    hml] at hc
  exact hc

open LkKit in
/-- **`secrecy`**: `Exclusive(x, y)` is a user's pair under a device key `k`, with the labels `lmLab k`
    and `rmLab k`. `K(x)` and `K(y)` make both corrupt: a cell of `k` was set to `'left'` and one to
    `'right'`; it is one cell (`cell_unique`), set once (`set_once_lt`). -/
theorem secrecy_proof : secrecy := by
  intro tr h hlin hr ⟨x, y, i, k1, k2, ⟨hE, hK1⟩, hK2⟩
  obtain ⟨trP, rfl, hinv⟩ := invariant_of_restricted rules P P_closed rules_ok _ h ⟨hr.1, hr.2.2.1⟩
  obtain ⟨-, -, -, k, ⟨hxi, hxl⟩, ⟨hyi, hyl⟩⟩ := act_inv hinv hE
  obtain ⟨s1, ⟨i1, hi1⟩, hc1⟩ := corrupt_of_K hinv hxi hxl hK1
  obtain ⟨s2, ⟨i2, hi2⟩, hc2⟩ := corrupt_of_K hinv hyi hyl hK2
  obtain ⟨es, he, hes⟩ := build_of_reachable trace_disjoint h
  rw [he] at hi1 hi2 hc1 hc2 hr hlin
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain rfl := cell_unique hes hl hc1 hc2
  have hl' : pub "left" ≠ pub "init" := fun e => absurd (pub_inj e) (by decide)
  have hr' : pub "right" ≠ pub "init" := fun e => absurd (pub_inj e) (by decide)
  rcases Nat.lt_trichotomy i1 i2 with h12 | h12 | h12
  · exact set_once_lt hes hr hl hi1 hi2 hl' hr' h12
  · subst h12; exact absurd (pub_inj (insert_same hes hi1 hi2)) (by decide)
  · exact set_once_lt hes hr hl hi2 hi1 hr' hl' h12

end StatVerifSecurityDevice
