/-
  Design document §14 item 31, §16 (D70): `uniqInit` and `initnott` of
  `examples/sapic/export/States/secure-device.spthy` (StatVerif's security device), on Tamarin's
  translation of the processes, without hypotheses. They build on `initdev2`/`initdev3`
  (`SapicXSecureDeviceProofs`) and on SAPIC's lock restriction, stated once
  (`TamarinDyLean/ProtocolProofs/SapicLocks.lean`: `Locking.unlock_between`, `Locking.mutex`).

  The device's cell `s` starts at `'init'` (`insert s, 'init'`), and three replicated critical
  sections, each between `lock s` and `unlock s`, look it up: section 0 (`Lock_0`) and section 1
  (`Lock_1`) set it to `'left'` (`'right'`) if they read `'init'`, after the event `InitDevice`;
  section 2 (`Lock_2`) inserts back the value it read. Each section's steps carry its fresh lock
  value `l`; the unlock step consumes the state that the section's insert stored, so a section's
  steps come before its unlock (`sec01_*`, `ins2_*`, `unlock2_*`).

  * **After an `InitDevice` section, the cell is never `'init'` again** (`no_init_after`, by strong
    induction on the position of a lookup `IsIn(s, 'init')`): by `set_in`, the lookup reads the last
    insert before it, `Insert(s, 'init')`, after the section's `Insert(s, 'left')` (or `'right'`). The
    first insert is before every lock on `s`, and before every lookup (`creation_before`); a section-2
    insert of `'init'` read `'init'` itself, in a section that locked after the `InitDevice` section
    unlocked (a section that locked before it unlocked before it, by `locking_2`, and inserts before
    its unlock), so the induction hypothesis applies to its lookup.
  * `uniqInit`: of two `InitDevice` sections, the first unlocks (`locking_0`/`locking_1`) after its
    insert and before the second locks (`Locking.mutex`), so the second reads a value inserted after
    the first's insert: not `'init'`. One lock step is one section (one fresh lock value), whose
    `InitDevice` step is unique.
  * `initnott`: a `Read(s, 'init')` after an `InitDevice(s, st)` belongs to a section that locked
    after the `InitDevice` section unlocked (or it would have unlocked before the latter locked, and
    its `Read` comes before its unlock), so its lookup reads `'init'` after the insert of the
    `InitDevice` section: impossible as above.
-/
import Distribution.examples.sapic.export.States.secure_device.Theory
import Distribution.examples.sapic.export.States.secure_device.SapicXSecureDeviceProofs
import TamarinDyLean.ProtocolProofs.SapicLocks
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open DY Tamarin Tamarin.SapicR

namespace StatVerif_Security_Device

attribute [local simp] Init p_0_ p_1_ newskskey_0_1 news_0_11 insertsinit_0_111 p_0_1111 Device_0_11111
  p_0_111111 outpkskskey_0_1111111 p_0_11111111 p_0_1111112 p_1_1111112 p_0_11111121 locks_0_111111211
  lookupsasstatus_0_1111112111 lookupsasstatus_1_1111112111 eventReadsstatus_0_11111121111
  ifstatusinit_0_111111211111 ifstatusinit_1_111111211111 inleft_0_1111112111111
  eventInitDevicesleft_0_11111121111111 insertsleft_0_111111211111111 unlocks_0_1111112111111111
  p_0_11111121111111111 p_0_1111112111112 p_0_11111121112 p_0_111111212 p_1_111111212 p_0_1111112121
  locks_0_11111121211 lookupsasstatus_0_111111212111 lookupsasstatus_1_111111212111
  eventReadsstatus_0_1111112121111 ifstatusinit_0_11111121211111 ifstatusinit_1_11111121211111
  inright_0_111111212111111 eventInitDevicesright_0_1111112121111111 insertsright_0_11111121211111111
  unlocks_0_111111212111111111 p_0_1111112121111111111 p_0_111111212111112 p_0_1111112121112
  p_0_11111121212 p_1_11111121212 locks_0_111111212121 lookupsasstatus_0_1111112121211
  lookupsasstatus_1_1111112121211 eventReadsstatus_0_11111121212111 inaencmess_0_111111212121111
  letxyadecaencmessskskey_0_1111112121211111 letxyadecaencmessskskey_1_1111112121211111
  letxyadecaencmessskskey_2_1111112121211111 ifstatusleft_0_11111121212111111
  ifstatusleft_1_11111121212111111 eventAccesssx_0_111111212121111111 outx_0_1111112121211111111
  insertsstatus_0_11111121212111111111 unlocks_0_111111212121111111111 p_0_1111112121211111111111
  ifstatusright_0_111111212121111112 ifstatusright_1_111111212121111112
  eventAccesssy_0_1111112121211111121 outy_0_11111121212111111211 insertsstatus_0_111111212121111112111
  unlocks_0_1111112121211111121111 p_0_11111121212111111211111 insertsstatus_0_1111112121211111122
  unlocks_0_11111121212111111221 p_0_111111212121111112211 p_0_11111121212112 p_0_11112 p_1_11112
  User_0_111121 newlm_0_1111211 newrm_0_11112111 eventLExclusiveslmrm_0_111121111
  outaenclmrmpkskskey_0_1111211111 p_0_11112111111

namespace LkKit

set_option hygiene false in
/-- `back h => p σ hs h' e hu`: the step `h'` that stored the state fact (premise 0) consumed by step
    `h`, the equalities `e` of its terms with `h`'s, and the position `hu` of the stored fact. -/
local macro "back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, $hlt, _hstu⟩ := Tamarin.SapicR.prem0_stored $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Let_11111121212111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Let_111111212121111101 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121212111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212121111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212121111112 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121211111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121212111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212121111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121211111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121211111122 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121212111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212121111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121211111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121212111111221 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121212111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121211111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121211111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212111111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121211 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_111111212121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121212 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_1111112121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111212 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_11111121 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111112 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111 hes _hstu
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111 hes _hstu
  clear _hstu))

section Steps

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- One step logs one `Lock` action: two at one position have the same terms. -/
theorem lock_same {a : Nat} {p l x p' l' x' : Bytes}
    (h1 : ActionAt (build es) a (LAction.user (Action.Lock p l x)))
    (h2 : ActionAt (build es) a (LAction.user (Action.Lock p' l' x'))) : p = p' ∧ l = l' ∧ x = x' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm1⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  rule_cases mem_rules hS.mem at hm1
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Lock.injEq,
      locks_0_111111211, locks_0_11111121211, locks_0_111111212121] at hm1 hm2
    obtain ⟨rfl, rfl, rfl⟩ := hm1
    obtain ⟨rfl, rfl, rfl⟩ := hm2
    exact ⟨rfl, rfl, rfl⟩

/-- One step logs one `IsIn` action. -/
theorem isIn_same {k : Nat} {x v x' v' : Bytes}
    (h1 : ActionAt (build es) k (LAction.user (Action.IsIn x v)))
    (h2 : ActionAt (build es) k (LAction.user (Action.IsIn x' v'))) : v = v' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm1⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  rule_cases mem_rules hS.mem at hm1
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.IsIn.injEq,
      lookupsasstatus_0_1111112111, lookupsasstatus_0_111111212111, lookupsasstatus_0_1111112121211] at hm1 hm2
    rw [hm1.2, hm2.2]

/-- **Section 0, back from `InitDevice(s, 'left')`**: its `Read` step, its lookup `IsIn(s, 'init')`
    (the `if` logged `Pred_Eq(status, 'init')`) and its lock `Lock_0('0', l, s)` come before. -/
theorem sec0_back (hr : Restrictions (build es)) {p : List (Entry Fact Action)}
    {σ : eventInitDevicesleft_0_11111121111111.Vars} {hs : List Nat}
    (h : StepAt rules es p eventInitDevicesleft_0_11111121111111 σ hs) :
    ∃ a k pR σR hsR, a < k ∧ k < pR.length ∧ pR.length < p.length ∧
      StepAt rules es pR eventReadsstatus_0_11111121111 σR hsR ∧ σR.lock = σ.lock ∧
      ActionAt (build es) a (LAction.user (Action.Lock_0 (pub "0") σ.lock σ.«s.1»)) ∧
      ActionAt (build es) a (LAction.user (Action.Lock (pub "0") σ.lock σ.«s.1»)) ∧
      ActionAt (build es) k (LAction.user (Action.IsIn σ.«s.1» (pub "init"))) := by
  back h => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hpe := act_of_step trace_disjoint h2 (a := Action.Pred_Eq σ2.«status.1» (pub "init")) (by simp)
  have heq : σ2.«status.1» = pub "init" := hr.2.2.1 _ _ _ hpe
  have hk := act_of_step trace_disjoint h4 (a := Action.IsIn σ4.«s.1» σ4.«status.1») (by simp)
  have ha0 := act_of_step trace_disjoint h5 (a := Action.Lock_0 (pub "0")
    (locks_0_111111211.lock (freshVec p5.length locks_0_111111211.nFresh)) σ5.«s.1») (by simp)
  have ha1 := act_of_step trace_disjoint h5 (a := Action.Lock (pub "0")
    (locks_0_111111211.lock (freshVec p5.length locks_0_111111211.nFresh)) σ5.«s.1») (by simp)
  have el : σ4.lock = σ.lock := e4.1.trans (e3.1.trans (e2.1.trans e1.1))
  have es' : σ4.«s.1» = σ.«s.1» := e4.2.1.trans (e3.2.1.trans (e2.2.1.trans e1.2.1))
  have est : σ4.«status.1» = pub "init" := (e4.2.2.2.trans e3.2.2.2).trans heq
  rw [e5.1, e5.2.1, el, es'] at ha0 ha1
  rw [es', est] at hk
  refine ⟨_, _, p3, σ3, hs3, ?_, ?_, ?_, h3, e3.1.trans (e2.1.trans e1.1), ha0, ha1, hk⟩ <;>
    simp at l1 l2 l3 l4 l5 ⊢ <;> omega

/-- **Section 1, back from `InitDevice(s, 'right')`** (as `sec0_back`). -/
theorem sec1_back (hr : Restrictions (build es)) {p : List (Entry Fact Action)}
    {σ : eventInitDevicesright_0_1111112121111111.Vars} {hs : List Nat}
    (h : StepAt rules es p eventInitDevicesright_0_1111112121111111 σ hs) :
    ∃ a k pR σR hsR, a < k ∧ k < pR.length ∧ pR.length < p.length ∧
      StepAt rules es pR eventReadsstatus_0_1111112121111 σR hsR ∧ σR.«lock.1» = σ.«lock.1» ∧
      ActionAt (build es) a (LAction.user (Action.Lock_1 (pub "1") σ.«lock.1» σ.«s.1»)) ∧
      ActionAt (build es) a (LAction.user (Action.Lock (pub "1") σ.«lock.1» σ.«s.1»)) ∧
      ActionAt (build es) k (LAction.user (Action.IsIn σ.«s.1» (pub "init"))) := by
  back h => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hpe := act_of_step trace_disjoint h2 (a := Action.Pred_Eq σ2.«status.2» (pub "init")) (by simp)
  have heq : σ2.«status.2» = pub "init" := hr.2.2.1 _ _ _ hpe
  have hk := act_of_step trace_disjoint h4 (a := Action.IsIn σ4.«s.1» σ4.«status.2») (by simp)
  have ha0 := act_of_step trace_disjoint h5 (a := Action.Lock_1 (pub "1")
    (locks_0_11111121211.«lock.1» (freshVec p5.length locks_0_11111121211.nFresh)) σ5.«s.1») (by simp)
  have ha1 := act_of_step trace_disjoint h5 (a := Action.Lock (pub "1")
    (locks_0_11111121211.«lock.1» (freshVec p5.length locks_0_11111121211.nFresh)) σ5.«s.1») (by simp)
  have el : σ4.«lock.1» = σ.«lock.1» := e4.2.2.1.trans (e3.2.2.1.trans (e2.2.2.1.trans e1.2.2.1))
  have es' : σ4.«s.1» = σ.«s.1» := e4.1.trans (e3.1.trans (e2.1.trans e1.1))
  have est : σ4.«status.2» = pub "init" := (e4.2.2.2.trans e3.2.2.2).trans heq
  rw [e5.2.2, e5.1, el, es'] at ha0 ha1
  rw [es', est] at hk
  refine ⟨_, _, p3, σ3, hs3, ?_, ?_, ?_, h3, e3.2.2.1.trans (e2.2.2.1.trans e1.2.2.1), ha0, ha1, hk⟩ <;>
    simp at l1 l2 l3 l4 l5 ⊢ <;> omega

/-- **Section 0's unlock comes after its insert**: a step that logs `Unlock_0(p, l, x)` consumed the
    state stored by the insert `Insert(x, 'left')` of the section with lock value `l`, which consumed the
    state of its `InitDevice` step. -/
theorem sec0_unlock {u : Nat} {pk l x : Bytes} (hU : ActionAt (build es) u (LAction.user (Action.Unlock_0 pk l x))) :
    ∃ pI σI hsI, StepAt rules es pI eventInitDevicesleft_0_11111121111111 σI hsI ∧ σI.lock = l ∧ σI.«s.1» = x ∧
      ∃ pN σN hsN, StepAt rules es pN insertsleft_0_111111211111111 σN hsN ∧ σN.lock = l ∧
        pI.length < pN.length ∧ pN.length < u ∧
        ActionAt (build es) pN.length (LAction.user (Action.Insert x (pub "left"))) := by
  obtain ⟨pU, rU, σU, hsU, hU', rfl, hmU⟩ := step_of trace_disjoint hes hU
  rule_cases mem_rules hU'.mem at hmU
  simp only [unlocks_0_1111112111111111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.Unlock_0.injEq] at hmU
  obtain ⟨-, rfl, rfl⟩ := hmU
  back hU' => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  have hi := act_of_step trace_disjoint h1 (a := Action.Insert σ1.«s.1» (pub "left")) (by simp)
  rw [e1.2.1] at hi
  refine ⟨p2, σ2, hs2, h2, e2.1.trans e1.1, e2.2.1.trans e1.2.1, p1, σ1, hs1, h1, e1.1, ?_, ?_, by simpa using hi⟩ <;>
    simp at l1 l2 ⊢ <;> omega

/-- **Section 1's unlock comes after its insert** (as `sec0_unlock`). -/
theorem sec1_unlock {u : Nat} {pk l x : Bytes} (hU : ActionAt (build es) u (LAction.user (Action.Unlock_1 pk l x))) :
    ∃ pI σI hsI, StepAt rules es pI eventInitDevicesright_0_1111112121111111 σI hsI ∧ σI.«lock.1» = l ∧
      σI.«s.1» = x ∧
      ∃ pN σN hsN, StepAt rules es pN insertsright_0_11111121211111111 σN hsN ∧ σN.«lock.1» = l ∧
        pI.length < pN.length ∧ pN.length < u ∧
        ActionAt (build es) pN.length (LAction.user (Action.Insert x (pub "right"))) := by
  obtain ⟨pU, rU, σU, hsU, hU', rfl, hmU⟩ := step_of trace_disjoint hes hU
  rule_cases mem_rules hU'.mem at hmU
  simp only [unlocks_0_111111212111111111, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
    Action.Unlock_1.injEq] at hmU
  obtain ⟨-, rfl, rfl⟩ := hmU
  back hU' => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  have hi := act_of_step trace_disjoint h1 (a := Action.Insert σ1.«s.1» (pub "right")) (by simp)
  rw [e1.1] at hi
  refine ⟨p2, σ2, hs2, h2, e2.2.2.1.trans e1.2.2.1, e2.1.trans e1.1, p1, σ1, hs1, h1, e1.2.2.1, ?_, ?_,
    by simpa using hi⟩ <;>
    simp at l1 l2 ⊢ <;> omega

/-- A stored `State_11111121(x, sk)` (the device's replicated sections) comes after the step
    `insert x, 'init'` that created the cell `x`. -/
theorem cre_11111121 {u : Nat} {x sk : Bytes} (hu : es[u]? = some (.st (.user (Fact.State_11111121 x sk)))) :
    ∃ pc σc hsc, StepAt rules es pc insertsinit_0_111 σc hsc ∧ σc.«s.1» = x ∧ pc.length < u := by
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_11111121 hes hu
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  back h5 => p6 σ6 hs6 h6 e6 l6
  refine ⟨p6, σ6, hs6, h6, e6.1.trans (e5.1.trans (e4.1.trans (e3.1.trans (e2.1.trans e1.1)))), ?_⟩
  simp at l2 l3 l4 l5 l6 ⊢; omega

/-- A stored `State_1111112121(x, sk)` comes after the creation of `x`. -/
theorem cre_1111112121 {u : Nat} {x sk : Bytes} (hu : es[u]? = some (.st (.user (Fact.State_1111112121 x sk)))) :
    ∃ pc σc hsc, StepAt rules es pc insertsinit_0_111 σc hsc ∧ σc.«s.1» = x ∧ pc.length < u := by
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111112121 hes hu
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  obtain ⟨u4, l4, hst4⟩ := prem0_stored h3 rfl
  obtain ⟨pc, σc, hsc, hc, ec, lc⟩ := cre_11111121 hes hst4
  exact ⟨pc, σc, hsc, hc, ec.trans (e3.1.trans (e2.1.trans e1.1)), by simp at l2 l3 l4 lc ⊢; omega⟩

/-- **Every lock on a cell `x` comes after the creation of `x`** (`insert x, 'init'`). -/
theorem lock_creation {a : Nat} {pk l x : Bytes} (h : ActionAt (build es) a (LAction.user (Action.Lock pk l x))) :
    ∃ pc σc hsc, StepAt rules es pc insertsinit_0_111 σc hsc ∧ σc.«s.1» = x ∧ pc.length < a := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm⟩ := step_of trace_disjoint hes h
  rule_cases mem_rules hS.mem at hm
  · simp only [locks_0_111111211, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Action.Lock.injEq] at hm
    obtain ⟨-, -, rfl⟩ := hm
    back hS => p1 σ1 hs1 h1 e1 l1
    obtain ⟨u2, l2, hst2⟩ := prem0_stored h1 rfl
    obtain ⟨pc, σc, hsc, hc, ec, lc⟩ := cre_11111121 hes hst2
    exact ⟨pc, σc, hsc, hc, ec.trans e1.1, by simp at l1 l2 lc ⊢; omega⟩
  · simp only [locks_0_11111121211, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Action.Lock.injEq] at hm
    obtain ⟨-, -, rfl⟩ := hm
    back hS => p1 σ1 hs1 h1 e1 l1
    obtain ⟨u2, l2, hst2⟩ := prem0_stored h1 rfl
    obtain ⟨pc, σc, hsc, hc, ec, lc⟩ := cre_1111112121 hes hst2
    exact ⟨pc, σc, hsc, hc, ec.trans e1.1, by simp at l1 l2 lc ⊢; omega⟩
  · simp only [locks_0_111111212121, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Action.Lock.injEq] at hm
    obtain ⟨-, -, rfl⟩ := hm
    back hS => p1 σ1 hs1 h1 e1 l1
    back h1 => p2 σ2 hs2 h2 e2 l2
    back h2 => p3 σ3 hs3 h3 e3 l3
    obtain ⟨u4, l4, hst4⟩ := prem0_stored h3 rfl
    obtain ⟨pc, σc, hsc, hc, ec, lc⟩ := cre_1111112121 hes hst4
    exact ⟨pc, σc, hsc, hc, ec.trans (e3.1.trans (e2.1.trans e1.1)), by simp at l1 l2 l3 l4 lc ⊢; omega⟩

/-- **A section's `Read` step, back to its lookup and its lock** (section 0). -/
theorem read0_back {pR : List (Entry Fact Action)} {σR : eventReadsstatus_0_11111121111.Vars} {hsR : List Nat}
    (h : StepAt rules es pR eventReadsstatus_0_11111121111 σR hsR) :
    ∃ a k, a < k ∧ k < pR.length ∧
      ActionAt (build es) a (LAction.user (Action.Lock_0 (pub "0") σR.lock σR.«s.1»)) ∧
      ActionAt (build es) a (LAction.user (Action.Lock (pub "0") σR.lock σR.«s.1»)) ∧
      ActionAt (build es) k (LAction.user (Action.IsIn σR.«s.1» σR.«status.1»)) := by
  back h => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hk := act_of_step trace_disjoint h4 (a := Action.IsIn σ4.«s.1» σ4.«status.1») (by simp)
  have ha0 := act_of_step trace_disjoint h5 (a := Action.Lock_0 (pub "0")
    (locks_0_111111211.lock (freshVec p5.length locks_0_111111211.nFresh)) σ5.«s.1») (by simp)
  have ha1 := act_of_step trace_disjoint h5 (a := Action.Lock (pub "0")
    (locks_0_111111211.lock (freshVec p5.length locks_0_111111211.nFresh)) σ5.«s.1») (by simp)
  rw [e5.1, e5.2.1, e4.1, e4.2.1] at ha0 ha1
  rw [e4.2.1, e4.2.2.2] at hk
  exact ⟨_, _, by simp at l4 l5 ⊢; omega, by simp at l4 ⊢; omega, ha0, ha1, hk⟩

/-- Section 1's `Read` step, back to its lookup and its lock. -/
theorem read1_back {pR : List (Entry Fact Action)} {σR : eventReadsstatus_0_1111112121111.Vars} {hsR : List Nat}
    (h : StepAt rules es pR eventReadsstatus_0_1111112121111 σR hsR) :
    ∃ a k, a < k ∧ k < pR.length ∧
      ActionAt (build es) a (LAction.user (Action.Lock_1 (pub "1") σR.«lock.1» σR.«s.1»)) ∧
      ActionAt (build es) a (LAction.user (Action.Lock (pub "1") σR.«lock.1» σR.«s.1»)) ∧
      ActionAt (build es) k (LAction.user (Action.IsIn σR.«s.1» σR.«status.2»)) := by
  back h => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hk := act_of_step trace_disjoint h4 (a := Action.IsIn σ4.«s.1» σ4.«status.2») (by simp)
  have ha0 := act_of_step trace_disjoint h5 (a := Action.Lock_1 (pub "1")
    (locks_0_11111121211.«lock.1» (freshVec p5.length locks_0_11111121211.nFresh)) σ5.«s.1») (by simp)
  have ha1 := act_of_step trace_disjoint h5 (a := Action.Lock (pub "1")
    (locks_0_11111121211.«lock.1» (freshVec p5.length locks_0_11111121211.nFresh)) σ5.«s.1») (by simp)
  rw [e5.2.2, e5.1, e4.2.2.1, e4.1] at ha0 ha1
  rw [e4.1, e4.2.2.2] at hk
  exact ⟨_, _, by simp at l4 l5 ⊢; omega, by simp at l4 ⊢; omega, ha0, ha1, hk⟩

/-- Section 2's `Read` step, back to its lookup and its lock. -/
theorem read2_back {pR : List (Entry Fact Action)} {σR : eventReadsstatus_0_11111121212111.Vars} {hsR : List Nat}
    (h : StepAt rules es pR eventReadsstatus_0_11111121212111 σR hsR) :
    ∃ a k, a < k ∧ k < pR.length ∧
      ActionAt (build es) a (LAction.user (Action.Lock_2 (pub "2") σR.«lock.2» σR.«s.1»)) ∧
      ActionAt (build es) a (LAction.user (Action.Lock (pub "2") σR.«lock.2» σR.«s.1»)) ∧
      ActionAt (build es) k (LAction.user (Action.IsIn σR.«s.1» σR.«status.3»)) := by
  back h => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  have hk := act_of_step trace_disjoint h4 (a := Action.IsIn σ4.«s.1» σ4.«status.3») (by simp)
  have ha0 := act_of_step trace_disjoint h5 (a := Action.Lock_2 (pub "2")
    (locks_0_111111212121.«lock.2» (freshVec p5.length locks_0_111111212121.nFresh)) σ5.«s.1») (by simp)
  have ha1 := act_of_step trace_disjoint h5 (a := Action.Lock (pub "2")
    (locks_0_111111212121.«lock.2» (freshVec p5.length locks_0_111111212121.nFresh)) σ5.«s.1») (by simp)
  rw [e5.2.2, e5.1, e4.2.2.1, e4.1] at ha0 ha1
  rw [e4.1, e4.2.2.2] at hk
  exact ⟨_, _, by simp at l4 l5 ⊢; omega, by simp at l4 ⊢; omega, ha0, ha1, hk⟩

/-- **Section 2's insert, `status = 'left'` branch**: back to the section's `Read` step (same lock
    value, cell and value); the `if` logged `Pred_Eq(status, 'left')`. -/
theorem ins2_left (hr : Restrictions (build es)) {p : List (Entry Fact Action)}
    {σ : insertsstatus_0_11111121212111111111.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsstatus_0_11111121212111111111 σ hs) :
    ∃ pR σR hsR, StepAt rules es pR eventReadsstatus_0_11111121212111 σR hsR ∧ pR.length < p.length ∧
      σR.«lock.2» = σ.«lock.2» ∧ σR.«s.1» = σ.«s.1» ∧ σR.«status.3» = σ.«status.3» ∧
      σ.«status.3» = pub "left" := by
  back h => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  back h5 => p6 σ6 hs6 h6 e6 l6
  back h6 => p7 σ7 hs7 h7 e7 l7
  back h7 => p8 σ8 hs8 h8 e8 l8
  have hpe := act_of_step trace_disjoint h3 (a := Action.Pred_Eq σ3.«status.3» (pub "left")) (by simp)
  have heq : σ3.«status.3» = pub "left" := hr.2.2.1 _ _ _ hpe
  refine ⟨p8, σ8, hs8, h8, by simp at l1 l2 l3 l4 l5 l6 l7 l8 ⊢; omega, ?_, ?_, ?_, ?_⟩
  · rw [e8.2.2.1, e7.2.2.2.1, e6.2.2.2.2.1, e5.2.2.2.2.1, e4.2.2.2.2.2.1, e3.2.2.2.2.2.1, e2.2.2.2.2.2.1,
      e1.2.2.2.2.2.1]
  · rw [e8.1, e7.1, e6.2.1, e5.2.1, e4.1, e3.1, e2.1, e1.1]
  · rw [e8.2.2.2, e7.2.2.2.2, e6.2.2.2.2.2, e5.2.2.2.2.2, e4.2.2.2.2.2.2, e3.2.2.2.2.2.2, e2.2.2.2.2.2.2,
      e1.2.2.2.2.2.2]
  · rw [← e1.2.2.2.2.2.2, ← e2.2.2.2.2.2.2, ← e3.2.2.2.2.2.2, heq]

/-- Section 2's insert, `status = 'right'` branch: the `if`s logged `Pred_Not_Eq(status, 'left')` and
    `Pred_Eq(status, 'right')`. -/
theorem ins2_right (hr : Restrictions (build es)) {p : List (Entry Fact Action)}
    {σ : insertsstatus_0_111111212121111112111.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsstatus_0_111111212121111112111 σ hs) :
    ∃ pR σR hsR, StepAt rules es pR eventReadsstatus_0_11111121212111 σR hsR ∧ pR.length < p.length ∧
      σR.«lock.2» = σ.«lock.2» ∧ σR.«s.1» = σ.«s.1» ∧ σR.«status.3» = σ.«status.3» ∧
      σ.«status.3» ≠ pub "left" ∧ σ.«status.3» = pub "right" := by
  back h => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  back h5 => p6 σ6 hs6 h6 e6 l6
  back h6 => p7 σ7 hs7 h7 e7 l7
  back h7 => p8 σ8 hs8 h8 e8 l8
  back h8 => p9 σ9 hs9 h9 e9 l9
  have hpe := act_of_step trace_disjoint h3 (a := Action.Pred_Eq σ3.«status.3» (pub "right")) (by simp)
  have heq : σ3.«status.3» = pub "right" := hr.2.2.1 _ _ _ hpe
  have hpn := act_of_step trace_disjoint h4 (a := Action.Pred_Not_Eq σ4.«status.3» (pub "left")) (by simp)
  have hne : ¬ σ4.«status.3» = pub "left" := hr.2.2.2.1 _ _ _ hpn
  refine ⟨p9, σ9, hs9, h9, by simp at l1 l2 l3 l4 l5 l6 l7 l8 l9 ⊢; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e9.2.2.1, e8.2.2.2.1, e7.2.2.2.2.1, e6.2.2.2.2.1, e5.2.2.2.2.2.1, e4.2.2.2.2.2.1, e3.2.2.2.2.2.1,
      e2.2.2.2.2.2.1, e1.2.2.2.2.2.1]
  · rw [e9.1, e8.1, e7.2.1, e6.2.1, e5.1, e4.1, e3.1, e2.1, e1.1]
  · rw [e9.2.2.2, e8.2.2.2.2, e7.2.2.2.2.2, e6.2.2.2.2.2, e5.2.2.2.2.2.2, e4.2.2.2.2.2.2, e3.2.2.2.2.2.2,
      e2.2.2.2.2.2.2, e1.2.2.2.2.2.2]
  · rw [← e1.2.2.2.2.2.2, ← e2.2.2.2.2.2.2, ← e3.2.2.2.2.2.2, ← e4.2.2.2.2.2.2]; exact hne
  · rw [← e1.2.2.2.2.2.2, ← e2.2.2.2.2.2.2, ← e3.2.2.2.2.2.2, heq]

/-- Section 2's insert, the `else` branch: the `if`s logged `Pred_Not_Eq(status, 'left')` and
    `Pred_Not_Eq(status, 'right')`. -/
theorem ins2_else (hr : Restrictions (build es)) {p : List (Entry Fact Action)}
    {σ : insertsstatus_0_1111112121211111122.Vars} {hs : List Nat}
    (h : StepAt rules es p insertsstatus_0_1111112121211111122 σ hs) :
    ∃ pR σR hsR, StepAt rules es pR eventReadsstatus_0_11111121212111 σR hsR ∧ pR.length < p.length ∧
      σR.«lock.2» = σ.«lock.2» ∧ σR.«s.1» = σ.«s.1» ∧ σR.«status.3» = σ.«status.3» ∧
      σ.«status.3» ≠ pub "left" ∧ σ.«status.3» ≠ pub "right" := by
  back h => p1 σ1 hs1 h1 e1 l1
  back h1 => p2 σ2 hs2 h2 e2 l2
  back h2 => p3 σ3 hs3 h3 e3 l3
  back h3 => p4 σ4 hs4 h4 e4 l4
  back h4 => p5 σ5 hs5 h5 e5 l5
  back h5 => p6 σ6 hs6 h6 e6 l6
  back h6 => p7 σ7 hs7 h7 e7 l7
  have hp1 := act_of_step trace_disjoint h1 (a := Action.Pred_Not_Eq σ1.«status.3» (pub "right")) (by simp)
  have hn1 : ¬ σ1.«status.3» = pub "right" := hr.2.2.2.1 _ _ _ hp1
  have hp2 := act_of_step trace_disjoint h2 (a := Action.Pred_Not_Eq σ2.«status.3» (pub "left")) (by simp)
  have hn2 : ¬ σ2.«status.3» = pub "left" := hr.2.2.2.1 _ _ _ hp2
  refine ⟨p7, σ7, hs7, h7, by simp at l1 l2 l3 l4 l5 l6 l7 ⊢; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e7.2.2.1, e6.2.2.2.1, e5.2.2.2.2.1, e4.2.2.2.2.1, e3.2.2.2.2.2.1, e2.2.2.2.2.2.1, e1.2.2.2.2.2.1]
  · rw [e7.1, e6.1, e5.2.1, e4.2.1, e3.1, e2.1, e1.1]
  · rw [e7.2.2.2, e6.2.2.2.2, e5.2.2.2.2.2, e4.2.2.2.2.2, e3.2.2.2.2.2.2, e2.2.2.2.2.2.2, e1.2.2.2.2.2.2]
  · rw [← e1.2.2.2.2.2.2, ← e2.2.2.2.2.2.2]; exact hn2
  · rw [← e1.2.2.2.2.2.2]; exact hn1

/-- One step logs one `Read` action. -/
theorem read_same {r : Nat} {x v x' v' : Bytes}
    (h1 : ActionAt (build es) r (LAction.user (Action.Read x v)))
    (h2 : ActionAt (build es) r (LAction.user (Action.Read x' v'))) : v = v' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm1⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  rule_cases mem_rules hS.mem at hm1
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Read.injEq,
      eventReadsstatus_0_11111121111, eventReadsstatus_0_1111112121111, eventReadsstatus_0_11111121212111] at hm1 hm2
    rw [hm1.2, hm2.2]

/-- One step logs one `Insert` action. -/
theorem insert_same {j : Nat} {x v x' v' : Bytes}
    (h1 : ActionAt (build es) j (LAction.user (Action.Insert x v)))
    (h2 : ActionAt (build es) j (LAction.user (Action.Insert x' v'))) : v = v' := by
  obtain ⟨pS, rS, σS, hsS, hS, rfl, hm1⟩ := step_of trace_disjoint hes h1
  have hm2 := act_in_inst trace_disjoint hS h2
  rule_cases mem_rules hS.mem at hm1
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Insert.injEq,
      insertsinit_0_111, insertsleft_0_111111211111111, insertsright_0_11111121211111111,
      insertsstatus_0_11111121212111111111, insertsstatus_0_111111212121111112111,
      insertsstatus_0_1111112121211111122] at hm1 hm2
    rw [hm1.2, hm2.2]

end Steps

/-- **A section-2 insert step** at position `j`, with lock value `l`, cell `x` and value `v`, in one of
    the three branches. -/
def Ins2 (es : List (Entry Fact Action)) (j : Nat) (l x v : Bytes) : Prop :=
  (∃ p σ hs, StepAt rules es p insertsstatus_0_11111121212111111111 σ hs ∧ p.length = j ∧
      σ.«lock.2» = l ∧ σ.«s.1» = x ∧ σ.«status.3» = v) ∨
  (∃ p σ hs, StepAt rules es p insertsstatus_0_111111212121111112111 σ hs ∧ p.length = j ∧
      σ.«lock.2» = l ∧ σ.«s.1» = x ∧ σ.«status.3» = v) ∨
  (∃ p σ hs, StepAt rules es p insertsstatus_0_1111112121211111122 σ hs ∧ p.length = j ∧
      σ.«lock.2» = l ∧ σ.«s.1» = x ∧ σ.«status.3» = v)

section Steps2

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- A section-2 insert comes after the section's `Read` of the value it inserts. -/
theorem ins2_read (hr : Restrictions (build es)) {j : Nat} {l x v : Bytes} (h : Ins2 es j l x v) :
    ∃ pR σR hsR, StepAt rules es pR eventReadsstatus_0_11111121212111 σR hsR ∧ pR.length < j ∧
      σR.«lock.2» = l ∧ σR.«s.1» = x ∧ σR.«status.3» = v := by
  rcases h with ⟨p, σ, hs, h, rfl, rfl, rfl, rfl⟩ | ⟨p, σ, hs, h, rfl, rfl, rfl, rfl⟩ | ⟨p, σ, hs, h, rfl, rfl, rfl, rfl⟩
  · obtain ⟨pR, σR, hsR, hR, h1, h2, h3, h4, -⟩ := ins2_left hes hr h
    exact ⟨pR, σR, hsR, hR, h1, h2, h3, h4⟩
  · obtain ⟨pR, σR, hsR, hR, h1, h2, h3, h4, -⟩ := ins2_right hes hr h
    exact ⟨pR, σR, hsR, hR, h1, h2, h3, h4⟩
  · obtain ⟨pR, σR, hsR, hR, h1, h2, h3, h4, -⟩ := ins2_else hes hr h
    exact ⟨pR, σR, hsR, hR, h1, h2, h3, h4⟩

/-- Two section-2 `Read` steps with the same lock value read the same value. -/
theorem read2_val (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : eventReadsstatus_0_11111121212111.Vars} {hs hs' : List Nat}
    (h : StepAt rules es p eventReadsstatus_0_11111121212111 σ hs)
    (h' : StepAt rules es p' eventReadsstatus_0_11111121212111 σ' hs') (hk : σ.«lock.2» = σ'.«lock.2») :
    p.length = p'.length ∧ σ.«status.3» = σ'.«status.3» := by
  have e := eventReadsstatus_0_11111121212111.«unique_lock.2» hes hl h h' hk
  have a1 := act_of_step trace_disjoint h (a := Action.Read σ.«s.1» σ.«status.3») (by simp)
  have a2 := act_of_step trace_disjoint h' (a := Action.Read σ'.«s.1» σ'.«status.3») (by simp)
  rw [← e] at a2
  exact ⟨e, read_same hes a1 a2⟩

/-- **One section-2 insert per lock value**: the three branches exclude each other (`predicate_eq`,
    `predicate_not_eq` on the value read once), and a branch's insert step is unique. -/
theorem ins2_unique (hr : Restrictions (build es)) (hl : LinearE es) {j j' : Nat} {l x v x' v' : Bytes}
    (h : Ins2 es j l x v) (h' : Ins2 es j' l x' v') : j = j' := by
  rcases h with ⟨p, σ, hs, h, rfl, hl1, -, -⟩ | ⟨p, σ, hs, h, rfl, hl1, -, -⟩ | ⟨p, σ, hs, h, rfl, hl1, -, -⟩ <;>
  rcases h' with ⟨p', σ', hs', h', rfl, hl2, -, -⟩ | ⟨p', σ', hs', h', rfl, hl2, -, -⟩ | ⟨p', σ', hs', h', rfl, hl2, -, -⟩
  · exact insertsstatus_0_11111121212111111111.«unique_lock.2» hes hl h h' (hl1.trans hl2.symm)
  · obtain ⟨pR, σR, hsR, hR, -, el, -, et, hb⟩ := ins2_left hes hr h
    obtain ⟨pR', σR', hsR', hR', -, el', -, et', hb1', -⟩ := ins2_right hes hr h'
    have := (read2_val hes hl hR hR' (by rw [el, el', hl1, hl2])).2
    exact absurd (by rw [← et', ← this, et, hb]) hb1'
  · obtain ⟨pR, σR, hsR, hR, -, el, -, et, hb⟩ := ins2_left hes hr h
    obtain ⟨pR', σR', hsR', hR', -, el', -, et', hb1', -⟩ := ins2_else hes hr h'
    have := (read2_val hes hl hR hR' (by rw [el, el', hl1, hl2])).2
    exact absurd (by rw [← et', ← this, et, hb]) hb1'
  · obtain ⟨pR, σR, hsR, hR, -, el, -, et, hb1, -⟩ := ins2_right hes hr h
    obtain ⟨pR', σR', hsR', hR', -, el', -, et', hb'⟩ := ins2_left hes hr h'
    have := (read2_val hes hl hR hR' (by rw [el, el', hl1, hl2])).2
    exact absurd (by rw [← et, this, et', hb']) hb1
  · exact insertsstatus_0_111111212121111112111.«unique_lock.2» hes hl h h' (hl1.trans hl2.symm)
  · obtain ⟨pR, σR, hsR, hR, -, el, -, et, -, hb⟩ := ins2_right hes hr h
    obtain ⟨pR', σR', hsR', hR', -, el', -, et', -, hb'⟩ := ins2_else hes hr h'
    have := (read2_val hes hl hR hR' (by rw [el, el', hl1, hl2])).2
    exact absurd (by rw [← et', ← this, et, hb]) hb'
  · obtain ⟨pR, σR, hsR, hR, -, el, -, et, hb1, -⟩ := ins2_else hes hr h
    obtain ⟨pR', σR', hsR', hR', -, el', -, et', hb'⟩ := ins2_left hes hr h'
    have := (read2_val hes hl hR hR' (by rw [el, el', hl1, hl2])).2
    exact absurd (by rw [← et, this, et', hb']) hb1
  · obtain ⟨pR, σR, hsR, hR, -, el, -, et, -, hb⟩ := ins2_else hes hr h
    obtain ⟨pR', σR', hsR', hR', -, el', -, et', -, hb'⟩ := ins2_right hes hr h'
    have := (read2_val hes hl hR hR' (by rw [el, el', hl1, hl2])).2
    exact absurd (by rw [← et, this, et', hb']) hb
  · exact insertsstatus_0_1111112121211111122.«unique_lock.2» hes hl h h' (hl1.trans hl2.symm)

/-- **Section 2's unlock comes after its insert**: a step that logs `Unlock_2(p, l, x)` consumed the
    state stored by a section-2 insert with lock value `l` and cell `x`. -/
theorem unlock2_back {u : Nat} {pk l x : Bytes} (hU : ActionAt (build es) u (LAction.user (Action.Unlock_2 pk l x))) :
    ∃ j v, j < u ∧ Ins2 es j l x v := by
  obtain ⟨pU, rU, σU, hsU, hU', rfl, hmU⟩ := step_of trace_disjoint hes hU
  rule_cases mem_rules hU'.mem at hmU
  all_goals
    simp only [unlocks_0_111111212121111111111, unlocks_0_1111112121211111121111, unlocks_0_11111121212111111221,
      List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Action.Unlock_2.injEq] at hmU
    obtain ⟨-, rfl, rfl⟩ := hmU
    back hU' => p1 σ1 hs1 h1 e1 l1
  · exact ⟨_, _, by simp at l1 ⊢; omega, .inl ⟨p1, σ1, hs1, h1, rfl, e1.2.2.2.2.2.1, e1.1, rfl⟩⟩
  · exact ⟨_, _, by simp at l1 ⊢; omega, .inr (.inl ⟨p1, σ1, hs1, h1, rfl, e1.2.2.2.2.2.1, e1.1, rfl⟩)⟩
  · exact ⟨_, _, by simp at l1 ⊢; omega, .inr (.inr ⟨p1, σ1, hs1, h1, rfl, e1.2.2.2.2.2.1, e1.1, rfl⟩)⟩

/-- **A section-2 insert comes before every unlock of its section.** -/
theorem ins2_before_unlock (hr : Restrictions (build es)) (hl : LinearE es) {j : Nat} {l x v : Bytes}
    (h : Ins2 es j l x v) {u : Nat} {pk : Bytes} (hU : ActionAt (build es) u (LAction.user (Action.Unlock_2 pk l x))) :
    j < u := by
  obtain ⟨j', v', hj', h'⟩ := unlock2_back hes hU
  have := ins2_unique hes hr hl h h'
  omega

/-- **A section-2 `Read` comes before every unlock of its section.** -/
theorem read2_before_unlock (hr : Restrictions (build es)) (hl : LinearE es) {pR : List (Entry Fact Action)}
    {σR : eventReadsstatus_0_11111121212111.Vars} {hsR : List Nat}
    (h : StepAt rules es pR eventReadsstatus_0_11111121212111 σR hsR) {u : Nat} {pk : Bytes}
    (hU : ActionAt (build es) u (LAction.user (Action.Unlock_2 pk σR.«lock.2» σR.«s.1»))) : pR.length < u := by
  obtain ⟨j', v', hj', h'⟩ := unlock2_back hes hU
  obtain ⟨pR', σR', hsR', hR', hlt, el, -, -⟩ := ins2_read hes hr h'
  have := (read2_val hes hl h hR' el.symm).1
  omega

end Steps2

/-- **After an `InitDevice` section's insert, no lookup reads `'init'`**, by strong induction on the
    position `k` of the lookup `IsIn(s, 'init')`. The section (section 0 or 1) locked `s` at `a1`
    (`lockK1(pk1, l1, s)` with its restriction `Locking`, and `Lock(pk1, l1, s)`), inserted `st1 ≠ 'init'`
    at `i1`, and every unlock of the section comes after `i1`. By `set_in`, the lookup reads the last
    insert before it, an `Insert(s, 'init')` at `j` with `i1 < j`: not the creation of `s` (before every
    lock on `s`), not section 0 or 1 (they insert `'left'`, `'right'`), and not section 2, whose section
    locked after section 1 unlocked (`Locking.unlock_between` both ways, `ins2_before_unlock`), so its
    own lookup of `'init'` is after `i1`: the induction hypothesis. -/
theorem no_init_after {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hr : Restrictions (build es)) (hl : LinearE es) (s : Bytes) :
    ∀ k, ActionAt (build es) k (LAction.user (Action.IsIn s (pub "init"))) →
    ∀ (lockK1 unlockK1 : Bytes → Bytes → Bytes → Action) (pk1 l1 : Bytes) (a1 i1 : Nat) (st1 : Bytes),
      Locking lockK1 Action.Lock unlockK1 Action.Unlock (build es) → pk1 ≠ pub "2" →
      ActionAt (build es) a1 (LAction.user (lockK1 pk1 l1 s)) →
      ActionAt (build es) a1 (LAction.user (Action.Lock pk1 l1 s)) → a1 < i1 →
      ActionAt (build es) i1 (LAction.user (Action.Insert s st1)) → st1 ≠ pub "init" →
      (∀ u, ActionAt (build es) u (LAction.user (unlockK1 pk1 l1 s)) → i1 < u) → i1 < k → False := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro hk lockK1 unlockK1 pk1 l1 a1 i1 st1 hL1 hpk1 hA1 hB1 hai hI1 hst1 hU1 hik
  obtain ⟨j, ⟨hj, hjk⟩, hlast⟩ := hr.1 _ _ _ hk
  -- a section-2 insert of `'init'` at `j`: its section locked after section 1 unlocked
  have sec2 : ∀ {l3 : Bytes}, Ins2 es j l3 s (pub "init") → i1 < j → False := by
    intro l3 hJ hij
    obtain ⟨pR, σR, hsR, hR, hRj, el, es', est⟩ := ins2_read hes hr hJ
    obtain ⟨a3, k3, ha3, hk3, hA3, hB3, hK3⟩ := read2_back hes hR
    rw [el, es'] at hA3 hB3
    rw [es', est] at hK3
    rcases Nat.lt_trichotomy a1 a3 with h13 | h13 | h13
    · obtain ⟨u1, hu1, -, hu13⟩ := hL1.unlock_between hA1 hB3 h13
      have := hU1 u1 hu1
      exact ih k3 (by omega) hK3 lockK1 unlockK1 pk1 l1 a1 i1 st1 hL1 hpk1 hA1 hB1 hai hI1 hst1 hU1 (by omega)
    · subst h13
      exact hpk1 (lock_same hes hB1 hB3).1
    · have hL2 : Locking Action.Lock_2 Action.Lock Action.Unlock_2 Action.Unlock (build es) :=
        hr.2.2.2.2.2.2.2.1
      obtain ⟨u3, hu3, -, hu31⟩ := hL2.unlock_between hA3 hB1 h13
      have := ins2_before_unlock hes hr hl hJ hu3
      omega
  rcases hlast i1 st1 hI1 with (h | h) | h
  · obtain ⟨pJ, rJ, σJ, hsJ, hJ, rfl, hmJ⟩ := step_of trace_disjoint hes hj
    rule_cases mem_rules hJ.mem at hmJ
    · -- the creation of `s`: before every lock on `s`
      simp only [insertsinit_0_111, List.mem_singleton, Action.Insert.injEq] at hmJ
      obtain ⟨pc, σc, hsc, hc, ec, hlc⟩ := lock_creation hes hB1
      have := insertsinit_0_111.«unique_s.1» hes hl hJ hc (hmJ.1.symm.trans ec.symm)
      simp at hlc h ⊢; omega
    · simp only [insertsleft_0_111111211111111, List.mem_singleton, Action.Insert.injEq] at hmJ
      exact absurd (pub_inj hmJ.2) (by decide)
    · simp only [insertsright_0_11111121211111111, List.mem_singleton, Action.Insert.injEq] at hmJ
      exact absurd (pub_inj hmJ.2) (by decide)
    · simp only [insertsstatus_0_11111121212111111111, List.mem_singleton, Action.Insert.injEq] at hmJ
      exact sec2 (.inl ⟨pJ, σJ, hsJ, hJ, by simp, rfl, hmJ.1.symm, hmJ.2.symm⟩) h
    · simp only [insertsstatus_0_111111212121111112111, List.mem_singleton, Action.Insert.injEq] at hmJ
      exact sec2 (.inr (.inl ⟨pJ, σJ, hsJ, hJ, by simp, rfl, hmJ.1.symm, hmJ.2.symm⟩)) h
    · simp only [insertsstatus_0_1111112121211111122, List.mem_singleton, Action.Insert.injEq] at hmJ
      exact sec2 (.inr (.inr ⟨pJ, σJ, hsJ, hJ, by simp, rfl, hmJ.1.symm, hmJ.2.symm⟩)) h
  · subst h; exact hst1 (insert_same hes hI1 hj)
  · omega

/-- **A section that inserts `st ≠ 'init'` after `t`** (an `InitDevice` section): it locked `s` at
    `a < t` (`lockK(pk, l, s)`, `Lock(pk, l, s)`, restriction `Locking`), and each of its unlocks comes
    after its insert `Insert(s, st)`, which comes before all its unlocks. -/
def SecIns (es : List (Entry Fact Action)) (s st : Bytes) (t : Nat) (lockK unlockK : Bytes → Bytes → Bytes → Action)
    (pk l : Bytes) (a : Nat) : Prop :=
  Locking lockK Action.Lock unlockK Action.Unlock (build es) ∧ pk ≠ pub "2" ∧ st ≠ pub "init" ∧ a < t ∧
    ActionAt (build es) a (LAction.user (lockK pk l s)) ∧ ActionAt (build es) a (LAction.user (Action.Lock pk l s)) ∧
    ∀ u, ActionAt (build es) u (LAction.user (unlockK pk l s)) →
      ∃ i, t < i ∧ i < u ∧ ActionAt (build es) i (LAction.user (Action.Insert s st)) ∧
        ∀ u', ActionAt (build es) u' (LAction.user (unlockK pk l s)) → i < u'

/-- **A section that looked up `'init'` before `t`**, and unlocks after `t`. -/
def SecLook (es : List (Entry Fact Action)) (s : Bytes) (t : Nat) (lockK unlockK : Bytes → Bytes → Bytes → Action)
    (pk l : Bytes) (a : Nat) : Prop :=
  Locking lockK Action.Lock unlockK Action.Unlock (build es) ∧
    ActionAt (build es) a (LAction.user (lockK pk l s)) ∧ ActionAt (build es) a (LAction.user (Action.Lock pk l s)) ∧
    (∃ k, a < k ∧ k < t ∧ ActionAt (build es) k (LAction.user (Action.IsIn s (pub "init")))) ∧
    ∀ u, ActionAt (build es) u (LAction.user (unlockK pk l s)) → t < u

/-- **The lock argument**: a section that looks up `'init'` before `tR` and unlocks after it, and a
    section that inserts a value other than `'init'` after `tI < tR`, lock at the same step. Otherwise
    one locked first and (`Locking.unlock_between`) unlocked before the other locked: if the looking-up
    section, it would unlock before `tR`; if the inserting one, its insert would come before the
    other's lookup of `'init'` (`no_init_after`). -/
theorem core {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hr : Restrictions (build es))
    (hl : LinearE es) {s st : Bytes} {tI tR a1 a2 : Nat} {lockK1 unlockK1 lockK2 unlockK2 : Bytes → Bytes → Bytes → Action}
    {pk1 l1 pk2 l2 : Bytes} (hI : SecIns es s st tI lockK1 unlockK1 pk1 l1 a1)
    (hR : SecLook es s tR lockK2 unlockK2 pk2 l2 a2) (ht : tI < tR) : a1 = a2 := by
  obtain ⟨hL1, hpk1, hst1, hat1, hA1, hB1, hU1⟩ := hI
  obtain ⟨hL2, hA2, hB2, ⟨k2, hak2, hkt2, hK2⟩, hU2⟩ := hR
  rcases Nat.lt_trichotomy a1 a2 with h12 | h12 | h12
  · obtain ⟨u, hu, -, hu2⟩ := hL1.unlock_between hA1 hB2 h12
    obtain ⟨i, hti, hiu, hi, hall⟩ := hU1 u hu
    exact (no_init_after hes hr hl s k2 hK2 lockK1 unlockK1 pk1 l1 a1 i st hL1 hpk1 hA1 hB1 (by omega) hi hst1
      hall (by omega)).elim
  · exact h12
  · obtain ⟨u, hu, -, hu1⟩ := hL2.unlock_between hA2 hB1 h12
    have := hU2 u hu
    omega

section Data

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- The section of an `InitDevice(s, 'left')` step (section 0): it inserts `'left'` after the event, and
    looked up `'init'` before it; its `Read` step. -/
theorem init0 (hr : Restrictions (build es)) (hl : LinearE es) {p : List (Entry Fact Action)}
    {σ : eventInitDevicesleft_0_11111121111111.Vars} {hs : List Nat}
    (h : StepAt rules es p eventInitDevicesleft_0_11111121111111 σ hs) :
    ∃ a, SecIns es σ.«s.1» (pub "left") p.length Action.Lock_0 Action.Unlock_0 (pub "0") σ.lock a ∧
      SecLook es σ.«s.1» p.length Action.Lock_0 Action.Unlock_0 (pub "0") σ.lock a ∧
      ∃ pR σR hsR, StepAt rules es pR eventReadsstatus_0_11111121111 σR hsR ∧ pR.length < p.length ∧
        σR.lock = σ.lock := by
  obtain ⟨a, k, pR, σR, hsR, hak, hkR, hRp, hR, elR, hA, hB, hK⟩ := sec0_back hes hr h
  have hL : Locking Action.Lock_0 Action.Lock Action.Unlock_0 Action.Unlock (build es) := hr.2.2.2.2.2.1
  -- every unlock of the section comes after its unique insert, after the event
  have hU : ∀ u, ActionAt (build es) u (LAction.user (Action.Unlock_0 (pub "0") σ.lock σ.«s.1»)) →
      ∃ i, p.length < i ∧ i < u ∧ ActionAt (build es) i (LAction.user (Action.Insert σ.«s.1» (pub "left"))) ∧
        ∀ u', ActionAt (build es) u' (LAction.user (Action.Unlock_0 (pub "0") σ.lock σ.«s.1»)) → i < u' := by
    intro u hu
    obtain ⟨pI, σI, hsI, hI, elI, -, pN, σN, hsN, hN, elN, hIN, hNu, hi⟩ := sec0_unlock hes hu
    have e1 := eventInitDevicesleft_0_11111121111111.unique_lock hes hl h hI elI.symm
    refine ⟨pN.length, by omega, hNu, hi, fun u' hu' => ?_⟩
    obtain ⟨-, -, -, -, -, -, pN', σN', hsN', hN', elN', -, hNu', -⟩ := sec0_unlock hes hu'
    have := insertsleft_0_111111211111111.unique_lock hes hl hN hN' (elN.trans elN'.symm)
    omega
  refine ⟨a, ⟨hL, ?_, ?_, by omega, hA, hB, hU⟩, ⟨hL, hA, hB, ⟨k, hak, by omega, hK⟩, fun u hu => ?_⟩,
    pR, σR, hsR, hR, hRp, elR⟩
  · intro e; exact absurd (pub_inj e) (by decide)
  · intro e; exact absurd (pub_inj e) (by decide)
  · obtain ⟨i, hi, hiu, -⟩ := hU u hu; omega

/-- The section of an `InitDevice(s, 'right')` step (section 1). -/
theorem init1 (hr : Restrictions (build es)) (hl : LinearE es) {p : List (Entry Fact Action)}
    {σ : eventInitDevicesright_0_1111112121111111.Vars} {hs : List Nat}
    (h : StepAt rules es p eventInitDevicesright_0_1111112121111111 σ hs) :
    ∃ a, SecIns es σ.«s.1» (pub "right") p.length Action.Lock_1 Action.Unlock_1 (pub "1") σ.«lock.1» a ∧
      SecLook es σ.«s.1» p.length Action.Lock_1 Action.Unlock_1 (pub "1") σ.«lock.1» a ∧
      ∃ pR σR hsR, StepAt rules es pR eventReadsstatus_0_1111112121111 σR hsR ∧ pR.length < p.length ∧
        σR.«lock.1» = σ.«lock.1» := by
  obtain ⟨a, k, pR, σR, hsR, hak, hkR, hRp, hR, elR, hA, hB, hK⟩ := sec1_back hes hr h
  have hL : Locking Action.Lock_1 Action.Lock Action.Unlock_1 Action.Unlock (build es) := hr.2.2.2.2.2.2.1
  have hU : ∀ u, ActionAt (build es) u (LAction.user (Action.Unlock_1 (pub "1") σ.«lock.1» σ.«s.1»)) →
      ∃ i, p.length < i ∧ i < u ∧ ActionAt (build es) i (LAction.user (Action.Insert σ.«s.1» (pub "right"))) ∧
        ∀ u', ActionAt (build es) u' (LAction.user (Action.Unlock_1 (pub "1") σ.«lock.1» σ.«s.1»)) → i < u' := by
    intro u hu
    obtain ⟨pI, σI, hsI, hI, elI, -, pN, σN, hsN, hN, elN, hIN, hNu, hi⟩ := sec1_unlock hes hu
    have e1 := eventInitDevicesright_0_1111112121111111.«unique_lock.1» hes hl h hI elI.symm
    refine ⟨pN.length, by omega, hNu, hi, fun u' hu' => ?_⟩
    obtain ⟨-, -, -, -, -, -, pN', σN', hsN', hN', elN', -, hNu', -⟩ := sec1_unlock hes hu'
    have := insertsright_0_11111121211111111.«unique_lock.1» hes hl hN hN' (elN.trans elN'.symm)
    omega
  refine ⟨a, ⟨hL, ?_, ?_, by omega, hA, hB, hU⟩, ⟨hL, hA, hB, ⟨k, hak, by omega, hK⟩, fun u hu => ?_⟩,
    pR, σR, hsR, hR, hRp, elR⟩
  · intro e; exact absurd (pub_inj e) (by decide)
  · intro e; exact absurd (pub_inj e) (by decide)
  · obtain ⟨i, hi, hiu, -⟩ := hU u hu; omega

/-- The section of a `Read(s, 'init')` step of section 0: it looked up `'init'` before, and unlocks
    after (its unlock comes after its `InitDevice` step, after its unique `Read` step). -/
theorem look0 (hr : Restrictions (build es)) (hl : LinearE es) {pR : List (Entry Fact Action)}
    {σR : eventReadsstatus_0_11111121111.Vars} {hsR : List Nat}
    (h : StepAt rules es pR eventReadsstatus_0_11111121111 σR hsR) (hv : σR.«status.1» = pub "init") :
    ∃ a, SecLook es σR.«s.1» pR.length Action.Lock_0 Action.Unlock_0 (pub "0") σR.lock a := by
  obtain ⟨a, k, hak, hkR, hA, hB, hK⟩ := read0_back hes h
  rw [hv] at hK
  refine ⟨a, hr.2.2.2.2.2.1, hA, hB, ⟨k, hak, hkR, hK⟩, fun u hu => ?_⟩
  obtain ⟨pI, σI, hsI, hI, elI, -, pN, σN, hsN, hN, elN, hIN, hNu, hi⟩ := sec0_unlock hes hu
  obtain ⟨-, -, pR', σR', hsR', -, -, hR'I, hR', elR', -⟩ := sec0_back hes hr hI
  have := eventReadsstatus_0_11111121111.unique_lock hes hl h hR' (elR'.trans elI).symm
  omega

/-- The section of a `Read(s, 'init')` step of section 1. -/
theorem look1 (hr : Restrictions (build es)) (hl : LinearE es) {pR : List (Entry Fact Action)}
    {σR : eventReadsstatus_0_1111112121111.Vars} {hsR : List Nat}
    (h : StepAt rules es pR eventReadsstatus_0_1111112121111 σR hsR) (hv : σR.«status.2» = pub "init") :
    ∃ a, SecLook es σR.«s.1» pR.length Action.Lock_1 Action.Unlock_1 (pub "1") σR.«lock.1» a := by
  obtain ⟨a, k, hak, hkR, hA, hB, hK⟩ := read1_back hes h
  rw [hv] at hK
  refine ⟨a, hr.2.2.2.2.2.2.1, hA, hB, ⟨k, hak, hkR, hK⟩, fun u hu => ?_⟩
  obtain ⟨pI, σI, hsI, hI, elI, -, pN, σN, hsN, hN, elN, hIN, hNu, hi⟩ := sec1_unlock hes hu
  obtain ⟨-, -, pR', σR', hsR', -, -, hR'I, hR', elR', -⟩ := sec1_back hes hr hI
  have := eventReadsstatus_0_1111112121111.«unique_lock.1» hes hl h hR' (elR'.trans elI).symm
  omega

/-- The section of a `Read(s, 'init')` step of section 2. -/
theorem look2 (hr : Restrictions (build es)) (hl : LinearE es) {pR : List (Entry Fact Action)}
    {σR : eventReadsstatus_0_11111121212111.Vars} {hsR : List Nat}
    (h : StepAt rules es pR eventReadsstatus_0_11111121212111 σR hsR) (hv : σR.«status.3» = pub "init") :
    ∃ a, SecLook es σR.«s.1» pR.length Action.Lock_2 Action.Unlock_2 (pub "2") σR.«lock.2» a := by
  obtain ⟨a, k, hak, hkR, hA, hB, hK⟩ := read2_back hes h
  rw [hv] at hK
  exact ⟨a, hr.2.2.2.2.2.2.2.1, hA, hB, ⟨k, hak, hkR, hK⟩, fun u hu => read2_before_unlock hes hr hl h hu⟩

end Data

end LkKit

open LkKit in
/-- **`uniqInit`**: two `InitDevice(s, ·)` events are one. Of two at `t1 < t2`, the first's section
    inserts `'left'`/`'right'` after `t1`, and the second's section looked up `'init'` before `t2` and
    unlocks after it, so both sections locked at one step (`core`): one lock value, one section, whose
    `InitDevice` step is unique (`unique_lock`), or the two sections' kinds differ (`'0'` and `'1'`),
    which one lock step cannot log. -/
theorem uniqInit_proof : uniqInit := by
  intro tr h hlin hr s st1 st2 t1 t2 ⟨h1, h2⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  have key : ∀ {st1 st2 : Bytes} {t1 t2 : Nat}, ActionAt (build es) t1 (LAction.user (Action.InitDevice s st1)) →
      ActionAt (build es) t2 (LAction.user (Action.InitDevice s st2)) → t1 < t2 → False := by
    intro st1 st2 t1 t2 h1 h2 ht
    obtain ⟨p1, r1, σ1, hs1, hS1, rfl, hm1⟩ := step_of trace_disjoint hes h1
    obtain ⟨p2, r2, σ2, hs2, hS2, rfl, hm2⟩ := step_of trace_disjoint hes h2
    rule_cases mem_rules hS1.mem at hm1 <;> rule_cases mem_rules hS2.mem at hm2 <;>
      simp only [eventInitDevicesleft_0_11111121111111, eventInitDevicesright_0_1111112121111111,
        List.mem_singleton, Action.InitDevice.injEq] at hm1 hm2
    · obtain ⟨a1, hI1, -, -⟩ := init0 hes hr hl hS1
      obtain ⟨a2, -, hR2, -⟩ := init0 hes hr hl hS2
      rw [← hm1.1] at hI1; rw [← hm2.1] at hR2
      obtain rfl := core hes hr hl hI1 hR2 (by simpa using ht)
      have := eventInitDevicesleft_0_11111121111111.unique_lock hes hl hS1 hS2
        (lock_same hes hI1.2.2.2.2.2.1 hR2.2.2.1).2.1
      simp at ht; omega
    · obtain ⟨a1, hI1, -, -⟩ := init0 hes hr hl hS1
      obtain ⟨a2, -, hR2, -⟩ := init1 hes hr hl hS2
      rw [← hm1.1] at hI1; rw [← hm2.1] at hR2
      obtain rfl := core hes hr hl hI1 hR2 (by simpa using ht)
      exact absurd (pub_inj (lock_same hes hI1.2.2.2.2.2.1 hR2.2.2.1).1) (by decide)
    · obtain ⟨a1, hI1, -, -⟩ := init1 hes hr hl hS1
      obtain ⟨a2, -, hR2, -⟩ := init0 hes hr hl hS2
      rw [← hm1.1] at hI1; rw [← hm2.1] at hR2
      obtain rfl := core hes hr hl hI1 hR2 (by simpa using ht)
      exact absurd (pub_inj (lock_same hes hI1.2.2.2.2.2.1 hR2.2.2.1).1) (by decide)
    · obtain ⟨a1, hI1, -, -⟩ := init1 hes hr hl hS1
      obtain ⟨a2, -, hR2, -⟩ := init1 hes hr hl hS2
      rw [← hm1.1] at hI1; rw [← hm2.1] at hR2
      obtain rfl := core hes hr hl hI1 hR2 (by simpa using ht)
      have := eventInitDevicesright_0_1111112121111111.«unique_lock.1» hes hl hS1 hS2
        (lock_same hes hI1.2.2.2.2.2.1 hR2.2.2.1).2.1
      simp at ht; omega
  rcases Nat.lt_trichotomy t1 t2 with hlt | heq | hgt
  · exact (key h1 h2 hlt).elim
  · exact heq
  · exact (key h2 h1 hgt).elim

open LkKit in
/-- **`initnott`**: every `Read(s, 'init')` comes before every `InitDevice(s, st)`. Not at one step
    (no rule logs both). If the `Read` came after, its section looked up `'init'` before it and unlocks
    after it, and the `InitDevice` section inserts after the event, so both sections locked at one
    step (`core`): the same kind (`Lock(pk, l, s)` of one step), so the `Read` is the `InitDevice`
    section's own `Read` step (`unique_lock`), which comes before its `InitDevice`. -/
theorem initnott_proof : initnott := by
  intro tr h hlin hr s st t1 t2 ⟨h1, h2⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  rcases Nat.lt_trichotomy t1 t2 with hlt | heq | hgt
  · exact hlt
  · exfalso
    subst heq
    obtain ⟨pS, rS, σS, hsS, hS, hpos, hm⟩ := step_of trace_disjoint hes h1
    rw [hpos] at h2
    have hm' := act_in_inst trace_disjoint hS h2
    rule_cases mem_rules hS.mem at hm
    all_goals simp at hm'
  · exfalso
    obtain ⟨p1, r1, σ1, hs1, hS1, rfl, hm1⟩ := step_of trace_disjoint hes h1
    obtain ⟨p2, r2, σ2, hs2, hS2, rfl, hm2⟩ := step_of trace_disjoint hes h2
    rule_cases mem_rules hS1.mem at hm1 <;> rule_cases mem_rules hS2.mem at hm2 <;>
      simp only [eventInitDevicesleft_0_11111121111111, eventInitDevicesright_0_1111112121111111,
        eventReadsstatus_0_11111121111, eventReadsstatus_0_1111112121111, eventReadsstatus_0_11111121212111,
        List.mem_singleton, Action.InitDevice.injEq, Action.Read.injEq] at hm1 hm2
    · obtain ⟨a1, hR1⟩ := look0 hes hr hl hS1 hm1.2.symm
      obtain ⟨a2, hI2, -, pR, σR, hsR, hR, hRlt, elR⟩ := init0 hes hr hl hS2
      rw [← hm1.1] at hR1; rw [← hm2.1] at hI2
      obtain rfl := core hes hr hl hI2 hR1 (by simpa using hgt)
      have e := (lock_same hes hI2.2.2.2.2.2.1 hR1.2.2.1).2.1
      have := eventReadsstatus_0_11111121111.unique_lock hes hl hS1 hR (e.symm.trans elR.symm)
      simp at hgt; omega
    · obtain ⟨a1, hR1⟩ := look0 hes hr hl hS1 hm1.2.symm
      obtain ⟨a2, hI2, -, -⟩ := init1 hes hr hl hS2
      rw [← hm1.1] at hR1; rw [← hm2.1] at hI2
      obtain rfl := core hes hr hl hI2 hR1 (by simpa using hgt)
      exact absurd (pub_inj (lock_same hes hI2.2.2.2.2.2.1 hR1.2.2.1).1) (by decide)
    · obtain ⟨a1, hR1⟩ := look1 hes hr hl hS1 hm1.2.symm
      obtain ⟨a2, hI2, -, -⟩ := init0 hes hr hl hS2
      rw [← hm1.1] at hR1; rw [← hm2.1] at hI2
      obtain rfl := core hes hr hl hI2 hR1 (by simpa using hgt)
      exact absurd (pub_inj (lock_same hes hI2.2.2.2.2.2.1 hR1.2.2.1).1) (by decide)
    · obtain ⟨a1, hR1⟩ := look1 hes hr hl hS1 hm1.2.symm
      obtain ⟨a2, hI2, -, pR, σR, hsR, hR, hRlt, elR⟩ := init1 hes hr hl hS2
      rw [← hm1.1] at hR1; rw [← hm2.1] at hI2
      obtain rfl := core hes hr hl hI2 hR1 (by simpa using hgt)
      have e := (lock_same hes hI2.2.2.2.2.2.1 hR1.2.2.1).2.1
      have := eventReadsstatus_0_1111112121111.«unique_lock.1» hes hl hS1 hR (e.symm.trans elR.symm)
      simp at hgt; omega
    · obtain ⟨a1, hR1⟩ := look2 hes hr hl hS1 hm1.2.symm
      obtain ⟨a2, hI2, -, -⟩ := init0 hes hr hl hS2
      rw [← hm1.1] at hR1; rw [← hm2.1] at hI2
      obtain rfl := core hes hr hl hI2 hR1 (by simpa using hgt)
      exact absurd (pub_inj (lock_same hes hI2.2.2.2.2.2.1 hR1.2.2.1).1) (by decide)
    · obtain ⟨a1, hR1⟩ := look2 hes hr hl hS1 hm1.2.symm
      obtain ⟨a2, hI2, -, -⟩ := init1 hes hr hl hS2
      rw [← hm1.1] at hR1; rw [← hm2.1] at hI2
      obtain rfl := core hes hr hl hI2 hR1 (by simpa using hgt)
      exact absurd (pub_inj (lock_same hes hI2.2.2.2.2.2.1 hR1.2.2.1).1) (by decide)

end StatVerif_Security_Device
