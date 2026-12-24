/-
  Design document §16 (D70): `adv_can_guess_counter` of
  `examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM.spthy`, from the origin lemmas,
  without hypotheses (the theory's user equations play no role).

  A Yubikey's button press reads `!Succ(tc, Stc)` for its counter `tc`. That fact is made by
  `InitSucc` or `StepSucc`, which receive their first component `In(tc)`, and an `In(m)` fact is
  stored right after the `isend` of `m`, which logs `K(m)` (`in_origin`). So `K(tc)` was logged
  before the press.
-/
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace YubikeyHSM

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

section

variable {es : List (Entry Fact Action)}

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

/-- A received message was sent by the attacker, whose `isend` logged `K` before. -/
theorem in_k (hes : ReachableE rules es) {k : Nat} {m : Bytes} (hk : es[k]? = some (.st (.In m))) :
    ∃ j, j < k ∧ ActionAt (build es) j (LAction.K m : LAction Action) := by
  obtain ⟨pre, ⟨post, hpost⟩, rfl, -, -⟩ := in_origin hes hk
  refine ⟨pre.length, by omega, (actionAt_build trace_disjoint es _ _).2 ⟨isendInst m, ?_, by simp [isendInst]⟩⟩
  rw [← hpost]; simp

/-- The first component of a stored `!Succ(x, y)` was received, so `K(x)` was logged before. -/
theorem succ_k (hes : ReachableE rules es) {s : Nat} {x y : Bytes}
    (hs : es[s]? = some (.st (.user (Fact.Succ x y)))) : ∃ j, j < s ∧ ActionAt (build es) j (LAction.K x : LAction Action) := by
  obtain ⟨pre, r, σ, hs', k, hk, hstep, hf, rfl⟩ := fact_origin hes hs
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [InitSucc, StepSucc, SimpleSmaller, ZExtendedSmaller, isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  · simp only [InitSucc, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Succ.injEq] at hf
      obtain ⟨t, htlt, ht⟩ := prem_get hstep 0 (by simp [InitSucc])
      simp only [InitSucc, List.getElem_cons_zero, Prem.fact] at ht
      rw [hf.1] at ht
      obtain ⟨j, hjt, hj⟩ := in_k hes ht
      exact ⟨j, by omega, hj⟩
  · simp only [StepSucc, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Succ.injEq] at hf
      obtain ⟨t, htlt, ht⟩ := prem_get hstep 0 (by simp [StepSucc])
      simp only [StepSucc, List.getElem_cons_zero, Prem.fact] at ht
      rw [hf.1] at ht
      obtain ⟨j, hjt, hj⟩ := in_k hes ht
      exact ⟨j, by omega, hj⟩

end

/-- **`adv_can_guess_counter`**: the counter of a button press was known to the attacker before
    (`succ_k` on the press's `!Succ(tc, Stc)`). -/
theorem adv_can_guess_counter_proof : adv_can_guess_counter := by
  intro tr h _ _ pid sc t2 hp
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hp
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [InitSucc, StepSucc, SimpleSmaller, ZExtendedSmaller, isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  simp only [Yubikey_PressButton, List.mem_cons, List.not_mem_nil, or_false, Action.YubiPress.injEq,
    reduceCtorEq] at hm
  obtain ⟨-, rfl⟩ := hm
  obtain ⟨t, htlt, ht⟩ := prem_get hst 3 (by simp [Yubikey_PressButton])
  simp only [Yubikey_PressButton, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨j, hjt, hj⟩ := succ_k hes ht
  exact ⟨j, hj, by omega⟩

end YubikeyHSM
