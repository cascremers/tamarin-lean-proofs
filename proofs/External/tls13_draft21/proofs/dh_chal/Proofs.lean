import External.tls13_draft21.Shared.Authentication.Signature
import External.tls13_draft21.Shared.ModelChecks.Order
import External.tls13_draft21.proofs.dh_chal.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace TLS_13_dh_chal
open Tamarin.Semantics

theorem one_C0_per_tid.proof : one_C0_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by simp only [Fact.inst]; decide +kernel)
    (by simp only [Fact.inst]; decide +kernel) rfl rfl h.1 h.2

#tamarin_check_axioms one_C0_per_tid.proof

theorem one_C1_retry_per_tid.proof : one_C1_retry_per_tid := by
  intro tr adm θ _ tid _ i j h
  obtain ⟨ex, valid, rfl⟩ := adm.1
  let R := TLS_13_dh_chal.deep.rules
  let cls := TLS13Draft21.cls
  let unused := fun xs : List (MsgE FV PV TLS_13_dh_chal.deep.sig.equations) =>
    xs[0]? = some (cls tid) ∧ xs[9]? = some (cls (.pub "0".toUTF8))
  have single : LinearStages.Single (T := TLS_13_dh_chal.deep) ex "F_State_C1" unused := by
    apply LinearStages.transfer valid (LinearStages.fresh valid (by decide +kernel) (cls tid))
    intro ep member k σ _ state
    change ep ∈ [(R[2], R[2].conclusions[0]), (R[3], R[3].conclusions[2]),
      (R[23], R[23].conclusions[0]), (R[24], R[24].conclusions[2])] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨by decide +kernel, R[2].premises[0], List.getElem_mem .., rfl, rfl,
        congrArg (fun x => [x]) (Option.some.inj state.1)⟩
    · exact False.elim (TLS13Draft21.different (by decide : "hrr" ≠ "0") (Option.some.inj state.2))
    · exact ⟨by decide +kernel, R[23].premises[0], List.getElem_mem .., rfl, rfl,
        congrArg (fun x => [x]) (Option.some.inj state.1)⟩
    · exact False.elim (TLS13Draft21.different (by decide : "hrr" ≠ "0") (Option.some.inj state.2))
  have use {t} (seen : ex.trace.actionOccursAt ⟨"C1_retry",false,[cls tid]⟩ t) :
      ∃ k σ, Execution.Fired TLS_13_dh_chal.deep ex k R[3] σ ∧ t = ((k+1 : Nat) : Rat) ∧
        unused (R[3].premises[0].inst TLS_13_dh_chal.deep.sig.equations σ).args := by
    obtain ⟨ep, member, σ, k, fired, time, eq⟩ := Execution.fired_of_action valid seen
    change ep ∈ [(R[3], R[3].actions[0])] at member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨k, σ, fired, time, congrArg (fun f => f.args[0]?) eq, rfl⟩
  obtain ⟨k, σ, first, ti, left⟩ := use h.1
  obtain ⟨l, τ, second, tj, right⟩ := use h.2
  have eq := LinearStages.unique single first second (List.getElem_mem ..) (List.getElem_mem ..)
    rfl rfl rfl rfl left right
  subst l
  exact ti.trans tj.symm

#tamarin_check_axioms one_C1_retry_per_tid.proof

theorem one_S1_per_tid.proof : one_S1_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_dh_chal.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_per_tid.proof

theorem one_C1_per_tid.proof : one_C1_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_dh_chal.deep)
    [("F_State_C1", 0)]
    [("C1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_per_tid.proof

theorem dh_exp_invariant.proof : dh_exp_invariant := by
  intro tr adm θ _ tid _ actor _ x _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_dh_chal.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_dh_chal.deep
      ⟨"DH", false, [.arg 0, .arg 1, .arg 2]⟩
      ⟨"RevDHExp", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"DHExp", false, [.arg 1, .arg 2, .arg 0]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls x]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls tid, cls actor, cls x] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"DH", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms dh_exp_invariant.proof

theorem one_dh_per_x.proof : one_dh_per_x := by
  intro tr adm θ _ tid _ tid2 _ x _ actor _ actor2 _ i j h
  exact Theory.fresh_action_time adm.1 (by decide +kernel) 2 2
    (by simp only [Fact.inst]; decide +kernel)
    (by simp only [Fact.inst]; decide +kernel) rfl rfl h.1 h.2

#tamarin_check_axioms one_dh_per_x.proof

theorem rev_dh_ordering.proof : rev_dh_ordering := by
  intro tr adm θ _ tid _ actor _ x _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_dh_chal.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_dh_chal.deep
      ⟨"DH", false, [.arg 0, .arg 1, .arg 2]⟩
      ⟨"DeleteDH", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"DHExp", false, [.arg 1, .arg 2, .arg 0]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls x]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls tid, cls actor, cls x] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"DH", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2] at occurred
  refine ⟨⟨prior, occurred, earlier⟩, ?_⟩
  intro r reveal
  exact TLS13Draft21.before adm.1 [("DHExp", 0)] "DeleteDH" 2 "RevDHExp" 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl seen reveal

#tamarin_check_axioms rev_dh_ordering.proof

end TLS_13_dh_chal
