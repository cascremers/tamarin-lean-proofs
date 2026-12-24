import External.tls13_draft21.Shared.Authentication.Signature
import External.tls13_draft21.proofs.uniqueness.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace TLS13_uniqueness
open Tamarin.Semantics

theorem one_C0_per_tid.proof : one_C0_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by simp only [Fact.inst]; decide +kernel)
    (by simp only [Fact.inst]; decide +kernel) rfl rfl h.1 h.2

#tamarin_check_axioms one_C0_per_tid.proof

theorem one_C1_per_tid.proof : one_C1_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0)]
    [("C1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_per_tid.proof

theorem one_C1_retry_per_tid.proof : one_C1_retry_per_tid := by
  intro tr adm θ _ tid _ i j h
  obtain ⟨ex, valid, rfl⟩ := adm.1
  let R := TLS13_uniqueness.deep.rules
  let cls := TLS13Draft21.cls
  let unused := fun xs : List (MsgE FV PV TLS13_uniqueness.deep.sig.equations) =>
    xs[0]? = some (cls tid) ∧ xs[9]? = some (cls (.pub "0".toUTF8))
  have single : LinearStages.Single (T := TLS13_uniqueness.deep) ex "F_State_C1" unused := by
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
      ∃ k σ, Execution.Fired TLS13_uniqueness.deep ex k R[3] σ ∧ t = ((k+1 : Nat) : Rat) ∧
        unused (R[3].premises[0].inst TLS13_uniqueness.deep.sig.equations σ).args := by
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
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_per_tid.proof

theorem one_S1_PSK_per_tid.proof : one_S1_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_PSK_per_tid.proof

theorem one_S1_PSK_DHE_per_tid.proof : one_S1_PSK_DHE_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_PSK_DHE_per_tid.proof

theorem one_C1_PSK_per_tid.proof : one_C1_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0)]
    [("C1_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_PSK_per_tid.proof

theorem one_C1_PSK_DHE_per_tid.proof : one_C1_PSK_DHE_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0)]
    [("C1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_PSK_DHE_per_tid.proof

theorem one_S2a_per_tid.proof : one_S2a_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0)]
    [("S2a", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2a_per_tid.proof

theorem one_S2b_per_tid.proof : one_S2b_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0)]
    [("S2b", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2b_per_tid.proof

theorem one_S2c_per_tid.proof : one_S2c_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0)]
    [("S2c", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2c_per_tid.proof

theorem one_S2c_req_per_tid.proof : one_S2c_req_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0)]
    [("S2c_req", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2c_req_per_tid.proof

theorem one_S2d_per_tid.proof : one_S2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_per_tid.proof

theorem one_S2d_PSK_per_tid.proof : one_S2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_PSK_per_tid.proof

theorem one_C2a_per_tid.proof : one_C2a_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0)]
    [("C2a", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2a_per_tid.proof

theorem one_C2b_per_tid.proof : one_C2b_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0)]
    [("C2b", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2b_per_tid.proof

theorem one_C2c_per_tid.proof : one_C2c_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0)]
    [("C2c", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2c_per_tid.proof

theorem one_C2c_req_per_tid.proof : one_C2c_req_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0)]
    [("C2c_req", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2c_req_per_tid.proof

theorem one_C2d_per_tid.proof : one_C2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_per_tid.proof

theorem one_C2d_PSK_per_tid.proof : one_C2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_PSK_per_tid.proof

theorem one_C3_per_tid.proof : one_C3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_per_tid.proof

theorem one_C3_cert_per_tid.proof : one_C3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_cert_per_tid.proof

theorem one_S3_per_tid.proof : one_S3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_per_tid.proof

theorem one_S3_cert_per_tid.proof : one_S3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_cert_per_tid.proof

theorem S1_vs_S1_PSK_DHE.proof : S1_vs_S1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1", 0), ("S1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S1" "S1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S1_vs_S1_PSK_DHE.proof

theorem S1_PSK_vs_S1_PSK_DHE.proof : S1_PSK_vs_S1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK", 0), ("S1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S1_PSK" "S1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S1_PSK_vs_S1_PSK_DHE.proof

theorem S1_PSK_vs_S1.proof : S1_PSK_vs_S1 := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK", 0), ("S1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S1_PSK" "S1" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S1_PSK_vs_S1.proof

theorem C1_vs_C1_PSK_DHE.proof : C1_vs_C1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0)]
    [("C1", 0), ("C1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C1" "C1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C1_vs_C1_PSK_DHE.proof

theorem C1_PSK_vs_C1_PSK_DHE.proof : C1_PSK_vs_C1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0)]
    [("C1_PSK", 0), ("C1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C1_PSK" "C1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C1_PSK_vs_C1_PSK_DHE.proof

theorem C1_PSK_vs_C1.proof : C1_PSK_vs_C1 := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0)]
    [("C1_PSK", 0), ("C1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C1_PSK" "C1" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C1_PSK_vs_C1.proof

theorem S3_vs_S3_cert.proof : S3_vs_S3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0), ("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S3" "S3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S3_vs_S3_cert.proof

theorem C3_vs_C3_cert.proof : C3_vs_C3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0), ("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C3" "C3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C3_vs_C3_cert.proof

theorem S2d_vs_S2d_PSK.proof : S2d_vs_S2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0), ("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S2d" "S2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S2d_vs_S2d_PSK.proof

theorem C2d_vs_C2d_PSK.proof : C2d_vs_C2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS13_uniqueness.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0), ("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C2d" "C2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C2d_vs_C2d_PSK.proof

end TLS13_uniqueness
