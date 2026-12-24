import External.tls13_draft21.proofs.injective_auth.StreamAgreement
import External.tls13_draft21.Shared.Secrecy.Forward
import External.tls13_draft21.Shared.Authentication.Witness
import External.tls13_draft21.Shared.Authentication.Conditions
import External.tls13_draft21.Shared.Authentication.Authentication
import External.tls13_draft21.Shared.KeySchedule.Session
import External.tls13_draft21.Shared.Handshake.Finished
import External.tls13_draft21.Shared.Resumption.Identity
import External.tls13_draft21.Shared.Authentication.Signature
import External.tls13_draft21.proofs.injective_auth.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace TLS_13_lemmas
open Tamarin.Semantics

open TLS13Draft21

theorem one_C0_per_tid.proof : one_C0_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by simp only [Fact.inst]; decide +kernel)
    (by simp only [Fact.inst]; decide +kernel) rfl rfl h.1 h.2

#tamarin_check_axioms one_C0_per_tid.proof

theorem one_C1_per_tid.proof : one_C1_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0)]
    [("C1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_per_tid.proof

theorem one_C1_retry_per_tid.proof : one_C1_retry_per_tid := by
  intro tr adm θ _ tid _ i j h
  obtain ⟨ex, valid, rfl⟩ := adm.1
  let R := TLS_13_lemmas.deep.rules
  let cls := TLS13Draft21.cls
  let unused := fun xs : List (MsgE FV PV TLS_13_lemmas.deep.sig.equations) =>
    xs[0]? = some (cls tid) ∧ xs[9]? = some (cls (.pub "0".toUTF8))
  have single : LinearStages.Single (T := TLS_13_lemmas.deep) ex "F_State_C1" unused := by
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
      ∃ k σ, Execution.Fired TLS_13_lemmas.deep ex k R[3] σ ∧ t = ((k+1 : Nat) : Rat) ∧
        unused (R[3].premises[0].inst TLS_13_lemmas.deep.sig.equations σ).args := by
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
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_per_tid.proof

theorem one_S1_PSK_per_tid.proof : one_S1_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_PSK_per_tid.proof

theorem one_S1_PSK_DHE_per_tid.proof : one_S1_PSK_DHE_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S1_PSK_DHE_per_tid.proof

theorem one_C1_PSK_per_tid.proof : one_C1_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0)]
    [("C1_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_PSK_per_tid.proof

theorem one_C1_PSK_DHE_per_tid.proof : one_C1_PSK_DHE_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0)]
    [("C1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C1_PSK_DHE_per_tid.proof

theorem one_S2a_per_tid.proof : one_S2a_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0)]
    [("S2a", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2a_per_tid.proof

theorem one_S2b_per_tid.proof : one_S2b_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0)]
    [("S2b", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2b_per_tid.proof

theorem one_S2c_per_tid.proof : one_S2c_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0)]
    [("S2c", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2c_per_tid.proof

theorem one_S2c_req_per_tid.proof : one_S2c_req_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0)]
    [("S2c_req", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2c_req_per_tid.proof

theorem one_S2d_per_tid.proof : one_S2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_per_tid.proof

theorem one_S2d_PSK_per_tid.proof : one_S2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_PSK_per_tid.proof

theorem one_C2a_per_tid.proof : one_C2a_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0)]
    [("C2a", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2a_per_tid.proof

theorem one_C2b_per_tid.proof : one_C2b_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0)]
    [("C2b", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2b_per_tid.proof

theorem one_C2c_per_tid.proof : one_C2c_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0)]
    [("C2c", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2c_per_tid.proof

theorem one_C2c_req_per_tid.proof : one_C2c_req_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0)]
    [("C2c_req", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2c_req_per_tid.proof

theorem one_C2d_per_tid.proof : one_C2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_per_tid.proof

theorem one_C2d_PSK_per_tid.proof : one_C2d_PSK_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_PSK_per_tid.proof

theorem one_C3_per_tid.proof : one_C3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_per_tid.proof

theorem one_C3_cert_per_tid.proof : one_C3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_cert_per_tid.proof

theorem one_S3_per_tid.proof : one_S3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_per_tid.proof

theorem one_S3_cert_per_tid.proof : one_S3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_cert_per_tid.proof

theorem S1_vs_S1_PSK_DHE.proof : S1_vs_S1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1", 0), ("S1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S1" "S1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S1_vs_S1_PSK_DHE.proof

theorem S1_PSK_vs_S1_PSK_DHE.proof : S1_PSK_vs_S1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK", 0), ("S1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S1_PSK" "S1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S1_PSK_vs_S1_PSK_DHE.proof

theorem S1_PSK_vs_S1.proof : S1_PSK_vs_S1 := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0)]
    [("S1_PSK", 0), ("S1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S1_PSK" "S1" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S1_PSK_vs_S1.proof

theorem C1_vs_C1_PSK_DHE.proof : C1_vs_C1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0)]
    [("C1", 0), ("C1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C1" "C1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C1_vs_C1_PSK_DHE.proof

theorem C1_PSK_vs_C1_PSK_DHE.proof : C1_PSK_vs_C1_PSK_DHE := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0)]
    [("C1_PSK", 0), ("C1_PSK_DHE", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C1_PSK" "C1_PSK_DHE" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C1_PSK_vs_C1_PSK_DHE.proof

theorem C1_PSK_vs_C1.proof : C1_PSK_vs_C1 := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0)]
    [("C1_PSK", 0), ("C1", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C1_PSK" "C1" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C1_PSK_vs_C1.proof

theorem S3_vs_S3_cert.proof : S3_vs_S3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0), ("F_State_S3", 0)]
    [("S3", 0), ("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S3" "S3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S3_vs_S3_cert.proof

theorem C3_vs_C3_cert.proof : C3_vs_C3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0), ("F_State_C3", 0)]
    [("C3", 0), ("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C3" "C3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C3_vs_C3_cert.proof

theorem S2d_vs_S2d_PSK.proof : S2d_vs_S2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_S0", 0), ("F_State_S1", 0), ("F_State_S2a", 0), ("F_State_S2b", 0), ("F_State_S2c", 0), ("F_State_S2d", 0)]
    [("S2d", 0), ("S2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S2d" "S2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms S2d_vs_S2d_PSK.proof

theorem C2d_vs_C2d_PSK.proof : C2d_vs_C2d_PSK := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := TLS_13_lemmas.deep)
    [("F_State_C1", 0), ("F_State_C2a", 0), ("F_State_C2b", 0), ("F_State_C2c", 0), ("F_State_C2d", 0)]
    [("C2d", 0), ("C2d_PSK", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C2d" "C2d_PSK" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms C2d_vs_C2d_PSK.proof

theorem hsms_derive.proof : hsms_derive := by
  intro tr adm θ _ tid _ actor _ role _ hs _ ms _ i seen
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, _⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_lemmas.deep
      (sourceHS true) (targetHS true) (keyStages "L" true) 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls (pair hs ms)]) rfl
  have key : some [cls (xs 0), cls (pair (xs 3) (derive (xs 3)))] =
      some [cls tid, cls (pair hs ms)] := by
    conv => lhs; simp only [pair, derive, cls, Msg.cls_app, List.map_cons, List.map_nil]
    exact same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at key
  obtain ⟨hhs, hms⟩ := pairParts key.2
  exact Msg.cls_eq_iff.mp (hms.symm.trans (deriveCong hhs))

#tamarin_check_axioms hsms_derive.proof

theorem posths_rms.proof : posths_rms := by
  intro tr adm θ hθ tid _ actor _ role _ hs hhs rms _ peer _ auth _ m _ i seen
  have stable : PostCheck TLS_13_lemmas.deep "L" true := by constructor <;> decide +kernel
  obtain ⟨j,b,c,rrms,earlier,fields⟩ :=
    priorRow (T := TLS_13_lemmas.deep) adm.1 stable (tid := tid) (actor := actor) (role := role)
      (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen
  rw [(fields rfl).1,(fields rfl).2] at rrms
  obtain ⟨⟨a,p,ha,hp,pairEq⟩,keyEq⟩ :=
    TLS13Draft21.State.postFacts (T := TLS_13_lemmas.deep) adm.1 (by decide +kernel)
      (tid := tid) (actor := actor) (role := role)
      (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen
  have built : (derive hs).Built TLS13Draft21.sig := by
    refine .app _ _ rfl ?_
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact .pub _
    · exact hhs
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have previous := Identity.witness (T := TLS_13_lemmas.deep) adm.1 neq (by decide +kernel)
    (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := m) seen ha pairEq
  refine ⟨a, ha, p, hp, derive hs, built, j,
    ⟨⟨⟨⟨rrms, Msg.cls_eq_iff.mp (Eq.refl (cls (derive hs)))⟩, Msg.cls_eq_iff.mp keyEq⟩,
      earlier⟩, Msg.cls_eq_iff.mp pairEq⟩, ?_⟩
  rcases previous with ⟨v,hv,k,act,lt⟩ | ⟨v,hv,k,act,server,authPeer,le⟩
  · rw [Identity.idRow] at act
    exact Or.inl ⟨v,hv,k,act,lt⟩
  · rw [Identity.idRow] at act
    exact Or.inr ⟨v,hv,k,⟨⟨act,Msg.cls_eq_iff.mp server⟩,Msg.cls_eq_iff.mp authPeer⟩,le⟩

#tamarin_check_axioms posths_rms.proof

theorem matching_transcripts_posths.proof : matching_transcripts_posths := by
  intro tr adm θ hθ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ role _ role2 _
    rms _ rms2 _ m _ i j h
  have checks : (TLS_13_lemmas.deep.protocolAndDeductionRules ++ [freshRule]).all Finished.check = true := by
    decide +kernel
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have first := Finished.binding (T := TLS_13_lemmas.deep) adm.1 accepted checks
    (tid := tid) (actor := actor) (who := role) (peer := peer2) (rms := rms) (m := m) h.1.1
  have second := Finished.binding (T := TLS_13_lemmas.deep) adm.1 accepted checks
    (tid := tid2) (actor := peer) (who := role2) (peer := actor2) (rms := rms2) (m := m) h.1.2
  exact Msg.cls_eq_iff.mp (Finished.agree first second)

#tamarin_check_axioms matching_transcripts_posths.proof

theorem matching_rms_posths.proof : matching_rms_posths := by
  intro tr adm θ _ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ role _ role2 _
    rms _ m hm m' hm' i j h
  have shape : (TLS_13_lemmas.deep.actionPatterns "RRMS").all rmsShape = true := by decide +kernel
  obtain ⟨a, ha, σ, _, left⟩ := TLS_13_lemmas.deep.action_origin adm.1 h.1.1
  obtain ⟨b, hb, τ, _, right⟩ := TLS_13_lemmas.deep.action_origin adm.1 h.1.2
  obtain ⟨ms, e⟩ := keyShape (σ := σ) (peer := peer2) (rms := rms) (m := m)
    (List.all_eq_true.mp shape a ha) (congrArg (fun f => f.args[3]?) left)
  obtain ⟨ms', e'⟩ := keyShape (σ := τ) (peer := actor2) (rms := rms) (m := m')
    (List.all_eq_true.mp shape b hb) (congrArg (fun f => f.args[3]?) right)
  exact Msg.cls_eq_iff.mp (sameTranscript hm hm' (e.trans e'.symm))

#tamarin_check_axioms matching_rms_posths.proof

theorem invariant_post_hs.proof : invariant_post_hs := by
  intro tr adm θ _ tid _ actor _ peer _ peer2 _ role _ hs _ hs2 _ rms _ rms2 _
    auth _ auth2 _ msgs _ msgs2 _ i j h
  have stable : PostCheck TLS_13_lemmas.deep "L" true := by constructor <;> decide +kernel
  have handshake : PostCheck TLS_13_lemmas.deep "L" false := by constructor <;> decide +kernel
  have e := postStable (T := TLS_13_lemmas.deep) adm.1 stable (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := msgs)
    (hs' := hs2) (rms' := rms2) (peer' := peer2) (status' := auth2) (m' := msgs2) h.1 h.2
  have f := postStable (T := TLS_13_lemmas.deep) adm.1 handshake (tid := tid) (actor := actor) (role := role)
    (hs := hs) (rms := rms) (peer := peer) (status := auth) (m := msgs)
    (hs' := hs2) (rms' := rms2) (peer' := peer2) (status' := auth2) (m' := msgs2) h.1 h.2
  obtain ⟨ep, rest⟩ := pairParts e
  obtain ⟨er, em⟩ := pairParts rest
  exact ⟨⟨⟨Msg.cls_eq_iff.mp ep, Msg.cls_eq_iff.mp er⟩, Msg.cls_eq_iff.mp em⟩, Msg.cls_eq_iff.mp f⟩

#tamarin_check_axioms invariant_post_hs.proof

theorem unique_session_keys.proof : unique_session_keys := by
  intro tr adm θ _ tid _ tid2 _ actor _ peer _ peer2 _ kr _ kw _ auth _ auth2 _ i j h
  exact Session.unique (T := TLS_13_lemmas.deep) (tid := tid) (tid' := tid2) (actor := actor)
    (peer := peer) (peer' := peer2) (status := auth) (status' := auth2) (kr := kr) (kw := kw)
    adm.1 (by decide +kernel) (by constructor <;> decide +kernel) (by decide +kernel) h.1 h.2

#tamarin_check_axioms unique_session_keys.proof

theorem consistent_nonces.proof : consistent_nonces := by
  intro tr adm θ _ tid _ actor _ role _ nonces _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_lemmas.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_lemmas.deep
      ⟨"RNonces", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩
      ⟨"CNonces", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩
      [⟨"F_State_C2a", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C2b", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C2c", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C2d", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_C3", false, [.arg 0, .arg 1, .pub "client", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2a", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2b", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2c", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S2d", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩,
       ⟨"F_State_S3", false, [.arg 0, .arg 1, .pub "server", .app "pair" [.arg 5, .arg 6]]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls role, cls nonces]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)] = some [cls tid, cls actor, cls role, cls nonces] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"RNonces", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2.1, same.2.2.2] at occurred
  exact ⟨prior, occurred⟩

#tamarin_check_axioms consistent_nonces.proof

theorem tid_invariant.proof : tid_invariant := by
  intro tr adm θ _ tid _ actor _ role _ i seen
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) TLS_13_lemmas.deep.sig.equations
  obtain ⟨prior, xs, _, ⟨occurred, same⟩, earlier⟩ :=
    CausalPredecessor.priorTermArguments TLS_13_lemmas.deep
      ⟨"Start", false, [.arg 0, .arg 1, .arg 2]⟩
      ⟨"Instance", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"F_State_C1", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2a", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2b", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2c", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C2d", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_C3", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"L_State_C4", false, [.arg 0, .arg 1, .pub "client"]⟩,
       ⟨"F_State_S0", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S1", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2a", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2b", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2c", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S2d", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"F_State_S3", false, [.arg 0, .arg 1, .pub "server"]⟩,
       ⟨"L_State_S4", false, [.arg 0, .arg 1, .pub "server"]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 seen (k := [cls tid, cls actor, cls role]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2)] = some [cls tid, cls actor, cls role] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  change tr.actionOccursAt ⟨"Start", false, [cls (xs 0), cls (xs 1), cls (xs 2)]⟩ prior at occurred
  rw [same.1, same.2.1, same.2.2] at occurred
  exact ⟨prior, occurred, earlier⟩

#tamarin_check_axioms tid_invariant.proof

theorem one_start_per_tid.proof : one_start_per_tid := by
  intro tr adm θ _ tid _ actor _ actor2 _ role _ role2 _ i j h
  exact Theory.fresh_action_time adm.1 (by decide +kernel) 0 0
    (by simp only [Fact.inst]; decide +kernel)
    (by simp only [Fact.inst]; decide +kernel) rfl rfl h.1 h.2

#tamarin_check_axioms one_start_per_tid.proof

theorem auth_psk.proof : auth_psk := by
  intro tr adm θ hθ tid _ tid2 _ actor _ actor2 _ role _ role2 _ peer _ peer2 _ rms _ m _ aas _ i j k h
  have layout : Authentication.Layout TLS_13_lemmas.deep "L" := by
    constructor
    · constructor
      · constructor
        · constructor
          · constructor <;> first | rfl | decide +kernel
          all_goals first | rfl | decide +kernel
        all_goals first | decide +kernel | (constructor <;> decide +kernel)
      all_goals decide +kernel
    · constructor <;> decide +kernel
    all_goals decide +kernel
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have left : Lineage.Session tr (cls tid) (cls actor) (cls role) (cls rms) := by
    refine ⟨cls peer2,cls m,i,?_⟩
    rw [← Transcript.make,← Transcript.make]
    exact h.1.1.1
  have right : Lineage.Session tr (cls tid2) (cls peer) (cls role2) (cls rms) := by
    refine ⟨cls actor2,cls m,j,?_⟩
    rw [← Transcript.make,← Transcript.make]
    exact h.1.1.2
  have event : Peer.Event tr k (cls tid) (cls actor) (cls role) (cls peer2) := by
    refine ⟨"CIdentity",.inl rfl,cls aas,?_⟩
    rw [← Transcript.make aas (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases leak : Credentials.Revealed ex (cls peer2) k
  · exact Or.inr leak
  exact Or.inl (Msg.cls_eq_iff.mp (Authentication.binding layout valid neq accepted left right
    (fun eq => h.2 (Msg.cls_eq_iff.mp eq)) event leak))

#tamarin_check_axioms auth_psk.proof

private theorem confidentialityLayout : Conditions.Layout TLS_13_lemmas.deep := by
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor <;> first | rfl | decide +kernel
            · constructor
              · constructor <;> decide +kernel
              all_goals decide +kernel
            · constructor <;> rfl
            all_goals decide +kernel
          · constructor
            · constructor
              · constructor
                · constructor
                  · constructor
                    · constructor <;> first | rfl | decide +kernel
                    all_goals first | rfl | decide +kernel
                  all_goals first | decide +kernel | (constructor <;> decide +kernel)
                all_goals decide +kernel
              · constructor <;> decide +kernel
              all_goals decide +kernel
            · constructor <;> rfl
          · decide +kernel
        · decide +kernel
      all_goals decide +kernel
    · rfl
    all_goals decide +kernel
  all_goals decide +kernel

theorem secret_session_keys.proof : secret_session_keys := by
  intro tr adm θ hθ tid _ actor _ peer _ kw _ kr _ pas _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have session : tr.actionOccursAt (row "SessionKey" [cls tid,cls actor,cls peer,
      Transcript.join (cls pas) (Marks.lit "auth"),Transcript.join (cls kw) (cls kr)]) i := by
    rw [← Transcript.make pas (.pub "auth".toUTF8),← Transcript.make kw kr]
    exact h.1.1.1.1.1
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  rintro ⟨j,known⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) j :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  exact SessionAuthentication.hidden layout.traffic valid neq accepted
    (SessionAuthentication.recorded layout.traffic valid neq session) clean safe known

#tamarin_check_axioms secret_session_keys.proof

private theorem agreementLayout : Witness.Layout TLS_13_lemmas.deep := by
  constructor
  · constructor
    · constructor
      · exact confidentialityLayout
      all_goals first | rfl | decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

theorem entity_authentication.proof : entity_authentication := by
  intro tr adm θ hθ tid _ actor _ peer _ nonces _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "client"),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.nonces agreementLayout.agreement valid paired (n := cls nonces) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inl rfl) seen
  have role := Witness.sideEq (c := true) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms entity_authentication.proof

theorem transcript_agreement.proof : transcript_agreement := by
  intro tr adm θ hθ tid _ actor _ peer _ transcript _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "client"),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.transcript agreementLayout.agreement valid paired (m := cls transcript) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inr rfl) seen
  have role := Witness.sideEq (c := true) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms transcript_agreement.proof

theorem secret_session_keys_pfs.proof : secret_session_keys_pfs := by
  intro tr adm θ hθ tid _ actor _ peer _ role _ kw _ kr _ pas _ mode _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have forward : Anchor.Layout TLS_13_lemmas.deep := by
    constructor
    · exact agreementLayout
    all_goals decide +kernel
  have session : tr.actionOccursAt (row "SessionKey" [cls tid,cls actor,cls peer,
      Transcript.join (cls pas) (Marks.lit "auth"),Transcript.join (cls kw) (cls kr)]) i := by
    rw [← Transcript.make pas (.pub "auth".toUTF8),← Transcript.make kw kr]
    exact h.1.1.1.1.1.1.1
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev lt => h.1.1.2 ⟨x,hx,u,ev,lt⟩)
      (fun x hx u ev lt => h.1.2 ⟨x,hx,u,ev,lt⟩)
  rintro ⟨j,known⟩
  exact Forward.hidden forward valid neq accepted session (mode := cls mode) (who := cls role)
    h.1.1.1.1.1.1.2 clean safe (fun eq => h.2 (Msg.cls_eq_iff.mp eq)) known

#tamarin_check_axioms secret_session_keys_pfs.proof

theorem mutual_entity_authentication.proof : mutual_entity_authentication := by
  intro tr adm θ hθ tid _ actor _ peer _ nonces _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "server"),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.nonces agreementLayout.agreement valid paired (n := cls nonces) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inl rfl) seen
  have role := Witness.sideEq (c := false) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms mutual_entity_authentication.proof

theorem mutual_transcript_agreement.proof : mutual_transcript_agreement := by
  intro tr adm θ hθ tid _ actor _ transcript _ peer _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(Marks.lit "server"),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.transcript agreementLayout.agreement valid paired (m := cls transcript) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inr rfl) seen
  have role := Witness.sideEq (c := false) sideEq
  subst c
  exact ⟨id,built,j,seen,lt⟩

#tamarin_check_axioms mutual_transcript_agreement.proof

theorem injective_mutual_entity_authentication.proof : injective_mutual_entity_authentication := by
  intro tr adm θ hθ tid _ actor _ peer _ role _ nonces _ status _ i h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have identity : tr.actionOccursAt (row "CIdentity" [cls tid,cls actor,(cls role),
      Transcript.join (cls peer) (Transcript.join (cls status) (Marks.lit "auth"))]) i := by
    rw [← Transcript.make status (.pub "auth".toUTF8),← Transcript.make]
    exact h.1.1.1.1.1.2
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨h.1.1.1.1.2,Conditions.protectedDH layout valid h.1.1.2,
      Conditions.protectedDH layout valid h.1.1.1.2⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => h.1.2 ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => h.2 ⟨x,hx,u,ev⟩)
  have paired := Agreement.handshake agreementLayout.agreement valid neq accepted identity clean safe
  obtain ⟨c,sideEq,other,j,seen,lt⟩ :=
    Agreement.nonces agreementLayout.agreement valid paired (n := cls nonces) h.1.1.1.1.1.1
  obtain ⟨id,built,rfl⟩ := Witness.id agreementLayout valid (.inl rfl) seen
  refine ⟨.pub (side (!c)).toUTF8,.pub _,id,built,j,⟨⟨seen,lt⟩,?_⟩,?_⟩
  · intro eq
    exact Agreement.distinct c (sideEq.symm.trans (Msg.cls_eq_iff.mpr eq))
  · intro tid' _ peer' _ k observed
    exact Witness.unique agreementLayout valid observed seen

#tamarin_check_axioms injective_mutual_entity_authentication.proof

theorem session_key_agreement.proof : session_key_agreement := by
  intro tr adm θ hθ tid _ tid2 _ actor _ peer _ actor2 _ peer2 _ nonces _ kw _ kr _ kw2 _ kr2 _ cas _ as2 _ i j k l h
  have layout := confidentialityLayout
  have accepted : Finished.Accepts tr := by
    intro x y hx hy t seen
    exact Msg.cls_eq_iff.mpr (adm.2 Eq_check_succeed.deep (.head _) θ hθ x hx y hy t seen)
  have neq : Identity.NoEqual tr := by
    intro t event
    exact adm.2 Neq_check_succeed.deep (.tail _ (.head _)) θ hθ
      (.pub "na".toUTF8) (.pub _) (.pub "na".toUTF8) (.pub _) t event (.refl _)
  have forward : Anchor.Layout TLS_13_lemmas.deep := by
    constructor
    · exact agreementLayout
    all_goals decide +kernel
  have keys : TLS13Draft21.Stream.Layout TLS_13_lemmas.deep := by
    constructor
    · constructor
      · exact forward
      all_goals decide +kernel
    all_goals decide +kernel
  have issued : Issuance.Layout TLS_13_lemmas.deep := by
    constructor
    · exact agreementLayout.agreement
    all_goals decide +kernel
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨client,cs⟩,server⟩,ss⟩,ltk⟩,dhb⟩,dha⟩,pska⟩,pskb⟩ := h
  have first : tr.actionOccursAt (row "SessionKey" [cls tid,cls actor,cls peer,
      cls cas,Transcript.join (cls kr) (cls kw)]) i := by
    rw [← Transcript.make kr kw]
    exact client
  have second : tr.actionOccursAt (row "SessionKey" [cls tid2,cls peer2,cls actor2,
      cls as2,Transcript.join (cls kr2) (cls kw2)]) k := by
    rw [← Transcript.make kr2 kw2]
    exact server
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have clean : HandshakeSecret.Clean ex (cls actor) (cls peer) i :=
    ⟨fun ⟨u,rev,_⟩ => ltk ⟨u,rev⟩,
      Conditions.protectedDH layout valid (fun ⟨z,hz,x,hx,u,rev,_⟩ => dha ⟨z,hz,x,hx,u,rev⟩),
      Conditions.protectedDH layout valid (fun ⟨z,hz,x,hx,u,rev,_⟩ => dhb ⟨z,hz,x,hx,u,rev⟩)⟩
  have safe : Inheritance.Private ex (cls actor) (cls peer) i :=
    Conditions.protectedPSK layout valid
      (fun x hx u ev _ => pska ⟨x,hx,u,ev⟩)
      (fun x hx u ev _ => pskb ⟨x,hx,u,ev⟩)
  apply Msg.cls_eq_iff.mp
  change cls (pair kr kw) = cls (pair kw2 kr2)
  rw [Transcript.make kr kw,Transcript.make kw2 kr2]
  exact StreamAgreement.agree keys issued valid neq accepted (n := cls nonces) first cs second ss clean safe

#tamarin_check_axioms session_key_agreement.proof

end TLS_13_lemmas
