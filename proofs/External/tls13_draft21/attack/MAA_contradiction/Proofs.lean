import External.tls13_draft21.attack.MAA_contradiction.MutualChecks
import External.tls13_draft21.attack.MAA_contradiction.Theory
import TamarinDyLean.ProtocolProofs.IndexedBudget
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mutual_Authentication_Agreement
open Tamarin.Semantics

theorem one_C2d_per_tid.proof : one_C2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_C1", 0), ("State_C2a", 0), ("State_C2b", 0), ("State_C2c", 0), ("State_C2d", 0)]
    [("C2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C2d_per_tid.proof

theorem one_S2d_per_tid.proof : one_S2d_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_S0", 0), ("State_S1", 0), ("State_S2a", 0), ("State_S2b", 0), ("State_S2c", 0), ("State_S2d", 0)]
    [("S2d", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S2d_per_tid.proof

theorem one_C3_per_tid.proof : one_C3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_C1", 0), ("State_C2a", 0), ("State_C2b", 0), ("State_C2c", 0), ("State_C2d", 0), ("State_C3", 0)]
    [("C3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_per_tid.proof

theorem one_C3_cert_per_tid.proof : one_C3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_C1", 0), ("State_C2a", 0), ("State_C2b", 0), ("State_C2c", 0), ("State_C2d", 0), ("State_C3", 0)]
    [("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_C3_cert_per_tid.proof

theorem one_S3_per_tid.proof : one_S3_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_S0", 0), ("State_S1", 0), ("State_S2a", 0), ("State_S2b", 0), ("State_S2c", 0), ("State_S2d", 0), ("State_S3", 0)]
    [("S3", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_per_tid.proof

theorem one_S3_cert_per_tid.proof : one_S3_cert_per_tid := by
  intro tr adm θ _ tid _ i j h
  exact IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_S0", 0), ("State_S1", 0), ("State_S2a", 0), ("State_S2b", 0), ("State_S2c", 0), ("State_S2d", 0), ("State_S3", 0)]
    [("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2

#tamarin_check_axioms one_S3_cert_per_tid.proof

theorem s3_vs_s3_cert.proof : s3_vs_s3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_S0", 0), ("State_S1", 0), ("State_S2a", 0), ("State_S2b", 0), ("State_S2c", 0), ("State_S2d", 0), ("State_S3", 0)]
    [("S3", 0), ("S3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "S3" "S3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms s3_vs_s3_cert.proof

theorem c3_vs_c3_cert.proof : c3_vs_c3_cert := by
  intro tr adm θ _ tid _ i j h
  have eq : i = j := IndexedBudget.uniqueTime (T := Mutual_Authentication_Agreement.deep)
    [("State_C1", 0), ("State_C2a", 0), ("State_C2b", 0), ("State_C2c", 0), ("State_C2d", 0), ("State_C3", 0)]
    [("C3", 0), ("C3_cert", 0)] (by decide +kernel) (by decide +kernel) adm.1 _ rfl rfl h.1 h.2
  subst j
  exact Theory.exclusive_actions adm.1 "C3" "C3_cert" rfl rfl (by decide +kernel) h.1 h.2

#tamarin_check_axioms c3_vs_c3_cert.proof

open TLS13Draft21 in
theorem server_agree_auth.refutation : ¬ server_agree_auth := by
  intro claim
  have required := claim _ MutualChecks.admissible Observations.initial Observations.initial_ok
    (.fresh 2) (.fresh _) (.fresh 4) (.fresh _) (.pub "alice".toUTF8) (.pub _)
    (.pub "bob".toUTF8) (.pub _) (.pub "auth".toUTF8) (.pub _) (.pub "auth".toUTF8) (.pub _)
    (.fresh 7) (.fresh _) (Marks.tick 32) (Marks.tick 34)
  obtain ⟨k,seen,lt⟩ := required (by
    constructor
    · apply (Observations.atRow (name := "SendData")).mpr
      rw [MutualSession.rowsSendData]
      exact .head _
    · apply (Observations.atRow (name := "RecvData")).mpr
      rw [MutualSession.rowsRecvData]
      exact .head _)
  have time := (MutualChecks.server (id := cls (.fresh 4)) (x := cls MutualSession.v107.val)
    (t := k) seen).1
  subst k
  exact (by decide +kernel : ¬ Marks.tick 32 < Marks.tick 31) lt

#tamarin_check_axioms server_agree_auth.refutation

open TLS13Draft21 in
theorem client_agree_auth.refutation : ¬ client_agree_auth := by
  intro claim
  have required := claim _ MutualChecks.admissible Observations.initial Observations.initial_ok
    (.fresh 2) (.fresh _) (.pub "alice".toUTF8) (.pub _) (.pub "bob".toUTF8) (.pub _)
    (.pub "0".toUTF8) (.pub _) (.pub "auth".toUTF8) (.pub _)
    (.fresh 8) (.fresh _) (Marks.tick 37)
  obtain ⟨id,_,j,seen,_⟩ := required (by
    apply (Observations.atRow (name := "RecvData")).mpr
    rw [MutualSession.rowsRecvData]
    exact .tail _ (.head _))
  have eq := (MutualChecks.server (id := cls id)
    (x := cls (pair (.pub "alice".toUTF8) MutualSession.v93.val)) (t := j) seen).2
  have flags := (pairParts (a := .pub "alice".toUTF8) (b := MutualSession.v93.val)
    (c := .pub "alice".toUTF8) (d := MutualSession.v94.val) eq).2
  exact different (a := "0") (b := "auth") (by decide)
    (pairParts (a := .pub "auth".toUTF8) (b := .pub "0".toUTF8)
      (c := .pub "auth".toUTF8) (d := .pub "auth".toUTF8) flags).2

#tamarin_check_axioms client_agree_auth.refutation

end Mutual_Authentication_Agreement
