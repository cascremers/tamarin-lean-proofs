import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.Replay.oracle_correctness_no_verify

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Replay.CertificateVerification
open DY Tamarin Replay

/-- The host's last output in the certification trace is its signed certificate. -/
def delivery : Deriv := .app "pair" [.sent 184, .pub "TPM_Certificate_Of_Q_K"]

def deliver : transition.Input := ⟨.isend, (delivery.value sig s67).getD (pub "")⟩
def delivered : ExecTrace := runStep transition s67 deliver

def verifier : TamarinDyLean.Replay.Bindings :=
  [(⟨"V", .pub⟩, .pub "$Verifier"),
   (⟨"h2_host", .msg⟩, TamarinDyLean.Replay.ground bs67 ⟨"h2", .msg⟩),
   (⟨"pkX", .msg⟩, .app "PkX" [.fresh 0,.pub "P2"]),
   (⟨"pkY", .msg⟩, .app "PkY" [.fresh 1,.pub "P2"])] ++ bs67

def verify : transition.Input :=
  ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig verifier, [186,4])⟩
def completed : ExecTrace := runStep transition delivered verify

theorem completed_reachable : completed.Reachable transition := by
  have sent : delivered.Reachable transition :=
    reachable_step r67 deliver (Deriv.sound sig s67 delivery _ (by native_decide))
  exact reachable_step sent verify (TamarinDyLean.Replay.wf sig Verifier_Check_TPM_Certificate.deep verifier
    (by decide +kernel) (by native_decide))

theorem oracle_correctness_with_verify_proof : oracle_correctness_with_verify := by
  apply (semantics_iff oracle_correctness_with_verify.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨completed, completed_reachable, linear_of_nodup completed (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff completed) (by native_decide)⟩

end TPM_DAA_JoinCertify_with_fix_noBSN.Replay.CertificateVerification
