import External.lb_rcppa.lbrcppa02.Flow
import TamarinDyLean.ProtocolProofs.FreshPath
import TamarinDyLean.ProtocolProofs.UniqueProducer

namespace LB_RCPPA.P2_session_key_uniqueness
open Tamarin.Semantics Flow

theorem proof : LB_RCPPA.P2_session_key_uniqueness := by
  intro tr adm θ _ ppid _ rsu _ ki _ dp1 _ dp2 _ i j ⟨first,second⟩
  let key := [cls ppid,cls rsu,cls ki]
  change tr.actionOccursAt (row "CreateSession" [cls ppid,cls rsu,cls ki,cls dp1]) i at first
  change tr.actionOccursAt (row "CreateSession" [cls ppid,cls rsu,cls ki,cls dp2]) j at second
  have selects : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r => r.actions.all fun a =>
      a.name != "VehicleKeyGen" || TamarinDyLean.FreshPath.check T.sig 2 [0,1,0] r a) = true := by decide +kernel
  have unique (u v : Rat) (a : tr.actionOccursAt (row "VehicleKeyGen" key) u)
      (b : tr.actionOccursAt (row "VehicleKeyGen" key) v) : u = v := by
    exact TamarinDyLean.FreshPath.time signatureOK adm.1 (by decide +kernel)
      (f := row "VehicleKeyGen" key) (g := row "VehicleKeyGen" key)
      2 2 [0,1,0] selects selects ki rfl rfl a b
  have times := Theory.time_of_registered_token (f := row "CreateSession" [cls ppid,cls rsu,cls ki,cls dp1])
    (g := row "CreateSession" [cls ppid,cls rsu,cls ki,cls dp2]) adm.1 "V_Share_Wait2" "VehicleKeyGen" key
    (by decide +kernel) (by decide +kernel) unique
    (fun s inst seen => action_consumes_prefix "CreateSession" "V_Share_Wait2" 3
      (sig := T.sig) (rules := T.protocolAndDeductionRules ++ [freshRule]) (by decide +kernel) inst seen)
    (fun s inst seen => action_consumes_prefix "CreateSession" "V_Share_Wait2" 3
      (sig := T.sig) (rules := T.protocolAndDeductionRules ++ [freshRule]) (by decide +kernel) inst seen) first second
  subst j
  have same := Theory.sameTimeAction adm.1 "CreateSession" (by decide +kernel) rfl rfl first second
  exact ⟨Msg.cls_eq_iff.mp (Option.some.inj (congrArg (fun f => f.args[3]?) same)),rfl⟩

#tamarin_check_axioms proof
end LB_RCPPA.P2_session_key_uniqueness
