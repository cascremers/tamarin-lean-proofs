import External.wireguard_autotam.wg_auto_source.ReplaySetup
import TamarinDyLean.ProtocolProofs.FreeMessages
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.PairingModel
import TamarinDyLean.Replay.Kernel

namespace Wireguard
open Tamarin.Semantics GroundExecution

private theorem signatureOK : TamarinDyLean.SigOK deep.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent
    (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem freshInj {i j : Nat} (h : Msg.cls deep.sig.equations (.fresh i : Message) =
    Msg.cls deep.sig.equations (.fresh j : Message)) : i = j :=
  TamarinDyLean.fresh_cls_inj signatureOK h

theorem distinctFreeMessages (a b : Message)
    (ha : TamarinDyLean.freeMessage deep.sig a = true)
    (hb : TamarinDyLean.freeMessage deep.sig b = true) (different : a ≠ b) :
    Msg.cls deep.sig.equations a ≠ Msg.cls deep.sig.equations b :=
  fun eq => different (TamarinDyLean.freeMessage_injective signatureOK (by decide) ha hb eq)

open TamarinDyLean Tamarin in
theorem freshPowersDistinct (p : PV) (i j : Nat) (different : i ≠ j) :
    Msg.cls deep.sig.equations (.app "exp" [.pub p,.fresh i] : Message) ≠
    Msg.cls deep.sig.equations (.app "exp" [.pub p,.fresh j]) := by
  intro eq
  have asNode (n : Nat) : TamarinDyLean.vl deep.sig id (.app "exp" [.pub p,.fresh n]) =
      Tamarin.node "exp" [TamarinDyLean.pv p,TamarinDyLean.fv n] := by
    rw [vl_app signatureOK.natsyms (by decide : deep.sig.hasSym "exp" 2 = true)]
    simp only [List.map_cons, List.map_nil, vl_pub, vl_fresh, id_eq, pvOf_of_not_nat (by decide : deep.sig.nat = false)]
    rw [app_exp (by decide : deep.sig.dh = true)]
    exact mkExp_atom (signatureOK.bytes.embedding.pv_app _) (ne_one_of_view (signatureOK.bytes.embedding.fv_app _))
  have same := signatureOK.respects TamarinDyLean.inj_id eq
  rw [asNode, asNode] at same
  exact different (TamarinDyLean.fv_inj (List.cons.inj (List.cons.inj (Tamarin.node_inj same).2).2).1)

theorem scenarioTraceWith (rep : Representatives deep.sig.equations) (steps : List (Application deep))
    (run : GroundExecution.executableWith rep [] steps = true) (distinct : freshCheck steps) :
    IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTraceWith_distinctFresh run distinct freshInj

theorem scenarioTrace (steps : List (Application deep))
    (run : GroundExecution.executable [] steps = true) (distinct : freshCheck steps) :
    IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTrace_distinctFresh run distinct freshInj

end Wireguard
