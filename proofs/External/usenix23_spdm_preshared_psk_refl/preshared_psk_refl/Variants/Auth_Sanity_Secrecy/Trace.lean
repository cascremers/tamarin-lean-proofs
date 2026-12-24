import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.ReplaySetup
import TamarinDyLean.ProtocolProofs.FreeMessages
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundRows
import TamarinDyLean.ProtocolProofs.PairingModel
import TamarinDyLean.Replay.Kernel

namespace spdm_psk_refl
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

theorem scenarioTraceWith (rep : Representatives deep.sig.equations) (steps : List (Application deep))
    (run : GroundExecution.executableWith rep [] steps = true) (distinct : freshCheck steps) :
    IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTraceWith_distinctFresh run distinct freshInj

theorem scenarioTrace (steps : List (Application deep))
    (run : GroundExecution.executable [] steps = true) (distinct : freshCheck steps) :
    IsTrace deep.sig deep.protocolAndDeductionRules (actionsTrace steps) :=
  isTrace_distinctFresh run distinct freshInj

end spdm_psk_refl
