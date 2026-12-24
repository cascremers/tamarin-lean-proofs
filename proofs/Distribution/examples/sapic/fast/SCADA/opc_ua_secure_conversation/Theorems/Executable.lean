import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Replay.Executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OPC_UA_Secure_Communication.Executable` of `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OPC_UA_Secure_Communication.deep _root_.OPC_UA_Secure_Communication.Executable.deep :=
  OPC_UA_Secure_Communication.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Executable.holds via OPC_UA_Secure_Communication.Replay.proof
