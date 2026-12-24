import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.SapicROpcUaAuthProofs
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OPC_UA_Secure_Communication.all_received_were_sent` of `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.all_received_were_sent.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OPC_UA_Secure_Communication.deep _root_.OPC_UA_Secure_Communication.all_received_were_sent.deep :=
  OPC_UA_Secure_Communication.all_received_were_sent.semantics_iff.2 OPC_UA_Secure_Communication.all_received_were_sent_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.all_received_were_sent.holds via OPC_UA_Secure_Communication.all_received_were_sent_proof
