import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.SapicROpcUaProofs
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OPC_UA_Secure_Communication.delivery_wo_order` of `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.delivery_wo_order.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OPC_UA_Secure_Communication.deep _root_.OPC_UA_Secure_Communication.delivery_wo_order.deep :=
  OPC_UA_Secure_Communication.delivery_wo_order.semantics_iff.2 OPC_UA_Secure_Communication.delivery_wo_order_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.delivery_wo_order.holds via OPC_UA_Secure_Communication.delivery_wo_order_proof
