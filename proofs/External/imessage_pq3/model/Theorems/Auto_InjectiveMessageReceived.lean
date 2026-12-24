import External.imessage_pq3.model.Auto_InjectiveMessageReceived
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `iMessagePQ3.Auto_InjectiveMessageReceived` of `corpus-large/imessage-pq3/model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.imessage_pq3.model.Auto_InjectiveMessageReceived.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.iMessagePQ3.deep _root_.iMessagePQ3.Auto_InjectiveMessageReceived.deep :=
  iMessagePQ3.Auto_InjectiveMessageReceived.proof
#semantics_holds_axioms TamarinProofs.Large.imessage_pq3.model.Auto_InjectiveMessageReceived.holds via iMessagePQ3.Auto_InjectiveMessageReceived.proof
