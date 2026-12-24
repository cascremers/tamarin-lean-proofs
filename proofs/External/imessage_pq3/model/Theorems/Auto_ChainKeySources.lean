import External.imessage_pq3.model.Auto_ChainKeySources
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `iMessagePQ3.Auto_ChainKeySources` of `corpus-large/imessage-pq3/model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.imessage_pq3.model.Auto_ChainKeySources.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.iMessagePQ3.deep _root_.iMessagePQ3.Auto_ChainKeySources.deep :=
  iMessagePQ3.Auto_ChainKeySources.proof
#semantics_holds_axioms TamarinProofs.Large.imessage_pq3.model.Auto_ChainKeySources.holds via iMessagePQ3.Auto_ChainKeySources.proof
