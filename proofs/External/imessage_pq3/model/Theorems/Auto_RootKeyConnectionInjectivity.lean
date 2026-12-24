import External.imessage_pq3.model.Auto_RootKeyConnectionInjectivity
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `iMessagePQ3.Auto_RootKeyConnectionInjectivity` of `corpus-large/imessage-pq3/model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.imessage_pq3.model.Auto_RootKeyConnectionInjectivity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.iMessagePQ3.deep _root_.iMessagePQ3.Auto_RootKeyConnectionInjectivity.deep :=
  iMessagePQ3.Auto_RootKeyConnectionInjectivity.proof
#semantics_holds_axioms TamarinProofs.Large.imessage_pq3.model.Auto_RootKeyConnectionInjectivity.holds via iMessagePQ3.Auto_RootKeyConnectionInjectivity.proof
