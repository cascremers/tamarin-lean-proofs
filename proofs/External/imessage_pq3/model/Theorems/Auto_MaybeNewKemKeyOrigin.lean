import External.imessage_pq3.model.Auto_MaybeNewKemKeyOrigin
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `iMessagePQ3.Auto_MaybeNewKemKeyOrigin` of `corpus-large/imessage-pq3/model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.imessage_pq3.model.Auto_MaybeNewKemKeyOrigin.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.iMessagePQ3.deep _root_.iMessagePQ3.Auto_MaybeNewKemKeyOrigin.deep :=
  iMessagePQ3.Auto_MaybeNewKemKeyOrigin.proof
#semantics_holds_axioms TamarinProofs.Large.imessage_pq3.model.Auto_MaybeNewKemKeyOrigin.holds via iMessagePQ3.Auto_MaybeNewKemKeyOrigin.proof
