import External.imessage_pq3.model.Auto_CkRkRelation
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `iMessagePQ3.Auto_CkRkRelation` of `corpus-large/imessage-pq3/model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.imessage_pq3.model.Auto_CkRkRelation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.iMessagePQ3.deep _root_.iMessagePQ3.Auto_CkRkRelation.deep :=
  iMessagePQ3.Auto_CkRkRelation.proof
#semantics_holds_axioms TamarinProofs.Large.imessage_pq3.model.Auto_CkRkRelation.holds via iMessagePQ3.Auto_CkRkRelation.proof
