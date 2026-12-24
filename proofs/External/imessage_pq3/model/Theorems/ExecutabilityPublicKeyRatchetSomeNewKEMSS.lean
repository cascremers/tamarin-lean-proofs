import External.imessage_pq3.model.ExecutabilityPublicKeyRatchetSomeNewKEMSS
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `iMessagePQ3.ExecutabilityPublicKeyRatchetSomeNewKEMSS` of `corpus-large/imessage-pq3/model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.imessage_pq3.model.ExecutabilityPublicKeyRatchetSomeNewKEMSS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.iMessagePQ3.deep _root_.iMessagePQ3.ExecutabilityPublicKeyRatchetSomeNewKEMSS.deep :=
  iMessagePQ3.ExecutabilityPublicKeyRatchetSomeNewKEMSS.proof
#semantics_holds_axioms TamarinProofs.Large.imessage_pq3.model.ExecutabilityPublicKeyRatchetSomeNewKEMSS.holds via iMessagePQ3.ExecutabilityPublicKeyRatchetSomeNewKEMSS.proof
