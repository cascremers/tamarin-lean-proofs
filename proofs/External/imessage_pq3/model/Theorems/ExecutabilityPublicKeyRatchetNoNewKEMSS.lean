import External.imessage_pq3.model.ExecutabilityPublicKeyRatchetNoNewKEMSS
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `iMessagePQ3.ExecutabilityPublicKeyRatchetNoNewKEMSS` of `corpus-large/imessage-pq3/model.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.imessage_pq3.model.ExecutabilityPublicKeyRatchetNoNewKEMSS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.iMessagePQ3.deep _root_.iMessagePQ3.ExecutabilityPublicKeyRatchetNoNewKEMSS.deep :=
  iMessagePQ3.ExecutabilityPublicKeyRatchetNoNewKEMSS.proof
#semantics_holds_axioms TamarinProofs.Large.imessage_pq3.model.ExecutabilityPublicKeyRatchetNoNewKEMSS.holds via iMessagePQ3.ExecutabilityPublicKeyRatchetNoNewKEMSS.proof
