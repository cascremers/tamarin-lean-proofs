import External.rhine.rhine_model.PublicationEpoch
import External.rhine.rhine_model.ParentRegistration
import TamarinDyLean.ProtocolProofs.VerifiedOrigin

namespace RHINE_Protocol_NSDI23_Revision.SetupSignatures
open Tamarin.Semantics GroundExecution SignatureChecks
open SignatureOccurrence (Site exactPair byPublicKey verifiedOrigin exactPublicKeyFields)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev sites := SignatureOccurrence.obligations RegisteredKeys.rules

inductive Kind where | approval | attestation
private def label : Kind → String | .approval => "SDApproval" | .attestation => "LogAttest"
def tagged (k : Kind) : Message → Bool
  | .app _ [.pub s,_] => s == (label k).toUTF8
  | _ => false

def sources : Kind → List (Rule × Site)
  | .approval => [sites[6]]
  | .attestation => [sites[8],sites[9]]

private theorem signatureTag {kind m k a b τ}
    (shape : tagged kind (model.onClass respects m) = true)
    (hit : SignatureOccurrence.value (byPublicKey (exactPair m k)) τ (.signature a b) ≠ Exposure.clear) :
    tagged kind (model.eval (a.inst τ)) = true := by
  have eq := congrArg (model.onClass respects) (exactPublicKeyFields hit).1
  exact (congrArg (tagged kind) eq).trans shape

/-- Only parent approval or logger attestation can introduce the corresponding
tagged setup signature, apart from signing with an already known key. -/
theorem classify {tr : Trace FV PV E} {t τ ep m k} (kind : Kind)
    (member : ep ∈ sites) (fire : FiringAt T tr t ep.1 τ)
    (shape : tagged kind (model.onClass respects m) = true)
    (hit : SignatureOccurrence.value (byPublicKey (exactPair m k)) τ ep.2 ≠ Exposure.clear) :
    ep ∈ sources kind ∨ ep = sites[28] := by
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5],sites[6],sites[7],sites[8],sites[9],sites[10],sites[11],sites[12],sites[13],sites[14],sites[15],sites[16],sites[17],sites[18],sites[19],sites[20],sites[21],sites[22],sites[23],sites[24],sites[25],sites[26],sites[27],sites[28]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr rfl
    | have h := signatureTag shape hit
      obtain ⟨a,epoch⟩ := publicationEpoch fire
      change tagged kind (.app "pair" [model.eval (τ ⟨"epoch",.msg⟩),_]) = true at h
      rw [epoch] at h
      contradiction
    | cases kind <;> first
      | exact .inl (.head _)
      | exact .inl (.tail _ (.head _))
      | exact Bool.noConfusion (show false = true from signatureTag shape hit)

end RHINE_Protocol_NSDI23_Revision.SetupSignatures
