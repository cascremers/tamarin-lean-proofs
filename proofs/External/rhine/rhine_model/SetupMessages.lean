import External.rhine.rhine_model.ParentRegistration
import TamarinDyLean.ProtocolProofs.PublicKeyFields
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace RHINE_Protocol_NSDI23_Revision.SetupMessages
open Tamarin.Semantics GroundExecution SignatureChecks
open ParentRegistration (pub fr pk)

abbrev msg (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev pair (a b : Message) : Message := .app "pair" [a,b]
abbrev lit (s : String) : Message := .pub s.toUTF8
abbrev hash (m : Message) : Message := .app "h" [m]

structure Parameters where
  epoch : Q
  zone : Q
  child : Q
  publicKey : Q
  ca : Q
  logger1 : Q
  logger2 : Q

def parameters (σ : GSubst FV PV) : Parameters :=
  ⟨cls (msg σ "epoch"),cls (msg σ "zone"),cls (pub σ "C"),cls (msg σ "zpkC"),
   cls (pub σ "CA"),cls (pub σ "L1"),cls (pub σ "L2")⟩

def Parameters.approved (p : Parameters) (parent : Q) :=
  row "SDApproved" [p.epoch,p.zone,parent,p.child,p.publicKey,p.ca,p.logger1,p.logger2]

def request (σ : GSubst FV PV) := pair (lit "SDReq") (pair (msg σ "epoch") (pair (msg σ "zone")
  (pair (pub σ "C") (pair (msg σ "zpkC") (pair (pub σ "P") (pair (pub σ "CA") (pair (pub σ "L1") (pub σ "L2"))))))))

def approval (σ : GSubst FV PV) := pair (lit "SDApproval") (hash (pair (request σ) (msg σ "sdr_sig")))

def certificate (σ : GSubst FV PV) := pair (lit "TBSCert") (pair (msg σ "zone")
  (pair (pub σ "C") (pair (msg σ "zpkC") (pub σ "CA"))))

def summary (σ : GSubst FV PV) := pair (msg σ "epoch") (pair (pub σ "CA") (pair (pub σ "L1")
  (pair (pub σ "L2") (pair (msg σ "zone") (hash (certificate σ))))))

def attestation (σ : GSubst FV PV) (signer : Message) := pair (lit "LogAttest") (hash (pair signer (summary σ)))

theorem parts {a b c d : Message} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

private theorem hashParts {a b : Message} (h : cls (hash a) = cls (hash b)) : cls a = cls b :=
  SignatureOccurrence.hash_injective (by decide +kernel) h

theorem approvedFields {τ σ} (h : cls (approval τ) = cls (approval σ)) :
    parameters τ = parameters σ ∧ cls (pub τ "P") = cls (pub σ "P") := by
  have req := (parts (hashParts (parts h).2)).1
  obtain ⟨epoch,rest⟩ := parts (parts req).2
  obtain ⟨zone,rest⟩ := parts rest
  obtain ⟨child,rest⟩ := parts rest
  obtain ⟨key,rest⟩ := parts rest
  obtain ⟨parent,rest⟩ := parts rest
  obtain ⟨ca,loggers⟩ := parts rest
  obtain ⟨l1,l2⟩ := parts loggers
  exact ⟨by simp only [parameters,epoch,zone,child,key,ca,l1,l2],parent⟩

theorem attestedFields {τ σ a b} (h : cls (attestation τ a) = cls (attestation σ b)) :
    parameters τ = parameters σ := by
  have record := (parts (hashParts (parts h).2)).2
  obtain ⟨epoch,rest⟩ := parts record
  obtain ⟨ca,rest⟩ := parts rest
  obtain ⟨l1,rest⟩ := parts rest
  obtain ⟨l2,rest⟩ := parts rest
  obtain ⟨zone,digest⟩ := parts rest
  obtain ⟨child,rest⟩ := parts (parts (parts (hashParts digest)).2).2
  have key := (parts rest).1
  simp only [parameters,epoch,zone,child,key,ca,l1,l2]

end RHINE_Protocol_NSDI23_Revision.SetupMessages
