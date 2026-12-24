import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.HandleAllocation
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ConsentSession

namespace SAML_signed_norelaystate_weakid.Handles
open Tamarin.Semantics GroundExecution Envelope TLS

inductive Payload where
  | artifact (idp : Message)
  | resolve (requestId : Message)
  | other

def classify : Message → Payload
  | .app _ [.app _ [.pub label,.app _ [first,_]],_] =>
    if label == "Artifact".toUTF8 then .artifact first
    else if label == "ArtifactResolve".toUTF8 then .resolve first
    else .other
  | _ => .other

def sessionName : Message → Bool
  | .fresh _ => true
  | _ => false

abbrev normal : Q → Message := signingAlgebra.onClass Envelope.respects
abbrev session (ρ : GSubst FV PV) := cls (ρ ⟨"client_ID_TLS_C_IdP",.fresh⟩)
abbrev service (ρ : GSubst FV PV) := cls (ρ ⟨"SP",.pub⟩)
abbrev issuer (ρ : GSubst FV PV) := cls (ρ ⟨"IdP",.pub⟩)
abbrev handle (ρ : GSubst FV PV) := cls (ρ ⟨"messageHandle",.fresh⟩)

noncomputable def guard (ρ : GSubst FV PV) : GuardedEnvelope.Guard E := by
  classical
  exact fun peer body =>
    let response := sessionName (normal peer)
    match classify (normal body) with
    | .artifact agent => decide (cls agent = issuer ρ) &&
        (if response then decide (peer = session ρ) else decide (peer = service ρ))
    | .resolve rid => !response && decide (peer = issuer ρ) && decide (cls rid ≠ handle ρ)
    | .other => false

def cols : Exposure.Columns := AssertionChannel.cols.map fun (name,fields) =>
  (name, if name == "IdP_State_2" then [0,1,3] else if name == "SP_State_2" then [0,1,2,3,5,6] else fields)

def extra (r : Rule) (hidden : List TheoryTerm) (v : Var) :=
  Exposure.independent "IdP_Client_Authentication" r v ||
    (r.name == R[22].name && !(hidden.contains R[22].conclusions[1].args[0]) && v == ⟨"messageHandle",.fresh⟩) ||
    (r.name == R[23].name && hidden.contains R[23].premises[5].args[0] && v == ⟨"id_artifactresolve",.fresh⟩)

theorem isSession {tr : Trace FV PV E} {t r σ} (fire : FiringAt T tr t r σ) (v : String) :
    sessionName (normal (cls (σ ⟨v,.fresh⟩))) = true := by
  obtain ⟨n,value⟩ := fire.sorted ⟨v,.fresh⟩
  change σ ⟨v,.fresh⟩ = .fresh n at value
  rw [value]
  rfl

theorem isPublic {tr : Trace FV PV E} {t r σ} (fire : FiringAt T tr t r σ) (v : String) :
    sessionName (normal (cls (σ ⟨v,.pub⟩))) = false := by
  obtain ⟨n,value⟩ := fire.sorted ⟨v,.pub⟩
  change σ ⟨v,.pub⟩ = .pub n at value
  rw [value]
  rfl

theorem responsePeer {ρ peer body} (fresh : sessionName (normal peer) = true)
    (hidden : guard ρ peer body = true) : peer = session ρ := by
  unfold guard at hidden
  cases shape : classify (normal body) <;> simp [shape,fresh] at hidden
  exact hidden.2

theorem requestPeer {ρ peer body} (pub : sessionName (normal peer) = false)
    (hidden : guard ρ peer body = true) : peer = service ρ ∨ peer = issuer ρ := by
  unfold guard at hidden
  cases shape : classify (normal body) <;> simp [shape,pub] at hidden
  · exact .inl hidden.2
  · exact .inr hidden.1

theorem artifact {ρ peer body idp} (shape : classify (normal body) = .artifact (signingAlgebra.eval idp)) :
    guard ρ peer body = true ↔ cls idp = issuer ρ ∧
      (if sessionName (normal peer) then peer = session ρ else peer = service ρ) := by
  classical
  cases f : sessionName (normal peer) <;> simp [guard,shape,f,signingAlgebra_class equations]

theorem resolution {ρ peer body rid} (shape : classify (normal body) = .resolve (signingAlgebra.eval rid))
    (pub : sessionName (normal peer) = false) :
    guard ρ peer body = true ↔ peer = issuer ρ ∧ cls rid ≠ handle ρ := by
  classical
  simp [guard,shape,pub,signingAlgebra_class equations]

theorem other {ρ peer body} (shape : classify (normal body) = .other) : guard ρ peer body = false := by
  simp [guard,shape]

end SAML_signed_norelaystate_weakid.Handles
