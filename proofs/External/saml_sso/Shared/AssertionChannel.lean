import External.saml_sso.Shared.TLS
import TamarinDyLean.ProtocolProofs.GuardedFlow
import TamarinDyLean.ProtocolProofs.ExecutionInvariant

namespace SAML_signed_norelaystate_weakid.AssertionChannel
open Tamarin.Semantics GroundExecution Envelope TLS
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
def assertion : Message → Bool
  | .app _ [.app _ [.pub label,_],_] => label == "ArtifactResponse".toUTF8
  | _ => false

noncomputable def guard (session : Q) : GuardedResponse.Guard E := by
  classical
  exact fun id body => decide (id = session) && assertion (signingAlgebra.onClass Envelope.respects body)

def cols : Exposure.Columns := [("Agent_Compromised",[0]), ("Agent_Initialized",[0]), ("ClientID",[0, 1]), ("Client_Has_Resource",[0, 1, 2, 3]), ("Client_Initialized",[0]), ("Client_Registered_at_IdP",[0, 1, 2]), ("Client_State_1",[0, 1, 2, 3]), ("Client_State_2",[0, 1, 2, 3, 4]), ("Client_State_3",[0, 1, 2, 3, 4]), ("Client_State_4",[0, 1, 2, 3, 4]), ("IdP_Initialized",[0]), ("IdP_State_1",[0, 1, 2, 3]), ("IdP_State_2",[0, 1, 2, 3]), ("In",[0]), ("Is_Agent",[0]), ("Is_Registered",[0, 1]), ("Is_Resource",[0, 1]), ("K",[0]), ("Ltk",[0, 1]), ("New_Client_TLS_Session",[0, 1, 2]), ("New_Id",[0]), ("New_Server_TLS_Session",[0, 1]), ("Out",[0]), ("Pk",[0, 1]), ("SP_Initialized",[0]), ("SP_State_1",[0, 1, 2, 3]), ("SP_State_2",[0, 1, 2, 3, 4, 5, 6]), ("St_Adversary_Client_TLS_Session",[0])]
def extra (r : Rule) (hidden : List TheoryTerm) (v : Var) :=
  Exposure.independent "IdP_Assertion_Secret" r v ||
    (r.name == R[23].name && hidden.isEmpty && v == ⟨"assertion_secret",.fresh⟩)

abbrev exceptions := GuardedResponse.exceptions rules cols extra

theorem forced {r : Rule} {policy : GuardedResponse.Policy} {term : TheoryTerm}
    (eq : GuardedResponse.chosen r policy = [term]) : policy term = true := by
  have mem : term ∈ GuardedResponse.chosen r policy := eq ▸ List.mem_singleton_self _
  exact (List.mem_filter.mp mem).2

private theorem splitGuard {session id body : Q} (h : guard session id body = true) :
    id = session ∧ assertion (signingAlgebra.onClass Envelope.respects body) = true := by
  classical
  simpa only [guard,Bool.and_eq_true,decide_eq_true_eq] using h

theorem corruptClient {tr : Trace FV PV E} {t σ} (fire : FiringAt T tr t R[14] σ) :
    ∃ c s, Comp (tr := tr) c ∧ Start (tr := tr) c s (cls (σ ⟨"tls_session_id",.fresh⟩)) := by
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := fire.origin R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[13],R[13].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  change cls (τ ⟨"tls_session_id",.fresh⟩) = cls (σ ⟨"tls_session_id",.fresh⟩) at same
  refine ⟨cls (τ ⟨"Agent",.pub⟩),cls (τ ⟨"Server",.pub⟩),
    compromised before R[13].premises[2] (List.getElem_mem ..) rfl rfl,?_⟩
  rw [← same]
  exact client before R[13].premises[1] (List.getElem_mem ..) rfl rfl

theorem permissible {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {c s session} (honest : ¬ Comp (tr := tr) c) (start : Start (tr := tr) c s session)
    {t r σ} (fire : FiringAt T tr t r σ) (member : r ∈ rules) :
    GuardedResponse.check cols extra r (GuardedResponse.chosen r (GuardedResponse.actual (guard session) σ)) = true := by
  apply GuardedResponse.checked_of_exceptions member
  intro failed
  let policy := GuardedResponse.actual (guard session) σ
  change (r,GuardedResponse.chosen r policy) ∈
    [(R[14],[R[14].premises[1].args[0]]),(R[25],[R[25].premises[2].args[0]]),
     (R[26],[R[26].premises[3].args[0]]),(R[27],[R[27].premises[1].args[0]])] at failed
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at failed
  rcases failed with ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩
  · have same := (splitGuard (forced mask)).1
    change cls (σ ⟨"tls_session_id",.fresh⟩) = session at same
    obtain ⟨a,b,corrupt,started⟩ := corruptClient fire
    rw [same] at started
    exact honest ((endpoints valid started start).1 ▸ corrupt)
  · have shape := (splitGuard (forced mask)).2
    obtain ⟨name,dom⟩ := fire.sorted ⟨"IdP",.pub⟩
    change σ ⟨"IdP",.pub⟩ = .pub name at dom
    change assertion (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),_]) = true at shape
    rw [dom] at shape
    contradiction
  · exact Bool.noConfusion (show false = true from (splitGuard (forced mask)).2)
  · exact Bool.noConfusion (show false = true from (splitGuard (forced mask)).2)

end SAML_signed_norelaystate_weakid.AssertionChannel
