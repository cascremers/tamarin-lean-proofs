import External.saml_sso.Shared.AssertionChannel
import TamarinDyLean.ProtocolProofs.GuardedFlow
import TamarinDyLean.ProtocolProofs.ExecutionInvariant

namespace SAML_signed_norelaystate_weakid.ResourceChannel
open Tamarin.Semantics GroundExecution Envelope TLS
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open AssertionChannel (rules cols forced corruptClient)
def resource : Message → Bool
  | .app _ [.fresh _,_] => true
  | _ => false

noncomputable def guard (session : Q) : GuardedResponse.Guard E := by
  classical
  exact fun id body => decide (id = session) && resource (signingAlgebra.onClass Envelope.respects body)

def extra (r : Rule) (hidden : List TheoryTerm) (v : Var) :=
  Exposure.independent "SP_Params_Client" r v ||
    (r.name == R[20].name && !(hidden.contains R[20].conclusions[0].args[0]) && v == ⟨"ts_res",.fresh⟩)

abbrev exceptions := GuardedResponse.exceptions rules cols extra

private theorem splitGuard {session id body : Q} (h : guard session id body = true) :
    id = session ∧ resource (signingAlgebra.onClass Envelope.respects body) = true := by
  classical
  simpa only [guard,Bool.and_eq_true,decide_eq_true_eq] using h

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
    change resource (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),_]) = true at shape
    rw [dom] at shape
    contradiction
  · exact Bool.noConfusion (show false = true from (splitGuard (forced mask)).2)
  · exact Bool.noConfusion (show false = true from (splitGuard (forced mask)).2)

end SAML_signed_norelaystate_weakid.ResourceChannel
