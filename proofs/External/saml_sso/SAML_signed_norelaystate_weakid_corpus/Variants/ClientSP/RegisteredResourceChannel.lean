import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceChannel
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ServiceResource

namespace SAML_signed_norelaystate_weakid.RegisteredResource
open Tamarin.Semantics GroundExecution Envelope TLS Identity
open AssertionChannel (rules forced corruptClient)
open ResourceChannel (resource)
variable {tr : Trace FV PV E}
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable def guard (tr : Trace FV PV E) (agent : Q) : GuardedResponse.Guard E := by
  classical
  exact fun id body => decide (∃ sp, Start (tr := tr) agent sp id) &&
    resource (signingAlgebra.onClass Envelope.respects body)

def cols : Exposure.Columns := AssertionChannel.cols.map fun (name,fields) =>
  (name, if name == "Client_Has_Resource" then [0,1,2] else fields)

def extra (r : Rule) (hidden : List TheoryTerm) (v : Var) :=
  Exposure.independent "Register_Resource_at_SP" r v ||
    (r.name == R[20].name && !(hidden.contains R[20].conclusions[0].args[0]) && v == ⟨"res",.fresh⟩)

private theorem splitGuard {agent id body : Q} (h : guard tr agent id body = true) :
    (∃ sp, Start (tr := tr) agent sp id) ∧ resource (signingAlgebra.onClass Envelope.respects body) = true := by
  classical
  simpa only [guard,Bool.and_eq_true,decide_eq_true_eq] using h

theorem permissible {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {c} (honest : ¬ Comp (tr := tr) c)
    {t r σ} (fire : FiringAt T tr t r σ) (member : r ∈ rules) :
    GuardedResponse.check cols extra r (GuardedResponse.chosen r (GuardedResponse.actual (guard tr c) σ)) = true := by
  apply GuardedResponse.checked_of_exceptions member
  intro failed
  let policy := GuardedResponse.actual (guard tr c) σ
  change (r,GuardedResponse.chosen r policy) ∈
    [(R[14],[R[14].premises[1].args[0]]),(R[25],[R[25].premises[2].args[0]]),
     (R[26],[R[26].premises[3].args[0]]),(R[27],[R[27].premises[1].args[0]])] at failed
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at failed
  rcases failed with ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩
  · obtain ⟨s,start⟩ := (splitGuard (forced mask)).1
    obtain ⟨a,b,corrupt,started⟩ := corruptClient fire
    exact honest ((endpoints valid started start).1 ▸ corrupt)
  · have shape := (splitGuard (forced mask)).2
    obtain ⟨name,dom⟩ := fire.sorted ⟨"IdP",.pub⟩
    change σ ⟨"IdP",.pub⟩ = .pub name at dom
    change resource (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),_]) = true at shape
    rw [dom] at shape
    contradiction
  · exact Bool.noConfusion (show false = true from (splitGuard (forced mask)).2)
  · exact Bool.noConfusion (show false = true from (splitGuard (forced mask)).2)

end SAML_signed_norelaystate_weakid.RegisteredResource
