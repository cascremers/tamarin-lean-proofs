import External.saml_sso.Shared.AssertionChannel
namespace SAML_signed_norelaystate_weakid.Credentials
open Tamarin.Semantics GroundExecution Envelope TLS
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open AssertionChannel (rules)

def cols : Exposure.Columns := AssertionChannel.cols.map fun (name,fields) =>
  (name,if name == "Client_Registered_at_IdP" then [0,1] else fields)
def extra (r : Rule) (hidden : List TheoryTerm) (v : Var) :=
  Exposure.independent "Register_Client_at_IdP" r v ||
    (r.name == R[26].name && !(hidden.contains R[26].conclusions[1].args[0]) && v == ⟨"clientSecret",.fresh⟩)
def consent : Message → Bool
  | .app _ [.pub label,.app _ [.fresh _,_]] => label == "IAuthAndConsent".toUTF8
  | _ => false

def publicName : Message → Bool
  | .pub _ => true
  | _ => false

noncomputable def guard (idp : Q) : GuardedEnvelope.Guard E := by
  classical
  exact fun peer body => publicName (signingAlgebra.onClass Envelope.respects peer) &&
    decide (peer = idp) && consent (signingAlgebra.onClass Envelope.respects body)

private theorem checkedSite {r : Rule} {policy : GuardedEnvelope.Policy} {term : TheoryTerm}
    (mem : term ∈ GuardedEnvelope.chosen true r policy) : policy term = true :=
  (List.mem_filter.mp mem).2

theorem permissible {tr : Trace FV PV E} {idp} (honest : ¬ Comp (tr := tr) idp)
    {t r σ} (fire : FiringAt T tr t r σ) (member : r ∈ rules) :
    GuardedEnvelope.check true cols extra r (GuardedEnvelope.chosen true r (GuardedEnvelope.actual true (guard idp) σ)) = true := by
  apply GuardedEnvelope.checked_of_exceptions true member
  intro failed
  let policy := GuardedEnvelope.actual true (guard idp) σ
  change (r,GuardedEnvelope.chosen true r policy) ∈
    [(R[14],[R[14].premises[1].args[0]]),
     (R[15],[R[15].premises[0].args[0]]),
     (R[19],[R[19].premises[5].args[0]]),
     (R[19],[R[19].premises[5].args[0],(GuardedEnvelope.contexts true R[19])[1]]),
     (R[21],[R[21].premises[5].args[0]]),
     (R[21],[R[21].premises[5].args[0],(GuardedEnvelope.contexts true R[21])[1]]),
     (R[23],[R[23].premises[5].args[0]]),
     (R[25],[R[25].premises[2].args[0]]),
     (R[26],[R[26].premises[3].args[0]]),
     (R[27],[R[27].premises[1].args[0]])] at failed
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at failed
  rcases failed with ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩ | ⟨rfl,mask⟩
  · have hit := checkedSite (term := R[14].premises[1].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨n,value⟩ := fire.sorted ⟨"tls_session_id",.fresh⟩
    change σ ⟨"tls_session_id",.fresh⟩ = .fresh n at value
    have pub := hit.1.1
    change publicName (signingAlgebra.eval (σ ⟨"tls_session_id",.fresh⟩)) = true at pub
    rw [value] at pub
    contradiction
  · have hit := checkedSite (term := R[15].premises[0].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    have corrupt := compromised fire R[15].premises[1] (List.getElem_mem ..) rfl rfl
    exact honest (hit.1.2 ▸ corrupt)
  · have hit := checkedSite (term := R[19].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact Bool.noConfusion (show false = true from hit.2)
  · have hit := checkedSite (term := R[19].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact Bool.noConfusion (show false = true from hit.2)
  · have hit := checkedSite (term := R[21].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨agent,ha⟩ := fire.sorted ⟨"IdP",.pub⟩
    obtain ⟨url,hu⟩ := fire.sorted ⟨"url",.pub⟩
    change σ ⟨"IdP",.pub⟩ = .pub agent at ha
    change σ ⟨"url",.pub⟩ = .pub url at hu
    have body := hit.2
    change consent (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),
      .app "pair" [signingAlgebra.eval (σ ⟨"url",.pub⟩),_]]) = true at body
    rw [ha,hu] at body
    contradiction
  · have hit := checkedSite (term := R[21].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨agent,ha⟩ := fire.sorted ⟨"IdP",.pub⟩
    obtain ⟨url,hu⟩ := fire.sorted ⟨"url",.pub⟩
    change σ ⟨"IdP",.pub⟩ = .pub agent at ha
    change σ ⟨"url",.pub⟩ = .pub url at hu
    have body := hit.2
    change consent (.app "pair" [signingAlgebra.eval (σ ⟨"IdP",.pub⟩),
      .app "pair" [signingAlgebra.eval (σ ⟨"url",.pub⟩),_]]) = true at body
    rw [ha,hu] at body
    contradiction
  · have hit := checkedSite (term := R[23].premises[5].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    exact Bool.noConfusion (show false = true from hit.2)
  · have hit := checkedSite (term := R[25].premises[2].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨n,value⟩ := fire.sorted ⟨"tls_session_id_C_SP",.fresh⟩
    change σ ⟨"tls_session_id_C_SP",.fresh⟩ = .fresh n at value
    have pub := hit.1.1
    change publicName (signingAlgebra.eval (σ ⟨"tls_session_id_C_SP",.fresh⟩)) = true at pub
    rw [value] at pub
    contradiction
  · have hit := checkedSite (term := R[26].premises[3].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨n,value⟩ := fire.sorted ⟨"tls_session_id_C_IdP",.fresh⟩
    change σ ⟨"tls_session_id_C_IdP",.fresh⟩ = .fresh n at value
    have pub := hit.1.1
    change publicName (signingAlgebra.eval (σ ⟨"tls_session_id_C_IdP",.fresh⟩)) = true at pub
    rw [value] at pub
    contradiction
  · have hit := checkedSite (term := R[27].premises[1].args[0]) (mask ▸ List.mem_cons_self ..)
    change guard idp _ _ = true at hit
    simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨n,value⟩ := fire.sorted ⟨"tls_session_id_C_IdP",.fresh⟩
    change σ ⟨"tls_session_id_C_IdP",.fresh⟩ = .fresh n at value
    have pub := hit.1.1
    change publicName (signingAlgebra.eval (σ ⟨"tls_session_id_C_IdP",.fresh⟩)) = true at pub
    rw [value] at pub
    contradiction

end SAML_signed_norelaystate_weakid.Credentials
