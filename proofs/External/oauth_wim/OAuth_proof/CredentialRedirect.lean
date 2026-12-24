import External.oauth_wim.OAuth_proof.CredentialRequest

namespace OAuth.CredentialRedirect
open Tamarin.Semantics GroundExecution CausalPredecessor Exposure Redirect CredentialRegistration RequestIdentity
open AuthorizationResponse CredentialColumns

private def views := [view "ProcessRedirect" [3,5,6],view "ProcessRedirectFragment" [3,5,6],
  view "ProcessRedirectOrigin" [3,5,6]]
private def sources := [(R[35],R[35].conclusions[0])]
noncomputable abbrev redirection := StateProvenance.key (KeyExpr.classAlgebra FV PV E) views

/-- A redirect retaining a credential-bearing body came from the initial POST.
The authorization server's response excludes the 307 method-preserving branch. -/
theorem original {tr : Tr} (adm : T.IsAdmissibleTrace tr) (c : Protected tr) {t r σ}
    (fire : FiringAt T tr t r σ) (past : Past c.tag tr t) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {status method body} (fields : redirection (p.inst E σ) = some [status,method,body])
    (marked : marks c.tag body ≠ clear) :
    status ≠ cls (lit "307") ∧ method = cls (lit "POST") := by
  obtain ⟨ep,he,τ,u,lt,prior,data⟩ := StateProvenance.origin views sources (by decide +kernel) fire p mem fields
  change ep ∈ [(R[35],R[35].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  change some [cls (pub τ "status"),cls (pub τ "method"),cls (msg τ "reqbody")] = some [status,method,body] at data
  simp only [Option.some.injEq,List.cons.injEq,and_true] at data
  obtain ⟨rfl,rfl,rfl⟩ := data
  obtain ⟨b,d,s,m⟩ := CredentialRequest.destination adm.1 c prior
    (fun earlier before => past earlier (Std.lt_trans before lt)) R[35].premises[1] (List.getElem_mem ..)
    (b := cls (pub τ "Browser")) (d := cls (pub τ "requestDomain")) (s := cls (pub τ "requestScheme"))
    (method := cls (pub τ "method")) rfl marked
  let nonce : V := ⟨fr τ "nonce", T.built_term (by intro h; contradiction) prior.sorted (.var ⟨"nonce",.fresh⟩) (by decide +kernel)⟩
  have sent := RequestIdentity.sent prior R[35].premises[1] (List.getElem_mem ..)
    (b := cls (pub τ "Browser")) (d := cls (pub τ "requestDomain")) (s := cls (pub τ "requestScheme")) (n := cls nonce) rfl
  rw [b,d,s] at sent
  have reply := classify adm c.domain nonce (authorizationServer adm.1 c.registration) c.domainClean sent prior
    R[35].premises[0] (List.getElem_mem ..) (status := cls (pub τ "status")) (body := cls (msg τ "body")) (by rw [← s]; rfl)
  refine ⟨?_,m⟩
  intro is307
  rcases reply with ⟨is303,_⟩ | ⟨is200,_⟩
  · exact (by decide : "303" ≠ "307") (litInj (is303.symm.trans is307))
  · exact (by decide : "200" ≠ "307") (litInj (is200.symm.trans is307))

end OAuth.CredentialRedirect
