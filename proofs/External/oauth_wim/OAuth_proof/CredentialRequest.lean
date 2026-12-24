import External.oauth_wim.OAuth_proof.CredentialColumns

namespace OAuth.CredentialRequest
open Tamarin.Semantics GroundExecution CausalPredecessor Exposure Redirect CredentialRegistration RequestIdentity CredentialColumns
set_option maxHeartbeats 1500000

private def views := [view "Request" [0,1,2,4,12] true,view "BrowserData" [0,1,2,3,12],
  view "Browser_Out" [0,2,3,7,15],view "Browser_Send_HTTP" [0,4,3,8,13],
  view "Browser_Send_HTTP_Post_Ref" [0,4,3,8,12],view "Send_Request_Browser" [0,4,3,8,13]]
private def sources := [(R[21],R[21].conclusions[1]),(R[43],R[43].conclusions[0]),
  (R[51],R[51].conclusions[0]),(R[60],R[60].conclusions[0]),(R[62],R[62].conclusions[0]),
  (R[63],R[63].conclusions[0]),(R[64],R[64].conclusions[0]),(R[65],R[65].conclusions[0]),
  (R[66],R[66].conclusions[0]),(R[76],R[76].conclusions[0])]

noncomputable abbrev bodyKey := StateProvenance.key (KeyExpr.classAlgebra FV PV E) views

/-- Among request bodies that can reach the network or browser cache, only the
original HTTPS authorization POST may expose the registered login. -/
theorem destination {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (c : Protected tr) {t r σ} (fire : FiringAt T tr t r σ) (past : Past c.tag tr t)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) {b d s method body}
    (fields : bodyKey (p.inst E σ) = some [b,d,s,method,body]) (marked : marks c.tag body ≠ clear) :
    b = c.browser ∧ d = cls c.domain ∧ s = cls (lit "https") ∧ method = cls (lit "POST") := by
  obtain ⟨ep,he,τ,u,lt,prior,data⟩ := StateProvenance.origin views sources (by decide +kernel) fire p mem fields
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change some [_,_,_,_,_] = some [b,d,s,method,body] at data
  all_goals simp only [Option.some.injEq,List.cons.injEq,and_true] at data
  all_goals obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := data
  all_goals first
    | exact (marked rfl).elim
    | exact (marked (clear_of_input prior (ok c.tag) columns (past prior lt)
        (v := ⟨"body",.msg⟩) (by decide +kernel))).elim
    | exact (marked (clear_of_input prior (ok c.tag) columns (past prior lt)
        (v := ⟨"data",.msg⟩) (by decide +kernel))).elim
    | skip
  have registration := (secrets prior R[76].premises[1] (List.getElem_mem ..) rfl rfl).1
  have account := c.owner valid registration (by
    intro clean
    apply marked
    obtain ⟨domain,value⟩ := prior.sorted ⟨"ClientDomain",.pub⟩
    change pub τ "ClientDomain" = .pub domain at value
    change Exposure.branch (marks c.tag (cls (fr τ "login")))
      (Exposure.branch ((model c.tag).eval (pub τ "ClientDomain")) clear) = clear
    change marks c.tag (cls (fr τ "login")) = clear at clean
    rw [clean,value]
    exact (by change Exposure.branch clear (Exposure.branch clear clear) = clear; rw [branch_clear,branch_clear]))
  exact ⟨account.1,account.2,rfl,rfl⟩

end OAuth.CredentialRequest
