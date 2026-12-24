import External.oauth_wim.OAuth_proof.CredentialRedirect

namespace OAuth.CredentialProtection
open Tamarin.Semantics GroundExecution Exposure Redirect CredentialRegistration RequestIdentity
open AuthorizationResponse BrowserSecrets CredentialColumns
set_option maxHeartbeats 1500000

private abbrev rules := T.protocolAndDeductionRules ++ [freshRule]

private theorem identify {r expected : Rule} (member : r ∈ rules) (name : r.name = expected.name)
    (unique : rules.filter (·.name == expected.name) = [expected]) : r = expected := by
  have found : r ∈ rules.filter (·.name == expected.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
  exact List.mem_singleton.mp (unique ▸ found)

theorem recover {tr : Tr} (adm : T.IsAdmissibleTrace tr) (c : Protected tr) {t r σ}
    (fire : FiringAt T tr t r σ) (member : r ∈ rules) (past : Past c.tag tr t)
    (v : Var) (allowed : extra r v = true) : env c.tag σ v = clear := by
  rcases Bool.or_eq_true_iff.mp allowed with fresh | critical
  · obtain ⟨u,seen⟩ := c.registration
    exact independent_clear fire (by decide +kernel) (k := 2)
      (by change rules.all (·.freshArgument "Credentials" 2) = true; decide +kernel)
      rfl seen fresh
  have choices := List.contains_iff_mem.mp critical
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at choices
  rcases choices with ⟨name,rfl⟩ | ⟨name,rfl⟩ | ⟨name,rfl⟩ | ⟨name,rfl⟩ | ⟨name,rfl⟩
  all_goals obtain rfl := identify member name (by rfl)
  all_goals apply Classical.byContradiction; intro marked
  · have dst := CredentialRequest.destination adm.1 c fire past R[0].premises[0] (List.getElem_mem ..)
      (b := cls (pub σ "Browser")) (d := cls (pub σ "Domain")) (s := cls (lit "http"))
      (method := cls (msg σ "method")) (body := cls (msg σ "body")) rfl marked
    exact (by decide : "http" ≠ "https") (litInj dst.2.2.1)
  · have dst := CredentialRequest.destination adm.1 c fire past R[3].premises[1] (List.getElem_mem ..)
      (b := cls (pub σ "Browser")) (d := cls (pub σ "Domain")) (s := cls (pub σ "Scheme"))
      (method := cls (msg σ "method")) (body := cls (msg σ "body")) rfl marked
    have corrupt := compromise fire R[3].premises[0] (List.getElem_mem ..) rfl rfl
    change compromisedDomain tr (cls (pub σ "Domain")) at corrupt
    exact c.domainClean (dst.2.1 ▸ corrupt)
  · have result := CredentialRedirect.original adm c fire past R[41].premises[0] (List.getElem_mem ..)
      (status := cls (lit "303")) (method := cls (pub σ "method")) (body := cls (msg σ "body")) rfl marked
    let env : GroundBindings T.sig := {}
    let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
    let method := pub σ "method"
    have built := T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"method",.pub⟩) (by decide +kernel)
    have law := adm.2 OAuth.Restr_ProcessRedirect303_1.deep (List.getElem_mem (l := T.restrictions) (n := 8) (by decide))
      θ env.sorted method built t method built (fire.action R[41].actions[0] (List.getElem_mem ..))
    rcases law with get | head
    · exact (by decide : "POST" ≠ "GET") (litInj (result.2.symm.trans (Msg.cls_eq_iff.mpr get)))
    · exact (by decide : "POST" ≠ "HEAD") (litInj (result.2.symm.trans (Msg.cls_eq_iff.mpr head)))
  · have result := CredentialRedirect.original adm c fire past R[42].premises[0] (List.getElem_mem ..)
      (status := cls (lit "307")) (method := cls (pub σ "method")) (body := cls (msg σ "body")) rfl marked
    exact result.1 rfl
  · obtain ⟨reg,scheme⟩ := secrets fire R[70].premises[1] (List.getElem_mem ..) rfl rfl
    obtain ⟨browser,domain⟩ := c.owner adm.1 reg marked
    change cls (pub σ "Browser") = c.browser at browser
    change cls (pub σ "Domain") = cls c.domain at domain
    change cls (pub σ "Scheme") = cls (lit "https") at scheme
    exact noLeakState adm c.domain (authorizationServer adm.1 c.registration) c.browserClean c.domainClean
      fire R[70].premises[0] (List.getElem_mem ..) rfl (window := cls (pub σ "TLW")) (by rw [← browser, ← domain, ← scheme]; rfl)

theorem confidential {tr : Tr} (adm : T.IsAdmissibleTrace tr) (c : Protected tr) (t : Rat) :
    ¬ tr.actionOccursAt (row "K" [cls (.fresh c.tag)]) t := by
  intro seen
  have safe := safeActionFromHistory (ok c.tag) columns extra checked (recover adm c) adm.1 seen
  have noMark := safe (cls (.fresh c.tag)) (by change cls (.fresh c.tag) ∈ [cls (.fresh c.tag)]; exact .head _)
  have bit := congrFun noMark []
  change decide (c.tag = c.tag) = false at bit
  simp at bit

end OAuth.CredentialProtection
