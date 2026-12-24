import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.SigningKeys
import TamarinDyLean.ProtocolProofs.SignedPayload

namespace SAML_signed_norelaystate_weakid.ResolutionPrivacy
open Tamarin.Semantics GroundExecution Envelope TLS SigningKeys
open SignatureOccurrence (exactPair)
variable {tr : Trace FV PV E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def body (rid sp idp handle : Message) :=
  pair (lit "ArtifactResolve") (pair rid (pair sp (pair (lit "Artifact") (pair idp handle))))

private def argument (t : TheoryTerm) (i : Nat) := match t with
  | .app _ xs => xs[i]?.getD (.pub "")
  | _ => .pub ""

private theorem wrongLabel {m : Message} {rid sp idp handle : Message} {label : String}
    (different : label ≠ "ArtifactResolve")
    (observed : sub [0] (signingAlgebra.eval m) = some (signingAlgebra.eval (lit label)))
    (eq : cls m = cls (body rid sp idp handle)) : False := by
  have wrong := TLS.subEq eq [0] observed (y := lit "ArtifactResolve") rfl
  exact different (String.toByteArray_inj.mp (Term.pub.inj (congrArg (signingAlgebra.onClass Envelope.respects) wrong)))

/-- An adversary-side server can extract the selected signature only from a
request whose sender already supplied it as ordinary input. The resolver
sends its own signature to the IdP named inside the signed body. -/
private theorem forwarded {t σ} (fire : FiringAt T tr t R[15] σ)
    (rid sp idp handle : Message) (key : Q) (honest : ¬ Comp (tr := tr) (cls idp))
    (hit : ((SignatureOccurrence.model (exactPair (cls (body rid sp idp handle)) key)).eval (σ ⟨"message",.msg⟩)).2 ≠ Exposure.clear) :
    ∃ τ u, u < t ∧ FiringAt T tr u R[13] τ ∧
      ((SignatureOccurrence.model (exactPair (cls (body rid sp idp handle)) key)).eval (τ ⟨"message",.msg⟩)).2 ≠ Exposure.clear := by
  let mark := exactPair (cls (body rid sp idp handle)) key
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  have corrupt := compromised fire R[15].premises[1] (List.getElem_mem ..) rfl rfl
  change Comp (tr := tr) (cls (σ ⟨"Agent",.pub⟩)) at corrupt
  obtain ⟨ep,he,τ,u,lt,prior,eq⟩ := requestOrigin fire R[15].premises[0] (List.getElem_mem ..)
    [σ ⟨"Agent",.pub⟩,σ ⟨"tls_session_id",.fresh⟩,σ ⟨"message",.msg⟩] rfl
  have consider (term : TheoryTerm) (same : cls (term.inst τ) = cls (σ ⟨"message",.msg⟩)) :
      ∃ s ∈ SignatureOccurrence.candidates term, SignatureOccurrence.value mark τ s ≠ Exposure.clear := by
    apply SignatureOccurrence.candidate_of_mark mark prior.sorted
    intro clean
    have bits := congrArg (fun x => ((SignatureOccurrence.model mark).onClass ok x).2) same
    exact hit (bits ▸ clean)
  change ep ∈ [requestSites[0],requestSites[1],requestSites[2],requestSites[3],requestSites[4],requestSites[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have same := TLS.subEq eq [2] (x := (argument requestSites[0].2 2).inst τ) (y := σ ⟨"message",.msg⟩) rfl rfl
    have bits := congrArg (fun x => ((SignatureOccurrence.model mark).onClass ok x).2) same
    exact ⟨τ,u,lt,prior,fun clean => hit (bits ▸ clean)⟩
  · have same := TLS.subEq eq [2] (x := (argument requestSites[1].2 2).inst τ) (y := σ ⟨"message",.msg⟩) rfl rfl
    obtain ⟨site,mem,dirty⟩ := consider (argument requestSites[1].2 2) same
    change site ∈ [(SignatureOccurrence.candidates (argument requestSites[1].2 2))[0]] at mem
    obtain rfl := List.mem_singleton.mp mem
    have msg := (SignatureOccurrence.exact_hit dirty).1
    have id := TLS.subEq msg [1,1,1,1,0] (x := τ ⟨"IdP",.pub⟩) (y := idp) rfl rfl
    have recipient := TLS.subEq eq [0] (x := τ ⟨"IdP",.pub⟩) (y := σ ⟨"Agent",.pub⟩) rfl rfl
    exact (honest ((recipient.symm.trans id) ▸ corrupt)).elim
  · have same := TLS.subEq eq [2] (x := (argument requestSites[2].2 2).inst τ) (y := σ ⟨"message",.msg⟩) rfl rfl
    obtain ⟨site,mem,dirty⟩ := consider (argument requestSites[2].2 2) same
    contradiction
  · have same := TLS.subEq eq [2] (x := (argument requestSites[3].2 2).inst τ) (y := σ ⟨"message",.msg⟩) rfl rfl
    obtain ⟨site,mem,dirty⟩ := consider (argument requestSites[3].2 2) same
    change site ∈ [(SignatureOccurrence.candidates (argument requestSites[3].2 2))[0]] at mem
    obtain rfl := List.mem_singleton.mp mem
    have msg := (SignatureOccurrence.exact_hit dirty).1
    exact (wrongLabel (label := "AuthnRequest") (by decide) rfl msg).elim
  · have same := TLS.subEq eq [2] (x := (argument requestSites[4].2 2).inst τ) (y := σ ⟨"message",.msg⟩) rfl rfl
    obtain ⟨site,mem,dirty⟩ := consider (argument requestSites[4].2 2) same
    contradiction
  · have same := TLS.subEq eq [2] (x := (argument requestSites[5].2 2).inst τ) (y := σ ⟨"message",.msg⟩) rfl rfl
    obtain ⟨site,mem,dirty⟩ := consider (argument requestSites[5].2 2) same
    contradiction

private abbrev sites := SignatureOccurrence.obligations (T.protocolAndDeductionRules ++ [freshRule])

/-- No ordinary input can carry an artifact-resolution signature issued by an
honest SP for an honest IdP. Requests addressed to that IdP remain opaque. -/
theorem privateInput (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (rid sp idp handle : Message) (key : Q) (issuedKey : Key tr (cls sp) key)
    (honestSP : ¬ Comp (tr := tr) (cls sp)) (honestIdP : ¬ Comp (tr := tr) (cls idp))
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    SignatureOccurrence.Clean (exactPair (cls (body rid sp idp handle)) key)
      (SignatureOccurrence.respects _ (by decide +kernel)) (p.inst E σ) := by
  let mark := exactPair (cls (body rid sp idp handle)) key
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  apply fire.inductEarlier (fun _ r σ => ∀ p ∈ r.premises, SignatureOccurrence.Clean mark ok (p.inst E σ)) _ p mem
  intro t r σ now ih p hp
  apply Classical.byContradiction
  intro dirty
  obtain ⟨ep,hm,τ,u,lt,prior,hit⟩ := SignatureOccurrence.earlier mark ok now p hp dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4]] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w,v,before,src,h⟩ := forwarded prior rid sp idp handle key honestIdP hit
    have clean := ih src (Std.lt_trans before lt) R[13].premises[0] (List.getElem_mem ..)
    exact h (clean _ (List.mem_singleton_self _))
  · exact wrongLabel (label := "AuthnRequest") (by decide) rfl (SignatureOccurrence.exact_hit hit).1
  · first
      | exact wrongLabel (label := "Response") (by decide) rfl (SignatureOccurrence.exact_hit hit).1
      | exact wrongLabel (label := "ArtifactResponse") (by decide) rfl (SignatureOccurrence.exact_hit hit).1
  · first
      | exact wrongLabel (label := "Response") (by decide) rfl (SignatureOccurrence.exact_hit hit).1
      | exact wrongLabel (label := "ArtifactResponse") (by decide) rfl (SignatureOccurrence.exact_hit hit).1
  · have keyEq := (SignatureOccurrence.exact_hit hit).2
    exact notKnowledgePremise valid issuedKey honestSP prior T.protocolAndDeductionRules[37].premises[1]
      (List.getElem_mem ..) rfl (by rw [← keyEq]; rfl)

end SAML_signed_norelaystate_weakid.ResolutionPrivacy
