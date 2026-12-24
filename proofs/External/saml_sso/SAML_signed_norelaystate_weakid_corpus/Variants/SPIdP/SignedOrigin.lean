import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.SigningKeys

namespace SAML_signed_norelaystate_weakid.SignedOrigin
open Tamarin.Semantics GroundExecution PrivateOrigin Envelope TLS SigningKeys
variable {tr : Trace FV PV E}

inductive Kind | authentication | resolution
def Kind.tag : Kind → String | .authentication => "AuthnRequest" | .resolution => "ArtifactResolve"
private abbrev sites := obligations "sign" (T.protocolAndDeductionRules ++ [freshRule])
def Kind.site : Kind → Rule × Site | .authentication => sites[0] | .resolution => sites[1]

private theorem within_of_sub (p : List Nat) (m x : Message) (h : sub p m = some x) : Within x m := by
  induction p generalizing m with
  | nil => obtain rfl := Option.some.inj h; exact .here
  | cons i p ih =>
    cases m with
    | var v => exact nomatch v
    | fresh | pub => contradiction
    | app f xs =>
      obtain ⟨y,mem,found⟩ := Option.bind_eq_some_iff.mp h
      exact .child (List.mem_of_getElem? mem) (ih y found)

theorem origin (valid : IsTrace T.sig T.protocolAndDeductionRules tr) (kind : Kind)
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (arg : TheoryTerm) (member : arg ∈ p.args) (path : List Nat)
    (rest key : Message) {agent : Q} (issuedKey : Key tr agent (cls key)) (honest : ¬ Comp (tr := tr) agent)
    (contains : sub path (normal σ arg) = some (signingAlgebra.eval (.app "sign" [pair (lit kind.tag) rest,key]))) :
    ∃ τ u, u < t ∧ FiringAt T tr u kind.site.1 τ ∧
      cls (kind.site.2.term.inst τ) = cls (.app "sign" [pair (lit kind.tag) rest,key]) := by
  let args := [signingAlgebra.eval (pair (lit kind.tag) rest),signingAlgebra.eval key]
  have marked : marked Envelope.respects (.app "sign" args) (p.inst E σ) :=
    (marked_inst ..).mpr ⟨arg,member,within_of_sub path _ _ contains⟩
  obtain ⟨ep,he,τ,u,lt,prior,hit⟩ := earlierSite Envelope.respects "sign" (by decide) args fire p hp marked
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5]] at he
  have introduced : ep.2.introduced = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have eq : cls (ep.2.term.inst τ) = cls (.app "sign" [pair (lit kind.tag) rest,key]) := by
    apply class_eq
    change normal τ ep.2.term = .app "sign" args
    simpa only [Site.Hit,introduced,ite_true] using hit
  have wrong (label : String) (ne : label ≠ kind.tag)
      (found : sub [0,0] (normal τ ep.2.term) = some (.pub label.toUTF8)) : False := by
    have same := subEq eq [0,0] (x := lit label) (y := lit kind.tag) found rfl
    exact ne (String.toByteArray_inj.mp (Term.pub.inj (congrArg (signingAlgebra.onClass Envelope.respects) same)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · cases kind with
    | authentication => exact ⟨τ,u,lt,prior,eq⟩
    | resolution => exact False.elim (wrong "AuthnRequest" (by decide) rfl)
  · cases kind with
    | authentication => exact False.elim (wrong "ArtifactResolve" (by decide) rfl)
    | resolution => exact ⟨τ,u,lt,prior,eq⟩
  · exact False.elim (wrong "Response" (by cases kind <;> decide) rfl)
  · exact False.elim (wrong "ArtifactResponse" (by cases kind <;> decide) rfl)
  · exact False.elim (wrong "Response" (by cases kind <;> decide) rfl)
  · have keyEq : cls (τ ⟨"x2",.msg⟩) = cls key := subEq eq [1] rfl rfl
    exact False.elim (notKnowledgePremise valid issuedKey honest prior T.protocolAndDeductionRules[37].premises[1]
      (List.getElem_mem ..) rfl (congrArg (fun x => [x]) keyEq))

end SAML_signed_norelaystate_weakid.SignedOrigin
