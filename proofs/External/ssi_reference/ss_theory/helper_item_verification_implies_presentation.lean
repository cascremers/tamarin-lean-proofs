import External.ssi_reference.ss_theory.RequestOrigins
import TamarinDyLean.Replay.Kernel

namespace Reference_SSI.helper_item_verification_implies_presentation
open Tamarin.Semantics GroundExecution CausalPredecessor PrivateOrigin
open Reference_SSI

private abbrev cls := RequestOrigins.cls
private def source (v credential attrs nonce : Message) (f : GFact FV PV Reference_SSI.deep.sig.equations) :=
  ∃ (p h req : Message), h.Built Reference_SSI.deep.sig ∧ req.Built Reference_SSI.deep.sig ∧
    f = ⟨"CredentialAddedToPresentation", false, [cls p, cls h, cls v, cls req, cls credential, cls attrs]⟩ ∧
    RequestOrigins.nonceOf (cls req) = some (cls nonce)

private theorem introduced (v credential attrs nonce : Message) :
    ∀ g, IsGroundInstance Reference_SSI.deep.sig (Reference_SSI.deep.protocolAndDeductionRules ++ [freshRule]) g →
      Has (marked PrivateTags.respects (.app "pres_proof" ([credential, attrs, v, nonce].map signingAlgebra.eval))) g.conclusions →
      Has (source v credential attrs nonce) g.actions ∨
        Has (marked PrivateTags.respects (.app "pres_proof" ([credential, attrs, v, nonce].map signingAlgebra.eval))) g.premises := by
  apply propagates (sig := Reference_SSI.deep.sig) PrivateTags.respects "pres_proof" (by decide)
  intro rule site mem τ sorted hit
  change (rule, site) ∈ [(Reference_SSI.deep.rules[21], ⟨true, (.app "pres_proof" [(.var ⟨"scred", .msg⟩), (.var ⟨"selAttrs", .msg⟩), (.var ⟨"v", .msg⟩), (.var ⟨"n", .msg⟩)])⟩),
    (Reference_SSI.deep.rules[24], ⟨true, (.app "pres_proof" [(.var ⟨"scred", .msg⟩), (.var ⟨"selAttrs", .msg⟩), (.var ⟨"v", .msg⟩), (.var ⟨"n", .msg⟩)])⟩)] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change (.app "pres_proof" [signingAlgebra.eval (τ ⟨"scred", .msg⟩), signingAlgebra.eval (τ ⟨"selAttrs", .msg⟩), signingAlgebra.eval (τ ⟨"v", .msg⟩), signingAlgebra.eval (τ ⟨"n", .msg⟩)] : Message) = .app "pres_proof" _ at hit
    have parts := (Term.app.inj hit).2
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at parts
    obtain ⟨credEq, attrEq, verifierEq, nonceEq⟩ := parts
    have credClass := PrivateTags.class_eq credEq
    have attrClass := PrivateTags.class_eq attrEq
    have verifierClass := PrivateTags.class_eq verifierEq
    have nonceClass := PrivateTags.class_eq nonceEq
    refine ⟨_, List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[21].actions) (n := 0) (by decide)), ?_⟩
    refine ⟨(τ ⟨"pid", .msg⟩), (τ ⟨"h", .msg⟩), (.app "pres_req" [(τ ⟨"v", .msg⟩), (τ ⟨"h", .msg⟩), (τ ⟨"ctype", .msg⟩), (τ ⟨"reqAttrs", .msg⟩), (τ ⟨"n", .msg⟩)]), sorted ⟨"h", .msg⟩, Reference_SSI.deep.built_term (by intro h; contradiction) sorted (.app "pres_req" [(.var ⟨"v", .msg⟩), (.var ⟨"h", .msg⟩), (.var ⟨"ctype", .msg⟩), (.var ⟨"reqAttrs", .msg⟩), (.var ⟨"n", .msg⟩)]) (by decide), ?_, ?_⟩
    · change (⟨"CredentialAddedToPresentation", false, [cls (τ ⟨"pid", .msg⟩), cls (τ ⟨"h", .msg⟩), cls (τ ⟨"v", .msg⟩), cls (.app "pres_req" [(τ ⟨"v", .msg⟩), (τ ⟨"h", .msg⟩), (τ ⟨"ctype", .msg⟩), (τ ⟨"reqAttrs", .msg⟩), (τ ⟨"n", .msg⟩)]), cls (τ ⟨"scred", .msg⟩), cls (τ ⟨"selAttrs", .msg⟩)]⟩ : GFact FV PV Reference_SSI.deep.sig.equations) = _
      simp only [← credClass, ← attrClass, ← verifierClass, cls, RequestOrigins.cls]
    · exact (RequestOrigins.nonce_of_request _ _ _ _ _).trans (congrArg some nonceClass)
  · change (.app "pres_proof" [signingAlgebra.eval (τ ⟨"scred", .msg⟩), signingAlgebra.eval (τ ⟨"selAttrs", .msg⟩), signingAlgebra.eval (τ ⟨"v", .msg⟩), signingAlgebra.eval (τ ⟨"n", .msg⟩)] : Message) = .app "pres_proof" _ at hit
    have parts := (Term.app.inj hit).2
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at parts
    obtain ⟨credEq, attrEq, verifierEq, nonceEq⟩ := parts
    have credClass := PrivateTags.class_eq credEq
    have attrClass := PrivateTags.class_eq attrEq
    have verifierClass := PrivateTags.class_eq verifierEq
    have nonceClass := PrivateTags.class_eq nonceEq
    refine ⟨_, List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[24].actions) (n := 0) (by decide)), ?_⟩
    refine ⟨(τ ⟨"pid", .msg⟩), (τ ⟨"h", .msg⟩), (.app "pres_req" [(τ ⟨"v", .msg⟩), (τ ⟨"h", .msg⟩), (τ ⟨"ctype", .msg⟩), (τ ⟨"reqAttrs", .msg⟩), (τ ⟨"n", .msg⟩)]), sorted ⟨"h", .msg⟩, Reference_SSI.deep.built_term (by intro h; contradiction) sorted (.app "pres_req" [(.var ⟨"v", .msg⟩), (.var ⟨"h", .msg⟩), (.var ⟨"ctype", .msg⟩), (.var ⟨"reqAttrs", .msg⟩), (.var ⟨"n", .msg⟩)]) (by decide), ?_, ?_⟩
    · change (⟨"CredentialAddedToPresentation", false, [cls (τ ⟨"pid", .msg⟩), cls (τ ⟨"h", .msg⟩), cls (τ ⟨"v", .msg⟩), cls (.app "pres_req" [(τ ⟨"v", .msg⟩), (τ ⟨"h", .msg⟩), (τ ⟨"ctype", .msg⟩), (τ ⟨"reqAttrs", .msg⟩), (τ ⟨"n", .msg⟩)]), cls (τ ⟨"scred", .msg⟩), cls (τ ⟨"selAttrs", .msg⟩)]⟩ : GFact FV PV Reference_SSI.deep.sig.equations) = _
      simp only [← credClass, ← attrClass, ← verifierClass, cls, RequestOrigins.cls]
    · exact (RequestOrigins.nonce_of_request _ _ _ _ _).trans (congrArg some nonceClass)

theorem proof : Reference_SSI.helper_item_verification_implies_presentation := by
  intro tr adm θ _ v _ pid _ scred _ i _ ctype _ started event
  obtain ⟨entry, emitter, σ, firing, eqn⟩ := Theory.emitter_of_occurs adm.1 event
  change entry ∈ [(Reference_SSI.deep.rules[29], Reference_SSI.deep.rules[29].actions[0]), (Reference_SSI.deep.rules[31], Reference_SSI.deep.rules[31].actions[0])] at emitter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at emitter
  rcases emitter with rfl | rfl
  · have args := congrArg Fact.args eqn
    change [cls (σ ⟨"v", .msg⟩), cls (σ ⟨"pid", .msg⟩), cls (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"sig", .msg⟩)]), cls (σ ⟨"i", .msg⟩), cls (σ ⟨"ctype", .msg⟩)] = [cls v, cls pid, cls scred, cls i, cls ctype] at args
    simp only [List.cons.injEq, and_true] at args
    let token : Message := .app "pres_proof" [signingAlgebra.eval (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"sig", .msg⟩)]), signingAlgebra.eval (σ ⟨"selAttrs", .msg⟩), signingAlgebra.eval (σ ⟨"v", .msg⟩), signingAlgebra.eval (σ ⟨"n", .msg⟩)]
    have pre : Has (marked PrivateTags.respects token) (Reference_SSI.deep.rules[29].inst Reference_SSI.deep.sig.equations σ).premises := by
      refine ⟨_, List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[29].premises) (n := 0) (by decide)), ?_⟩
      apply (marked_inst PrivateTags.respects token _ σ).mpr
      refine ⟨_, List.getElem_mem (l := Reference_SSI.deep.rules[29].premises[0].args) (n := 4) (by decide), ?_⟩
      change Within token (.app "cons" [.app "item" [_, _, token], _])
      exact .child (.head _) (.child (.tail _ (.tail _ (.head _))) .here)
    obtain ⟨prior, f, seen, ⟨p, holder, request, holderBuilt, requestBuilt, rfl, originNonce⟩, earlier⟩ :=
      firing.before _ _ (introduced (σ ⟨"v", .msg⟩) (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"sig", .msg⟩)]) (σ ⟨"selAttrs", .msg⟩) (σ ⟨"n", .msg⟩)) pre
    have srcReq := RequestOrigins.of_added adm.1 seen (p := cls p) (req := cls request) rfl originNonce
    have dstReq := RequestOrigins.of_pending adm.1 firing Reference_SSI.deep.rules[29].premises[0]
      (List.getElem_mem (l := Reference_SSI.deep.rules[29].premises) (n := 0) (by decide)) ⟨"PendingPresentationVerification0", false, [.arg 1, .arg 3]⟩ (.head _)
      (p := cls (σ ⟨"pid", .msg⟩)) (req := cls (.app "pres_req" [(σ ⟨"v", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"reqAttrs", .msg⟩), (σ ⟨"n", .msg⟩)])) rfl (RequestOrigins.nonce_of_request _ _ _ _ _)
    have same := RequestOrigins.same_session adm.1 srcReq dstReq
    refine ⟨holder, holderBuilt, request, requestBuilt, (σ ⟨"selAttrs", .msg⟩), firing.sorted ⟨"selAttrs", .msg⟩, prior, ?_, earlier⟩
    change tr.actionOccursAt ⟨"CredentialAddedToPresentation", false, [cls pid, cls holder, cls v, cls request, cls scred, cls (σ ⟨"selAttrs", .msg⟩)]⟩ prior
    grind
  · have args := congrArg Fact.args eqn
    change [cls (σ ⟨"v", .msg⟩), cls (σ ⟨"pid", .msg⟩), cls (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"sig", .msg⟩)]), cls (σ ⟨"i", .msg⟩), cls (σ ⟨"ctype", .msg⟩)] = [cls v, cls pid, cls scred, cls i, cls ctype] at args
    simp only [List.cons.injEq, and_true] at args
    let token : Message := .app "pres_proof" [signingAlgebra.eval (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"sig", .msg⟩)]), signingAlgebra.eval (σ ⟨"selAttrs", .msg⟩), signingAlgebra.eval (σ ⟨"v", .msg⟩), signingAlgebra.eval (σ ⟨"n", .msg⟩)]
    have pre : Has (marked PrivateTags.respects token) (Reference_SSI.deep.rules[31].inst Reference_SSI.deep.sig.equations σ).premises := by
      refine ⟨_, List.mem_map_of_mem (List.getElem_mem (l := Reference_SSI.deep.rules[31].premises) (n := 0) (by decide)), ?_⟩
      apply (marked_inst PrivateTags.respects token _ σ).mpr
      refine ⟨_, List.getElem_mem (l := Reference_SSI.deep.rules[31].premises[0].args) (n := 4) (by decide), ?_⟩
      change Within token (.app "cons" [.app "item" [_, _, token], _])
      exact .child (.head _) (.child (.tail _ (.tail _ (.head _))) .here)
    obtain ⟨prior, f, seen, ⟨p, holder, request, holderBuilt, requestBuilt, rfl, originNonce⟩, earlier⟩ :=
      firing.before _ _ (introduced (σ ⟨"v", .msg⟩) (.app "scred" [(.app "cred" [(σ ⟨"i", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"pdata", .msg⟩), (σ ⟨"meta", .msg⟩)]), (σ ⟨"sig", .msg⟩)]) (σ ⟨"selAttrs", .msg⟩) (σ ⟨"n", .msg⟩)) pre
    have srcReq := RequestOrigins.of_added adm.1 seen (p := cls p) (req := cls request) rfl originNonce
    have dstReq := RequestOrigins.of_pending adm.1 firing Reference_SSI.deep.rules[31].premises[0]
      (List.getElem_mem (l := Reference_SSI.deep.rules[31].premises) (n := 0) (by decide)) ⟨"PendingPresentationVerification1", false, [.arg 1, .arg 3]⟩ (.tail _ (.head _))
      (p := cls (σ ⟨"pid", .msg⟩)) (req := cls (.app "pres_req" [(σ ⟨"v", .msg⟩), (σ ⟨"h", .msg⟩), (σ ⟨"ctype", .msg⟩), (σ ⟨"reqAttrs", .msg⟩), (σ ⟨"n", .msg⟩)])) rfl (RequestOrigins.nonce_of_request _ _ _ _ _)
    have same := RequestOrigins.same_session adm.1 srcReq dstReq
    refine ⟨holder, holderBuilt, request, requestBuilt, (σ ⟨"selAttrs", .msg⟩), firing.sorted ⟨"selAttrs", .msg⟩, prior, ?_, earlier⟩
    change tr.actionOccursAt ⟨"CredentialAddedToPresentation", false, [cls pid, cls holder, cls v, cls request, cls scred, cls (σ ⟨"selAttrs", .msg⟩)]⟩ prior
    grind

#tamarin_check_axioms proof
end Reference_SSI.helper_item_verification_implies_presentation
