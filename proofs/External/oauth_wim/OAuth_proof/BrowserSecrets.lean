import External.oauth_wim.OAuth_proof.AuthorizationResponse
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace OAuth.BrowserSecrets
open Tamarin.Semantics GroundExecution CausalPredecessor Redirect CredentialRegistration RequestIdentity AuthorizationResponse

abbrev M := Msg FV PV
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev url (scheme domain path params frag : M) := pair scheme (pair domain (pair path (pair params frag)))

theorem pairParts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

private theorem respects : (EquationModel.pairing FV PV).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem noScriptResponse {s a b} (allowed : Allowed s (cls (pair a b))) : False := by
  rcases allowed with ⟨_,emptyBody⟩ | ⟨_,tag,token⟩
  · have eq := congrArg ((EquationModel.pairing FV PV).onClass respects) emptyBody
    change (Term.app "pair" [_,_] : M) = .app "NoBody" [] at eq
    exact (by decide : ("pair" : FunctionSymbolName) ≠ "NoBody") (Term.app.inj eq).1
  · have eq := congrArg ((EquationModel.pairing FV PV).onClass respects) token
    change (Term.app "pair" [_,_] : M) = .fresh tag at eq
    cases eq

theorem compromisedBrowser {tr : Tr} {r t σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "CompromisedBrowser") {b} (args : (p.inst E σ).args = [b]) :
    compromised tr b := by
  obtain ⟨ep,he,τ,u,_,before,facts⟩ := fire.origin p mem
  rw [name] at he
  change ep ∈ [(R[57],R[57].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (congrArg (fun f : GFact FV PV E => f.args) facts).trans args
  have event := before.action R[57].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "CompromiseBrowser" ((R[57].conclusions[0]).inst E τ).args) u at event
  exact ⟨u,eq ▸ event⟩

private def views := [view "Document" [3]]
private def sources := [(R[32],R[32].conclusions[0])]

private theorem noDocument {tr : Tr} (adm : T.IsAdmissibleTrace tr) (d : V)
    (role : DomainRole tr (cls d) (cls (lit "AuthServer"))) (clean : ¬ compromisedDomain tr (cls d))
    {t σ} (fire : FiringAt T tr t R[61] σ) (domain : cls (pub σ "DocDomain") = cls d)
    (secure : cls (pub σ "Scheme") = cls (lit "https")) : False := by
  let address := url (pub σ "Scheme") (pub σ "DocDomain") (pub σ "path") (msg σ "params") (msg σ "fragment")
  obtain ⟨ep,he,τ,u,_,created,matchURL⟩ := StateProvenance.origin views sources (by decide +kernel)
    fire R[61].premises[0] (List.getElem_mem ..) (k := [cls address]) rfl
  change ep ∈ [(R[32],R[32].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have addressEq : cls (url (pub τ "Scheme") (pub τ "Domain") (pub τ "path")
    (msg τ "params") (msg τ "fragment")) = cls address := List.cons.inj (Option.some.inj matchURL) |>.1
  have scheme := (pairParts addressEq).1.trans secure
  have destination := (pairParts (pairParts addressEq).2).1.trans domain
  let n : V := ⟨fr τ "nonce", T.built_term (by intro h; contradiction) created.sorted (.var ⟨"nonce",.fresh⟩) (by decide +kernel)⟩
  have sent := RequestIdentity.sent created R[32].premises[1] (List.getElem_mem ..)
    (b := cls (pub τ "Browser")) (d := cls (pub τ "Domain")) (s := cls (pub τ "Scheme")) (n := cls n) rfl
  rw [scheme,destination] at sent
  apply noScriptResponse (a := pub τ "script") (b := msg τ "scriptstate")
    (classify adm d n role clean sent created R[32].premises[0] (List.getElem_mem ..) (status := cls (pub τ "status")) ?_)
  rw [← scheme]
  rfl

/-- Neither a compromised browser state nor a script document can expose the HTTPS
secrets of an honest browser at its honest authorization server. -/
theorem noLeakState {tr : Tr} (adm : T.IsAdmissibleTrace tr) {b} (d : V)
    (role : DomainRole tr (cls d) (cls (lit "AuthServer")))
    (hc : ¬ compromised tr b) (hd : ¬ compromisedDomain tr (cls d))
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "LeakState") {window} (args : (p.inst E σ).args = [b,cls d,cls (lit "https"),window]) : False := by
  obtain ⟨ep,he,τ,u,_,before,facts⟩ := fire.origin p mem
  rw [name] at he
  change ep ∈ [(R[58],R[58].conclusions[0]),(R[61],R[61].conclusions[0])] at he
  have eq := (congrArg (fun f : GFact FV PV E => f.args) facts).trans args
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals change [_,_,_,_] = [b,cls d,cls (lit "https"),window] at eq
  all_goals simp only [List.cons.injEq,and_true] at eq
  · have bad := compromisedBrowser before R[58].premises[0] (List.getElem_mem ..) rfl rfl
    change compromised tr (cls (pub τ "Browser")) at bad
    exact hc (eq.1 ▸ bad)
  · exact noDocument adm d role hd before eq.2.1 eq.2.2.1

end OAuth.BrowserSecrets
