import External.oauth_wim.OAuth_proof.Methods
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace OAuth.CredentialRegistration
open Tamarin.Semantics GroundExecution Redirect

abbrev row (name : String) (args : List C) : GFact FV PV E := ⟨name, false, args⟩
abbrev pub (σ : GSubst FV PV) (s : String) := σ ⟨s, .pub⟩
abbrev fr (σ : GSubst FV PV) (s : String) := σ ⟨s, .fresh⟩
abbrev msg (σ : GSubst FV PV) (s : String) := σ ⟨s, .msg⟩
abbrev col {a b : GFact FV PV E} (h : a = b) (i : Nat) := congrArg (fun f : GFact FV PV E => f.args[i]?) h
abbrev Registered (tr : Tr) (browser domain login : C) :=
  ∃ t, tr.actionOccursAt (row "Credentials" [browser, domain, login]) t
abbrev DomainRole (tr : Tr) (domain role : C) :=
  ∃ t, tr.actionOccursAt (row "ClaimDomainAF" [domain, role]) t

variable {tr : Tr}

/-- The login is freshly allocated when the browser and authorization server register it. -/
theorem endpoints {b d b' d' login : C} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (a : Registered tr b d login) (other : Registered tr b' d' login) : b = b' ∧ d = d' := by
  obtain ⟨t,a⟩ := a
  obtain ⟨u,other⟩ := other
  have whenEq := Theory.fresh_action_time valid (by decide +kernel) 2 2
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Credentials" 2) = true; decide +kernel)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Credentials" 2) = true; decide +kernel)
    (x := login) rfl rfl a other
  have same := Theory.sameTimeAction valid "Credentials" (by decide +kernel) rfl rfl (whenEq ▸ a) other
  exact ⟨Option.some.inj (col same 0), Option.some.inj (col same 1)⟩

theorem secrets {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "Secrets") {b d scheme login} (args : (p.inst E σ).args = [b,d,scheme,login]) :
    Registered tr b d login ∧ scheme = cls (lit "https") := by
  obtain ⟨ep,he,τ,u,_,before,facts⟩ := fire.origin p mem
  rw [name] at he
  change ep ∈ [(R[72],R[72].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (congrArg (fun f : GFact FV PV E => f.args) facts).trans args
  change [cls (pub τ "Browser"),cls (pub τ "Domain"),cls (lit "https"),cls (fr τ "login")] = _ at eq
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨⟨u,before.action R[72].actions[0] (List.getElem_mem ..)⟩,rfl⟩

theorem domainRole {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "ClaimDomain") {d role} (args : (p.inst E σ).args = [d,role]) :
    DomainRole tr d role := by
  obtain ⟨ep,he,τ,u,_,before,facts⟩ := fire.origin p mem
  rw [name] at he
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (congrArg (fun f : GFact FV PV E => f.args) facts).trans args
  have event := before.action R[20].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "ClaimDomainAF" ((R[20].conclusions[0]).inst E τ).args) u at event
  exact ⟨u,eq ▸ event⟩

theorem authorizationServer {b d k} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (registered : Registered tr b d k) : DomainRole tr d (cls (lit "AuthServer")) := by
  obtain ⟨t,seen⟩ := registered
  obtain ⟨ep,he,σ,fire,event⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[72],R[72].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have domain := Option.some.inj (col event 1)
  exact domain ▸ domainRole fire R[72].premises[0] (List.getElem_mem ..) rfl rfl

private theorem roleToken {d role : C} {t} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (seen : tr.actionOccursAt (row "ClaimDomainAF" [d,role]) t) :
    tr.actionOccursAt (row "OnlyOnce" [MsgE.applySym "pair" [cls (lit "ClaimDomain"),d]]) t := by
  obtain ⟨ep,he,σ,fire,event⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[20],R[20].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have domain : cls (pub σ "Domain") = d := Option.some.inj (col event 0)
  have token : cls (.app "pair" [lit "ClaimDomain", pub σ "Domain"]) =
      MsgE.applySym "pair" [cls (lit "ClaimDomain"),cls (pub σ "Domain")] := Msg.cls_app ..
  rw [← domain, ← token]
  exact fire.action R[20].actions[0] (List.getElem_mem ..)

/-- The domain claim is single-use, so its client and authorization-server roles are exclusive. -/
theorem uniqueRole (adm : T.IsAdmissibleTrace tr) (d : V) {r s : C}
    (a : DomainRole tr (cls d) r) (b : DomainRole tr (cls d) s) : r = s := by
  obtain ⟨t,a⟩ := a
  obtain ⟨u,b⟩ := b
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst, fun _ => 0⟩
  let token : Value T.sig := .app "pair" [.pub "ClaimDomain",⟨d.val,d.property⟩] (by rfl)
  have once := adm.2 OAuth.OnlyOnce.deep (List.getElem_mem (l := T.restrictions) (n := 15) (by decide))
    θ env.sorted token.term token.built
  have classEq : cls token.term = MsgE.applySym "pair" [cls (lit "ClaimDomain"),cls d] := Msg.cls_app ..
  have left := roleToken adm.1 a
  have right := roleToken adm.1 b
  rw [← classEq] at left right
  have sameTime : t = u := once t u ⟨left,right⟩
  have eq := Theory.sameTimeAction adm.1 "ClaimDomainAF" (by decide +kernel) rfl rfl (sameTime ▸ a) b
  exact Option.some.inj (col eq 1)

end OAuth.CredentialRegistration
