import External.oauth_wim.OAuth_proof.CredentialRegistration
import External.oauth_wim.OAuth_proof.aux_unique_requests

namespace OAuth.RequestIdentity
open Tamarin.Semantics GroundExecution CausalPredecessor Redirect CredentialRegistration

abbrev view (name : String) (indices : List Nat) (persistent := false) : TermProjection :=
  ⟨name, persistent, indices.map KeyExpr.arg⟩

/-- Request and cache records preserve all four coordinates. Responses preserve
the endpoints and nonce. The HTTP response generator can change the scheme. -/
def views (scheme : Bool) : List TermProjection :=
  let fields := fun (b d s n : Nat) => [b,d] ++ (if scheme then [s] else []) ++ [n]
  [view "Request" (fields 0 1 2 3) true, view "BrowserData" (fields 0 1 2 5),
   view "Server_In" (fields 0 1 2 3)] ++
  (if scheme then [] else [view "Browser_In" (fields 1 0 2 3), view "Response" (fields 1 0 2 3) true,
    view "Server_Out" (fields 1 0 2 3), view "Send_Reply" (fields 1 0 2 3)])

private def starts := [(R[44], R[44].conclusions[0]), (R[44], R[44].conclusions[1])]

abbrev Sent (tr : Tr) (browser domain scheme nonce : C) :=
  ∃ chain t, tr.actionOccursAt (row "SentRequest" [browser,domain,scheme,chain,nonce]) t

noncomputable abbrev key (scheme : Bool) := StateProvenance.key (KeyExpr.classAlgebra FV PV E) (views scheme)

theorem origin {tr : Tr} {t r σ} (fire : FiringAt T tr t r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (scheme : Bool) {xs : List C}
    (fields : key scheme (p.inst E σ) = some xs) :
    ∃ b d s n, Sent tr b d s n ∧ xs = [b,d] ++ (if scheme then [s] else []) ++ [n] := by
  obtain ⟨ep,he,τ,u,_,before,data⟩ := StateProvenance.origin (views scheme) starts
    (by cases scheme <;> decide +kernel) fire p mem fields
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    refine ⟨cls (pub τ "Browser"),cls (pub τ "Domain"),cls (pub τ "Scheme"),cls (fr τ "nonce"),
      ⟨_,u,before.action R[44].actions[9] (List.getElem_mem ..)⟩,?_⟩
    cases scheme <;> exact (Option.some.inj data).symm

theorem sent {tr : Tr} {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) {b d s n} (fields : key true (p.inst E σ) = some [b,d,s,n]) :
    Sent tr b d s n := by
  obtain ⟨b',d',s',n',event,eq⟩ := origin fire p mem true fields
  change [b,d,s,n] = [b',d',s',n'] at eq
  simp only [List.cons.injEq,and_true] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact event

theorem endpoints {tr : Tr} {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) {b d n} (fields : key false (p.inst E σ) = some [b,d,n]) :
    ∃ s, Sent tr b d s n := by
  obtain ⟨b',d',s',n',event,eq⟩ := origin fire p mem false fields
  change [b,d,n] = [b',d',n'] at eq
  simp only [List.cons.injEq,and_true] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨s',event⟩

private theorem nonceAt {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b d s c n t} (seen : tr.actionOccursAt (row "SentRequest" [b,d,s,c,n]) t) :
    tr.actionOccursAt (row "Send_Request_Nonce" [n]) t := by
  obtain ⟨ep,he,σ,fire,event⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[44],R[44].actions[9])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq : cls (fr σ "nonce") = n := Option.some.inj (col event 4)
  exact eq ▸ fire.action R[44].actions[0] (List.getElem_mem ..)

/-- A response nonce identifies the original browser, domain and request scheme. -/
theorem same {tr : Tr} (adm : T.IsAdmissibleTrace tr) {b d s b' d' s'} (n : V)
    (one : Sent tr b d s (cls n)) (two : Sent tr b' d' s' (cls n)) : b = b' ∧ d = d' ∧ s = s' := by
  obtain ⟨c,t,a⟩ := one
  obtain ⟨c',u,h⟩ := two
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst, fun _ => 0⟩
  have lt : t = u := OAuth.aux_unique_requests.proof tr adm θ env.sorted n n.property t u
    ⟨nonceAt adm.1 a,nonceAt adm.1 h⟩
  have eq := Theory.sameTimeAction adm.1 "SentRequest" (by decide +kernel) rfl rfl (lt ▸ a) h
  exact ⟨Option.some.inj (col eq 0),Option.some.inj (col eq 1),Option.some.inj (col eq 2)⟩

end OAuth.RequestIdentity
