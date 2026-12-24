import External.saml_sso.Shared.Envelope

namespace SAML_signed_norelaystate_weakid.TLS
open Tamarin.Semantics GroundExecution Envelope
variable {tr : Trace FV PV E}

def Start (c s id : Q) : Prop := ∃ t, tr.actionOccursAt (row "Client_Starts_TLS" [c,s,id]) t
def Comp (a : Q) : Prop := ∃ t, tr.actionOccursAt (row "Compromise_Agent" [a]) t

/-- Project constructor arguments in the signing algebra's normal form. -/
def sub : List Nat → Message → Option Message
  | [], t => some t
  | i :: path, .app _ xs => xs[i]?.bind (sub path)
  | _ :: _, _ => none

theorem subEq {a b x y : Message} (same : cls a = cls b) (path : List Nat)
    (left : sub path (signingAlgebra.eval a) = some (signingAlgebra.eval x))
    (right : sub path (signingAlgebra.eval b) = some (signingAlgebra.eval y)) : cls x = cls y := by
  apply class_eq
  exact Option.some.inj (left.symm.trans ((congrArg (sub path) (congrArg (signingAlgebra.onClass respects) same)).trans right))

theorem compromised {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name = "Agent_Compromised") {a : Q} (field : (p.inst E σ).args = [a]) : Comp (tr := tr) a := by
  obtain ⟨ep,he,τ,u,_,earlier,same⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[1],R[1].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := List.cons.inj ((congrArg (fun f : GFact FV PV E => f.args) same).trans field)
  have seen := earlier.action R[1].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Compromise_Agent" [cls (τ ⟨"Agent",.pub⟩)]) u at seen
  exact ⟨u,eq.1 ▸ seen⟩

theorem client {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name = "New_Client_TLS_Session") {c s id : Q}
    (fields : (p.inst E σ).args = [c,s,id]) : Start (tr := tr) c s id := by
  obtain ⟨ep,he,τ,u,_,earlier,same⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[12],R[12].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (congrArg (fun f : GFact FV PV E => f.args) same).trans fields
  have seen := earlier.action R[12].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Client_Starts_TLS" ((R[12].conclusions[0]).inst E τ).args) u at seen
  rw [eq] at seen
  exact ⟨u,seen⟩

theorem server {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name = "New_Server_TLS_Session") {s id : Q}
    (fields : (p.inst E σ).args = [s,id]) : ∃ c, Start (tr := tr) c s id := by
  obtain ⟨ep,he,τ,u,_,earlier,same⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[12],R[12].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := (congrArg (fun f : GFact FV PV E => f.args) same).trans fields
  have seen := earlier.action R[12].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Client_Starts_TLS" (cls (τ ⟨"Client",.pub⟩) :: ((R[12].conclusions[1]).inst E τ).args)) u at seen
  rw [eq] at seen
  exact ⟨_,u,seen⟩

theorem endpoints (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {c s c' s' id : Q}
    (a : Start (tr := tr) c s id) (b : Start (tr := tr) c' s' id) : c = c' ∧ s = s' := by
  obtain ⟨u,one⟩ := a
  obtain ⟨v,two⟩ := b
  have whenEq := Theory.fresh_action_time valid (by decide +kernel) 2 2
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Client_Starts_TLS" 2) = true; decide +kernel)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Client_Starts_TLS" 2) = true; decide +kernel)
    rfl rfl one two
  subst v
  have same := Theory.sameTimeAction valid "Client_Starts_TLS" (by decide +kernel) rfl rfl one two
  have eq := List.cons.inj (congrArg (fun f : GFact FV PV E => f.args) same)
  exact ⟨eq.1,(List.cons.inj eq.2).1⟩

theorem oneHonest (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {c s id : Value T.sig}
    (start : Start (tr := tr) (cls c.term) (cls s.term) (cls id.term))
    (cc : Comp (tr := tr) (cls c.term)) (cs : Comp (tr := tr) (cls s.term)) : False := by
  obtain ⟨u,h⟩ := start
  obtain ⟨v,corrC⟩ := cc
  obtain ⟨w,corrS⟩ := cs
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 SAML_signed_norelaystate_weakid_ClientSP.No_Corrupt_to_Corrupt_TLS.deep
    (List.getElem_mem (l := SamlClientSP.commonTheory.restrictions) (n := 1) (by decide))
  exact law θ b.sorted c.term c.built s.term s.built id.term id.built u v w ⟨⟨h,corrC⟩,corrS⟩

end SAML_signed_norelaystate_weakid.TLS
