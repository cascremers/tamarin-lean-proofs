import External.tls13_draft21.Shared.Resumption.Post

namespace TLS13Draft21
open Tamarin.Semantics IndexedBudget

/-- Each role allocates its own nonce. A retry preserves the client's
allocation. Each server hello consumes the state holding a new server nonce. -/
def inputs (client : Bool) : Fields :=
  if client then [("F_State_C1",5)] else [("F_State_S1",6)]
def outputs (client : Bool) : Fields :=
  if client then [("F_State_C2a",5)] else [("F_State_S2a",6)]
def side (client : Bool) := if client then "client" else "server"
def emits (client : Bool) (r : Rule) (a : Fact TheoryTerm) :=
  let v := a.args[3]?.getD (.pub "")
  let nc := component v 0
  let ns := component v 1
  a.args[2]? == some (.pub (side client)) &&
    a.args[3]? == some (.app "pair" [nc,ns]) &&
    r.conclusions.any (fun f => field (outputs client) f == some (if client then nc else ns))

structure NonceCheck (T : Theory) : Prop where
  shape : ((model T).emitters "RNonces").all (fun ep =>
    emits true ep.1 ep.2 || emits false ep.1 ep.2) = true
  clean : (model T).protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true
  client : ((model T).protocolAndDeductionRules ++ [freshRule]).all
    (balancedOutputs (inputs true) (outputs true)) = true
  server : ((model T).protocolAndDeductionRules ++ [freshRule]).all
    (balancedOutputs (inputs false) (outputs false)) = true
  single : one T "RNonces" = true

variable {T : Theory} {ex : Execution FV PV sig.equations}
private theorem allocated (valid : ex.Valid sig (model T).protocolAndDeductionRules)
    (check : NonceCheck T) {t : Rat} {tid actor role nonces : M}
    (seen : ex.trace.actionOccursAt (row "RNonces" [cls tid,cls actor,cls role,cls nonces]) t) :
    ∃ (i : Nat) (hi : i < ex.seq.length) (client : Bool) (nc ns : M),
      t = ((i+1 : Nat) : Rat) ∧ cls role = cls (.pub (side client).toUTF8) ∧
      cls nonces = cls (pair nc ns) ∧
      ∃ f ∈ ex.seq[i].1.conclusions, field (outputs client) f = some (if client then cls nc else cls ns) := by
  obtain ⟨ep, he, σ, i, fired, time, eq⟩ := Execution.fired_of_action (T := model T) valid seen
  have someRole : ∃ c, emits c ep.1 ep.2 = true := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp check.shape ep he) with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨c,shape⟩ := someRole
  simp only [emits,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at shape
  obtain ⟨⟨label,packet⟩,f,hf,selected⟩ := shape
  let v := ep.2.args[3]?.getD (.pub "")
  refine ⟨i,fired.within,c,(component v 0).inst σ,(component v 1).inst σ,time,?_,?_,?_⟩
  · have h : (ep.2.inst sig.equations σ).args[2]? = some (cls role) := congrArg (fun f => f.args[2]?) eq
    simp only [Fact.inst,List.getElem?_map,label,Option.map_some,Option.some.injEq] at h
    exact h.symm
  · have h : (ep.2.inst sig.equations σ).args[3]? = some (cls nonces) := congrArg (fun f => f.args[3]?) eq
    simp only [Fact.inst,List.getElem?_map] at h
    rw [packet,Option.map_some,Option.some.injEq] at h
    exact h.symm
  · rw [fired.same]
    refine ⟨f.inst _ σ,List.mem_map_of_mem hf,?_⟩
    unfold field at selected ⊢
    cases hs : (outputs c).lookup f.name with
    | none => simp [hs] at selected
    | some j =>
      simp only [hs,Option.bind_some] at selected
      simp only [Fact.inst,hs,Option.bind_some,List.getElem?_map,selected,Option.map_some]
      cases c <;> rfl

theorem sameNonces (check : NonceCheck T) {tr : Trace FV PV sig.equations}
    (valid : IsTrace sig (model T).protocolAndDeductionRules tr)
    {i j : Rat} {tid tid2 actor actor2 role nonces : M}
    (first : tr.actionOccursAt (row "RNonces" [cls tid,cls actor,cls role,cls nonces]) i)
    (second : tr.actionOccursAt (row "RNonces" [cls tid2,cls actor2,cls role,cls nonces]) j) :
    cls tid = cls tid2 ∧ cls actor = cls actor2 := by
  obtain ⟨ex,hv,rfl⟩ := valid
  obtain ⟨k,hk,c,x,y,ti,role1,pack1,f,hf,ff⟩ := allocated hv check first
  obtain ⟨l,hl,d,x',y',tj,role2,pack2,g,hg,fg⟩ := allocated hv check second
  have eq : c = d := by
    have name := role1.symm.trans role2
    cases c <;> cases d <;> first | rfl | exact False.elim (different (by decide +kernel) name)
  subst d
  have parts := pairParts (pack1.symm.trans pack2)
  rw [← parts.1, ← parts.2] at fg
  have budget : ((model T).protocolAndDeductionRules ++ [freshRule]).all
      (balancedOutputs (inputs c) (outputs c)) = true := by
    cases c
    · exact check.server
    · exact check.client
  have same := uniqueOutput (T := model T) hv _ _ budget check.clean _ hk hl hf hg ff fg
  subst l
  have e := ti.trans tj.symm
  rw [← e] at second
  have agree := Theory.sameTimeAction (T := model T) ⟨ex,hv,rfl⟩ _ check.single rfl rfl first second
  exact ⟨Option.some.inj (congrArg (fun f => f.args[0]?) agree),
    Option.some.inj (congrArg (fun f => f.args[1]?) agree)⟩

#tamarin_check_axioms sameNonces
end TLS13Draft21
