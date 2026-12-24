import External.Shared.ProSeAKA.TrafficPolicy

namespace CorpusLarge.Prose.CompletionSignals
open Tamarin.Semantics Derivation
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def possible : TheoryTerm → Bool | .app "pair" [_,_] => false | _ => true
def candidates (m : Variant) := (m.theory.producers "SndS").filter fun ep => ep.2.args[3]?.any possible

private theorem recognizes (m : Variant) (p : TheoryTerm) (σ : GSubst FV PV)
    (eq : m.cls (p.inst σ) = m.cls (lit "ProSe_access_success")) : possible p = true := by
  unfold possible
  split
  · rename_i x y
    cases m
    · exact (TamarinDyLean.public_ne_free_app CP_5G_Prose_authentication_protocol.Path.sessionSig (by decide)
        _ (f := "pair") (by decide) [x.inst σ,y.inst σ] (by decide : Variant.cp.theory.sig.hasSym "pair" 2 = true) eq.symm).elim
    · exact (TamarinDyLean.public_ne_free_app UP_5G_Prose_authentication_protocol.Path.sessionSig (by decide)
        _ (f := "pair") (by decide) [x.inst σ,y.inst σ] (by decide : Variant.up.theory.sig.hasSym "pair" 2 = true) eq.symm).elim
  · rfl

theorem sender {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    (clean : NoChannelLeak m ex) {i r σ} (fire : Execution.Fired m.theory ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "RcvS")
    (payload : (p.inst m.equations σ).args[3]? = some (m.cls (lit "ProSe_access_success"))) :
    ∃ ep ∈ candidates m, ∃ τ j, j < i ∧ Execution.Fired m.theory ex j ep.1 τ ∧
      (ep.2.inst m.equations τ).args = (p.inst m.equations σ).args := by
  let R := Variant.cp.theory.rules
  obtain ⟨dep,hd,ρ,k,hk,delivered,ed⟩ := fire.origin valid p mem
  rw [name] at hd
  have sources : m.theory.producers "RcvS" = [(R[1],R[1].conclusions[0])] := by cases m <;> rfl
  rw [sources] at hd
  obtain rfl := List.mem_singleton.mp hd
  have middle := delivered.origin valid (R[1].premises[0]) (by cases m <;> decide +kernel)
  obtain ⟨mid,hm,π,l,hl,carried,em⟩ := middle
  have routes : m.theory.producers (R[1].premises[0]).name = [(R[0],R[0].conclusions[0]),(R[2],R[2].conclusions[0])] := by cases m <;> rfl
  rw [routes] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · obtain ⟨ep,he,τ,j,hj,sent,es⟩ := carried.origin valid (R[0].premises[0]) (by cases m <;> decide +kernel)
    have name0 : (R[0].premises[0]).name = "SndS" := by cases m <;> rfl
    rw [name0] at he
    have a₀ := congrArg (fun f : GFact FV PV m.equations => f.args) es
    have a₁ := congrArg (fun f : GFact FV PV m.equations => f.args) em
    have a₂ := congrArg (fun f : GFact FV PV m.equations => f.args) ed
    have same := a₀.trans (a₁.trans a₂)
    have value := (col same 3).trans payload
    change (ep.2.args.map _)[3]? = _ at value
    rw [List.getElem?_map] at value
    obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp value
    refine ⟨ep,List.mem_filter.mpr ⟨he,?_⟩,τ,j,by omega,sent,same⟩
    simp only [hx,Option.any_some]
    exact recognizes m x τ eq
  · cases m <;> exact (clean ⟨π ⟨"A",.msg⟩,carried.sorted ⟨"A",.msg⟩,_,(carried.firingAt valid).action _ (List.getElem_mem (n := 0) (by decide +kernel))⟩).elim

end CorpusLarge.Prose.CompletionSignals
