import External.wireguard_autotam.wg_auto_source.AEAD
import External.wireguard_autotam.wg_auto_source.HandshakeKeys
import External.wireguard_autotam.wg_auto_source.NetworkKnowledge
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace Wireguard.TagOrigin
open Tamarin.Semantics GroundExecution StaticDH ConstructorOccurrence
open AEAD (matchFields tag macSound)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def args : TheoryTerm → List TheoryTerm
  | .app _ xs => xs
  | _ => []

abbrev sites := obligations AEAD.mac NetworkFields.cols rules

def params : Site → List TheoryTerm
  | .application [a,b,_,d] => [a,b,d]
  | _ => []

theorem checked {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (a : Fact TheoryTerm) (mem : a ∈ r.actions)
    (x y : TheoryTerm) (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  have seen := (fire.firingAt valid).action a mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted x hx)
    _ (T.built_term (by intro h; contradiction) fire.sorted y hy) _ seen)

private theorem triple {a b c d e f : StaticDH.Q} (h : a = d ∧ b = e ∧ c = f) : [a,b,c] = [d,e,f] := by
  rw [h.1,h.2.1,h.2.2]

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (input : TheoryTerm) (visible : input ∈ Exposure.select NetworkFields.cols p) (z : Var)
    (portion : .variable z ∈ (encode AEAD.mac input).fields) {k n c d : M}
    (checkedTag : cls (.app "aead_validate" [k,n,c,d,σ z]) = cls (.app "true" []))
    (hidden : Marked ex k) :
    ∃ ep ∈ [sites[0],sites[1],sites[2],sites[3]], ∃ τ j, j < i ∧ Execution.Fired T ex j ep.1 τ ∧
      (params ep.2).map (fun a => cls (a.inst τ)) = [cls k,cls n,cls d] := by
  classical
  let g := matchFields (cls k) (cls n) (cls d)
  have matched := AEAD.validated g checkedTag (by simp [g,matchFields])
  have ok := macSound (tag g)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier AEAD.mac (tag g) ok NetworkFields.cols valid fire p hp (by
    intro clean
    have mem := List.mem_map_of_mem (f := fun t : TheoryTerm => cls (t.inst σ)) visible
    rw [← Exposure.select_inst] at mem
    have good := (encode AEAD.mac input).clear_fields _ ((sound AEAD.mac _ σ input).trans (clean _ mem)) _ portion
    exact Bool.noConfusion (matched.symm.trans (congrFun good [])))
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals have h := AEAD.matched hit
  · refine ⟨sites[0],by simp,τ,j,lt,made,?_⟩
    exact triple h
  · refine ⟨sites[1],by simp,τ,j,lt,made,?_⟩
    exact triple h
  · refine ⟨sites[2],by simp,τ,j,lt,made,?_⟩
    exact triple h
  · refine ⟨sites[3],by simp,τ,j,lt,made,?_⟩
    exact triple h
  have known := NetworkFields.premise valid made rules[30].premises[0] (List.getElem_mem ..)
  have pub := known _ (List.mem_singleton_self _)
  have key : cls (v τ "x1") = cls k := h.1
  change DHObservation.Public (view ex (cls (v τ "x1"))) at pub
  rw [key] at pub
  exact Bool.noConfusion (hidden.symm.trans (pub []).2)

end Wireguard.TagOrigin
