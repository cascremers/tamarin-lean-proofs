import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiMarks

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Press (ex : X) (p k t : C) (bound : Rat) :=
  ∃ (u : Rat) (s : M), s.Built T.sig ∧ Occ ex "YubiPress" [p,cls s,k,t] u ∧ u < bound

def serverViews : List TermProjection :=
  ((T.rules.takeWhile (·.name != r17.name)).flatMap Rule.conclusions).filterMap fun p => do
    let a ← p.args.idxOf? (.var ⟨"k",.msg⟩)
    let b ← p.args.idxOf? (.var ⟨"tc",.msg⟩)
    return ⟨p.name,p.persistent,[.arg a,.arg b]⟩

theorem server_route : (T.protocolAndDeductionRules ++ [freshRule]).all
    (StateProvenance.check serverViews [(r3,r3.conclusions[0])]) = true := by decide +kernel

theorem server_input {ex : X} (valid : Valid ex) {i σ} (f : Fire ex i r17 σ) :
    ∃ j τ, j < i ∧ Fire ex j r3 τ ∧ key τ = key σ ∧ tc τ = tc σ := by
  obtain ⟨ep,found,τ,j,lt,step,data⟩ := StateProvenance.originIn (T := T) serverViews _
    server_route valid f r17.premises[0] (.head _) (k := [key σ,tc σ]) rfl
  obtain rfl := List.mem_singleton.mp found
  change some [key τ,tc τ] = some [key σ,tc σ] at data
  simp only [Option.some.injEq,List.cons.injEq,and_true] at data
  exact ⟨j,τ,lt,step,data⟩

namespace Target
variable {d : Target} {i j : Nat} {σ τ : S} {p : C} (valid : Valid d.ex)

include valid in
theorem public_id (f : Fire d.ex i r31 σ) : d.Clear (pid σ) := by
  have own := device_owner valid (p := pid σ) (k := key σ) f r31.premises[0] (.head _) rfl
  exact d.fresh (own.idFresh valid)

include valid in
theorem public_nonce (f : Fire d.ex i r48 σ) : d.Clear (q σ "nonce") := by
  obtain ⟨j,τ,_,g,e⟩ := prev valid f r48.premises[0] (.head _) r47 r47.conclusions[0] rfl
  obtain ⟨m,ρ,_,step,u⟩ := prev valid g r47.premises[0] (.head _) r46 r46.conclusions[0] rfl
  obtain ⟨n,υ,_,fresh,z⟩ := prev valid step r46.premises[0] (.head _) r45 r45.conclusions[0] rfl
  have same : q υ "nonce" = q σ "nonce" := Option.some.inj
    ((congrArg (·[3]?) z).trans ((congrArg (·[3]?) u).trans (congrArg (·[3]?) e)))
  rw [← same]
  exact d.fresh (independent valid fresh ⟨"nonce",.msg⟩ (.tail _ (.head _)) (by decide))

include valid in
theorem issued_packet {limit : Nat} (owner : Owner d.ex p d.k)
    (quiet : ¬ Press d.ex p d.k d.t (time limit)) (lt : i < limit) (f : Fire d.ex i r48 σ) :
    d.Clear (cls (packet σ)) := by
  have idOwner := device_owner valid (p := pid σ) (k := key σ) f r48.premises[0] (.head _) rfl
  apply d.make_pair (d.fresh (idOwner.idFresh valid))
  apply d.make_pair (public_nonce valid f)
  apply d.covered (idOwner.registered valid)
  rintro ⟨hk,x,y,z,eq,ht⟩
  have same : key σ = d.k := hk
  have counter : tc σ = d.t := ((parts (parts eq).2).1).trans ht
  rw [same] at idOwner
  have hp := idOwner.unique valid owner
  obtain ⟨j,τ,ji,g,e⟩ := prev valid f r48.premises[0] (.head _) r47 r47.conclusions[0] rfl
  have pp : pid τ = pid σ := Option.some.inj (congrArg (·[1]?) e)
  have kk : key τ = key σ := Option.some.inj (congrArg (·[2]?) e)
  have tt : tc τ = tc σ := Option.some.inj (congrArg (·[6]?) e)
  apply quiet
  refine ⟨time j,v τ "secretid",g.sorted ⟨"secretid",.msg⟩,?_,earlier (Nat.lt_trans ji lt)⟩
  rw [← pp.trans hp,← kk.trans same,← tt.trans counter]
  exact (g.firingAt valid).action r47.actions[eventPos] (List.getElem_mem ..)

end Target

end Yubikey.Counter
