import Distribution.examples.experiments.DJB.DjbFlow

namespace DJB.Protection
open Tamarin.Semantics DHObservation LinearStages
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
abbrev Origin (ex : Exe) (tag : String) (x : C) :=
  ∃ (i : Nat) (hi : i < ex.seq.length), row "Fr" [x] ∈ ex.seq[i].1.premises ∧ (ex.seq[i].1.conclusions.head?.map Fact.name) = some tag

variable {ex : Exe} {σ τ : GS} {i j : Nat}
theorem distinct {a b x y} (ok : Valid ex) (ax : Origin ex a x) (by' : Origin ex b y) (ne : a ≠ b) : x ≠ y := by
  rintro rfl
  obtain ⟨i,hi,ai,ea⟩ := ax
  obtain ⟨j,hj,bj,eb⟩ := by'
  obtain rfl := ex.fresh_consumers_unique ok (fun r hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) x hi hj ai bj
  exact ne (Option.some.inj (ea.symm.trans eb))

theorem origin {r x tag} (fire : Fire ex i r σ) (fr : row "Fr" [x] ∈ (r.inst E σ).premises)
    (which : (r.inst E σ).conclusions.head?.map Fact.name = some tag) : Origin ex tag x :=
  ⟨i,fire.within,fire.same ▸ fr,fire.same ▸ which⟩

abbrev Registered (ex : Exe) (who key : C) := ∃ i σ, Fire ex i R[0] σ ∧ Q (P σ "A") = who ∧ Q (F σ "ltk") = key
theorem registration (f : Fire ex i R[0] σ) : Origin ex "Ltk" (Q (F σ "ltk")) := origin f (.head _) rfl
theorem owner {a b x} (ok : Valid ex) (left : Registered ex a x) (right : Registered ex b x) : a = b := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := left
  obtain ⟨j,τ,g,rfl,h⟩ := right
  exact congrArg (fun r : GroundRuleInstance FV PV E => field 0 (r.conclusions.getD 0 (row "" [])))
    (f.sameAllocation g ok clean h.symm (.head _) (.head _))

theorem initOrigin (ok : Valid ex) (f : Fire ex i R[2] σ) :
    Origin ex "Init_1" (Q (F σ "ekI")) ∧ Registered ex (Q (P σ "I")) (Q (F σ "ltkI")) ∧
    ∃ j τ, Fire ex j R[0] τ ∧ Q (P τ "A") = Q (P σ "R") ∧ Q (share (F τ "ltk")) = Q (V σ "pkR") := by
  obtain ⟨ep,found,δ,_,_,start,eq⟩ := f.origin ok R[2].premises[0] (.head _)
  change ep ∈ [(R[1],R[1].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨a,ma,α,j,_,fa,ea⟩ := start.origin ok R[1].premises[1] (.tail _ (.head _))
  obtain ⟨b,mb,β,k,_,fb,eb⟩ := start.origin ok R[1].premises[2] (.tail _ (.tail _ (.head _)))
  change a ∈ [(R[0],R[0].conclusions[0])] at ma
  change b ∈ [(R[0],R[0].conclusions[1])] at mb
  obtain rfl := List.mem_singleton.mp ma
  obtain rfl := List.mem_singleton.mp mb
  have e : Q (F δ "ekI") = Q (F σ "ekI") := congrArg (field 3) eq
  refine ⟨e ▸ (origin start (.head _) rfl : Origin ex "Init_1" (Q (F δ "ekI"))),
    ⟨j,α,fa,?_,?_⟩,k,β,fb,?_,?_⟩
  · exact (congrArg (field 0) ea).trans (congrArg (field 0) eq)
  · exact (congrArg (field 1) ea).trans (congrArg (field 2) eq)
  · exact (congrArg (field 0) eb).trans (congrArg (field 1) eq)
  · exact (congrArg (field 1) eb).trans (congrArg (field 4) eq)

theorem respOrigin (ok : Valid ex) (f : Fire ex i R[4] σ) :
    Origin ex "Resp_1" (Q (F σ "ekR")) ∧ Registered ex (Q (P σ "R")) (Q (F σ "ltkR")) ∧
    ∃ j τ, Fire ex j R[0] τ ∧ Q (P τ "A") = Q (P σ "I") ∧ Q (share (F τ "ltk")) = Q (V σ "pkI") := by
  obtain ⟨ep,found,δ,_,_,start,eq⟩ := f.origin ok R[4].premises[0] (.head _)
  change ep ∈ [(R[3],R[3].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨a,ma,α,j,_,fa,ea⟩ := start.origin ok R[3].premises[0] (.head _)
  obtain ⟨b,mb,β,k,_,fb,eb⟩ := start.origin ok R[3].premises[3] (.tail _ (.tail _ (.tail _ (.head _))))
  change a ∈ [(R[0],R[0].conclusions[0])] at ma
  change b ∈ [(R[0],R[0].conclusions[1])] at mb
  obtain rfl := List.mem_singleton.mp ma
  obtain rfl := List.mem_singleton.mp mb
  have e : Q (F δ "ekR") = Q (F σ "ekR") := congrArg (field 3) eq
  refine ⟨e ▸ (origin start (.tail _ (.head _)) rfl : Origin ex "Resp_1" (Q (F δ "ekR"))),
    ⟨j,α,fa,?_,?_⟩,k,β,fb,?_,?_⟩
  · exact (congrArg (field 0) ea).trans (congrArg (field 1) eq)
  · exact (congrArg (field 1) ea).trans (congrArg (field 2) eq)
  · exact (congrArg (field 0) eb).trans (congrArg (field 0) eq)
  · exact (congrArg (field 1) eb).trans (congrArg (field 5) eq)

theorem initUnique (ok : Valid ex) (f : Fire ex i R[2] σ) (g : Fire ex j R[2] τ)
    (same : Q (F σ "ekI") = Q (F τ "ekI")) : i = j := by
  have single : Single ex "Init_1" (fun args => args[3]? = some (Q (F τ "ekI"))) := by
    apply transfer (T := deep) ok (fresh ok clean (Q (F τ "ekI")))
    intro ep found u δ _ key
    change ep ∈ [(R[1],R[1].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨by decide,R[1].premises[0],.head _,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj key)⟩
  exact unique single f g (.head _) (.head _) rfl rfl rfl rfl (congrArg some same) rfl

theorem cookieDiff (ok : Valid ex) (f : Fire ex i R[3] σ) (g : Fire ex j R[3] τ) :
    Q (F σ "cookie") ≠ Q (F τ "ekR") :=
  f.separateSlots g ok clean (.var ⟨"ekR",.fresh⟩) (.var ⟨"cookie",.fresh⟩) 1 rfl
    (.inl (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))

end
end DJB.Protection
