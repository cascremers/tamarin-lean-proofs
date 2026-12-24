import Distribution.examples.features.noise.Shared.NoiseIKKeyRegistration
import TamarinDyLean.ProtocolProofs.TracePrefix

namespace secrecy_2_IK.Security
open Tamarin.Semantics
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev SeenBefore (ex : Exe) (name : String) (key : C) (t : Rat) :=
  ∃ u, ex.trace.actionOccursAt (row name [key]) u ∧ u < t

theorem inPrefix {ex i r σ n} (f : Fire ex i r σ) (lt : i < n) : Fire (ex.take n) i r σ := by
  refine ⟨f.sorted,?_,?_⟩
  · have := f.within
    simp only [Execution.take,List.length_take]
    omega
  · simpa only [Execution.take,List.getElem_take] using f.same

theorem fromPrefix {ex i r σ n} (f : Fire (ex.take n) i r σ) : Fire ex i r σ := by
  have within := f.within
  simp only [Execution.take,List.length_take] at within
  exact ⟨f.sorted,by omega,by simpa only [Execution.take,List.getElem_take] using f.same⟩

theorem observedPrefix {ex n name x u} (valid : Valid ex)
    (event : (ex.take n).trace.actionOccursAt (row name [x]) u) :
    ∃ j, j < n ∧ u = tick j ∧ ex.trace.actionOccursAt (row name [x]) u := by
  obtain ⟨ep,found,τ,j,f,rfl,eq⟩ := Execution.fired_of_action (T := T) (ex.valid_take valid n) event
  have below := f.within
  simp only [Execution.take,List.length_take] at below
  obtain ⟨r,_,member⟩ := List.mem_flatMap.mp found
  obtain ⟨a,ma,mk⟩ := List.mem_map.mp member
  obtain rfl := mk
  refine ⟨j,by omega,rfl,eq ▸ ?_⟩
  exact ((fromPrefix f).firingAt valid).action a (List.mem_filter.mp ma).1

private theorem firstIndex {p : Nat → Prop} (exists_ : ∃ i, p i) : ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  obtain ⟨i,hi⟩ := exists_
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ j, j < i ∧ p j
    · obtain ⟨j,lt,h⟩ := earlier
      exact ih j lt h
    · exact ⟨i,hi,fun j lt h => earlier ⟨j,lt,h⟩⟩

private theorem registeredBefore {ex n x d} (valid : Valid ex)
    (ev : ex.trace.actionOccursAt (row (disclosure d) [x]) (tick n)) :
    Seen (ex.take n) (honesty d) x := by
  obtain ⟨ep,found,σ,j,f,time,eq⟩ := Execution.fired_of_action (T := T) valid ev
  have same : n+1 = j+1 := by exact_mod_cast time
  have ij : j = n := by omega
  subst j
  have preValid := ex.valid_take valid n
  cases d
  · change ep ∈ [(R[16],R[16].actions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨ep,found,τ,k,lt,g,prem⟩ := f.origin valid R[16].premises[0] (.head _)
    change ep ∈ [(R[15],R[15].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    have shareEq : cls (share (F τ "key")) = x :=
      (Option.some.inj (col prem 1)).trans (Option.some.inj (col eq 0))
    exact ⟨tick k,shareEq ▸ ((inPrefix g lt).firingAt preValid).action R[15].actions[0] (.head _)⟩
  · change ep ∈ [(R[18],R[18].actions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨ep,found,τ,k,lt,g,prem⟩ := f.origin valid R[18].premises[0] (.head _)
    change ep ∈ [(R[17],R[17].conclusions[2])] at found
    obtain rfl := List.mem_singleton.mp found
    have field : cls (F τ "e") = cls (F σ "e") := Option.some.inj (col prem 0)
    have shareEq : cls (share (F τ "e")) = x :=
      (shareClass _).trans ((congrArg publicShare field).trans ((shareClass _).symm.trans (Option.some.inj (col eq 0))))
    exact ⟨tick k,shareEq ▸ ((inPrefix g lt).firingAt preValid).action R[17].actions[0] (.head _)⟩

/-- Cut immediately before the first disclosure. The registration that enabled
it is already present, and every preceding handshake step is retained. -/
theorem beforeDisclosure {ex i r σ d x} (valid : Valid ex) (f : Fire ex i r σ)
    (separate : (r.actions.map (·.name)).contains (disclosure d) = false)
    (before : ¬ SeenBefore ex (disclosure d) x (tick i)) (leak : Seen ex (disclosure d) x) :
    ∃ n, i < n ∧ Protected (ex.take n) d x := by
  obtain ⟨t,ev⟩ := leak
  obtain ⟨_,_,_,j,_,rfl,_⟩ := Execution.fired_of_action (T := T) valid ev
  let present := fun j => ex.trace.actionOccursAt (row (disclosure d) [x]) (tick j)
  obtain ⟨n,first,earliest⟩ := firstIndex (p := present) ⟨j,ev⟩
  have after : i ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    exact before ⟨tick n,first,by exact_mod_cast (show n+1 < i+1 by omega)⟩
  have diff : i ≠ n := by
    rintro rfl
    obtain ⟨k,time,_,inTrace⟩ := first
    have same : k = i+1 := by exact_mod_cast time.symm
    subst k
    have act := (traceOf_at ex.seq (Nat.zero_lt_succ i) (Nat.succ_le_of_lt f.within) _).mp inTrace
    have mem : disclosure d ∈ r.actions.map (·.name) := by
      simp only [Nat.succ_sub_one] at act
      rw [f.same] at act
      simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using List.mem_map_of_mem (f := Fact.name) act
    exact Bool.noConfusion (separate.symm.trans (List.contains_iff_mem.mpr mem))
  refine ⟨n,by omega,registeredBefore valid first,?_⟩
  rintro ⟨time,ev⟩
  obtain ⟨k,lt,rfl,lifted⟩ := observedPrefix valid ev
  exact earliest k lt lifted

end secrecy_2_IK.Security
