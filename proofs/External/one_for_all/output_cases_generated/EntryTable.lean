import External.one_for_all.output_cases_generated.Singleton

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution BagObservation
open scoped Classical

structure Entry where
  si : V
  msg : V
  key : V
  nr : V
  sigRest : V
  msgRest : V

inductive Side | sig | msg

def Side.parts : Side → Entry → M × M
  | .sig, e => (e.si.term,e.nr.term)
  | .msg, e => (e.msg.term,pair (pk e.key.term) e.nr.term)

def Side.path : Side → List Nat
  | .sig => [1]
  | .msg => [1,1]

def table (s : Side) (es : List Entry) : M := pack ((es.map s.parts).map component)

theorem sideMember (s : Side) {es : List Entry} (nonempty : es ≠ []) {a b rest : M}
    (h : cls (union (pair a b) rest) = cls (table s es)) :
    ∃ e ∈ es, cls a = cls (s.parts e).1 ∧ cls b = cls (s.parts e).2 := by
  obtain ⟨p,hp,equal⟩ := selected_pair (ps := es.map s.parts) (by simpa) h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact ⟨e,he,equal⟩

private theorem fieldRight (x y : M) (path : List Nat) :
    field ((model FV PV E).eval (pair x y)) (1::path) = field ((model FV PV E).eval y) path := by
  have shape : ((model FV PV E).eval (pair x y)).2 = .node "pair" [(model FV PV E).eval x,(model FV PV E).eval y] := rfl
  simp [field, shape]

theorem singleNumber (s : Side) (e : Entry) (key : Q) :
    countAt E s.path (component (s.parts e)) key = if cls e.nr.term = key then 1 else 0 := by
  cases s
  · change countAt E [1] (pair _ _) key = _
    rw [countAt_pair]; simp [field,actual,Side.parts]
  · change countAt E [1,1] (pair _ (pair _ _)) key = _
    rw [countAt_pair,fieldRight]; simp [field,actual,Side.parts]

theorem tableNumbers (s : Side) (es : List Entry) (ne : es ≠ []) (key : Q) :
    countAt E s.path (table s es) key = (es.map fun e => cls e.nr.term).count key := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    cases es with
    | nil =>
      change countAt E s.path (component (s.parts e)) key = _
      rw [singleNumber]
      simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, Nat.zero_add, beq_iff_eq]
    | cons f fs =>
      change countAt E s.path (union (component (s.parts e)) (table s (f::fs))) key = _
      rw [countAt_union, singleNumber, ih (by simp)]
      simp only [List.map_cons, List.count_cons, beq_iff_eq]
      omega

def numberImage (e : Entry) := (EquationModel.pairing FV PV).eval e.nr.term

theorem classNumbersNodup {es : List Entry} (disjoint : (es.map numberImage).Nodup) :
    (es.map fun e => cls e.nr.term).Nodup := by
  change (es.map _).Pairwise _ at disjoint ⊢
  apply List.pairwise_map.mpr
  apply (List.pairwise_map.mp disjoint).imp
  intro a b apart same
  exact apart (congrArg ((EquationModel.pairing FV PV).onClass aggregateRespects) same)

theorem entryDetermined {es : List Entry} (disjoint : (es.map numberImage).Nodup) {e f : Entry}
    (he : e ∈ es) (hf : f ∈ es) (same : cls e.nr.term = cls f.nr.term) : e = f := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hf
  have nodup := classNumbersNodup disjoint
  have mid : (es.map fun e => cls e.nr.term)[i]'(by simpa using hi) = (es.map fun e => cls e.nr.term)[j]'(by simpa using hj) := by
    simpa only [List.getElem_map] using same
  have eq : i = j := nodup.getElem_inj.mp mid
  subst j
  rfl

theorem tableBound (s : Side) {es : List Entry} (ne : es ≠ []) (disjoint : (es.map numberImage).Nodup)
    (key : Q) : countAt E s.path (table s es) key ≤ 1 := by
  rw [tableNumbers s es ne, (classNumbersNodup disjoint).count]
  split <;> decide

theorem tableIsSum (s : Side) {es : List Entry} (large : 2 ≤ es.length) : ∃ a b, table s es = union a b := by
  cases es with
  | nil => simp at large
  | cons x xs =>
    cases xs with
    | nil => simp at large
    | cons y ys => exact ⟨_,_,rfl⟩

end testcases.Aggregate
