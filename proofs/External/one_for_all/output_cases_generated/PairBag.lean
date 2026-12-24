import External.one_for_all.output_cases_generated.Decision

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution BagObservation
open scoped Classical

inductive PairBag where
  | leaf (a b : M)
  | join (left right : PairBag)

def PairBag.term : PairBag → M
  | .leaf x y => pair x y
  | .join l r => union l.term r.term

def PairBag.rows : PairBag → List (M × M)
  | .leaf x y => [(x,y)]
  | .join l r => l.rows ++ r.rows

private theorem PairBag.zero (b : PairBag) (key : Q) (miss : ∀ p ∈ b.rows, cls (component p) ≠ key) :
    count E b.term key = 0 := by
  induction b with
  | leaf x y =>
    have ne := miss (x,y) (.head _)
    change cls (pair x y) ≠ key at ne
    simp [PairBag.term, count_pair,ne]
  | join l r ih jh =>
    simp only [PairBag.term,count_union]
    rw [ih (fun p h => miss p (List.mem_append_left _ h)), jh (fun p h => miss p (List.mem_append_right _ h))]

theorem PairBag.select (b : PairBag) {a n rest : M} (h : cls (union (pair a n) rest) = cls b.term) :
    ∃ p ∈ b.rows, cls a = cls p.1 ∧ cls n = cls p.2 := by
  apply Classical.byContradiction
  intro absent
  have zero := b.zero (cls (pair a n)) (by
    intro p hp same
    exact absent ⟨p,hp,pairParts same.symm⟩)
  have both := count_congr observationOK h (cls (pair a n))
  rw [count_union, count_pair, zero] at both
  simp at both

end testcases.Aggregate
