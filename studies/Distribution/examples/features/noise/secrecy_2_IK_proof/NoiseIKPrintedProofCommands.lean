import Distribution.Shared.SharedProofCommands

namespace NoiseIKPrintedProofCommands
open Lean Elab Command

/-- The suffix of the invariant obligations has one conclusion per public
function. Check that selecting these rows in source order covers the whole list. -/
def sourceOrder (size : Nat) : List Nat :=
  let first := size - 13
  List.range first ++ [7,0,1,2,3,4,5,8,9,10,6,12,11].map (· + first)

theorem subsetOfOrder {α} (xs : List α)
    (checked : (List.range xs.length).all ((sourceOrder xs.length).contains ·) = true) :
    xs ⊆ (sourceOrder xs.length).filterMap (fun i => xs[i]?) := by
  intro x mem
  obtain ⟨i,bound,eq⟩ := List.getElem_of_mem mem
  exact List.mem_filterMap.mpr ⟨i,List.contains_iff_mem.mp (List.all_eq_true.mp checked i (List.mem_range.mpr bound)),
    (List.getElem?_eq_getElem bound).trans (congrArg some eq)⟩

/-- The pretty-printer sorts the public functions. Refer to the corresponding
deduction rules in that order when rechecking the source proof. -/
private def deductionOrder : List (Nat × Nat) :=
  [(36,43),(37,36),(38,37),(39,38),(40,39),(41,40),(42,41),
   (43,44),(44,45),(45,46),(46,42),(47,48),(48,47)]

def check (file source : String) : CommandElabM Unit := do
  let mut body := source
  for (old,new) in deductionOrder do
    body := body.replace ("R[" ++ toString old ++ "]") ("printedRule[" ++ toString new ++ "]")
  body := body.replace "printedRule[" "R["
  -- The printed theory lists both pair projections explicitly as well.
  body := body.replace "E[9],E[10]] at he" "E[9],E[10],E[11],E[12]] at he"
  body := body.replace ("rcases he with " ++ String.intercalate " | " (List.replicate 11 "rfl"))
    ("rcases he with " ++ String.intercalate " | " (List.replicate 13 "rfl"))
  -- Reordering the deduction rules also reorders the enumerated invariant
  -- obligations. Kernel-check membership in the source proof's case list.
  if body.contains "change (r,p) ∈ [" && body.contains "T.namedOutputs publicRows" then
    body := body.replace "change (r,p) ∈ [" "replace main := (show T.namedOutputs publicRows ⊆ ["
    body := body.replace "] at main\n  simp" "] from NoiseIKPrintedProofCommands.subsetOfOrder _ (by decide +kernel)) main\n  simp"
  if body.contains "change (r,p) ∈ [" && body.contains "T.namedOutputs monitored" then
    body := body.replace "change (r,p) ∈ [" "replace main := (show T.namedOutputs monitored ⊆ ["
    body := body.replace "] at main\n  simp" "] from NoiseIKPrintedProofCommands.subsetOfOrder _ (by decide +kernel)) main\n  simp"
  SharedProofCommands.check file body

end NoiseIKPrintedProofCommands
