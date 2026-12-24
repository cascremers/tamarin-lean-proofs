import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.GjmResponderSignatures
import Distribution.Shared.SharedProofCommands

namespace GJMLocks.ResponderSignature
open Tamarin.Semantics

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem distinctTags : "1".toUTF8 ≠ "2".toUTF8 := by decide

set_option hygiene false in
local macro "gjm_safe" : tactic => `(tactic| (
  try (solve | simp only [and_true, true_and] at *; apply signSafe <;> assumption)
  all_goals
    simp only [pubView fire.sorted, freshView fire.sorted, Safe, Matches, body,
      View.name.injEq, View.pair.injEq, View.key.injEq, reduceCtorEq, and_true, true_and,
      and_false, false_and, not_false_eq_true, ne_eq, distinctTags] at * <;>
      first | trivial | grind only [fstSafe, sndSafe, verifySafe]))

/-- Print the normal form of a concrete message in the signature model. Each generated
`change` checks the result by definitional equality with the original instantiated fact. -/
private def viewTerm : TheoryTerm → String
  | .fresh v => nomatch v
  | .pub a => "(.name " ++ reprStr a ++ ".toUTF8)"
  | .var x =>
    if x.sort == .pub then "(v (pubVar σ " ++ reprStr x.name ++ "))"
    else "(v (σ ⟨" ++ reprStr x.name ++ ", " ++ reprStr x.sort ++ "⟩))"
  | .app fn ts =>
    let args := ts.map viewTerm
    match fn.text, args with
    | "aenc_u", [m,_] | "adec_u", [m,_] | "pcs", [m,_,_] | "convertpcs", [_,m] => m
    | "pair", [a,b] => "(.pair " ++ a ++ " " ++ b ++ ")"
    | "sign_u", [m,k] => "(.signed " ++ m ++ " " ++ k ++ ")"
    | "sk", [a] => "(.key " ++ a ++ ")"
    | "fst", _ | "snd", _ | "verify_u", _ =>
      "(see " ++ reprStr fn.text ++ " [" ++ String.intercalate ", " args ++ "])"
    | _, _ => ".other"
termination_by t => sizeOf t

private def factProperty (f : Tamarin.Semantics.Fact TheoryTerm) : String := Id.run do
  let xs := f.args.map viewTerm
  let fields := String.intercalate " ∧ " ((xs.map ("Safe h.toTarget " ++ ·)) ++ ["True"])
  let guarded := match xs with
    | a :: b :: text :: ttp :: _ =>
      if f.name ∈ afterSignature then
        some ("¬ Matches h.toTarget " ++ String.intercalate " " [a,b,text,ttp])
      else none
    | _ => none
  let excluded := if f.name ∈ afterCorrupt then xs.head?.map (· ++ " ≠ View.name h.b") else none
  return "(" ++ fields ++ ") ∧ (" ++ (guarded.orElse (fun _ => excluded)).getD "True" ++ ")"

private def memberAt : Nat → String
  | 0 => "(.head _)"
  | i+1 => "(.tail _ " ++ memberAt i ++ ")"

/-- Introduce the invariant for each premise, then discharge the fields and state guards
for each conclusion and observable action of this rule. -/
private def preserveRule (ref : String) (i : Nat) (r : Tamarin.Semantics.Rule) : String := Id.run do
  let mut lines := [s!"private theorem step{i} : Preserves {ref} := by",
    "  intro h i σ fire pre c hc"]
  for (f,k) in r.premises.zipIdx do
    lines := lines ++ [s!"  have prem{k} := pre _ {memberAt k}",
      s!"  change {factProperty f} at prem{k}"]
  for (a,k) in r.actions.zipIdx do
    if a.name == "Bstarted" then lines := lines ++ [s!"  have start := noStartHere h fire {memberAt k}"]
    if a.name == "Corrupt" then lines := lines ++ [s!"  have corrupt := noCorruptHere h fire {memberAt k}"]
  let facts := r.conclusions ++ r.actions
  let refs := r.conclusions.zipIdx.map (fun (_,j) => s!"{ref}.conclusions[{j}]") ++
    r.actions.zipIdx.map (fun (_,j) => s!"{ref}.actions[{j}]")
  lines := lines ++ ["  change c ∈ [" ++ String.intercalate ", " refs ++ "] at hc",
    "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc"]
  unless facts.isEmpty do
    lines := lines ++ ["  rcases hc with " ++ String.intercalate " | " (facts.map fun _ => "rfl")]
    for f in facts do lines := lines ++ ["  · change " ++ factProperty f, "    gjm_safe"]
  return String.intercalate "\n" lines

private theorem consPreserved {r : Tamarin.Semantics.Rule} {rs} (head : Preserves r)
    (tail : ∀ s ∈ rs, Preserves s) : ∀ s ∈ r :: rs, Preserves s := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact head
  · exact tail _ m

open Lean Elab Command in
elab "check_gjm_preservation" : command => do
  let rs := R ++ [freshRule]
  let mut spine := "(fun _ m => (List.not_mem_nil m).elim)"
  for (r,i) in rs.zipIdx do
    let ref := if i == R.length then "freshRule" else s!"R[{i}]"
    SharedProofCommands.check "GJM signature invariant" (preserveRule ref i r)
  for i in (List.range rs.length).reverse do
    spine := s!"(consPreserved step{i} {spine})"
  SharedProofCommands.check "GJM signature invariant"
    ("theorem preserves : ∀ r ∈ R ++ [freshRule], Preserves r := by\n  exact " ++ spine)

check_gjm_preservation

end GJMLocks.ResponderSignature
