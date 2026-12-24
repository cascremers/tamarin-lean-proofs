import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmFairnessMessages
import Distribution.Shared.SharedProofCommands

namespace GJMLocks.Fairness
open Tamarin.Semantics Response
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-- Control points between the first possible occurrence of a signature and
its next public observation, tracked with all four contract parameters. -/
def guards : Phase → List String
  | .startA => ["State_111111111", "State_1111111111", "State_111111111111", "State_1111111111111", "State_1111111111211", "State_11111111112111", "State_111111211", "State_1111112111", "State_11111121111", "State_111111211111", "State_111112211111", "State_111112221", "State_1111122211"]
  | .plainA => ["State_1111122111", "State_11111221111", "State_111112211111", "State_1111122211"]
  | .abort => ["State_111112111", "State_1111121111", "State_11111211111", "State_111112111111"]
  | _ => []

def barriers : Phase → List Nat
  | .startA => [11]
  | .plainA => [14, 19, 25, 30, 88, 95]
  | .abort => [81]
  | _ => []

def corruptStates := ["State_2111","State_21111","Semistate_211111","State_211111","State_2111111"]
abbrev hit (p : Parties) (σ : GS) := Matches p (obs (raw σ "A" .pub)) (obs (raw σ "B" .pub))
  (obs (raw σ "TEXT" .pub)) (obs (raw σ "TTP" .pub))

structure History (p : Parties) (φ : Phase) extends Run where
  gate : ∀ {i σ} (n) (hn : n < R.length), n ∈ barriers φ → Fire ex i (R[n]'hn) σ → ¬ hit p σ
  leak : ∀ {i r σ}, Fire ex i r σ →
    (⟨"Corrupt",false,[.var ⟨"x",.pub⟩]⟩ : Tamarin.Semantics.Fact TheoryTerm) ∈ r.actions →
    obs (raw σ "x" .pub) ≠ signer p φ

noncomputable abbrev fieldView (i : Nat) (f : GFact FV PV E) := inspect (f.args.getD i (Q (lit "missing")))
noncomputable def tracked (p : Parties) (φ : Phase) (f : GFact FV PV E) : Prop :=
  (f.args.map (fun x => Safe p φ (inspect x))).foldr And True ∧
  (if f.name ∈ guards φ then ¬ Matches p (fieldView 0 f) (fieldView 1 f) (fieldView 2 f) (fieldView 3 f)
  else if f.name ∈ corruptStates then fieldView 0 f ≠ signer p φ
  else True)

abbrev Preserves (φ : Phase) (r : Tamarin.Semantics.Rule) := ∀ {p} (h : History p φ) {i σ}, Fire h.ex i r σ →
  (∀ a ∈ r.premises, tracked p φ (a.inst E σ)) →
  ∀ c ∈ r.conclusions ++ r.actions, tracked p φ (c.inst E σ)

theorem convertedView (i m : View) : see "convertpcs" [.key i,.privateSig m (.pk i)] = m := by
  change (if i = i then m else _) = m
  simp

private theorem tag12 : "1".toUTF8 ≠ "2".toUTF8 := by decide
private theorem tag21 : "2".toUTF8 ≠ "1".toUTF8 := by decide

set_option hygiene false in
local macro "fair_safe" : tactic => `(tactic| (
  first | assumption | exact True.intro
        | (solve | simp only [and_true,true_and] at *
                   first | (apply signSafe <;> assumption)
                         | (apply firstSafe; assumption)
                         | (apply lastSafe; assumption)
                         | (apply verifiedSafe; assumption)
                         | (apply convertSafe <;> assumption)
                         | (apply decryptSafe <;> assumption))
        | (simp only [hit, pubView fire.sorted, freshView fire.sorted, convertedView, Safe, Matches, body,
            signer, scope, opaqueKey, closedToTTP, isTTP, View.name.injEq, View.pair.injEq,
            View.signed.injEq, View.key.injEq, reduceCtorEq, and_true, true_and, true_or, or_true, false_or,
            and_false, false_and, not_false_eq_true, ne_eq,tag12,tag21,Bool.false_and,Bool.true_and,
            Bool.false_or,Bool.true_or,BEq.rfl,decide_true] at * <;> first | trivial | grind)))

/-- Print the normal form of a concrete message in the signature model. Each generated
`change` checks the result by definitional equality with the original instantiated fact. -/
private def viewTerm : TheoryTerm → String
  | .fresh v => nomatch v
  | .pub a => "(.name " ++ reprStr a ++ ".toUTF8)"
  | .var x =>
    "(obs (raw σ " ++ reprStr x.name ++ " " ++ reprStr x.sort ++ "))"
  | .app fn ts =>
    let args := ts.map viewTerm
    match fn.text, args with
    | "aenc_u", [m,k] => "(.encrypted " ++ m ++ " " ++ k ++ ")"
    | "pcs", [m,_,k] => "(.privateSig " ++ m ++ " " ++ k ++ ")"
    | "pk", [k] => "(.pk " ++ k ++ ")"
    | "pair", [a,b] => "(.pair " ++ a ++ " " ++ b ++ ")"
    | "sign_u", [m,k] => "(.signed " ++ m ++ " " ++ k ++ ")"
    | "sk", [a] => "(.key " ++ a ++ ")"
    | "convertpcs", _ | "adec_u", _ | "fst", _ | "snd", _ | "verify_u", _ =>
      "(see " ++ reprStr fn.text ++ " [" ++ String.intercalate ", " args ++ "])"
    | _, _ => ".other"
termination_by t => sizeOf t

private def factProperty (φ : Phase) (phase : String) (f : Tamarin.Semantics.Fact TheoryTerm) : String := Id.run do
  let xs := f.args.map viewTerm
  let fields := String.intercalate " ∧ " ((xs.map ("Safe p ." ++ phase ++ " " ++ ·)) ++ ["True"])
  let guard := if f.name ∈ guards φ then "¬ Matches p " ++ String.intercalate " " (xs.take 4)
    else if f.name ∈ corruptStates then xs[0]! ++ " ≠ signer p ." ++ phase else "True"
  return "(" ++ fields ++ ") ∧ (" ++ guard ++ ")"

private def memberAt : Nat → String
  | 0 => "(.head _)"
  | i+1 => "(.tail _ " ++ memberAt i ++ ")"

private def preserveRule (φ : Phase) (phase ref : String) (i : Nat) (r : Tamarin.Semantics.Rule) : String := Id.run do
  let mut lines := [s!"private theorem step_{phase}_{i} : Preserves .{phase} {ref} := by",
    "  intro p h i σ fire pre c hc"]
  let facts := r.conclusions ++ r.actions
  if facts.isEmpty then return String.intercalate "\n" (lines ++ ["  exact (List.not_mem_nil hc).elim"])
  for (f,k) in r.premises.zipIdx do
    lines := lines ++ [s!"  have prem{k} := pre _ {memberAt k}",s!"  change {factProperty φ phase f} at prem{k}"]
  if i ∈ barriers φ then
    lines := lines ++ [s!"  have gate := h.gate {i} (by decide +kernel) (by decide +kernel) fire"]
  for (a,k) in r.actions.zipIdx do
    if a.name == "Corrupt" then lines := lines ++ [s!"  have leak := h.leak fire {memberAt k}"]
  let refs := r.conclusions.zipIdx.map (fun (_,j) => s!"{ref}.conclusions[{j}]") ++
    r.actions.zipIdx.map (fun (_,j) => s!"{ref}.actions[{j}]")
  lines := lines ++ ["  change c ∈ [" ++ String.intercalate ", " refs ++ "] at hc",
    "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc",
    "  rcases hc with " ++ String.intercalate " | " (facts.map fun _ => "rfl")]
  for f in facts do lines := lines ++ ["  · change " ++ factProperty φ phase f,"    fair_safe"]
  return String.intercalate "\n" lines

private theorem consPreserved {φ : Phase} {r : Tamarin.Semantics.Rule} {rs} (head : Preserves φ r)
    (tail : ∀ s ∈ rs, Preserves φ s) : ∀ s ∈ r :: rs, Preserves φ s := by
  intro s mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact head
  · exact tail _ m

open Lean Elab Command in
elab "check_gjm_fairness" : command => do
  for (φ,phase) in [(Phase.startA,"startA"), (.plainA,"plainA"), (.abort,"abort")] do
    let mut spine := "(fun _ m => (List.not_mem_nil m).elim)"
    for (r,i) in (R ++ [freshRule]).zipIdx do
      let ref := if i == R.length then "freshRule" else s!"R[{i}]"
      SharedProofCommands.check s!"GJM fairness {phase} rule {i}" (preserveRule φ phase ref i r)
    for i in (List.range (R.length+1)).reverse do
      spine := s!"(consPreserved step_{phase}_{i} {spine})"
    SharedProofCommands.check "GJM fairness"
      (s!"theorem preserves_{phase} : ∀ r ∈ R ++ [freshRule], Preserves .{phase} r := by\n  exact " ++ spine)

check_gjm_fairness

end GJMLocks.Fairness
