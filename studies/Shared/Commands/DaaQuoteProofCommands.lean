import TamarinTestsTrace.SharedProofCommands

namespace DaaQuoteProofCommands
open Lean Elab Command

inductive Section where
  | identity | channel | signatures | knowledge | invariant | deductions | verification

private def source : Section → String
  | .identity => include_str "../../TamarinTestsTrace/DaaQuoteNoBsnIdentity.lean"
  | .channel => include_str "../../TamarinTestsTrace/DaaQuoteNoBsnChannel.lean"
  | .signatures => include_str "../../TamarinTestsTrace/DaaQuoteNoBsnSignatures.lean"
  | .knowledge => include_str "../../TamarinTestsTrace/DaaQuoteNoBsnKnowledge.lean"
  | .invariant => include_str "../../TamarinTestsTrace/DaaQuoteNoBsnInvariant.lean"
  | .deductions => include_str "../../TamarinTestsTrace/DaaQuoteNoBsnDeductions.lean"
  | .verification => include_str "../../TamarinTestsTrace/DaaQuoteNoBsnVerification.lean"

/-- A consecutive list of rule references as it appears in the source proof. -/
def rules (start count : Nat) : String :=
  String.intercalate ", " ((List.range' start count).map fun i => s!"R[{i}]")

/-- Recheck a contiguous group of declarations against the basename-enabled model. -/
def reuse (part : Section) (start stop : String) (renames : List (String × String) := []) : CommandElabM Unit := do
  let [_,tail] := (source part).splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  let decls := renames.foldl (fun (t : String) (a,b) => t.replace a b) (start ++ body)
  SharedProofCommands.check "ECC-DAA quote authentication" decls

end DaaQuoteProofCommands
