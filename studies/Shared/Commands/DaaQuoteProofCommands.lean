import Distribution.Shared.SharedProofCommands

namespace DaaQuoteProofCommands
open Lean Elab Command

inductive Section where
  | identity | channel | signatures | knowledge | invariant | deductions | verification

private def source : Section → String
  | .identity => include_str "../../Distribution/examples/asiaccs20_eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN/DaaQuoteNoBsnIdentity.lean"
  | .channel => include_str "../../Distribution/examples/asiaccs20_eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN/DaaQuoteNoBsnChannel.lean"
  | .signatures => include_str "../../Distribution/examples/asiaccs20_eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN/DaaQuoteNoBsnSignatures.lean"
  | .knowledge => include_str "../../Distribution/examples/asiaccs20_eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN/DaaQuoteNoBsnKnowledge.lean"
  | .invariant => include_str "../../Distribution/examples/asiaccs20_eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN/DaaQuoteNoBsnInvariant.lean"
  | .deductions => include_str "../../Distribution/examples/asiaccs20_eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN/DaaQuoteNoBsnDeductions.lean"
  | .verification => include_str "../../Distribution/examples/asiaccs20_eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN/DaaQuoteNoBsnVerification.lean"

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
