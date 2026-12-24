import ProofReuse.DAA.JoinAgreementCommands

namespace DaaJoinAgreementCommands.Privacy
open Lean Elab Command

private def secrets := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialPrivacy.lean"
private def allocation := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialAllocation.lean"
private def transport := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialTransport.lean"
private def invariantProof := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialPrivacyInvariant.lean"

/-- Enrollment, fresh allocation and activation use the same rule and event slots
in the four models. Each use elaborates these proofs against the target theory. -/
def foundation (v : Variant) : CommandElabM Unit := do
  checkSection (← sectionOf secrets "structure Secrets")
  checkSection (← sectionOf allocation "abbrev slot")
  let src ← sectionOf transport "def channel"
  let fields := fun (n : Nat) => s!"Safe s (credential (v {n}) (v {n+1}) (v {n+2}) (v {n+3}))"
  let ninth := if v == .quote then 4 else if v == .quoteBsn then 7 else 5
  let states := "  | \"Host_Random_Credentials\" | \"Host_State_07\" => " ++ fields 3 ++
    "\n  | \"Host_State_08\" => " ++ fields 4 ++ "\n  | \"Host_State_09\" => " ++ fields ninth ++
    "\n  | \"Host_State_10\" => " ++ fields 7
  checkSection (src.replace ("  | \"Host_State_08\" | \"Host_State_09\" => " ++ fields 4 ++
    "\n  | \"Host_State_10\" => " ++ fields 8) states)

private def signing (v : Variant) : CommandElabM Unit := do
  let src ← between invariantProof "private theorem signing" "private theorem operations"
  let [head,_] := src.splitOn "\n  all_goals first\n" | throwError "expected signature conclusions"
  let head := head.replace (rules 29 39) (rules 29 v.size) |>.replace (casesText 10) (casesText (v.size-29))
  let p := if v.isQuote then "(.tail _ (.head _))" else "(.tail _ (.tail _ (.head _)))"
  let direct := ["(.head _)","(.tail _ (.head _))","(.tail _ (.tail _ (.head _)))"].map fun hp =>
    "    | (have data := pre _ " ++ hp ++ "\n       first | exact data | exact ⟨trivial,data⟩)"
  let packet := (if v.isQuote then "trivial,trivial," else "trivial,") ++
    "data.1,data.2.1,data.2.2.1,data.2.2.2," ++
    (if v.bsn then "trivial,(fun h => by contradiction)," else "") ++ "trivial,trivial,trivial,trivial,trivial"
  checkSection (String.intercalate "\n" ([head,"  all_goals first"] ++ direct ++
    ["    | (have l := freshApart (H := H) f \"l\" (by decide +kernel) (by decide +kernel) (by decide +kernel)
       exact ⟨fun _ => l.1,fun _ => l.1,fun _ => l.1,fun _ => l.1⟩)",
     "    | (have data := pre _ " ++ p ++ "\n       exact ⟨" ++ packet ++ "⟩)"]))

def preservation (v : Variant) : CommandElabM Unit := do
  checkSection (← between invariantProof "private theorem setup" "private theorem signing")
  signing v
  let mut ops ← between invariantProof "private theorem operations" "private theorem functions"
  -- Shift the references in descending order so that no changed index is shifted twice.
  for n in (List.range' 39 12).reverse do
    ops := ops.replace s!"R[{n}]" s!"R[{v.size+n-39}]"
  checkSection ops
  let src ← between invariantProof "private theorem functions" "theorem preserves"
  let h := (src.splitOn "\n  · change").head!
  let h := h.replace (rules 51 99) (rules (v.size+12) v.total)
    |>.replace (casesText 49) (casesText (v.total-v.size-11))
  let order := if v == .quote then [4,7,5,6,8,9,10,11] else [4,8,7,5,6,9,10,11,12]
  checkSection (h ++ "\n" ++ String.intercalate "\n" (order.map fun i =>
    s!"  · change Safe H.s (rewriteRoot E[{i}] _)\n    unfold rewriteRoot\n    split <;> exact True.intro"))
  let final ← sectionOf invariantProof "theorem preserves"
  checkSection (final.replace (rules 29 39) (rules 29 v.size) |>.replace (rules 39 51) (rules v.size (v.size+12))
    |>.replace (rules 51 99) (rules (v.size+12) v.total))

end DaaJoinAgreementCommands.Privacy
