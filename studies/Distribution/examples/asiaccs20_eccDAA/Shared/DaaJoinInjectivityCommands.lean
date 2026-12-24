import Distribution.examples.asiaccs20_eccDAA.Shared.DaaJoinAgreementCommands

namespace DaaJoinAgreementCommands
open Lean Elab Command

/-- Each pair identifies a rule and its secure-channel output. The theorem
checks the list against every producer and reduces the actual packet tag. -/
private def secureOutputs : Variant → List (Nat × Nat × String)
  | .quote =>
    [(7,0,"createPrimary"), (8,0,"returnEK"), (10,0,"createDAAKey"),
     (11,0,"returnDAAKey"), (15,0,"TPM2_ActivateCredentials"), (16,0,"ret_TPM2_ActivateCredentials"),
     (17,0,"TPM2_Commit"), (18,0,"retTPM2_commit"), (19,0,"TPM2_Hash"),
     (20,0,"ret_TPM2_Hash"), (21,0,"TPM2_Sign"), (22,0,"ret_TPM2_Sign"),
     (25,0,"TPM2_ActivateCredentials_2"), (26,0,"ret_TPM2_ActivateCredentials_2"), (30,0,"TPM2_Commit_rand"),
     (32,0,"ret_TPM2_Commit_rand"), (35,0,"TPM2_Quote"), (36,0,"ret_TPM2_Quote")]
  | .quoteBsn =>
    [(7,0,"createPrimary"), (8,0,"returnEK"), (10,0,"createDAAKey"),
     (11,0,"returnDAAKey"), (15,0,"TPM2_ActivateCredentials"), (16,0,"ret_TPM2_ActivateCredentials"),
     (17,0,"TPM2_Commit"), (18,0,"retTPM2_commit"), (19,0,"TPM2_Hash"),
     (20,0,"ret_TPM2_Hash"), (21,0,"TPM2_Sign"), (22,0,"ret_TPM2_Sign"),
     (25,0,"TPM2_ActivateCredentials_2"), (26,0,"ret_TPM2_ActivateCredentials_2"), (32,0,"TPM2_Commit_rand"),
     (34,0,"ret_TPM2_Commit_rand"), (35,0,"TPM2_Quote"), (36,0,"ret_TPM2_Quote")]
  | .sign =>
    [(7,0,"createPrimary"), (8,0,"returnEK"), (10,0,"createDAAKey"),
     (11,0,"returnDAAKey"), (15,0,"TPM2_ActivateCredentials"), (16,0,"ret_TPM2_ActivateCredentials"),
     (17,0,"TPM2_Commit"), (18,0,"retTPM2_commit"), (19,0,"TPM2_Hash"),
     (20,0,"ret_TPM2_Hash"), (21,0,"TPM2_Sign"), (22,0,"ret_TPM2_Sign"),
     (25,0,"TPM2_ActivateCredentials_2"), (26,0,"ret_TPM2_ActivateCredentials_2"), (30,0,"TPM2_Commit_rand"),
     (32,0,"ret_TPM2_Commit_rand"), (33,0,"TPM2_Hash_2"), (34,0,"ret_TPM2_Hash_2"),
     (35,0,"TPM2_Sign_2"), (36,0,"ret_TPM2_Sign_2")]
  | .signBsn =>
    [(7,0,"createPrimary"), (8,0,"returnEK"), (10,0,"createDAAKey"),
     (11,0,"returnDAAKey"), (15,0,"TPM2_ActivateCredentials"), (16,0,"ret_TPM2_ActivateCredentials"),
     (17,0,"TPM2_Commit"), (18,0,"retTPM2_commit"), (19,0,"TPM2_Hash"),
     (20,0,"ret_TPM2_Hash"), (21,0,"TPM2_Sign"), (22,0,"ret_TPM2_Sign"),
     (25,0,"TPM2_ActivateCredentials_2"), (26,0,"ret_TPM2_ActivateCredentials_2"), (32,0,"TPM2_Commit_rand"),
     (34,0,"ret_TPM2_Commit_rand"), (35,0,"TPM2_Hash_2"), (36,0,"ret_TPM2_Hash_2"),
     (37,0,"TPM2_Sign_2"), (38,0,"ret_TPM2_Sign_2")]

def injectivity (v : Variant) : CommandElabM Unit := do
  let src ← sectionOf uniqueness "abbrev keyMessage"
  let [top,tail] := src.splitOn "\n    change ep ∈ [(R[7]," | throwError "expected secure-channel producer case"
  let [_,rest] := tail.splitOn "\n  intro ep he eq hq" | throwError "expected uniqueness application"
  let outs := secureOutputs v
  let table := String.intercalate ", " (outs.map fun (r,c,_) => s!"(R[{r}],R[{r}].conclusions[{c}])")
  let branches := outs.map fun (r,_,t) =>
    if r = 11 then "    · have eq : F σ \"f\" = x := hit.2\n      rw [made.same,← eq,classNorm]\n      exact .tail _ (.tail _ (.head _))"
    else "    · exact absurd (show " ++ reprStr t ++ ".toUTF8 = \"returnDAAKey\".toUTF8 from hit.1) (by decide)"
  checkSection (top ++ "\n    change ep ∈ [" ++ table ++ "] at mem\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem\n    rcases mem with " ++
    String.intercalate "|" (List.replicate outs.length "rfl") ++ "\n" ++ String.intercalate "\n" branches ++ "\n  intro ep he eq hq" ++ rest)

end DaaJoinAgreementCommands
