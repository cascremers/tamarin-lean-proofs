import Distribution.examples.asiaccs20_eccDAA.Shared.DaaJoinAgreementCommands

namespace DaaJoinAgreementCommands
open Lean Elab Command

private def proofFor (isChallenge : Bool) := if isChallenge then challengeProof else preservation
private def tagRejection := "  all_goals try (apply REJECT; exact of_decide_eq_true rfl)"

/-- The secure signing response contains a hash from the signing domain.
Both channel transitions carry the originally produced payload verbatim. -/
def signingDomain (v : Variant) : CommandElabM Unit := do
  if v.isQuote then return
  let digest := if v.bsn then "H_k_9" else "H_k_6"
  let n := if v.bsn then 38 else 36
  let body := "def signDomainFact (fact : GFact FV PV E) : Prop :=
  let msg := view (fact.args.getD 2 (Q (lit \"missing\")))
  if [\"Sec\",\"Out_S\",\"In_S\"].contains fact.name &&
      [\"ret_TPM2_Hash_2\".toUTF8,\"TPM2_Sign_2\".toUTF8].contains (endTag msg) then
    ∃ xs, lhs msg = Term.app \"H_k_1\" [Term.app DIGEST xs]
  else True

theorem signingHash {H : Context} {i σ} (f : Fire H.ex i R[INDEX] σ) :
    ∃ xs, X σ \"c_tpm\" = Term.app \"H_k_1\" [Term.app DIGEST xs] := by
  apply f.premise_invariant H.valid signDomainFact (p := R[INDEX].premises[0]) (hp := .head _)
  intro j r τ made hr pre q h
  change r ∈ [ALL_RULES, freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with CASES
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact pre R[0].premises[0] (.head _)
  · exact pre R[1].premises[0] (.head _)
  · exact ⟨_,rfl⟩
  · exact pre R[PASS].premises[0] (.head _)"
  checkSection (body.replace "ALL_RULES" (rules 0 v.total) |>.replace "CASES" (casesText (v.total+1))
    |>.replace "INDEX" (toString n) |>.replace "PASS" (toString (n-1)) |>.replace "DIGEST" (reprStr digest))
  checkSection ("theorem finalSigningResponse {H : Context} {i σ} (f : Fire H.ex i R[INDEX] σ) :
    ChallengeSafe H (response (F σ \"r_cv1\") (.app \"H_n_2\" [nonce (F σ \"rnd_n_M\"),X σ \"c_tpm\"]) (F σ \"f\")) := by
  obtain ⟨xs,eq⟩ := signingHash f
  intro _ n a b c str value
  rw [eq] at value
  exact absurd (Term.app.inj (show Term.app DIGEST xs = Term.app \"H_k_4\" [a,b,c,str] from congrArg (fun m => lhs (rhs m)) value)).1 (by decide)"
    |>.replace "INDEX" (toString n) |>.replace "DIGEST" (reprStr digest))

private def exportProof (v : Variant) (ch : Bool) : String := Id.run do
  let pre := if v.isQuote then "(.tail _ (.head _))" else "(.tail _ (.tail _ (.head _)))"
  let reply := if ch then "reply rfl" else "(reply rfl).1"
  let pseudo := if ch then "other H \"PointG1\" _" else
    "pseudonymField (reply rfl).2 _"
  let middle := if v.bsn then "trivial," ++ pseudo ++ "," else ""
  let packet := (if v.isQuote then "trivial,trivial," else "trivial,") ++
    "data.1,data.2.1,data.2.2.1,data.2.2.2," ++ middle ++
    (if v.isQuote then "trivial,trivial," else "trivial,") ++ reply ++
    (if v.isQuote then ",trivial,trivial" else ",trivial,trivial,trivial")
  return "    | (have reply := pre _ (.head _)\n       have data := pre _ " ++ pre ++
    "\n       exact ⟨" ++ packet ++ "⟩)"

private def later (v : Variant) (ch : Bool) : CommandElabM String := do
  let src := proofFor ch
  let reject := if ch then "differentReply" else "replyOther"
  -- Use the header of this proof, independently of similar clauses in the join.
  let [_,tail] := src.splitOn "\nprivate theorem certificateSteps" | throwError "expected certificate preservation"
  let main := ("private theorem certificateSteps" ++ (tail.splitOn "\n  all_goals try (apply").head!)
    |>.replace (rules 29 39) (rules 29 v.size) |>.replace (casesText 10) (casesText (v.size-29))
  let randomize := if ch then
    "    | (have p := pre _ (.head _)\n       exact ⟨challengeMul _ p.1,challengeMul _ p.2.1,challengeMul _ p.2.2.1,challengeMul _ p.2.2.2⟩)"
    else "    | (have l := freshField (H := H.toRun) f \"l\" (.tail _ (.head _)) (by decide +kernel)\n       exact ⟨safeProduct l _,safeProduct l _,safeProduct l _,safeProduct l _⟩)"
  let signed := if ch then (if v.isQuote then "certResponse H _ _ _ _" else "finalSigningResponse f")
    else "⟨hashResponse H.toRun _ _ _,allocation f \"f\"⟩"
  let direct := ["(.head _)","(.tail _ (.head _))","(.tail _ (.tail _ (.head _)))"].map fun member =>
    "    | (have data := pre _ " ++ member ++ "\n       first | exact data | exact ⟨trivial,data⟩)"
  return String.intercalate "\n" ([main,tagRejection.replace "REJECT" reject,
    "  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)","  all_goals first"] ++
    direct ++ [randomize,"    | (intro _; exact " ++ signed ++ ")",exportProof v ch])

def preservationProof (v : Variant) (ch : Bool) : CommandElabM Unit := do
  let src := proofFor ch
  let first := if ch then "private theorem setup" else "theorem safePoint"
  let mut initial ← between src first "private theorem certificateSteps"
  let duplicate := "  · have z := pre _ (.tail _ (.tail _ (.head _)))\n    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩"
  initial := initial.replace duplicate (duplicate ++ "\n" ++ duplicate)
  checkSection initial
  if v.bsn && !ch then
    checkSection "theorem pseudonymField {H : Run} {x} (a : Atomic x) (xs : List M) :
    SafeField H (mul x (Term.app \"PointG1\" xs)) := by
  refine ⟨?_,?_,atomicNotCombined a⟩
  · rintro ⟨_,eq⟩; contradiction
  · intro r p eq _
    exact absurd (Term.app.inj eq).1 (by decide)"
  checkSection (← later v ch)
  let ops ← between src "private theorem operations" "private theorem functions"
  checkSection (ops.replace (rules 39 51) (rules v.size (v.size+12)))
  let [_,func] := src.splitOn "\nprivate theorem functions" | throwError "missing constructor closure"
  let head := ("private theorem functions" ++ (func.splitOn "\n  · change").head!)
  let head := head.replace (rules 51 99) (rules (v.size+12) v.total)
    |>.replace (casesText 49) (casesText (v.total-v.size-11))
  let order := if v == .quote then [4,7,5,6,8,9,10,11] else [4,8,7,5,6,9,10,11,12]
  let pred := if ch then "ChallengeSafe H" else "SafeField H.toRun"
  checkSection (head ++ "\n" ++ String.intercalate "\n" (order.map fun i =>
    s!"  · change {pred} (rewriteRoot E[{i}] _)\n    unfold rewriteRoot\n    split <;> exact True.intro"))
  let final ← sectionOf src (if ch then "theorem challengePreserves" else "theorem preserves")
  checkSection (final.replace (rules 29 39) (rules 29 v.size) |>.replace (rules 39 51) (rules v.size (v.size+12))
    |>.replace (rules 51 99) (rules (v.size+12) v.total))

end DaaJoinAgreementCommands
