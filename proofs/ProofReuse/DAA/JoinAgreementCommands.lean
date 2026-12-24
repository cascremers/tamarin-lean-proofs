import Shared.Commands.DaaIssuerPresenceCommands

namespace DaaJoinAgreementCommands
open Lean Elab Command

inductive Variant where
  | quote | quoteBsn | sign | signBsn
  deriving BEq
def Variant.bsn (v : Variant) := v == .quoteBsn || v == .signBsn
def Variant.isQuote (v : Variant) := v == .quote || v == .quoteBsn
def Variant.size : Variant → Nat | .quote => 39 | .quoteBsn => 41 | .sign => 39 | .signBsn => 43
def Variant.total : Variant → Nat | .quote => 96 | .quoteBsn => 98 | .sign => 90 | .signBsn => 94
def Variant.replyTag (v : Variant) := if v.isQuote then "ret_TPM2_Quote" else "ret_TPM2_Sign_2"
def Variant.roots (v : Variant) : List String :=
  ["fst","snd","adec","sdec","calcE","calcRB","calcRD"] ++
  (if v == .quote then ["calcE_S_quot"] else if v == .quoteBsn then ["calcL_J_quot","calcE_S_quot"]
   else ["calcL_J","calcE_S"]) ++ ["verifyCre1","verifyCre2","verifyCre3","verifyCre4"]

def rules (start stop : Nat) := String.intercalate ", " ((List.range' start (stop-start)).map fun n => s!"R[{n}]")
def casesText (length : Nat) := String.intercalate " | " (List.replicate length "rfl")
def check := SharedProofCommands.check "ECC-DAA join agreement"

def between (source start stop : String) : CommandElabM String := do
  let [_,tail] := source.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  return start ++ body

def sectionOf (source start : String) := between source start "end\nend "
def checkSection (code : String) := check ("noncomputable section\n" ++ code ++ "\nend")

def identity := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyNoBsnIdentity.lean"
def channel := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyNoBsnChannel.lean"
def signatures := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyNoBsnSignatures.lean"
def verification := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyNoBsnVerification.lean"
def checks := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialChecks.lean"
def origins := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialOrigins.lean"
def platforms := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyPlatformKeys.lean"
def flow := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialFlow.lean"
def preservation := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCredentialPreservation.lean"
def challenge := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyChallengeOrigin.lean"
def challengeProof := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyChallengePreservation.lean"
def agreement := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyIssuerAgreement.lean"
def host := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyHostCommit.lean"
def uniqueness := include_str "../../Distribution/examples/asiaccs20_eccDAA/Shared/DaaCertifyCommitUniqueness.lean"

def foundation (v : Variant) : CommandElabM Unit := do
  DaaIssuerPresenceCommands.algebra v.roots
  checkSection ((← between identity "structure Context" "theorem clean") ++ "\n" ++
    (← between identity "theorem sameNonce" "abbrev Started") ++ "\n" ++
    (← between verification "theorem ok1 " "theorem ok2 "))
  checkSection (← between channel "abbrev pair " "abbrev commit ")
  checkSection (← between signatures "theorem other " "theorem safeMul ")

def platformProof (v : Variant) : CommandElabM Unit := do
  let cred := (← sectionOf checks "structure Run").replace "E[9]" (if v == .quote then "E[8]" else "E[9]")
  checkSection cred
  checkSection (← sectionOf origins "structure ProtectedRun")
  let code ← sectionOf platforms "abbrev Device"
  checkSection (code.replace (rules 28 99) (rules 28 v.total) |>.replace (casesText 72) (casesText (v.total-27))
    |>.replace "restrictions[3]" (if v.bsn then "restrictions[4]" else "restrictions[3]"))

def layout (v : Variant) (code four h : String) : String := Id.run do
  let last := if v.isQuote then (if v.bsn then 7 else 4) else 5
  let select (start : Nat) := four ++ " " ++ h ++ " " ++ String.intercalate " " ((List.range' start 4).map fun i => s!"(v {i})")
  let rows := "  | \"Host_Random_Credentials\" | \"Host_State_07\" => " ++ select 3 ++ "\n" ++
    "  | \"Host_State_08\" => " ++ select 4 ++ "\n  | \"Host_State_09\" => " ++ select last ++ "\n" ++
    "  | \"Host_State_10\" => " ++ select 7
  let code := code.replace "| \"Host_Org_Creds\" =>" "| \"Host_State_RNDCreds\" | \"Host_Org_Creds\" =>"
  let from_ := "  | \"Host_State_08\" | \"Host_State_09\" => " ++ select 4 ++ "\n  | \"Host_State_10\" => " ++ select 8
  return code.replace from_ rows

def fieldInfo (v : Variant) : CommandElabM Unit := do
  let tag := reprStr v.replyTag ++ ".toUTF8"
  let code ← sectionOf flow "theorem hashResponse"
  checkSection ("abbrev ReplySafe (H : Run) (msg : M) := endTag msg = " ++ tag ++
    " → SafeField H (responseHash msg) ∧ Atomic (scalarF (responseHash msg))\n" ++
    "theorem replyOther {H msg} (different : endTag msg ≠ " ++ tag ++ ") : ReplySafe H msg := fun h => (different h).elim\n" ++
    layout v code "goodFour" "H")

def challengeInfo (v : Variant) : CommandElabM Unit := do
  let tag := reprStr v.replyTag ++ ".toUTF8"
  let first ← between challenge "abbrev AuthChallenge" "abbrev ValidReply"
  let code ← sectionOf challenge "theorem certResponse"
  checkSection (first ++ "\nabbrev ValidReply (ctx : Context) (msg : M) := endTag msg = " ++ tag ++ " → ChallengeSafe ctx (responseHash msg)\n" ++
    "theorem differentReply {ctx msg} (different : endTag msg ≠ " ++ tag ++ ") : ValidReply ctx msg := fun h => (different h).elim\n" ++
    layout v code "ProtectedFour" "ctx")

def conclude : CommandElabM Unit := do
  checkSection (← sectionOf agreement "abbrev issuerV")
  checkSection (← sectionOf host "abbrev col")

end DaaJoinAgreementCommands
