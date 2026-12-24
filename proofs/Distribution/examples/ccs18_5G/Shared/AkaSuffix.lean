import Lean

/-!
Check additional inputs and reachability steps from an existing AKA prefix.
The multiset and XOR exports use different operator names. Only the quoted
symbols are replaced. Each model checks its own steps, linearity and restrictions.
-/
namespace AkaSuffix
open Lean Elab Command

def checkSteps (src : String) (op : String) : CommandElabM Unit := do
  let src ← match op with
    | "standard" => pure src
    | "add" => pure (src.replace "\"union\"" "\"add\"")
    | "xorr" => pure ((src.replace "\"xor\"" "\"xorr\"").replace "\"zero\"" "\"zeroo\"")
    | _ => throwError "unknown AKA signature"
  for line in src.splitOn "\n" do
    if line.isEmpty then continue
    unless line.startsWith "def " || line.startsWith "theorem " do
      throwError "unexpected declaration in AKA steps"
    match Parser.runParserCategory (← getEnv) `command line "<aka-suffix>" with
    | .error msg => throwError "cannot parse AKA step: {msg}"
    | .ok stx => elabCommand stx

/-- Two steps after the honest prefix through step 13. The serving network name
in the input and the UE environment is the public constant 1. -/
def alternateName := r#"
def iAlt14 : transition.Input := ⟨.isend, (.app "pair" [.fresh 34, .app "pair" [.app "pair" [.app "xor" [.app "f5" [.fresh 13, .fresh 34], .app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 13, .app "pair" [.app "union" [.fresh 14, .app "union" [.pub "1", .pub "1"]], .fresh 34]]], .app "pair" [.pub "5G", .pub "1"]]] : GTerm).eval sig⟩
def sAlt14 : ExecTrace := runStep transition s13 iAlt14
def bsAlt15 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 7), (⟨"k", .fresh⟩, .fresh 13), (⟨"sqn_root", .fresh⟩, .fresh 14), (⟨"supi", .fresh⟩, .fresh 12), (⟨"tid", .fresh⟩, .fresh 20), (⟨"RAND", .msg⟩, .fresh 34), (⟨"SqnUE", .msg⟩, .app "union" [.fresh 14, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"dif", .msg⟩, .pub "1"), (⟨"idSN", .msg⟩, .pub "1")]
def iAlt15 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAlt15, [22, 17, 48])⟩
def sAlt15 : ExecTrace := runStep transition sAlt14 iAlt15
theorem rAlt14 : sAlt14.Reachable transition := reachable_step r13 iAlt14 (Deriv.sound sig s13 (.app "pair" [.app "fst" [.sent 46], .app "pair" [.app "pair" [.app "fst" [.app "fst" [.app "snd" [.sent 46]]], .app "snd" [.app "fst" [.app "snd" [.sent 46]]]], .app "pair" [.pub "5G", .pub "1"]]]) _ (by native_decide))
theorem rAlt15 : sAlt15.Reachable transition := reachable_step rAlt14 iAlt15 (TamarinDyLean.Replay.wf sig «5G_aka».ue_receive_authReq_freshness_success_send_authResp.deep bsAlt15 (by native_decide) (by native_decide))
theorem linearAlt : Linear TamarinDyLean.DFact sAlt15 := linear_of_nodup sAlt15 (by native_decide)
theorem restrictionsAlt : theoryData.restrictionsHold sAlt15 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
"#

end AkaSuffix
