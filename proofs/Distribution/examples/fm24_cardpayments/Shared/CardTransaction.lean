import TamarinDyLean.Replay.Semantics

/-!
Honest C8 transactions for the FM 2024 exports. The rule order is shared up to
the optional offline commit. Fresh names are positions in the execution trace.
The values below give the messages of one transaction, including the signatures
on the records, the cryptogram and the issuer's response. Each importing module
checks the rule instances and message derivations against its own signature.
-/

namespace CardTransaction
open Tamarin Tamarin.Semantics TamarinDyLean.Replay

structure Config where
  auth : String
  iad : String
  cvm : String
  amount : String
  offlineAllowed : Bool

def Config.offline (c : Config) : Bool := c.offlineAllowed && c.cvm != "OnlinePIN"

private def tup : List GTerm → GTerm
  | [] => .pub ""
  | [a] => a
  | a :: b :: xs => .app "pair" [a, tup (b :: xs)]

private def msgs (xs : List (String × GTerm)) : Bindings :=
  xs.map fun (name, value) => (⟨name, .msg⟩, value)

structure Witness where
  common : Bindings
  request : Bindings
  response : Bindings
  inputs : List (Nat × GTerm)

/-- All rule variables can share an assignment except for the PIN setup and
the two directions of the terminal-issuer channel. -/
def witness (c : Config) : Witness :=
  let ca : GTerm := .pub "$CA"
  let issuer : GTerm := .pub "$Issuer"
  let terminal : GTerm := .pub "$Terminal"
  let amount : GTerm := .pub "$amount"
  let atc : GTerm := .fresh 2
  let skCA : GTerm := .fresh 6
  let skIssuer : GTerm := .fresh 11
  let pan : GTerm := .fresh 19
  let expiry : GTerm := .fresh 20
  let mk : GTerm := .fresh 21
  let dc : GTerm := .fresh 29
  let pin : GTerm := .fresh 36
  let dt : GTerm := .fresh 41
  let r : GTerm := .fresh 48
  let un : GTerm := .fresh 56
  let drre : GTerm := .fresh 62
  let channel : GTerm := .fresh 91
  let aip := tup [.pub c.auth, .pub c.iad]
  let pkCA : GTerm := .app "pk" [skCA]
  let pkIssuer : GTerm := .app "pk" [skIssuer]
  let sign1 : GTerm := .app "sign" [tup [.pub "01", ca, pkCA, ca], skCA]
  let issuerData := tup [.pub "02", issuer, pkIssuer, ca]
  let sign2 : GTerm := .app "sign" [issuerData, skCA]
  let certIssuer := tup [issuerData, sign2]
  let qt : GTerm := .app "exp" [.app "g" [], dt]
  let qc : GTerm := .app "exp" [.app "g" [], dc]
  let blinded : GTerm := .app "exp" [qc, r]
  let z : GTerm := .app "exp" [blinded, dt]
  let skc : GTerm := .app "KDF_SKc" [z]
  let ski : GTerm := .app "KDF_SKi" [z]
  let sda : GTerm := .app "h" [tup [pan, expiry, aip]]
  let cardData := tup [.pub "14", sda, qc]
  let sign4 : GTerm := .app "sign" [cardData, skIssuer]
  let cert := tup [cardData, sign4]
  let protectedRecords := tup [pan, expiry, cert]
  let unprotectedRecords := tup [ca, certIssuer]
  let cvm : GTerm := .pub c.cvm
  let cid : GTerm := .pub (if c.offline then "TC" else "ARQC")
  let x := tup [amount, .pub "Switzerland", .pub "TVR", .pub "CHF", .pub "YYMMDD",
    .pub "Purchase", un, cvm, cvm]
  let iad : GTerm := .pub "IAD"
  let mac : GTerm := .app "MAC" [ski, tup [.pub "0000", x, un, drre, cid, atc, cvm, iad, sda]]
  let copied := c.iad == "CopyIAD"
  let ik : GTerm := .app "f" [mk, atc]
  let ac : GTerm := .app "MAC" [ik, tup [x, aip, atc, if copied then mac else .pub "0000"]]
  let eda : GTerm := .app "MAC" [ski, tup [.pub "0000", ac, mac]]
  let tiad := if copied then tup [iad, mac] else iad
  let transaction := tup [pan, aip, cvm, x, atc, ac, tiad, .pub "C8"]
  let enc : GTerm := if c.cvm == "OnlinePIN" then .app "aenc" [pin, pkIssuer] else .pub "Null"
  let arpc : GTerm := .app "MAC_arpc" [ik, .app "xor" [ac, .app "p8" [.pub "ARC"]]]
  let pubs : Bindings := [("amount", amount), ("CA", ca), ("Issuer", issuer),
    ("Terminal", terminal)].map fun (name, v) => (⟨name, .pub⟩, v)
  let fresh : Bindings := [("ATC", atc), ("privkCA", skCA), ("privkIssuer", skIssuer),
    ("PAN", pan), ("expDate", expiry), ("MK", mk), ("dC", dc), ("PIN", pin), ("dT", dt),
    ("r", r), ("UN", un), ("DRRE", drre), ("channelID", channel)].map
    fun (name, v) => (⟨name, .fresh⟩, v)
  let common := pubs ++ fresh ++ msgs [
    ("AC", ac), ("AID", .pub "C8"), ("AIP", aip), ("AIP_Data1", .pub c.auth),
    ("AIP_Data2", .pub c.iad), ("ARPC", arpc), ("ATC", atc), ("CID", cid),
    ("CVM", cvm), ("CVM2", cvm), ("CVMR", cvm), ("Cert", cert), ("DRRE", drre),
    ("Data1", .pub c.auth), ("Data2", .pub c.iad), ("IAD", iad), ("IAD_MAC", mac),
    ("IAD_terminal", tiad), ("PIN", pin), ("QC", qc), ("QT", qt), ("SDA_Hash", sda),
    ("SKc", skc), ("SKi", ski), ("TRMD", cvm), ("TRRE", un), ("TVR", .pub "TVR"),
    ("UN", un), ("X", x), ("acType", cid), ("amount", amount), ("blindedQC", blinded),
    ("certIssuer", certIssuer), ("channelID", channel), ("country", .pub "Switzerland"),
    ("currecy", .pub "CHF"), ("currency", .pub "CHF"), ("dC", dc), ("dT", dt),
    ("date", .pub "YYMMDD"), ("encPIN", enc), ("expDate", expiry),
    ("protectedRecords", protectedRecords), ("pubkCA", pkCA), ("pubkIssuer", pkIssuer),
    ("r", r), ("sign1", sign1), ("sign2", sign2), ("sign4", sign4),
    ("transaction", transaction), ("type", .pub "Purchase"),
    ("unprotectedRecords", unprotectedRecords), ("value", .pub c.amount)]
  let request := msgs [("S", terminal), ("R", issuer), ("channelID", tup [channel, .pub "1"]),
    ("msg", tup [transaction, enc])]
  let response := msgs [("S", issuer), ("R", terminal), ("channelID", tup [channel, .pub "2"]),
    ("msg", tup [.pub "ARC", arpc])]
  let inputs := [(5, aip), (10, tup [.pub "GET_PROCESSING_OPTIONS", qt]),
    (12, tup [aip, .pub "AFL", blinded, .app "senc" [tup [.pub "CMC", r], skc]]),
    (15, tup [.pub "EXCHANGE_RELAY_RESISTANCE_DATA", un]), (17, tup [drre, .pub "Timing_Data"]),
    (19, tup [.pub "READ_RECORD", .pub "AFL"]),
    (21, tup [.app "senc" [protectedRecords, skc], unprotectedRecords]), (23, tup [cid, cvm]),
    (25, tup [.pub "GENERATE_AC", cid, x]), (27, tup [cid, atc, cvm, ac, iad, eda])]
  ⟨common, request, response, inputs⟩

def Witness.bindings (w : Witness) : Nat → Bindings
  | 8 => msgs [("CVM", .pub "OnlinePIN")] ++ w.common
  | 31 => w.request
  | 35 => w.response ++ w.common
  | _ => w.common

def Witness.input (w : Witness) (i : Nat) : GTerm := (w.inputs.lookup i).getD (.pub "")

end CardTransaction

namespace CardTransaction
open Lean Elab Command

private inductive Step where
  | rule (name : String) (index : Nat) (sources : List Nat)
  | forward (outIndex : Nat)
  | choose (a b : String)

/-- Each premise points at its stored fact in the trace. The two public
choices are constructed from constants. All other inputs forward an output. -/
private def steps (c : Config) : List Step :=
  let copy := c.iad == "CopyIAD"
  let pin := c.cvm == "OnlinePIN"
  let firstIssuer := if c.offlineAllowed then 34 else 33
  let send := if c.offlineAllowed then "Terminal_Sends_Transaction_to_Issuer_C8"
    else "Terminal_Requests_Online_Authz_C8"
  [ .rule ("Generate_Amount_" ++ c.amount) (if c.amount == "Low" then 1 else 2) [],
    .rule "Generate_ATC" 3 [],
    .rule "Create_CA" 4 [],
    .rule "Create_Issuer" 5 [8],
    .choose c.auth c.iad,
    .rule "Create_Card_C8" 12 [13, 14, 15, 18],
    .rule "Set_Records_C8" 13 [27, 23, 24, 26, 13],
    .rule "Set_PIN" 11 [28],
    .rule "Terminal_Sends_GPO_C8" 14 [],
    .forward 45,
    .rule "Card_Responds_To_GPO_C8" 15 [47, 23, 24, 4, 31],
    .forward 51,
    .rule "Terminal_Receives_GPO_Respondse_C8" 16 [53, 43],
    .rule "Terminal_Sends_RRP_C8" 17 [55],
    .forward 59,
    .rule "Card_Responds_To_RRP_C8" 18 [50, 61],
    .forward 65,
    .rule "Terminal_Sends_ReadRecord_C8" 19 [58, 67],
    .forward 70,
    .rule "Card_Responds_To_ReadRecord_C8" 20 [64, 23, 32, 33, 72],
    .forward 75,
    .rule ("Terminal_Receives_Records_" ++ c.auth ++ "_C8")
      (if c.auth == "LocalAuth" then 21 else 22) [69, 77, 15, 9],
    .choose (if c.offline then "TC" else "ARQC") c.cvm,
    .rule "Terminal_Sends_GenerateAC_C8" 23 [79, 1, 81],
    .forward 84,
    .rule ("Card_Responds_To_GenerateAC_" ++ c.iad ++ "_C8")
      (if copy then 24 else 25) [74, 23, 25, 26, 32, 34, 86],
    .forward 88,
    .rule ("Terminal_Receives_AC_" ++ c.iad ++ "_C8") (if copy then 26 else 27) [83, 90, 1],
    .rule ("Terminal_Processes_CVM_" ++ c.cvm ++ "_C8")
      (if pin then 29 else if c.cvm == "NoCVM" then 28 else 30)
      (if pin then [93, 39] else [93]),
    .rule send 31 [95],
    .rule "Terminal_Issuer_Network" 0 [98],
    .rule ("Issuer_Receives_" ++ c.iad ++ "_AC")
      (if copy then firstIssuer else firstIssuer + 1) [100, 25, 26],
    .rule (if pin then "Issuer_Processes_CVM_OnlinePIN" else "Issuer_Processes_CVM_NotOnlinePIN")
      (firstIssuer + (if pin then 5 else 4)) (if pin then [102, 13, 38] else [102]),
    .rule "Issuer_Commits" (firstIssuer + 6) [104, 1, 24, 15] ] ++
  (if c.offline then [.rule "Terminal_Commits_TC_C8" 33 [97]]
   else [.rule "Terminal_Issuer_Network" 0 [106], .rule "Terminal_Commits_ARQC_C8" 32 [97, 108]])

private def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s "<card-transaction>" with
  | .error e => throwError "could not parse transaction step: {e}"
  | .ok stx => elabCommand stx

/-- Elaborate the steps in the target theory. The rule name and its index must
agree for each application of the reachability theorem to typecheck. -/
elab "#card_trace " auth:ident iad:ident cvm:ident amount:ident mode:ident : command => do
  let c : Config := ⟨auth.getId.toString, iad.getId.toString, cvm.getId.toString,
    amount.getId.toString, mode.getId.toString == "both"⟩
  unless ["LocalAuth", "NoLocalAuth"].contains c.auth &&
      ["CopyIAD", "NoCopyIAD"].contains c.iad &&
      ["NoCVM", "ODCVM", "OnlinePIN"].contains c.cvm &&
      ["Low", "High"].contains c.amount && ["both", "online"].contains mode.getId.toString do
    throwError "unknown C8 transaction configuration"
  emit s!"def tx := CardTransaction.witness ⟨{repr c.auth}, {repr c.iad}, {repr c.cvm}, {repr c.amount}, {c.offlineAllowed}⟩"
  emit "def s0 : ExecTrace := Trace.empty"
  emit "theorem r0 : s0.Reachable transition := .base"
  let plan := steps c
  for step in plan, i in [0:plan.length] do
    let j := i + 1
    let (input, obligation) ← match step with
      | .rule name index hs => do
        emit s!"def bs{j} := tx.bindings {j}"
        pure (s!"⟨.rule ⟨{index}, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs{j}, {hs})⟩",
          s!"TamarinDyLean.Replay.wf sig {name}.deep bs{j} (by native_decide) (by native_decide)")
      | .forward n => pure (s!"⟨.isend, (tx.input {j}).eval sig⟩",
          s!"Deriv.sound sig s{i} (.sent {n}) _ (by native_decide)")
      | .choose a b => pure (s!"⟨.isend, (tx.input {j}).eval sig⟩",
          s!"Deriv.sound sig s{i} (.app \"pair\" [.pub {repr a}, .pub {repr b}]) _ (by native_decide)")
    emit s!"def i{j} : transition.Input := {input}"
    emit s!"def s{j} : ExecTrace := runStep transition s{i} i{j}"
    emit s!"theorem r{j} : s{j}.Reachable transition := reachable_step r{i} i{j} ({obligation})"
  emit s!"theorem reachable : s{plan.length}.Reachable transition := r{plan.length}"
  emit s!"theorem linear : Linear TamarinDyLean.DFact s{plan.length} := linear_of_nodup s{plan.length} (by native_decide)"

end CardTransaction
