import TamarinDyLean.Replay.Semantics

/-!
MITM attacks against the `NoLocalAuth` C8 card-payment models (FM 2024).
Because the terminal performs no local authentication of the card's DH share or
certificates, the attacker establishes independent session keys with the card
(`QT = g`) and the terminal (`blindedQC = g`), decrypting the card's protected
records and forging either an offline TC cryptogram (`#card_offline_attack`,
refuting `auth_to_terminal*`, `issuer_accepts*`, and `relay_resistance`) or an
online `NoCopyIAD` IAD field (`#card_online_attack`, refuting
`auth_to_issuer_minimal`, `auth_to_terminal_minimal`, and `relay_resistance`).
-/

namespace CardAttack
open Tamarin Tamarin.Semantics TamarinDyLean.Replay

private def tup : List GTerm → GTerm
  | [] => .pub ""
  | [a] => a
  | a :: b :: xs => .app "pair" [a, tup (b :: xs)]

private def msgs (xs : List (String × GTerm)) : Bindings :=
  xs.map fun (name, value) => (⟨name, .msg⟩, value)

/-- Shared setup terms for both offline and online `NoLocalAuth` attacks. -/
private structure SetupData where
  ca : GTerm
  issuer : GTerm
  terminal : GTerm
  amount : GTerm
  atc : GTerm
  skCA : GTerm
  skIssuer : GTerm
  pan : GTerm
  expiry : GTerm
  masterKey : GTerm
  dc : GTerm
  pin : GTerm
  aip : GTerm
  pkCA : GTerm
  pkIssuer : GTerm
  sign1 : GTerm
  sign2 : GTerm
  certIssuer : GTerm
  qc : GTerm
  sda : GTerm
  sign4 : GTerm
  cert : GTerm
  protectedRecords : GTerm
  unprotectedRecords : GTerm
  pubs : Bindings
  baseFresh : Bindings

private def mkSetup (iad : String) : SetupData :=
  let ca : GTerm := .pub "$CA"
  let issuer : GTerm := .pub "$Issuer"
  let terminal : GTerm := .pub "$Terminal"
  let amount : GTerm := .pub "$amount"
  let atc : GTerm := .fresh 2
  let skCA : GTerm := .fresh 6
  let skIssuer : GTerm := .fresh 11
  let pan : GTerm := .fresh 19
  let expiry : GTerm := .fresh 20
  let masterKey : GTerm := .fresh 21
  let dc : GTerm := .fresh 29
  let pin : GTerm := .fresh 36
  let aip := tup [.pub "NoLocalAuth", .pub iad]
  let pkCA : GTerm := .app "pk" [skCA]
  let pkIssuer : GTerm := .app "pk" [skIssuer]
  let sign1 : GTerm := .app "sign" [tup [.pub "01", ca, pkCA, ca], skCA]
  let issuerData := tup [.pub "02", issuer, pkIssuer, ca]
  let sign2 : GTerm := .app "sign" [issuerData, skCA]
  let certIssuer := tup [issuerData, sign2]
  let qc : GTerm := .app "exp" [.app "g" [], dc]
  let sda : GTerm := .app "h" [tup [pan, expiry, aip]]
  let cardData := tup [.pub "14", sda, qc]
  let sign4 : GTerm := .app "sign" [cardData, skIssuer]
  let cert := tup [cardData, sign4]
  let protectedRecords := tup [pan, expiry, cert]
  let unprotectedRecords := tup [ca, certIssuer]
  let pubs : Bindings := [("amount", amount), ("CA", ca), ("Issuer", issuer),
    ("Terminal", terminal)].map fun (n, v) => (⟨n, .pub⟩, v)
  let baseFresh : Bindings := [("ATC", atc), ("privkCA", skCA), ("privkIssuer", skIssuer),
    ("PAN", pan), ("expDate", expiry), ("MK", masterKey), ("dC", dc), ("PIN", pin)].map
    fun (n, v) => (⟨n, .fresh⟩, v)
  { ca, issuer, terminal, amount, atc, skCA, skIssuer, pan, expiry, masterKey, dc, pin,
    aip, pkCA, pkIssuer, sign1, sign2, certIssuer, qc, sda, sign4, cert,
    protectedRecords, unprotectedRecords, pubs, baseFresh }

structure Witness where
  cardBindings : Bindings
  termBindings : Bindings
  pinBindings : Bindings
  reqBindings : Bindings
  respBindings : Bindings
  inputs : List (Nat × GTerm)

def offlineWitness (iad cvmStr amountStr : String) : Witness :=
  let s := mkSetup iad
  let rC : GTerm := .fresh 43
  let drreC : GTerm := .fresh 49
  let dT : GTerm := .fresh 58
  let un : GTerm := .fresh 67
  let channel : GTerm := .fresh 87
  let zC : GTerm := .app "exp" [.app "g" [], .app "mult" [s.dc, rC]]
  let skcC : GTerm := .app "KDF_SKc" [zC]
  let skiC : GTerm := .app "KDF_SKi" [zC]
  let qtT : GTerm := .app "exp" [.app "g" [], dT]
  let skcT : GTerm := .app "KDF_SKc" [qtT]
  let skiT : GTerm := .app "KDF_SKi" [qtT]
  let cvm : GTerm := .pub cvmStr
  let cid : GTerm := .pub "TC"
  let drreT : GTerm := .pub "drre"
  let x := tup [s.amount, .pub "Switzerland", .pub "TVR", .pub "CHF", .pub "YYMMDD",
    .pub "Purchase", un, cvm, cvm]
  let iadVal : GTerm := .pub "IAD"
  let ac : GTerm := .pub "fake_ac"
  let iadMac : GTerm := .app "MAC" [skiT, tup [.pub "0000", x, un, drreT, cid, s.atc, cvm, iadVal, s.sda]]
  let eda : GTerm := .app "MAC" [skiT, tup [.pub "0000", ac, iadMac]]
  let copied := iad == "CopyIAD"
  let tiad := if copied then tup [iadVal, iadMac] else iadVal
  let tx := tup [s.pan, s.aip, cvm, x, s.atc, ac, tiad, .pub "C8"]
  let commonBase := s.pubs ++ s.baseFresh ++ [
      (⟨"r", .fresh⟩, rC), (⟨"DRRE", .fresh⟩, drreC), (⟨"dT", .fresh⟩, dT),
      (⟨"UN", .fresh⟩, un), (⟨"channelID", .fresh⟩, channel)
    ] ++ msgs [
      ("AC", ac), ("AID", .pub "C8"), ("AIP", s.aip), ("AIP_Data1", .pub "NoLocalAuth"),
      ("AIP_Data2", .pub iad), ("ATC", s.atc), ("CID", cid), ("CVM", cvm), ("CVM2", cvm),
      ("CVMR", cvm), ("Cert", s.cert), ("Data1", .pub "NoLocalAuth"), ("Data2", .pub iad),
      ("IAD", iadVal), ("IAD_MAC", iadMac), ("IAD_terminal", tiad), ("PIN", s.pin),
      ("QC", s.qc), ("QT", .app "g" []), ("SDA_Hash", s.sda), ("TRMD", cvm),
      ("TRRE", .pub "un"), ("TVR", .pub "TVR"), ("UN", un), ("X", x), ("acType", cid),
      ("amount", s.amount), ("blindedQC", .app "g" []), ("certIssuer", s.certIssuer),
      ("channelID", channel), ("country", .pub "Switzerland"), ("currecy", .pub "CHF"),
      ("currency", .pub "CHF"), ("dC", s.dc), ("dT", dT), ("date", .pub "YYMMDD"),
      ("encPIN", .pub "Null"), ("expDate", s.expiry), ("futherData", .pub "NoLocalAuth"),
      ("protectedRecords", s.protectedRecords), ("pubkCA", s.pkCA),
      ("pubkIssuer", s.pkIssuer), ("r", .pub "r"), ("sign1", s.sign1), ("sign2", s.sign2),
      ("sign4", s.sign4), ("transaction", tx), ("type", .pub "Purchase"),
      ("unprotectedRecords", s.unprotectedRecords), ("value", .pub amountStr)
    ]
  let cardBindings := msgs [("DRRE", drreC), ("SKc", skcC), ("SKi", skiC)] ++ commonBase
  let termBindings := msgs [("DRRE", drreT), ("SKc", skcT), ("SKi", skiT)] ++ commonBase
  let pinBindings := msgs [("CVM", .pub "OnlinePIN")] ++ commonBase
  let reqBindings := msgs [("S", s.terminal), ("R", s.issuer),
    ("channelID", tup [channel, .pub "1"]), ("msg", tup [tx, .pub "Null"])]
  let inputs := [
    (5, s.aip),
    (9, tup [.pub "GET_PROCESSING_OPTIONS", .app "g" []]),
    (11, tup [.pub "EXCHANGE_RELAY_RESISTANCE_DATA", .pub "un"]),
    (13, tup [.pub "READ_RECORD", .pub "AFL"]),
    (16, tup [s.aip, .pub "AFL", .app "g" [], .app "senc" [tup [.pub "CMC", .pub "r"], skcT]]),
    (19, tup [drreT, .pub "Timing_Data"]),
    (21, tup [.app "senc" [s.protectedRecords, skcT], s.unprotectedRecords]),
    (23, tup [cid, cvm]),
    (25, tup [cid, s.atc, cvm, ac, iadVal, eda])
  ]
  { cardBindings, termBindings, pinBindings, reqBindings, respBindings := [], inputs }

def onlineWitness (cvmStr amountStr : String) : Witness :=
  let s := mkSetup "NoCopyIAD"
  let rC : GTerm := .fresh 43
  let dT : GTerm := .fresh 47
  let un : GTerm := .fresh 56
  let drreC : GTerm := .fresh 67
  let channel : GTerm := .fresh 91
  let zC : GTerm := .app "exp" [.app "g" [], .app "mult" [s.dc, rC]]
  let skcC : GTerm := .app "KDF_SKc" [zC]
  let skiC : GTerm := .app "KDF_SKi" [zC]
  let qtT : GTerm := .app "exp" [.app "g" [], dT]
  let skcT : GTerm := .app "KDF_SKc" [qtT]
  let skiT : GTerm := .app "KDF_SKi" [qtT]
  let cvm : GTerm := .pub cvmStr
  let cid : GTerm := .pub "ARQC"
  let drreT : GTerm := .pub "drre"
  let x := tup [s.amount, .pub "Switzerland", .pub "TVR", .pub "CHF", .pub "YYMMDD",
    .pub "Purchase", un, cvm, cvm]
  let ik : GTerm := .app "f" [s.masterKey, s.atc]
  let ac : GTerm := .app "MAC" [ik, tup [x, s.aip, s.atc, .pub "0000"]]
  let fakeIad : GTerm := .pub "fake_iad"
  let iadMac : GTerm := .app "MAC" [skiT, tup [.pub "0000", x, un, drreT, cid, s.atc, cvm, fakeIad, s.sda]]
  let eda : GTerm := .app "MAC" [skiT, tup [.pub "0000", ac, iadMac]]
  let tx := tup [s.pan, s.aip, cvm, x, s.atc, ac, fakeIad, .pub "C8"]
  let enc : GTerm := if cvmStr == "OnlinePIN" then .app "aenc" [s.pin, s.pkIssuer] else .pub "Null"
  let arpc : GTerm := .app "MAC_arpc" [ik, .app "xor" [ac, .app "p8" [.pub "ARC"]]]
  let commonBase := s.pubs ++ s.baseFresh ++ [
      (⟨"r", .fresh⟩, rC), (⟨"dT", .fresh⟩, dT), (⟨"UN", .fresh⟩, un),
      (⟨"DRRE", .fresh⟩, drreC), (⟨"channelID", .fresh⟩, channel)
    ] ++ msgs [
      ("AC", ac), ("AID", .pub "C8"), ("AIP", s.aip), ("AIP_Data1", .pub "NoLocalAuth"),
      ("AIP_Data2", .pub "NoCopyIAD"), ("ARPC", arpc), ("ATC", s.atc), ("CID", cid),
      ("CVM", cvm), ("CVM2", cvm), ("CVMR", cvm), ("Cert", s.cert),
      ("Data1", .pub "NoLocalAuth"), ("Data2", .pub "NoCopyIAD"),
      ("IAD", fakeIad), ("IAD_terminal", fakeIad), ("PIN", s.pin),
      ("QC", s.qc), ("QT", .app "g" []), ("SDA_Hash", s.sda), ("TRMD", cvm),
      ("TRRE", un), ("TVR", .pub "TVR"), ("UN", un), ("X", x), ("acType", cid),
      ("amount", s.amount), ("blindedQC", .app "g" []), ("certIssuer", s.certIssuer),
      ("channelID", channel), ("country", .pub "Switzerland"), ("currecy", .pub "CHF"),
      ("currency", .pub "CHF"), ("dC", s.dc), ("dT", dT), ("date", .pub "YYMMDD"),
      ("encPIN", enc), ("expDate", s.expiry),
      ("protectedRecords", s.protectedRecords), ("pubkCA", s.pkCA),
      ("pubkIssuer", s.pkIssuer), ("r", .pub "r"), ("sign1", s.sign1), ("sign2", s.sign2),
      ("sign4", s.sign4), ("transaction", tx), ("type", .pub "Purchase"),
      ("unprotectedRecords", s.unprotectedRecords), ("value", .pub amountStr)
    ]
  let cardBindings := msgs [("DRRE", drreC), ("SKc", skcC), ("SKi", skiC)] ++ commonBase
  let termBindings := msgs [("DRRE", drreT), ("SKc", skcT), ("SKi", skiT)] ++ commonBase
  let pinBindings := msgs [("CVM", .pub "OnlinePIN")] ++ commonBase
  let reqBindings := msgs [("S", s.terminal), ("R", s.issuer),
    ("channelID", tup [channel, .pub "1"]), ("msg", tup [tx, enc])]
  let respBindings := msgs [("S", s.issuer), ("R", s.terminal),
    ("channelID", tup [channel, .pub "2"]), ("msg", tup [.pub "ARC", arpc])]
  let inputs := [
    (5, s.aip),
    (9, tup [.pub "GET_PROCESSING_OPTIONS", .app "g" []]),
    (12, tup [s.aip, .pub "AFL", .app "g" [], .app "senc" [tup [.pub "CMC", .pub "r"], skcT]]),
    (15, tup [drreT, .pub "Timing_Data"]),
    (17, tup [.pub "EXCHANGE_RELAY_RESISTANCE_DATA", un]),
    (19, tup [.pub "READ_RECORD", .pub "AFL"]),
    (21, tup [.app "senc" [s.protectedRecords, skcT], s.unprotectedRecords]),
    (23, tup [cid, cvm]),
    (25, tup [.pub "GENERATE_AC", cid, x]),
    (27, tup [cid, s.atc, cvm, ac, fakeIad, eda])
  ]
  { cardBindings, termBindings, pinBindings, reqBindings, respBindings, inputs }

def Witness.offlineBind (w : Witness) : Nat → Bindings
  | 8 => w.pinBindings
  | 10 | 12 | 14 => w.cardBindings
  | 30 => w.reqBindings
  | _ => w.termBindings

def Witness.onlineBind (w : Witness) : Nat → Bindings
  | 8 => w.pinBindings
  | 10 | 18 | 20 | 26 => w.cardBindings
  | 31 => w.reqBindings
  | 35 => w.respBindings
  | _ => w.termBindings

def Witness.input (w : Witness) (i : Nat) : GTerm := (w.inputs.lookup i).getD (.pub "")

end CardAttack

namespace CardAttack
open Lean Elab Command

private inductive Step where
  | rule (name : String) (index : Nat) (sources : List Nat)
  | send (deriv : String)

private def emit (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s "<card-attack>" with
  | .error e => throwError "could not parse card attack step: {e}"
  | .ok stx => elabCommand stx

private def offlineSteps (iad cvm amount : String) : List Step :=
  let copy := iad == "CopyIAD"
  let skcC := ".app \"KDF_SKc\" [.app \"fst\" [.app \"snd\" [.app \"snd\" [.sent 46]]]]"
  let skcT := ".app \"KDF_SKc\" [.app \"snd\" [.sent 62]]"
  let skiT := ".app \"KDF_SKi\" [.app \"snd\" [.sent 62]]"
  let decRec := s!".app \"sdec\" [.app \"fst\" [.sent 57], {skcC}]"
  let sda := s!".app \"h\" [.app \"pair\" [.app \"fst\" [{decRec}], .app \"pair\" [.app \"fst\" [.app \"snd\" [{decRec}]], .app \"pair\" [.pub \"NoLocalAuth\", .pub {repr iad}]]]]"
  let iadMac := s!".app \"MAC\" [{skiT}, .app \"pair\" [.pub \"0000\", .app \"pair\" [.app \"snd\" [.app \"snd\" [.sent 84]], .app \"pair\" [.app \"snd\" [.sent 70], .app \"pair\" [.pub \"drre\", .app \"pair\" [.pub \"TC\", .app \"pair\" [.sent 5, .app \"pair\" [.pub {repr cvm}, .app \"pair\" [.pub \"IAD\", {sda}]]]]]]]]]"
  let eda := s!".app \"MAC\" [{skiT}, .app \"pair\" [.pub \"0000\", .app \"pair\" [.pub \"fake_ac\", {iadMac}]]]"
  let acMsg := s!".app \"pair\" [.pub \"TC\", .app \"pair\" [.sent 5, .app \"pair\" [.pub {repr cvm}, .app \"pair\" [.pub \"fake_ac\", .app \"pair\" [.pub \"IAD\", {eda}]]]]]"
  [ .rule ("Generate_Amount_" ++ amount) (if amount == "Low" then 1 else 2) [],
    .rule "Generate_ATC" 3 [],
    .rule "Create_CA" 4 [],
    .rule "Create_Issuer" 5 [8],
    .send s!".app \"pair\" [.pub \"NoLocalAuth\", .pub {repr iad}]",
    .rule "Create_Card_C8" 12 [13, 14, 15, 18],
    .rule "Set_Records_C8" 13 [27, 23, 24, 26, 13],
    .rule "Set_PIN" 11 [28],
    .send ".app \"pair\" [.pub \"GET_PROCESSING_OPTIONS\", .app \"g\" []]",
    .rule "Card_Responds_To_GPO_C8" 15 [42, 23, 24, 4, 31],
    .send ".app \"pair\" [.pub \"EXCHANGE_RELAY_RESISTANCE_DATA\", .pub \"un\"]",
    .rule "Card_Responds_To_RRP_C8" 18 [45, 48],
    .send ".app \"pair\" [.pub \"READ_RECORD\", .pub \"AFL\"]",
    .rule "Card_Responds_To_ReadRecord_C8" 20 [51, 23, 32, 33, 54],
    .rule "Terminal_Sends_GPO_C8" 14 [],
    .send s!".app \"pair\" [.app \"pair\" [.pub \"NoLocalAuth\", .pub {repr iad}], .app \"pair\" [.pub \"AFL\", .app \"pair\" [.app \"g\" [], .app \"senc\" [.app \"pair\" [.pub \"CMC\", .pub \"r\"], {skcT}]]]]",
    .rule "Terminal_Receives_GPO_Respondse_C8" 16 [64, 60],
    .rule "Terminal_Sends_RRP_C8" 17 [66],
    .send ".app \"pair\" [.pub \"drre\", .pub \"Timing_Data\"]",
    .rule "Terminal_Sends_ReadRecord_C8" 19 [69, 72],
    .send s!".app \"pair\" [.app \"senc\" [{decRec}, {skcT}], .app \"snd\" [.sent 57]]",
    .rule "Terminal_Receives_Records_NoLocalAuth_C8" 22 [74, 77, 15, 9],
    .send s!".app \"pair\" [.pub \"TC\", .pub {repr cvm}]",
    .rule "Terminal_Sends_GenerateAC_C8" 23 [79, 1, 81],
    .send acMsg,
    .rule ("Terminal_Receives_AC_" ++ iad ++ "_C8") (if copy then 26 else 27) [83, 86, 1],
    .rule ("Terminal_Processes_CVM_" ++ cvm ++ "_C8") (if cvm == "NoCVM" then 28 else 30) [89],
    .rule "Terminal_Sends_Transaction_to_Issuer_C8" 31 [91],
    .rule "Terminal_Commits_TC_C8" 33 [93],
    .rule "Terminal_Issuer_Network" 0 [94],
    .rule ("Issuer_Receives_AC_" ++ iad ++ "_Failed") (if copy then 36 else 37) [97, 25] ]

private def onlineSteps (cvm amount : String) (offlineAllowed : Bool) : List Step :=
  let pin := cvm == "OnlinePIN"
  let firstIssuer := if offlineAllowed then 34 else 33
  let sendRule := if offlineAllowed then "Terminal_Sends_Transaction_to_Issuer_C8"
    else "Terminal_Requests_Online_Authz_C8"
  let skcC := ".app \"KDF_SKc\" [.app \"fst\" [.app \"snd\" [.app \"snd\" [.sent 46]]]]"
  let skcT := ".app \"KDF_SKc\" [.app \"snd\" [.sent 51]]"
  let skiT := ".app \"KDF_SKi\" [.app \"snd\" [.sent 51]]"
  let decRec := s!".app \"sdec\" [.app \"fst\" [.sent 75], {skcC}]"
  let sda := s!".app \"h\" [.app \"pair\" [.app \"fst\" [{decRec}], .app \"pair\" [.app \"fst\" [.app \"snd\" [{decRec}]], .app \"pair\" [.pub \"NoLocalAuth\", .pub \"NoCopyIAD\"]]]]"
  let acD := ".app \"fst\" [.app \"snd\" [.app \"snd\" [.app \"snd\" [.sent 88]]]]"
  let iadMac := s!".app \"MAC\" [{skiT}, .app \"pair\" [.pub \"0000\", .app \"pair\" [.app \"snd\" [.app \"snd\" [.sent 84]], .app \"pair\" [.app \"snd\" [.sent 59], .app \"pair\" [.pub \"drre\", .app \"pair\" [.pub \"ARQC\", .app \"pair\" [.sent 5, .app \"pair\" [.pub {repr cvm}, .app \"pair\" [.pub \"fake_iad\", {sda}]]]]]]]]]"
  let eda := s!".app \"MAC\" [{skiT}, .app \"pair\" [.pub \"0000\", .app \"pair\" [{acD}, {iadMac}]]]"
  let acMsg := s!".app \"pair\" [.pub \"ARQC\", .app \"pair\" [.sent 5, .app \"pair\" [.pub {repr cvm}, .app \"pair\" [{acD}, .app \"pair\" [.pub \"fake_iad\", {eda}]]]]]"
  [ .rule ("Generate_Amount_" ++ amount) (if amount == "Low" then 1 else 2) [],
    .rule "Generate_ATC" 3 [],
    .rule "Create_CA" 4 [],
    .rule "Create_Issuer" 5 [8],
    .send ".app \"pair\" [.pub \"NoLocalAuth\", .pub \"NoCopyIAD\"]",
    .rule "Create_Card_C8" 12 [13, 14, 15, 18],
    .rule "Set_Records_C8" 13 [27, 23, 24, 26, 13],
    .rule "Set_PIN" 11 [28],
    .send ".app \"pair\" [.pub \"GET_PROCESSING_OPTIONS\", .app \"g\" []]",
    .rule "Card_Responds_To_GPO_C8" 15 [42, 23, 24, 4, 31],
    .rule "Terminal_Sends_GPO_C8" 14 [],
    .send s!".app \"pair\" [.app \"pair\" [.pub \"NoLocalAuth\", .pub \"NoCopyIAD\"], .app \"pair\" [.pub \"AFL\", .app \"pair\" [.app \"g\" [], .app \"senc\" [.app \"pair\" [.pub \"CMC\", .pub \"r\"], {skcT}]]]]",
    .rule "Terminal_Receives_GPO_Respondse_C8" 16 [53, 49],
    .rule "Terminal_Sends_RRP_C8" 17 [55],
    .send ".app \"pair\" [.pub \"drre\", .pub \"Timing_Data\"]",
    .rule "Terminal_Sends_ReadRecord_C8" 19 [58, 61],
    .send ".sent 59",
    .rule "Card_Responds_To_RRP_C8" 18 [45, 66],
    .send ".app \"pair\" [.pub \"READ_RECORD\", .pub \"AFL\"]",
    .rule "Card_Responds_To_ReadRecord_C8" 20 [69, 23, 32, 33, 72],
    .send s!".app \"pair\" [.app \"senc\" [{decRec}, {skcT}], .app \"snd\" [.sent 75]]",
    .rule "Terminal_Receives_Records_NoLocalAuth_C8" 22 [63, 77, 15, 9],
    .send s!".app \"pair\" [.pub \"ARQC\", .pub {repr cvm}]",
    .rule "Terminal_Sends_GenerateAC_C8" 23 [79, 1, 81],
    .send ".sent 84",
    .rule "Card_Responds_To_GenerateAC_NoCopyIAD_C8" 25 [74, 23, 25, 26, 32, 34, 86],
    .send acMsg,
    .rule "Terminal_Receives_AC_NoCopyIAD_C8" 27 [83, 90, 1],
    .rule ("Terminal_Processes_CVM_" ++ cvm ++ "_C8")
      (if pin then 29 else if cvm == "NoCVM" then 28 else 30)
      (if pin then [93, 39] else [93]),
    .rule sendRule 31 [95],
    .rule "Terminal_Issuer_Network" 0 [98],
    .rule "Issuer_Receives_NoCopyIAD_AC" (firstIssuer + 1) [100, 25, 26],
    .rule (if pin then "Issuer_Processes_CVM_OnlinePIN" else "Issuer_Processes_CVM_NotOnlinePIN")
      (firstIssuer + (if pin then 5 else 4)) (if pin then [102, 13, 38] else [102]),
    .rule "Issuer_Commits" (firstIssuer + 6) [104, 1, 24, 15],
    .rule "Terminal_Issuer_Network" 0 [106],
    .rule "Terminal_Commits_ARQC_C8" 32 [97, 108] ]

private def emitPlan (wExpr bindFn : String) (plan : List Step) : CommandElabM Unit := do
  emit s!"def tx := {wExpr}"
  emit "def s0 : ExecTrace := Trace.empty"
  emit "theorem r0 : s0.Reachable transition := .base"
  for step in plan, i in [0:plan.length] do
    let j := i + 1
    let (input, obligation) ← match step with
      | .rule name index hs => do
        emit s!"def bs{j} := tx.{bindFn} {j}"
        pure (s!"⟨.rule ⟨{index}, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs{j}, {hs})⟩",
          s!"TamarinDyLean.Replay.wf sig {name}.deep bs{j} (by native_decide) (by native_decide)")
      | .send deriv =>
        pure (s!"⟨.isend, (tx.input {j}).eval sig⟩",
          s!"Deriv.sound sig s{i} ({deriv}) _ (by native_decide)")
    emit s!"def i{j} : transition.Input := {input}"
    emit s!"def s{j} : ExecTrace := runStep transition s{i} i{j}"
    emit s!"theorem r{j} : s{j}.Reachable transition := reachable_step r{i} i{j} ({obligation})"
  emit s!"theorem reachable : s{plan.length}.Reachable transition := r{plan.length}"
  emit s!"theorem linear : Linear TamarinDyLean.DFact s{plan.length} := linear_of_nodup s{plan.length} (by native_decide)"

elab "#card_offline_attack " iad:ident cvm:ident amount:ident : command => do
  let iadS := iad.getId.toString
  let cvmS := cvm.getId.toString
  let amtS := amount.getId.toString
  emitPlan s!"CardAttack.offlineWitness {repr iadS} {repr cvmS} {repr amtS}" "offlineBind"
    (offlineSteps iadS cvmS amtS)

elab "#card_online_attack " cvm:ident amount:ident mode:ident : command => do
  let cvmS := cvm.getId.toString
  let amtS := amount.getId.toString
  let both := mode.getId.toString == "both"
  emitPlan s!"CardAttack.onlineWitness {repr cvmS} {repr amtS}" "onlineBind"
    (onlineSteps cvmS amtS both)

end CardAttack
