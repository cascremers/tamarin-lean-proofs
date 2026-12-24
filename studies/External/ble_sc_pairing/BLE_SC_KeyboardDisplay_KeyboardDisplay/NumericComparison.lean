import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundExclusion
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace BLE_SC_JW_NC_PE_OOB.NumericComparison
open Tamarin.Semantics GroundExecution
open BLE_SC_JW_NC_PE_OOB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := BLE_SC_JW_NC_PE_OOB.deep

theorem signatureOK : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem distinctFreeMessages (a b : Message) (ha : TamarinDyLean.freeMessage sourceTheory.sig a = true)
    (hb : TamarinDyLean.freeMessage sourceTheory.sig b = true) (different : a ≠ b) :
    Msg.cls sourceTheory.sig.equations a ≠ Msg.cls sourceTheory.sig.equations b :=
  fun eq => different (TamarinDyLean.freeMessage_injective signatureOK (by decide) ha hb eq)

private def m0 : Value sourceTheory.sig := .pub "KeyboardDisplay"
private def m1 : Value sourceTheory.sig := .pub "1"
private def m2 : Value sourceTheory.sig := .fresh 2
private def m3 : Value sourceTheory.sig := .pub "0"
private def m4 : Value sourceTheory.sig := .app "pair" [m3, m3] (by decide)
private def m5 : Value sourceTheory.sig := .pub "Responder"
private def m6 : Value sourceTheory.sig := .app "pair" [m5, m2] (by decide)
private def m7 : Value sourceTheory.sig := .pub "Initiator"
private def m8 : Value sourceTheory.sig := .fresh 0
private def m9 : Value sourceTheory.sig := .pub "Req"
private def m10 : Value sourceTheory.sig := .pub "16"
private def m11 : Value sourceTheory.sig := .app "pair" [m1, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m3, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m0, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m9, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m7, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m2, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m8, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "response"
private def m19 : Value sourceTheory.sig := .app "pair" [m18, m13] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m8, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m2, m20] (by decide)
private def m22 : Value sourceTheory.sig := .pub "g"
private def m23 : Value sourceTheory.sig := .fresh 1
private def m24 : Value sourceTheory.sig := .app "exp" [m22, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m2, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m8, m25] (by decide)
private def m27 : Value sourceTheory.sig := .fresh 3
private def m28 : Value sourceTheory.sig := .app "exp" [m22, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m8, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m2, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "mult" [m23, m27] (by decide)
private def m32 : Value sourceTheory.sig := .app "exp" [m22, m31] (by decide)
private def m33 : Value sourceTheory.sig := .fresh 4
private def m34 : Value sourceTheory.sig := .app "f4" [m28, m24, m33, m3] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m8, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m2, m35] (by decide)
private def m37 : Value sourceTheory.sig := .fresh 5
private def m38 : Value sourceTheory.sig := .app "pair" [m2, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m8, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m8, m33] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m2, m40] (by decide)
private def m42 : Value sourceTheory.sig := .pub "User"
private def m43 : Value sourceTheory.sig := .pub "Device"
private def m44 : Value sourceTheory.sig := .pub "DisplayConfirm"
private def m45 : Value sourceTheory.sig := .app "g2" [m24, m28, m37, m33] (by decide)
private def m46 : Value sourceTheory.sig := .pub "Confirm"
private def m47 : Value sourceTheory.sig := .pub "T"
private def m48 : Value sourceTheory.sig := .app "pair" [m17, m21] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m45, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "h" [m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "f5" [m32, m37, m33, m8, m2] (by decide)
private def m52 : Value sourceTheory.sig := .app "fst" [m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "f6" [m52, m37, m33, m3, m0, m8, m2] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m2, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m8, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "f6" [m52, m33, m37, m3, m0, m2, m8] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m8, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m2, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "snd" [m51] (by decide)
private def m60 : Value sourceTheory.sig := .app "resize" [m59, m10] (by decide)

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

/-- A Numeric Comparison session with two KeyboardDisplay devices, OOB disabled, and mutual MITM protection. -/
def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    -- Init_InitDevice
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("MacAdd", 0), ("skI", 1)],
      publicNames := [("D", "Initiator")] },
    fresh sourceTheory 2,
    fresh sourceTheory 3,
    -- Init_ResDevice
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
      fresh := [("MacAdd", 2), ("skR", 3)],
      publicNames := [("D", "Responder")] },
    -- Init_User
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
      publicNames := [("User", "User")] },
    -- Advertising
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
      fresh := [("skR", 3)],
      messages := [("IOCapabilityR", m0), ("MITMR", m1), ("MacAddR", m2), ("OOBCapabilityR", m4), ("ResD", m5)] },
    observe sourceTheory m6,
    send sourceTheory m6,
    -- Scan
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
      fresh := [("skI", 1)],
      messages := [("IOCapabilityI", m0), ("InitD", m7), ("MITMI", m1), ("MacAddI", m8), ("MacAddR", m2), ("OOBCapabilityI", m4), ("ResD", m5)] },
    -- InitDRequest
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
      fresh := [("skI", 1)],
      messages := [("IOCapabilityI", m0), ("InitD", m7), ("MITMI", m1), ("MacAddI", m8), ("MacAddR", m2), ("ResD", m5)] },
    observe sourceTheory m17,
    send sourceTheory m17,
    -- ResDSResponse
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
      fresh := [("skR", 3)],
      messages := [("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("KeySizeInit", m10), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("OOBCapabilityR", m4), ("OOBflagI", m3), ("ResD", m5)] },
    observe sourceTheory m21,
    send sourceTheory m21,
    -- InitDStartPairing
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
      fresh := [("skI", 1)],
      messages := [("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("KeySizeRes", m10), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("OOBflagI", m3), ("OOBflagR", m3), ("ResD", m5), ("request", m17)] },
    -- InitDSendDH
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("skI", 1)],
      messages := [("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("OOBflagI", m3), ("OOBflagR", m3)] },
    observe sourceTheory m26,
    send sourceTheory m26,
    -- ResDRecDHSendDH
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("skR", 3)],
      messages := [("DHpkI", m24), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("OOBflagI", m3), ("OOBflagR", m3), ("ResD", m5)] },
    observe sourceTheory m30,
    send sourceTheory m30,
    -- InitDRevDH
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      fresh := [("skI", 1)],
      messages := [("DHpkR", m28), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("OOBflagI", m3), ("OOBflagR", m3)] },
    fresh sourceTheory 4,
    -- NC_ResDCommitment_KeyboardDisplay_KeyboardDisplay
    GroundBindings.protocolStep sourceTheory 54 (by decide) {
      fresh := [("Nb", 4), ("skR", 3)],
      messages := [("DHKeyR", m32), ("DHpkI", m24), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("ResD", m5)] },
    observe sourceTheory m36,
    construct sourceTheory "snd" [m36] (by decide +kernel),
    construct sourceTheory "snd" [m35] (by decide +kernel),
    fresh sourceTheory 5,
    send sourceTheory m34,
    -- NC_InitDSendNonce_KeyboardDisplay_KeyboardDisplay
    GroundBindings.protocolStep sourceTheory 58 (by decide) {
      fresh := [("Na", 5), ("skI", 1)],
      messages := [("Cb", m34), ("DHKeyI", m32), ("DHpkR", m28), ("InitD", m7), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2)] },
    observe sourceTheory m39,
    send sourceTheory m39,
    -- NC_ResDSendNonceDisplay
    GroundBindings.protocolStep sourceTheory 59 (by decide) {
      fresh := [("Nb", 4), ("skR", 3)],
      messages := [("DHKeyR", m32), ("DHpkI", m24), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Na", m37), ("OOBflagI", m3), ("OOBflagR", m3), ("ResD", m5), ("ra", m3), ("rb", m3)],
      publicNames := [("User", "User")] },
    observe sourceTheory m41,
    send sourceTheory m41,
    -- NC_InitCheckDisplay
    GroundBindings.protocolStep sourceTheory 60 (by decide) {
      fresh := [("Na", 5), ("skI", 1)],
      messages := [("Cb", m34), ("DHKeyI", m32), ("DHpkR", m28), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Nb", m33), ("OOBflagI", m3), ("OOBflagR", m3), ("ra", m3), ("rb", m3)],
      publicNames := [("User", "User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m5), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m45)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m5), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m45)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m7), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m45)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m7), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m45)] },
    -- User_NC
    GroundBindings.protocolStep sourceTheory 112 (by decide) {
      messages := [("D1", m7), ("D2", m5), ("User", m42), ("m", m45)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m42), ("B", m7), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m42), ("B", m7), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m42), ("B", m5), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m42), ("B", m5), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- NC_ResDReDisplay
    GroundBindings.protocolStep sourceTheory 61 (by decide) {
      fresh := [("Nb", 4), ("skR", 3)],
      messages := [("DHKeyR", m32), ("DHpkI", m24), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Na", m37), ("OOBflagI", m3), ("OOBflagR", m3), ("ResD", m5), ("ra", m3), ("rb", m3), ("request", m17), ("response", m21)],
      publicNames := [("User", "User")] },
    -- NC_InitDReDisplay
    GroundBindings.protocolStep sourceTheory 62 (by decide) {
      fresh := [("Na", 5), ("skI", 1)],
      messages := [("DHKeyI", m32), ("DHpkR", m28), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Nb", m33), ("OOBflagI", m3), ("OOBflagR", m3), ("ra", m3), ("rb", m3), ("request", m17), ("response", m21)],
      publicNames := [("User", "User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m5), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m50)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m5), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m50)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m7), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m50)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m7), ("B", m42), ("ReceiveType", m42), ("SendType", m43), ("channelname", m44), ("m", m50)] },
    -- User_NC
    GroundBindings.protocolStep sourceTheory 112 (by decide) {
      messages := [("D1", m7), ("D2", m5), ("User", m42), ("m", m50)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m42), ("B", m7), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m42), ("B", m7), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
      messages := [("A", m42), ("B", m5), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
      messages := [("A", m42), ("B", m5), ("ReceiveType", m43), ("SendType", m42), ("channelname", m46), ("m", m47)] },
    -- NC_ResDOK
    GroundBindings.protocolStep sourceTheory 63 (by decide) {
      fresh := [("Nb", 4), ("skR", 3)],
      messages := [("DHKeyR", m32), ("DHpkI", m24), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Na", m37), ("OOBflagI", m3), ("OOBflagR", m3), ("ResD", m5), ("ra", m3), ("rb", m3)],
      publicNames := [("User", "User")] },
    -- NC_InitDOk
    GroundBindings.protocolStep sourceTheory 64 (by decide) {
      fresh := [("Na", 5), ("skI", 1)],
      messages := [("DHKeyI", m32), ("DHpkR", m28), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Nb", m33), ("OOBflagI", m3), ("OOBflagR", m3), ("ra", m3), ("rb", m3)],
      publicNames := [("User", "User")] },
    -- InitDSendEa
    GroundBindings.protocolStep sourceTheory 127 (by decide) {
      fresh := [("Na", 5), ("skI", 1)],
      messages := [("DHKeyI", m32), ("DHpkR", m28), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("KeySizeRes", m10), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Nb", m33), ("OOBflagI", m3), ("OOBflagR", m3), ("ra", m3), ("rb", m3)] },
    observe sourceTheory m55,
    send sourceTheory m55,
    -- ResDSendEb
    GroundBindings.protocolStep sourceTheory 128 (by decide) {
      fresh := [("Nb", 4), ("skR", 3)],
      messages := [("DHKeyR", m32), ("DHpkI", m24), ("Ea", m53), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("KeySizeInit", m10), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("Na", m37), ("OOBflagI", m3), ("OOBflagR", m3), ("ResD", m5), ("ra", m3), ("rb", m3)] },
    observe sourceTheory m58,
    send sourceTheory m58,
    -- InitDCheck
    GroundBindings.protocolStep sourceTheory 129 (by decide) {
      fresh := [("Na", 5), ("skI", 1)],
      messages := [("DHKeyI", m32), ("DHpkR", m28), ("Eb", m56), ("IOCapabilityI", m0), ("IOCapabilityR", m0), ("InitD", m7), ("LTKI", m60), ("MITMI", m1), ("MITMR", m1), ("MacAddI", m8), ("MacAddR", m2), ("MacKeyI", m52), ("Nb", m33), ("OOBflagI", m3), ("OOBflagR", m3), ("ra", m3), ("rb", m3)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_AFResDOnlyOneThread {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AFResDOnlyOneThread" xs q) :
    (q = 15 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(15, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 11 ∧ xs = [cls m7.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m7.term, m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OneInitOneResD {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneInitOneResD" xs q) :
    (q = 11 ∧ xs = [cls m7.term, cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m7.term, m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneInit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneInit" xs q) :
    (q = 3 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(3, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneRes {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneRes" xs q) :
    (q = 6 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(6, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneUser {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneUser" xs q) :
    (q = 7 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Unique {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Unique" xs q) :
    (q = 3 ∧ xs = [cls m7.term]) ∨
    (q = 6 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(3, [m7.term]), (6, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem law_OnlyoneInit : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneInit.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneInit" [] time_i) ∧ (observed "OnlyoneInit" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyoneInit h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyoneInit h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OnlyoneRes : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneRes.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneRes" [] time_i) ∧ (observed "OnlyoneRes" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyoneRes h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyoneRes h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OnlyoneInitInOOB : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneInitInOOB.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneInitInOOB" [cls msg_x] time_i) ∧ (observed "OnlyoneInitInOOB" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_OnlyoneResInOOB : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneResInOOB.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneResInOOB" [cls msg_x] time_i) ∧ (observed "OnlyoneResInOOB" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

private theorem law_OneInitOneResD : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OneInitOneResD.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (msg_z : Message), InDomain sourceTheory.sig .msg msg_z → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OneInitOneResD" [cls msg_x, cls msg_y] time_i) ∧ (observed "OneInitOneResD" [cls msg_x, cls msg_z] time_j)) → ((time_i = time_j) ∧ (EqE sourceTheory.sig.equations msg_y msg_z))))))))
  intro msg_x _ msg_y _ msg_z _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OneInitOneResD h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OneInitOneResD h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_ResDOnlyOneThread : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.ResDOnlyOneThread.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "AFResDOnlyOneThread" [] time_i) ∧ (observed "AFResDOnlyOneThread" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_AFResDOnlyOneThread h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_AFResDOnlyOneThread h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_OOBCapToOOBFlagInitD : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OOBCapToOOBFlagInitD.deep := by
  intro θ _ i j h
  exact (absentArgs signatureOK rfl witness "ResDOOBOut" [.pub "1".toUTF8] (by decide +kernel) h.1).elim

private theorem law_OOBCapToOOBFlagResD : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OOBCapToOOBFlagResD.deep := by
  intro θ _ i j h
  exact (absentArgs signatureOK rfl witness "InitDOOBOut" [.pub "1".toUTF8] (by decide +kernel) h.1).elim

private theorem law_NoMITMSetJW : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.NoMITMSetJW.deep := by
  intro θ _ i j h
  exact (absentArgs signatureOK rfl witness "AFMITMI" [.pub "0".toUTF8] (by decide +kernel) h.1).elim

private theorem law_OnlyoneUser : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneUser.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneUser" [] time_i) ∧ (observed "OnlyoneUser" [] time_j)) → (time_i = time_j))))
  intro time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_OnlyoneUser h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_OnlyoneUser h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.Equality.deep := by
  intro θ _ x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro msg_x _ time_i
  rintro h0
  have rows_h0 := possibilities_Neq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m7.term ≠ cls m5.term :=
    distinctFreeMessages m7.term m5.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_unique : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.unique.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Unique" [cls msg_x] time_i) ∧ (observed "Unique" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro msg_x _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Unique h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Unique h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m7.term ≠ cls m5.term :=
    distinctFreeMessages m7.term m5.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness) (by decide +kernel) (by decide +kernel) (TamarinDyLean.fresh_cls_inj signatureOK), ?_⟩
  intro r hr
  change r ∈ [BLE_SC_JW_NC_PE_OOB.OnlyoneInit.deep, BLE_SC_JW_NC_PE_OOB.OnlyoneRes.deep, BLE_SC_JW_NC_PE_OOB.OnlyoneInitInOOB.deep, BLE_SC_JW_NC_PE_OOB.OnlyoneResInOOB.deep, BLE_SC_JW_NC_PE_OOB.OneInitOneResD.deep, BLE_SC_JW_NC_PE_OOB.ResDOnlyOneThread.deep, BLE_SC_JW_NC_PE_OOB.OOBCapToOOBFlagInitD.deep, BLE_SC_JW_NC_PE_OOB.OOBCapToOOBFlagResD.deep, BLE_SC_JW_NC_PE_OOB.NoMITMSetJW.deep, BLE_SC_JW_NC_PE_OOB.OnlyoneUser.deep, BLE_SC_JW_NC_PE_OOB.Equality.deep, BLE_SC_JW_NC_PE_OOB.Inequality.deep, BLE_SC_JW_NC_PE_OOB.unique.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_OnlyoneInit
  · exact law_OnlyoneRes
  · exact law_OnlyoneInitInOOB
  · exact law_OnlyoneResInOOB
  · exact law_OneInitOneResD
  · exact law_ResDOnlyOneThread
  · exact law_OOBCapToOOBFlagInitD
  · exact law_OOBCapToOOBFlagResD
  · exact law_NoMITMSetJW
  · exact law_OnlyoneUser
  · exact law_Equality
  · exact law_Inequality
  · exact law_unique

end BLE_SC_JW_NC_PE_OOB.NumericComparison
