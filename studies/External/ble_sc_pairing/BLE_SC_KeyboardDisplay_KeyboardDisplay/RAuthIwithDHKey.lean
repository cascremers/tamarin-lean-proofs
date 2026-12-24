import TamarinDyLean.ProtocolProofs.GroundSingle
import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace BLE_SC_JW_NC_PE_OOB.RAuthIwithDHKey
open Tamarin.Semantics GroundExecution
open BLE_SC_JW_NC_PE_OOB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := BLE_SC_JW_NC_PE_OOB.deep

private def m0 : Value sourceTheory.sig := .pub "$D"
private def m1 : Value sourceTheory.sig := .pub "?MacAddR"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "KeyboardDisplay"
private def m4 : Value sourceTheory.sig := .pub "$D.1"
private def m5 : Value sourceTheory.sig := .pub "1"
private def m6 : Value sourceTheory.sig := .fresh 8
private def m7 : Value sourceTheory.sig := .pub "0"
private def m8 : Value sourceTheory.sig := .app "pair" [m7, m7] (by decide)
private def m9 : Value sourceTheory.sig := .fresh 2
private def m10 : Value sourceTheory.sig := .app "pair" [m0, m9] (by decide)
private def m11 : Value sourceTheory.sig := .pub "?MITMI"
private def m12 : Value sourceTheory.sig := .pub "?KeySizeInit"
private def m13 : Value sourceTheory.sig := .app "pair" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .pub "DisplayYesNo"
private def m15 : Value sourceTheory.sig := .app "pair" [m7, m13] (by decide)
private def m16 : Value sourceTheory.sig := .pub "Req"
private def m17 : Value sourceTheory.sig := .app "pair" [m14, m15] (by decide)
private def m18 : Value sourceTheory.sig := .pub "?InitD"
private def m19 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m18, m19] (by decide)
private def m21 : Value sourceTheory.sig := .pub "?I"
private def m22 : Value sourceTheory.sig := .app "pair" [m9, m20] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .pub "?Na"
private def m25 : Value sourceTheory.sig := .app "pair" [m9, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m21, m25] (by decide)
private def m27 : Value sourceTheory.sig := .pub "g"
private def m28 : Value sourceTheory.sig := .app "pair" [m9, m27] (by decide)
private def m29 : Value sourceTheory.sig := .app "pair" [m21, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "16"
private def m31 : Value sourceTheory.sig := .app "pair" [m5, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m7, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m3, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m16, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m4, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m1, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m6, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "?MITMR"
private def m39 : Value sourceTheory.sig := .pub "?KeySizeRes"
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .pub "DisplayOnly"
private def m42 : Value sourceTheory.sig := .app "pair" [m7, m40] (by decide)
private def m43 : Value sourceTheory.sig := .pub "response"
private def m44 : Value sourceTheory.sig := .app "pair" [m41, m42] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m43, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m6, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m1, m46] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 9
private def m49 : Value sourceTheory.sig := .app "exp" [m27, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "pair" [m1, m49] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m6, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m6, m49] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m1, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "mult" [m48, m48] (by decide)
private def m55 : Value sourceTheory.sig := .app "exp" [m27, m54] (by decide)
private def m56 : Value sourceTheory.sig := .pub "$User"
private def m57 : Value sourceTheory.sig := .pub "User"
private def m58 : Value sourceTheory.sig := .pub "Device"
private def m59 : Value sourceTheory.sig := .pub "AskforInput"
private def m60 : Value sourceTheory.sig := .pub "Input"
private def m61 : Value sourceTheory.sig := .fresh 3
private def m62 : Value sourceTheory.sig := .app "exp" [m27, m61] (by decide)
private def m63 : Value sourceTheory.sig := .pub "DisplayConfirm"
private def m64 : Value sourceTheory.sig := .fresh 56
private def m65 : Value sourceTheory.sig := .app "g2" [m27, m62, m24, m64] (by decide)
private def m66 : Value sourceTheory.sig := .pub "Confirm"
private def m67 : Value sourceTheory.sig := .pub "T"
private def m68 : Value sourceTheory.sig := .app "pair" [m43, m33] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m21, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m9, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m23, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m65, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "h" [m72] (by decide)
private def m74 : Value sourceTheory.sig := .fresh 89
private def m75 : Value sourceTheory.sig := .app "f4" [m49, m49, m74, m65] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m1, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m6, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m6, m75] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m1, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m21, m62] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m9, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m21, m64] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m9, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "f5" [m62, m24, m64, m21, m9] (by decide)
private def m85 : Value sourceTheory.sig := .app "fst" [m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "f6" [m85, m24, m64, m7, m14, m21, m9] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m9, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m21, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m1, m74] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m6, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m6, m74] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m1, m91] (by decide)
private def m93 : Value sourceTheory.sig := .pub "LTK"
private def m94 : Value sourceTheory.sig := .app "snd" [m84] (by decide)
private def m95 : Value sourceTheory.sig := .app "resize" [m94, m12] (by decide)
private def m96 : Value sourceTheory.sig := .app "pair" [m93, m95] (by decide)
private def m97 : Value sourceTheory.sig := .pub "DHKey"
private def m98 : Value sourceTheory.sig := .app "pair" [m97, m62] (by decide)
private def m99 : Value sourceTheory.sig := .app "exp" [m49, m48] (by decide)
private def m100 : Value sourceTheory.sig := .app "pair" [m97, m99] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "$D",
    publicName sourceTheory "?MacAddR",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    fresh sourceTheory 2,
    fresh sourceTheory 3,
    -- Init_ResDevice
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("MacAdd", 2), ("skR", 3)],
        publicNames := [("D", "$D")] },
    -- Init_User
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        publicNames := [("User", "$User")] },
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    -- Init_InitDevice
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("MacAdd", 8), ("skI", 9)],
        publicNames := [("D", "$D.1")] },
    -- Scan
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("skI", 9)],
        messages := [("IOCapabilityI", m3), ("InitD", m4), ("MITMI", m5), ("MacAddI", m6), ("MacAddR", m1), ("OOBCapabilityI", m8), ("ResD", m0)] },
    -- InitDRequest
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skI", 9)],
        messages := [("IOCapabilityI", m3), ("InitD", m4), ("MITMI", m5), ("MacAddI", m6), ("MacAddR", m1), ("ResD", m0)] },
    -- Advertising
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("skR", 3)],
        messages := [("IOCapabilityR", m3), ("MITMR", m5), ("MacAddR", m9), ("OOBCapabilityR", m8), ("ResD", m0)] },
    publicName sourceTheory "?I",
    observe sourceTheory m10,
    construct sourceTheory "snd" [m10] (by decide +kernel),
    publicName sourceTheory "?InitD",
    publicName sourceTheory "Req",
    publicName sourceTheory "DisplayYesNo",
    publicName sourceTheory "0",
    publicName sourceTheory "?MITMI",
    publicName sourceTheory "?KeySizeInit",
    construct sourceTheory "pair" [m11, m12] (by decide +kernel),
    construct sourceTheory "pair" [m7, m13] (by decide +kernel),
    construct sourceTheory "pair" [m14, m15] (by decide +kernel),
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    construct sourceTheory "pair" [m18, m19] (by decide +kernel),
    construct sourceTheory "pair" [m9, m20] (by decide +kernel),
    construct sourceTheory "pair" [m21, m22] (by decide +kernel),
    send sourceTheory m23,
    publicName sourceTheory "?Na",
    construct sourceTheory "pair" [m9, m24] (by decide +kernel),
    construct sourceTheory "pair" [m21, m25] (by decide +kernel),
    send sourceTheory m26,
    publicName sourceTheory "g",
    construct sourceTheory "pair" [m9, m27] (by decide +kernel),
    construct sourceTheory "pair" [m21, m28] (by decide +kernel),
    send sourceTheory m29,
    -- ResDSResponse
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("skR", 3)],
        messages := [("IOCapabilityI", m14), ("IOCapabilityR", m3), ("InitD", m18), ("KeySizeInit", m12), ("MITMI", m11), ("MITMR", m5), ("MacAddI", m21), ("MacAddR", m9), ("OOBCapabilityR", m8), ("OOBflagI", m7), ("ResD", m0)] },
    observe sourceTheory m37,
    construct sourceTheory "fst" [m37] (by decide +kernel),
    publicName sourceTheory "response",
    publicName sourceTheory "DisplayOnly",
    publicName sourceTheory "?MITMR",
    publicName sourceTheory "?KeySizeRes",
    construct sourceTheory "pair" [m38, m39] (by decide +kernel),
    construct sourceTheory "pair" [m7, m40] (by decide +kernel),
    construct sourceTheory "pair" [m41, m42] (by decide +kernel),
    construct sourceTheory "pair" [m43, m44] (by decide +kernel),
    construct sourceTheory "pair" [m6, m45] (by decide +kernel),
    construct sourceTheory "pair" [m1, m46] (by decide +kernel),
    send sourceTheory m47,
    -- InitDStartPairing
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skI", 9)],
        messages := [("IOCapabilityI", m3), ("IOCapabilityR", m41), ("InitD", m4), ("KeySizeRes", m39), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("OOBflagI", m7), ("OOBflagR", m7), ("ResD", m0), ("request", m37)] },
    -- InitDSendDH
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skI", 9)],
        messages := [("IOCapabilityI", m3), ("IOCapabilityR", m41), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("OOBflagI", m7), ("OOBflagR", m7)] },
    observe sourceTheory m51,
    construct sourceTheory "snd" [m51] (by decide +kernel),
    construct sourceTheory "snd" [m50] (by decide +kernel),
    construct sourceTheory "pair" [m6, m49] (by decide +kernel),
    construct sourceTheory "pair" [m1, m52] (by decide +kernel),
    send sourceTheory m53,
    -- InitDRevDH
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("skI", 9)],
        messages := [("DHpkR", m49), ("IOCapabilityI", m3), ("IOCapabilityR", m41), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("OOBflagI", m7), ("OOBflagR", m7)] },
    -- PE_InitDAskforInput1_KeyboardDisplay_DisplayOnly
    GroundBindings.protocolStep sourceTheory 70 (by decide) {
        fresh := [("skI", 9)],
        messages := [("DHKeyI", m55), ("DHpkR", m49), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m4), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m59), ("m", m60)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m4), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m59), ("m", m60)] },
    -- ResDRecDHSendDH
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("skR", 3)],
        messages := [("DHpkI", m27), ("IOCapabilityI", m14), ("IOCapabilityR", m3), ("MITMI", m11), ("MITMR", m5), ("MacAddI", m21), ("MacAddR", m9), ("OOBflagI", m7), ("OOBflagR", m7), ("ResD", m0)] },
    fresh sourceTheory 56,
    -- NC_ResDCommitment_DisplayYesNo_KeyboardDisplay
    GroundBindings.protocolStep sourceTheory 53 (by decide) {
        fresh := [("Nb", 56), ("skR", 3)],
        messages := [("DHKeyR", m62), ("DHpkI", m27), ("MITMI", m11), ("MITMR", m5), ("MacAddI", m21), ("MacAddR", m9), ("ResD", m0)] },
    -- NC_ResDSendNonceDisplay
    GroundBindings.protocolStep sourceTheory 59 (by decide) {
        fresh := [("Nb", 56), ("skR", 3)],
        messages := [("DHKeyR", m62), ("DHpkI", m27), ("IOCapabilityI", m14), ("IOCapabilityR", m3), ("MITMI", m11), ("MITMR", m5), ("MacAddI", m21), ("MacAddR", m9), ("Na", m24), ("OOBflagI", m7), ("OOBflagR", m7), ("ResD", m0), ("ra", m7), ("rb", m7)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m0), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m63), ("m", m65)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m0), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m63), ("m", m65)] },
    -- User_UnderAttack_1
    GroundBindings.protocolStep sourceTheory 116 (by decide) {
        messages := [("D1", m4), ("D2", m0), ("User", m56), ("m", m65)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m56), ("B", m0), ("ReceiveType", m58), ("SendType", m57), ("channelname", m66), ("m", m67)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m56), ("B", m0), ("ReceiveType", m58), ("SendType", m57), ("channelname", m66), ("m", m67)] },
    -- NC_ResDReDisplay
    GroundBindings.protocolStep sourceTheory 61 (by decide) {
        fresh := [("Nb", 56), ("skR", 3)],
        messages := [("DHKeyR", m62), ("DHpkI", m27), ("IOCapabilityI", m14), ("IOCapabilityR", m3), ("MITMI", m11), ("MITMR", m5), ("MacAddI", m21), ("MacAddR", m9), ("Na", m24), ("OOBflagI", m7), ("OOBflagR", m7), ("ResD", m0), ("ra", m7), ("rb", m7), ("request", m23), ("response", m70)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m0), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m63), ("m", m73)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m0), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m63), ("m", m73)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m56), ("B", m4), ("ReceiveType", m58), ("SendType", m57), ("channelname", m60), ("m", m65)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m56), ("B", m4), ("ReceiveType", m58), ("SendType", m57), ("channelname", m60), ("m", m65)] },
    -- PE_InitDUserInputInjectSecret
    GroundBindings.protocolStep sourceTheory 84 (by decide) {
        fresh := [("skI", 9)],
        messages := [("DHKeyI", m55), ("DHpkR", m49), ("IOCapabilityI", m3), ("IOCapabilityR", m41), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("OOBflagI", m7), ("OOBflagR", m7), ("r", m65)],
        publicNames := [("User", "$User")] },
    fresh sourceTheory 89,
    -- PE_InitDCommitment
    GroundBindings.protocolStep sourceTheory 87 (by decide) {
        fresh := [("Na", 89), ("skI", 9)],
        messages := [("DHKeyI", m55), ("DHpkR", m49), ("IOCapabilityI", m3), ("IOCapabilityR", m41), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("OOBflagI", m7), ("OOBflagR", m7), ("ra", m65), ("rb", m65)] },
    observe sourceTheory m77,
    construct sourceTheory "snd" [m77] (by decide +kernel),
    construct sourceTheory "snd" [m76] (by decide +kernel),
    construct sourceTheory "pair" [m6, m75] (by decide +kernel),
    construct sourceTheory "pair" [m1, m78] (by decide +kernel),
    send sourceTheory m79,
    -- PE_InitDSendNonce
    GroundBindings.protocolStep sourceTheory 89 (by decide) {
        fresh := [("Na", 89), ("skI", 9)],
        messages := [("Cb", m75), ("DHKeyI", m55), ("DHpkR", m49), ("IOCapabilityI", m3), ("IOCapabilityR", m41), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("OOBflagI", m7), ("OOBflagR", m7), ("ra", m65), ("rb", m65)] },
    observe sourceTheory m81,
    construct sourceTheory "snd" [m81] (by decide +kernel),
    construct sourceTheory "snd" [m80] (by decide +kernel),
    observe sourceTheory m83,
    construct sourceTheory "snd" [m83] (by decide +kernel),
    construct sourceTheory "snd" [m82] (by decide +kernel),
    construct sourceTheory "f5" [m62, m24, m64, m21, m9] (by decide +kernel),
    construct sourceTheory "fst" [m84] (by decide +kernel),
    construct sourceTheory "f6" [m85, m24, m64, m7, m14, m21, m9] (by decide +kernel),
    construct sourceTheory "pair" [m9, m86] (by decide +kernel),
    construct sourceTheory "pair" [m21, m87] (by decide +kernel),
    send sourceTheory m88,
    observe sourceTheory m90,
    construct sourceTheory "snd" [m90] (by decide +kernel),
    construct sourceTheory "snd" [m89] (by decide +kernel),
    construct sourceTheory "pair" [m6, m74] (by decide +kernel),
    construct sourceTheory "pair" [m1, m91] (by decide +kernel),
    send sourceTheory m92,
    -- PE_InitDCheckOK
    GroundBindings.protocolStep sourceTheory 91 (by decide) {
        fresh := [("Na", 89), ("skI", 9)],
        messages := [("Cb", m75), ("DHKeyI", m55), ("DHpkR", m49), ("IOCapabilityI", m3), ("IOCapabilityR", m41), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("Nb", m74), ("OOBflagI", m7), ("OOBflagR", m7), ("ra", m65), ("rb", m65)] },
    -- PE_InitDAskforInput2_KeyboardDisplay_DisplayOnly
    GroundBindings.protocolStep sourceTheory 97 (by decide) {
        fresh := [("Na", 89), ("skI", 9)],
        messages := [("DHKeyI", m55), ("DHpkR", m49), ("InitD", m4), ("MITMI", m5), ("MITMR", m38), ("MacAddI", m6), ("MacAddR", m1), ("Nb", m74), ("ra", m65), ("rb", m65)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m4), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m59), ("m", m60)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m4), ("B", m56), ("ReceiveType", m57), ("SendType", m58), ("channelname", m59), ("m", m60)] },
    -- User_UnderAttack_1
    GroundBindings.protocolStep sourceTheory 116 (by decide) {
        messages := [("D1", m4), ("D2", m0), ("User", m56), ("m", m73)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m56), ("B", m0), ("ReceiveType", m58), ("SendType", m57), ("channelname", m66), ("m", m67)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m56), ("B", m0), ("ReceiveType", m58), ("SendType", m57), ("channelname", m66), ("m", m67)] },
    -- NC_ResDOK
    GroundBindings.protocolStep sourceTheory 63 (by decide) {
        fresh := [("Nb", 56), ("skR", 3)],
        messages := [("DHKeyR", m62), ("DHpkI", m27), ("IOCapabilityI", m14), ("IOCapabilityR", m3), ("MITMI", m11), ("MITMR", m5), ("MacAddI", m21), ("MacAddR", m9), ("Na", m24), ("OOBflagI", m7), ("OOBflagR", m7), ("ResD", m0), ("ra", m7), ("rb", m7)],
        publicNames := [("User", "$User")] },
    -- ResDSendEb
    GroundBindings.protocolStep sourceTheory 128 (by decide) {
        fresh := [("Nb", 56), ("skR", 3)],
        messages := [("DHKeyR", m62), ("DHpkI", m27), ("Ea", m86), ("IOCapabilityI", m14), ("IOCapabilityR", m3), ("KeySizeInit", m12), ("MITMI", m11), ("MITMR", m5), ("MacAddI", m21), ("MacAddR", m9), ("Na", m24), ("OOBflagI", m7), ("OOBflagR", m7), ("ResD", m0), ("ra", m7), ("rb", m7)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_AFMITMI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AFMITMI" xs q) :
    (q = 11 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_AFMITMR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AFMITMR" xs q) :
    (q = 7 ∧ xs = [cls m5.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [m5.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_AFResDOnlyOneThread {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AFResDOnlyOneThread" xs q) :
    (q = 40 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(40, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Commit_Res {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit_Res" xs q) :
    (q = 116 ∧ xs = [cls m9.term, cls m21.term, cls m96.term]) ∨
    (q = 116 ∧ xs = [cls m9.term, cls m21.term, cls m98.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(116, [m9.term, m21.term, m96.term]), (116, [m9.term, m21.term, m98.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 108 ∧ xs = [cls m75.term, cls m75.term]) ∨
    (q = 116 ∧ xs = [cls m86.term, cls m86.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(108, [m75.term, m75.term]), (116, [m86.term, m86.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_InitDOOBIn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitDOOBIn" xs q) :
    (q = 11 ∧ xs = [cls m7.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m7.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitDOOBOut {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitDOOBOut" xs q) :
    (q = 11 ∧ xs = [cls m7.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m7.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 12 ∧ xs = [cls m4.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m4.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OneInitOneResD {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneInitOneResD" xs q) :
    (q = 12 ∧ xs = [cls m4.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m4.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneInit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneInit" xs q) :
    (q = 11 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneRes {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneRes" xs q) :
    (q = 7 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneUser {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneUser" xs q) :
    (q = 8 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ResDOOBIn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ResDOOBIn" xs q) :
    (q = 7 ∧ xs = [cls m7.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [m7.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ResDOOBOut {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ResDOOBOut" xs q) :
    (q = 7 ∧ xs = [cls m7.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [m7.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Running_Init {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running_Init" xs q) :
    (q = 62 ∧ xs = [cls m6.term, cls m1.term, cls m100.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(62, [m6.term, m1.term, m100.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Unique {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Unique" xs q) :
    (q = 7 ∧ xs = [cls m0.term]) ∨
    (q = 11 ∧ xs = [cls m4.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(7, [m0.term]), (11, [m4.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem rowsA_AFMITMI {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "AFMITMI" [a0] q) :
    (q = 11 ∧ a0 = cls m5.term) := by
  rcases possibilities_AFMITMI h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_AFResDOnlyOneThread {q : Rat}
    (h : observed "AFResDOnlyOneThread" [] q) :
    (q = 40) := by
  rcases possibilities_AFResDOnlyOneThread h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_Eq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Eq" [a0, a1] q) :
    (q = 108 ∧ a0 = cls m75.term ∧ a1 = cls m75.term) ∨
    (q = 116 ∧ a0 = cls m86.term ∧ a1 = cls m86.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (⟨hq, e0, e1⟩)

private theorem rowsA_InitDOOBOut {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "InitDOOBOut" [a0] q) :
    (q = 11 ∧ a0 = cls m7.term) := by
  rcases possibilities_InitDOOBOut h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_Neq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Neq" [a0, a1] q) :
    (q = 12 ∧ a0 = cls m4.term ∧ a1 = cls m0.term) := by
  rcases possibilities_Neq h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_OneInitOneResD {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OneInitOneResD" [a0, a1] q) :
    (q = 12 ∧ a0 = cls m4.term ∧ a1 = cls m0.term) := by
  rcases possibilities_OneInitOneResD h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_OnlyoneInit {q : Rat}
    (h : observed "OnlyoneInit" [] q) :
    (q = 11) := by
  rcases possibilities_OnlyoneInit h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_OnlyoneRes {q : Rat}
    (h : observed "OnlyoneRes" [] q) :
    (q = 7) := by
  rcases possibilities_OnlyoneRes h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_OnlyoneUser {q : Rat}
    (h : observed "OnlyoneUser" [] q) :
    (q = 8) := by
  rcases possibilities_OnlyoneUser h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_ResDOOBOut {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "ResDOOBOut" [a0] q) :
    (q = 7 ∧ a0 = cls m7.term) := by
  rcases possibilities_ResDOOBOut h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_Running_Init {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Running_Init" [a0, a1, a2] q) :
    (q = 62 ∧ a0 = cls m6.term ∧ a1 = cls m1.term ∧ a2 = cls m100.term) := by
  rcases possibilities_Running_Init h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

private theorem rowsA_Unique {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Unique" [a0] q) :
    (q = 7 ∧ a0 = cls m0.term) ∨
    (q = 11 ∧ a0 = cls m4.term) := by
  rcases possibilities_Unique h with ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (⟨hq, e0⟩)

private theorem law_OnlyoneInit : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneInit.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneInit" [] time_i) ∧ (observed "OnlyoneInit" [] time_j)) → (time_i = time_j))))
  intro t_0 t_1
  rintro ⟨h_2, h_3⟩
  rcases rowsA_OnlyoneInit h_2 with rfl
  rcases rowsA_OnlyoneInit h_3 with rfl
  decide

private theorem law_OnlyoneRes : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneRes.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneRes" [] time_i) ∧ (observed "OnlyoneRes" [] time_j)) → (time_i = time_j))))
  intro t_4 t_5
  rintro ⟨h_6, h_7⟩
  rcases rowsA_OnlyoneRes h_6 with rfl
  rcases rowsA_OnlyoneRes h_7 with rfl
  decide

private theorem law_OnlyoneInitInOOB : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneInitInOOB.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneInitInOOB" [cls msg_x] time_i) ∧ (observed "OnlyoneInitInOOB" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_8 _ t_9 t_10
  rintro ⟨h_11, h_12⟩
  exact (absent (steps := witness) (f := _) (by rfl) h_11).elim

private theorem law_OnlyoneResInOOB : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneResInOOB.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneResInOOB" [cls msg_x] time_i) ∧ (observed "OnlyoneResInOOB" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_13 _ t_14 t_15
  rintro ⟨h_16, h_17⟩
  exact (absent (steps := witness) (f := _) (by rfl) h_16).elim

private theorem law_OneInitOneResD : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OneInitOneResD.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (msg_z : Message), InDomain sourceTheory.sig .msg msg_z → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OneInitOneResD" [cls msg_x, cls msg_y] time_i) ∧ (observed "OneInitOneResD" [cls msg_x, cls msg_z] time_j)) → ((time_i = time_j) ∧ (EqE sourceTheory.sig.equations msg_y msg_z))))))))
  intro x_18 _ x_19 _ x_20 _ t_21 t_22
  rintro ⟨h_23, h_24⟩
  rcases rowsA_OneInitOneResD h_23 with ⟨rfl, e_25, e_26⟩
  rcases rowsA_OneInitOneResD h_24 with ⟨rfl, e_27, e_28⟩
  refine ⟨?_, ?_⟩
  · decide
  · exact Msg.cls_eq_iff.mp (e_26.trans e_28.symm)

private theorem law_ResDOnlyOneThread : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.ResDOnlyOneThread.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "AFResDOnlyOneThread" [] time_i) ∧ (observed "AFResDOnlyOneThread" [] time_j)) → (time_i = time_j))))
  intro t_29 t_30
  rintro ⟨h_31, h_32⟩
  rcases rowsA_AFResDOnlyOneThread h_31 with rfl
  rcases rowsA_AFResDOnlyOneThread h_32 with rfl
  decide

private theorem law_OOBCapToOOBFlagInitD : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OOBCapToOOBFlagInitD.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "ResDOOBOut" [cls (.pub "1".toUTF8)] time_i) ∧ (observed "InitDOOBIn" [cls (.pub "1".toUTF8)] time_j)) → (∃ (time_k : Rat), (observed "InitDOOB1" [] time_k)))))
  intro t_33 t_34
  rintro ⟨h_35, h_36⟩
  rcases rowsA_ResDOOBOut h_35 with ⟨rfl, e_37⟩
  exact absurd e_37 (distinctFreeMessages m5.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_OOBCapToOOBFlagResD : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OOBCapToOOBFlagResD.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "InitDOOBOut" [cls (.pub "1".toUTF8)] time_i) ∧ (observed "ResDOOBIn" [cls (.pub "1".toUTF8)] time_j)) → (∃ (time_k : Rat), (observed "ResDOOB1" [] time_k)))))
  intro t_38 t_39
  rintro ⟨h_40, h_41⟩
  rcases rowsA_InitDOOBOut h_40 with ⟨rfl, e_42⟩
  exact absurd e_42 (distinctFreeMessages m5.term m7.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_NoMITMSetJW : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.NoMITMSetJW.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "AFMITMI" [cls (.pub "0".toUTF8)] time_i) ∧ (observed "AFMITMR" [cls (.pub "0".toUTF8)] time_j)) → (∃ (time_m : Rat), (∃ (time_n : Rat), ((observed "InitDJW" [] time_m) ∧ (observed "ResDJW" [] time_n)))))))
  intro t_43 t_44
  rintro ⟨h_45, h_46⟩
  rcases rowsA_AFMITMI h_45 with ⟨rfl, e_47⟩
  exact absurd e_47 (distinctFreeMessages m7.term m5.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_OnlyoneUser : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OnlyoneUser.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "OnlyoneUser" [] time_i) ∧ (observed "OnlyoneUser" [] time_j)) → (time_i = time_j))))
  intro t_48 t_49
  rintro ⟨h_50, h_51⟩
  rcases rowsA_OnlyoneUser h_50 with rfl
  rcases rowsA_OnlyoneUser h_51 with rfl
  decide

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.Equality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x_52 _ x_53 _ t_54
  rintro h_55
  rcases rowsA_Eq h_55 with ⟨rfl, e_56, e_57⟩ | ⟨rfl, e_58, e_59⟩
  · exact Msg.cls_eq_iff.mp (e_56.trans e_57.symm)
  · exact Msg.cls_eq_iff.mp (e_58.trans e_59.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro x_60 _ t_61
  rintro h_62
  rcases rowsA_Neq h_62 with ⟨rfl, e_63, e_64⟩
  exact absurd (e_63.symm.trans e_64) (distinctFreeMessages m4.term m0.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_unique : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.unique.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Unique" [cls msg_x] time_i) ∧ (observed "Unique" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_65 _ t_66 t_67
  rintro ⟨h_68, h_69⟩
  rcases rowsA_Unique h_68 with ⟨rfl, e_70⟩ | ⟨rfl, e_73⟩
  · rcases rowsA_Unique h_69 with ⟨rfl, e_71⟩ | ⟨rfl, e_72⟩
    · decide
    · exact absurd (e_70.symm.trans e_72) (distinctFreeMessages m0.term m4.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Unique h_69 with ⟨rfl, e_74⟩ | ⟨rfl, e_75⟩
    · exact absurd (e_73.symm.trans e_74) (distinctFreeMessages m4.term m0.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · decide

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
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

theorem refutation : ¬ BLE_SC_JW_NC_PE_OOB.RAuthIwithDHKey := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_DHKey : Message), InDomain sourceTheory.sig .msg msg_DHKey → (∀ (time_i : Rat), ((observed "Commit_Res" [cls msg_R, cls msg_I, cls (.app "pair" [(.pub "DHKey".toUTF8), msg_DHKey])] time_i) → ((∃ (time_j : Rat), (observed "Running_Init" [cls msg_I, cls msg_R, cls (.app "pair" [(.pub "DHKey".toUTF8), msg_DHKey])] time_j)) ∨ (∃ (time_k : Rat), (observed "ResDJW" [] time_k)))))))) at claimed
  have h_76 := claimed m21.term m21.built m9.term m9.built m62.term m62.built 116
  have h_77 := h_76 (by
      exact (hasAction_sound (i := 115) (rep := rep) («as» := witness) (name := "Commit_Res") (args := [m9.term, m21.term, (.app "pair" [(.pub "DHKey".toUTF8), m62.term])]) (by decide +kernel)))
  rcases h_77 with h_78 | h_79
  · obtain ⟨t_80, h_81⟩ := h_78
    rcases rowsA_Running_Init h_81 with ⟨rfl, e_82, e_83, e_84⟩
    exact absurd e_82 (distinctFreeMessages m21.term m6.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨t_85, h_86⟩ := h_79
    exact (absent (steps := witness) (f := _) (by rfl) h_86).elim

#tamarin_check_axioms refutation

end BLE_SC_JW_NC_PE_OOB.RAuthIwithDHKey
