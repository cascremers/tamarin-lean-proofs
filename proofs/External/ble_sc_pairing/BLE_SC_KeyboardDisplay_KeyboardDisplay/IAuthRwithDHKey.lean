import TamarinDyLean.ProtocolProofs.GroundSingle
import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace BLE_SC_JW_NC_PE_OOB.IAuthRwithDHKey
open Tamarin.Semantics GroundExecution
open BLE_SC_JW_NC_PE_OOB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := BLE_SC_JW_NC_PE_OOB.deep

private def m0 : Value sourceTheory.sig := .pub "$D.1"
private def m1 : Value sourceTheory.sig := .pub "?R"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "KeyboardDisplay"
private def m4 : Value sourceTheory.sig := .pub "1"
private def m5 : Value sourceTheory.sig := .fresh 4
private def m6 : Value sourceTheory.sig := .pub "0"
private def m7 : Value sourceTheory.sig := .app "pair" [m6, m6] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m0, m5] (by decide)
private def m9 : Value sourceTheory.sig := .pub "?Na.1"
private def m10 : Value sourceTheory.sig := .pub "?MacAddI"
private def m11 : Value sourceTheory.sig := .app "pair" [m5, m9] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "?DHpkI"
private def m14 : Value sourceTheory.sig := .app "pair" [m5, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m10, m14] (by decide)
private def m16 : Value sourceTheory.sig := .pub "?MITMI"
private def m17 : Value sourceTheory.sig := .pub "?KeySizeInit"
private def m18 : Value sourceTheory.sig := .app "pair" [m16, m17] (by decide)
private def m19 : Value sourceTheory.sig := .pub "DisplayOnly"
private def m20 : Value sourceTheory.sig := .app "pair" [m6, m18] (by decide)
private def m21 : Value sourceTheory.sig := .pub "Req"
private def m22 : Value sourceTheory.sig := .app "pair" [m19, m20] (by decide)
private def m23 : Value sourceTheory.sig := .pub "?InitD"
private def m24 : Value sourceTheory.sig := .app "pair" [m21, m22] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m23, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m5, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m10, m26] (by decide)
private def m28 : Value sourceTheory.sig := .fresh 5
private def m29 : Value sourceTheory.sig := .app "exp" [m13, m28] (by decide)
private def m30 : Value sourceTheory.sig := .pub "$User"
private def m31 : Value sourceTheory.sig := .pub "User"
private def m32 : Value sourceTheory.sig := .pub "Device"
private def m33 : Value sourceTheory.sig := .pub "AskforInput"
private def m34 : Value sourceTheory.sig := .pub "Input"
private def m35 : Value sourceTheory.sig := .pub "$D"
private def m36 : Value sourceTheory.sig := .fresh 32
private def m37 : Value sourceTheory.sig := .pub "16"
private def m38 : Value sourceTheory.sig := .app "pair" [m4, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m6, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m3, m39] (by decide)
private def m41 : Value sourceTheory.sig := .app "pair" [m21, m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m35, m41] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m1, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m36, m43] (by decide)
private def m45 : Value sourceTheory.sig := .pub "?MITMR"
private def m46 : Value sourceTheory.sig := .pub "?KeySizeRes"
private def m47 : Value sourceTheory.sig := .app "pair" [m45, m46] (by decide)
private def m48 : Value sourceTheory.sig := .pub "DisplayYesNo"
private def m49 : Value sourceTheory.sig := .app "pair" [m6, m47] (by decide)
private def m50 : Value sourceTheory.sig := .pub "response"
private def m51 : Value sourceTheory.sig := .app "pair" [m48, m49] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m50, m51] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m36, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m1, m53] (by decide)
private def m55 : Value sourceTheory.sig := .pub "?Nb"
private def m56 : Value sourceTheory.sig := .app "pair" [m36, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m1, m56] (by decide)
private def m58 : Value sourceTheory.sig := .pub "g"
private def m59 : Value sourceTheory.sig := .app "pair" [m36, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m1, m59] (by decide)
private def m61 : Value sourceTheory.sig := .fresh 33
private def m62 : Value sourceTheory.sig := .app "exp" [m58, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m1, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m36, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "f4" [m58, m62, m55, m6] (by decide)
private def m66 : Value sourceTheory.sig := .fresh 60
private def m67 : Value sourceTheory.sig := .app "pair" [m1, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m36, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "f5" [m62, m66, m55, m36, m1] (by decide)
private def m70 : Value sourceTheory.sig := .app "fst" [m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "f6" [m70, m55, m66, m6, m48, m1, m36] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m36, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m1, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "exp" [m58, m28] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m10, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m5, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "g2" [m62, m58, m66, m55] (by decide)
private def m78 : Value sourceTheory.sig := .app "f4" [m13, m74, m9, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m5, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m10, m79] (by decide)
private def m81 : Value sourceTheory.sig := .pub "DisplayConfirm"
private def m82 : Value sourceTheory.sig := .pub "Confirm"
private def m83 : Value sourceTheory.sig := .pub "T"
private def m84 : Value sourceTheory.sig := .app "pair" [m44, m54] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m77, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "h" [m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "snd" [m69] (by decide)
private def m88 : Value sourceTheory.sig := .app "resize" [m87, m46] (by decide)
private def m89 : Value sourceTheory.sig := .pub "LTK"
private def m90 : Value sourceTheory.sig := .app "pair" [m89, m88] (by decide)
private def m91 : Value sourceTheory.sig := .pub "DHKey"
private def m92 : Value sourceTheory.sig := .app "pair" [m91, m62] (by decide)
private def m93 : Value sourceTheory.sig := .app "pair" [m91, m29] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.powers (GroundAC.extend (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    "mult" (by decide +kernel) (by decide +kernel) 32 GroundAC.ordered) (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "$D.1",
    publicName sourceTheory "?R",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    -- Init_User
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        publicNames := [("User", "$User")] },
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    -- Init_ResDevice
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("MacAdd", 4), ("skR", 5)],
        publicNames := [("D", "$D.1")] },
    -- Advertising
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("skR", 5)],
        messages := [("IOCapabilityR", m3), ("MITMR", m4), ("MacAddR", m5), ("OOBCapabilityR", m7), ("ResD", m0)] },
    publicName sourceTheory "?MacAddI",
    observe sourceTheory m8,
    construct sourceTheory "snd" [m8] (by decide +kernel),
    publicName sourceTheory "?Na.1",
    construct sourceTheory "pair" [m5, m9] (by decide +kernel),
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    send sourceTheory m12,
    publicName sourceTheory "?DHpkI",
    construct sourceTheory "pair" [m5, m13] (by decide +kernel),
    construct sourceTheory "pair" [m10, m14] (by decide +kernel),
    send sourceTheory m15,
    publicName sourceTheory "?InitD",
    publicName sourceTheory "Req",
    publicName sourceTheory "DisplayOnly",
    publicName sourceTheory "0",
    publicName sourceTheory "?MITMI",
    publicName sourceTheory "?KeySizeInit",
    construct sourceTheory "pair" [m16, m17] (by decide +kernel),
    construct sourceTheory "pair" [m6, m18] (by decide +kernel),
    construct sourceTheory "pair" [m19, m20] (by decide +kernel),
    construct sourceTheory "pair" [m21, m22] (by decide +kernel),
    construct sourceTheory "pair" [m23, m24] (by decide +kernel),
    construct sourceTheory "pair" [m5, m25] (by decide +kernel),
    construct sourceTheory "pair" [m10, m26] (by decide +kernel),
    send sourceTheory m27,
    -- ResDSResponse
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("skR", 5)],
        messages := [("IOCapabilityI", m19), ("IOCapabilityR", m3), ("InitD", m23), ("KeySizeInit", m17), ("MITMI", m16), ("MITMR", m4), ("MacAddI", m10), ("MacAddR", m5), ("OOBCapabilityR", m7), ("OOBflagI", m6), ("ResD", m0)] },
    -- ResDRecDHSendDH
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("skR", 5)],
        messages := [("DHpkI", m13), ("IOCapabilityI", m19), ("IOCapabilityR", m3), ("MITMI", m16), ("MITMR", m4), ("MacAddI", m10), ("MacAddR", m5), ("OOBflagI", m6), ("OOBflagR", m6), ("ResD", m0)] },
    -- PE_ResDAskforInput1_DisplayOnly_KeyboardDisplay
    GroundBindings.protocolStep sourceTheory 82 (by decide) {
        fresh := [("skR", 5)],
        messages := [("DHKeyR", m29), ("DHpkI", m13), ("MITMI", m16), ("MITMR", m4), ("MacAddI", m10), ("MacAddR", m5), ("ResD", m0)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m0), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m33), ("m", m34)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m0), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m33), ("m", m34)] },
    fresh sourceTheory 32,
    fresh sourceTheory 33,
    -- Init_InitDevice
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("MacAdd", 32), ("skI", 33)],
        publicNames := [("D", "$D")] },
    -- Scan
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("skI", 33)],
        messages := [("IOCapabilityI", m3), ("InitD", m35), ("MITMI", m4), ("MacAddI", m36), ("MacAddR", m1), ("OOBCapabilityI", m7), ("ResD", m0)] },
    -- InitDRequest
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("skI", 33)],
        messages := [("IOCapabilityI", m3), ("InitD", m35), ("MITMI", m4), ("MacAddI", m36), ("MacAddR", m1), ("ResD", m0)] },
    observe sourceTheory m44,
    construct sourceTheory "fst" [m44] (by decide +kernel),
    publicName sourceTheory "response",
    publicName sourceTheory "DisplayYesNo",
    publicName sourceTheory "?MITMR",
    publicName sourceTheory "?KeySizeRes",
    construct sourceTheory "pair" [m45, m46] (by decide +kernel),
    construct sourceTheory "pair" [m6, m47] (by decide +kernel),
    construct sourceTheory "pair" [m48, m49] (by decide +kernel),
    construct sourceTheory "pair" [m50, m51] (by decide +kernel),
    construct sourceTheory "pair" [m36, m52] (by decide +kernel),
    construct sourceTheory "pair" [m1, m53] (by decide +kernel),
    send sourceTheory m54,
    publicName sourceTheory "?Nb",
    construct sourceTheory "pair" [m36, m55] (by decide +kernel),
    construct sourceTheory "pair" [m1, m56] (by decide +kernel),
    send sourceTheory m57,
    publicName sourceTheory "g",
    construct sourceTheory "pair" [m36, m58] (by decide +kernel),
    construct sourceTheory "pair" [m1, m59] (by decide +kernel),
    send sourceTheory m60,
    -- InitDStartPairing
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("skI", 33)],
        messages := [("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("KeySizeRes", m46), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("OOBflagI", m6), ("OOBflagR", m6), ("ResD", m0), ("request", m44)] },
    -- InitDSendDH
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("skI", 33)],
        messages := [("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("OOBflagI", m6), ("OOBflagR", m6)] },
    -- InitDRevDH
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("skI", 33)],
        messages := [("DHpkR", m58), ("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("OOBflagI", m6), ("OOBflagR", m6)] },
    observe sourceTheory m64,
    construct sourceTheory "snd" [m64] (by decide +kernel),
    construct sourceTheory "snd" [m63] (by decide +kernel),
    construct sourceTheory "f4" [m58, m62, m55, m6] (by decide +kernel),
    send sourceTheory m65,
    fresh sourceTheory 60,
    -- NC_InitDSendNonce_KeyboardDisplay_DisplayYesNo
    GroundBindings.protocolStep sourceTheory 56 (by decide) {
        fresh := [("Na", 60), ("skI", 33)],
        messages := [("Cb", m65), ("DHKeyI", m62), ("DHpkR", m58), ("InitD", m35), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1)] },
    observe sourceTheory m68,
    construct sourceTheory "snd" [m68] (by decide +kernel),
    construct sourceTheory "snd" [m67] (by decide +kernel),
    construct sourceTheory "f5" [m62, m66, m55, m36, m1] (by decide +kernel),
    construct sourceTheory "fst" [m69] (by decide +kernel),
    construct sourceTheory "f6" [m70, m55, m66, m6, m48, m1, m36] (by decide +kernel),
    construct sourceTheory "pair" [m36, m71] (by decide +kernel),
    construct sourceTheory "pair" [m1, m72] (by decide +kernel),
    send sourceTheory m73,
    observe sourceTheory m76,
    construct sourceTheory "snd" [m76] (by decide +kernel),
    construct sourceTheory "snd" [m75] (by decide +kernel),
    construct sourceTheory "g2" [m62, m58, m66, m55] (by decide +kernel),
    construct sourceTheory "f4" [m13, m74, m9, m77] (by decide +kernel),
    construct sourceTheory "pair" [m5, m78] (by decide +kernel),
    construct sourceTheory "pair" [m10, m79] (by decide +kernel),
    send sourceTheory m80,
    -- NC_InitCheckDisplay
    GroundBindings.protocolStep sourceTheory 60 (by decide) {
        fresh := [("Na", 60), ("skI", 33)],
        messages := [("Cb", m65), ("DHKeyI", m62), ("DHpkR", m58), ("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("Nb", m55), ("OOBflagI", m6), ("OOBflagR", m6), ("ra", m6), ("rb", m6)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m35), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m81), ("m", m77)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m35), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m81), ("m", m77)] },
    -- User_UnderAttack_2
    GroundBindings.protocolStep sourceTheory 117 (by decide) {
        messages := [("D1", m35), ("D2", m0), ("User", m30), ("m", m77)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m30), ("B", m35), ("ReceiveType", m32), ("SendType", m31), ("channelname", m82), ("m", m83)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m30), ("B", m35), ("ReceiveType", m32), ("SendType", m31), ("channelname", m82), ("m", m83)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m30), ("B", m0), ("ReceiveType", m32), ("SendType", m31), ("channelname", m34), ("m", m77)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m30), ("B", m0), ("ReceiveType", m32), ("SendType", m31), ("channelname", m34), ("m", m77)] },
    -- PE_ResDUserInputInjectSecret
    GroundBindings.protocolStep sourceTheory 83 (by decide) {
        fresh := [("skR", 5)],
        messages := [("DHKeyR", m29), ("DHpkI", m13), ("IOCapabilityI", m19), ("IOCapabilityR", m3), ("MITMI", m16), ("MITMR", m4), ("MacAddI", m10), ("MacAddR", m5), ("OOBflagI", m6), ("OOBflagR", m6), ("ResD", m0), ("r", m77)],
        publicNames := [("User", "$User")] },
    fresh sourceTheory 89,
    -- PE_ResDCommitment
    GroundBindings.protocolStep sourceTheory 88 (by decide) {
        fresh := [("Nb", 89), ("skR", 5)],
        messages := [("Ca", m78), ("DHKeyR", m29), ("DHpkI", m13), ("IOCapabilityI", m19), ("IOCapabilityR", m3), ("MITMI", m16), ("MITMR", m4), ("MacAddI", m10), ("MacAddR", m5), ("OOBflagI", m6), ("OOBflagR", m6), ("ResD", m0), ("ra", m77), ("rb", m77)] },
    -- PE_ResDCheckSendNonceOK
    GroundBindings.protocolStep sourceTheory 90 (by decide) {
        fresh := [("Nb", 89), ("skR", 5)],
        messages := [("Ca", m78), ("DHKeyR", m29), ("DHpkI", m13), ("IOCapabilityI", m19), ("IOCapabilityR", m3), ("MITMI", m16), ("MITMR", m4), ("MacAddI", m10), ("MacAddR", m5), ("Na", m9), ("OOBflagI", m6), ("OOBflagR", m6), ("ResD", m0), ("ra", m77), ("rb", m77)] },
    -- PE_ResDAskforInput2_DisplayOnly_KeyboardDisplay
    GroundBindings.protocolStep sourceTheory 107 (by decide) {
        fresh := [("Nb", 89), ("skR", 5)],
        messages := [("DHKeyR", m29), ("DHpkI", m13), ("MITMI", m16), ("MITMR", m4), ("MacAddI", m10), ("MacAddR", m5), ("Na", m9), ("ResD", m0), ("ra", m77), ("rb", m77)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m0), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m33), ("m", m34)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m0), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m33), ("m", m34)] },
    -- NC_InitDReDisplay
    GroundBindings.protocolStep sourceTheory 62 (by decide) {
        fresh := [("Na", 60), ("skI", 33)],
        messages := [("DHKeyI", m62), ("DHpkR", m58), ("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("Nb", m55), ("OOBflagI", m6), ("OOBflagR", m6), ("ra", m6), ("rb", m6), ("request", m44), ("response", m54)],
        publicNames := [("User", "$User")] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m35), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m81), ("m", m86)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m35), ("B", m30), ("ReceiveType", m31), ("SendType", m32), ("channelname", m81), ("m", m86)] },
    -- User_UnderAttack_2
    GroundBindings.protocolStep sourceTheory 117 (by decide) {
        messages := [("D1", m35), ("D2", m0), ("User", m30), ("m", m86)] },
    -- send_authenticated
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("A", m30), ("B", m35), ("ReceiveType", m32), ("SendType", m31), ("channelname", m82), ("m", m83)] },
    -- receive_authenticated
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        messages := [("A", m30), ("B", m35), ("ReceiveType", m32), ("SendType", m31), ("channelname", m82), ("m", m83)] },
    -- NC_InitDOk
    GroundBindings.protocolStep sourceTheory 64 (by decide) {
        fresh := [("Na", 60), ("skI", 33)],
        messages := [("DHKeyI", m62), ("DHpkR", m58), ("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("Nb", m55), ("OOBflagI", m6), ("OOBflagR", m6), ("ra", m6), ("rb", m6)],
        publicNames := [("User", "$User")] },
    -- InitDSendEa
    GroundBindings.protocolStep sourceTheory 127 (by decide) {
        fresh := [("Na", 60), ("skI", 33)],
        messages := [("DHKeyI", m62), ("DHpkR", m58), ("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("KeySizeRes", m46), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("Nb", m55), ("OOBflagI", m6), ("OOBflagR", m6), ("ra", m6), ("rb", m6)] },
    -- InitDCheck
    GroundBindings.protocolStep sourceTheory 129 (by decide) {
        fresh := [("Na", 60), ("skI", 33)],
        messages := [("DHKeyI", m62), ("DHpkR", m58), ("Eb", m71), ("IOCapabilityI", m3), ("IOCapabilityR", m48), ("InitD", m35), ("LTKI", m88), ("MITMI", m4), ("MITMR", m45), ("MacAddI", m36), ("MacAddR", m1), ("MacKeyI", m70), ("Nb", m55), ("OOBflagI", m6), ("OOBflagR", m6), ("ra", m6), ("rb", m6)] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_AFMITMI {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AFMITMI" xs q) :
    (q = 42 ∧ xs = [cls m4.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(42, [m4.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_AFMITMR {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AFMITMR" xs q) :
    (q = 8 ∧ xs = [cls m4.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m4.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_AFResDOnlyOneThread {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AFResDOnlyOneThread" xs q) :
    (q = 35 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Commit_Init {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Commit_Init" xs q) :
    (q = 116 ∧ xs = [cls m36.term, cls m1.term, cls m90.term]) ∨
    (q = 116 ∧ xs = [cls m36.term, cls m1.term, cls m92.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(116, [m36.term, m1.term, m90.term]), (116, [m36.term, m1.term, m92.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Eq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Eq" xs q) :
    (q = 93 ∧ xs = [cls m65.term, cls m65.term]) ∨
    (q = 104 ∧ xs = [cls m78.term, cls m78.term]) ∨
    (q = 116 ∧ xs = [cls m71.term, cls m71.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(93, [m65.term, m65.term]), (104, [m78.term, m78.term]), (116, [m71.term, m71.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_InitDOOBIn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitDOOBIn" xs q) :
    (q = 42 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(42, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_InitDOOBOut {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "InitDOOBOut" xs q) :
    (q = 42 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(42, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 43 ∧ xs = [cls m35.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(43, [m35.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OneInitOneResD {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OneInitOneResD" xs q) :
    (q = 43 ∧ xs = [cls m35.term, cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(43, [m35.term, m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneInit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneInit" xs q) :
    (q = 42 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(42, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneRes {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneRes" xs q) :
    (q = 8 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_OnlyoneUser {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OnlyoneUser" xs q) :
    (q = 5 ∧ xs = []) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(5, [])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ResDOOBIn {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ResDOOBIn" xs q) :
    (q = 8 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ResDOOBOut {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ResDOOBOut" xs q) :
    (q = 8 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Running_Res {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Running_Res" xs q) :
    (q = 36 ∧ xs = [cls m5.term, cls m10.term, cls m93.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(36, [m5.term, m10.term, m93.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Unique {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Unique" xs q) :
    (q = 8 ∧ xs = [cls m0.term]) ∨
    (q = 42 ∧ xs = [cls m35.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m0.term]), (42, [m35.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem rowsA_AFMITMI {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "AFMITMI" [a0] q) :
    (q = 42 ∧ a0 = cls m4.term) := by
  rcases possibilities_AFMITMI h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_AFResDOnlyOneThread {q : Rat}
    (h : observed "AFResDOnlyOneThread" [] q) :
    (q = 35) := by
  rcases possibilities_AFResDOnlyOneThread h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_Eq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Eq" [a0, a1] q) :
    (q = 93 ∧ a0 = cls m65.term ∧ a1 = cls m65.term) ∨
    (q = 104 ∧ a0 = cls m78.term ∧ a1 = cls m78.term) ∨
    (q = 116 ∧ a0 = cls m71.term ∧ a1 = cls m71.term) := by
  rcases possibilities_Eq h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inl ⟨hq, e0, e1⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inl ⟨hq, e0, e1⟩)
  · injection hx with e0 hx; injection hx with e1 hx; exact Or.inr (Or.inr (⟨hq, e0, e1⟩))

private theorem rowsA_InitDOOBOut {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "InitDOOBOut" [a0] q) :
    (q = 42 ∧ a0 = cls m6.term) := by
  rcases possibilities_InitDOOBOut h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_Neq {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Neq" [a0, a1] q) :
    (q = 43 ∧ a0 = cls m35.term ∧ a1 = cls m0.term) := by
  rcases possibilities_Neq h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_OneInitOneResD {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "OneInitOneResD" [a0, a1] q) :
    (q = 43 ∧ a0 = cls m35.term ∧ a1 = cls m0.term) := by
  rcases possibilities_OneInitOneResD h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

private theorem rowsA_OnlyoneInit {q : Rat}
    (h : observed "OnlyoneInit" [] q) :
    (q = 42) := by
  rcases possibilities_OnlyoneInit h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_OnlyoneRes {q : Rat}
    (h : observed "OnlyoneRes" [] q) :
    (q = 8) := by
  rcases possibilities_OnlyoneRes h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_OnlyoneUser {q : Rat}
    (h : observed "OnlyoneUser" [] q) :
    (q = 5) := by
  rcases possibilities_OnlyoneUser h with ⟨hq, hx⟩
  · exact hq

private theorem rowsA_ResDOOBOut {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "ResDOOBOut" [a0] q) :
    (q = 8 ∧ a0 = cls m6.term) := by
  rcases possibilities_ResDOOBOut h with ⟨hq, hx⟩
  · injection hx with e0 hx; exact ⟨hq, e0⟩

private theorem rowsA_Running_Res {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Running_Res" [a0, a1, a2] q) :
    (q = 36 ∧ a0 = cls m5.term ∧ a1 = cls m10.term ∧ a2 = cls m93.term) := by
  rcases possibilities_Running_Res h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact ⟨hq, e0, e1, e2⟩

private theorem rowsA_Unique {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Unique" [a0] q) :
    (q = 8 ∧ a0 = cls m0.term) ∨
    (q = 42 ∧ a0 = cls m35.term) := by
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
  exact absurd e_37 (distinctFreeMessages m4.term m6.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_OOBCapToOOBFlagResD : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.OOBCapToOOBFlagResD.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "InitDOOBOut" [cls (.pub "1".toUTF8)] time_i) ∧ (observed "ResDOOBIn" [cls (.pub "1".toUTF8)] time_j)) → (∃ (time_k : Rat), (observed "ResDOOB1" [] time_k)))))
  intro t_38 t_39
  rintro ⟨h_40, h_41⟩
  rcases rowsA_InitDOOBOut h_40 with ⟨rfl, e_42⟩
  exact absurd e_42 (distinctFreeMessages m4.term m6.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_NoMITMSetJW : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.NoMITMSetJW.deep := by
  intro θ _
  change (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "AFMITMI" [cls (.pub "0".toUTF8)] time_i) ∧ (observed "AFMITMR" [cls (.pub "0".toUTF8)] time_j)) → (∃ (time_m : Rat), (∃ (time_n : Rat), ((observed "InitDJW" [] time_m) ∧ (observed "ResDJW" [] time_n)))))))
  intro t_43 t_44
  rintro ⟨h_45, h_46⟩
  rcases rowsA_AFMITMI h_45 with ⟨rfl, e_47⟩
  exact absurd e_47 (distinctFreeMessages m6.term m4.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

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
  rcases rowsA_Eq h_55 with ⟨rfl, e_56, e_57⟩ | ⟨rfl, e_58, e_59⟩ | ⟨rfl, e_60, e_61⟩
  · exact Msg.cls_eq_iff.mp (e_56.trans e_57.symm)
  · exact Msg.cls_eq_iff.mp (e_58.trans e_59.symm)
  · exact Msg.cls_eq_iff.mp (e_60.trans e_61.symm)

private theorem law_Inequality : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.Inequality.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), ((observed "Neq" [cls msg_x, cls msg_x] time_i) → False)))
  intro x_62 _ t_63
  rintro h_64
  rcases rowsA_Neq h_64 with ⟨rfl, e_65, e_66⟩
  exact absurd (e_65.symm.trans e_66) (distinctFreeMessages m35.term m0.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem law_unique : Models sourceTheory.sig (actionsTrace witness) BLE_SC_JW_NC_PE_OOB.unique.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Unique" [cls msg_x] time_i) ∧ (observed "Unique" [cls msg_x] time_j)) → (time_i = time_j)))))
  intro x_67 _ t_68 t_69
  rintro ⟨h_70, h_71⟩
  rcases rowsA_Unique h_70 with ⟨rfl, e_72⟩ | ⟨rfl, e_75⟩
  · rcases rowsA_Unique h_71 with ⟨rfl, e_73⟩ | ⟨rfl, e_74⟩
    · decide
    · exact absurd (e_72.symm.trans e_74) (distinctFreeMessages m0.term m35.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · rcases rowsA_Unique h_71 with ⟨rfl, e_76⟩ | ⟨rfl, e_77⟩
    · exact absurd (e_75.symm.trans e_76) (distinctFreeMessages m35.term m0.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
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

theorem refutation : ¬ BLE_SC_JW_NC_PE_OOB.IAuthRwithDHKey := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_DHKey : Message), InDomain sourceTheory.sig .msg msg_DHKey → (∀ (time_i : Rat), ((observed "Commit_Init" [cls msg_I, cls msg_R, cls (.app "pair" [(.pub "DHKey".toUTF8), msg_DHKey])] time_i) → ((∃ (time_j : Rat), (observed "Running_Res" [cls msg_R, cls msg_I, cls (.app "pair" [(.pub "DHKey".toUTF8), msg_DHKey])] time_j)) ∨ (∃ (time_k : Rat), (observed "InitDJW" [] time_k)))))))) at claimed
  have h_78 := claimed m36.term m36.built m1.term m1.built m62.term m62.built 116
  have h_79 := h_78 (by
      exact (hasAction_sound (i := 115) (rep := rep) («as» := witness) (name := "Commit_Init") (args := [m36.term, m1.term, (.app "pair" [(.pub "DHKey".toUTF8), m62.term])]) (by decide +kernel)))
  rcases h_79 with h_80 | h_81
  · obtain ⟨t_82, h_83⟩ := h_80
    rcases rowsA_Running_Res h_83 with ⟨rfl, e_84, e_85, e_86⟩
    exact absurd e_84 (distinctFreeMessages m1.term m5.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨t_87, h_88⟩ := h_81
    exact (absent (steps := witness) (f := _) (by rfl) h_88).elim

#tamarin_check_axioms refutation

end BLE_SC_JW_NC_PE_OOB.IAuthRwithDHKey
