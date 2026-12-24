import External.ikev2_rfc8784_psk.IKEv2_PSK_main.Trace
import TamarinDyLean.ProtocolProofs.GroundDH
import TamarinDyLean.ProtocolProofs.GroundRewrite
import TamarinDyLean.ProtocolProofs.GroundSingle
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality

namespace IKEv2PSK_main.Initial_child_non_injective_agreement_I_counterexample
open Tamarin.Semantics GroundExecution
open IKEv2PSK_main

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := IKEv2PSK_main.deep

-- Public agent names, constants, and adversary-injected Child-SA SPIs
private def vI : Value sourceTheory.sig := .pub "$I"
private def vR : Value sourceTheory.sig := .pub "$R"
private def vG : Value sourceTheory.sig := .pub "g"
private def vIkeSaInit : Value sourceTheory.sig := .pub "IKE_SA_INIT"
private def vMsg1 : Value sourceTheory.sig := .pub "msg1"
private def vFlagI : Value sourceTheory.sig := .pub "flag_i"
private def vFlagR : Value sourceTheory.sig := .pub "flag_r"
private def vUsePpk : Value sourceTheory.sig := .pub "USE_PPK"
private def vIkeAuth : Value sourceTheory.sig := .pub "IKE_AUTH"
private def vMsg2 : Value sourceTheory.sig := .pub "msg2"
private def vKeyPad : Value sourceTheory.sig := .pub "KeyPadforIKEv2"
private def v0x01 : Value sourceTheory.sig := .pub "0x01"
private def vNotifyIC : Value sourceTheory.sig := .pub "notify_initial_contact"
private def vPpkIdTag : Value sourceTheory.sig := .pub "ppk_identity"
private def vD : Value sourceTheory.sig := .pub "d"
private def vAi : Value sourceTheory.sig := .pub "ai"
private def vAr : Value sourceTheory.sig := .pub "ar"
private def vEi : Value sourceTheory.sig := .pub "ei"
private def vEr : Value sourceTheory.sig := .pub "er"
private def vPi : Value sourceTheory.sig := .pub "pi"
private def vPr : Value sourceTheory.sig := .pub "pr"
private def vSpiI1 : Value sourceTheory.sig := .pub "?spiI1"
private def vSpiR : Value sourceTheory.sig := .pub "?spiR"

-- Fresh protocol values
private def vIdInit : Value sourceTheory.sig := .fresh 0
private def vIdResp : Value sourceTheory.sig := .fresh 1
private def vPsk : Value sourceTheory.sig := .fresh 2
private def vPpk : Value sourceTheory.sig := .fresh 3
private def vIdPpk : Value sourceTheory.sig := .fresh 4
private def vNInit : Value sourceTheory.sig := .fresh 5
private def vSpiInit : Value sourceTheory.sig := .fresh 6
private def vEInit : Value sourceTheory.sig := .fresh 7
private def vNResp : Value sourceTheory.sig := .fresh 8
private def vSpiResp : Value sourceTheory.sig := .fresh 9
private def vEResp : Value sourceTheory.sig := .fresh 10
private def vSpiI2 : Value sourceTheory.sig := .fresh 11
private def vSpiR2 : Value sourceTheory.sig := .fresh 12

-- msg1 (IKE_SA_INIT_I)
private def vKEi : Value sourceTheory.sig := .app "exp" [vG, vEInit] (by decide)
private def vMsg1_5 : Value sourceTheory.sig := .app "pair" [vNInit, vUsePpk] (by decide)
private def vMsg1_4 : Value sourceTheory.sig := .app "pair" [vKEi, vMsg1_5] (by decide)
private def vMsg1_3 : Value sourceTheory.sig := .app "pair" [vFlagI, vMsg1_4] (by decide)
private def vMsg1_2 : Value sourceTheory.sig := .app "pair" [vMsg1, vMsg1_3] (by decide)
private def vMsg1_1 : Value sourceTheory.sig := .app "pair" [vIkeSaInit, vMsg1_2] (by decide)
private def vMsg1Full : Value sourceTheory.sig := .app "pair" [vSpiInit, vMsg1_1] (by decide)

-- msg2 (IKE_SA_INIT_R)
private def vKEr : Value sourceTheory.sig := .app "exp" [vG, vEResp] (by decide)
private def vMsg2_6 : Value sourceTheory.sig := .app "pair" [vNResp, vUsePpk] (by decide)
private def vMsg2_5 : Value sourceTheory.sig := .app "pair" [vKEr, vMsg2_6] (by decide)
private def vMsg2_4 : Value sourceTheory.sig := .app "pair" [vFlagR, vMsg2_5] (by decide)
private def vMsg2_3 : Value sourceTheory.sig := .app "pair" [vMsg1, vMsg2_4] (by decide)
private def vMsg2_2 : Value sourceTheory.sig := .app "pair" [vIkeSaInit, vMsg2_3] (by decide)
private def vMsg2_1 : Value sourceTheory.sig := .app "pair" [vSpiResp, vMsg2_2] (by decide)
private def vMsg2Full : Value sourceTheory.sig := .app "pair" [vSpiInit, vMsg2_1] (by decide)

-- Keying material (canonicalized DH exponent product e_init * e_resp)
private def vNonces : Value sourceTheory.sig := .app "pair" [vNInit, vNResp] (by decide)
private def vDhExp : Value sourceTheory.sig := .app "mult" [vEInit, vEResp] (by decide)
private def vDhK : Value sourceTheory.sig := .app "exp" [vG, vDhExp] (by decide)
private def vSkeyseed : Value sourceTheory.sig := .app "prf" [vNonces, vDhK] (by decide)
private def vSpis : Value sourceTheory.sig := .app "pair" [vSpiInit, vSpiResp] (by decide)
private def vS1 : Value sourceTheory.sig := .app "pair" [vNResp, vSpis] (by decide)
private def vS : Value sourceTheory.sig := .app "pair" [vNInit, vS1] (by decide)
private def vGenKey : Value sourceTheory.sig := .app "pair" [vSkeyseed, vS] (by decide)

private def vSelD : Value sourceTheory.sig := .app "select" [vGenKey, vD] (by decide)
private def vSkDPrime : Value sourceTheory.sig := .app "h" [vSelD] (by decide)
private def vSkDArg : Value sourceTheory.sig := .app "pair" [vSkDPrime, v0x01] (by decide)
private def vSkD : Value sourceTheory.sig := .app "prf" [vPpk, vSkDArg] (by decide)

private def vSelAi : Value sourceTheory.sig := .app "select" [vGenKey, vAi] (by decide)
private def vSkAi : Value sourceTheory.sig := .app "h" [vSelAi] (by decide)

private def vSelAr : Value sourceTheory.sig := .app "select" [vGenKey, vAr] (by decide)
private def vSkAr : Value sourceTheory.sig := .app "h" [vSelAr] (by decide)

private def vSelEi : Value sourceTheory.sig := .app "select" [vGenKey, vEi] (by decide)
private def vSkEi : Value sourceTheory.sig := .app "h" [vSelEi] (by decide)

private def vSelEr : Value sourceTheory.sig := .app "select" [vGenKey, vEr] (by decide)
private def vSkEr : Value sourceTheory.sig := .app "h" [vSelEr] (by decide)

private def vSelPi : Value sourceTheory.sig := .app "select" [vGenKey, vPi] (by decide)
private def vSkPiPrime : Value sourceTheory.sig := .app "h" [vSelPi] (by decide)
private def vSkPiArg : Value sourceTheory.sig := .app "pair" [vSkPiPrime, v0x01] (by decide)
private def vSkPi : Value sourceTheory.sig := .app "prf" [vPpk, vSkPiArg] (by decide)

private def vSelPr : Value sourceTheory.sig := .app "select" [vGenKey, vPr] (by decide)
private def vSkPrPrime : Value sourceTheory.sig := .app "h" [vSelPr] (by decide)
private def vSkPrArg : Value sourceTheory.sig := .app "pair" [vSkPrPrime, v0x01] (by decide)
private def vSkPr : Value sourceTheory.sig := .app "prf" [vPpk, vSkPrArg] (by decide)

-- Auth payloads and msg3 / tampered msg3'
private def vPskKeyPad : Value sourceTheory.sig := .app "pair" [vPsk, vKeyPad] (by decide)
private def vHPsk : Value sourceTheory.sig := .app "h" [vPskKeyPad] (by decide)

private def vHmacIdInit : Value sourceTheory.sig := .app "hmac" [vIdInit, vSkPi] (by decide)
private def vSignedI1 : Value sourceTheory.sig := .app "pair" [vNResp, vHmacIdInit] (by decide)
private def vSignedI : Value sourceTheory.sig := .app "pair" [vMsg1Full, vSignedI1] (by decide)
private def vAuthIArg : Value sourceTheory.sig := .app "pair" [vHPsk, vSignedI] (by decide)
private def vAuthI : Value sourceTheory.sig := .app "h" [vAuthIArg] (by decide)

private def vPpkTail : Value sourceTheory.sig := .app "pair" [vPpkIdTag, vIdPpk] (by decide)
private def vPlInitTail : Value sourceTheory.sig := .app "pair" [vNotifyIC, vPpkTail] (by decide)

-- Original msg3 from IKE_AUTH_I (with ~SPIi2)
private def vPlInit2 : Value sourceTheory.sig := .app "pair" [vSpiI2, vPlInitTail] (by decide)
private def vPlInit1 : Value sourceTheory.sig := .app "pair" [vAuthI, vPlInit2] (by decide)
private def vPlInit : Value sourceTheory.sig := .app "pair" [vIdInit, vPlInit1] (by decide)
private def vEncrInit : Value sourceTheory.sig := .app "senc" [vPlInit, vSkEi] (by decide)
private def vIntegInit : Value sourceTheory.sig := .app "hmac" [vPlInit, vSkAi] (by decide)
private def vMsg3_5 : Value sourceTheory.sig := .app "pair" [vEncrInit, vIntegInit] (by decide)
private def vMsg3_4 : Value sourceTheory.sig := .app "pair" [vFlagI, vMsg3_5] (by decide)
private def vMsg3_3 : Value sourceTheory.sig := .app "pair" [vMsg2, vMsg3_4] (by decide)
private def vMsg3_2 : Value sourceTheory.sig := .app "pair" [vIkeAuth, vMsg3_3] (by decide)
private def vMsg3_1 : Value sourceTheory.sig := .app "pair" [vSpiResp, vMsg3_2] (by decide)
private def vMsg3Full : Value sourceTheory.sig := .app "pair" [vSpiInit, vMsg3_1] (by decide)

-- Tampered msg3' sent to IKE_AUTH_R (with ?spiI1 instead of ~SPIi2)
private def vPlInit2' : Value sourceTheory.sig := .app "pair" [vSpiI1, vPlInitTail] (by decide)
private def vPlInit1' : Value sourceTheory.sig := .app "pair" [vAuthI, vPlInit2'] (by decide)
private def vPlInit' : Value sourceTheory.sig := .app "pair" [vIdInit, vPlInit1'] (by decide)
private def vEncrInit' : Value sourceTheory.sig := .app "senc" [vPlInit', vSkEi] (by decide)
private def vIntegInit' : Value sourceTheory.sig := .app "hmac" [vPlInit', vSkAi] (by decide)
private def vMsg3_5' : Value sourceTheory.sig := .app "pair" [vEncrInit', vIntegInit'] (by decide)
private def vMsg3_4' : Value sourceTheory.sig := .app "pair" [vFlagI, vMsg3_5'] (by decide)
private def vMsg3_3' : Value sourceTheory.sig := .app "pair" [vMsg2, vMsg3_4'] (by decide)
private def vMsg3_2' : Value sourceTheory.sig := .app "pair" [vIkeAuth, vMsg3_3'] (by decide)
private def vMsg3_1' : Value sourceTheory.sig := .app "pair" [vSpiResp, vMsg3_2'] (by decide)
private def vMsg3Full' : Value sourceTheory.sig := .app "pair" [vSpiInit, vMsg3_1'] (by decide)

-- Original msg4 from IKE_AUTH_R (with ~SPIr2)
private def vHmacIdResp : Value sourceTheory.sig := .app "hmac" [vIdResp, vSkPr] (by decide)
private def vSignedR1 : Value sourceTheory.sig := .app "pair" [vNInit, vHmacIdResp] (by decide)
private def vSignedR : Value sourceTheory.sig := .app "pair" [vMsg2Full, vSignedR1] (by decide)
private def vAuthRArg : Value sourceTheory.sig := .app "pair" [vHPsk, vSignedR] (by decide)
private def vAuthR : Value sourceTheory.sig := .app "h" [vAuthRArg] (by decide)

private def vPlResp2 : Value sourceTheory.sig := .app "pair" [vSpiR2, vPpkIdTag] (by decide)
private def vPlResp1 : Value sourceTheory.sig := .app "pair" [vAuthR, vPlResp2] (by decide)
private def vPlResp : Value sourceTheory.sig := .app "pair" [vIdResp, vPlResp1] (by decide)
private def vEncrResp : Value sourceTheory.sig := .app "senc" [vPlResp, vSkEr] (by decide)
private def vIntegResp : Value sourceTheory.sig := .app "hmac" [vPlResp, vSkAr] (by decide)
private def vMsg4_5 : Value sourceTheory.sig := .app "pair" [vEncrResp, vIntegResp] (by decide)
private def vMsg4_4 : Value sourceTheory.sig := .app "pair" [vFlagR, vMsg4_5] (by decide)
private def vMsg4_3 : Value sourceTheory.sig := .app "pair" [vMsg2, vMsg4_4] (by decide)
private def vMsg4_2 : Value sourceTheory.sig := .app "pair" [vIkeAuth, vMsg4_3] (by decide)
private def vMsg4_1 : Value sourceTheory.sig := .app "pair" [vSpiResp, vMsg4_2] (by decide)
private def vMsg4Full : Value sourceTheory.sig := .app "pair" [vSpiInit, vMsg4_1] (by decide)

-- Tampered msg4' sent to IKE_AUTH_COMPLETE (with ?spiR instead of ~SPIr2)
private def vPlResp2' : Value sourceTheory.sig := .app "pair" [vSpiR, vPpkIdTag] (by decide)
private def vPlResp1' : Value sourceTheory.sig := .app "pair" [vAuthR, vPlResp2'] (by decide)
private def vPlResp' : Value sourceTheory.sig := .app "pair" [vIdResp, vPlResp1'] (by decide)
private def vEncrResp' : Value sourceTheory.sig := .app "senc" [vPlResp', vSkEr] (by decide)
private def vIntegResp' : Value sourceTheory.sig := .app "hmac" [vPlResp', vSkAr] (by decide)
private def vMsg4_5' : Value sourceTheory.sig := .app "pair" [vEncrResp', vIntegResp'] (by decide)
private def vMsg4_4' : Value sourceTheory.sig := .app "pair" [vFlagR, vMsg4_5'] (by decide)
private def vMsg4_3' : Value sourceTheory.sig := .app "pair" [vMsg2, vMsg4_4'] (by decide)
private def vMsg4_2' : Value sourceTheory.sig := .app "pair" [vIkeAuth, vMsg4_3'] (by decide)
private def vMsg4_1' : Value sourceTheory.sig := .app "pair" [vSpiResp, vMsg4_2'] (by decide)
private def vMsg4Full' : Value sourceTheory.sig := .app "pair" [vSpiInit, vMsg4_1'] (by decide)

-- Initial Child SA Keys2 (shared between I and R despite tampered SPIs)
private def vGenKeyMat2 : Value sourceTheory.sig := .app "pair" [vSkD, vNonces] (by decide)
private def vSel2D : Value sourceTheory.sig := .app "select" [vGenKeyMat2, vD] (by decide)
private def vSk2D : Value sourceTheory.sig := .app "h" [vSel2D] (by decide)
private def vSel2Ai : Value sourceTheory.sig := .app "select" [vGenKeyMat2, vAi] (by decide)
private def vSk2Ai : Value sourceTheory.sig := .app "h" [vSel2Ai] (by decide)
private def vSel2Ar : Value sourceTheory.sig := .app "select" [vGenKeyMat2, vAr] (by decide)
private def vSk2Ar : Value sourceTheory.sig := .app "h" [vSel2Ar] (by decide)
private def vSel2Ei : Value sourceTheory.sig := .app "select" [vGenKeyMat2, vEi] (by decide)
private def vSk2Ei : Value sourceTheory.sig := .app "h" [vSel2Ei] (by decide)
private def vSel2Er : Value sourceTheory.sig := .app "select" [vGenKeyMat2, vEr] (by decide)
private def vSk2Er : Value sourceTheory.sig := .app "h" [vSel2Er] (by decide)
private def vKeys2_3 : Value sourceTheory.sig := .app "pair" [vSk2Ei, vSk2Er] (by decide)
private def vKeys2_2 : Value sourceTheory.sig := .app "pair" [vSk2Ar, vKeys2_3] (by decide)
private def vKeys2_1 : Value sourceTheory.sig := .app "pair" [vSk2Ai, vKeys2_2] (by decide)
private def vKeys2 : Value sourceTheory.sig := .app "pair" [vSk2D, vKeys2_1] (by decide)

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.dhGroup (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel))
    (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ -- 0..1: enrol_agent $I
    fresh sourceTheory 0,
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 0)],
        publicNames := [("A", "$I")] },
    -- 2..3: enrol_agent $R
    fresh sourceTheory 1,
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ID", 1)],
        publicNames := [("A", "$R")] },
    -- 4..5: generate_psk $I $R
    fresh sourceTheory 2,
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("psk", 2)],
        messages := [("ID_init", vIdInit), ("ID_resp", vIdResp)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- 6..8: generate_ppk $I $R
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        fresh := [("id_ppk", 4), ("ppk", 3)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- 9..12: IKE_SA_INIT_I
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    fresh sourceTheory 7,
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        fresh := [("SPI_init", 6), ("e_init", 7), ("n_init", 5)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- 13..22: observe, forward, and deconstruct msg1 to learn SPI_init, KEi, n_init
    observe sourceTheory vMsg1Full,
    send sourceTheory vMsg1Full,
    construct sourceTheory "fst" [vMsg1Full] (by decide +kernel),
    construct sourceTheory "snd" [vMsg1Full] (by decide +kernel),
    construct sourceTheory "snd" [vMsg1_1] (by decide +kernel),
    construct sourceTheory "snd" [vMsg1_2] (by decide +kernel),
    construct sourceTheory "snd" [vMsg1_3] (by decide +kernel),
    construct sourceTheory "fst" [vMsg1_4] (by decide +kernel),
    construct sourceTheory "snd" [vMsg1_4] (by decide +kernel),
    construct sourceTheory "fst" [vMsg1_5] (by decide +kernel),
    -- 23..26: IKE_SA_INIT_R
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    fresh sourceTheory 10,
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("SPI_resp", 9), ("e_resp", 10), ("n_resp", 8)],
        messages := [("KEi", vKEi), ("SPI_init", vSpiInit), ("n_init", vNInit)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- 27..28: reveal_dh $R (~e_resp) and observe ~e_resp
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("k", vEResp)],
        publicNames := [("I", "$R")] },
    observe sourceTheory vEResp,
    -- 29..38: observe, forward, and deconstruct msg2 to learn SPI_resp, n_resp
    observe sourceTheory vMsg2Full,
    send sourceTheory vMsg2Full,
    construct sourceTheory "snd" [vMsg2Full] (by decide +kernel),
    construct sourceTheory "fst" [vMsg2_1] (by decide +kernel),
    construct sourceTheory "snd" [vMsg2_1] (by decide +kernel),
    construct sourceTheory "snd" [vMsg2_2] (by decide +kernel),
    construct sourceTheory "snd" [vMsg2_3] (by decide +kernel),
    construct sourceTheory "snd" [vMsg2_4] (by decide +kernel),
    construct sourceTheory "snd" [vMsg2_5] (by decide +kernel),
    construct sourceTheory "fst" [vMsg2_6] (by decide +kernel),
    -- 39..57: derive DH shared secret, generatedKey, and SK_ei, SK_ai, SK_er, SK_ar
    construct sourceTheory "exp" [vKEi, vEResp] (by decide +kernel),
    construct sourceTheory "pair" [vNInit, vNResp] (by decide +kernel),
    construct sourceTheory "prf" [vNonces, vDhK] (by decide +kernel),
    construct sourceTheory "pair" [vSpiInit, vSpiResp] (by decide +kernel),
    construct sourceTheory "pair" [vNResp, vSpis] (by decide +kernel),
    construct sourceTheory "pair" [vNInit, vS1] (by decide +kernel),
    construct sourceTheory "pair" [vSkeyseed, vS] (by decide +kernel),
    publicName sourceTheory "ei",
    construct sourceTheory "select" [vGenKey, vEi] (by decide +kernel),
    construct sourceTheory "h" [vSelEi] (by decide +kernel),
    publicName sourceTheory "ai",
    construct sourceTheory "select" [vGenKey, vAi] (by decide +kernel),
    construct sourceTheory "h" [vSelAi] (by decide +kernel),
    publicName sourceTheory "er",
    construct sourceTheory "select" [vGenKey, vEr] (by decide +kernel),
    construct sourceTheory "h" [vSelEr] (by decide +kernel),
    publicName sourceTheory "ar",
    construct sourceTheory "select" [vGenKey, vAr] (by decide +kernel),
    construct sourceTheory "h" [vSelAr] (by decide +kernel),
    -- 58..59: IKE_AUTH_I (with fresh ~SPIi2 = 11)
    fresh sourceTheory 11,
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("SPIi2", 11)],
        messages := [("ID_init", vIdInit), ("ID_resp", vIdResp), ("KEr", vKEr),
          ("SPI_init", vSpiInit), ("SPI_resp", vSpiResp), ("e_init", vEInit),
          ("id_ppk", vIdPpk), ("msg1", vMsg1Full), ("n_init", vNInit),
          ("n_resp", vNResp), ("ppk", vPpk), ("psk", vPsk)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- 60..85: MITM msg3 -> msg3' (replace ~SPIi2 with ?spiI1)
    observe sourceTheory vMsg3Full,
    construct sourceTheory "snd" [vMsg3Full] (by decide +kernel),
    construct sourceTheory "snd" [vMsg3_1] (by decide +kernel),
    construct sourceTheory "snd" [vMsg3_2] (by decide +kernel),
    construct sourceTheory "snd" [vMsg3_3] (by decide +kernel),
    construct sourceTheory "snd" [vMsg3_4] (by decide +kernel),
    construct sourceTheory "fst" [vMsg3_5] (by decide +kernel),
    construct sourceTheory "sdec" [vEncrInit, vSkEi] (by decide +kernel),
    construct sourceTheory "fst" [vPlInit] (by decide +kernel),
    construct sourceTheory "snd" [vPlInit] (by decide +kernel),
    construct sourceTheory "fst" [vPlInit1] (by decide +kernel),
    construct sourceTheory "snd" [vPlInit1] (by decide +kernel),
    construct sourceTheory "snd" [vPlInit2] (by decide +kernel),
    publicName sourceTheory "?spiI1",
    construct sourceTheory "pair" [vSpiI1, vPlInitTail] (by decide +kernel),
    construct sourceTheory "pair" [vAuthI, vPlInit2'] (by decide +kernel),
    construct sourceTheory "pair" [vIdInit, vPlInit1'] (by decide +kernel),
    construct sourceTheory "senc" [vPlInit', vSkEi] (by decide +kernel),
    construct sourceTheory "hmac" [vPlInit', vSkAi] (by decide +kernel),
    publicName sourceTheory "IKE_AUTH",
    publicName sourceTheory "msg2",
    publicName sourceTheory "flag_i",
    construct sourceTheory "pair" [vEncrInit', vIntegInit'] (by decide +kernel),
    construct sourceTheory "pair" [vFlagI, vMsg3_5'] (by decide +kernel),
    construct sourceTheory "pair" [vMsg2, vMsg3_4'] (by decide +kernel),
    construct sourceTheory "pair" [vIkeAuth, vMsg3_3'] (by decide +kernel),
    construct sourceTheory "pair" [vSpiResp, vMsg3_2'] (by decide +kernel),
    construct sourceTheory "pair" [vSpiInit, vMsg3_1'] (by decide +kernel),
    send sourceTheory vMsg3Full',
    -- 89..90: IKE_AUTH_R (accepts ?spiI1, picks fresh ~SPIr2 = 12)
    fresh sourceTheory 12,
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
        fresh := [("SPIr2", 12)],
        messages := [("ID_init", vIdInit), ("ID_resp", vIdResp), ("S", vS),
          ("SKEYSEED", vSkeyseed), ("SPI_init", vSpiInit), ("SPI_resp", vSpiResp),
          ("SPIi2", vSpiI1), ("id_ppk", vIdPpk), ("msg1", vMsg1Full),
          ("msg2", vMsg2Full), ("n_init", vNInit), ("n_resp", vNResp),
          ("ppk", vPpk), ("psk", vPsk)],
        publicNames := [("I", "$I"), ("R", "$R")] },
    -- 91..114: MITM msg4 -> msg4' (replace ~SPIr2 with ?spiR)
    observe sourceTheory vMsg4Full,
    construct sourceTheory "snd" [vMsg4Full] (by decide +kernel),
    construct sourceTheory "snd" [vMsg4_1] (by decide +kernel),
    construct sourceTheory "snd" [vMsg4_2] (by decide +kernel),
    construct sourceTheory "snd" [vMsg4_3] (by decide +kernel),
    construct sourceTheory "snd" [vMsg4_4] (by decide +kernel),
    construct sourceTheory "fst" [vMsg4_5] (by decide +kernel),
    construct sourceTheory "sdec" [vEncrResp, vSkEr] (by decide +kernel),
    construct sourceTheory "fst" [vPlResp] (by decide +kernel),
    construct sourceTheory "snd" [vPlResp] (by decide +kernel),
    construct sourceTheory "fst" [vPlResp1] (by decide +kernel),
    publicName sourceTheory "?spiR",
    publicName sourceTheory "ppk_identity",
    construct sourceTheory "pair" [vSpiR, vPpkIdTag] (by decide +kernel),
    construct sourceTheory "pair" [vAuthR, vPlResp2'] (by decide +kernel),
    construct sourceTheory "pair" [vIdResp, vPlResp1'] (by decide +kernel),
    construct sourceTheory "senc" [vPlResp', vSkEr] (by decide +kernel),
    construct sourceTheory "hmac" [vPlResp', vSkAr] (by decide +kernel),
    publicName sourceTheory "flag_r",
    construct sourceTheory "pair" [vEncrResp', vIntegResp'] (by decide +kernel),
    construct sourceTheory "pair" [vFlagR, vMsg4_5'] (by decide +kernel),
    construct sourceTheory "pair" [vMsg2, vMsg4_4'] (by decide +kernel),
    construct sourceTheory "pair" [vIkeAuth, vMsg4_3'] (by decide +kernel),
    construct sourceTheory "pair" [vSpiResp, vMsg4_2'] (by decide +kernel),
    construct sourceTheory "pair" [vSpiInit, vMsg4_1'] (by decide +kernel),
    send sourceTheory vMsg4Full',
    -- 117: IKE_AUTH_COMPLETE (accepts ?spiR with original ~SPIi2)
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        messages := [("ID_init", vIdInit), ("ID_resp", vIdResp),
          ("SK_ai", vSkAi), ("SK_ar", vSkAr), ("SK_d", vSkD),
          ("SK_ei", vSkEi), ("SK_er", vSkEr), ("SK_pi", vSkPi), ("SK_pr", vSkPr),
          ("SPI_init", vSpiInit), ("SPI_resp", vSpiResp),
          ("SPIi2", vSpiI2), ("SPIr2", vSpiR),
          ("generatedKey", vGenKey), ("id_ppk", vIdPpk),
          ("msg1", vMsg1Full), ("msg2", vMsg2Full),
          ("n_init", vNInit), ("n_resp", vNResp),
          ("ppk", vPpk), ("psk", vPsk)],
        publicNames := [("I", "$I"), ("R", "$R")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_UniqueID {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniqueID" xs q) :
    (q = 2 ∧ xs = [cls vI.term, cls vIdInit.term]) ∨
    (q = 4 ∧ xs = [cls vR.term, cls vIdResp.term]) ∨
    (q = 9 ∧ xs = [cls vIdPpk.term, cls vPpk.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(2, [vI.term, vIdInit.term]), (4, [vR.term, vIdResp.term]), (9, [vIdPpk.term, vPpk.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr ⟨hq, ha.symm⟩)

private theorem possibilities_UniquePSK {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "UniquePSK" xs q) :
    (q = 6 ∧ xs = [cls vI.term, cls vR.term, cls vPsk.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(6, [vI.term, vR.term, vPsk.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_UniqueID : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID.deep := by
  intro θ _
  change (∀ (msg_ID : Message), InDomain sourceTheory.sig .msg msg_ID → (∀ (msg_o1 : Message), InDomain sourceTheory.sig .msg msg_o1 → (∀ (msg_o2 : Message), InDomain sourceTheory.sig .msg msg_o2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID, cls msg_o1] time_i) ∧ (observed "UniqueID" [cls msg_ID, cls msg_o2] time_j)) → (EqE sourceTheory.sig.equations msg_o1 msg_o2)))))))
  intro msg_ID _ msg_o1 _ msg_o2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UniqueID h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UniqueID h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls vI.term ≠ cls vR.term :=
    distinctFreeMessages vI.term vR.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls vI.term ≠ cls vIdPpk.term :=
    distinctFreeMessages vI.term vIdPpk.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls vR.term ≠ cls vIdPpk.term :=
    distinctFreeMessages vR.term vIdPpk.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_UniqueID2 : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniqueID2.deep := by
  intro θ _
  change (∀ (msg_ID1 : Message), InDomain sourceTheory.sig .msg msg_ID1 → (∀ (msg_ID2 : Message), InDomain sourceTheory.sig .msg msg_ID2 → (∀ (msg_o : Message), InDomain sourceTheory.sig .msg msg_o → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniqueID" [cls msg_ID1, cls msg_o] time_i) ∧ (observed "UniqueID" [cls msg_ID2, cls msg_o] time_j)) → (EqE sourceTheory.sig.equations msg_ID1 msg_ID2)))))))
  intro msg_ID1 _ msg_ID2 _ msg_o _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UniqueID h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UniqueID h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls vIdInit.term ≠ cls vIdResp.term :=
    distinctFreeMessages vIdInit.term vIdResp.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls vIdInit.term ≠ cls vPpk.term :=
    distinctFreeMessages vIdInit.term vPpk.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls vIdResp.term ≠ cls vPpk.term :=
    distinctFreeMessages vIdResp.term vPpk.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_UniquePSK : Models sourceTheory.sig (actionsTrace witness) IKEv2PSK_main.UniquePSK.deep := by
  intro θ _
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R → (∀ (msg_psk1 : Message), InDomain sourceTheory.sig .msg msg_psk1 → (∀ (msg_psk2 : Message), InDomain sourceTheory.sig .msg msg_psk2 → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk1] time_i) ∧ (observed "UniquePSK" [cls msg_I, cls msg_R, cls msg_psk2] time_j)) → (EqE sourceTheory.sig.equations msg_psk1 msg_psk2))))))))
  intro msg_I _ msg_R _ msg_psk1 _ msg_psk2 _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_UniquePSK h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_UniquePSK h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [IKEv2PSK_main.UniqueID.deep, IKEv2PSK_main.UniqueID2.deep, IKEv2PSK_main.UniquePSK.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_UniqueID
  · exact law_UniqueID2
  · exact law_UniquePSK

theorem proof : IKEv2PSK_main.Initial_child_non_injective_agreement_I_counterexample := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  change ∃ (msg_spiI : Message), InDomain sourceTheory.sig .msg msg_spiI ∧
    ∃ (msg_spiR : Message), InDomain sourceTheory.sig .msg msg_spiR ∧
    ∃ (msg_spiI1 : Message), InDomain sourceTheory.sig .msg msg_spiI1 ∧
    ∃ (msg_spiR1 : Message), InDomain sourceTheory.sig .msg msg_spiR1 ∧
    ∃ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I ∧
    ∃ (msg_R : Message), InDomain sourceTheory.sig .msg msg_R ∧
    ∃ (msg_Key : Message), InDomain sourceTheory.sig .msg msg_Key ∧
    ∃ (time_i : Rat), ∃ (time_j : Rat),
      observed "IKE_ChildSA_InitialI" [cls msg_spiI, cls msg_spiR, cls msg_I, cls msg_R, cls msg_Key] time_i ∧
      observed "IKE_ChildSA_InitialR" [cls msg_spiI1, cls msg_spiR1, cls msg_I, cls msg_R, cls msg_Key] time_j ∧
      time_j < time_i ∧
      ¬ EqE sourceTheory.sig.equations msg_spiI msg_spiI1 ∧
      ¬ EqE sourceTheory.sig.equations msg_spiR msg_spiR1
  refine ⟨vSpiI2.term, vSpiI2.built, vSpiR.term, vSpiR.built, vSpiI1.term, vSpiI1.built, vSpiR2.term, vSpiR2.built, vI.term, vI.built, vR.term, vR.built, vKeys2.term, vKeys2.built, 118, 91, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hasAction_sound (i := 117) (rep := rep) («as» := witness)
      (name := "IKE_ChildSA_InitialI")
      (args := [vSpiI2.term, vSpiR.term, vI.term, vR.term, vKeys2.term]) (by decide +kernel)
  · exact hasAction_sound (i := 90) (rep := rep) («as» := witness)
      (name := "IKE_ChildSA_InitialR")
      (args := [vSpiI1.term, vSpiR2.term, vI.term, vR.term, vKeys2.term]) (by decide +kernel)
  · decide
  · intro h
    exact absurd (Msg.cls_eq_iff.mpr h)
      (distinctFreeMessages vSpiI2.term vSpiI1.term (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · intro h
    exact absurd (Msg.cls_eq_iff.mpr h)
      (distinctFreeMessages vSpiR.term vSpiR2.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

#tamarin_check_axioms proof

end IKEv2PSK_main.Initial_child_non_injective_agreement_I_counterexample
