import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth
open Tamarin.Semantics GroundExecution
open Visa_PinPlasticAppleSamsung

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Visa_PinPlasticAppleSamsung.deep

private def m0 : Value sourceTheory.sig := .pub "READRECORD"
private def m1 : Value sourceTheory.sig := .pub "?WUPA.1"
private def m2 : Value sourceTheory.sig := .pub "VISA_AID"
private def m3 : Value sourceTheory.sig := .pub "?WUPA"
private def m4 : Value sourceTheory.sig := .pub "?cvmReq"
private def m5 : Value sourceTheory.sig := .pub "notset"
private def m6 : Value sourceTheory.sig := .pub "?amount"
private def m7 : Value sourceTheory.sig := .pub "?UN.1"
private def m8 : Value sourceTheory.sig := .app "pair" [m4, m5] (by decide)
private def m9 : Value sourceTheory.sig := .app "pair" [m6, m7] (by decide)
private def m10 : Value sourceTheory.sig := .pub "GPO"
private def m11 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .pub "Samsung"
private def m14 : Value sourceTheory.sig := .pub "02"
private def m15 : Value sourceTheory.sig := .pub "$Bank"
private def m16 : Value sourceTheory.sig := .fresh 15
private def m17 : Value sourceTheory.sig := .app "pk" [m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "$CA"
private def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m15, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m14, m20] (by decide)
private def m22 : Value sourceTheory.sig := .fresh 10
private def m23 : Value sourceTheory.sig := .app "sign" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m21, m23] (by decide)
def m25 : Value sourceTheory.sig := .pub "transit"
private def m26 : Value sourceTheory.sig := .pub "EMV"
private def m27 : Value sourceTheory.sig := .pub "DDA"
private def m28 : Value sourceTheory.sig := .app "pair" [m26, m27] (by decide)
private def m29 : Value sourceTheory.sig := .pub "04"
def m30 : Value sourceTheory.sig := .fresh 26
private def m31 : Value sourceTheory.sig := .fresh 28
private def m32 : Value sourceTheory.sig := .app "pk" [m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m32, m15] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m30, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "pair" [m29, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "sign" [m35, m16] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .fresh 27
private def m39 : Value sourceTheory.sig := .pub "ignoredMagic"
def m40 : Value sourceTheory.sig := .pub "amount_zero"
private def m41 : Value sourceTheory.sig := .pub "no_cvm_req"
private def m42 : Value sourceTheory.sig := .pub "onlineOffline"
private def m43 : Value sourceTheory.sig := .app "pair" [m41, m42] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 54
private def m45 : Value sourceTheory.sig := .app "pair" [m40, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m43, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m10, m46] (by decide)
private def m48 : Value sourceTheory.sig := .pub "NoCDCVM"
private def m49 : Value sourceTheory.sig := .app "pair" [m13, m48] (by decide)
private def m50 : Value sourceTheory.sig := .fresh 60
private def m51 : Value sourceTheory.sig := .app "aenc" [m50, m38] (by decide)
private def m52 : Value sourceTheory.sig := .app "pair" [m50, m49] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m28, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m46, m53] (by decide)
def m55 : Value sourceTheory.sig := .app "MAC" [m51, m54] (by decide)
private def m56 : Value sourceTheory.sig := .pub "Online_Not_Pin_Req"
private def m57 : Value sourceTheory.sig := .pub "CTQ_CDCVM_not_used"
private def m58 : Value sourceTheory.sig := .app "pair" [m56, m57] (by decide)
private def m59 : Value sourceTheory.sig := .pub "95"
private def m60 : Value sourceTheory.sig := .fresh 61
private def m61 : Value sourceTheory.sig := .app "pair" [m60, m58] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m40, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m44, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m50, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m59, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "h" [m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m50, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m59, m67] (by decide)
def m69 : Value sourceTheory.sig := .app "sign" [m68, m31] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m69, m30] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m58, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m50, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m55, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m49, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m28, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m24, m61] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m37, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m30, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pk" [m22] (by decide)
private def m80 : Value sourceTheory.sig := .pub "03"
private def m81 : Value sourceTheory.sig := .app "pair" [m79, m18] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m18, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m80, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "sign" [m83, m22] (by decide)
def m85 : Value sourceTheory.sig := .pub "$Term"
private def m86 : Value sourceTheory.sig := .fresh 74
private def m87 : Value sourceTheory.sig := .app "pair" [m30, m25] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m50, m87] (by decide)
private def m89 : Value sourceTheory.sig := .app "pair" [m55, m88] (by decide)
private def m90 : Value sourceTheory.sig := .app "pair" [m49, m89] (by decide)
private def m91 : Value sourceTheory.sig := .app "pair" [m28, m90] (by decide)
private def m92 : Value sourceTheory.sig := .app "pair" [m46, m91] (by decide)
private def m93 : Value sourceTheory.sig := .fresh 29
private def m94 : Value sourceTheory.sig := .pub "Create_CA"
private def m95 : Value sourceTheory.sig := .pub "Create_Bank"
private def m96 : Value sourceTheory.sig := .pub "DeviceType"
private def m97 : Value sourceTheory.sig := .pub "Create_Visa_Phone_notAuthenticatedAIP"
private def m98 : Value sourceTheory.sig := .pub "MCCtype"
private def m99 : Value sourceTheory.sig := .pub "Create_Terminal"
private def m100 : Value sourceTheory.sig := .pub "Terminal_Sends_PreTransaction_NFC_Data"
private def m101 : Value sourceTheory.sig := .pub "NonApple_Ignores_MagicBytes_unlocked_Processes_WUPA"
private def m102 : Value sourceTheory.sig := .pub "Device_Responds_To_GPO_High_Or_Low_CDCVM_Visa"
private def m103 : Value sourceTheory.sig := .pub "SamsungOrPlastic_Ignores_MagicBytes_locked_Processes_WUPA"
private def m104 : Value sourceTheory.sig := .pub "Create_Amounts"
private def m105 : Value sourceTheory.sig := .pub "Terminal_Sends_GPO_HL0_Transit_Visa"
private def m106 : Value sourceTheory.sig := .pub "Samsung_Responds_To_GPO_noCDCVM_OnlineOffline_Visa"
private def m107 : Value sourceTheory.sig := .pub "Terminal_Process_AC_fDDAmode"
private def m108 : Value sourceTheory.sig := .pub "Card_Responds_To_READRECORD"
private def m109 : Value sourceTheory.sig := .pub "Terminal_Checks_SDAD"
private def m110 : Value sourceTheory.sig := .pub "Bank_response_to_Terminal"
private def m111 : Value sourceTheory.sig := .pub "Ignored"
private def m112 : Value sourceTheory.sig := .pub "Plastic"
private def m113 : Value sourceTheory.sig := .pub "TapnPinPlastic"
private def m114 : Value sourceTheory.sig := .pub "Apple"
private def m115 : Value sourceTheory.sig := .pub "amount_high"
private def m116 : Value sourceTheory.sig := .pub "Amounts"
private def m117 : Value sourceTheory.sig := .pub "someMagic"

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "READRECORD",
    send sourceTheory m0,
    publicName sourceTheory "?WUPA.1",
    send sourceTheory m1,
    publicName sourceTheory "VISA_AID",
    send sourceTheory m2,
    publicName sourceTheory "?WUPA",
    send sourceTheory m3,
    publicName sourceTheory "GPO",
    publicName sourceTheory "?cvmReq",
    publicName sourceTheory "notset",
    construct sourceTheory "pair" [m4, m5] (by decide +kernel),
    publicName sourceTheory "?amount",
    publicName sourceTheory "?UN.1",
    construct sourceTheory "pair" [m6, m7] (by decide +kernel),
    construct sourceTheory "pair" [m8, m9] (by decide +kernel),
    construct sourceTheory "pair" [m10, m11] (by decide +kernel),
    send sourceTheory m12,
    fresh sourceTheory 10,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("privkCA", 10)],
        publicNames := [("CA", "$CA")] },
    fresh sourceTheory 15,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("privkBank", 15), ("privkCA", 10)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    -- DeviceType
    GroundBindings.protocolStep sourceTheory 3 (by decide) {},
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    fresh sourceTheory 28,
    fresh sourceTheory 29,
    -- Create_Visa_notAuthenticatedAIP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("KM", 27), ("PIN", 29), ("Track2", 26), ("privkBank", 15), ("privkCard", 28)],
        messages := [("DeviceType", m13), ("certBank", m24)],
        publicNames := [("Bank", "$Bank")] },
    -- MCCcodes
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        messages := [("mccType", m25)],
        publicNames := [("Term", "$Term")] },
    -- Terminal_Sends_PreTransaction_NFC_Data_Transit
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        publicNames := [("Term", "$Term")] },
    -- Ignores_MagicBytes_AnyPhone_Unlocked_Processes_WUPA
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("KM", 27), ("PIN", 29), ("Track2", 26), ("privkCard", 28)],
        messages := [("DeviceType", m13), ("WUPA", m3), ("cardAIP", m28), ("certBank", m24), ("certCard", m37), ("pubkCard", m32)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 44,
    -- Device_Responds_To_GPO_High_Or_Low_CDCVM_Visa
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("ATC", 44), ("PIN", 29)],
        messages := [("AIP", m28), ("DeviceType", m13), ("KM", m38), ("MagicBytes", m39), ("Track2", m30), ("UN", m7), ("amount", m6), ("certBank", m24), ("certCard", m37), ("cvmReq", m4), ("privkCard", m31), ("pubkCard", m32)],
        publicNames := [("Bank", "$Bank")] },
    -- Ignores_MagicBytes_SamsungOrPlastic_locked_Processes_WUPA
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("KM", 27), ("PIN", 29), ("Track2", 26), ("privkCard", 28)],
        messages := [("DeviceType", m13), ("WUPA", m1), ("cardAIP", m28), ("certBank", m24), ("certCard", m37), ("pubkCard", m32)],
        publicNames := [("Bank", "$Bank")] },
    -- Create_Amounts
    GroundBindings.protocolStep sourceTheory 8 (by decide) {},
    fresh sourceTheory 54,
    -- Terminal_Sends_GPO_LowOr0_Transit_Visa
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
        fresh := [("UN", 54)],
        messages := [("amount", m40)],
        publicNames := [("Term", "$Term")] },
    observe sourceTheory m47,
    send sourceTheory m47,
    fresh sourceTheory 60,
    fresh sourceTheory 61,
    -- Samsung_Responds_To_GPO_Zero_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("ATC", 60), ("Nc", 61), ("PIN", 29)],
        messages := [("AIP", m28), ("KM", m38), ("MagicBytes", m39), ("Track2", m30), ("UN", m44), ("certBank", m24), ("certCard", m37), ("cvmReq", m41), ("privkCard", m31), ("pubkCard", m32)],
        publicNames := [("Bank", "$Bank")] },
    observe sourceTheory m75,
    send sourceTheory m75,
    -- Terminal_Process_AC_fDDAmode
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
        messages := [("AC", m55), ("AIP", m28), ("ATC", m50), ("CTQ", m58), ("IAD", m49), ("MCC", m25), ("PDOL_DATA", m46), ("SDAD", m69), ("Track2", m30)],
        publicNames := [("Term", "$Term")] },
    -- Card_Responds_To_READRECORD
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("PIN", 29)],
        messages := [("AIP", m28), ("CTQ", m58), ("DeviceType", m13), ("KM", m38), ("Nc", m60), ("Track2", m30), ("certBank", m24), ("certCard", m37), ("privkCard", m31), ("pubkCard", m32)],
        publicNames := [("Bank", "$Bank")] },
    observe sourceTheory m78,
    send sourceTheory m78,
    fresh sourceTheory 74,
    -- Terminal_Checks_SDAD_Without_authAIP
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("sessionID", 74)],
        messages := [("AC", m55), ("AIP", m28), ("ATC", m50), ("CTQ", m58), ("IAD", m49), ("MCC", m25), ("Nc", m60), ("SDAD", m69), ("TTQ", m43), ("Track2", m30), ("UN", m44), ("amount", m40), ("pubkBank", m17), ("pubkCA", m79), ("pubkCard", m32), ("sigBank", m36), ("sigCA", m23), ("sign1", m84)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Term", "$Term")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m15), ("S", m85), ("channelID", m86), ("msg", m92)] },
    -- Bank_response_to_Terminal_NoPIN
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("AIP", m28), ("ATC", m50), ("DeviceType", m13), ("IAD", m49), ("KM", m38), ("MCC", m25), ("PIN", m93), ("TTQ", m43), ("Track2", m30), ("UN", m44), ("amount", m40), ("certBank", m24), ("certCard", m37), ("privkCard", m31), ("pubkCard", m32), ("sessionID", m86)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Accepts_Amount {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Accepts_Amount" xs q) :
    (q = 53 ∧ xs = [cls m55.term, cls m30.term, cls m40.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(53, [m55.term, m30.term, m40.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_CardRespondsToReadRecord {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CardRespondsToReadRecord" xs q) :
    (q = 47 ∧ xs = [cls m30.term, cls m58.term, cls m37.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(47, [m30.term, m58.term, m37.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ExecOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ExecOnce" xs q) :
    (q = 20 ∧ xs = [cls m94.term]) ∨
    (q = 22 ∧ xs = [cls m95.term]) ∨
    (q = 23 ∧ xs = [cls m96.term]) ∨
    (q = 28 ∧ xs = [cls m97.term]) ∨
    (q = 29 ∧ xs = [cls m98.term]) ∨
    (q = 30 ∧ xs = [cls m99.term]) ∨
    (q = 31 ∧ xs = [cls m100.term]) ∨
    (q = 32 ∧ xs = [cls m101.term]) ∨
    (q = 34 ∧ xs = [cls m102.term]) ∨
    (q = 35 ∧ xs = [cls m103.term]) ∨
    (q = 36 ∧ xs = [cls m104.term]) ∨
    (q = 38 ∧ xs = [cls m105.term]) ∨
    (q = 43 ∧ xs = [cls m106.term]) ∨
    (q = 46 ∧ xs = [cls m107.term]) ∨
    (q = 47 ∧ xs = [cls m108.term]) ∨
    (q = 51 ∧ xs = [cls m109.term]) ∨
    (q = 53 ∧ xs = [cls m110.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m94.term]), (22, [m95.term]), (23, [m96.term]), (28, [m97.term]), (29, [m98.term]), (30, [m99.term]), (31, [m100.term]), (32, [m101.term]), (34, [m102.term]), (35, [m103.term]), (36, [m104.term]), (38, [m105.term]), (43, [m106.term]), (46, [m107.term]), (47, [m108.term]), (51, [m109.term]), (53, [m110.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))))

private theorem possibilities_MagicBytesHandled {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "MagicBytesHandled" xs q) :
    (q = 32 ∧ xs = [cls m13.term, cls m111.term]) ∨
    (q = 35 ∧ xs = [cls m13.term, cls m111.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(32, [m13.term, m111.term]), (35, [m13.term, m111.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 32 ∧ xs = [cls m13.term, cls m112.term]) ∨
    (q = 32 ∧ xs = [cls m13.term, cls m113.term]) ∨
    (q = 34 ∧ xs = [cls m13.term, cls m112.term]) ∨
    (q = 34 ∧ xs = [cls m13.term, cls m113.term]) ∨
    (q = 35 ∧ xs = [cls m13.term, cls m114.term]) ∨
    (q = 38 ∧ xs = [cls m40.term, cls m115.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(32, [m13.term, m112.term]), (32, [m13.term, m113.term]), (34, [m13.term, m112.term]), (34, [m13.term, m113.term]), (35, [m13.term, m114.term]), (38, [m40.term, m115.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 30 ∧ xs = [cls m85.term]) ∨
    (q = 36 ∧ xs = [cls m116.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m85.term]), (36, [m116.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_SamsungRespondsGPONoCDCVMTransitVisa {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SamsungRespondsGPONoCDCVMTransitVisa" xs q) :
    (q = 43 ∧ xs = [cls m55.term, cls m30.term, cls m40.term, cls m44.term, cls m69.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(43, [m55.term, m30.term, m40.term, m44.term, m69.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_StoreCardWithoutAuthAIPOnPhone {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StoreCardWithoutAuthAIPOnPhone" xs q) :
    (q = 28 ∧ xs = [cls m13.term, cls m30.term, cls m37.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(28, [m13.term, m30.term, m37.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalCheckSDADWithoutAuthAIP {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalCheckSDADWithoutAuthAIP" xs q) :
    (q = 51 ∧ xs = [cls m85.term, cls m30.term, cls m40.term, cls m58.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(51, [m85.term, m30.term, m40.term, m58.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalCreated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalCreated" xs q) :
    (q = 30 ∧ xs = [cls m85.term, cls m25.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m85.term, m25.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalProcessACfDDATransit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalProcessACfDDATransit" xs q) :
    (q = 46 ∧ xs = [cls m55.term, cls m30.term, cls m69.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(46, [m55.term, m30.term, m69.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalSendsAmountTransitVisa {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalSendsAmountTransitVisa" xs q) :
    (q = 38 ∧ xs = [cls m85.term, cls m40.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m85.term, m40.term, m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalSendsWUPA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalSendsWUPA" xs q) :
    (q = 31 ∧ xs = [cls m85.term, cls m117.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(31, [m85.term, m117.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_once : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.once.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Once" [cls msg_a] time_i) ∧ (observed "Once" [cls msg_a] time_j)) → (time_i = time_j)))))
  intro msg_a _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Once h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Once h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m116.term ≠ cls m85.term :=
    distinctFreeMessages m116.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "Neq" [cls msg_a, cls msg_a] time_i) → False)))
  intro msg_a _ time_i
  rintro h0
  have rows_h0 := possibilities_Neq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m114.term ≠ cls m112.term :=
    distinctFreeMessages m114.term m112.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m114.term ≠ cls m13.term :=
    distinctFreeMessages m114.term m13.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m114.term ≠ cls m113.term :=
    distinctFreeMessages m114.term m113.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m114.term ≠ cls m115.term :=
    distinctFreeMessages m114.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m114.term ≠ cls m40.term :=
    distinctFreeMessages m114.term m40.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m112.term ≠ cls m13.term :=
    distinctFreeMessages m112.term m13.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m112.term ≠ cls m113.term :=
    distinctFreeMessages m112.term m113.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m112.term ≠ cls m115.term :=
    distinctFreeMessages m112.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m112.term ≠ cls m40.term :=
    distinctFreeMessages m112.term m40.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m13.term ≠ cls m113.term :=
    distinctFreeMessages m13.term m113.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m13.term ≠ cls m115.term :=
    distinctFreeMessages m13.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m13.term ≠ cls m40.term :=
    distinctFreeMessages m13.term m40.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart12 : cls m113.term ≠ cls m115.term :=
    distinctFreeMessages m113.term m115.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart13 : cls m113.term ≠ cls m40.term :=
    distinctFreeMessages m113.term m40.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart14 : cls m115.term ≠ cls m40.term :=
    distinctFreeMessages m115.term m40.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.equal.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Visa_PinPlasticAppleSamsung.once.deep, Visa_PinPlasticAppleSamsung.not_equal.deep, Visa_PinPlasticAppleSamsung.equal.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_once
  · exact law_not_equal
  · exact law_equal

theorem execOnce : (∀ (msg_event : Message), InDomain sourceTheory.sig .msg msg_event → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ExecOnce" [cls msg_event] time_x) ∧ (observed "ExecOnce" [cls msg_event] time_y)) → (time_x = time_y))))) := by
  intro msg_event _ time_x time_y
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_ExecOnce h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_ExecOnce h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m110.term ≠ cls m108.term :=
    distinctFreeMessages m110.term m108.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m110.term ≠ cls m104.term :=
    distinctFreeMessages m110.term m104.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m110.term ≠ cls m95.term :=
    distinctFreeMessages m110.term m95.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m110.term ≠ cls m94.term :=
    distinctFreeMessages m110.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m110.term ≠ cls m99.term :=
    distinctFreeMessages m110.term m99.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m110.term ≠ cls m97.term :=
    distinctFreeMessages m110.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m110.term ≠ cls m96.term :=
    distinctFreeMessages m110.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m110.term ≠ cls m102.term :=
    distinctFreeMessages m110.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m110.term ≠ cls m98.term :=
    distinctFreeMessages m110.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m110.term ≠ cls m101.term :=
    distinctFreeMessages m110.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m110.term ≠ cls m103.term :=
    distinctFreeMessages m110.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m110.term ≠ cls m106.term :=
    distinctFreeMessages m110.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart12 : cls m110.term ≠ cls m109.term :=
    distinctFreeMessages m110.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart13 : cls m110.term ≠ cls m107.term :=
    distinctFreeMessages m110.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart14 : cls m110.term ≠ cls m105.term :=
    distinctFreeMessages m110.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart15 : cls m110.term ≠ cls m100.term :=
    distinctFreeMessages m110.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart16 : cls m108.term ≠ cls m104.term :=
    distinctFreeMessages m108.term m104.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart17 : cls m108.term ≠ cls m95.term :=
    distinctFreeMessages m108.term m95.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart18 : cls m108.term ≠ cls m94.term :=
    distinctFreeMessages m108.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart19 : cls m108.term ≠ cls m99.term :=
    distinctFreeMessages m108.term m99.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart20 : cls m108.term ≠ cls m97.term :=
    distinctFreeMessages m108.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart21 : cls m108.term ≠ cls m96.term :=
    distinctFreeMessages m108.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart22 : cls m108.term ≠ cls m102.term :=
    distinctFreeMessages m108.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart23 : cls m108.term ≠ cls m98.term :=
    distinctFreeMessages m108.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart24 : cls m108.term ≠ cls m101.term :=
    distinctFreeMessages m108.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart25 : cls m108.term ≠ cls m103.term :=
    distinctFreeMessages m108.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart26 : cls m108.term ≠ cls m106.term :=
    distinctFreeMessages m108.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart27 : cls m108.term ≠ cls m109.term :=
    distinctFreeMessages m108.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart28 : cls m108.term ≠ cls m107.term :=
    distinctFreeMessages m108.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart29 : cls m108.term ≠ cls m105.term :=
    distinctFreeMessages m108.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart30 : cls m108.term ≠ cls m100.term :=
    distinctFreeMessages m108.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart31 : cls m104.term ≠ cls m95.term :=
    distinctFreeMessages m104.term m95.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart32 : cls m104.term ≠ cls m94.term :=
    distinctFreeMessages m104.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart33 : cls m104.term ≠ cls m99.term :=
    distinctFreeMessages m104.term m99.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart34 : cls m104.term ≠ cls m97.term :=
    distinctFreeMessages m104.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart35 : cls m104.term ≠ cls m96.term :=
    distinctFreeMessages m104.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart36 : cls m104.term ≠ cls m102.term :=
    distinctFreeMessages m104.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart37 : cls m104.term ≠ cls m98.term :=
    distinctFreeMessages m104.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart38 : cls m104.term ≠ cls m101.term :=
    distinctFreeMessages m104.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart39 : cls m104.term ≠ cls m103.term :=
    distinctFreeMessages m104.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart40 : cls m104.term ≠ cls m106.term :=
    distinctFreeMessages m104.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart41 : cls m104.term ≠ cls m109.term :=
    distinctFreeMessages m104.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart42 : cls m104.term ≠ cls m107.term :=
    distinctFreeMessages m104.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart43 : cls m104.term ≠ cls m105.term :=
    distinctFreeMessages m104.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart44 : cls m104.term ≠ cls m100.term :=
    distinctFreeMessages m104.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart45 : cls m95.term ≠ cls m94.term :=
    distinctFreeMessages m95.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart46 : cls m95.term ≠ cls m99.term :=
    distinctFreeMessages m95.term m99.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart47 : cls m95.term ≠ cls m97.term :=
    distinctFreeMessages m95.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart48 : cls m95.term ≠ cls m96.term :=
    distinctFreeMessages m95.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart49 : cls m95.term ≠ cls m102.term :=
    distinctFreeMessages m95.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart50 : cls m95.term ≠ cls m98.term :=
    distinctFreeMessages m95.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart51 : cls m95.term ≠ cls m101.term :=
    distinctFreeMessages m95.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart52 : cls m95.term ≠ cls m103.term :=
    distinctFreeMessages m95.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart53 : cls m95.term ≠ cls m106.term :=
    distinctFreeMessages m95.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart54 : cls m95.term ≠ cls m109.term :=
    distinctFreeMessages m95.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart55 : cls m95.term ≠ cls m107.term :=
    distinctFreeMessages m95.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart56 : cls m95.term ≠ cls m105.term :=
    distinctFreeMessages m95.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart57 : cls m95.term ≠ cls m100.term :=
    distinctFreeMessages m95.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart58 : cls m94.term ≠ cls m99.term :=
    distinctFreeMessages m94.term m99.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart59 : cls m94.term ≠ cls m97.term :=
    distinctFreeMessages m94.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart60 : cls m94.term ≠ cls m96.term :=
    distinctFreeMessages m94.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart61 : cls m94.term ≠ cls m102.term :=
    distinctFreeMessages m94.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart62 : cls m94.term ≠ cls m98.term :=
    distinctFreeMessages m94.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart63 : cls m94.term ≠ cls m101.term :=
    distinctFreeMessages m94.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart64 : cls m94.term ≠ cls m103.term :=
    distinctFreeMessages m94.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart65 : cls m94.term ≠ cls m106.term :=
    distinctFreeMessages m94.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart66 : cls m94.term ≠ cls m109.term :=
    distinctFreeMessages m94.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart67 : cls m94.term ≠ cls m107.term :=
    distinctFreeMessages m94.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart68 : cls m94.term ≠ cls m105.term :=
    distinctFreeMessages m94.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart69 : cls m94.term ≠ cls m100.term :=
    distinctFreeMessages m94.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart70 : cls m99.term ≠ cls m97.term :=
    distinctFreeMessages m99.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart71 : cls m99.term ≠ cls m96.term :=
    distinctFreeMessages m99.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart72 : cls m99.term ≠ cls m102.term :=
    distinctFreeMessages m99.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart73 : cls m99.term ≠ cls m98.term :=
    distinctFreeMessages m99.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart74 : cls m99.term ≠ cls m101.term :=
    distinctFreeMessages m99.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart75 : cls m99.term ≠ cls m103.term :=
    distinctFreeMessages m99.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart76 : cls m99.term ≠ cls m106.term :=
    distinctFreeMessages m99.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart77 : cls m99.term ≠ cls m109.term :=
    distinctFreeMessages m99.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart78 : cls m99.term ≠ cls m107.term :=
    distinctFreeMessages m99.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart79 : cls m99.term ≠ cls m105.term :=
    distinctFreeMessages m99.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart80 : cls m99.term ≠ cls m100.term :=
    distinctFreeMessages m99.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart81 : cls m97.term ≠ cls m96.term :=
    distinctFreeMessages m97.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart82 : cls m97.term ≠ cls m102.term :=
    distinctFreeMessages m97.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart83 : cls m97.term ≠ cls m98.term :=
    distinctFreeMessages m97.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart84 : cls m97.term ≠ cls m101.term :=
    distinctFreeMessages m97.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart85 : cls m97.term ≠ cls m103.term :=
    distinctFreeMessages m97.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart86 : cls m97.term ≠ cls m106.term :=
    distinctFreeMessages m97.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart87 : cls m97.term ≠ cls m109.term :=
    distinctFreeMessages m97.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart88 : cls m97.term ≠ cls m107.term :=
    distinctFreeMessages m97.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart89 : cls m97.term ≠ cls m105.term :=
    distinctFreeMessages m97.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart90 : cls m97.term ≠ cls m100.term :=
    distinctFreeMessages m97.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart91 : cls m96.term ≠ cls m102.term :=
    distinctFreeMessages m96.term m102.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart92 : cls m96.term ≠ cls m98.term :=
    distinctFreeMessages m96.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart93 : cls m96.term ≠ cls m101.term :=
    distinctFreeMessages m96.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart94 : cls m96.term ≠ cls m103.term :=
    distinctFreeMessages m96.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart95 : cls m96.term ≠ cls m106.term :=
    distinctFreeMessages m96.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart96 : cls m96.term ≠ cls m109.term :=
    distinctFreeMessages m96.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart97 : cls m96.term ≠ cls m107.term :=
    distinctFreeMessages m96.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart98 : cls m96.term ≠ cls m105.term :=
    distinctFreeMessages m96.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart99 : cls m96.term ≠ cls m100.term :=
    distinctFreeMessages m96.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart100 : cls m102.term ≠ cls m98.term :=
    distinctFreeMessages m102.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart101 : cls m102.term ≠ cls m101.term :=
    distinctFreeMessages m102.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart102 : cls m102.term ≠ cls m103.term :=
    distinctFreeMessages m102.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart103 : cls m102.term ≠ cls m106.term :=
    distinctFreeMessages m102.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart104 : cls m102.term ≠ cls m109.term :=
    distinctFreeMessages m102.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart105 : cls m102.term ≠ cls m107.term :=
    distinctFreeMessages m102.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart106 : cls m102.term ≠ cls m105.term :=
    distinctFreeMessages m102.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart107 : cls m102.term ≠ cls m100.term :=
    distinctFreeMessages m102.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart108 : cls m98.term ≠ cls m101.term :=
    distinctFreeMessages m98.term m101.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart109 : cls m98.term ≠ cls m103.term :=
    distinctFreeMessages m98.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart110 : cls m98.term ≠ cls m106.term :=
    distinctFreeMessages m98.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart111 : cls m98.term ≠ cls m109.term :=
    distinctFreeMessages m98.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart112 : cls m98.term ≠ cls m107.term :=
    distinctFreeMessages m98.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart113 : cls m98.term ≠ cls m105.term :=
    distinctFreeMessages m98.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart114 : cls m98.term ≠ cls m100.term :=
    distinctFreeMessages m98.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart115 : cls m101.term ≠ cls m103.term :=
    distinctFreeMessages m101.term m103.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart116 : cls m101.term ≠ cls m106.term :=
    distinctFreeMessages m101.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart117 : cls m101.term ≠ cls m109.term :=
    distinctFreeMessages m101.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart118 : cls m101.term ≠ cls m107.term :=
    distinctFreeMessages m101.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart119 : cls m101.term ≠ cls m105.term :=
    distinctFreeMessages m101.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart120 : cls m101.term ≠ cls m100.term :=
    distinctFreeMessages m101.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart121 : cls m103.term ≠ cls m106.term :=
    distinctFreeMessages m103.term m106.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart122 : cls m103.term ≠ cls m109.term :=
    distinctFreeMessages m103.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart123 : cls m103.term ≠ cls m107.term :=
    distinctFreeMessages m103.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart124 : cls m103.term ≠ cls m105.term :=
    distinctFreeMessages m103.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart125 : cls m103.term ≠ cls m100.term :=
    distinctFreeMessages m103.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart126 : cls m106.term ≠ cls m109.term :=
    distinctFreeMessages m106.term m109.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart127 : cls m106.term ≠ cls m107.term :=
    distinctFreeMessages m106.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart128 : cls m106.term ≠ cls m105.term :=
    distinctFreeMessages m106.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart129 : cls m106.term ≠ cls m100.term :=
    distinctFreeMessages m106.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart130 : cls m109.term ≠ cls m107.term :=
    distinctFreeMessages m109.term m107.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart131 : cls m109.term ≠ cls m105.term :=
    distinctFreeMessages m109.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart132 : cls m109.term ≠ cls m100.term :=
    distinctFreeMessages m109.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart133 : cls m107.term ≠ cls m105.term :=
    distinctFreeMessages m107.term m105.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart134 : cls m107.term ≠ cls m100.term :=
    distinctFreeMessages m107.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart135 : cls m105.term ≠ cls m100.term :=
    distinctFreeMessages m105.term m100.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

theorem proof : Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m30.term, m30.built, m37.term, m37.built, m85.term, m85.built, m117.term, m117.built, m40.term, m40.built, m44.term, m44.built, m55.term, m55.built, m69.term, m69.built, m58.term, m58.built, 28, 30, 31, 32, 38, 43, 46, 47, 51, 53,
    ⟨⟨28, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨30, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨31, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨32, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨38, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨43, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨46, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨47, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨51, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨⟨53, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (28 : Rat) < 30), ⟨(by decide : (30 : Rat) < 31), ⟨(by decide : (31 : Rat) < 32), ⟨(by decide : (32 : Rat) < 38), ⟨(by decide : (38 : Rat) < 43), ⟨(by decide : (43 : Rat) < 46), ⟨(by decide : (46 : Rat) < 47), ⟨(by decide : (47 : Rat) < 51), ⟨(by decide : (51 : Rat) < 53), ⟨(by rintro ⟨_, occurred⟩; exact absent (steps := witness) (by rfl) occurred), execOnce⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth
