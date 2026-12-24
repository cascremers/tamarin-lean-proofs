import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth
open Tamarin.Semantics GroundExecution
open Visa_PinPlasticAppleSamsung

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Visa_PinPlasticAppleSamsung.deep

private def m0 : Value sourceTheory.sig := .pub "?WUPA"
private def m1 : Value sourceTheory.sig := .pub "VISA_AID"
private def m2 : Value sourceTheory.sig := .pub "READRECORD"
private def m3 : Value sourceTheory.sig := .pub "?cvmReq"
private def m4 : Value sourceTheory.sig := .pub "onlineOffline"
private def m5 : Value sourceTheory.sig := .pub "amount_zero"
private def m6 : Value sourceTheory.sig := .pub "?UN.1"
private def m7 : Value sourceTheory.sig := .app "pair" [m3, m4] (by decide)
private def m8 : Value sourceTheory.sig := .app "pair" [m5, m6] (by decide)
private def m9 : Value sourceTheory.sig := .pub "GPO"
private def m10 : Value sourceTheory.sig := .app "pair" [m7, m8] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m9, m10] (by decide)
private def m12 : Value sourceTheory.sig := .pub "?WUPA.1"
private def m13 : Value sourceTheory.sig := .pub "Samsung"
private def m14 : Value sourceTheory.sig := .pub "02"
def m15 : Value sourceTheory.sig := .pub "$Bank"
private def m16 : Value sourceTheory.sig := .fresh 15
private def m17 : Value sourceTheory.sig := .app "pk" [m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "$CA"
private def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m20 : Value sourceTheory.sig := .app "pair" [m15, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m14, m20] (by decide)
private def m22 : Value sourceTheory.sig := .fresh 10
private def m23 : Value sourceTheory.sig := .app "sign" [m21, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m21, m23] (by decide)
private def m25 : Value sourceTheory.sig := .pub "EMV"
private def m26 : Value sourceTheory.sig := .pub "DDA"
def m27 : Value sourceTheory.sig := .app "pair" [m25, m26] (by decide)
private def m28 : Value sourceTheory.sig := .pub "04"
def m29 : Value sourceTheory.sig := .fresh 26
private def m30 : Value sourceTheory.sig := .fresh 28
private def m31 : Value sourceTheory.sig := .app "pk" [m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m31, m15] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m29, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m28, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "sign" [m34, m16] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m34, m35] (by decide)
private def m37 : Value sourceTheory.sig := .fresh 27
private def m38 : Value sourceTheory.sig := .pub "ignoredMagic"
def m39 : Value sourceTheory.sig := .pub "retail"
private def m40 : Value sourceTheory.sig := .pub "cvm_req"
private def m41 : Value sourceTheory.sig := .pub "notset"
private def m42 : Value sourceTheory.sig := .app "pair" [m40, m41] (by decide)
private def m43 : Value sourceTheory.sig := .pub "amount_high"
def m44 : Value sourceTheory.sig := .fresh 55
private def m45 : Value sourceTheory.sig := .app "pair" [m43, m44] (by decide)
def m46 : Value sourceTheory.sig := .app "pair" [m42, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m9, m46] (by decide)
private def m48 : Value sourceTheory.sig := .pub "Online_Not_Pin_Req"
private def m49 : Value sourceTheory.sig := .pub "CTQ_CDCVM_not_used"
private def m50 : Value sourceTheory.sig := .app "pair" [m48, m49] (by decide)
private def m51 : Value sourceTheory.sig := .fresh 37
private def m52 : Value sourceTheory.sig := .pub "CDCVM"
def m53 : Value sourceTheory.sig := .app "pair" [m13, m52] (by decide)
def m54 : Value sourceTheory.sig := .fresh 61
private def m55 : Value sourceTheory.sig := .app "aenc" [m54, m37] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m54, m53] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m27, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m46, m57] (by decide)
def m59 : Value sourceTheory.sig := .app "MAC" [m55, m58] (by decide)
private def m60 : Value sourceTheory.sig := .pub "CTQ_CDCVM_used"
private def m61 : Value sourceTheory.sig := .app "pair" [m48, m60] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m61, m29] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m54, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m59, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m53, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m27, m65] (by decide)
def m67 : Value sourceTheory.sig := .pub "$Term"
def m68 : Value sourceTheory.sig := .fresh 68
private def m69 : Value sourceTheory.sig := .app "pair" [m29, m39] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m54, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m59, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m53, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m27, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m46, m73] (by decide)
private def m75 : Value sourceTheory.sig := .fresh 29
private def m76 : Value sourceTheory.sig := .pub "Create_CA"
private def m77 : Value sourceTheory.sig := .pub "Create_Bank"
private def m78 : Value sourceTheory.sig := .pub "DeviceType"
private def m79 : Value sourceTheory.sig := .pub "Create_Visa_Phone_notAuthenticatedAIP"
private def m80 : Value sourceTheory.sig := .pub "SamsungOrPlastic_Ignores_MagicBytes_locked_Processes_WUPA"
private def m81 : Value sourceTheory.sig := .pub "Samsung_Responds_To_GPO_noCDCVM_OnlineOffline_Visa"
private def m82 : Value sourceTheory.sig := .pub "MCCtype"
private def m83 : Value sourceTheory.sig := .pub "Create_Terminal"
private def m84 : Value sourceTheory.sig := .pub "Terminal_Sends_PreTransaction_NFC_Data"
private def m85 : Value sourceTheory.sig := .pub "NonApple_Ignores_MagicBytes_unlocked_Processes_WUPA"
private def m86 : Value sourceTheory.sig := .pub "Create_Amounts"
private def m87 : Value sourceTheory.sig := .pub "Terminal_Sends_GPO_HL_Retail_Visa"
private def m88 : Value sourceTheory.sig := .pub "Device_Responds_To_GPO_High_Or_Low_CDCVM_Visa"
private def m89 : Value sourceTheory.sig := .pub "Card_Responds_To_READRECORD"
private def m90 : Value sourceTheory.sig := .pub "Terminal_Process_AC_High_CDCVM_EMVmode"
private def m91 : Value sourceTheory.sig := .pub "Bank_response_to_Terminal"
private def m92 : Value sourceTheory.sig := .pub "Ignored"
private def m93 : Value sourceTheory.sig := .pub "Apple"
private def m94 : Value sourceTheory.sig := .pub "Plastic"
private def m95 : Value sourceTheory.sig := .pub "TapnPinPlastic"
private def m96 : Value sourceTheory.sig := .pub "Amounts"
private def m97 : Value sourceTheory.sig := .pub "noMagic"

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?WUPA",
    send sourceTheory m0,
    publicName sourceTheory "VISA_AID",
    send sourceTheory m1,
    publicName sourceTheory "READRECORD",
    send sourceTheory m2,
    publicName sourceTheory "GPO",
    publicName sourceTheory "?cvmReq",
    publicName sourceTheory "onlineOffline",
    construct sourceTheory "pair" [m3, m4] (by decide +kernel),
    publicName sourceTheory "amount_zero",
    publicName sourceTheory "?UN.1",
    construct sourceTheory "pair" [m5, m6] (by decide +kernel),
    construct sourceTheory "pair" [m7, m8] (by decide +kernel),
    construct sourceTheory "pair" [m9, m10] (by decide +kernel),
    send sourceTheory m11,
    publicName sourceTheory "?WUPA.1",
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
    -- Ignores_MagicBytes_SamsungOrPlastic_locked_Processes_WUPA
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("KM", 27), ("PIN", 29), ("Track2", 26), ("privkCard", 28)],
        messages := [("DeviceType", m13), ("WUPA", m12), ("cardAIP", m27), ("certBank", m24), ("certCard", m36), ("pubkCard", m31)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 36,
    fresh sourceTheory 37,
    -- Samsung_Responds_To_GPO_Zero_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("ATC", 36), ("Nc", 37), ("PIN", 29)],
        messages := [("AIP", m27), ("KM", m37), ("MagicBytes", m38), ("Track2", m29), ("UN", m6), ("certBank", m24), ("certCard", m36), ("cvmReq", m3), ("privkCard", m30), ("pubkCard", m31)],
        publicNames := [("Bank", "$Bank")] },
    -- MCCcodes
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        messages := [("mccType", m39)],
        publicNames := [("Term", "$Term")] },
    -- Terminal_Sends_PreTransaction_NFC_Data_Retail
    GroundBindings.protocolStep sourceTheory 10 (by decide) {
        publicNames := [("Term", "$Term")] },
    -- Ignores_MagicBytes_AnyPhone_Unlocked_Processes_WUPA
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("KM", 27), ("PIN", 29), ("Track2", 26), ("privkCard", 28)],
        messages := [("DeviceType", m13), ("WUPA", m0), ("cardAIP", m27), ("certBank", m24), ("certCard", m36), ("pubkCard", m31)],
        publicNames := [("Bank", "$Bank")] },
    -- Create_Amounts
    GroundBindings.protocolStep sourceTheory 8 (by decide) {},
    fresh sourceTheory 55,
    -- Terminal_Sends_GPO_High_Retail_Visa
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("UN", 55)],
        publicNames := [("Term", "$Term")] },
    observe sourceTheory m47,
    send sourceTheory m47,
    fresh sourceTheory 61,
    -- Device_Responds_To_GPO_High_Or_Low_CDCVM_Visa
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("ATC", 61), ("PIN", 29)],
        messages := [("AIP", m27), ("DeviceType", m13), ("KM", m37), ("MagicBytes", m38), ("Track2", m29), ("UN", m44), ("amount", m43), ("certBank", m24), ("certCard", m36), ("cvmReq", m40), ("privkCard", m30), ("pubkCard", m31)],
        publicNames := [("Bank", "$Bank")] },
    -- Card_Responds_To_READRECORD
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("PIN", 29)],
        messages := [("AIP", m27), ("CTQ", m50), ("DeviceType", m13), ("KM", m37), ("Nc", m51), ("Track2", m29), ("certBank", m24), ("certCard", m36), ("privkCard", m30), ("pubkCard", m31)],
        publicNames := [("Bank", "$Bank")] },
    observe sourceTheory m66,
    send sourceTheory m66,
    fresh sourceTheory 68,
    -- Terminal_Process_AC_High_CDCVM_EMVmode
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("sessionID", 68)],
        messages := [("AC", m59), ("AIP", m27), ("ATC", m54), ("IAD", m53), ("MCC", m39), ("TTQ", m42), ("Track2", m29), ("UN", m44)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m15), ("S", m67), ("channelID", m68), ("msg", m74)] },
    -- Bank_response_to_Terminal_NoPIN
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("AIP", m27), ("ATC", m54), ("DeviceType", m13), ("IAD", m53), ("KM", m37), ("MCC", m39), ("PIN", m75), ("TTQ", m42), ("Track2", m29), ("UN", m44), ("amount", m43), ("certBank", m24), ("certCard", m36), ("privkCard", m30), ("pubkCard", m31), ("sessionID", m68)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Accepts_Amount {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Accepts_Amount" xs q) :
    (q = 50 ∧ xs = [cls m59.term, cls m29.term, cls m43.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(50, [m59.term, m29.term, m43.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ExecOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ExecOnce" xs q) :
    (q = 20 ∧ xs = [cls m76.term]) ∨
    (q = 22 ∧ xs = [cls m77.term]) ∨
    (q = 23 ∧ xs = [cls m78.term]) ∨
    (q = 28 ∧ xs = [cls m79.term]) ∨
    (q = 29 ∧ xs = [cls m80.term]) ∨
    (q = 32 ∧ xs = [cls m81.term]) ∨
    (q = 33 ∧ xs = [cls m82.term]) ∨
    (q = 34 ∧ xs = [cls m83.term]) ∨
    (q = 35 ∧ xs = [cls m84.term]) ∨
    (q = 36 ∧ xs = [cls m85.term]) ∨
    (q = 37 ∧ xs = [cls m86.term]) ∨
    (q = 39 ∧ xs = [cls m87.term]) ∨
    (q = 43 ∧ xs = [cls m88.term]) ∨
    (q = 44 ∧ xs = [cls m89.term]) ∨
    (q = 48 ∧ xs = [cls m90.term]) ∨
    (q = 50 ∧ xs = [cls m91.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m76.term]), (22, [m77.term]), (23, [m78.term]), (28, [m79.term]), (29, [m80.term]), (32, [m81.term]), (33, [m82.term]), (34, [m83.term]), (35, [m84.term]), (36, [m85.term]), (37, [m86.term]), (39, [m87.term]), (43, [m88.term]), (44, [m89.term]), (48, [m90.term]), (50, [m91.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))))))))))))

private theorem possibilities_HandsetRespondsGPOWithCDCVMRetailVisa {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "HandsetRespondsGPOWithCDCVMRetailVisa" xs q) :
    (q = 43 ∧ xs = [cls m59.term, cls m29.term, cls m43.term, cls m38.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(43, [m59.term, m29.term, m43.term, m38.term, m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_MagicBytesHandled {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "MagicBytesHandled" xs q) :
    (q = 29 ∧ xs = [cls m13.term, cls m92.term]) ∨
    (q = 36 ∧ xs = [cls m13.term, cls m92.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m13.term, m92.term]), (36, [m13.term, m92.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 29 ∧ xs = [cls m13.term, cls m93.term]) ∨
    (q = 36 ∧ xs = [cls m13.term, cls m94.term]) ∨
    (q = 36 ∧ xs = [cls m13.term, cls m95.term]) ∨
    (q = 43 ∧ xs = [cls m13.term, cls m94.term]) ∨
    (q = 43 ∧ xs = [cls m13.term, cls m95.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(29, [m13.term, m93.term]), (36, [m13.term, m94.term]), (36, [m13.term, m95.term]), (43, [m13.term, m94.term]), (43, [m13.term, m95.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 34 ∧ xs = [cls m67.term]) ∨
    (q = 37 ∧ xs = [cls m96.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m67.term]), (37, [m96.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_StoreCardWithoutAuthAIPOnPhone {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StoreCardWithoutAuthAIPOnPhone" xs q) :
    (q = 28 ∧ xs = [cls m13.term, cls m29.term, cls m36.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(28, [m13.term, m29.term, m36.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalCreated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalCreated" xs q) :
    (q = 34 ∧ xs = [cls m67.term, cls m39.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m67.term, m39.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalProcessesACHighEMV {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalProcessesACHighEMV" xs q) :
    (q = 48 ∧ xs = [cls m67.term, cls m29.term, cls m59.term, cls m43.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(48, [m67.term, m29.term, m59.term, m43.term, m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalSendsAmountRetailVisa {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalSendsAmountRetailVisa" xs q) :
    (q = 39 ∧ xs = [cls m67.term, cls m43.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(39, [m67.term, m43.term, m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalSendsWUPA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalSendsWUPA" xs q) :
    (q = 35 ∧ xs = [cls m67.term, cls m97.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(35, [m67.term, m97.term])] at hr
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
  have apart0 : cls m96.term ≠ cls m67.term :=
    distinctFreeMessages m96.term m67.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "Neq" [cls msg_a, cls msg_a] time_i) → False)))
  intro msg_a _ time_i
  rintro h0
  have rows_h0 := possibilities_Neq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m93.term ≠ cls m94.term :=
    distinctFreeMessages m93.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m93.term ≠ cls m13.term :=
    distinctFreeMessages m93.term m13.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m93.term ≠ cls m95.term :=
    distinctFreeMessages m93.term m95.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m94.term ≠ cls m13.term :=
    distinctFreeMessages m94.term m13.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m94.term ≠ cls m95.term :=
    distinctFreeMessages m94.term m95.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m13.term ≠ cls m95.term :=
    distinctFreeMessages m13.term m95.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

theorem proof : Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m29.term, m29.built, m36.term, m36.built, m67.term, m67.built, m97.term, m97.built, m43.term, m43.built, m44.term, m44.built, m59.term, m59.built, 28, 34, 35, 36, 39, 43, 48, 50,
    ⟨⟨28, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨34, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨35, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨36, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨39, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨43, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩, ⟨⟨48, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨50, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (28 : Rat) < 34), ⟨(by decide : (34 : Rat) < 35), ⟨(by decide : (35 : Rat) < 36), ⟨(by decide : (36 : Rat) < 39), ⟨(by decide : (39 : Rat) < 43), ⟨(by decide : (43 : Rat) < 48), ⟨(by decide : (48 : Rat) < 50), ⟨(by rintro ⟨_, occurred⟩; exact absent (steps := witness) (by rfl) occurred), (by
      change (∀ (msg_event : Message), InDomain sourceTheory.sig .msg msg_event → (∀ (time_x : Rat), (∀ (time_y : Rat), (((observed "ExecOnce" [cls msg_event] time_x) ∧ (observed "ExecOnce" [cls msg_event] time_y)) → (time_x = time_y)))))
      intro msg_event _ time_x time_y
      rintro ⟨h0, h1⟩
      have rows_h0 := possibilities_ExecOnce h0
      simp only [List.cons.injEq, and_true] at rows_h0
      have rows_h1 := possibilities_ExecOnce h1
      simp only [List.cons.injEq, and_true] at rows_h1
      have apart0 : cls m91.term ≠ cls m89.term :=
        distinctFreeMessages m91.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart1 : cls m91.term ≠ cls m86.term :=
        distinctFreeMessages m91.term m86.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart2 : cls m91.term ≠ cls m77.term :=
        distinctFreeMessages m91.term m77.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart3 : cls m91.term ≠ cls m76.term :=
        distinctFreeMessages m91.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart4 : cls m91.term ≠ cls m83.term :=
        distinctFreeMessages m91.term m83.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart5 : cls m91.term ≠ cls m79.term :=
        distinctFreeMessages m91.term m79.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart6 : cls m91.term ≠ cls m78.term :=
        distinctFreeMessages m91.term m78.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart7 : cls m91.term ≠ cls m88.term :=
        distinctFreeMessages m91.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart8 : cls m91.term ≠ cls m82.term :=
        distinctFreeMessages m91.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart9 : cls m91.term ≠ cls m85.term :=
        distinctFreeMessages m91.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart10 : cls m91.term ≠ cls m80.term :=
        distinctFreeMessages m91.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart11 : cls m91.term ≠ cls m81.term :=
        distinctFreeMessages m91.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart12 : cls m91.term ≠ cls m90.term :=
        distinctFreeMessages m91.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart13 : cls m91.term ≠ cls m87.term :=
        distinctFreeMessages m91.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart14 : cls m91.term ≠ cls m84.term :=
        distinctFreeMessages m91.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart15 : cls m89.term ≠ cls m86.term :=
        distinctFreeMessages m89.term m86.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart16 : cls m89.term ≠ cls m77.term :=
        distinctFreeMessages m89.term m77.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart17 : cls m89.term ≠ cls m76.term :=
        distinctFreeMessages m89.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart18 : cls m89.term ≠ cls m83.term :=
        distinctFreeMessages m89.term m83.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart19 : cls m89.term ≠ cls m79.term :=
        distinctFreeMessages m89.term m79.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart20 : cls m89.term ≠ cls m78.term :=
        distinctFreeMessages m89.term m78.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart21 : cls m89.term ≠ cls m88.term :=
        distinctFreeMessages m89.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart22 : cls m89.term ≠ cls m82.term :=
        distinctFreeMessages m89.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart23 : cls m89.term ≠ cls m85.term :=
        distinctFreeMessages m89.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart24 : cls m89.term ≠ cls m80.term :=
        distinctFreeMessages m89.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart25 : cls m89.term ≠ cls m81.term :=
        distinctFreeMessages m89.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart26 : cls m89.term ≠ cls m90.term :=
        distinctFreeMessages m89.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart27 : cls m89.term ≠ cls m87.term :=
        distinctFreeMessages m89.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart28 : cls m89.term ≠ cls m84.term :=
        distinctFreeMessages m89.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart29 : cls m86.term ≠ cls m77.term :=
        distinctFreeMessages m86.term m77.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart30 : cls m86.term ≠ cls m76.term :=
        distinctFreeMessages m86.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart31 : cls m86.term ≠ cls m83.term :=
        distinctFreeMessages m86.term m83.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart32 : cls m86.term ≠ cls m79.term :=
        distinctFreeMessages m86.term m79.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart33 : cls m86.term ≠ cls m78.term :=
        distinctFreeMessages m86.term m78.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart34 : cls m86.term ≠ cls m88.term :=
        distinctFreeMessages m86.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart35 : cls m86.term ≠ cls m82.term :=
        distinctFreeMessages m86.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart36 : cls m86.term ≠ cls m85.term :=
        distinctFreeMessages m86.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart37 : cls m86.term ≠ cls m80.term :=
        distinctFreeMessages m86.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart38 : cls m86.term ≠ cls m81.term :=
        distinctFreeMessages m86.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart39 : cls m86.term ≠ cls m90.term :=
        distinctFreeMessages m86.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart40 : cls m86.term ≠ cls m87.term :=
        distinctFreeMessages m86.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart41 : cls m86.term ≠ cls m84.term :=
        distinctFreeMessages m86.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart42 : cls m77.term ≠ cls m76.term :=
        distinctFreeMessages m77.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart43 : cls m77.term ≠ cls m83.term :=
        distinctFreeMessages m77.term m83.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart44 : cls m77.term ≠ cls m79.term :=
        distinctFreeMessages m77.term m79.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart45 : cls m77.term ≠ cls m78.term :=
        distinctFreeMessages m77.term m78.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart46 : cls m77.term ≠ cls m88.term :=
        distinctFreeMessages m77.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart47 : cls m77.term ≠ cls m82.term :=
        distinctFreeMessages m77.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart48 : cls m77.term ≠ cls m85.term :=
        distinctFreeMessages m77.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart49 : cls m77.term ≠ cls m80.term :=
        distinctFreeMessages m77.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart50 : cls m77.term ≠ cls m81.term :=
        distinctFreeMessages m77.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart51 : cls m77.term ≠ cls m90.term :=
        distinctFreeMessages m77.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart52 : cls m77.term ≠ cls m87.term :=
        distinctFreeMessages m77.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart53 : cls m77.term ≠ cls m84.term :=
        distinctFreeMessages m77.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart54 : cls m76.term ≠ cls m83.term :=
        distinctFreeMessages m76.term m83.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart55 : cls m76.term ≠ cls m79.term :=
        distinctFreeMessages m76.term m79.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart56 : cls m76.term ≠ cls m78.term :=
        distinctFreeMessages m76.term m78.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart57 : cls m76.term ≠ cls m88.term :=
        distinctFreeMessages m76.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart58 : cls m76.term ≠ cls m82.term :=
        distinctFreeMessages m76.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart59 : cls m76.term ≠ cls m85.term :=
        distinctFreeMessages m76.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart60 : cls m76.term ≠ cls m80.term :=
        distinctFreeMessages m76.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart61 : cls m76.term ≠ cls m81.term :=
        distinctFreeMessages m76.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart62 : cls m76.term ≠ cls m90.term :=
        distinctFreeMessages m76.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart63 : cls m76.term ≠ cls m87.term :=
        distinctFreeMessages m76.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart64 : cls m76.term ≠ cls m84.term :=
        distinctFreeMessages m76.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart65 : cls m83.term ≠ cls m79.term :=
        distinctFreeMessages m83.term m79.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart66 : cls m83.term ≠ cls m78.term :=
        distinctFreeMessages m83.term m78.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart67 : cls m83.term ≠ cls m88.term :=
        distinctFreeMessages m83.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart68 : cls m83.term ≠ cls m82.term :=
        distinctFreeMessages m83.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart69 : cls m83.term ≠ cls m85.term :=
        distinctFreeMessages m83.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart70 : cls m83.term ≠ cls m80.term :=
        distinctFreeMessages m83.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart71 : cls m83.term ≠ cls m81.term :=
        distinctFreeMessages m83.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart72 : cls m83.term ≠ cls m90.term :=
        distinctFreeMessages m83.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart73 : cls m83.term ≠ cls m87.term :=
        distinctFreeMessages m83.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart74 : cls m83.term ≠ cls m84.term :=
        distinctFreeMessages m83.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart75 : cls m79.term ≠ cls m78.term :=
        distinctFreeMessages m79.term m78.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart76 : cls m79.term ≠ cls m88.term :=
        distinctFreeMessages m79.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart77 : cls m79.term ≠ cls m82.term :=
        distinctFreeMessages m79.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart78 : cls m79.term ≠ cls m85.term :=
        distinctFreeMessages m79.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart79 : cls m79.term ≠ cls m80.term :=
        distinctFreeMessages m79.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart80 : cls m79.term ≠ cls m81.term :=
        distinctFreeMessages m79.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart81 : cls m79.term ≠ cls m90.term :=
        distinctFreeMessages m79.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart82 : cls m79.term ≠ cls m87.term :=
        distinctFreeMessages m79.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart83 : cls m79.term ≠ cls m84.term :=
        distinctFreeMessages m79.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart84 : cls m78.term ≠ cls m88.term :=
        distinctFreeMessages m78.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart85 : cls m78.term ≠ cls m82.term :=
        distinctFreeMessages m78.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart86 : cls m78.term ≠ cls m85.term :=
        distinctFreeMessages m78.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart87 : cls m78.term ≠ cls m80.term :=
        distinctFreeMessages m78.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart88 : cls m78.term ≠ cls m81.term :=
        distinctFreeMessages m78.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart89 : cls m78.term ≠ cls m90.term :=
        distinctFreeMessages m78.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart90 : cls m78.term ≠ cls m87.term :=
        distinctFreeMessages m78.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart91 : cls m78.term ≠ cls m84.term :=
        distinctFreeMessages m78.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart92 : cls m88.term ≠ cls m82.term :=
        distinctFreeMessages m88.term m82.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart93 : cls m88.term ≠ cls m85.term :=
        distinctFreeMessages m88.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart94 : cls m88.term ≠ cls m80.term :=
        distinctFreeMessages m88.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart95 : cls m88.term ≠ cls m81.term :=
        distinctFreeMessages m88.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart96 : cls m88.term ≠ cls m90.term :=
        distinctFreeMessages m88.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart97 : cls m88.term ≠ cls m87.term :=
        distinctFreeMessages m88.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart98 : cls m88.term ≠ cls m84.term :=
        distinctFreeMessages m88.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart99 : cls m82.term ≠ cls m85.term :=
        distinctFreeMessages m82.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart100 : cls m82.term ≠ cls m80.term :=
        distinctFreeMessages m82.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart101 : cls m82.term ≠ cls m81.term :=
        distinctFreeMessages m82.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart102 : cls m82.term ≠ cls m90.term :=
        distinctFreeMessages m82.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart103 : cls m82.term ≠ cls m87.term :=
        distinctFreeMessages m82.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart104 : cls m82.term ≠ cls m84.term :=
        distinctFreeMessages m82.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart105 : cls m85.term ≠ cls m80.term :=
        distinctFreeMessages m85.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart106 : cls m85.term ≠ cls m81.term :=
        distinctFreeMessages m85.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart107 : cls m85.term ≠ cls m90.term :=
        distinctFreeMessages m85.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart108 : cls m85.term ≠ cls m87.term :=
        distinctFreeMessages m85.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart109 : cls m85.term ≠ cls m84.term :=
        distinctFreeMessages m85.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart110 : cls m80.term ≠ cls m81.term :=
        distinctFreeMessages m80.term m81.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart111 : cls m80.term ≠ cls m90.term :=
        distinctFreeMessages m80.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart112 : cls m80.term ≠ cls m87.term :=
        distinctFreeMessages m80.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart113 : cls m80.term ≠ cls m84.term :=
        distinctFreeMessages m80.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart114 : cls m81.term ≠ cls m90.term :=
        distinctFreeMessages m81.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart115 : cls m81.term ≠ cls m87.term :=
        distinctFreeMessages m81.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart116 : cls m81.term ≠ cls m84.term :=
        distinctFreeMessages m81.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart117 : cls m90.term ≠ cls m87.term :=
        distinctFreeMessages m90.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart118 : cls m90.term ≠ cls m84.term :=
        distinctFreeMessages m90.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have apart119 : cls m87.term ≠ cls m84.term :=
        distinctFreeMessages m87.term m84.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
      try simp only [← Msg.cls_eq_iff] at *
      grind)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth
