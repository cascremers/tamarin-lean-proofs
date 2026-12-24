import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Visa_PinPlasticAppleSamsung.Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth
open Tamarin.Semantics GroundExecution
open Visa_PinPlasticAppleSamsung

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Visa_PinPlasticAppleSamsung.deep

private def m0 : Value sourceTheory.sig := .pub "READRECORD"
def m1 : Value sourceTheory.sig := .pub "someMagic"
private def m2 : Value sourceTheory.sig := .pub "?WUPA"
private def m3 : Value sourceTheory.sig := .pub "VISA_AID"
private def m4 : Value sourceTheory.sig := .pub "Apple"
private def m5 : Value sourceTheory.sig := .pub "02"
private def m6 : Value sourceTheory.sig := .pub "$Bank"
private def m7 : Value sourceTheory.sig := .fresh 13
private def m8 : Value sourceTheory.sig := .app "pk" [m7] (by decide)
private def m9 : Value sourceTheory.sig := .pub "$CA"
private def m10 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m6, m10] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m5, m11] (by decide)
private def m13 : Value sourceTheory.sig := .fresh 8
private def m14 : Value sourceTheory.sig := .app "sign" [m12, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m12, m14] (by decide)
def m16 : Value sourceTheory.sig := .pub "transit"
private def m17 : Value sourceTheory.sig := .pub "EMV"
private def m18 : Value sourceTheory.sig := .pub "DDA"
private def m19 : Value sourceTheory.sig := .app "pair" [m17, m18] (by decide)
private def m20 : Value sourceTheory.sig := .pub "04"
def m21 : Value sourceTheory.sig := .fresh 24
private def m22 : Value sourceTheory.sig := .fresh 26
private def m23 : Value sourceTheory.sig := .app "pk" [m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m23, m6] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m21, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m20, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "sign" [m26, m7] (by decide)
private def m28 : Value sourceTheory.sig := .app "pair" [m26, m27] (by decide)
private def m29 : Value sourceTheory.sig := .pub "GPO"
private def m30 : Value sourceTheory.sig := .pub "cvm_req"
private def m31 : Value sourceTheory.sig := .pub "onlineOffline"
private def m32 : Value sourceTheory.sig := .app "pair" [m30, m31] (by decide)
def m33 : Value sourceTheory.sig := .pub "amount_high"
private def m34 : Value sourceTheory.sig := .fresh 46
private def m35 : Value sourceTheory.sig := .app "pair" [m33, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m32, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m29, m36] (by decide)
private def m38 : Value sourceTheory.sig := .fresh 25
private def m39 : Value sourceTheory.sig := .pub "NoCDCVM"
private def m40 : Value sourceTheory.sig := .app "pair" [m4, m39] (by decide)
private def m41 : Value sourceTheory.sig := .fresh 52
private def m42 : Value sourceTheory.sig := .app "aenc" [m41, m38] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m41, m40] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m19, m43] (by decide)
private def m45 : Value sourceTheory.sig := .app "pair" [m36, m44] (by decide)
def m46 : Value sourceTheory.sig := .app "MAC" [m42, m45] (by decide)
private def m47 : Value sourceTheory.sig := .pub "Online_Not_Pin_Req"
private def m48 : Value sourceTheory.sig := .pub "CTQ_CDCVM_not_used"
private def m49 : Value sourceTheory.sig := .app "pair" [m47, m48] (by decide)
private def m50 : Value sourceTheory.sig := .pub "95"
private def m51 : Value sourceTheory.sig := .fresh 53
private def m52 : Value sourceTheory.sig := .app "pair" [m51, m49] (by decide)
private def m53 : Value sourceTheory.sig := .app "pair" [m33, m52] (by decide)
private def m54 : Value sourceTheory.sig := .app "pair" [m34, m53] (by decide)
private def m55 : Value sourceTheory.sig := .app "pair" [m41, m54] (by decide)
private def m56 : Value sourceTheory.sig := .app "pair" [m50, m55] (by decide)
private def m57 : Value sourceTheory.sig := .app "h" [m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m41, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m50, m58] (by decide)
def m60 : Value sourceTheory.sig := .app "sign" [m59, m22] (by decide)
private def m61 : Value sourceTheory.sig := .app "pair" [m60, m21] (by decide)
private def m62 : Value sourceTheory.sig := .app "pair" [m49, m61] (by decide)
private def m63 : Value sourceTheory.sig := .app "pair" [m41, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m46, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m40, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m19, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m15, m52] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m28, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m21, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pk" [m13] (by decide)
private def m71 : Value sourceTheory.sig := .pub "03"
private def m72 : Value sourceTheory.sig := .app "pair" [m70, m9] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m9, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m71, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "sign" [m74, m13] (by decide)
def m76 : Value sourceTheory.sig := .pub "$Term"
private def m77 : Value sourceTheory.sig := .fresh 66
private def m78 : Value sourceTheory.sig := .app "pair" [m21, m16] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m41, m78] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m46, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "pair" [m40, m80] (by decide)
private def m82 : Value sourceTheory.sig := .app "pair" [m19, m81] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m36, m82] (by decide)
private def m84 : Value sourceTheory.sig := .fresh 27
private def m85 : Value sourceTheory.sig := .pub "Create_CA"
private def m86 : Value sourceTheory.sig := .pub "Create_Bank"
private def m87 : Value sourceTheory.sig := .pub "DeviceType"
private def m88 : Value sourceTheory.sig := .pub "Create_Visa_Phone_notAuthenticatedAIP"
private def m89 : Value sourceTheory.sig := .pub "MCCtype"
private def m90 : Value sourceTheory.sig := .pub "Create_Terminal"
private def m91 : Value sourceTheory.sig := .pub "Terminal_Sends_PreTransaction_NFC_Data"
private def m92 : Value sourceTheory.sig := .pub "Apple_Processes_MagicBytes_locked_WUPA"
private def m93 : Value sourceTheory.sig := .pub "Create_Amounts"
private def m94 : Value sourceTheory.sig := .pub "Terminal_Sends_GPO_HL0_Transit_Visa"
private def m95 : Value sourceTheory.sig := .pub "Apple_Responds_To_GPO_AnyAmount_noCDCVM_OnlineOffline_Visa"
private def m96 : Value sourceTheory.sig := .pub "Terminal_Process_AC_fDDAmode"
private def m97 : Value sourceTheory.sig := .pub "Card_Responds_To_READRECORD"
private def m98 : Value sourceTheory.sig := .pub "Terminal_Checks_SDAD"
private def m99 : Value sourceTheory.sig := .pub "Bank_response_to_Terminal"
private def m100 : Value sourceTheory.sig := .pub "Processed"
private def m101 : Value sourceTheory.sig := .pub "Amounts"

def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "READRECORD",
    send sourceTheory m0,
    publicName sourceTheory "someMagic",
    send sourceTheory m1,
    publicName sourceTheory "?WUPA",
    send sourceTheory m2,
    publicName sourceTheory "VISA_AID",
    send sourceTheory m3,
    fresh sourceTheory 8,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("privkCA", 8)],
        publicNames := [("CA", "$CA")] },
    fresh sourceTheory 13,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("privkBank", 13), ("privkCA", 8)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    -- DeviceType
    GroundBindings.protocolStep sourceTheory 3 (by decide) {},
    fresh sourceTheory 24,
    fresh sourceTheory 25,
    fresh sourceTheory 26,
    fresh sourceTheory 27,
    -- Create_Visa_notAuthenticatedAIP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("KM", 25), ("PIN", 27), ("Track2", 24), ("privkBank", 13), ("privkCard", 26)],
        messages := [("DeviceType", m4), ("certBank", m15)],
        publicNames := [("Bank", "$Bank")] },
    -- MCCcodes
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        messages := [("mccType", m16)],
        publicNames := [("Term", "$Term")] },
    -- Terminal_Sends_PreTransaction_NFC_Data_Transit
    GroundBindings.protocolStep sourceTheory 9 (by decide) {
        publicNames := [("Term", "$Term")] },
    -- Apple_Locked_Processes_MagicBytes_WUPA
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        fresh := [("KM", 25), ("PIN", 27), ("Track2", 24), ("privkCard", 26)],
        messages := [("WUPA", m2), ("cardAIP", m19), ("certBank", m15), ("certCard", m28), ("pubkCard", m23)],
        publicNames := [("Bank", "$Bank")] },
    -- Create_Amounts
    GroundBindings.protocolStep sourceTheory 8 (by decide) {},
    fresh sourceTheory 46,
    -- Terminal_Sends_GPO_H_Transit_Visa
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("UN", 46)],
        publicNames := [("Term", "$Term")] },
    observe sourceTheory m37,
    send sourceTheory m37,
    fresh sourceTheory 52,
    fresh sourceTheory 53,
    -- Apple_Responds_To_GPO_AnyAmount_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("ATC", 52), ("Nc", 53), ("PIN", 27)],
        messages := [("AIP", m19), ("KM", m38), ("Track2", m21), ("UN", m34), ("amount", m33), ("certBank", m15), ("certCard", m28), ("cvmReq", m30), ("privkCard", m22), ("pubkCard", m23)],
        publicNames := [("Bank", "$Bank")] },
    observe sourceTheory m66,
    send sourceTheory m66,
    -- Terminal_Process_AC_fDDAmode
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
        messages := [("AC", m46), ("AIP", m19), ("ATC", m41), ("CTQ", m49), ("IAD", m40), ("MCC", m16), ("PDOL_DATA", m36), ("SDAD", m60), ("Track2", m21)],
        publicNames := [("Term", "$Term")] },
    -- Card_Responds_To_READRECORD
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("PIN", 27)],
        messages := [("AIP", m19), ("CTQ", m49), ("DeviceType", m4), ("KM", m38), ("Nc", m51), ("Track2", m21), ("certBank", m15), ("certCard", m28), ("privkCard", m22), ("pubkCard", m23)],
        publicNames := [("Bank", "$Bank")] },
    observe sourceTheory m69,
    send sourceTheory m69,
    fresh sourceTheory 66,
    -- Terminal_Checks_SDAD_Without_authAIP
    GroundBindings.protocolStep sourceTheory 33 (by decide) {
        fresh := [("sessionID", 66)],
        messages := [("AC", m46), ("AIP", m19), ("ATC", m41), ("CTQ", m49), ("IAD", m40), ("MCC", m16), ("Nc", m51), ("SDAD", m60), ("TTQ", m32), ("Track2", m21), ("UN", m34), ("amount", m33), ("pubkBank", m8), ("pubkCA", m70), ("pubkCard", m23), ("sigBank", m27), ("sigCA", m14), ("sign1", m75)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA"), ("Term", "$Term")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m6), ("S", m76), ("channelID", m77), ("msg", m83)] },
    -- Bank_response_to_Terminal_NoPIN
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("AIP", m19), ("ATC", m41), ("DeviceType", m4), ("IAD", m40), ("KM", m38), ("MCC", m16), ("PIN", m84), ("TTQ", m32), ("Track2", m21), ("UN", m34), ("amount", m33), ("certBank", m15), ("certCard", m28), ("privkCard", m22), ("pubkCard", m23), ("sessionID", m77)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_AppleRespondsGPONoCDCVMTransitVisa {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "AppleRespondsGPONoCDCVMTransitVisa" xs q) :
    (q = 30 ∧ xs = [cls m46.term, cls m21.term, cls m33.term, cls m1.term, cls m34.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m46.term, m21.term, m33.term, m1.term, m34.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Bank_Accepts_Amount {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Accepts_Amount" xs q) :
    (q = 40 ∧ xs = [cls m46.term, cls m21.term, cls m33.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(40, [m46.term, m21.term, m33.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_CardRespondsToReadRecord {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "CardRespondsToReadRecord" xs q) :
    (q = 34 ∧ xs = [cls m21.term, cls m49.term, cls m28.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(34, [m21.term, m49.term, m28.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_ExecOnce {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "ExecOnce" xs q) :
    (q = 10 ∧ xs = [cls m85.term]) ∨
    (q = 12 ∧ xs = [cls m86.term]) ∨
    (q = 13 ∧ xs = [cls m87.term]) ∨
    (q = 18 ∧ xs = [cls m88.term]) ∨
    (q = 19 ∧ xs = [cls m89.term]) ∨
    (q = 20 ∧ xs = [cls m90.term]) ∨
    (q = 21 ∧ xs = [cls m91.term]) ∨
    (q = 22 ∧ xs = [cls m92.term]) ∨
    (q = 23 ∧ xs = [cls m93.term]) ∨
    (q = 25 ∧ xs = [cls m94.term]) ∨
    (q = 30 ∧ xs = [cls m95.term]) ∨
    (q = 33 ∧ xs = [cls m96.term]) ∨
    (q = 34 ∧ xs = [cls m97.term]) ∨
    (q = 38 ∧ xs = [cls m98.term]) ∨
    (q = 40 ∧ xs = [cls m99.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m85.term]), (12, [m86.term]), (13, [m87.term]), (18, [m88.term]), (19, [m89.term]), (20, [m90.term]), (21, [m91.term]), (22, [m92.term]), (23, [m93.term]), (25, [m94.term]), (30, [m95.term]), (33, [m96.term]), (34, [m97.term]), (38, [m98.term]), (40, [m99.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))))))

private theorem possibilities_MagicBytesHandled {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "MagicBytesHandled" xs q) :
    (q = 22 ∧ xs = [cls m4.term, cls m100.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(22, [m4.term, m100.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 20 ∧ xs = [cls m76.term]) ∨
    (q = 23 ∧ xs = [cls m101.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m76.term]), (23, [m101.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_StoreCardWithoutAuthAIPOnPhone {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "StoreCardWithoutAuthAIPOnPhone" xs q) :
    (q = 18 ∧ xs = [cls m4.term, cls m21.term, cls m28.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m4.term, m21.term, m28.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalCheckSDADWithoutAuthAIP {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalCheckSDADWithoutAuthAIP" xs q) :
    (q = 38 ∧ xs = [cls m76.term, cls m21.term, cls m33.term, cls m49.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(38, [m76.term, m21.term, m33.term, m49.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalCreated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalCreated" xs q) :
    (q = 20 ∧ xs = [cls m76.term, cls m16.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(20, [m76.term, m16.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalProcessACfDDATransit {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalProcessACfDDATransit" xs q) :
    (q = 33 ∧ xs = [cls m46.term, cls m21.term, cls m60.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m46.term, m21.term, m60.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalSendsAmountTransitVisa {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalSendsAmountTransitVisa" xs q) :
    (q = 25 ∧ xs = [cls m76.term, cls m33.term, cls m34.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(25, [m76.term, m33.term, m34.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_TerminalSendsWUPA {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalSendsWUPA" xs q) :
    (q = 21 ∧ xs = [cls m76.term, cls m1.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(21, [m76.term, m1.term])] at hr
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
  have apart0 : cls m101.term ≠ cls m76.term :=
    distinctFreeMessages m101.term m76.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "Neq" [cls msg_a, cls msg_a] time_i) → False)))
  intro msg_a _ time_i
  rintro h0
  exact (absent (steps := witness) (f := _) (by rfl) h0).elim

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
  have apart0 : cls m92.term ≠ cls m95.term :=
    distinctFreeMessages m92.term m95.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m92.term ≠ cls m99.term :=
    distinctFreeMessages m92.term m99.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m92.term ≠ cls m97.term :=
    distinctFreeMessages m92.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m92.term ≠ cls m93.term :=
    distinctFreeMessages m92.term m93.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m92.term ≠ cls m86.term :=
    distinctFreeMessages m92.term m86.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m92.term ≠ cls m85.term :=
    distinctFreeMessages m92.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart6 : cls m92.term ≠ cls m90.term :=
    distinctFreeMessages m92.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart7 : cls m92.term ≠ cls m88.term :=
    distinctFreeMessages m92.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart8 : cls m92.term ≠ cls m87.term :=
    distinctFreeMessages m92.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart9 : cls m92.term ≠ cls m89.term :=
    distinctFreeMessages m92.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart10 : cls m92.term ≠ cls m98.term :=
    distinctFreeMessages m92.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart11 : cls m92.term ≠ cls m96.term :=
    distinctFreeMessages m92.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart12 : cls m92.term ≠ cls m94.term :=
    distinctFreeMessages m92.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart13 : cls m92.term ≠ cls m91.term :=
    distinctFreeMessages m92.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart14 : cls m95.term ≠ cls m99.term :=
    distinctFreeMessages m95.term m99.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart15 : cls m95.term ≠ cls m97.term :=
    distinctFreeMessages m95.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart16 : cls m95.term ≠ cls m93.term :=
    distinctFreeMessages m95.term m93.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart17 : cls m95.term ≠ cls m86.term :=
    distinctFreeMessages m95.term m86.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart18 : cls m95.term ≠ cls m85.term :=
    distinctFreeMessages m95.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart19 : cls m95.term ≠ cls m90.term :=
    distinctFreeMessages m95.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart20 : cls m95.term ≠ cls m88.term :=
    distinctFreeMessages m95.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart21 : cls m95.term ≠ cls m87.term :=
    distinctFreeMessages m95.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart22 : cls m95.term ≠ cls m89.term :=
    distinctFreeMessages m95.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart23 : cls m95.term ≠ cls m98.term :=
    distinctFreeMessages m95.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart24 : cls m95.term ≠ cls m96.term :=
    distinctFreeMessages m95.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart25 : cls m95.term ≠ cls m94.term :=
    distinctFreeMessages m95.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart26 : cls m95.term ≠ cls m91.term :=
    distinctFreeMessages m95.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart27 : cls m99.term ≠ cls m97.term :=
    distinctFreeMessages m99.term m97.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart28 : cls m99.term ≠ cls m93.term :=
    distinctFreeMessages m99.term m93.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart29 : cls m99.term ≠ cls m86.term :=
    distinctFreeMessages m99.term m86.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart30 : cls m99.term ≠ cls m85.term :=
    distinctFreeMessages m99.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart31 : cls m99.term ≠ cls m90.term :=
    distinctFreeMessages m99.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart32 : cls m99.term ≠ cls m88.term :=
    distinctFreeMessages m99.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart33 : cls m99.term ≠ cls m87.term :=
    distinctFreeMessages m99.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart34 : cls m99.term ≠ cls m89.term :=
    distinctFreeMessages m99.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart35 : cls m99.term ≠ cls m98.term :=
    distinctFreeMessages m99.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart36 : cls m99.term ≠ cls m96.term :=
    distinctFreeMessages m99.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart37 : cls m99.term ≠ cls m94.term :=
    distinctFreeMessages m99.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart38 : cls m99.term ≠ cls m91.term :=
    distinctFreeMessages m99.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart39 : cls m97.term ≠ cls m93.term :=
    distinctFreeMessages m97.term m93.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart40 : cls m97.term ≠ cls m86.term :=
    distinctFreeMessages m97.term m86.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart41 : cls m97.term ≠ cls m85.term :=
    distinctFreeMessages m97.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart42 : cls m97.term ≠ cls m90.term :=
    distinctFreeMessages m97.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart43 : cls m97.term ≠ cls m88.term :=
    distinctFreeMessages m97.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart44 : cls m97.term ≠ cls m87.term :=
    distinctFreeMessages m97.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart45 : cls m97.term ≠ cls m89.term :=
    distinctFreeMessages m97.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart46 : cls m97.term ≠ cls m98.term :=
    distinctFreeMessages m97.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart47 : cls m97.term ≠ cls m96.term :=
    distinctFreeMessages m97.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart48 : cls m97.term ≠ cls m94.term :=
    distinctFreeMessages m97.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart49 : cls m97.term ≠ cls m91.term :=
    distinctFreeMessages m97.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart50 : cls m93.term ≠ cls m86.term :=
    distinctFreeMessages m93.term m86.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart51 : cls m93.term ≠ cls m85.term :=
    distinctFreeMessages m93.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart52 : cls m93.term ≠ cls m90.term :=
    distinctFreeMessages m93.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart53 : cls m93.term ≠ cls m88.term :=
    distinctFreeMessages m93.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart54 : cls m93.term ≠ cls m87.term :=
    distinctFreeMessages m93.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart55 : cls m93.term ≠ cls m89.term :=
    distinctFreeMessages m93.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart56 : cls m93.term ≠ cls m98.term :=
    distinctFreeMessages m93.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart57 : cls m93.term ≠ cls m96.term :=
    distinctFreeMessages m93.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart58 : cls m93.term ≠ cls m94.term :=
    distinctFreeMessages m93.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart59 : cls m93.term ≠ cls m91.term :=
    distinctFreeMessages m93.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart60 : cls m86.term ≠ cls m85.term :=
    distinctFreeMessages m86.term m85.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart61 : cls m86.term ≠ cls m90.term :=
    distinctFreeMessages m86.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart62 : cls m86.term ≠ cls m88.term :=
    distinctFreeMessages m86.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart63 : cls m86.term ≠ cls m87.term :=
    distinctFreeMessages m86.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart64 : cls m86.term ≠ cls m89.term :=
    distinctFreeMessages m86.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart65 : cls m86.term ≠ cls m98.term :=
    distinctFreeMessages m86.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart66 : cls m86.term ≠ cls m96.term :=
    distinctFreeMessages m86.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart67 : cls m86.term ≠ cls m94.term :=
    distinctFreeMessages m86.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart68 : cls m86.term ≠ cls m91.term :=
    distinctFreeMessages m86.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart69 : cls m85.term ≠ cls m90.term :=
    distinctFreeMessages m85.term m90.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart70 : cls m85.term ≠ cls m88.term :=
    distinctFreeMessages m85.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart71 : cls m85.term ≠ cls m87.term :=
    distinctFreeMessages m85.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart72 : cls m85.term ≠ cls m89.term :=
    distinctFreeMessages m85.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart73 : cls m85.term ≠ cls m98.term :=
    distinctFreeMessages m85.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart74 : cls m85.term ≠ cls m96.term :=
    distinctFreeMessages m85.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart75 : cls m85.term ≠ cls m94.term :=
    distinctFreeMessages m85.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart76 : cls m85.term ≠ cls m91.term :=
    distinctFreeMessages m85.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart77 : cls m90.term ≠ cls m88.term :=
    distinctFreeMessages m90.term m88.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart78 : cls m90.term ≠ cls m87.term :=
    distinctFreeMessages m90.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart79 : cls m90.term ≠ cls m89.term :=
    distinctFreeMessages m90.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart80 : cls m90.term ≠ cls m98.term :=
    distinctFreeMessages m90.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart81 : cls m90.term ≠ cls m96.term :=
    distinctFreeMessages m90.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart82 : cls m90.term ≠ cls m94.term :=
    distinctFreeMessages m90.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart83 : cls m90.term ≠ cls m91.term :=
    distinctFreeMessages m90.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart84 : cls m88.term ≠ cls m87.term :=
    distinctFreeMessages m88.term m87.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart85 : cls m88.term ≠ cls m89.term :=
    distinctFreeMessages m88.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart86 : cls m88.term ≠ cls m98.term :=
    distinctFreeMessages m88.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart87 : cls m88.term ≠ cls m96.term :=
    distinctFreeMessages m88.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart88 : cls m88.term ≠ cls m94.term :=
    distinctFreeMessages m88.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart89 : cls m88.term ≠ cls m91.term :=
    distinctFreeMessages m88.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart90 : cls m87.term ≠ cls m89.term :=
    distinctFreeMessages m87.term m89.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart91 : cls m87.term ≠ cls m98.term :=
    distinctFreeMessages m87.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart92 : cls m87.term ≠ cls m96.term :=
    distinctFreeMessages m87.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart93 : cls m87.term ≠ cls m94.term :=
    distinctFreeMessages m87.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart94 : cls m87.term ≠ cls m91.term :=
    distinctFreeMessages m87.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart95 : cls m89.term ≠ cls m98.term :=
    distinctFreeMessages m89.term m98.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart96 : cls m89.term ≠ cls m96.term :=
    distinctFreeMessages m89.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart97 : cls m89.term ≠ cls m94.term :=
    distinctFreeMessages m89.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart98 : cls m89.term ≠ cls m91.term :=
    distinctFreeMessages m89.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart99 : cls m98.term ≠ cls m96.term :=
    distinctFreeMessages m98.term m96.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart100 : cls m98.term ≠ cls m94.term :=
    distinctFreeMessages m98.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart101 : cls m98.term ≠ cls m91.term :=
    distinctFreeMessages m98.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart102 : cls m96.term ≠ cls m94.term :=
    distinctFreeMessages m96.term m94.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart103 : cls m96.term ≠ cls m91.term :=
    distinctFreeMessages m96.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart104 : cls m94.term ≠ cls m91.term :=
    distinctFreeMessages m94.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

theorem proof : Visa_PinPlasticAppleSamsung.Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m21.term, m21.built, m28.term, m28.built, m76.term, m76.built, m1.term, m1.built, m33.term, m33.built, m34.term, m34.built, m46.term, m46.built, m60.term, m60.built, m49.term, m49.built, 18, 20, 21, 22, 25, 30, 33, 34, 38, 40,
    ⟨⟨18, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨20, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨21, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨22, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨25, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨30, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨⟨33, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨34, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨38, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩, ⟨⟨40, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (18 : Rat) < 20), ⟨(by decide : (20 : Rat) < 21), ⟨(by decide : (21 : Rat) < 22), ⟨(by decide : (22 : Rat) < 25), ⟨(by decide : (25 : Rat) < 30), ⟨(by decide : (30 : Rat) < 33), ⟨(by decide : (33 : Rat) < 34), ⟨(by decide : (34 : Rat) < 38), ⟨(by decide : (38 : Rat) < 40), ⟨(by rintro ⟨_, occurred⟩; exact absent (steps := witness) (by rfl) occurred), execOnce⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof

end Visa_PinPlasticAppleSamsung.Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth
