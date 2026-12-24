import TamarinDyLean.ProtocolProofs.GroundSingle
import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC
open Tamarin.Semantics GroundExecution
open Visa_PinPlasticAppleSamsung

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := Visa_PinPlasticAppleSamsung.deep

private def m0 : Value sourceTheory.sig := .pub "?PIN"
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
private def m12 : Value sourceTheory.sig := .pub "?WUPA"
private def m13 : Value sourceTheory.sig := .pub "?WUPA.1"
private def m14 : Value sourceTheory.sig := .pub "retail"
private def m15 : Value sourceTheory.sig := .pub "cvm_req"
private def m16 : Value sourceTheory.sig := .pub "notset"
private def m17 : Value sourceTheory.sig := .app "pair" [m15, m16] (by decide)
private def m18 : Value sourceTheory.sig := .pub "amount_high"
private def m19 : Value sourceTheory.sig := .fresh 33
private def m20 : Value sourceTheory.sig := .app "pair" [m18, m19] (by decide)
private def m21 : Value sourceTheory.sig := .app "pair" [m17, m20] (by decide)
private def m22 : Value sourceTheory.sig := .app "pair" [m9, m21] (by decide)
private def m23 : Value sourceTheory.sig := .pub "Samsung"
private def m24 : Value sourceTheory.sig := .pub "02"
private def m25 : Value sourceTheory.sig := .pub "$Bank"
private def m26 : Value sourceTheory.sig := .fresh 45
private def m27 : Value sourceTheory.sig := .app "pk" [m26] (by decide)
private def m28 : Value sourceTheory.sig := .pub "$CA"
private def m29 : Value sourceTheory.sig := .app "pair" [m27, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m25, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m24, m30] (by decide)
private def m32 : Value sourceTheory.sig := .fresh 20
private def m33 : Value sourceTheory.sig := .app "sign" [m31, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m31, m33] (by decide)
private def m35 : Value sourceTheory.sig := .pub "EMV"
private def m36 : Value sourceTheory.sig := .pub "DDA"
private def m37 : Value sourceTheory.sig := .app "pair" [m35, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "04"
private def m39 : Value sourceTheory.sig := .fresh 56
private def m40 : Value sourceTheory.sig := .fresh 58
private def m41 : Value sourceTheory.sig := .app "pk" [m40] (by decide)
private def m42 : Value sourceTheory.sig := .app "pair" [m41, m25] (by decide)
private def m43 : Value sourceTheory.sig := .app "pair" [m39, m42] (by decide)
private def m44 : Value sourceTheory.sig := .app "pair" [m38, m43] (by decide)
private def m45 : Value sourceTheory.sig := .fresh 39
private def m46 : Value sourceTheory.sig := .app "sign" [m44, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m44, m46] (by decide)
private def m48 : Value sourceTheory.sig := .fresh 57
private def m49 : Value sourceTheory.sig := .pub "ignoredMagic"
private def m50 : Value sourceTheory.sig := .pub "Online_Not_Pin_Req"
private def m51 : Value sourceTheory.sig := .pub "CTQ_CDCVM_not_used"
private def m52 : Value sourceTheory.sig := .app "pair" [m50, m51] (by decide)
private def m53 : Value sourceTheory.sig := .fresh 67
private def m54 : Value sourceTheory.sig := .pub "CDCVM"
private def m55 : Value sourceTheory.sig := .app "pair" [m23, m54] (by decide)
private def m56 : Value sourceTheory.sig := .fresh 76
private def m57 : Value sourceTheory.sig := .app "aenc" [m56, m48] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m56, m55] (by decide)
private def m59 : Value sourceTheory.sig := .app "pair" [m37, m58] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m21, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "MAC" [m57, m60] (by decide)
private def m62 : Value sourceTheory.sig := .pub "CTQ_CDCVM_used"
private def m63 : Value sourceTheory.sig := .app "pair" [m50, m62] (by decide)
private def m64 : Value sourceTheory.sig := .app "pair" [m63, m39] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m56, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m61, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m55, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m37, m67] (by decide)
private def m69 : Value sourceTheory.sig := .pub "Online_Pin_Req"
private def m70 : Value sourceTheory.sig := .app "pair" [m53, m52] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m34, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m47, m71] (by decide)
private def m73 : Value sourceTheory.sig := .app "pair" [m39, m72] (by decide)
private def m74 : Value sourceTheory.sig := .app "pair" [m69, m51] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m74, m39] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m56, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m61, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m55, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "pair" [m37, m78] (by decide)
private def m80 : Value sourceTheory.sig := .pub "$Term"
private def m81 : Value sourceTheory.sig := .fresh 81
private def m82 : Value sourceTheory.sig := .app "pair" [m14, m0] (by decide)
private def m83 : Value sourceTheory.sig := .app "pair" [m39, m82] (by decide)
private def m84 : Value sourceTheory.sig := .app "pair" [m56, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m61, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "pair" [m55, m85] (by decide)
private def m87 : Value sourceTheory.sig := .app "pair" [m37, m86] (by decide)
private def m88 : Value sourceTheory.sig := .app "pair" [m21, m87] (by decide)
private def m89 : Value sourceTheory.sig := .fresh 59
private def m90 : Value sourceTheory.sig := .pub "Apple"
private def m91 : Value sourceTheory.sig := .pub "Plastic"
private def m92 : Value sourceTheory.sig := .pub "TapnPinPlastic"
private def m93 : Value sourceTheory.sig := .pub "Amounts"

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "?PIN",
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
    publicName sourceTheory "?WUPA",
    send sourceTheory m12,
    publicName sourceTheory "?WUPA.1",
    send sourceTheory m13,
    -- MCCcodes
    GroundBindings.protocolStep sourceTheory 4 (by decide) {},
    fresh sourceTheory 15,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("privkCA", 15)],
        publicNames := [("CA", "$CA.1")] },
    fresh sourceTheory 20,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("privkCA", 20)],
        publicNames := [("CA", "$CA")] },
    -- Pin_Guess
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
        messages := [("x", m0)] },
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        messages := [("mccType", m14)],
        publicNames := [("Term", "$Term")] },
    -- Create_Amounts
    GroundBindings.protocolStep sourceTheory 8 (by decide) {},
    fresh sourceTheory 33,
    -- Terminal_Sends_GPO_High_Retail_Visa
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
        fresh := [("UN", 33)],
        publicNames := [("Term", "$Term")] },
    publicName sourceTheory "cvm_req",
    publicName sourceTheory "notset",
    construct sourceTheory "pair" [m15, m16] (by decide +kernel),
    publicName sourceTheory "amount_high",
    observe sourceTheory m22,
    construct sourceTheory "snd" [m22] (by decide +kernel),
    construct sourceTheory "snd" [m21] (by decide +kernel),
    construct sourceTheory "snd" [m20] (by decide +kernel),
    send sourceTheory m22,
    fresh sourceTheory 39,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("privkBank", 39), ("privkCA", 15)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA.1")] },
    fresh sourceTheory 45,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        fresh := [("privkBank", 45), ("privkCA", 20)],
        publicNames := [("Bank", "$Bank"), ("CA", "$CA")] },
    -- DeviceType
    GroundBindings.protocolStep sourceTheory 3 (by decide) {},
    fresh sourceTheory 56,
    fresh sourceTheory 57,
    fresh sourceTheory 58,
    fresh sourceTheory 59,
    -- Create_Visa_notAuthenticatedAIP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("KM", 57), ("PIN", 59), ("Track2", 56), ("privkBank", 39), ("privkCard", 58)],
        messages := [("DeviceType", m23), ("certBank", m34)],
        publicNames := [("Bank", "$Bank")] },
    -- Ignores_MagicBytes_SamsungOrPlastic_locked_Processes_WUPA
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("KM", 57), ("PIN", 59), ("Track2", 56), ("privkCard", 58)],
        messages := [("DeviceType", m23), ("WUPA", m12), ("cardAIP", m37), ("certBank", m34), ("certCard", m47), ("pubkCard", m41)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 66,
    fresh sourceTheory 67,
    -- Samsung_Responds_To_GPO_Zero_noCDCVM_Transit_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("ATC", 66), ("Nc", 67), ("PIN", 59)],
        messages := [("AIP", m37), ("KM", m48), ("MagicBytes", m49), ("Track2", m39), ("UN", m6), ("certBank", m34), ("certCard", m47), ("cvmReq", m3), ("privkCard", m40), ("pubkCard", m41)],
        publicNames := [("Bank", "$Bank")] },
    -- Card_Responds_To_READRECORD
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
        fresh := [("PIN", 59)],
        messages := [("AIP", m37), ("CTQ", m52), ("DeviceType", m23), ("KM", m48), ("Nc", m53), ("Track2", m39), ("certBank", m34), ("certCard", m47), ("privkCard", m40), ("pubkCard", m41)],
        publicNames := [("Bank", "$Bank")] },
    -- Ignores_MagicBytes_AnyPhone_Unlocked_Processes_WUPA
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("KM", 57), ("PIN", 59), ("Track2", 56), ("privkCard", 58)],
        messages := [("DeviceType", m23), ("WUPA", m13), ("cardAIP", m37), ("certBank", m34), ("certCard", m47), ("pubkCard", m41)],
        publicNames := [("Bank", "$Bank")] },
    fresh sourceTheory 76,
    -- Device_Responds_To_GPO_High_Or_Low_CDCVM_Visa
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("ATC", 76), ("PIN", 59)],
        messages := [("AIP", m37), ("DeviceType", m23), ("KM", m48), ("MagicBytes", m49), ("Track2", m39), ("UN", m19), ("amount", m18), ("certBank", m34), ("certCard", m47), ("cvmReq", m15), ("privkCard", m40), ("pubkCard", m41)],
        publicNames := [("Bank", "$Bank")] },
    publicName sourceTheory "EMV",
    publicName sourceTheory "DDA",
    construct sourceTheory "pair" [m35, m36] (by decide +kernel),
    publicName sourceTheory "Samsung",
    publicName sourceTheory "CDCVM",
    construct sourceTheory "pair" [m23, m54] (by decide +kernel),
    observe sourceTheory m68,
    construct sourceTheory "snd" [m68] (by decide +kernel),
    construct sourceTheory "snd" [m67] (by decide +kernel),
    construct sourceTheory "fst" [m66] (by decide +kernel),
    construct sourceTheory "snd" [m66] (by decide +kernel),
    construct sourceTheory "fst" [m65] (by decide +kernel),
    publicName sourceTheory "Online_Pin_Req",
    publicName sourceTheory "CTQ_CDCVM_not_used",
    construct sourceTheory "pair" [m69, m51] (by decide +kernel),
    observe sourceTheory m73,
    construct sourceTheory "fst" [m73] (by decide +kernel),
    construct sourceTheory "pair" [m74, m39] (by decide +kernel),
    construct sourceTheory "pair" [m56, m75] (by decide +kernel),
    construct sourceTheory "pair" [m61, m76] (by decide +kernel),
    construct sourceTheory "pair" [m55, m77] (by decide +kernel),
    construct sourceTheory "pair" [m37, m78] (by decide +kernel),
    send sourceTheory m79,
    fresh sourceTheory 81,
    -- Terminal_Process_AC_PIN_EMVmode
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
        fresh := [("sessionID", 81)],
        messages := [("AC", m61), ("AIP", m37), ("ATC", m56), ("IAD", m55), ("MCC", m14), ("PIN", m0), ("TTQ", m17), ("Track2", m39), ("UN", m19), ("amount", m18)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term")] },
    -- Terminal_Bank_Network
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        messages := [("R", m25), ("S", m80), ("channelID", m81), ("msg", m88)] },
    -- Bank_response_to_Terminal_NoPIN
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
        messages := [("AIP", m37), ("ATC", m56), ("DeviceType", m23), ("IAD", m55), ("KM", m48), ("MCC", m82), ("PIN", m89), ("TTQ", m17), ("Track2", m39), ("UN", m19), ("amount", m18), ("certBank", m34), ("certCard", m47), ("privkCard", m40), ("pubkCard", m41), ("sessionID", m81)],
        publicNames := [("Bank", "$Bank"), ("Term", "$Term")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Bank_Accepts {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Bank_Accepts" xs q) :
    (q = 84 ∧ xs = [cls m80.term, cls m25.term, cls m19.term, cls m82.term, cls m81.term, cls m39.term, cls m37.term, cls m21.term, cls m56.term, cls m55.term, cls m61.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(84, [m80.term, m25.term, m19.term, m82.term, m81.term, m39.term, m37.term, m21.term, m56.term, m55.term, m61.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Neq {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Neq" xs q) :
    (q = 50 ∧ xs = [cls m23.term, cls m90.term]) ∨
    (q = 55 ∧ xs = [cls m23.term, cls m91.term]) ∨
    (q = 55 ∧ xs = [cls m23.term, cls m92.term]) ∨
    (q = 57 ∧ xs = [cls m23.term, cls m91.term]) ∨
    (q = 57 ∧ xs = [cls m23.term, cls m92.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(50, [m23.term, m90.term]), (55, [m23.term, m91.term]), (55, [m23.term, m92.term]), (57, [m23.term, m91.term]), (57, [m23.term, m92.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_Once {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Once" xs q) :
    (q = 27 ∧ xs = [cls m80.term]) ∨
    (q = 28 ∧ xs = [cls m93.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m80.term]), (28, [m93.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (⟨hq, ha.symm⟩)

private theorem possibilities_TerminalCreated {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "TerminalCreated" xs q) :
    (q = 27 ∧ xs = [cls m80.term, cls m14.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(27, [m80.term, m14.term])] at hr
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
  have apart0 : cls m93.term ≠ cls m80.term :=
    distinctFreeMessages m93.term m80.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_not_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.not_equal.deep := by
  intro θ _
  change (∀ (msg_a : Message), InDomain sourceTheory.sig .msg msg_a → (∀ (time_i : Rat), ((observed "Neq" [cls msg_a, cls msg_a] time_i) → False)))
  intro msg_a _ time_i
  rintro h0
  have rows_h0 := possibilities_Neq h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have apart0 : cls m90.term ≠ cls m91.term :=
    distinctFreeMessages m90.term m91.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart1 : cls m90.term ≠ cls m23.term :=
    distinctFreeMessages m90.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart2 : cls m90.term ≠ cls m92.term :=
    distinctFreeMessages m90.term m92.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart3 : cls m91.term ≠ cls m23.term :=
    distinctFreeMessages m91.term m23.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart4 : cls m91.term ≠ cls m92.term :=
    distinctFreeMessages m91.term m92.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have apart5 : cls m23.term ≠ cls m92.term :=
    distinctFreeMessages m23.term m92.term (by decide +kernel) (by decide +kernel) (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_equal : Models sourceTheory.sig (actionsTrace witness) Visa_PinPlasticAppleSamsung.equal.deep := by
  intro θ _
  change (∀ (msg_x : Message), InDomain sourceTheory.sig .msg msg_x → (∀ (msg_y : Message), InDomain sourceTheory.sig .msg msg_y → (∀ (time_i : Rat), ((observed "Eq" [cls msg_x, cls msg_y] time_i) → (EqE sourceTheory.sig.equations msg_x msg_y)))))
  intro x _ y _ t seen
  exact equality_of_rows rep witness "Eq" (by decide +kernel) x y t seen

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [Visa_PinPlasticAppleSamsung.once.deep, Visa_PinPlasticAppleSamsung.not_equal.deep, Visa_PinPlasticAppleSamsung.equal.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_once
  · exact law_not_equal
  · exact law_equal

private theorem rowsA_TerminalCreated {q : Rat} {a0 a1 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "TerminalCreated" [a0, a1] q) :
    (q = 27 ∧ a0 = cls m80.term ∧ a1 = cls m14.term) := by
  rcases possibilities_TerminalCreated h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; exact ⟨hq, e0, e1⟩

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted m80.term m80.built m25.term m25.built m81.term m81.built m39.term m39.built m37.term m37.built m21.term m21.built m56.term m56.built m55.term m55.built m61.term m61.built m19.term m19.built m82.term m82.built 84
    (by
      change (observed "Bank_Accepts" [cls m80.term, cls m25.term, cls m19.term, cls m82.term, cls m81.term, cls m39.term, cls m37.term, cls m21.term, cls m56.term, cls m55.term, cls m61.term] 84)
      exact (hasAction_sound (i := 83) (rep := rep) («as» := witness) (name := "Bank_Accepts") (args := [m80.term, m25.term, m19.term, m82.term, m81.term, m39.term, m37.term, m21.term, m56.term, m55.term, m61.term]) (by decide +kernel)))
  revert required
  change (¬ (∃ (time_j : Rat), (observed "TerminalCreated" [cls m80.term, cls m82.term] time_j)))
  rintro ⟨t_1, h_2⟩
  rcases rowsA_TerminalCreated h_2 with ⟨rfl, e_3, e_4⟩
  exact absurd e_4 (distinctFreeMessages m82.term m14.term (by decide +kernel) (by decide +kernel) (by decide +kernel))

#tamarin_check_axioms refutation

end Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC
