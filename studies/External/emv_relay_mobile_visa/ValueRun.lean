import TamarinDyLean.ProtocolProofs.GroundDependency
import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace Mobile_Visa_EMV_with_MagicBytes.ValueRun
open Tamarin.Semantics GroundExecution
open Mobile_Visa_EMV_with_MagicBytes

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := Mobile_Visa_EMV_with_MagicBytes.deep

inductive Case where
  | transitZero | transitLow | transitHigh | retailLow | retailHigh
  deriving DecidableEq

def Case.mode : Case → String
  | .retailLow | .retailHigh => "nontransport"
  | _ => "transport"

def Case.amount : Case → String
  | .transitZero => "Zero"
  | .transitLow | .retailLow => "Low"
  | _ => "High"

private def Case.amountRule : Case → Nat
  | .transitZero => 3
  | .transitLow | .retailLow => 1
  | _ => 2

private def Case.cardRule : Case → Nat
  | .retailLow => 22
  | .retailHigh => 21
  | _ => 20

private def m0 : Value sourceTheory.sig := .pub "02"
private def m1 : Value sourceTheory.sig := .pub "Bank"
private def m2 : Value sourceTheory.sig := .fresh 1
private def m3 : Value sourceTheory.sig := .app "pk" [m2] (by decide)
private def m4 : Value sourceTheory.sig := .pub "CA"
private def m5 : Value sourceTheory.sig := .app "pair" [m3, m4] (by decide)
private def m6 : Value sourceTheory.sig := .app "pair" [m1, m5] (by decide)
private def m7 : Value sourceTheory.sig := .app "pair" [m0, m6] (by decide)
private def m8 : Value sourceTheory.sig := .fresh 0
private def m9 : Value sourceTheory.sig := .app "sign" [m7, m8] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m7, m9] (by decide)
private def m11 (c : Case) : Value sourceTheory.sig := .pub c.mode
private def m12 (c : Case) : Value sourceTheory.sig := .pub (if c.mode = "transport" then "MagicBytes" else "NoMagicBytes")
private def m13 : Value sourceTheory.sig := .pub "a"
private def m14 : Value sourceTheory.sig := .pub "b"
private def m15 : Value sourceTheory.sig := .app "country" [m13] (by decide)
private def m16 : Value sourceTheory.sig := .app "currency" [m14] (by decide)
private def m17 (c : Case) : Value sourceTheory.sig := .pub c.amount
private def m18 : Value sourceTheory.sig := .pub "GET_PROCESSING_OPTIONS"
private def m19 : Value sourceTheory.sig := .pub "ARQC"
private def m20 : Value sourceTheory.sig := .pub "amount"
private def m21 : Value sourceTheory.sig := .pub "YYMMDD"
private def m22 : Value sourceTheory.sig := .pub "Purchase"
private def m23 : Value sourceTheory.sig := .fresh 7
private def m24 : Value sourceTheory.sig := .app "pair" [m22, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "pair" [m21, m24] (by decide)
private def m26 : Value sourceTheory.sig := .app "pair" [m16, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m15, m26] (by decide)
private def m28 (c : Case) : Value sourceTheory.sig := .app "pair" [(m17 c), m27] (by change sourceTheory.sig.hasSym "pair" 2 = true; decide)
private def m29 (c : Case) : Value sourceTheory.sig := .app "pair" [m20, (m28 c)] (by change sourceTheory.sig.hasSym "pair" 2 = true; decide)
private def m30 (c : Case) : Value sourceTheory.sig := .app "pair" [m19, (m29 c)] (by change sourceTheory.sig.hasSym "pair" 2 = true; decide)
private def m31 (c : Case) : Value sourceTheory.sig := .app "pair" [m18, (m30 c)] (by change sourceTheory.sig.hasSym "pair" 2 = true; decide)
private def m32 (c : Case) : Value sourceTheory.sig := .app "pair" [(m12 c), (m31 c)] (by change sourceTheory.sig.hasSym "pair" 2 = true; decide)
private def m33 : Value sourceTheory.sig := .fresh 6
private def m34 (c : Case) : Value sourceTheory.sig := .pub (if c = .retailHigh then "Auth" else "noAuth")
private def m35 : Value sourceTheory.sig := .fresh 2
private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

def witness (c : Case) : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- Create_CA
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
      fresh := [("privkCA", 0)],
      publicNames := [("CA", "CA")] },
    fresh sourceTheory 1,
    -- Create_Bank
    GroundBindings.protocolStep sourceTheory 7 (by decide) {
      fresh := [("privkBank", 1), ("privkCA", 0)],
      publicNames := [("Bank", "Bank"), ("CA", "CA")] },
    fresh sourceTheory 2,
    fresh sourceTheory 3,
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    -- Create_Card_Visa
    GroundBindings.protocolStep sourceTheory 15 (by decide) {
      fresh := [("MK", 5), ("PAN", 2), ("expDate", 3), ("privkBank", 1), ("privkCard", 4)],
      messages := [("certBank", m10)],
      publicNames := [("Bank", "Bank"), ("CA", "CA")] },
    fresh sourceTheory 6,
    -- Generate_ATC
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
      fresh := [("ATC", 6)] },
    -- Generate_SDAD_Format_Visa
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
       },
    -- Select the transaction amount
    GroundBindings.protocolStep sourceTheory c.amountRule (by cases c <;> decide) {
      publicNames := [("amount", "amount")] },
    -- ValueSelector
    GroundBindings.protocolStep sourceTheory 16 (by decide) {
       },
    -- ModeSelector
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
       },
    -- Create_Terminal
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      messages := [("mode", (m11 c)), ("optBytes", (m12 c)), ("val1", m13), ("val2", m14)],
      publicNames := [("Terminal", "Terminal")] },
    fresh sourceTheory 7,
    -- Terminal_Sends_GPO_AnyValue_AnyMode_Visa
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("UN", 7)],
      messages := [("cty", m15), ("curr", m16), ("mode", (m11 c)), ("optBytes", (m12 c)), ("value", (m17 c))],
      publicNames := [("Terminal", "Terminal"), ("amount", "amount")] },
    observe sourceTheory (m32 c),
    send sourceTheory (m32 c),
    -- Compute the card verification result
    GroundBindings.protocolStep sourceTheory c.cardRule (by cases c <;> decide) {
      messages := [("TTQ", m19), ("UN", m23), ("country", m15), ("currency", m16), ("date", m21), ("typeP", m22), ("value", (m17 c))],
      publicNames := [("amount", "amount")] },
    -- Card_Responds_To_GPO_EMV_Visa_Apple
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
      fresh := [("MK", 5), ("PAN", 2), ("expDate", 3), ("privkCard", 4)],
      messages := [("ATC", m33), ("CDCVM_noCDCVM", (m34 c)), ("TTQ", m19), ("UN", m23), ("country", m15), ("currency", m16), ("date", m21), ("perceivedAppMode", (m11 c)), ("typeP", m22), ("value", (m17 c)), ("valueType", if c = .retailLow then .pub "Zero_Low" else (m17 c))],
      publicNames := [("Bank", "Bank"), ("amount", "amount"), ("furtherData", "furtherData")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private abbrev observed (c : Case) (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace (witness c)).actionOccursAt ⟨name,false,xs⟩ q

theorem admissible (c : Case) : sourceTheory.IsAdmissibleTrace (actionsTrace (witness c)) := by
  refine ⟨scenarioTraceWith rep _ (by cases c <;> decide +kernel) (by cases c <;> decide +kernel),?_⟩
  intro r hr
  change r ∈ [Mobile_Visa_EMV_with_MagicBytes.Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1.deep, Mobile_Visa_EMV_with_MagicBytes.Restr_Card_Responds_To_GPO_EMV_Visa_Samsung_1.deep, Mobile_Visa_EMV_with_MagicBytes.Restr_Bank_checkCVR_noCheckMCC_1.deep, Mobile_Visa_EMV_with_MagicBytes.equal.deep, Mobile_Visa_EMV_with_MagicBytes.not_equal.deep, Mobile_Visa_EMV_with_MagicBytes.once.deep, Mobile_Visa_EMV_with_MagicBytes.unique_role.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro θ _ mode _ amount _ mode' _ t seen
    have row := singleRow_of_occurs (rep := rep) («as» := witness c) (name := "Restr_Terminal_Sends_GPO_AnyValue_AnyMode_Visa_1")
      (time := 18) (args := [(m11 c).term,(m17 c).term,(m11 c).term]) (by cases c <;> decide +kernel) seen
    obtain ⟨_,fields⟩ := row
    change [cls mode,cls amount,cls mode'] = [cls (m11 c).term,cls (m17 c).term,cls (m11 c).term] at fields
    simp only [List.cons.injEq,and_true] at fields
    rcases c with _ | _ | _ | _ | _
    all_goals first
      | exact Or.inr (Msg.cls_eq_iff.mp fields.2.2)
      | left
        refine ⟨Msg.cls_eq_iff.mp fields.1,fun zero => ?_⟩
        exact distinctFreeMessages _ (.pub "Zero".toUTF8) (by decide) (by decide) (by decide) (fields.2.1.symm.trans (Msg.cls_eq_iff.mpr zero))
  · intro θ _ msg_x_1 _ msg_x_2 _ msg_x_3 _ msg_x_4 _ msg_x_5 _ msg_x_6 _ msg_x_7 _ msg_x_8 _ msg_x_9 _ time_NOW seen
    exact (absent (steps := witness c) (by cases c <;> rfl) seen).elim
  · intro θ _ msg_x_1 _ msg_x_2 _ msg_x_3 _ msg_x_4 _ time_NOW seen
    exact (absent (steps := witness c) (by cases c <;> rfl) seen).elim
  · intro θ _ a _ b _ t seen
    exact equality_of_rows rep (witness c) "Eq" (by cases c <;> decide +kernel) a b t seen
  · intro θ _ a _ t seen
    exact absent (steps := witness c) (by cases c <;> rfl) seen
  · intro θ _ a _ i j ⟨x,y⟩
    exact (dependency_sound signatureOK (by decide) rep (witness c) "Once" [0] [] true
      (by cases c <;> decide +kernel) x y rfl).1 rfl
  · intro θ _ a _ r _ s _ i j ⟨x,y⟩
    have eq := (dependency_sound signatureOK (by decide) rep (witness c) "Role" [0] [1] false
      (by cases c <;> decide +kernel) x y rfl).2
    exact Msg.cls_eq_iff.mp (List.cons.inj eq).1

private abbrev built (x : Message) := InDomain sourceTheory.sig .msg x

theorem finish (c : Case) :
    ∃ pan, built pan ∧ ∃ pdol, built pdol ∧ ∃ format, built format ∧ ∃ auth, built auth ∧
    ∃ i j, i < j ∧ observed c "Terminal_TTQ_out" [cls pdol,cls (m11 c).term,cls (m17 c).term] i ∧
      observed c "Card_PostGPO" [cls pan,cls pdol,cls (m17 c).term,cls format,cls auth] j ∧
      (∀ a b, observed c "OneCard" [] a ∧ observed c "OneCard" [] b → a = b) ∧
      (∀ a b, observed c "OneTerminal" [] a ∧ observed c "OneTerminal" [] b → a = b) ∧
      (∀ a, built a → ∀ b, built b → ∀ role, built role → ∀ i j,
        observed c "Role" [cls a,cls role] i ∧ observed c "Role" [cls b,cls role] j →
          EqE sourceTheory.sig.equations a b) ∧
      (¬ ∃ a, built a ∧ ∃ t, observed c "Compromise" [cls a] t) ∧
      (∀ event, built event → ∀ i j, observed c "OnlyOnce" [cls event] i ∧
        observed c "OnlyOnce" [cls event] j → i = j) := by
  refine ⟨m35.term,m35.built,(m30 c).term,(m30 c).built,(m11 c).term,(m11 c).built,(m34 c).term,(m34 c).built,18,22,by decide,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hasAction_sound (i := 17) (rep := rep) («as» := witness c) (name := "Terminal_TTQ_out")
      (args := [(m30 c).term,(m11 c).term,(m17 c).term]) (by cases c <;> decide +kernel)
  · exact hasAction_sound (i := 21) (rep := rep) («as» := witness c) (name := "Card_PostGPO")
      (args := [m35.term,(m30 c).term,(m17 c).term,(m11 c).term,(m34 c).term]) (by cases c <;> decide +kernel)
  · intro i j ⟨x,y⟩
    exact (dependency_sound signatureOK (by decide) rep (witness c) "OneCard" [] [] true
      (by cases c <;> decide +kernel) x y rfl).1 rfl
  · intro i j ⟨x,y⟩
    exact (dependency_sound signatureOK (by decide) rep (witness c) "OneTerminal" [] [] true
      (by cases c <;> decide +kernel) x y rfl).1 rfl
  · intro a _ b _ role _ i j ⟨x,y⟩
    have same := (dependency_sound signatureOK (by decide) rep (witness c) "Role" [1] [0] false
      (by cases c <;> decide +kernel) x y rfl).2
    exact Msg.cls_eq_iff.mp (List.cons.inj same).1
  · rintro ⟨a,_,t,seen⟩
    exact absent (steps := witness c) (by cases c <;> rfl) seen
  · intro event _ i j ⟨x,y⟩
    exact (dependency_sound signatureOK (by decide) rep (witness c) "OnlyOnce" [0] [] true
      (by cases c <;> decide +kernel) x y rfl).1 rfl

end Mobile_Visa_EMV_with_MagicBytes.ValueRun
