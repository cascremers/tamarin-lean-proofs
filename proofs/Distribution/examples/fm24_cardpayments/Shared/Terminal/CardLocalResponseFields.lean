import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardLocalTerminalKey

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev iadMode (copy : Bool) : M := if copy then lit "CopyIAD" else lit "NoCopyIAD"
abbrev responseAip (copy : Bool) (σ : GS) := tuple (V σ "AIP_Data1") (iadMode copy)
abbrev sda (σ : GS) (aip : M) : M := .app "h" [tuple (F σ "PAN") (tuple (V σ "expDate") aip)]
abbrev authenticatedData (x un dr cid atc cvm iad hash : M) :=
  tuple (lit "0000") (tuple x (tuple un (tuple dr (tuple cid (tuple atc (tuple cvm (tuple iad hash)))))))
abbrev cardData (copy : Bool) (σ : GS) := authenticatedData (cardX σ) (V σ "TRRE") (V σ "DRRE") (V σ "CID")
  (V σ "ATC") (V σ "TRMD") (lit "IAD") (sda σ (responseAip copy σ))
abbrev terminalData (copy : Bool) (σ : GS) := authenticatedData (terminalX σ) (V σ "UN") (V σ "DRRE") (V σ "CID")
  (V σ "ATC") (V σ "CVM") (V σ "IAD") (sda σ (responseAip copy σ))
abbrev authCode (σ : GS) (data : M) : M := .app "MAC" [V σ "SKi",data]
abbrev cardCode (copy : Bool) (σ : GS) := code (F σ "MK") (V σ "ATC") (cardX σ) (responseAip copy σ)
  (if copy then authCode σ (cardData copy σ) else lit "0000")
abbrev responseBody (ac iad : M) := tuple (lit "0000") (tuple ac iad)
abbrev cardResponse (copy : Bool) (σ : GS) := responseBody (cardCode copy σ) (authCode σ (cardData copy σ))
abbrev terminalResponse (copy : Bool) (σ : GS) := responseBody (V σ "AC") (authCode σ (terminalData copy σ))
abbrev storedIad (copy : Bool) (iad auth : M) := if copy then tuple iad auth else iad
abbrev cardTransaction (copy : Bool) (σ : GS) := txn (F σ "PAN") (responseAip copy σ) (V σ "TRMD") (cardX σ) (V σ "ATC")
  (cardCode copy σ) (storedIad copy (lit "IAD") (authCode σ (cardData copy σ))) (lit "C8")
abbrev terminalTransaction (copy : Bool) (σ : GS) := txn (F σ "PAN") (responseAip copy σ) (V σ "CVM") (terminalX σ) (V σ "ATC")
  (V σ "AC") (storedIad copy (V σ "IAD") (authCode σ (terminalData copy σ))) (lit "C8")

private theorem authPayload {k l x y : M} (h : cls (.app "MAC" [k,x]) = cls (.app "MAC" [l,y])) : cls x = cls y :=
  (List.cons.inj (List.cons.inj (ConstructorOccurrence.application_fields "MAC" [k,x] [l,y] (macOK _) h)).2).1

private theorem modeEq {x y : Bool} (h : cls (iadMode x) = cls (iadMode y)) : x = y := by
  cases x <;> cases y
  all_goals first | rfl | exact (publicApart "CopyIAD".toUTF8 "NoCopyIAD".toUTF8 (by decide +kernel) h).elim |
    exact (publicApart "NoCopyIAD".toUTF8 "CopyIAD".toUTF8 (by decide +kernel) h).elim

structure ResponseFields (copy : Bool) (card terminal : GS) : Prop where
  pan : cls (F card "PAN") = cls (F terminal "PAN")
  tx : cls (cardTransaction copy card) = cls (terminalTransaction copy terminal)
  challenge : cls (V card "TRRE") = cls (V terminal "UN")
  response : cls (V card "DRRE") = cls (V terminal "DRRE")
  cid : cls (V card "CID") = cls (V terminal "CID")

theorem responseFields {fromCard toTerminal : Bool} {δ σ : GS}
    (payload : cls (cardResponse fromCard δ) = cls (terminalResponse toTerminal σ)) :
    fromCard = toTerminal ∧ ResponseFields toTerminal δ σ := by
  have ⟨ac,auth⟩ := rawParts (rawParts payload).2
  have ⟨x,tail₁⟩ := rawParts (rawParts (authPayload auth)).2
  have ⟨un,tail₂⟩ := rawParts tail₁
  have ⟨dr,tail₃⟩ := rawParts tail₂
  have ⟨cid,tail₄⟩ := rawParts tail₃
  have ⟨atc,tail₅⟩ := rawParts tail₄
  have ⟨cvm,tail₆⟩ := rawParts tail₅
  have ⟨iad,hash⟩ := rawParts tail₆
  have ⟨pan,rest⟩ := rawParts (hashInjective hash)
  have aip := (rawParts rest).2
  obtain rfl := modeEq (rawParts aip).2
  refine ⟨rfl,⟨pan,?_,un,dr,cid⟩⟩
  have codeEq : cls (cardCode fromCard δ) = cls (V σ "AC") := ac
  have dataEq : cls (authCode δ (cardData fromCard δ)) = cls (authCode σ (terminalData fromCard σ)) := auth
  have iadEq : cls (storedIad fromCard (lit "IAD") (authCode δ (cardData fromCard δ))) =
      cls (storedIad fromCard (V σ "IAD") (authCode σ (terminalData fromCard σ))) := by
    cases fromCard
    · exact iad
    · exact (binClass ..).trans ((congrArg (fun q => pair q _) iad).trans ((congrArg (pair _) dataEq).trans (binClass ..).symm))
  simp only [cardTransaction,terminalTransaction,txnClass,pan,aip,cvm,x,atc,codeEq,iadEq]

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
