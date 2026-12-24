import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardLocalResponseFields

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem signingBank {ex i δ σ} (copy : Bool) (valid : Valid ex)
    (card : Fire ex i (cardRule copy) δ) (ident : ResponseFields copy δ σ) (c : Point.Protection ex)
    (pan : cls (F c.cardSubst "PAN") = cls (F σ "PAN")) (bank : cls (Pub c.cardSubst "Issuer") = cls (Pub σ "Issuer")) :
    cls (Pub δ "Issuer") = cls (Pub σ "Issuer") := by
  have binding := by
    exact fun (p : Fact TheoryTerm) (mem : p ∈ (cardRule copy).premises) (name : p.name = "Shk")
      (args : (p.inst E δ).args = [cls (F δ "PAN"),cls (F δ "MK")]) =>
      registeredKey valid card p mem _ _ name args
  obtain ⟨owner,panEq,_⟩ := binding R[24].premises[2] (by cases copy <;> decide +kernel) rfl rfl
  have a := issuingBank valid card owner R[24].premises[3] (by cases copy <;> decide +kernel) (cls (Pub δ "Issuer")) rfl
    (congrArg (fun q => [q,cls (Pub δ "Issuer")]) panEq.symm)
  have matched := panEq.trans (ident.pan.trans pan.symm)
  have b := issuingBank valid c.cardFire owner R[13].premises[3] (List.getElem_mem ..) (cls (Pub c.cardSubst "Issuer")) rfl
    (congrArg (fun q => [q,cls (Pub c.cardSubst "Issuer")]) matched.symm)
  exact a.symm.trans (b.trans bank)

private abbrev receivedArgs (copy : Bool) := if copy then (calls "MAC" R[26].premises[1].args[0]).getD 0 []
  else (calls "MAC" R[27].premises[1].args[0]).getD 0 []

def Responded (ex : Exe) (bound : Nat) (copy : Bool) (σ : GS) := ∃ j < bound, ∃ δ,
  Fire ex j (cardRule copy) δ ∧ ResponseFields copy δ σ ∧ cls (Pub δ "Issuer") = cls (Pub σ "Issuer")

/-- The encrypted-data authenticator binds the entire transaction and both
relay nonces to one card response, in either IAD mode. -/
theorem localResponse {ex i σ} (copy : Bool) (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (terminal : Fire ex i (responseRule copy) σ)
    (auth : cls (V σ "AIP_Data1") = cls (lit "LocalAuth")) (quiet : QuietParties ex σ) : Responded ex i copy σ := by
  classical
  obtain ⟨c,hidden,pan,bank⟩ := responseKey copy valid adm θ sorts terminal auth quiet
  let guard := ConstructorOccurrence.exactArgs [cls (V σ "SKi"),cls (terminalResponse copy σ)]
  let input := (responseRule copy).premises[1]'(by cases copy <;> decide)
  have dirty : ¬ ConstructorOccurrence.Clear guard (macOK guard) network (input.inst E σ) := by
    cases copy
    · apply ConstructorOccurrence.dirtyAt (macOK guard) network (t := R[27].premises[1].args[0]) (args := receivedArgs false)
        (.head _) (by decide +kernel)
      exact decide_eq_true rfl
    · apply ConstructorOccurrence.dirtyAt (macOK guard) network (t := R[26].premises[1].args[0]) (args := receivedArgs true)
        (.head _) (by decide +kernel)
      exact decide_eq_true rfl
  obtain ⟨ep,found,δ,j,lt,made,hit⟩ := ConstructorOccurrence.earlier "MAC" guard (macOK guard) network valid terminal input
    (List.getElem_mem ..) dirty
  change ep ∈ [(R[24],.application macSite24_0),(R[24],.application macSite24_1),
    (R[25],.application macSite25_0),(R[25],.application macSite25_1),
    (R[64],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl
  all_goals have args := ConstructorOccurrence.arguments_of_hit hit
  · exact (publicNePair "0000" _ _ (rawParts (List.cons.inj (List.cons.inj args).2).1).1.symm).elim
  · have ⟨mode,fields⟩ := responseFields (fromCard := true) (toTerminal := copy) (δ := δ) (σ := σ) (List.cons.inj (List.cons.inj args).2).1
    obtain rfl := mode
    exact ⟨j,lt,δ,made,fields,signingBank true valid made fields c pan bank⟩
  · exact (publicNePair "0000" _ _ (rawParts (List.cons.inj (List.cons.inj args).2).1).1.symm).elim
  · have ⟨mode,fields⟩ := responseFields (fromCard := false) (toTerminal := copy) (δ := δ) (σ := σ) (List.cons.inj (List.cons.inj args).2).1
    obtain rfl := mode
    exact ⟨j,lt,δ,made,fields,signingBank false valid made fields c pan bank⟩
  · have safe := c.publicInput valid made R[64].premises[0] (.head _) rfl (congrArg some (List.cons.inj args).1)
    exact Bool.noConfusion (hidden.symm.trans (congrFun safe []))

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
