import External.emverify_visa_dda.Visa_DDA_Low_Fix.CardAccount

namespace Visa_DDA_Low_Fix.CardRecords
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

abbrev qpair (a b : m.Q) := MsgE.applySym "pair" [a,b]
abbrev transaction (pan aip cvm pdol atc ac iad : m.Q) :=
  qpair pan (qpair aip (qpair cvm (qpair pdol (qpair atc (qpair ac iad)))))
abbrev roleData (source target : String) (data : m.Q) := qpair (cls (lit source)) (qpair (cls (lit target)) data)

theorem congrPair {a b c d : m.Q} (first : a = c) (second : b = d) : qpair a b = qpair c d := by rw [first,second]

theorem liftPair (a b : Message) : cls (pair a b) = qpair (cls a) (cls b) := Msg.cls_app ..

abbrev sent (σ : GSubst FV PV) := transaction (cls (fr σ "PAN")) (cls (R[46].premises[0].args[1].inst σ))
  (cls (v σ "CTQ")) (cls (R[46].premises[0].args[2].inst σ)) (cls (v σ "ATC")) (cls (v σ "AC")) (cls (v σ "IAD"))
abbrev received (σ : GSubst FV PV) := transaction (cls (fr σ "PAN")) (cls (R[48].premises[0].args[2].inst σ))
  (cls (v σ "CTQ")) (cls (R[48].premises[0].args[1].inst σ)) (cls (v σ "ATC")) (cls (v σ "AC")) (cls (v σ "IAD"))

def Evidence (ex : m.Exe) (i : Nat) (pan bank data : m.Q) := ∃ j τ, j < i ∧ Execution.Fired T ex j R[46] τ ∧
  cls (fr τ "PAN") = pan ∧ cls (pub τ "Bank") = bank ∧ sent τ = data

theorem Evidence.earlier {ex : m.Exe} {i j pan bank data} (h : Evidence ex i pan bank data) (less : i < j) : Evidence ex j pan bank data := by
  obtain ⟨k,τ,lt,rest⟩ := h
  exact ⟨k,τ,by omega,rest⟩

theorem cardRecord {ex : m.Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[48] σ)
    (caClean : Clean m ex (cls (pub σ "CA"))) (bankClean : Clean m ex (cls (pub σ "Bank")))
    (cardClean : Clean m ex (cls (fr σ "PAN"))) :
    Evidence ex i (cls (fr σ "PAN")) (cls (pub σ "Bank")) (received σ) := by
  obtain ⟨z,ρ,visa,account,certified,issuer⟩ := cardKey adm valid fire caClean bankClean
  have issued : Execution.Fired T ex z Issuer.visa.site ρ := visa
  have quiet : Clean m ex (cls (Issuer.visa.principal.inst ρ)) := account ▸ cardClean
  obtain ⟨n,hn,τ,j,lt,made,role,data,key⟩ := signed valid issued quiet fire packet (List.getElem_mem ..)
    packet.args[0] (List.getElem_mem ..) ⟨"SDAD",.msg⟩ (by decide +kernel) ((payload 3).inst σ)
    (replaceKey (v σ "SDAD") _ _ _ certified (checked adm valid fire 3 ⟨"SDAD",.msg⟩ ⟨"pubkCard",.msg⟩ (by decide) (by decide) rfl rfl))
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
  · have pan := CardAccount.privateCard valid made visa (List.getElem_mem (n := 2) (by decide)) key
    exact (CardAccount.noInternalAuth valid made visa pan).elim
  · have pan := CardAccount.privateCard valid made visa (List.getElem_mem (n := 1) (by decide)) key
    exact (CardAccount.noMastercardAIP valid made visa R[32].premises[2] (List.getElem_mem ..) rfl (congrArg some pan)).elim
  · have pan := CardAccount.privateCard valid made visa (List.getElem_mem (n := 3) (by decide)) key
    have bank := (CardAccount.bank valid made visa (List.getElem_mem (n := 5) (by decide)) pan).trans issuer
    have a := splitPair (splitPair (splitPair (splitPair data).2).2).2
    have pdol := splitPair a.2
    have atc := splitPair pdol.2
    have ctq := splitPair atc.2
    have last := splitPair (splitPair ctq.2).2
    refine ⟨j,τ,lt,made,pan.trans account,bank,?_⟩
    exact congrPair (pan.trans account) (congrPair last.2 (congrPair ctq.1
      (congrPair pdol.1 (congrPair atc.1 (congrPair a.1 last.1)))))

end
end Visa_DDA_Low_Fix.CardRecords
