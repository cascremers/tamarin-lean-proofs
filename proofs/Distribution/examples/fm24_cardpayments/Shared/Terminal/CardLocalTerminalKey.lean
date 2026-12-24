import Distribution.examples.fm24_cardpayments.Shared.KeyProtection.CardLocalSessionKey

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev QuietParties (ex : Exe) (σ : GS) :=
  (¬ Seen ex "Compromise" [cls (Pub σ "CA")]) ∧ (¬ Seen ex "Compromise" [cls (Pub σ "Issuer")]) ∧
  (¬ Seen ex "Compromise" [cls (F σ "PAN")]) ∧ ¬ Seen ex "Compromise" [cls (Pub σ "Terminal")]

private theorem protectedRequest {ex i r σ} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (fire : Fire ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Terminal_Sent_GenerateAC_C8")
    (term : (p.inst E σ).args[0]? = some (cls (Pub σ "Terminal")))
    (pan : (p.inst E σ).args[1]? = some (cls (F σ "PAN")))
    (bank : (p.inst E σ).args[2]? = some (cls (Pub σ "Issuer")))
    (ca : (p.inst E σ).args[3]? = some (cls (Pub σ "CA")))
    (aip : ((p.inst E σ).args[5]?).map first = some (cls (lit "LocalAuth")))
    (ski : (p.inst E σ).args[10]? = some (cls (V σ "SKi"))) (quiet : QuietParties ex σ) :
    AuthenticatedKey ex (cls (F σ "PAN")) (cls (Pub σ "Issuer")) (cls (V σ "SKi")) := by
  obtain ⟨ep,found,_,_,_,request,reqEq⟩ := fire.origin valid p mem
  rw [name] at found
  change ep ∈ [(R[23],R[23].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,τ,_,_,read,eq⟩ := request.origin valid R[23].premises[0] (.head _)
  change ep ∈ [(R[21],R[21].conclusions[0]),(R[22],R[22].conclusions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl
  · have ea : cls (Pub τ "CA") = cls (Pub σ "CA") := Option.some.inj ((factColumn eq 3).trans ((factColumn reqEq 3).trans ca))
    have eb : cls (Pub τ "Issuer") = cls (Pub σ "Issuer") := Option.some.inj ((factColumn eq 2).trans ((factColumn reqEq 2).trans bank))
    have ec : cls (F τ "PAN") = cls (F σ "PAN") := Option.some.inj ((factColumn eq 1).trans ((factColumn reqEq 1).trans pan))
    have et : cls (Pub τ "Terminal") = cls (Pub σ "Terminal") := Option.some.inj ((factColumn eq 0).trans ((factColumn reqEq 0).trans term))
    have ek : cls (V τ "SKi") = cls (V σ "SKi") := Option.some.inj ((factColumn eq 8).trans ((factColumn reqEq 10).trans ski))
    rw [← ec,← eb,← ek]
    exact localSessionKey valid adm θ sorts read (ea ▸ quiet.1) (eb ▸ quiet.2.1) (ec ▸ quiet.2.2.1) (et ▸ quiet.2.2.2)
  · have h := Option.some.inj ((congrArg (Option.map first) ((factColumn eq 4).trans (factColumn reqEq 5))).trans aip)
    have tag : first (cls (tuple (lit "NoLocalAuth") (V τ "AIP_Data2"))) = cls (lit "NoLocalAuth") :=
      (congrArg first (binClass ..)).trans (firstPair ..)
    exact (publicApart "NoLocalAuth".toUTF8 "LocalAuth".toUTF8 (by decide +kernel) (tag.symm.trans h)).elim

abbrev responseRule (copy : Bool) := if copy then R[26] else R[27]
abbrev cardRule (copy : Bool) := if copy then R[24] else R[25]

theorem responseKey {ex i σ} (copy : Bool) (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (fire : Fire ex i (responseRule copy) σ)
    (auth : cls (V σ "AIP_Data1") = cls (lit "LocalAuth")) (quiet : QuietParties ex σ) :
    AuthenticatedKey ex (cls (F σ "PAN")) (cls (Pub σ "Issuer")) (cls (V σ "SKi")) := by
  cases copy <;> apply protectedRequest valid adm θ sorts fire _ (.head _) rfl rfl rfl rfl rfl _ rfl quiet
  all_goals exact congrArg some (((congrArg first (binClass ..)).trans (firstPair ..)).trans auth)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
