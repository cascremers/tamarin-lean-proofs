import Distribution.examples.fm24_cardpayments.Shared.KeyProtection.CardLocalKeyProtection
import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardLocalCertificates

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety Point
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem binCong (f : String) {a b c d : C} (left : a = c) (right : b = d) : bin f a b = bin f c d := by
  rw [left,right]

theorem factColumn {a b : GFact FV PV E} (eq : a = b) (j : Nat) : a.args[j]? = b.args[j]? :=
  congrArg (fun p : GFact FV PV E => p.args[j]?) eq

def AuthenticatedKey (ex : Exe) (pan bank key : C) :=
  ∃ c : Protection ex, visible c.tags key [] = true ∧ cls (F c.cardSubst "PAN") = pan ∧ cls (Pub c.cardSubst "Issuer") = bank

/-- A terminal that validated both certificates uses the DH product of its
own private key, the certified card key and the blinding factor it received. -/
theorem localSessionKey {ex i σ} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (fire : Fire ex i R[21] σ)
    (caQuiet : ¬ Seen ex "Compromise" [cls (Pub σ "CA")]) (issuerQuiet : ¬ Seen ex "Compromise" [cls (Pub σ "Issuer")])
    (cardQuiet : ¬ Seen ex "Compromise" [cls (F σ "PAN")]) (terminalQuiet : ¬ Seen ex "Compromise" [cls (Pub σ "Terminal")]) :
    AuthenticatedKey ex (cls (F σ "PAN")) (cls (Pub σ "Issuer")) (cls (V σ "SKi")) := by
  obtain ⟨ci,δ,issued,certificate,bank⟩ := checkedCard valid adm θ sorts fire caQuiet issuerQuiet
  have contents := rawParts (rawParts certificate).2
  have pan : cls (F δ "PAN") = cls (F σ "PAN") := (rawParts (hashInjective contents.1)).1
  have qc : cls (dh generator (F δ "dC")) = cls (V σ "QC") := contents.2
  obtain ⟨ep,found,_,_,_,read,readEq⟩ := fire.origin valid R[21].premises[0] (.head _)
  change ep ∈ [(R[19],R[19].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,_,_,_,relay,relayEq⟩ := read.origin valid R[19].premises[0] (.head _)
  change ep ∈ [(R[17],R[17].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,η,_,_,start,startEq⟩ := relay.origin valid R[17].premises[0] (.head _)
  change ep ∈ [(R[16],R[16].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,γ,ti,_,terminal,terminalEq⟩ := start.origin valid R[16].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[14],R[14].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have who : cls (Pub γ "Terminal") = cls (Pub σ "Terminal") := Option.some.inj
    ((factColumn terminalEq 0).trans ((factColumn startEq 0).trans ((factColumn relayEq 0).trans (factColumn readEq 0))))
  have dt : cls (F γ "dT") = cls (V η "dT") := Option.some.inj (factColumn terminalEq 1)
  have blind : cls (V η "r") = cls (V σ "r") := Option.some.inj
    ((factColumn startEq 4).trans ((factColumn relayEq 4).trans (factColumn readEq 4)))
  have point : cls (V η "blindedQC") = cls (dh (V σ "QC") (V σ "r")) := Option.some.inj
    ((factColumn startEq 2).trans ((factColumn relayEq 2).trans (factColumn readEq 2)))
  have key : cls (sessionKey (dh (V η "blindedQC") (V η "dT"))) = cls (V σ "SKi") := Option.some.inj
    ((factColumn startEq 6).trans ((factColumn relayEq 6).trans (factColumn readEq 6)))
  obtain ⟨cn,cv⟩ := issued.sorted ⟨"dC",.fresh⟩
  obtain ⟨tn,tv⟩ := terminal.sorted ⟨"dT",.fresh⟩
  let c : Protection ex := ⟨⟨cn,tn⟩,ci,δ,issued,cv,pan ▸ cardQuiet,ti,γ,terminal,tv,who ▸ terminalQuiet⟩
  have w := c.clearWeight valid start R[16].premises[0] (.head _) (x := cls (R[16].premises[0].args[0].inst η)) (.head _) [true,true,true,true]
  have zero : weight c.tags (cls (V η "r")) = neutral := Prod.ext w.1 w.2
  have hidden := agreedKey (F δ "dC") (F γ "dT") (V η "r") (c.weights valid).1 (c.weights valid).2 zero
  have base : cls (V η "blindedQC") = cls (dh (dh generator (F δ "dC")) (V η "r")) := by
    exact point.trans ((binClass "exp" _ _).trans ((binCong "exp" qc.symm blind.symm).trans (binClass "exp" _ _).symm))
  have eq : cls (sessionKey (dh (V η "blindedQC") (V η "dT"))) =
      cls (sessionKey (dh (dh (dh generator (F δ "dC")) (V η "r")) (F γ "dT"))) := by
    have pow := (binClass "exp" (V η "blindedQC") (V η "dT")).trans
      ((binCong "exp" base dt.symm).trans (binClass "exp" _ _).symm)
    exact (unoClass "KDF_SKi" _).trans ((congrArg (uno "KDF_SKi") pow).trans (unoClass "KDF_SKi" _).symm)
  exact ⟨c,(key.symm.trans eq).symm ▸ hidden,pan,bank⟩

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
