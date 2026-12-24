import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardCertificateOrigins
import Distribution.examples.fm24_cardpayments.Shared.Cryptograms.CardCryptogramTransactions

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private abbrev verify (s m k : M) : M := .app "verify" [s,m,k]
private abbrev yes : M := .app "true" []
private abbrev issuerBody (σ : GS) :=
  tuple (lit "02") (tuple (Pub σ "Issuer") (tuple (V σ "pubkIssuer") (Pub σ "CA")))
abbrev localAip (σ : GS) := tuple (lit "LocalAuth") (V σ "AIP_Data2")
private abbrev cardBody (σ : GS) :=
  tuple (lit "14") (tuple (.app "h" [tuple (F σ "PAN") (tuple (V σ "expDate") (localAip σ))]) (V σ "QC"))

private theorem withKey {s m actual k : M} (h : cls (verify s m actual) = cls yes)
    (key : cls actual = cls (pk k)) : cls (verify s m (pk k)) = cls yes :=
  ((Msg.cls_app (E := E) "verify" [s,m,pk k]).trans
    ((congrArg (fun q => MsgE.applySym "verify" [cls s,cls m,q]) key.symm).trans
      (Msg.cls_app (E := E) "verify" [s,m,actual]).symm)).trans h

private theorem certificateChecks {ex i σ} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (fire : Fire ex i R[21] σ) :
    cls (verify (V σ "sign2") (issuerBody σ) (V σ "pubkCA")) = cls yes ∧
    cls (verify (V σ "sign4") (cardBody σ) (V σ "pubkIssuer")) = cls yes := by
  have truth : yes.Built deep.sig := .app _ _ rfl (by simp)
  constructor
  · have built := deep.built_term (by intro h; contradiction) fire.sorted R[21].actions[1].args[0] (by decide +kernel)
    exact Msg.cls_eq_iff.mpr (adm.2 deep.restrictions[0] (List.getElem_mem ..) θ sorts _ built _ truth _
      ((fire.firingAt valid).action R[21].actions[1] (List.getElem_mem ..)))
  · have built := deep.built_term (by intro h; contradiction) fire.sorted R[21].actions[2].args[0] (by decide +kernel)
    exact Msg.cls_eq_iff.mpr (adm.2 deep.restrictions[0] (List.getElem_mem ..) θ sorts _ built _ truth _
      ((fire.firingAt valid).action R[21].actions[2] (List.getElem_mem ..)))

private theorem checkedIssuer {ex i σ} (valid : Valid ex) (fire : Fire ex i R[21] σ)
    (quiet : ¬ Seen ex "Compromise" [cls (Pub σ "CA")])
    (checked : cls (verify (V σ "sign2") (issuerBody σ) (V σ "pubkCA")) = cls yes) :
    ∃ j τ, Fire ex j R[5] τ ∧ cls (Pub τ "Issuer") = cls (Pub σ "Issuer") ∧ cls (V σ "pubkIssuer") = cls (pk (F τ "privkIssuer")) := by
  obtain ⟨ep,found,ρ,_,_,ca,eq⟩ := fire.origin valid R[21].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[1])] at found
  obtain rfl := List.mem_singleton.mp found
  have fields := List.cons.inj (congrArg Fact.args eq)
  have caName : cls (Pub ρ "CA") = cls (Pub σ "CA") := fields.1
  have cert := (List.cons.inj fields.2).1
  have pubEq := (rawParts (rawParts (rawParts (rawParts cert).1).2).2).1
  have key := withKey checked pubEq.symm
  obtain ⟨ep,found,j,τ,made,msg,_⟩ := certifiedOrigin valid fire _ _ (caCredential ca) (caName ▸ quiet)
    R[21].premises[1] (List.getElem_mem ..) R[21].premises[1].args[0] (.head _) ⟨"sign2",.msg⟩ (by decide +kernel) key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl
  · exact (publicApart "01".toUTF8 "02".toUTF8 (by decide +kernel) (rawParts msg).1).elim
  · have body := rawParts (rawParts msg).2
    exact ⟨j,τ,made,body.1,(rawParts body.2).1.symm⟩
  · exact (publicApart "14".toUTF8 "02".toUTF8 (by decide +kernel) (rawParts msg).1).elim

/-- Validating the issuer and card certificates binds the terminal's
unblinded public key to the card's registered ECDH key. -/
theorem checkedCard {ex i σ} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (fire : Fire ex i R[21] σ)
    (caQuiet : ¬ Seen ex "Compromise" [cls (Pub σ "CA")]) (issuerQuiet : ¬ Seen ex "Compromise" [cls (Pub σ "Issuer")]) :
    ∃ j τ, Fire ex j R[13] τ ∧ cls (cardCert.1.inst τ) = cls (cardBody σ) ∧ cls (Pub τ "Issuer") = cls (Pub σ "Issuer") := by
  have checks := certificateChecks valid adm θ sorts fire
  obtain ⟨_,ρ,issuer,bank,pubEq⟩ := checkedIssuer valid fire caQuiet checks.1
  obtain ⟨ep,found,j,τ,made,msg,signing⟩ := certifiedOrigin valid fire _ _ (issuerCredential issuer) (bank ▸ issuerQuiet)
    R[21].premises[1] (List.getElem_mem ..) R[21].premises[1].args[0] (.head _) ⟨"sign4",.msg⟩ (by decide +kernel)
    (withKey checks.2 pubEq)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl
  · exact (publicApart "01".toUTF8 "14".toUTF8 (by decide +kernel) (rawParts msg).1).elim
  · exact (publicApart "02".toUTF8 "14".toUTF8 (by decide +kernel) (rawParts msg).1).elim
  · have actual : Credential ex (cls (Pub τ "Issuer")) (cls (F τ "privkIssuer")) :=
      credentialOfPremise valid made R[13].premises[4] (List.getElem_mem ..) (by decide +kernel) rfl
    change cls (F τ "privkIssuer") = cls (F ρ "privkIssuer") at signing
    exact ⟨j,τ,made,msg,(Credential.sameOwner valid (signing ▸ actual) (issuerCredential issuer)).trans bank⟩

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
