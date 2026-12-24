import External.emverify_visa_dda.Visa_DDA_Low_Fix.SigningKeys
import TamarinDyLean.ProtocolProofs.SignatureExecution
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.PublicKeyFields

namespace Visa_DDA_Low_Fix.SignedRecords
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignatureOccurrence
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev allowed : ∀ e ∈ E, e ∈ Exposure.equations := by decide +kernel
abbrev pk (x : Message) : Message := .app "pk" [x]
abbrev pub (σ : GSubst FV PV) (x : String) := σ ⟨x,.pub⟩
abbrev sites := obligations (rules m)
def body : Site → TheoryTerm | .signature b _ => b | _ => .pub ""
def keyTerm : Site → TheoryTerm | .signature _ k => k | _ => .pub ""
abbrev site (n : Nat) := (sites[n]?.getD sites[0])
def relation (n : Nat) := (["LtkCA","LtkCA","LtkBank","LtkBank","LtkCard","LtkCard","LtkBank","LtkCard"][n]?).getD ""

private theorem fields {expected key : Message} {σ : GSubst FV PV} {b k : TheoryTerm}
    (hit : value (byPublicKey (exactPair (cls expected) (cls (pk key)))) σ (.signature b k) ≠ Exposure.clear) :
    cls (b.inst σ) = cls expected ∧ cls (k.inst σ) = cls key := by
  classical
  apply Classical.byContradiction
  intro no
  apply hit
  funext path
  apply decide_eq_false
  intro ⟨msg,signer⟩
  exact no ⟨msg,publicKey_injective allowed ((Msg.cls_app "pk" [k.inst σ]).trans signer)⟩

private theorem signerRelation {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a z σ i r τ}
    (issued : Execution.Fired T ex z (Issuer.site a) σ) (sign : Execution.Fired T ex i r τ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (legal : p.name ∈ ["LtkCA","LtkBank","LtkCard"])
    {principal : m.Q} {key : Message} (data : (p.inst E τ).args = [principal,cls key])
    (same : cls key = cls (fr σ a.keyName)) : a.relation = p.name := by
  obtain ⟨b,ρ,u,start,kind,_,fresh⟩ := SigningRegistration.origin valid sign p mem legal data
  have eq := (identify valid start issued (fresh.trans same)).1
  exact eq ▸ kind

/-- A verified record signed by an uncompromised enrolled key comes from a
protocol signing site for that kind of credential. -/
theorem signed {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a z σ i r ρ}
    (issued : Execution.Fired T ex z (Issuer.site a) σ) (quiet : CorpusLarge.Visa.Clean m ex (cls (a.principal.inst σ)))
    (recv : Execution.Fired T ex i r ρ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (t : TheoryTerm) (arg : t ∈ p.args) (x : Var) (visible : .variable x ∈ (encode t).fields)
    (expected : Message) (success : cls (.app "verify" [ρ x,expected,pk (fr σ a.keyName)]) = cls (.app "true" [])) :
    ∃ n < 8, ∃ τ j, j < i ∧ Execution.Fired T ex j (site n).1 τ ∧ a.relation = relation n ∧
      cls ((body (site n).2).inst τ) = cls expected ∧ cls ((keyTerm (site n).2).inst τ) = cls (fr σ a.keyName) := by
  classical
  let g := exactPair (cls expected) (cls (pk (fr σ a.keyName)))
  have bit := marked_of_verified g allowed _ _ _ success (by simp [g,exactPair])
  have dirty : ¬ SignatureOccurrence.Clean (byPublicKey g) (respects (byPublicKey g) allowed) (p.inst E ρ) := by
    intro clean
    have no := visible_clear (respects (byPublicKey g) allowed) ρ arg visible clean
    exact Bool.noConfusion (bit.symm.trans (congrFun no []))
  obtain ⟨ep,he,τ,j,lt,sign,hit⟩ := earlierIn _ (respects (byPublicKey g) allowed) valid recv p mem dirty
  change ep ∈ [site 0,site 1,site 2,site 3,site 4,site 5,site 6,site 7,site 8] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨msg,key⟩ := fields hit
    have eq := identify valid (a := .ca) (b := a) sign issued key
    exact ⟨0,by decide,τ,j,lt,sign,⟨by rw [← eq.1]; rfl,msg,key⟩⟩
  · have ⟨msg,key⟩ := fields hit
    have rel := signerRelation valid issued sign R[6].premises[1] (List.getElem_mem ..) (by decide)
      (principal := cls (pub τ "CA")) (key := fr τ "privkCA") rfl key
    exact ⟨1,by decide,τ,j,lt,sign,rel,msg,key⟩
  · have ⟨msg,key⟩ := fields hit
    have rel := signerRelation valid issued sign R[12].premises[3] (List.getElem_mem ..) (by decide)
      (principal := cls (pub τ "Bank")) (key := fr τ "privkBank") rfl key
    exact ⟨2,by decide,τ,j,lt,sign,rel,msg,key⟩
  · have ⟨msg,key⟩ := fields hit
    have rel := signerRelation valid issued sign R[14].premises[4] (List.getElem_mem ..) (by decide)
      (principal := cls (pub τ "Bank")) (key := fr τ "privkBank") rfl key
    exact ⟨3,by decide,τ,j,lt,sign,rel,msg,key⟩
  · have ⟨msg,key⟩ := fields hit
    have rel := signerRelation valid issued sign R[24].premises[2] (List.getElem_mem ..) (by decide)
      (principal := cls (fr τ "PAN")) (key := fr τ "privkCard") rfl key
    exact ⟨4,by decide,τ,j,lt,sign,rel,msg,key⟩
  · have ⟨msg,key⟩ := fields hit
    have rel := signerRelation valid issued sign R[32].premises[1] (List.getElem_mem ..) (by decide)
      (principal := cls (fr τ "PAN")) (key := fr τ "privkCard") rfl key
    exact ⟨5,by decide,τ,j,lt,sign,rel,msg,key⟩
  · have ⟨msg,key⟩ := fields hit
    have rel := signerRelation valid issued sign R[39].premises[4] (List.getElem_mem ..) (by decide)
      (principal := cls (pub τ "Bank")) (key := fr τ "privkBank") rfl key
    exact ⟨6,by decide,τ,j,lt,sign,rel,msg,key⟩
  · have ⟨msg,key⟩ := fields hit
    have rel := signerRelation valid issued sign R[46].premises[3] (List.getElem_mem ..) (by decide)
      (principal := cls (fr τ "PAN")) (key := fr τ "privkCard") rfl key
    exact ⟨7,by decide,τ,j,lt,sign,rel,msg,key⟩
  · have key := (fields hit).2
    exact (privateKey valid issued quiet sign (rules m)[67].premises[1] (List.getElem_mem ..) rfl (congrArg some key)).elim

end Visa_DDA_Low_Fix.SignedRecords
