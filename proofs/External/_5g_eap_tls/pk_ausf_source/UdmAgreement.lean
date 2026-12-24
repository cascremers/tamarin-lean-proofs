import External._5g_eap_tls.pk_ausf_source.SubscriberRequest
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace «5G_EAP_TLS».UdmAgreement
open Tamarin.Semantics GroundExecution TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev party (σ : GSubst FV PV) := σ ⟨"idUDM",.pub⟩
abbrev label (value : M) := pair (lit "UDM") (pair (lit "UE") value)
abbrev commitName : Bool → String | false => "Commit" | true => "CommitConf"
private def tags : List Tag := [⟨2,[.left],"UDM"⟩,⟨2,[.right,.left],"UE"⟩]

private theorem built {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (x : Var)
    (decl : (Term.var x : TheoryTerm).declared T.sig = true := by decide +kernel) : (σ x).Built T.sig :=
  T.built_term (by intro h; contradiction) fire.sorted (.var x) decl

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem sameHome (adm : T.IsAdmissibleTrace ex.trace) {i j σ τ}
    (first : Execution.Fired T ex i R[11] σ) (second : Execution.Fired T ex j R[11] τ)
    (sub : cls (fresh σ "supi") = cls (fresh τ "supi")) : cls (party σ) = cls (party τ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 «5G_EAP_TLS».subscribe_once.deep (List.getElem_mem (l := T.restrictions) (n := 9) (by decide)) θ b.sorted
  have h := (first.firingAt valid).action R[11].actions[1] (List.getElem_mem ..)
  have g := (second.firingAt valid).action R[11].actions[1] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Subscribe" [cls (fresh σ "supi"),cls (party σ)]) _ at h
  change ex.trace.actionOccursAt (row "Subscribe" [cls (fresh τ "supi"),cls (party τ)]) _ at g
  rw [sub] at h
  have time := law (party σ) (built first _) (party τ) (built second _) (fresh τ "supi") (built second _) _ _ ⟨h,g⟩
  change ((i+1 : Nat) : Rat) = ((j+1 : Nat) : Rat) at time
  rw [time] at h
  have eq := Theory.sameTimeAction adm.1 "Subscribe" (by decide +kernel) (f := row "Subscribe" [cls (fresh τ "supi"),cls (party σ)]) (h := row "Subscribe" [cls (fresh τ "supi"),cls (party τ)]) rfl rfl h g
  exact Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq) 1)

include valid in
private theorem capture (late : Bool) {udm ue data : M} {t}
    (seen : ex.trace.actionOccursAt (row (commitName late) [cls udm,cls ue,cls (label data)]) t) :
    (∃ i σ, Execution.Fired T ex i R[15] σ ∧ cls (v σ "idUDM") = cls udm ∧ cls (v σ "supi") = cls ue) ∧
      ex.trace.actionOccursAt (row "Honest" [cls ue]) t := by
  obtain ⟨ep,he,σ,i,fire,rfl,args⟩ := Execution.firedTagged valid signature seen tags (by
    intro tag mem
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [Tag.holds,label,field,fstPair,sndPair,lit,PubConst.const])
  cases late
  · change ep ∈ [(R[15],R[15].actions[2]),(R[15],R[15].actions[3])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    all_goals
      have sub : cls (v σ "supi") = cls ue := Option.some.inj (col args 1)
      refine ⟨⟨i,σ,fire,Option.some.inj (col args 0),sub⟩,?_⟩
      rw [← sub]
      exact (fire.firingAt valid).action R[15].actions[13] (List.getElem_mem ..)
  · change ep ∈ [(R[33],R[33].actions[3])] at he
    obtain rfl := List.mem_singleton.mp he
    have sub : cls (v σ "supi") = cls ue := Option.some.inj (col args 1)
    have who : cls (v σ "idUDM") = cls udm := Option.some.inj (col args 0)
    obtain ⟨ep,he,τ,j,_,registered,eq⟩ := fire.origin valid R[33].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[15],R[15].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have fields := congrArg (fun f : GFact FV PV E => f.args) eq
    refine ⟨⟨j,τ,registered,(Option.some.inj (col fields 1)).trans who,(Option.some.inj (col fields 5)).trans sub⟩,?_⟩
    rw [← sub]
    exact (fire.firingAt valid).action R[33].actions[5] (List.getElem_mem ..)

include valid in
theorem agreement (adm : T.IsAdmissibleTrace ex.trace) (late : Bool) {udm ue data : M} {t}
    (seen : ex.trace.actionOccursAt (row (commitName late) [cls udm,cls ue,cls (label data)]) t) :
    (∃ x : M, x.Built T.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Running" [cls ue,cls udm,cls (label x)]) u) ∨
    (∃ u, ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") ue)]) u ∧ ex.trace.actionOccursAt (row "Honest" [cls ue]) t) := by
  obtain ⟨⟨i,σ,use,who,sub⟩,honest⟩ := capture valid late seen
  rcases origin valid use with ⟨j,τ,send,supi⟩ | ⟨j,τ,leak,supi⟩
  · obtain ⟨_,ρ,h1,id1,a1⟩ := handset valid send
    obtain ⟨_,π,h2,id2,a2⟩ := enrollment valid use
    have home := sameHome valid adm h1 h2 ((id1.trans supi).trans id2.symm)
    have sn := a1.symm.trans ((home.trans a2).trans who)
    have id := supi.trans sub
    refine Or.inl ⟨pair (lit "supi") (v τ "supi"),T.built_term (by intro h; contradiction) send.sorted (.app "pair" [.pub "supi",.var ⟨"supi",.msg⟩]) (by decide),((j+1 : Nat) : Rat),?_⟩
    rw [← id,← sn]
    exact (send.firingAt valid).action R[12].actions[2] (List.getElem_mem ..)
  · refine Or.inr ⟨((j+1 : Nat) : Rat),?_,honest⟩
    have id : cls (pair (lit "UE") (v τ "supi")) = cls (pair (lit "UE") ue) := pairClassCong rfl (supi.trans sub)
    rw [← id]
    exact (leak.firingAt valid).action R[2].actions[0] (List.getElem_mem ..)

end «5G_EAP_TLS».UdmAgreement
