import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2UserTargetAgreementProofs
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2StarInvariant

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem peerForCommit {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[27] σ) : ∃ τ j, Execution.Fired T ex j R[19] τ ∧
    cls (τ tran) = cls (σ tran) ∧ cls (kd (nh τ) (τ tran)) = cls (star σ) ∧ cls (τ sid) = cls (σ sid) := by
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := f.origin valid R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  exact ⟨τ,j,step,Option.some.inj (col 0),Option.some.inj (col 1),Option.some.inj (col 3)⟩

theorem targetBasis {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[27] σ) (quiet : ¬ ChannelRelease ex (cls (σ tran))) :
    ∃ (e : Basis ex) (m : Mode), cls (e.subst cn) = cls (σ cn) ∧ cls (e.subst supi) = cls (σ supi) ∧
      cls (m.starKey e (σ tran)) = cls (star σ) := by
  obtain ⟨τ,j,peer,node,value,id⟩ := peerForCommit valid f
  obtain ⟨m,ρ,u,start,pdu,_,parent⟩ := targetRequest valid peer (node.symm ▸ quiet)
  obtain ⟨e,fields⟩ := coreStart valid m start
  have ident := pdu.trans id
  have parts : cls (ρ cn) = cls (σ cn) ∧ cls (ρ supi) = cls (σ supi) := by
    cases m
    · exact pduParticipants valid start f R[17].premises[3] (List.getElem_mem ..) R[27].premises[2] (List.getElem_mem ..)
        (id := cls (ρ src)) rfl (by rw [ident]; rfl)
    · exact pduParticipants valid start f R[18].premises[4] (List.getElem_mem ..) R[27].premises[2] (List.getElem_mem ..)
        (id := cls (ρ src)) rfl (by rw [ident]; rfl)
  exact ⟨e,m,fields.owner.trans parts.1,fields.subscriber.trans parts.2,
    (kCong ((coreParent fields m).trans parent) node.symm).trans value⟩

/-- Registration and target handover confirmations use distinct public
plaintexts. Only a genuine earlier UE handover emits the target confirmation. -/
theorem targetRunning {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[26] σ) (e : Basis ex) (m : Mode) (node : Seaf.M)
    (value : cls (star σ) = cls (m.starKey e node)) :
    ∃ j, ex.trace.actionOccursAt (row "Running" [cls (e.subst supi),cls node,cls (agreement "TRAN" "UE" "K_gNB_star" (m.starKey e node))]) j := by
  obtain ⟨ep,found,τ,j,_,start,eq⟩ := f.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[23],R[23].conclusions[0]),(R[24],R[24].conclusions[0])] at found
  have relate (l : Mode) (step : Execution.Fired T ex j l.user τ)
      (shape : cls (userChild l τ) = cls (star σ)) :
      ∃ j, ex.trace.actionOccursAt (row "Running" [cls (e.subst supi),cls node,cls (agreement "TRAN" "UE" "K_gNB_star" (m.starKey e node))]) j := by
    obtain ⟨b,sub,_,base,radio,_⟩ := userAtStart valid l step
    have same := shape.trans value
    have fields := fieldsK ((kCong (userParentShape valid l step b base radio) rfl).trans same)
    have owner := (decode (fieldsK fields.1).1).2.2
    have run : ex.trace.actionOccursAt (row "Running" [cls (τ supi),cls (τ tran),cls (agreement "TRAN" "UE" "K_gNB_star" (userChild l τ))]) ((j+1 : Nat) : Rat) := by
      cases l
      · exact (step.firingAt valid).action R[23].actions[5] (List.getElem_mem ..)
      · exact (step.firingAt valid).action R[24].actions[6] (List.getElem_mem ..)
    rw [← sub,owner,fields.2,agreementCong "TRAN" "UE" "K_gNB_star" same] at run
    exact ⟨_,run⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  · exact relate .keep start (Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[5]?) eq))
  · exact relate .change start (Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[5]?) eq))

end «5G_n2_handover».Amf
