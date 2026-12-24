import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2TargetCommit
import TamarinDyLean.ProtocolProofs.LinearStages

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber LinearStages
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private def Request (parent node : Seaf.M) (args : List Seaf.Q) := args[2]? = some (cls node) ∧
  ∃ tail : Seaf.M, args[3]? = some (cls (tag "ho_req" (pair parent tail)))

private theorem forwardSeed {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    (m : Mode) (node : Seaf.M) {ep i σ} (found : ep ∈ T.producers "SndS")
    (f : Execution.Fired T ex i ep.1 σ) (hit : Request (m.parent e) node (ep.2.inst E σ).args) :
    ∃ (l : Mode), Execution.Fired T ex i l.forward σ ∧ cls (σ key) = cls (e.subst key) := by
  obtain ⟨_,tail,raw⟩ := hit
  change ep ∈ coreSends at found
  simp only [coreSends,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have text := Option.some.inj raw
  all_goals first
    | exact False.elim ((by decide : "ho_req_ack".toUTF8 ≠ "ho_req".toUTF8) (Amf.tagParts (s := "ho_req_ack") (t := "ho_req") text).1)
    | exact False.elim ((by decide : "ho_cmd".toUTF8 ≠ "ho_req".toUTF8) (Amf.tagParts (s := "ho_cmd") (t := "ho_req") text).1)
    | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_req".toUTF8) (Amf.tagParts (s := "MRU") (t := "ho_req") text).1)
    | exact False.elim (pairNotPublic _ _ _ text.symm)
    | skip
  all_goals have parent := (pairParts (Amf.tagParts (s := "ho_req") (t := "ho_req") text).2).1
  · exact False.elim (kdNotFresh f "TRAN_ID" _ _ parent.symm)
  · obtain ⟨b,fields⟩ := coreStart valid .keep f
    have same := (coreParent fields .keep).trans parent
    exact ⟨.keep,f,fields.seed.symm.trans (decode (fieldsK same).1).2.1⟩
  · obtain ⟨b,fields⟩ := coreStart valid .change f
    have same := (coreParent fields .change).trans parent
    exact ⟨.change,f,fields.seed.symm.trans (decode (fieldsK same).1).2.1⟩

private theorem uniqueForward {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ} (l n : Mode)
    (f : Execution.Fired T ex i l.forward σ) (g : Execution.Fired T ex j n.forward τ) (seed : cls (σ key) = cls (τ key)) : i = j := by
  let outputs : IndexedBudget.Fields := [("St_2_CN",1)]
  let states : IndexedBudget.Fields := [("St_1_CN",1)]
  have out (m : Mode) {i σ} (f : Execution.Fired T ex i m.forward σ) :
      (m.forward.conclusions[0]'(by cases m <;> decide)).inst E σ ∈ (ex.seq[i]'f.within).1.conclusions := by
    rw [f.same]; apply List.mem_map_of_mem; exact List.getElem_mem ..
  have field (m : Mode) (σ : GSubst FV PV) : IndexedBudget.field outputs
      ((m.forward.conclusions[0]'(by cases m <;> decide)).inst E σ) = some (cls (σ key)) := by cases m <;> rfl
  exact IndexedBudget.uniqueOutput valid states outputs (by decide +kernel) clean (cls (σ key)) f.within g.within
    (out l f) (out n g) (field l σ) ((field n τ).trans (congrArg some seed.symm))

/-- Track a fixed request through the three linear channel stages. Injection
at this target records its compromise. Consuming the target's state therefore
spends the single request funded by the originating seed. -/
theorem oneTargetCommit {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    (node : Seaf.M) (quiet : ¬ ChannelRelease ex (cls node)) {i j σ τ}
    (f : Execution.Fired T ex i R[27] σ) (g : Execution.Fired T ex j R[27] τ)
    (left : cls (star σ) = cls (m.starKey e node)) (right : cls (star τ) = cls (m.starKey e node)) : i = j := by
  let route := Request (m.parent e) node
  have sent : Single ex "SndS" route := by
    apply fromUniqueOutput valid _ _ (by decide +kernel)
    intro a ha b hb u v δ ρ first second one two
    obtain ⟨l,start,seed⟩ := forwardSeed valid e m node ha first one
    obtain ⟨n,other,seed'⟩ := forwardSeed valid e m node hb second two
    exact uniqueForward valid l n start other (seed.trans seed'.symm)
  have sec : Single ex "Sec" route := by
    apply transfer valid sent
    intro ep found u ρ fire hit
    change ep ∈ [(R[0],R[0].conclusions[0]),(R[2],R[2].conclusions[0])] at found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl
    · exact ⟨by decide,R[0].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
    · have receiver : cls (msg ρ "B") = cls node := Option.some.inj hit.1
      have ev := (fire.firingAt valid).action R[2].actions[1] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "Rev" [cls (msg ρ "B"),cls (lit "secureChannel")]) _ at ev
      exact False.elim (quiet ⟨_,receiver ▸ ev⟩)
  have received : Single ex "RcvS" route := by
    apply transfer valid sec
    intro ep found u ρ _ hit
    change ep ∈ [(R[1],R[1].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨by decide,R[1].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  let stored := fun xs : List Seaf.Q => xs[1]? = some (cls (m.starKey e node))
  have accepted : Single ex "St_1_TRAN" stored := by
    apply transfer valid received
    intro ep found u ρ fire hit
    change ep ∈ [(R[19],R[19].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    have key : cls (kd (nh ρ) (ρ tran)) = cls (m.starKey e node) := Option.some.inj hit
    have fields := fieldsK key
    refine ⟨by decide,R[19].premises[2],List.getElem_mem ..,rfl,rfl,congrArg some fields.2,?_,?_⟩
    · exact pair (msg ρ "NCC") (pair (tag "NASC" (flag ρ)) (pair (msg ρ "S2TTC") (ρ sid)))
    · exact congrArg some (pairClassCong rfl (pairClassCong fields.1 rfl))
  exact unique accepted f g (p := R[27].premises[0]) (q := R[27].premises[0]) (List.getElem_mem ..) (List.getElem_mem ..)
    rfl rfl rfl rfl (congrArg some left) (congrArg some right)

end «5G_n2_handover».Amf
