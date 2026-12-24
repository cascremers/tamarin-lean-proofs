import TamarinDyLean.ProtocolProofs.Coaction
import External.double_ratchet_clone_detection.double_ratchet.ThreadOrigin
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace double_ratchet.ReceiveObservations
open Tamarin.Semantics ThreadOrigin

private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev M := Msg FV PV

theorem receive {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {th a b msg e n : Q} {t : Rat} (seen : tr.actionOccursAt (row "ReceivesMessage" [th,a,b,msg,e,n]) t) :
    ∃ s : M, s.Built T.sig ∧ tr.actionOccursAt (row "ChainStep" [th,a,b,e,cls s,n]) t := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  have fields := congrArg Fact.args eq
  let project (xs : List Q) (s : M) := (xs.take 3 ++ (xs.drop 4).take 1 ++ [cls s] ++ xs.drop 5)
  have h : ∃ s : M, s.Built T.sig ∧ tr.actionOccursAt (row "ChainStep" (project (ep.2.inst E σ).args s)) t := by
    change ep ∈ [(R[14],R[14].actions[6]), (R[15],R[15].actions[2]), (R[16],R[16].actions[0]), (R[17],R[17].actions[0]), (R[18],R[18].actions[0]), (R[19],R[19].actions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨R[14].actions[2].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[14].actions[2] (List.getElem_mem ..)⟩
    · exact ⟨R[15].actions[3].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[15].actions[3] (List.getElem_mem ..)⟩
    · exact ⟨R[16].actions[1].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[16].actions[1] (List.getElem_mem ..)⟩
    · exact ⟨R[17].actions[1].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[17].actions[1] (List.getElem_mem ..)⟩
    · exact ⟨R[18].actions[1].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[18].actions[1] (List.getElem_mem ..)⟩
    · exact ⟨R[19].actions[1].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[19].actions[1] (List.getElem_mem ..)⟩
  rw [fields] at h
  exact h

theorem detect {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {th a b e n mac : Q} {t : Rat} (seen : tr.actionOccursAt (row "DetectClone" [th,a,b,e,n,mac]) t) :
    ∃ s : M, s.Built T.sig ∧ tr.actionOccursAt (row "ChainStep" [th,a,b,e,cls s,n]) t := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  have fields := congrArg Fact.args eq
  let project (xs : List Q) (s : M) := (xs.take 4 ++ [cls s] ++ (xs.drop 4).take 1)
  have h : ∃ s : M, s.Built T.sig ∧ tr.actionOccursAt (row "ChainStep" (project (ep.2.inst E σ).args s)) t := by
    change ep ∈ [(R[18],R[18].actions[4]), (R[19],R[19].actions[4])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact ⟨R[18].actions[1].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[18].actions[1] (List.getElem_mem ..)⟩
    · exact ⟨R[19].actions[1].args[4].inst σ, T.built_term (by intro h; contradiction) fire.sorted _ (by decide +kernel),
        fire.action R[19].actions[1] (List.getElem_mem ..)⟩
  rw [fields] at h
  exact h

/-- A chain step at a detection time observes the incoming message, even
when the detection's counter differs from the stored state. -/
theorem detectedReceipt {tr : Trace FV PV E} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {th a b e s n : Q} {j} (chain : tr.actionOccursAt (row "ChainStep" [th,a,b,e,s,n]) j)
    {f : GFact FV PV E} (name : f.name = "DetectClone") (detected : tr.actionOccursAt f j) :
    ∃ msg : Q, tr.actionOccursAt (row "ReceivesMessage" [th,a,b,msg,e,n]) j := by
  obtain ⟨ep,he,σ,fire,_⟩ := T.firing_of_action valid detected
  rw [name] at he
  change ep ∈ [(R[18],R[18].actions[4]),(R[19],R[19].actions[4])] at he
  rcases List.mem_cons.mp he with rfl | he
  · have eq := fire.identify_action "ChainStep" rfl R[18].actions[1] (by decide +kernel) chain
    let msg := cls (R[18].actions[0].args[3].inst σ)
    let project := fun (xs : List Q) => xs.take 3 ++ [msg] ++ (xs.drop 3).take 1 ++ xs.drop 5
    have act := fire.action R[18].actions[0] (List.getElem_mem ..)
    exact ⟨msg,congrArg (fun f : GFact FV PV E => row "ReceivesMessage" (project f.args)) eq ▸ act⟩
  · obtain rfl := List.mem_singleton.mp he
    have eq := fire.identify_action "ChainStep" rfl R[19].actions[1] (by decide +kernel) chain
    let msg := cls (R[19].actions[0].args[3].inst σ)
    let project := fun (xs : List Q) => xs.take 3 ++ [msg] ++ (xs.drop 3).take 1 ++ xs.drop 5
    have act := fire.action R[19].actions[0] (List.getElem_mem ..)
    exact ⟨msg,congrArg (fun f : GFact FV PV E => row "ReceivesMessage" (project f.args)) eq ▸ act⟩

/-- The receive and detection queries observe the same counter as the
simultaneous chain step, including when a detection reports an incoming value. -/
theorem received_of_chain (progress : double_ratchet.rcv_nr_from_non_clone_increases_monotonically_for_epoch_key) :
    double_ratchet.received_rcv_nr_from_non_clone_increases_monotonically_for_epoch_key := by
  intro tr adm θ sorted th ht sender hs receiver hr msg1 _ msg2 _ n1 hn1 n2 hn2 epoch he i j
    ⟨first,second,order,clean⟩
  obtain ⟨s1,hs1,step1⟩ := receive adm.1 first
  obtain ⟨s2,hs2,step2⟩ := receive adm.1 second
  exact progress tr adm θ sorted th ht sender hs receiver hr s1 hs1 s2 hs2 n1 hn1 n2 hn2 epoch he i j
    ⟨step2,step1,order,clean⟩

theorem detection_of_chain (progress : double_ratchet.rcv_nr_from_non_clone_increases_monotonically_for_epoch_key) :
    double_ratchet.rcv_nr_from_non_clone_increases_monotonically_for_epoch_key_at_detect := by
  intro tr adm θ sorted th ht sender hs receiver hr s1 hs1 n1 hn1 n2 hn2 epoch he mac _ i j
    ⟨detected,step1,order,clean⟩
  obtain ⟨s2,hs2,step2⟩ := detect adm.1 detected
  exact progress tr adm θ sorted th ht sender hs receiver hr s1 hs1 s2 hs2 n1 hn1 n2 hn2 epoch he i j
    ⟨step2,step1,order,clean⟩

#tamarin_check_axioms receive
#tamarin_check_axioms detect
#tamarin_check_axioms received_of_chain
#tamarin_check_axioms detection_of_chain
end double_ratchet.ReceiveObservations
