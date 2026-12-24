import External.lb_rcppa.lbrcppa02.Registration

namespace LB_RCPPA.P1_vehicle_complete_setup
open Tamarin.Semantics GroundExecution Flow Registration

theorem proof : LB_RCPPA.P1_vehicle_complete_setup := by
  intro tr adm θ _ rta _ vid _ ppid _ t seen
  have valid := adm.1
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[6],R[6].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"RTA",.pub⟩),cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"ppid",.msg⟩)] = [cls rta,cls vid,cls ppid] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  have signs := σfire.action R[6].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "HasSignatureKeys" [cls (σ ⟨"ppid",.msg⟩),cls (.app "add" [σ ⟨"cv",.msg⟩, σ ⟨"dv",.msg⟩]),cls (σ ⟨"pv1",.msg⟩),cls (σ ⟨"dv",.msg⟩)]) _ at signs
  have keys := σfire.action R[6].actions[2] (List.getElem_mem ..)
  change tr.actionOccursAt (row "HasKEKeys" [cls (σ ⟨"ppid",.msg⟩),cls (.app "sample_gaussian" [σ ⟨"rand2",.fresh⟩]),cls (.app "add" [.app "mul" [σ ⟨"mpk_ke",.msg⟩, .app "sample_gaussian" [σ ⟨"rand2",.fresh⟩]], .app "sample_gaussian" [σ ⟨"rand3",.fresh⟩]])]) _ at keys
  have auth := σfire.action R[6].actions[3] (List.getElem_mem ..)
  change tr.actionOccursAt (row "HasAuthKey" [cls (σ ⟨"ppid",.msg⟩),cls (σ ⟨"kk",.msg⟩)]) _ at auth
  obtain ⟨_,lt,a,k,v,id,vehicle,j,le,key,registered⟩ :=
    registeredBefore adm σfire R[6].premises[0] (List.getElem_mem ..) (by decide +kernel)
  change [cls (σ ⟨"vid",.msg⟩),cls (σ ⟨"ppid",.msg⟩)] =
    [cls vehicle.term,cls (identifier k.term vehicle.term v.term)] at key
  simp only [List.cons.injEq,and_true] at key
  rw [actEq.2.2] at signs keys auth
  rw [← key.1,← key.2,actEq.2.1,actEq.2.2] at registered
  constructor
  · exact ⟨(.app "add" [σ ⟨"cv",.msg⟩, σ ⟨"dv",.msg⟩]),
      ((⟨.app "add" [σ ⟨"cv",.msg⟩, σ ⟨"dv",.msg⟩],T.built_term (by intro h; contradiction) σfire.sorted (.app "add" [(.var ⟨"cv",.msg⟩),(.var ⟨"dv",.msg⟩)]) (by decide +kernel)⟩ : V)).built,
      (σ ⟨"pv1",.msg⟩),
      ((⟨σ ⟨"pv1",.msg⟩,T.built_term (by intro h; contradiction) σfire.sorted (.var ⟨"pv1",.msg⟩) (by decide +kernel)⟩ : V)).built,
      (σ ⟨"dv",.msg⟩),
      ((⟨σ ⟨"dv",.msg⟩,T.built_term (by intro h; contradiction) σfire.sorted (.var ⟨"dv",.msg⟩) (by decide +kernel)⟩ : V)).built,
      (.app "sample_gaussian" [σ ⟨"rand2",.fresh⟩]),
      ((⟨.app "sample_gaussian" [σ ⟨"rand2",.fresh⟩],T.built_term (by intro h; contradiction) σfire.sorted (.app "sample_gaussian" [(.var ⟨"rand2",.fresh⟩)]) (by decide +kernel)⟩ : V)).built,
      (.app "add" [.app "mul" [σ ⟨"mpk_ke",.msg⟩, .app "sample_gaussian" [σ ⟨"rand2",.fresh⟩]], .app "sample_gaussian" [σ ⟨"rand3",.fresh⟩]]),
      ((⟨.app "add" [.app "mul" [σ ⟨"mpk_ke",.msg⟩, .app "sample_gaussian" [σ ⟨"rand2",.fresh⟩]], .app "sample_gaussian" [σ ⟨"rand3",.fresh⟩]],T.built_term (by intro h; contradiction) σfire.sorted (.app "add" [(.app "mul" [(.var ⟨"mpk_ke",.msg⟩),(.app "sample_gaussian" [(.var ⟨"rand2",.fresh⟩)])]),(.app "sample_gaussian" [(.var ⟨"rand3",.fresh⟩)])]) (by decide +kernel)⟩ : V)).built,
      (σ ⟨"kk",.msg⟩),
      ((⟨σ ⟨"kk",.msg⟩,T.built_term (by intro h; contradiction) σfire.sorted (.var ⟨"kk",.msg⟩) (by decide +kernel)⟩ : V)).built,
      signs,keys,auth⟩
  · exact ⟨a.term,a.built,v.term,v.built,k.term,k.built,id.term,id.built,j,registered,Std.lt_of_le_of_lt le lt⟩

#tamarin_check_axioms proof
end LB_RCPPA.P1_vehicle_complete_setup
