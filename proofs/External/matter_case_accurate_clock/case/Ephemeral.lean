import External.matter_case_accurate_clock.case.Theory
import TamarinDyLean.ProtocolProofs.ExposureFlow
import TamarinDyLean.ProtocolProofs.QuotientApplication
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.Replay.Kernel

namespace MatterCASE.Ephemeral
open Tamarin.Semantics Exposure
abbrev T := MatterCASE.deep
private abbrev R := T.rules
abbrev E := T.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Q := MsgE FV PV E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
private abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
private noncomputable def power (k : Q) : Q := MsgE.applySym "exp" [cls (.pub "g".toUTF8),k]
private theorem powerClass (x : Msg FV PV) : cls (.app "exp" [.pub "g".toUTF8,x]) = power (cls x) :=
  Msg.cls_app "exp" [.pub "g".toUTF8,x]

theorem modelOK (tag : Nat) : (model tag).Respects E := by
  intro e he σ
  have supported : ∀ a ∈ E, a ∈ equations ++ [T.sig.rules[3]] := by decide +kernel
  rcases List.mem_append.mp (supported _ he) with std | ext
  · exact respects (fun _ h => h) tag _ std σ
  · obtain rfl := List.mem_singleton.mp ext
    rfl

variable {tr : Trace FV PV E}

private def colsI : Columns := [("Fabric",[0, 1, 2]), ("I_Eph",[0, 1]), ("I_ResSt",[0, 1, 2, 3, 4, 5, 6]), ("I_St1",[0, 1, 2, 4]), ("I_St2",[0, 1, 2, 3, 4, 5, 6]), ("In",[0]), ("K",[0]), ("NOsK",[0, 1, 2, 3]), ("NodeInfo",[0, 1]), ("Out",[0]), ("R_Eph",[0, 1, 2]), ("R_ResSt",[0, 1, 2, 3, 4, 5, 6]), ("R_St1",[0, 1, 2, 3, 4, 5, 6, 7]), ("RootSk",[0, 1])]
private def extraI (r : Rule) (v : Var) :=
  independent "Eph_I" r v || (r.name == R[7].name && [⟨"iRand",.fresh⟩,⟨"iSid",.fresh⟩].contains v) ||
    (r.name == R[5].name && v == ⟨"iEphsK",.fresh⟩)

theorem safeI (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {node pk : Q} {t : Rat} (tag : Nat)
    (key : pk = power (cls (.fresh tag)))
    (src : tr.actionOccursAt (row "Eph_I" [node,pk,cls (.fresh tag)]) t)
    (noLeak : ¬∃ j, tr.actionOccursAt (row "Leak_Eph" [pk]) j) {j} :
    ¬ tr.actionOccursAt (row "K" [cls (.fresh tag)]) j := by
  apply notKnownUsing (modelOK tag) colsI valid extraI (by decide +kernel) _ (by decide)
  intro u r σ fire member v h
  simp only [extraI,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rcases h with (ind | ⟨rule,other⟩) | ⟨rule,rfl⟩
  · exact independent_clear fire (by decide +kernel) (f := row "Eph_I" [node,pk,cls (.fresh tag)]) (k := 2)
      (by change rules.all (·.freshArgument "Eph_I" 2) = true; decide +kernel) rfl src ind
  · have mem : r ∈ rules.filter (·.name == R[7].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr rule⟩
    change r ∈ [R[7]] at mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl | rfl
    · apply clear_of_separate_fresh fire ⟨"iRand",.fresh⟩ rfl tag
      intro same
      change cls (σ ⟨"iRand",.fresh⟩) = cls (.fresh tag) at same
      have present : row "Fr" [cls (σ ⟨"iRand",.fresh⟩)] ∈ (R[7].inst E σ).premises :=
        List.mem_map_of_mem (List.getElem_mem (l := R[7].premises) (n := 4) (by decide))
      rw [same] at present
      have timeEq := fire.timeOfFreshAction (by decide +kernel) present 2 (by change rules.all (·.freshArgument "Eph_I" 2) = true; decide +kernel) rfl src
      have actual := fire.identify_action "Eph_I" rfl R[7].actions[1] (by rfl) (timeEq ▸ src)
      have thisKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) actual)
      have apart := fire.distinctFreshPremises (by decide +kernel) (x := cls (σ ⟨"iEphsK",.fresh⟩)) (y := cls (σ ⟨"iRand",.fresh⟩))
        (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))
      exact apart (thisKey.trans same.symm)
    · apply clear_of_separate_fresh fire ⟨"iSid",.fresh⟩ rfl tag
      intro same
      change cls (σ ⟨"iSid",.fresh⟩) = cls (.fresh tag) at same
      have present : row "Fr" [cls (σ ⟨"iSid",.fresh⟩)] ∈ (R[7].inst E σ).premises :=
        List.mem_map_of_mem (List.getElem_mem (l := R[7].premises) (n := 5) (by decide))
      rw [same] at present
      have timeEq := fire.timeOfFreshAction (by decide +kernel) present 2 (by change rules.all (·.freshArgument "Eph_I" 2) = true; decide +kernel) rfl src
      have actual := fire.identify_action "Eph_I" rfl R[7].actions[1] (by rfl) (timeEq ▸ src)
      have thisKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) actual)
      have apart := fire.distinctFreshPremises (by decide +kernel) (x := cls (σ ⟨"iEphsK",.fresh⟩)) (y := cls (σ ⟨"iSid",.fresh⟩))
        (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))))
      exact apart (thisKey.trans same.symm)
  · have mem : r ∈ rules.filter (·.name == R[5].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr rule⟩
    change r ∈ [R[5]] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply clear_of_separate_fresh fire ⟨"iEphsK",.fresh⟩ rfl tag
    intro same
    obtain ⟨ep,he,ρ,_,_,_,fields⟩ := fire.origin R[5].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[7],R[7].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have pubField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) fields)
    have secField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) fields)
    have resolved : cls (σ ⟨"iEphpK",.msg⟩) = pk :=
      pubField.symm.trans ((powerClass _).trans ((congrArg power (secField.trans same)).trans key.symm))
    have released := fire.action R[5].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "Leak_Eph" [cls (σ ⟨"iEphpK",.msg⟩)]) u at released
    exact noLeak ⟨u,resolved ▸ released⟩

theorem boundaryI (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {node pk sk : Q} {t : Rat}
    (src : tr.actionOccursAt (row "Eph_I" [node,pk,sk]) t) :
    (¬ ∃ j, tr.actionOccursAt (row "K" [sk]) j) ∨ ∃ l, tr.actionOccursAt (row "Leak_Eph" [pk]) l := by
  by_cases leak : ∃ l, tr.actionOccursAt (row "Leak_Eph" [pk]) l
  · exact Or.inr leak
  left
  obtain ⟨ep,he,σ,fire,fields⟩ := T.firing_of_action valid src
  change ep ∈ [(R[7],R[7].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨tag,hTag⟩ := fire.sorted (⟨"iEphsK",.fresh⟩ : Var)
  change σ ⟨"iEphsK",.fresh⟩ = .fresh tag at hTag
  have pubField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) fields)
  have secField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) fields)
  change cls (σ ⟨"iEphsK",.fresh⟩) = sk at secField
  change cls (.app "exp" [.pub "g".toUTF8,σ ⟨"iEphsK",.fresh⟩]) = pk at pubField
  rw [hTag] at pubField secField
  subst sk
  rintro ⟨j,known⟩
  exact safeI valid tag (pubField.symm.trans (powerClass _)) src leak known

private def colsR : Columns := [("Fabric",[0, 1, 2]), ("I_Eph",[0, 1, 2]), ("I_ResSt",[0, 1, 2, 3, 4, 5, 6]), ("I_St1",[0, 1, 2, 3, 4]), ("I_St2",[0, 1, 2, 3, 4, 5, 6]), ("In",[0]), ("K",[0]), ("NOsK",[0, 1, 2, 3]), ("NodeInfo",[0, 1]), ("Out",[0]), ("R_Eph",[0, 1]), ("R_ResSt",[0, 1, 2, 3, 4, 5, 6]), ("R_St1",[0, 1, 3, 4, 5, 6, 7]), ("RootSk",[0, 1])]
private def extraR (r : Rule) (v : Var) :=
  independent "Eph_R" r v || (r.name == R[8].name && [⟨"rRand",.fresh⟩,⟨"rSid",.fresh⟩,⟨"resId",.fresh⟩].contains v) ||
    (r.name == R[6].name && v == ⟨"rEphsK",.fresh⟩)

theorem safeR (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {node pk : Q} {t : Rat} (tag : Nat)
    (key : pk = power (cls (.fresh tag)))
    (src : tr.actionOccursAt (row "Eph_R" [node,pk,cls (.fresh tag)]) t)
    (noLeak : ¬∃ j, tr.actionOccursAt (row "Leak_Eph" [pk]) j) {j} :
    ¬ tr.actionOccursAt (row "K" [cls (.fresh tag)]) j := by
  apply notKnownUsing (modelOK tag) colsR valid extraR (by decide +kernel) _ (by decide)
  intro u r σ fire member v h
  simp only [extraR,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rcases h with (ind | ⟨rule,other⟩) | ⟨rule,rfl⟩
  · exact independent_clear fire (by decide +kernel) (f := row "Eph_R" [node,pk,cls (.fresh tag)]) (k := 2)
      (by change rules.all (·.freshArgument "Eph_R" 2) = true; decide +kernel) rfl src ind
  · have mem : r ∈ rules.filter (·.name == R[8].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr rule⟩
    change r ∈ [R[8]] at mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl | rfl | rfl
    · apply clear_of_separate_fresh fire ⟨"rRand",.fresh⟩ rfl tag
      intro same
      change cls (σ ⟨"rRand",.fresh⟩) = cls (.fresh tag) at same
      have present : row "Fr" [cls (σ ⟨"rRand",.fresh⟩)] ∈ (R[8].inst E σ).premises :=
        List.mem_map_of_mem (List.getElem_mem (l := R[8].premises) (n := 4) (by decide))
      rw [same] at present
      have timeEq := fire.timeOfFreshAction (by decide +kernel) present 2 (by change rules.all (·.freshArgument "Eph_R" 2) = true; decide +kernel) rfl src
      have actual := fire.identify_action "Eph_R" rfl R[8].actions[3] (by rfl) (timeEq ▸ src)
      have thisKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) actual)
      have apart := fire.distinctFreshPremises (by decide +kernel) (x := cls (σ ⟨"rEphsK",.fresh⟩)) (y := cls (σ ⟨"rRand",.fresh⟩))
        (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))
      exact apart (thisKey.trans same.symm)
    · apply clear_of_separate_fresh fire ⟨"rSid",.fresh⟩ rfl tag
      intro same
      change cls (σ ⟨"rSid",.fresh⟩) = cls (.fresh tag) at same
      have present : row "Fr" [cls (σ ⟨"rSid",.fresh⟩)] ∈ (R[8].inst E σ).premises :=
        List.mem_map_of_mem (List.getElem_mem (l := R[8].premises) (n := 5) (by decide))
      rw [same] at present
      have timeEq := fire.timeOfFreshAction (by decide +kernel) present 2 (by change rules.all (·.freshArgument "Eph_R" 2) = true; decide +kernel) rfl src
      have actual := fire.identify_action "Eph_R" rfl R[8].actions[3] (by rfl) (timeEq ▸ src)
      have thisKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) actual)
      have apart := fire.distinctFreshPremises (by decide +kernel) (x := cls (σ ⟨"rEphsK",.fresh⟩)) (y := cls (σ ⟨"rSid",.fresh⟩))
        (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))))
      exact apart (thisKey.trans same.symm)
    · apply clear_of_separate_fresh fire ⟨"resId",.fresh⟩ rfl tag
      intro same
      change cls (σ ⟨"resId",.fresh⟩) = cls (.fresh tag) at same
      have present : row "Fr" [cls (σ ⟨"resId",.fresh⟩)] ∈ (R[8].inst E σ).premises :=
        List.mem_map_of_mem (List.getElem_mem (l := R[8].premises) (n := 6) (by decide))
      rw [same] at present
      have timeEq := fire.timeOfFreshAction (by decide +kernel) present 2 (by change rules.all (·.freshArgument "Eph_R" 2) = true; decide +kernel) rfl src
      have actual := fire.identify_action "Eph_R" rfl R[8].actions[3] (by rfl) (timeEq ▸ src)
      have thisKey := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) actual)
      have apart := fire.distinctFreshPremises (by decide +kernel) (x := cls (σ ⟨"rEphsK",.fresh⟩)) (y := cls (σ ⟨"resId",.fresh⟩))
        (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))))
      exact apart (thisKey.trans same.symm)
  · have mem : r ∈ rules.filter (·.name == R[6].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr rule⟩
    change r ∈ [R[6]] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply clear_of_separate_fresh fire ⟨"rEphsK",.fresh⟩ rfl tag
    intro same
    obtain ⟨ep,he,ρ,_,_,_,fields⟩ := fire.origin R[6].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[8],R[8].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have pubField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) fields)
    have secField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) fields)
    have resolved : cls (σ ⟨"rEphpK",.msg⟩) = pk :=
      pubField.symm.trans ((powerClass _).trans ((congrArg power (secField.trans same)).trans key.symm))
    have released := fire.action R[6].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "Leak_Eph" [cls (σ ⟨"rEphpK",.msg⟩)]) u at released
    exact noLeak ⟨u,resolved ▸ released⟩

theorem boundaryR (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {node pk sk : Q} {t : Rat}
    (src : tr.actionOccursAt (row "Eph_R" [node,pk,sk]) t) :
    (¬ ∃ j, tr.actionOccursAt (row "K" [sk]) j) ∨ ∃ l, tr.actionOccursAt (row "Leak_Eph" [pk]) l := by
  by_cases leak : ∃ l, tr.actionOccursAt (row "Leak_Eph" [pk]) l
  · exact Or.inr leak
  left
  obtain ⟨ep,he,σ,fire,fields⟩ := T.firing_of_action valid src
  change ep ∈ [(R[8],R[8].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨tag,hTag⟩ := fire.sorted (⟨"rEphsK",.fresh⟩ : Var)
  change σ ⟨"rEphsK",.fresh⟩ = .fresh tag at hTag
  have pubField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) fields)
  have secField := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) fields)
  change cls (σ ⟨"rEphsK",.fresh⟩) = sk at secField
  change cls (.app "exp" [.pub "g".toUTF8,σ ⟨"rEphsK",.fresh⟩]) = pk at pubField
  rw [hTag] at pubField secField
  subst sk
  rintro ⟨j,known⟩
  exact safeR valid tag (pubField.symm.trans (powerClass _)) src leak known

end MatterCASE.Ephemeral
