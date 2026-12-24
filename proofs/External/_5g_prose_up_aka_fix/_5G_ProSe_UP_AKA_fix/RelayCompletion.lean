import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.NetworkKeySchedule
import External.Shared.ProSeAKA.TrafficOrigins
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.AllocationSlots

namespace UP_5G_Prose_authentication_protocol.RelayCompletion
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation ConstructorOccurrence Exposure
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- The allocated low half of the session identifier permits one relay completion. -/
theorem uniqueSession {i j σ τ} (left : Execution.Fired T ex i R[25] σ) (right : Execution.Fired T ex j R[25] τ)
    (eq : m.cls (v σ "KsessID") = m.cls (v τ "KsessID")) : i = j := by
  let low (x : m.Q) := MsgE.applySym "fst" [x]
  let key := low (m.cls (v σ "KsessID"))
  let selected (xs : List m.Q) := (xs[20]?).map low = some key
  have once : LinearStages.Single ex "St_2_relay" selected := by
    apply LinearStages.transfer valid (LinearStages.fresh valid (by decide +kernel) key)
    intro ep he k ρ _ matchKey
    change ep ∈ [(R[23],R[23].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    refine ⟨by decide +kernel,R[23].premises[0],List.getElem_mem ..,rfl,rfl,?_⟩
    change some (low (m.cls (pair (fr ρ "LSB_KsessID") (fr ρ "MSB_KsessID")))) = some key at matchKey
    have lowEq := (Path.fstPair (fr ρ "LSB_KsessID") (fr ρ "MSB_KsessID")).symm.trans (Option.some.inj matchKey)
    exact congrArg (fun x => [x]) lowEq
  apply LinearStages.unique once left right (p := R[25].premises[0]) (q := R[25].premises[0])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl rfl
  exact congrArg (fun x => some (low x)) eq.symm

include valid in
/-- An accepted completion tag originated at the handset processing the command. -/
theorem handset {i σ} (recv : Execution.Fired T ex i R[25] σ) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (v σ "idHN"))) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[24] τ ∧
      (argumentList "Int" R[24].conclusions[1].args[0]).map (fun t => m.cls (t.inst τ)) =
      (argumentList "Int" R[25].premises[1].args[0]).map (fun t => m.cls (t.inst σ)) := by
  classical
  let input := R[25].premises[1].args[0]
  let xs := argumentList "Int" input
  let want := xs.map fun t => m.cls (t.inst σ)
  let law := cryptoLaws m "Int" (by decide) (exactArgs want)
  have dirty := dirtyAt law (columns m) (σ := σ) (p := R[25].premises[1]) (t := input)
    (by decide +kernel) (args := xs) (by decide +kernel) (decide_eq_true rfl)
  have held := (NetworkKeySchedule.relayEnd valid clean recv).2.2.2
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := trafficOrigin valid clean hidden held "Int" want rfl law recv R[25].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [(R[24],.application (argumentList "Int" R[24].conclusions[1].args[0])),
    (R[25],.application (argumentList "Int" R[25].conclusions[0].args[0]))] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact ⟨j,τ,lt,made,arguments_of_hit hit⟩
  · have args := arguments_of_hit hit
    have ids : m.cls (v τ "KsessID") = m.cls (v σ "KsessID") :=
      (AgreementEvents.parts m (Option.some.inj (col args 1))).2
    exact (Nat.ne_of_lt lt (uniqueSession valid made recv ids)).elim

include valid in
private theorem policyAllocation {i0 σ0} (f0 : Execution.Fired T ex i0 R[24] σ0) :
    ∃ j τ, Execution.Fired T ex j R[18] τ ∧ m.cls (fr τ "UP_Se_Po") = m.cls (fr σ0 "UP_Se_Po") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have step1 : m.cls (fr σ1 "UP_Se_Po") = m.cls (fr σ0 "UP_Se_Po") := Option.some.inj (col a1 13)
  exact ⟨i1,σ1,f1,step1⟩

include valid in
private theorem relayAllocation {i0 σ0} (f0 : Execution.Fired T ex i0 R[26] σ0) :
    ∃ j τ, Execution.Fired T ex j R[8] τ ∧ m.cls (fr τ "User_info_relay") = m.cls (fr σ0 "User_info_relay") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have step1 : m.cls (fr σ1 "User_info_relay") = m.cls (fr σ0 "User_info_relay") := Option.some.inj (col a1 3)
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  have step2 : m.cls (fr σ2 "User_info_relay") = m.cls (fr σ1 "User_info_relay") := Option.some.inj (col a2 3)
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[18].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  have step3 : m.cls (fr σ3 "User_info_relay") = m.cls (fr σ2 "User_info_relay") := Option.some.inj (col a3 0)
  exact ⟨i3,σ3,f3,step3.trans (step2.trans step1)⟩

include valid in
private theorem differentPolicy {i j σ τ} (command : Execution.Fired T ex i R[24] σ)
    (endStep : Execution.Fired T ex j R[26] τ) : m.cls (fr σ "UP_Se_Po") ≠ m.cls (fr τ "User_info_relay") := by
  obtain ⟨_,ρ,h,p⟩ := policyAllocation valid command
  obtain ⟨_,π,r,q⟩ := relayAllocation valid endStep
  intro same
  exact h.separateByAction r valid (by decide +kernel) (.var ⟨"UP_Se_Po",.fresh⟩) (.var ⟨"User_info_relay",.fresh⟩)
    (List.getElem_mem (n := 6) (by decide +kernel)) (List.getElem_mem (n := 0) (by decide +kernel))
    "CreateRelay" (by decide +kernel) (by decide +kernel) (p.trans (same.trans q.symm))

include valid in
/-- An accepted direct communication acknowledgement originated at a completing relay. -/
theorem relay {i σ} (recv : Execution.Fired T ex i R[26] σ) (clean : NoChannelLeak m ex)
    (hidden : QuietHome m ex (m.cls (fr σ "idHN"))) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[25] τ ∧
      (argumentList "Int" R[25].conclusions[0].args[0]).map (fun t => m.cls (t.inst τ)) =
      (argumentList "Int" R[26].premises[1].args[0]).map (fun t => m.cls (t.inst σ)) := by
  classical
  let input := R[26].premises[1].args[0]
  let xs := argumentList "Int" input
  let want := xs.map fun t => m.cls (t.inst σ)
  let law := cryptoLaws m "Int" (by decide) (exactArgs want)
  have dirty := dirtyAt law (columns m) (σ := σ) (p := R[26].premises[1]) (t := input)
    (by decide +kernel) (args := xs) (by decide +kernel) (decide_eq_true rfl)
  have held := (LocalKeySchedule.handEnd valid recv).2.2.2.2
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := trafficOrigin valid clean hidden held "Int" want rfl law recv R[26].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [(R[24],.application (argumentList "Int" R[24].conclusions[1].args[0])),
    (R[25],.application (argumentList "Int" R[25].conclusions[0].args[0]))] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have args := arguments_of_hit hit
    have names : m.cls (fr τ "UP_Se_Po") = m.cls (fr σ "User_info_relay") :=
      (AgreementEvents.parts m (Option.some.inj (col args 1))).1
    exact (differentPolicy valid made recv names).elim
  · exact ⟨j,τ,lt,made,arguments_of_hit hit⟩

end UP_5G_Prose_authentication_protocol.RelayCompletion
