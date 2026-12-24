import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.FiringOrigin
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace Visa_PinPlasticAppleSamsung.DeviceOrigin
open Tamarin.Semantics GroundExecution
abbrev T := Visa_PinPlasticAppleSamsung.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev lit (s : String) : Message := .pub s.toUTF8
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
variable {tr : Trace FV PV E}

def Issued (tr : Trace FV PV E) (device : Q) : Prop :=
  ∃ t σ, FiringAt T tr t R[5] σ ∧ cls (σ ⟨"DeviceType",.msg⟩) = device

abbrev OneDevice (tr : Trace FV PV E) :=
  ∀ i j, tr.actionOccursAt (row "ExecOnce" [cls (lit "Create_Visa_Phone_notAuthenticatedAIP")]) i →
    tr.actionOccursAt (row "ExecOnce" [cls (lit "Create_Visa_Phone_notAuthenticatedAIP")]) j → i = j

theorem issued {r σ t d} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "PaymentDevice")
    (kind : (p.inst E σ).args[0]? = some d) : Issued tr d := by
  obtain ⟨ep,he,τ,u,_,reg,same⟩ := fire.origin p mem
  rw [name] at he
  change ep ∈ [(R[5],R[5].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨u,τ,reg,Option.some.inj ((congrArg (fun f : GFact FV PV E => f.args[0]?) same).trans kind)⟩

theorem sameDevice (valid : IsTrace T.sig T.protocolAndDeductionRules tr) (one : OneDevice tr)
    {d d' : Q} (first : Issued tr d) (second : Issued tr d') : d = d' := by
  obtain ⟨i,σ,f,rfl⟩ := first
  obtain ⟨j,τ,g,rfl⟩ := second
  obtain rfl := one i j (f.action R[5].actions[2] (List.getElem_mem ..)) (g.action R[5].actions[2] (List.getElem_mem ..))
  have eq := Theory.sameTimeAction valid "DeviceCreated" (by decide +kernel) rfl rfl
    (f.action R[5].actions[1] (List.getElem_mem ..)) (g.action R[5].actions[1] (List.getElem_mem ..))
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)

theorem handled {d magic t} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (seen : tr.actionOccursAt (row "MagicBytesHandled" [d,magic]) t) : Issued tr d := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[11],R[11].actions[0]), (R[12],R[12].actions[0]), (R[13],R[13].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact issued fire R[11].premises[2] (List.getElem_mem ..) rfl (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  · exact issued fire R[12].premises[1] (List.getElem_mem ..) rfl (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  · exact issued fire R[13].premises[1] (List.getElem_mem ..) rfl (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)

theorem tapAndPin {ac track t} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (seen : tr.actionOccursAt (row "Plastic_Card_EMV_mode" [ac,track]) t) : Issued tr (cls (lit "TapnPinPlastic")) := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[20],R[20].actions[0]), (R[23],R[23].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact issued fire R[20].premises[2] (List.getElem_mem ..) rfl rfl
  · exact issued fire R[23].premises[2] (List.getElem_mem ..) rfl rfl

theorem terminalMagic {term magic t} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (seen : tr.actionOccursAt (row "TerminalSendsWUPA" [term,magic]) t) : magic ≠ cls (lit "ignoredMagic") := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[9],R[9].actions[0]), (R[10],R[10].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · intro hm
    have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
    exact distinctFreeMessages (lit "someMagic") (lit "ignoredMagic") (by decide) (by decide) (by decide) (same.trans hm)
  · intro hm
    have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
    exact distinctFreeMessages (lit "noMagic") (lit "ignoredMagic") (by decide) (by decide) (by decide) (same.trans hm)

/-- The non-ignored fDDA flag is introduced only by an Apple device. -/
theorem recordedMagic {ac track amount magic t} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (seen : tr.actionOccursAt (row "Card_fDDA_mode" [ac,track,amount,magic]) t)
    (nonignored : magic ≠ cls (lit "ignoredMagic")) : Issued tr (cls (lit "Apple")) := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[18],R[18].actions[0]), (R[19],R[19].actions[0]), (R[21],R[21].actions[2]), (R[22],R[22].actions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact issued fire R[18].premises[3] (List.getElem_mem ..) rfl rfl
  · have hm := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    obtain ⟨ep,he,τ,u,_,started,fields⟩ := fire.origin R[19].premises[4] (List.getElem_mem ..)
    change ep ∈ [(R[11],R[11].conclusions[0]),(R[12],R[12].conclusions[0]),(R[13],R[13].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact issued started R[11].premises[2] (List.getElem_mem ..) rfl rfl
    all_goals
      have tag := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) fields)
      exact (nonignored (tag.trans hm).symm).elim
  all_goals
    exact (nonignored (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)).symm).elim

end Visa_PinPlasticAppleSamsung.DeviceOrigin
