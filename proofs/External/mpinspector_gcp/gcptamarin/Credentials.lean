import External.mpinspector_gcp.gcptamarin.ReplaySetup
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.ExposureFlow
import TamarinDyLean.ProtocolProofs.ChannelOrigin
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.DistinctAllocations
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace GCPIOT.Credentials
open Tamarin.Semantics Exposure
abbrev T := GCPIOT.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev M := Msg FV PV
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev row (n : String) (xs : List Q) : GFact FV PV E := ⟨n,false,xs⟩
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev secret (σ : GSubst FV PV) := σ ⟨"skDev",.fresh⟩
abbrev device (σ : GSubst FV PV) := σ ⟨"deviceId",.fresh⟩
abbrev format (σ : GSubst FV PV) := σ ⟨"keyFmt",.fresh⟩
abbrev src (σ : GSubst FV PV) := row "Src_NotKey" [cls (secret σ),cls (device σ),cls (format σ)]
private abbrev client (σ : GSubst FV PV) := pair (σ ⟨"projectId",.pub⟩) (pair (σ ⟨"region",.pub⟩) (pair (σ ⟨"registryId",.pub⟩) (device σ)))
private abbrev creds (σ : GSubst FV PV) := pair (format σ) (pair (secret σ) (.app "pk" [secret σ]))

theorem tags : TagSignature FV PV E :=
  ⟨by decide +kernel,by decide +kernel,by
    intro x y same
    have ok : TamarinDyLean.SigOK T.sig :=
      .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
    exact String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok rfl rfl rfl same))⟩

private theorem matching {ρ σ : GSubst FV PV} (cid : cls (client ρ) = cls (client σ))
    (cred : cls (creds ρ) = cls (creds σ)) : src ρ = src σ := by
  have split {a b c d : M} (h : cls (pair a b) = cls (pair c d)) := pairClassParts tags.fstEq tags.sndEq h
  have idEq := (split (split (split cid).2).2).2
  have skEq := (split (split cred).2).1
  have fmtEq := (split cred).1
  simp only [src,idEq,skEq,fmtEq]

variable {tr : Trace FV PV E}

theorem revealRegistration {σ t} (fire : FiringAt T tr t R[0] σ) : ∃ t₀, tr.actionOccursAt (src σ) t₀ := by
  obtain ⟨ep,he,ρ,u,_,before,eq⟩ := fire.origin R[0].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same := matching (ρ := ρ) (σ := σ)
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq))
  exact ⟨u,same ▸ before.action R[3].actions[1] (List.getElem_mem ..)⟩

theorem negotiationRegistration {σ t} (fire : FiringAt T tr t R[5] σ) : ∃ t₀, tr.actionOccursAt (src σ) t₀ := by
  obtain ⟨ep,he,ρ,u,_,before,eq⟩ := fire.origin R[5].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same := matching (ρ := ρ) (σ := σ)
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq))
  exact ⟨u,same ▸ before.action R[3].actions[1] (List.getElem_mem ..)⟩

theorem connectRegistration {σ t} (fire : FiringAt T tr t R[6] σ) : ∃ t₀, tr.actionOccursAt (src σ) t₀ := by
  obtain ⟨ep,he,ρ,u,_,before,eq⟩ := fire.origin R[6].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have same := matching (ρ := ρ) (σ := σ)
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq))
  obtain ⟨v,start⟩ := negotiationRegistration before
  exact ⟨v,same ▸ start⟩

theorem ackRegistration {σ t} (fire : FiringAt T tr t R[8] σ) : ∃ t₀, tr.actionOccursAt (src σ) t₀ := by
  obtain ⟨ep,he,ρ,u,_,before,eq⟩ := fire.origin R[8].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[6],R[6].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have same := matching (ρ := ρ) (σ := σ)
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
    (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq))
  obtain ⟨v,start⟩ := connectRegistration before
  exact ⟨v,same ▸ start⟩
private theorem modelOK (tag : Nat) : (model tag).Respects E := by
  intro e he σ
  have supported : ∀ a ∈ E, a ∈ equations ++ [T.sig.rules[5],T.sig.rules[6],T.sig.rules[7]] := by decide +kernel
  rcases List.mem_append.mp (supported _ he) with std | ext
  · exact respects (fun _ h => h) tag _ std σ
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ext
    rcases ext with rfl | rfl | rfl <;> rfl
private def cols : Columns := [("Factory_Provision",[0, 1]), ("In",[0]), ("K",[0]), ("Out",[0]), ("Server",[0]), ("St_KeyNegotiated",[0, 1, 2]), ("St_dev_0_Init",[0, 2]), ("St_dev_1_0_WaitConnack",[0, 2, 3]), ("St_dev_1_Connected",[0, 2, 3]), ("St_dev_2_0_WaitSuback",[0, 2, 3, 4]), ("St_dev_2_1_WaitUnsuback",[0, 2, 3, 4]), ("St_dev_2_Subscribed",[0, 2, 3, 4]), ("St_dev_3_0_WaitPuback",[0, 2, 3, 4]), ("St_dev_prev_1_KeyNegotiated",[0, 2, 3]), ("St_serv_0_Init",[0, 1, 2]), ("St_serv_1_Connected",[0, 1, 2, 3]), ("St_serv_2_Subcribed",[0, 1, 2, 3, 4]), ("St_serv_prev_1_KeyNegotiated",[0, 1, 2, 3]), ("St_sev_prev_0_Init",[0])]
private def extra (r : Rule) (v : Var) := independent "Src_NotKey" r v ||
  (r.name == R[0].name && v == ⟨"skDev",.fresh⟩) ||
  (r.name == R[3].name && v == ⟨"deviceId",.fresh⟩) ||
  (r.name == R[6].name && v == ⟨"keyFmt",.fresh⟩)

private theorem extraClear (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {tag : Nat} {dev fmt : Q} {t₀ : Rat}
    (start : tr.actionOccursAt (row "Src_NotKey" [cls (.fresh tag),dev,fmt]) t₀)
    (noReveal : ∀ u σ, FiringAt T tr u R[0] σ → cls (device σ) = dev → cls (secret σ) ≠ cls (.fresh tag))
    : ∀ {u r σ}, FiringAt T tr u r σ → r ∈ rules → ∀ v, extra r v = true → env tag σ v = clear := by
  intro u r σ fire member v h
  simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ((ind | ⟨rule,rfl⟩) | ⟨rule,rfl⟩) | ⟨rule,rfl⟩
  · exact independent_clear fire (by decide +kernel) (f := row "Src_NotKey" [cls (.fresh tag),dev,fmt]) (k := 0)
      (by change rules.all (·.freshArgument "Src_NotKey" 0) = true; decide +kernel) rfl start ind
  · have mem : r ∈ rules.filter (·.name == R[0].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr rule⟩
    change r ∈ [R[0]] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply clear_of_separate_fresh fire ⟨"skDev",.fresh⟩ rfl tag
    intro same
    obtain ⟨v,here⟩ := revealRegistration fire
    have timeEq := Theory.fresh_action_time (f := src σ) (g := row "Src_NotKey" [cls (.fresh tag),dev,fmt]) valid (by decide +kernel) 0 0
      (by change rules.all (·.freshArgument "Src_NotKey" 0) = true; decide +kernel)
      (by change rules.all (·.freshArgument "Src_NotKey" 0) = true; decide +kernel) (congrArg some same) rfl here start
    have allEq := Theory.sameTimeAction valid "Src_NotKey" (by decide +kernel) rfl rfl (timeEq ▸ here) start
    exact noReveal u σ fire (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) allEq)) same
  · have mem : r ∈ rules.filter (·.name == R[3].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr rule⟩
    change r ∈ [R[3]] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply clear_of_separate_fresh fire ⟨"deviceId",.fresh⟩ rfl tag
    intro same
    have here : tr.actionOccursAt (src σ) u := fire.action R[3].actions[1] (List.getElem_mem ..)
    exact Theory.distinct_allocations (f := src σ) (h := row "Src_NotKey" [cls (.fresh tag),dev,fmt]) valid (by decide +kernel) "Src_NotKey" "Src_NotKey" 1 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (congrArg some same) rfl here start
  · have mem : r ∈ rules.filter (·.name == R[6].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr rule⟩
    change r ∈ [R[6]] at mem
    obtain rfl := List.mem_singleton.mp mem
    apply clear_of_separate_fresh fire ⟨"keyFmt",.fresh⟩ rfl tag
    intro same
    obtain ⟨v,here⟩ := connectRegistration fire
    exact Theory.distinct_allocations (f := src σ) (h := row "Src_NotKey" [cls (.fresh tag),dev,fmt]) valid (by decide +kernel) "Src_NotKey" "Src_NotKey" 2 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (congrArg some same) rfl here start

theorem safe (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {tag : Nat} {dev fmt : Q} {t₀ : Rat}
    (start : tr.actionOccursAt (row "Src_NotKey" [cls (.fresh tag),dev,fmt]) t₀)
    (noReveal : ∀ u σ, FiringAt T tr u R[0] σ → cls (device σ) = dev → cls (secret σ) ≠ cls (.fresh tag))
    {j} : ¬ tr.actionOccursAt (row "K" [cls (.fresh tag)]) j :=
  notKnownUsing (modelOK tag) cols valid extra (by decide +kernel) (extraClear valid start noReveal) (by decide)

theorem protectedPremise (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {tag : Nat} {dev fmt : Q} {t₀ : Rat}
    (start : tr.actionOccursAt (row "Src_NotKey" [cls (.fresh tag),dev,fmt]) t₀)
    (noReveal : ∀ u σ, FiringAt T tr u R[0] σ → cls (device σ) = dev → cls (secret σ) ≠ cls (.fresh tag))
    {u r σ} (fire : FiringAt T tr u r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (name : p.name = "K") {x : Q} (field : (p.inst E σ).args[0]? = some x) :
    x ≠ cls (.fresh tag) := by
  intro eq
  have inv := safePremiseUsing (modelOK tag) cols extra (by decide +kernel)
    (extraClear valid start noReveal) fire p hp
  have selected : x ∈ select cols (p.inst E σ) := by
    apply List.mem_filterMap.mpr
    refine ⟨0,?_,field⟩
    change 0 ∈ (cols.lookup p.name).getD []
    rw [name]
    decide
  have key := inv x selected
  rw [eq] at key
  have bit := congrFun key []
  change decide (tag = tag) = false at bit
  simp at bit

end GCPIOT.Credentials
