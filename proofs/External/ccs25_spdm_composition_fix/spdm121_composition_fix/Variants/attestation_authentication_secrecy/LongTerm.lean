import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Certificates
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Options
import TamarinDyLean.ProtocolProofs.PublicKeyFields
import TamarinDyLean.ProtocolProofs.SignatureExecution

namespace composition_spdm_fix.Credential
open Tamarin.Semantics GroundExecution Options Exposure
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev Q := MsgE FV PV E
abbrev ltk (oid k : Q) : GFact FV PV E := ⟨"LTK",true,[oid,k]⟩
variable {ex : Exe} {oid k : Q}
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true :=
  by decide +kernel

/-- The device and signing key must be recorded at the step that allocated
that key, even when two devices receive keys at the same step. -/
def Owner (ex : Exe) (oid k : Q) :=
  ∃ i, ∃ hi : i < ex.seq.length, ⟨"Fr",false,[k]⟩ ∈ ex.seq[i].1.premises ∧
    ltk oid k ∈ ex.seq[i].1.conclusions

theorem owner {i r σ} (fire : Execution.Fired T ex i r σ)
    (fr : ⟨"Fr",false,[k]⟩ ∈ (r.inst E σ).premises)
    (reg : ltk oid k ∈ (r.inst E σ).conclusions) : Owner ex oid k :=
  ⟨i,fire.within,fire.same ▸ fr,fire.same ▸ reg⟩

theorem ownerOfLTK (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (shape : p.inst E σ = ltk oid k) : Owner ex oid k := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := fire.origin valid p hp
  have name : p.name = "LTK" := congrArg Fact.name shape
  rw [name] at he
  change ep ∈ [(R[3],R[3].conclusions[1]),(R[3],R[3].conclusions[2]),(R[4],R[4].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  have key := congrArg (fun f : GFact FV PV E => f.args[1]?) (eq.trans shape)
  rcases he with rfl | rfl | rfl
  · apply owner prior
    · rw [← Option.some.inj key]
      exact List.getElem_mem (l := (R[3].inst E τ).premises) (n := 0) (by simp only [Rule.inst,List.length_map]; decide)
    · rw [← eq.trans shape]
      exact List.getElem_mem (l := (R[3].inst E τ).conclusions) (n := 1) (by simp only [Rule.inst,List.length_map]; decide)
  · apply owner prior
    · rw [← Option.some.inj key]
      exact List.getElem_mem (l := (R[3].inst E τ).premises) (n := 1) (by simp only [Rule.inst,List.length_map]; decide)
    · rw [← eq.trans shape]
      exact List.getElem_mem (l := (R[3].inst E τ).conclusions) (n := 2) (by simp only [Rule.inst,List.length_map]; decide)
  · apply owner prior
    · rw [← Option.some.inj key]
      exact List.getElem_mem (l := (R[4].inst E τ).premises) (n := 2) (by simp only [Rule.inst,List.length_map]; decide)
    · rw [← eq.trans shape]
      exact List.getElem_mem (l := (R[4].inst E τ).conclusions) (n := 0) (by simp only [Rule.inst,List.length_map]; decide)

theorem unique (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {other : Q} (first : Owner ex oid k) (second : Owner ex other k) : oid = other := by
  obtain ⟨i,hi,fr,a⟩ := first
  obtain ⟨j,hj,fr',b⟩ := second
  obtain rfl := ex.fresh_consumers_unique valid (fun rr hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) k hi hj fr fr'
  obtain ⟨r,hr,σ,sort,eq⟩ := followsSteps_instance valid.2.1 hi
  rw [eq] at a b
  obtain ⟨p,hp,e⟩ := List.mem_map.mp a
  have ep : (r,p) ∈ T.producers "LTK" := List.mem_flatMap.mpr
    ⟨r,hr,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr (congrArg Fact.name e)⟩,rfl⟩⟩
  have alternatives : r = R[3] ∨ r = R[4] := by
    change (r,p) ∈ [(R[3],R[3].conclusions[1]),(R[3],R[3].conclusions[2]),(R[4],R[4].conclusions[0])] at ep
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ep
    exact ep.elim (fun h => Or.inl h.1) (fun h => Or.imp And.left And.left h)
  have a : ltk oid k ∈ (r.inst E σ).conclusions := e ▸ List.mem_map_of_mem hp
  rcases alternatives with rfl | rfl
  · have fire : Execution.Fired T ex i R[3] σ := ⟨sort,hi,eq⟩
    have ne := (fire.firingAt valid).distinctFreshPremises clean
      (x := cls (σ ⟨"ltk1",.fresh⟩)) (y := cls (σ ⟨"ltk2",.fresh⟩))
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
    have casesOf (x : Q) (h : ltk x k ∈ (R[3].inst E σ).conclusions) :
        (x = cls (σ ⟨"oid1",.fresh⟩) ∧ k = cls (σ ⟨"ltk1",.fresh⟩)) ∨
        (x = cls (σ ⟨"oid2",.fresh⟩) ∧ k = cls (σ ⟨"ltk2",.fresh⟩)) := by
      change ltk x k ∈ [_,ltk (cls (σ ⟨"oid1",.fresh⟩)) (cls (σ ⟨"ltk1",.fresh⟩)),
        ltk (cls (σ ⟨"oid2",.fresh⟩)) (cls (σ ⟨"ltk2",.fresh⟩)),_,_] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with bad | ok | ok | bad | bad
      · exact absurd (congrArg Fact.name bad) (by decide : "LTK" ≠ "SharedPK")
      · left; simpa only [ltk,Fact.mk.injEq,List.cons.injEq,and_true,true_and] using ok
      · right; simpa only [ltk,Fact.mk.injEq,List.cons.injEq,and_true,true_and] using ok
      · exact absurd (congrArg Fact.name bad) (by decide : "LTK" ≠ "Out")
      · exact absurd (congrArg Fact.name bad) (by decide : "LTK" ≠ "Out")
    rcases casesOf _ a with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rcases casesOf _ b with ⟨rfl,g⟩ | ⟨rfl,g⟩
    · rfl
    · exact (ne (h.symm.trans g)).elim
    · exact (ne (g.symm.trans h)).elim
    · rfl
  · have fixed (x : Q) (h : ltk x k ∈ (R[4].inst E σ).conclusions) : x = cls (σ ⟨"oid",.fresh⟩) := by
      change ltk x k ∈ [ltk (cls (σ ⟨"oid",.fresh⟩)) (cls (σ ⟨"ltk",.fresh⟩)),_,_,_] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with ok | bad | bad | bad
      · exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) ok)
      · exact absurd (congrArg Fact.name bad) (by decide : "LTK" ≠ "PK")
      · exact absurd (congrArg Fact.name bad) (by decide : "LTK" ≠ "Cert")
      · exact absurd (congrArg Fact.name bad) (by decide : "LTK" ≠ "Out")
    exact (fixed _ a).trans (fixed _ b).symm

def Protected (tr : Trace FV PV E) (k : Q) :=
  ∀ {t σ}, FiringAt T tr t rules[78] σ → cls (σ ⟨"x2",.msg⟩) ≠ k

private def cols : Columns := RootProtection.columns.filter (fun c => c.1 != "LTK")

private theorem protect {tr : Trace FV PV E} {t : Rat} {f : GFact FV PV E} {n : Nat}
    (seen : tr.actionOccursAt f t) (index : Nat)
    (allowed : rules.all (checked cols f.name) = true)
    (alloc : rules.all (·.freshArgument f.name index) = true)
    (field : f.args[index]? = some (cls (.fresh n))) : Protected tr (cls (.fresh n)) := by
  intro u σ fire eq
  have ok := respects (E := E) (by decide +kernel) n
  have safe := safePremiseUsing ok cols (independent f.name) allowed
    (fun fire _ _ h => independent_clear fire clean alloc field seen h)
    fire rules[78].premises[1] (List.getElem_mem ..)
  have no := safe (cls (σ ⟨"x2",.msg⟩)) (List.mem_singleton_self _)
  rw [eq] at no
  have bit := congrFun no []
  change decide (n = n) = false at bit
  simp at bit

theorem honestKey (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {pk : Q} {t} (seen : ex.trace.actionOccursAt (row "Honest" [oid,k,pk]) t) :
    Owner ex oid k ∧ Protected ex.trace k ∧ pk = MsgE.applySym "pk" [k] := by
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[4],R[4].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := congrArg (fun f : GFact FV PV E => f.args) eq
  change [cls (σ ⟨"oid",.fresh⟩),cls (σ ⟨"ltk",.fresh⟩),cls (.app "pk" [σ ⟨"ltk",.fresh⟩])] =
    [oid,k,pk] at data
  simp only [List.cons.injEq,and_true] at data
  obtain ⟨rfl,rfl,rfl⟩ := data
  refine ⟨owner fire ?_ ?_,?_,Msg.cls_app ..⟩
  · exact List.getElem_mem (l := (R[4].inst E σ).premises) (n := 2) (by simp only [Rule.inst,List.length_map]; decide)
  · exact List.getElem_mem (l := (R[4].inst E σ).conclusions) (n := 0) (by simp only [Rule.inst,List.length_map]; decide)
  · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk",.fresh⟩
    rw [value] at seen ⊢
    intro t ρ applied
    exact protect seen 1 (by change rules.all (checked cols "Honest") = true; decide +kernel)
      (by change rules.all (·.freshArgument "Honest" 1) = true; decide +kernel) rfl applied

theorem sharedKey (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {peer pkI pk : Q} (shape : p.inst E σ = ⟨"SharedPK",true,[peer,oid,pkI,pk]⟩) :
    ∃ secret : Message, secret.Built T.sig ∧ Owner ex oid (cls secret) ∧
      Protected ex.trace (cls secret) ∧ pk = cls (.app "pk" [secret]) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := fire.origin valid p mem
  have name : p.name = "SharedPK" := congrArg Fact.name shape
  rw [name] at he
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := congrArg (fun f : GFact FV PV E => f.args) (eq.trans shape)
  change [cls (τ ⟨"oid1",.fresh⟩),cls (τ ⟨"oid2",.fresh⟩),cls (.app "pk" [τ ⟨"ltk1",.fresh⟩]),
    cls (.app "pk" [τ ⟨"ltk2",.fresh⟩])] = [peer,oid,pkI,pk] at data
  simp only [List.cons.injEq,and_true] at data
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data
  obtain ⟨n,value⟩ := prior.sorted ⟨"ltk2",.fresh⟩
  refine ⟨τ ⟨"ltk2",.fresh⟩, value ▸ (Value.fresh n).built,owner prior ?_ ?_,?_,rfl⟩
  · exact List.getElem_mem (l := (R[3].inst E τ).premises) (n := 1) (by simp only [Rule.inst,List.length_map]; decide)
  · exact List.getElem_mem (l := (R[3].inst E τ).conclusions) (n := 2) (by simp only [Rule.inst,List.length_map]; decide)
  · have seen := (prior.firingAt valid).action R[3].actions[3] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "SecretLtk" [cls (τ ⟨"ltk2",.fresh⟩)]) _ at seen
    rw [value] at seen ⊢
    intro t ρ applied
    exact protect seen 0 (by change rules.all (checked cols "SecretLtk") = true; decide +kernel)
      (by change rules.all (·.freshArgument "SecretLtk" 0) = true; decide +kernel) rfl applied


theorem sharedInitiator (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {peer device pkI pkR : Q} (shape : p.inst E σ = ⟨"SharedPK",true,[peer,device,pkI,pkR]⟩) :
    ∃ secret : Message, Protected ex.trace (cls secret) ∧ pkI = cls (.app "pk" [secret]) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := fire.origin valid p mem
  have name : p.name = "SharedPK" := congrArg Fact.name shape
  rw [name] at he
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have pkEq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) (eq.trans shape))
  refine ⟨τ ⟨"ltk1",.fresh⟩,?_,pkEq.symm⟩
  have seen := (prior.firingAt valid).action R[3].actions[2] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "SecretLtk" [cls (τ ⟨"ltk1",.fresh⟩)]) _ at seen
  obtain ⟨n,value⟩ := prior.sorted ⟨"ltk1",.fresh⟩
  rw [value] at seen ⊢
  intro t ρ applied
  exact protect seen 0 (by change rules.all (checked cols "SecretLtk") = true; decide +kernel)
    (by change rules.all (·.freshArgument "SecretLtk" 0) = true; decide +kernel) rfl applied

end composition_spdm_fix.Credential
