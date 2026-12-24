import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Certificates
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.PublicKeyFields

namespace initphase_device_attestation.PeerCredentials
open Tamarin.Semantics GroundExecution Certificates
open RootProtection (T E cls)
abbrev row (s : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨s,false,xs⟩
variable {tr : Trace FV PV E}

theorem honestKey (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {oid secret pk i}
    (seen : tr.actionOccursAt (row "Honest" [oid,secret,pk]) i) :
    ∃ n, secret = cls (.fresh n) ∧ pk = cls (.app "pk" [.fresh n]) := by
  obtain ⟨ep,hm,σ,fire,eq⟩ := T.firing_of_action valid seen
  change ep ∈ [(R[3],R[3].actions[4]),(R[3],R[3].actions[5]),(R[4],R[4].actions[1])] at hm
  have data := congrArg (fun f : GFact FV PV E => f.args) eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk1",.fresh⟩
    change [cls (σ ⟨"oid1",.fresh⟩),cls (σ ⟨"ltk1",.fresh⟩),cls (.app "pk" [σ ⟨"ltk1",.fresh⟩])] = [oid,secret,pk] at data
    simp only [List.cons.injEq,and_true,value] at data
    exact ⟨n,data.2.1.symm,data.2.2.symm⟩
  · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk2",.fresh⟩
    change [cls (σ ⟨"oid2",.fresh⟩),cls (σ ⟨"ltk2",.fresh⟩),cls (.app "pk" [σ ⟨"ltk2",.fresh⟩])] = [oid,secret,pk] at data
    simp only [List.cons.injEq,and_true,value] at data
    exact ⟨n,data.2.1.symm,data.2.2.symm⟩
  · obtain ⟨n,value⟩ := fire.sorted ⟨"ltk",.fresh⟩
    change [cls (σ ⟨"oid",.fresh⟩),cls (σ ⟨"ltk",.fresh⟩),cls (.app "pk" [σ ⟨"ltk",.fresh⟩])] = [oid,secret,pk] at data
    simp only [List.cons.injEq,and_true,value] at data
    exact ⟨n,data.2.1.symm,data.2.2.symm⟩

private theorem singleOwner (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {owner device key pk pk' i j}
    (here : tr.actionOccursAt (row "Honest" [device,key,pk']) j)
    (honest : tr.actionOccursAt (row "Honest" [owner,key,pk]) i) : device = owner := by
  have clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
  have fresh : rules.all (·.freshArgument "Honest" 1) = true := by decide +kernel
  obtain rfl : j = i := Theory.fresh_action_time valid clean 1 1 fresh fresh (x := key) rfl rfl here honest
  obtain ⟨ep,hm,σ,fire,eq⟩ := T.firing_of_action valid here
  change ep ∈ [(R[3],R[3].actions[4]),(R[3],R[3].actions[5]),(R[4],R[4].actions[1])] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have shared (step : FiringAt T tr j R[3] σ) : device = owner := by
    have ne := step.distinctFreshPremises clean (x := cls (σ ⟨"ltk1",.fresh⟩)) (y := cls (σ ⟨"ltk2",.fresh⟩))
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
    have identify {o p} (seen : tr.actionOccursAt (row "Honest" [o,key,p]) j) :
        (o = cls (σ ⟨"oid1",.fresh⟩) ∧ key = cls (σ ⟨"ltk1",.fresh⟩)) ∨
        (o = cls (σ ⟨"oid2",.fresh⟩) ∧ key = cls (σ ⟨"ltk2",.fresh⟩)) := by
      obtain ⟨a,ha,same⟩ := List.mem_map.mp (step.actionsAt seen)
      have named : a.name = "Honest" := congrArg Fact.name same
      have mem : a ∈ R[3].actions.filter (·.name == "Honest") :=
        List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr named⟩
      change a ∈ [R[3].actions[4],R[3].actions[5]] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl ⟨Option.some.inj (congrArg (fun f => f.args[0]?) same.symm),
          Option.some.inj (congrArg (fun f => f.args[1]?) same.symm)⟩
      · exact .inr ⟨Option.some.inj (congrArg (fun f => f.args[0]?) same.symm),
          Option.some.inj (congrArg (fun f => f.args[1]?) same.symm)⟩
    rcases identify here with ⟨a,x⟩ | ⟨a,x⟩ <;> rcases identify honest with ⟨b,y⟩ | ⟨b,y⟩
    · exact a.trans b.symm
    · exact (ne (x.symm.trans y)).elim
    · exact (ne (y.symm.trans x)).elim
    · exact a.trans b.symm
  rcases hm with h | h | h
  · subst ep; exact shared fire
  · subst ep; exact shared fire
  · subst ep
    have same := fire.identify_action "Honest" rfl R[4].actions[1] rfl honest
    exact Option.some.inj (congrArg (fun f => f.args[0]?) (eq.symm.trans same))

theorem certificateOwner (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t r σ i owner pk n} (honest : tr.actionOccursAt (row "Honest" [owner,cls (.fresh n),pk]) i)
    (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Cert")
    {device : MsgE FV PV E} {cert} (args : (p.inst E σ).args = [device,cls (.app "pk" [.fresh n]),cert]) :
    device = owner := by
  obtain ⟨ep,hm,τ,j,_,prior,eq⟩ := fire.origin p mem
  rw [name] at hm
  change ep ∈ [(R[4],R[4].conclusions[2])] at hm
  obtain rfl := List.mem_singleton.mp hm
  have data := (congrArg (fun f : GFact FV PV E => f.args) eq).trans args
  have who := Option.some.inj (congrArg (fun xs => xs[0]?) data)
  have publicEq := Option.some.inj (congrArg (fun xs => xs[1]?) data)
  have key := SignatureOccurrence.publicKey_injective (E := E) (by decide +kernel) publicEq
  change cls (τ ⟨"ltk",.fresh⟩) = cls (.fresh n) at key
  change cls (τ ⟨"oid",.fresh⟩) = device at who
  have here := prior.action R[4].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Honest" [cls (τ ⟨"oid",.fresh⟩),cls (τ ⟨"ltk",.fresh⟩),_]) j at here
  rw [key,who] at here
  exact singleOwner valid here honest

theorem ltkOwner (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t r σ i owner pk n} (honest : tr.actionOccursAt (row "Honest" [owner,cls (.fresh n),pk]) i)
    (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "LTK")
    {device : MsgE FV PV E} (args : (p.inst E σ).args = [device,cls (.fresh n)]) :
    device = owner := by
  obtain ⟨ep,hm,τ,j,_,prior,eq⟩ := fire.origin p mem
  rw [name] at hm
  change ep ∈ [(R[3],R[3].conclusions[1]),(R[3],R[3].conclusions[2]),(R[4],R[4].conclusions[0])] at hm
  have data := (congrArg Fact.args eq).trans args
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · have here := prior.action R[3].actions[4] (List.getElem_mem ..)
    change [cls (τ ⟨"oid1",.fresh⟩),cls (τ ⟨"ltk1",.fresh⟩)] = [device,cls (.fresh n)] at data
    simp only [List.cons.injEq,and_true] at data
    change tr.actionOccursAt (row "Honest" [cls (τ ⟨"oid1",.fresh⟩),cls (τ ⟨"ltk1",.fresh⟩),_]) j at here
    rw [data.1,data.2] at here
    exact singleOwner valid here honest
  · have here := prior.action R[3].actions[5] (List.getElem_mem ..)
    change [cls (τ ⟨"oid2",.fresh⟩),cls (τ ⟨"ltk2",.fresh⟩)] = [device,cls (.fresh n)] at data
    simp only [List.cons.injEq,and_true] at data
    change tr.actionOccursAt (row "Honest" [cls (τ ⟨"oid2",.fresh⟩),cls (τ ⟨"ltk2",.fresh⟩),_]) j at here
    rw [data.1,data.2] at here
    exact singleOwner valid here honest
  · have here := prior.action R[4].actions[1] (List.getElem_mem ..)
    change [cls (τ ⟨"oid",.fresh⟩),cls (τ ⟨"ltk",.fresh⟩)] = [device,cls (.fresh n)] at data
    simp only [List.cons.injEq,and_true] at data
    change tr.actionOccursAt (row "Honest" [cls (τ ⟨"oid",.fresh⟩),cls (τ ⟨"ltk",.fresh⟩),_]) j at here
    rw [data.1,data.2] at here
    exact singleOwner valid here honest

open Exposure
def columns : Columns := [("Cert",[0, 1, 2]), ("Device",[0, 1, 2, 3]), ("In",[0]), ("K",[0]), ("LTK",[0]), ("Measurement",[0, 1]), ("Out",[0]), ("PK",[0, 1]), ("PSK",[0, 1, 2]), ("RootCert",[0]), ("SharedPK",[0, 1, 2, 3]), ("StateInit",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("StateResp",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("TrustAnchor",[0])]
theorem excluded {t σ n i oid pk} (honest : tr.actionOccursAt (row "Honest" [oid,cls (.fresh n),pk]) i)
    (fire : FiringAt T tr t rules[36] σ) : cls (σ ⟨"x2",.msg⟩) ≠ cls (.fresh n) := by
  intro eq
  have ok := Exposure.respects (E := E) (by decide +kernel) n
  have safe := safePremiseUsing ok columns (independent "Honest")
    (by change rules.all (checked columns "Honest") = true; decide +kernel)
    (fun fire _ _ h => independent_clear fire (by decide +kernel)
      (by change rules.all (·.freshArgument "Honest" 1) = true; decide +kernel)
      (k := 1) rfl honest h) fire rules[36].premises[1] (List.getElem_mem ..)
  have no := safe (cls (σ ⟨"x2",.msg⟩)) (List.mem_singleton_self _)
  rw [eq] at no
  have bit := congrFun no []
  change decide (n = n) = false at bit
  simp at bit

end initphase_device_attestation.PeerCredentials
