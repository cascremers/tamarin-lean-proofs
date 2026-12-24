import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2Seaf
import TamarinDyLean.ProtocolProofs.PublicKeyFields
import TamarinDyLean.ProtocolProofs.SealedFlow

namespace «5G_n2_handover».Subscriber
open Tamarin.Semantics GroundExecution Exposure CausalPredecessor Seaf
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev supi := var "SUPI"
abbrev sk := var "sk_HN"
abbrev hn := var "HN_ID"
abbrev fresh (σ : GSubst FV PV) (s : String) := σ (var s)
abbrev msg (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev pk (m : M) : M := .app "pk" [m]
abbrev RevHN (ex : Exe) (m : M) :=
  ∃ x : M, x.Built T.sig ∧ ∃ t, ex.trace.actionOccursAt (row "Rev" [cls x,cls (tag "SK_HN" m)]) t

/-- Only UE creation introduces a subscriber into the UE and PDU-session registers. -/
private abbrev identities : List TermProjection := [⟨"UE",true,[.arg 0]⟩,⟨"PDU_Session",false,[.arg 2]⟩]
private abbrev sourceId := [(R[7],R[7].conclusions[0])]
theorem userOrigin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[43] σ) :
    ∃ j τ, Execution.Fired T ex j R[7] τ ∧ cls (τ supi) = cls (σ supi) := by
  obtain ⟨ep,mem,τ,j,_,issued,eq⟩ := StateProvenance.originIn identities sourceId (by decide +kernel) valid finish
    R[43].premises[2] (List.getElem_mem ..) (k := [cls (σ supi)]) rfl
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨j,τ,issued,(List.cons.inj (Option.some.inj (show some [cls (τ supi)] = some [cls (σ supi)] from eq))).1⟩

/-- The persistent public key and home-network records consumed by a SUCI
send come from the same home-network allocation. -/
theorem recipient {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (send : Execution.Fired T ex i R[33] σ) :
    (∃ j τ, Execution.Fired T ex j R[5] τ ∧ cls (τ sk) = cls (σ sk)) ∧
      cls (msg σ "pk_HN") = cls (pk (σ sk)) := by
  obtain ⟨ep,mem,τ,j,_,home,eq⟩ := send.origin valid R[33].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have privateEq : cls (τ sk) = cls (σ sk) := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
  refine ⟨⟨j,τ,home,privateEq⟩,?_⟩
  have homeId : cls (τ hn) = cls (σ hn) := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  obtain ⟨ep,mem,ρ,u,_,published,eqP⟩ := send.origin valid R[33].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[1])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have pkId : cls (ρ hn) = cls (σ hn) := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eqP)
  have joined := published.sameAllocation home valid clean (pkId.trans homeId.symm)
    (List.getElem_mem (n := 1) (by change 1 < 2; decide)) (List.getElem_mem (n := 1) (by change 1 < 2; decide))
  have field := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[1]?.bind fun f => f.args[1]?) joined
  have fromHome : cls (pk (ρ sk)) = cls (pk (τ sk)) := Option.some.inj field
  have stored : cls (pk (ρ sk)) = cls (msg σ "pk_HN") := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eqP)
  exact stored.symm.trans (fromHome.trans (Msg.cls_eq_iff.mpr (EqE.cong "pk" [] [] (Msg.cls_eq_iff.mp privateEq))))

private def homeCols : Columns :=
[("HSS",[0]),
  ("In",[0]),
  ("Intermediate_key",[3]),
  ("K",[0]),
  ("Ltk_sym",[0,2]),
  ("N2",[0,1]),
  ("NG_RAN",[0]),
  ("Out",[0]),
  ("PDU_Session",[0]),
  ("Sec",[0,3]),
  ("Session_key",[2]),
  ("SndS",[0,3]),
  ("St_1_CN",[3,5]),
  ("St_1_SRAN",[0,2,3]),
  ("St_1_UE",[1,10]),
  ("St_2_SRAN",[2]),
  ("St_2_UE",[0,1,10]),
  ("St_3_CN",[5]),
  ("St_3_UE",[0,1,10]),
  ("St_4_TRAN",[0]),
  ("St_4_UE",[0,1,10]),
  ("St_4a_UE",[1,10]),
  ("St_4b_UE",[0,1,10]),
  ("St_5_UE",[0,1,5]),
  ("UE",[0,1])]
private def homeExtra (r : Rule) (v : Var) :=
  Execution.otherAllocation R[5] sk r v || (r.name == R[10].name && v == sk)
private theorem homeChecked : rules.all (ProjectionFlow.check operation homeCols homeExtra) = true := by decide +kernel
private abbrev atoms (n : Nat) (m : FV) : Bits := fun _ => decide (m = n)
private theorem laws (n : Nat) : (ProjectionFlow.algebra operation (atoms n)).Respects E := Exposure.respects (by decide +kernel) n

theorem privateKeyUnavailable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {j τ} (issued : Execution.Fired T ex j R[5] τ) (quiet : ¬ RevHN ex (τ sk)) {i r σ}
    (step : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (persistent : Bool)
    (input : p.inst E σ = ⟨"K",persistent,[cls (τ sk)]⟩) : False := by
  classical
  obtain ⟨n,value⟩ := issued.sorted sk
  have safe := step.premise_invariant valid (ProjectionFlow.Safe (laws n) homeCols) (by
    intro u s ρ made member pre q hq
    apply ProjectionFlow.preserves (T := T) (laws n) homeCols made.sorted _ (List.all_eq_true.mp homeChecked s member) _ pre q hq
    intro v allowed
    rcases Bool.or_eq_true_iff.mp allowed with other | release
    · have sort := Execution.otherAllocation_fresh other
      obtain ⟨m,raw⟩ := (show ∃ m : Nat, ρ v = .fresh m from by have h := made.sorted v; rw [sort] at h; exact h)
      change (ProjectionFlow.algebra operation (atoms n)).eval (ρ v) = clear
      rw [raw]; funext z; apply decide_eq_false
      rintro rfl
      exact made.otherAllocation_ne issued valid clean (by rfl) (slot := 0) rfl member other (congrArg cls (raw.trans value.symm))
    · obtain ⟨nm,ev⟩ := Bool.and_eq_true_iff.mp release
      obtain rfl := beq_iff_eq.mp ev
      have found : s ∈ rules.filter (fun r => r.name == R[10].name) := List.mem_filter.mpr ⟨member,nm⟩
      change s ∈ [R[10]] at found
      obtain rfl := List.mem_singleton.mp found
      obtain ⟨m,raw⟩ := made.sorted sk
      change (ProjectionFlow.algebra operation (atoms n)).eval (ρ sk) = clear
      rw [raw]; funext z; apply decide_eq_false
      rintro rfl
      have event := (made.firingAt valid).action R[10].actions[0] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "Rev" [cls (ρ hn),cls (tag "SK_HN" (ρ sk))]) _ at event
      rw [raw.trans value.symm] at event
      exact quiet ⟨ρ hn,T.built_term (by intro h; contradiction) made.sorted (.var hn) rfl,_,event⟩) p mem
  rw [input] at safe
  have bit := congrFun (safe (cls (τ sk)) (List.mem_singleton_self _)) []
  rw [value] at bit
  change decide (n = n) = false at bit
  simp at bit

end «5G_n2_handover».Subscriber
