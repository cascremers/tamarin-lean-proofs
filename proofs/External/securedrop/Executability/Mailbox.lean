import External.securedrop.Executability.MessageProtection
import TamarinDyLean.ProtocolProofs.ConditionalProjection

namespace SecureDrop.Mailbox
open Tamarin.Semantics GroundExecution Exposure CipherFields MessageProtection
open SourceKeys (col)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private def channel (s : String) := ["Server","Client","Server_In","Client_In","Server_Out","Client_Out"].contains s
private def guarded (s : String) := channel s || s == "Submission" || s == "Challenged"

private def route (r : Rule) (q p : Fact TheoryTerm) :=
  if p.name = "Submission" then q.name == "Challenged" || r.name == "SubmissionAccess"
  else if p.name = "Challenged" then r.name == "ServerChallengeSuccess"
  else if channel p.name then
    (channel q.name && p.args.take 2 == q.args.take 2) ||
      r.name == "ServerToAdversaryClient" || r.name == "ServerAdversaryFromClient"
  else true

private abbrev messageVar : Var := ⟨"msg",.fresh⟩
private def extra (h : Kind) (r : Rule) (q : Fact TheoryTerm) (v : Var) :=
  Execution.otherByActions h.rule messageVar r v ||
    ((r.name == R[29].name || r.name == R[36].name) && q.name == "Submission" && v == messageVar)

private theorem checked (h : Kind) : rules.all (ConditionalProjection.check PrivateKeys.ops columns route (extra h)) = true := by
  cases h <;> decide +kernel

abbrev Known (ex : PrivateKeys.Exe) (s : C) := ∃ t, ex.trace.actionOccursAt (row "K" [s]) t

private def Exempt (ex : PrivateKeys.Exe) (nr id : C) (f : GFact FV PV E) : Prop :=
  if f.name = "Submission" then f.args[0]? = some nr ∧ f.args[1]? = some id
  else if f.name = "Challenged" then f.args[0]? = some nr ∧ f.args[2]? = some id
  else channel f.name = true ∧ f.args[1]? = some nr ∧ ∃ s, f.args[0]? = some s ∧ ¬ Known ex s

private def edges := rules.flatMap fun r => r.conclusions.flatMap fun q =>
  (r.premises.filter fun p => guarded p.name && ConditionalProjection.linked PrivateKeys.ops columns route r q p).map (r,q,·)

private def issueSites := rules.flatMap fun r => (r.conclusions.filter fun q =>
    (r.name == R[29].name || r.name == R[36].name) && q.name == "Submission" &&
    (ConditionalProjection.needs PrivateKeys.ops columns q).contains messageVar).map (r,·)



private theorem sameRecord {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k h : Kind) {u j ρ τ} (fire : Execution.Fired T ex u k.rule ρ) (issue : Execution.Fired T ex j h.rule τ)
    (eq : cls (fr ρ "msg") = cls (fr τ "msg")) : cls (pub ρ "NR") = cls (pub τ "NR") ∧ cls (fr ρ "id") = cls (fr τ "id") := by
  have allocated (s : Kind) : s.rule.premises[s.slot]? = some (Execution.freshSlot messageVar) := by cases s <;> rfl
  have ground := fire.sameAllocation issue valid (by decide +kernel) eq
    (List.mem_map_of_mem (f := Fact.inst E ρ) (List.mem_of_getElem? (allocated k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (allocated h)))
  have field (n : Nat) := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind fun f => f.args[n]?) ground
  cases k <;> cases h <;> exact ⟨Option.some.inj (field 0),Option.some.inj (field 1)⟩

abbrev Unread (ex : PrivateKeys.Exe) (nr : C) :=
  ∀ t, ¬ ex.trace.actionOccursAt (row "SecureDropInstanceReadAccess" [nr]) t
abbrev Uncompromised (ex : PrivateKeys.Exe) (nr : C) :=
  ∀ t, ¬ ex.trace.actionOccursAt (row "SecureDropInstanceCompromise" [nr]) t
abbrev PrivateFetch (ex : PrivateKeys.Exe) (nr id : C) :=
  ∀ {i σ}, Execution.Fired T ex i R[38] σ → cls (pub σ "NR") = nr → cls (fr σ "id") = id → ¬ Known ex (cls (fr σ "sess"))

private theorem protectedEdge {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {nr id : C} (read : Unread ex nr) (active : Uncompromised ex nr) (fetch : PrivateFetch ex nr id)
    {u r ρ q p} (fire : Execution.Fired T ex u r ρ) (edge : (r,q,p) ∈ edges)
    (input : Exempt ex nr id (p.inst E ρ)) : Exempt ex nr id (q.inst E ρ) := by
  change (r,q,p) ∈ [edges[0],edges[1],edges[2],edges[3],edges[4],edges[5],edges[6],edges[7],edges[8],edges[9],edges[10]] at edge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
  rcases edge with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals obtain ⟨rfl,rest⟩ := Prod.mk.inj eq
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  all_goals first | exact input | skip
  · obtain ⟨_,_,s,hs,hidden⟩ := input
    obtain rfl : cls (msg ρ "adversarySess") = s := Option.some.inj hs
    obtain ⟨ep,he,ν,v,_,net,eq⟩ := fire.origin valid R[10].premises[0] (List.getElem_mem ..)
    change ep ∈ [(rules[42],rules[42].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (msg ν "x") = cls (msg ρ "adversarySess") := Option.some.inj (col eq 0)
    apply False.elim ∘ hidden
    refine ⟨((v+1 : Nat) : Rat),?_⟩
    rw [← same]
    exact (net.firingAt valid).action rules[42].actions[0] (List.getElem_mem ..)
  · have room : cls (pub ρ "Server") = nr := Option.some.inj input.2.1
    obtain ⟨ep,he,ν,v,_,attack,eq⟩ := fire.origin valid R[11].premises[1] (List.getElem_mem ..)
    change ep ∈ [(R[8],R[8].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (pub ν "Server") = nr := (Option.some.inj (col eq 0)).trans room
    apply False.elim ∘ active ((v+1 : Nat) : Rat)
    rw [← same]
    exact (attack.firingAt valid).action R[8].actions[1] (List.getElem_mem ..)
  · have nrEq : cls (pub ρ "NR") = nr := Option.some.inj input.1
    have idEq : cls (fr ρ "id") = id := Option.some.inj input.2
    exact ⟨rfl,congrArg some nrEq,_,rfl,fetch fire nrEq idEq⟩
  · have room : cls (pub ρ "NR") = nr := Option.some.inj input.1
    obtain ⟨ep,he,ν,v,_,snapshot,eq⟩ := fire.origin valid R[40].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[9],R[9].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (pub ν "Server") = nr := (Option.some.inj (col eq 0)).trans room
    apply False.elim ∘ read ((v+1 : Nat) : Rat)
    rw [← same]
    exact (snapshot.firingAt valid).action R[9].actions[1] (List.getElem_mem ..)


private theorem exemptionGuard {ex : PrivateKeys.Exe} {nr id f} (yes : Exempt ex nr id f) : guarded f.name = true := by
  unfold Exempt at yes
  unfold guarded
  split at yes
  · simp [*]
  · split at yes
    · simp [*]
    · simp [yes.1]

/-- A message can leave its mailbox only through a snapshot, an actively
compromised channel, or a successful fetch on a session known to the adversary. -/
theorem hidden {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (h : Kind) {j τ} (issue : Execution.Fired T ex j h.rule τ) (read : Unread ex (cls (pub τ "NR")))
    (active : Uncompromised ex (cls (pub τ "NR"))) (fetch : PrivateFetch ex (cls (pub τ "NR")) (cls (fr τ "id"))) :
    ¬ Known ex (cls (fr τ "msg")) := by
  classical
  rintro ⟨t,known⟩
  obtain ⟨tag,val⟩ := (show ∃ n, fr τ "msg" = .fresh n from issue.sorted messageVar)
  let exempt := Exempt ex (cls (pub τ "NR")) (cls (fr τ "id"))
  obtain ⟨ep,he,σ,i,use,_,eq⟩ := Execution.fired_of_action valid known
  change ep ∈ [(rules[42],rules[42].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  let safe := ProjectionFlow.Safe (PrivateKeys.laws tag) columns
  have invariant := use.premiseBefore valid (cutoff := i) (fun f => ¬ exempt f → safe f) (by
    intro u r ρ before fire member pre q hq ordinary
    apply ConditionalProjection.preserves (PrivateKeys.laws tag) columns route (extra h) fire.sorted
      (List.all_eq_true.mp (checked h) r member) q hq
    · intro v need allowed
      simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
      have sort : v.sort = .fresh := by
        rcases allowed with other | ⟨_,rfl⟩
        · simp only [Execution.otherByActions,Bool.and_eq_true,beq_iff_eq] at other
          exact other.1.1
        · rfl
      have sorted := fire.sorted v
      rw [sort] at sorted
      obtain ⟨n,raw⟩ := sorted
      change (ProjectionFlow.algebra PrivateKeys.ops (PrivateKeys.atoms tag)).eval (ρ v) = clear
      rw [raw]
      funext path
      apply decide_eq_false
      rintro rfl
      have key := congrArg cls (raw.trans val.symm)
      rcases allowed with other | ⟨⟨name,sub⟩,rfl⟩
      · exact fire.otherByActions_ne issue valid (by decide +kernel) (by cases h <;> rfl)
          (slot := h.slot) (by cases h <;> rfl) member other key
      · have site : (r,q) ∈ issueSites := List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr ⟨q,
          List.mem_filter.mpr ⟨hq,by simp [name,sub,need]⟩,rfl⟩⟩
        change (r,q) ∈ [issueSites[0],issueSites[1]] at site
        rcases List.mem_cons.mp site with pair | tail
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
          have same := sameRecord valid .source h fire issue key
          exact ordinary ⟨congrArg some same.1,congrArg some same.2⟩
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp tail)
          have same := sameRecord valid .journalist h fire issue key
          exact ordinary ⟨congrArg some same.1,congrArg some same.2⟩
    · intro p hp linked
      apply pre p hp
      intro excluded
      apply ordinary
      apply protectedEdge valid read active fetch fire _ excluded
      exact List.mem_flatMap.mpr ⟨r,member,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨p,
        List.mem_filter.mpr ⟨hp,by simp only [Bool.and_eq_true]; exact ⟨exemptionGuard excluded,linked⟩⟩,rfl⟩⟩⟩) (Nat.le_refl _) rules[42].premises[0] (List.getElem_mem ..)
  have off := invariant (by intro yes; have guard := exemptionGuard yes; contradiction) _ (List.mem_singleton_self _)
  have same : cls (msg σ "x") = cls (fr τ "msg") := Option.some.inj (col eq 0)
  change (ProjectionFlow.algebra PrivateKeys.ops (PrivateKeys.atoms tag)).onClass (PrivateKeys.laws tag) (cls (msg σ "x")) = clear at off
  rw [same,val] at off
  have bit := congrFun off []
  change decide (tag = tag) = false at bit
  simp at bit

end SecureDrop.Mailbox
