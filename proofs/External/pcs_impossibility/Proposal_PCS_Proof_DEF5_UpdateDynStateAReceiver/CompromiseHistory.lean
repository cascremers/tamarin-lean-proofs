import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.MarkedRoots
import TamarinDyLean.ProtocolProofs.StateProvenance

namespace Proposal.CompromiseHistory
open Tamarin.Semantics GroundExecution CausalPredecessor ConversationKeys MarkedRoots
set_option maxHeartbeats 2000000

structure Quiet (ex : Exe) (cutoff : Nat) (ids : List Q) : Prop where
  sideA : ∀ {i σ}, Execution.Fired T ex i R[10] σ → parties σ = ids → cutoff < i → False
  sideB : ∀ {i σ}, Execution.Fired T ex i R[11] σ → parties σ = ids → False
  device : ∀ {i σ}, Execution.Fired T ex i R[7] σ →
    ([cls (fr σ "uid"),cls (fr σ "did")] = ids.take 2 ∨ [cls (fr σ "uid"),cls (fr σ "did")] = ids.drop 2) → False

/-- A fixed session only needs protection of device B. A copied A session
created after an A device compromise has independently allocated roots. -/
structure SessionQuiet (ex : Exe) (cutoff : Nat) (ids : List Q) : Prop where
  sideA : ∀ {i σ}, Execution.Fired T ex i R[10] σ → parties σ = ids → cutoff < i → False
  sideB : ∀ {i σ}, Execution.Fired T ex i R[11] σ → parties σ = ids → False
  deviceB : ∀ {i σ}, Execution.Fired T ex i R[7] σ →
    [cls (fr σ "uid"),cls (fr σ "did")] = ids.drop 2 → False

theorem Quiet.session {ex cutoff ids} (q : Quiet ex cutoff ids) : SessionQuiet ex cutoff ids :=
  ⟨q.sideA,q.sideB,fun fire ids => q.device fire (.inr ids)⟩

private theorem devicePremise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff ids}
    (quiet : Quiet ex cutoff ids) {i r σ} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "CompromisedDevice")
    (same : (p.inst E σ).args = ids.take 2 ∨ (p.inst E σ).args = ids.drop 2) : False := by
  obtain ⟨ep,he,τ,j,_,src,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  apply quiet.device src
  exact same.imp ((congrArg Fact.args eq).trans ·) ((congrArg Fact.args eq).trans ·)

theorem SessionQuiet.noCreationB {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff ids}
    (quiet : SessionQuiet ex cutoff ids) {i σ} (fire : Execution.Fired T ex i R[8] σ) (same : parties σ = ids) : False := by
  obtain ⟨ep,he,τ,j,_,src,eq⟩ := fire.origin valid R[8].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  apply quiet.deviceB src
  rw [← same]
  exact congrArg Fact.args eq

theorem noCreationB {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff ids}
    (quiet : Quiet ex cutoff ids) {i σ} (fire : Execution.Fired T ex i R[8] σ) (same : parties σ = ids) : False :=
  SessionQuiet.noCreationB valid quiet.session fire same

theorem noCreationA {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff ids}
    (quiet : Quiet ex cutoff ids) {i σ} (fire : Execution.Fired T ex i R[9] σ) (same : parties σ = ids) : False := by
  subst ids
  exact devicePremise valid quiet fire R[9].premises[0] (List.getElem_mem ..) rfl (.inl rfl)

private def views : List TermProjection := [⟨"CompromisedDynamicStateB",false,[.arg 2,.arg 3,.arg 4,.arg 5]⟩]

theorem SessionQuiet.noCopyB {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {cutoff ids}
    (quiet : SessionQuiet ex cutoff ids) {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (held : StateProvenance.key (KeyExpr.classAlgebra FV PV E) views (p.inst E σ) = some (parties σ))
    (same : parties σ = ids) : False := by
  obtain ⟨ep,he,τ,j,_,src,eq⟩ := StateProvenance.originIn views [(R[8],R[8].conclusions[1]),(R[11],R[11].conclusions[0])]
    (by decide +kernel) valid fire p mem held
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact SessionQuiet.noCreationB valid quiet src ((Option.some.inj eq).trans same)
  · exact quiet.sideB src ((Option.some.inj eq).trans same)

private theorem nextLeaf {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex)
    {i σ} (fire : Execution.Fired T ex i R[15] σ) : ¬ a.atom (cls (fr σ "new_rootkey")) := by
  obtain ⟨ep,he,τ,j,_,src,eq⟩ := fire.origin valid R[15].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[1]),(R[14],R[14].conclusions[1])] at he
  have key := field eq 6
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have rhs : cls (next τ) = cls (next σ) := Option.some.inj key
    have proj (ρ : GSubst FV PV) := TupleTags.right_pair (E := E) (by decide +kernel) (old ρ) (fr ρ "new_rootkey")
    have leaf := (proj τ).symm.trans ((congrArg (fun q : Q => MsgE.applySym "snd" [q]) rhs).trans (proj σ))
    change cls (fr τ "new_rootkey") = cls (fr σ "new_rootkey") at leaf
    rw [← leaf]
    apply a.other valid src (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem ..)))
    generalize a.kind = k
    cases k <;> rfl

private def SafeA {ex} (a : Marker ex) (f : GFact FV PV E) :=
  f.name = "CompromisedDynamicStateA" → ¬ a.has (atArg f 6)

private theorem noKnownA {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex)
    {cutoff} (quiet : SessionQuiet ex cutoff (parties a.env)) (after : cutoff ≤ a.index)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    SafeA a (p.inst E σ) := by
  apply fire.premiseBefore valid (cutoff := i) (SafeA a) _ (Nat.le_refl _) p mem
  intro u r ρ _ cur member pre c hc name marked
  have prod : (r,c) ∈ T.producers "CompromisedDynamicStateA" := List.mem_flatMap.mpr
    ⟨r,member,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,beq_iff_eq.mpr name⟩,rfl⟩⟩
  change (r,c) ∈ [(R[9],R[9].conclusions[1]),(R[10],R[10].conclusions[0]),(R[12],R[12].conclusions[0]),(R[15],R[15].conclusions[0])] at prod
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prod
  rcases prod with h | h | h | h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · rcases (a.pair ..).mp marked with rk | nextKey
    · have h := (a.fresh cur "rk").mp rk
      apply a.other valid cur member "rk" _ h
      generalize a.kind = k
      cases k <;> rfl
    · apply a.other valid cur member "next_rk" _ nextKey
      generalize a.kind = k
      cases k <;> rfl
  · obtain ⟨j,lt,track⟩ := premise valid a cur R[10].premises[0] (List.getElem_mem ..)
    obtain ⟨bound,ids⟩ := track marked
    exact quiet.sideA cur ids (by omega)
  · rcases (a.pair ..).mp marked with old | fresh
    · exact pre R[12].premises[0] (List.getElem_mem ..) rfl old
    · apply a.other valid cur member "new_rootkey" _ fresh
      generalize a.kind = k
      cases k <;> rfl
  · rcases (a.pair ..).mp marked with old | fresh
    · exact pre R[15].premises[0] (List.getElem_mem ..) rfl old
    · exact nextLeaf valid a cur fresh

theorem SessionQuiet.privateRoot {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {cutoff}
    (quiet : SessionQuiet ex cutoff (parties a.env)) (after : cutoff ≤ a.index) {q t}
    (known : ex.trace.actionOccursAt (row "AttackerKnows" [q]) t) : ¬ a.has q := by
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid known
  change ep ∈ [(R[10],R[10].actions[7]),(R[11],R[11].actions[7]),(R[12],R[12].actions[5]),
    (R[13],R[13].actions[5]),(R[14],R[14].actions[5]),(R[15],R[15].actions[5])] at he
  have key := field eq 0
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [← Option.some.inj key]; intro marked
  · obtain ⟨j,lt,track⟩ := premise valid a fire R[10].premises[0] (List.getElem_mem ..)
    obtain ⟨bound,ids⟩ := track marked
    exact quiet.sideA fire ids (by omega)
  · obtain ⟨_,_,track⟩ := premise valid a fire R[11].premises[0] (List.getElem_mem ..)
    exact quiet.sideB fire (track marked).2
  · rcases (a.pair ..).mp marked with prior | fresh
    · exact noKnownA valid a quiet after fire R[12].premises[0] (List.getElem_mem ..) rfl prior
    · apply a.other valid fire (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem ..))) "new_rootkey" _ fresh
      generalize a.kind = k
      cases k <;> rfl
  · have track := conclusion valid a fire (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem ..))) R[13].conclusions[0] (List.getElem_mem ..)
    exact SessionQuiet.noCopyB valid quiet fire R[13].premises[0] (List.getElem_mem ..) rfl (track marked).2
  · have track := conclusion valid a fire (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem ..))) R[14].conclusions[0] (List.getElem_mem ..)
    exact SessionQuiet.noCopyB valid quiet fire R[14].premises[0] (List.getElem_mem ..) rfl (track marked).2
  · rcases (a.pair ..).mp marked with prior | fresh
    · exact noKnownA valid a quiet after fire R[15].premises[0] (List.getElem_mem ..) rfl prior
    · exact nextLeaf valid a fire fresh

end Proposal.CompromiseHistory
