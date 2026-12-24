import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2StarOrigins

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

noncomputable abbrev nextGuard {ex} (e : Basis ex) (m : Mode) := exactArgs [cls (m.value e.base),cls (m.salt e)]
abbrev NextQuiet {ex} (e : Basis ex) (m : Mode) := ¬ Disclosure ex (cls (e.subst cn)) "NH" (m.parent e)
abbrev ChannelRelease (ex : Exe) (owner : Seaf.Q) := ∃ k,
  ex.trace.actionOccursAt (row "Rev" [owner,cls (lit "secureChannel")]) k

private theorem freshNotSalt {ex} (e : Basis ex) (m : Mode) {i r σ} (f : Execution.Fired T ex i r σ) (v : String) :
    cls (σ (var v)) ≠ cls (m.salt e) := by
  cases m
  · exact Ne.symm (kdNotFresh f v _ _)
  · exact freshNotLiteral f v _
private theorem rekeyNotSalt {ex} (e : Basis ex) (m : Mode) : cls rekey ≠ cls (m.salt e) := by
  cases m
  · exact Ne.symm (kdNotLiteral _ _ _)
  · exact distinctTags (by decide)
private theorem nextAtAmf {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    {i σ} (step : Execution.Fired T ex i R[13] σ) : ((model patternK (nextGuard e m)).eval (amf σ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨b,n,_,raw⟩ := revealSource valid step
  rw [n.shape b] at raw
  have right := (markedPairFields _ _ raw.symm hit).2
  cases n
  · exact freshNotSalt e m b.made "SUPI" right
  · exact rekeyNotSalt e m right

private theorem nextAtRadio {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    {i σ} (fire : Execution.Fired T ex i R[14] σ) : ((model patternK (nextGuard e m)).eval (msg σ "K_gNB")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := fire.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_AMF") (t := "K_gNB") raw).1
    | skip
  all_goals
    have parts := markedPairFields _ _ (Amf.tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm hit
    first | exact freshNotSalt e m step "TRAN_ID" parts.2 | skip
  all_goals cases m
  all_goals first
    | exact kdNotLiteral _ _ "MAX_NAS_COUNT" parts.2.symm
    | exact freshNotLiteral step "SUPI" "0x01" (fieldsK parts.1).2

private theorem nextAtHop {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    (quiet : NextQuiet e m) {i σ} (fire : Execution.Fired T ex i R[15] σ) :
    ((model patternK (nextGuard e m)).eval (nh σ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := fire.origin valid R[15].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[3]),(R[17],R[17].conclusions[1]),
    (R[18],R[18].conclusions[1]),(R[18],R[18].conclusions[2]),(R[44],R[44].conclusions[3])] at found
  have release (b : Basis ex) (n : Mode) {left right : Seaf.M}
      (own : cls (b.subst cn) = cls (σ cn)) (base : cls (n.value b.base) = cls left)
      (shape : cls (nh σ) = cls (kd left right)) : False := by
    have args := markedPairFields _ _ shape hit
    have core := sameCore valid (decode (base.trans args.1)).2.1
    have tagged : cls (tag "NH" (nh σ)) = cls (tag "NH" (m.parent e)) := pairClassCong rfl (shape.trans (kCong args.1 args.2))
    have seen := (fire.firingAt valid).action R[15].actions[2] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (σ cn),cls (tag "NH" (nh σ))]) _ at seen
    rw [← own,core,tagged] at seen
    exact quiet ⟨_,seen⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl
  all_goals
    have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[3]?) eq)
    have owner := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
    have shape := (Amf.tagParts (s := "NH") (t := "NH") raw).2.symm
  · exact release ⟨.initial,τ,j,step⟩ .keep owner rfl shape
  · obtain ⟨b,fields⟩ := coreStart valid .keep step
    exact release b .keep (fields.owner.trans owner) fields.amf shape
  · obtain ⟨b,fields⟩ := coreStart valid .change step
    exact release b .change (fields.owner.trans owner) (kCong fields.amf rfl) shape
  · obtain ⟨b,fields⟩ := coreStart valid .change step
    exact release b .change (fields.owner.trans owner) (kCong fields.amf rfl) shape
  · exact release ⟨.reset,τ,j,step⟩ .keep owner rfl shape

private def Routed (owner : Seaf.Q) (p : GFact FV PV E) :=
  (p.name = "Sec" ∨ p.name = "SndS") ∧ p.args[1]? = some owner

private theorem routedConclusion {ex} {e : Basis ex} {m : Mode} {σ} {q : Fact TheoryTerm}
    (mem : q ∈ m.forward.conclusions) (owner : cls (σ cn) = cls (e.subst cn))
    {n : Mode} (bad : ¬ Clear (nextGuard e n) (modelLaws _) network (q.inst E σ)) :
    Routed (cls (e.subst cn)) (q.inst E σ) := by
  cases m
  · change q ∈ [R[17].conclusions[0],R[17].conclusions[1],R[17].conclusions[2],R[17].conclusions[3],R[17].conclusions[4],R[17].conclusions[5]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact ⟨Or.inr rfl,congrArg some owner⟩ | exact (bad (by intro x hx; contradiction)).elim
  · change q ∈ [R[18].conclusions[0],R[18].conclusions[1],R[18].conclusions[2],R[18].conclusions[3],R[18].conclusions[4],R[18].conclusions[5],R[18].conclusions[6],R[18].conclusions[7]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact ⟨Or.inr rfl,congrArg some owner⟩ | exact (bad (by intro x hx; contradiction)).elim

/-- A nonpublic next-hop key may occur in core-network channel traffic. Follow
the sending endpoint through channel delivery. Opening such a channel records
the core as compromised. -/
theorem nextInput {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    (quiet : NextQuiet e m) (secure : ¬ ChannelRelease ex (cls (e.subst cn))) (parent : Shielded e m)
    {i r σ} (used : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (input : p.inst E σ = ⟨"K",true,[cls (m.parent e)]⟩) : False := by
  classical
  let C := Clear (nextGuard e m) (modelLaws _) network
  let route := Routed (cls (e.subst cn))
  have inv := used.premiseBefore valid (cutoff := i) (fun f => C f ∨ route f) (by
    intro j s τ _ fire member pre q hq
    by_cases clear : C (q.inst E τ)
    · exact .inl clear
    by_cases good : ∀ a ∈ s.premises, C (a.inst E τ)
    · obtain ⟨v,site,hit⟩ := site_or_input (T := T) patternK (nextGuard e m) (modelLaws _) network member fire.sorted hq clear good
      change (s,v) ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5]] at site
      simp only [List.mem_cons,List.not_mem_nil,or_false] at site
      rcases site with eq|eq|eq|eq|eq|eq <;> cases eq
      · exact (hit (nextAtAmf valid e m fire)).elim
      · exact (hit (nextAtRadio valid e m fire)).elim
      · exact (hit (nextAtHop valid e m quiet fire)).elim
      all_goals
        have args := arguments_of_hit (symbol := patternK) hit
        have one := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[0]?) args)
      · obtain ⟨b,fields⟩ := coreStart valid .keep fire
        have same := sameCore valid (decode (m := .keep) (a := b) (fields.amf.trans one)).2.1
        exact .inr (routedConclusion (m := .keep) hq (fields.owner.symm.trans same) clear)
      · obtain ⟨b,fields⟩ := coreStart valid .change fire
        have same := sameCore valid (decode (m := .change) (a := b) ((kCong fields.amf rfl).trans one)).2.1
        exact .inr (routedConclusion (m := .change) hq (fields.owner.symm.trans same) clear)
      · apply False.elim
        apply kdfInputExcluded parent fire kdfRule.premises[0] (List.getElem_mem ..)
        change (⟨"K",true,[cls (msg τ "x1")]⟩ : GFact FV PV E) = _
        rw [show cls (msg τ "x1") = cls (m.value e.base) from one,m.shape e]
    · have failed : ∃ a ∈ s.premises, ¬ C (a.inst E τ) := by simpa using good
      obtain ⟨a,ha,fail⟩ := failed
      obtain ⟨kind,sender⟩ := (pre a ha).resolve_left fail
      change a.name = "Sec" ∨ a.name = "SndS" at kind
      have channel : s ∈ rules.filter (fun r => r.premises.any fun f => f.name == "Sec" || f.name == "SndS") := by
        apply List.mem_filter.mpr
        exact ⟨member,List.any_eq_true.mpr ⟨a,ha,by simpa only [Bool.or_eq_true,beq_iff_eq] using kind⟩⟩
      change s ∈ [R[0],R[1],R[3]] at channel
      simp only [List.mem_cons,List.not_mem_nil,or_false] at channel
      rcases channel with rfl|rfl|rfl
      all_goals
        obtain rfl := List.mem_singleton.mp ha
        obtain rfl := List.mem_singleton.mp hq
      · exact .inr ⟨Or.inl rfl,sender⟩
      · exact (clear (by intro x hx; contradiction)).elim
      · have rev := (fire.firingAt valid).action R[3].actions[1] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "Rev" [cls (msg τ "A"),cls (lit "secureChannel")]) _ at rev
        have same : cls (msg τ "A") = cls (e.subst cn) := Option.some.inj sender
        exact (secure ⟨_,same ▸ rev⟩).elim) (Nat.le_refl i) p mem
  rw [input] at inv
  rcases inv with safe|⟨bad,_⟩
  · have image := safe (cls (m.parent e)) (List.mem_singleton_self _)
    change ((model patternK (nextGuard e m)).eval (m.parent e)).2 = clear at image
    have mark := congrFun image [false]
    rw [applicationMark patternK _ [m.value e.base,m.salt e]] at mark
    simp [nextGuard,exactArgs,clear] at mark
  · change "K" = "Sec" ∨ "K" = "SndS" at bad
    exact (by decide : ¬ ("K" = "Sec" ∨ "K" = "SndS")) bad

end «5G_n2_handover».Amf
