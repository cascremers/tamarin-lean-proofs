import External._5g_eap_tls.pk_ausf_source.ConfirmedPeers

namespace «5G_EAP_TLS».ConfirmationEvents
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Flow | ueSeaf | ueAusf | seafUe | ausfUe
inductive Datum | key | subscriber | network
  deriving DecidableEq

abbrev Flow.localRole : Flow → String
  | .ueSeaf => "UE"
  | .ueAusf => "UE"
  | .seafUe => "SEAF"
  | .ausfUe => "AUSF"
abbrev Flow.peerRole : Flow → String
  | .ueSeaf => "SEAF"
  | .ueAusf => "AUSF"
  | .seafUe => "UE"
  | .ausfUe => "UE"
abbrev Flow.localId : Flow → String
  | .ueSeaf => "supi"
  | .ueAusf => "supi"
  | .seafUe => "idSN"
  | .ausfUe => "idAUSF"
abbrev Flow.peerId : Flow → String
  | .ueSeaf => "idSN"
  | .ueAusf => "idAUSF"
  | .seafUe => "supi"
  | .ausfUe => "supi"
abbrev Flow.rule : Flow → Rule
  | .ueSeaf => R[35]
  | .ueAusf => R[35]
  | .seafUe => R[31]
  | .ausfUe => R[32]
abbrev Datum.label : Datum → String | .key => "Kseaf" | .subscriber => "supi" | .network => "idSN"
abbrev body (d : Datum) (x : M) := pair (lit d.label) x
abbrev label (f : Flow) (x : M) := pair (lit f.localRole) (pair (lit f.peerRole) x)
private def tags (f : Flow) : List Tag := [⟨2,[.left],f.localRole⟩,⟨2,[.right,.left],f.peerRole⟩]

abbrev Compromised (ex : Exe) (t : Rat) := ∃ x : M, x.Built T.sig ∧ ∃ u,
  ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") x)]) u ∧ ex.trace.actionOccursAt (row "Honest" [cls x]) t

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem capture (f : Flow) {a b x : M} {t}
    (seen : ex.trace.actionOccursAt (row "CommitConf" [cls a,cls b,cls (label f x)]) t) :
    ∃ i σ, Execution.Fired T ex i f.rule σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (v σ f.localId) = cls a ∧
      cls (v σ f.peerId) = cls b ∧ ∃ d : Datum, cls (body d (v σ d.label)) = cls x := by
  obtain ⟨ep,he,σ,i,fire,time,args⟩ := Execution.firedTagged valid signature seen (tags f) (by
    intro tag mem
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [Tag.holds,label,field,fstPair,sndPair,lit,PubConst.const])
  cases f
  · change ep ∈ [(R[35],R[35].actions[7]),(R[35],R[35].actions[8]),(R[35],R[35].actions[9])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals refine ⟨i,σ,fire,time,Option.some.inj (col args 0),Option.some.inj (col args 1),?_⟩
    · exact ⟨.key,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.subscriber,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.network,(parts (parts (Option.some.inj (col args 2))).2).2⟩
  · change ep ∈ [(R[35],R[35].actions[4]),(R[35],R[35].actions[5]),(R[35],R[35].actions[6])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals refine ⟨i,σ,fire,time,Option.some.inj (col args 0),Option.some.inj (col args 1),?_⟩
    · exact ⟨.subscriber,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.key,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.network,(parts (parts (Option.some.inj (col args 2))).2).2⟩
  · change ep ∈ [(R[31],R[31].actions[0]),(R[31],R[31].actions[1]),(R[31],R[31].actions[2])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals refine ⟨i,σ,fire,time,Option.some.inj (col args 0),Option.some.inj (col args 1),?_⟩
    · exact ⟨.key,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.subscriber,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.network,(parts (parts (Option.some.inj (col args 2))).2).2⟩
  · change ep ∈ [(R[32],R[32].actions[4]),(R[32],R[32].actions[5]),(R[32],R[32].actions[6])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    all_goals refine ⟨i,σ,fire,time,Option.some.inj (col args 0),Option.some.inj (col args 1),?_⟩
    · exact ⟨.network,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.key,(parts (parts (Option.some.inj (col args 2))).2).2⟩
    · exact ⟨.subscriber,(parts (parts (Option.some.inj (col args 2))).2).2⟩

include valid in
theorem captureDatum (f : Flow) (d : Datum) {a b x : M} {t}
    (seen : ex.trace.actionOccursAt (row "CommitConf" [cls a,cls b,cls (label f (body d x))]) t) :
    ∃ i σ, Execution.Fired T ex i f.rule σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (v σ f.localId) = cls a ∧
      cls (v σ f.peerId) = cls b ∧ cls (v σ d.label) = cls x := by
  obtain ⟨i,σ,fire,time,localId,peerId,k,eq⟩ := capture valid f seen
  have tag := litInj _ _ (parts eq).1
  have same : k = d := by cases k <;> cases d <;> first | rfl | contradiction
  subst k
  exact ⟨i,σ,fire,time,localId,peerId,(parts eq).2⟩

include valid in
theorem quiet (f : Flow) {i σ} (fire : Execution.Fired T ex i f.rule σ)
    (absent : ¬ Compromised ex ((i+1 : Nat) : Rat)) : ConfirmedPeers.Unrevealed ex σ := by
  have silent (x : String) (honest : ex.trace.actionOccursAt (row "Honest" [cls (v σ x)]) ((i+1 : Nat) : Rat)) :
      SessionKeyMatch.Silent ex (v σ x) := fun t leak => absent ⟨v σ x,fire.sorted ⟨x,.msg⟩,t,leak,honest⟩
  cases f
  · exact ⟨silent _ ((fire.firingAt valid).action R[35].actions[12] (List.getElem_mem ..)),
      silent _ ((fire.firingAt valid).action R[35].actions[10] (List.getElem_mem ..))⟩
  · exact ⟨silent _ ((fire.firingAt valid).action R[35].actions[12] (List.getElem_mem ..)),
      silent _ ((fire.firingAt valid).action R[35].actions[10] (List.getElem_mem ..))⟩
  · exact ⟨silent _ ((fire.firingAt valid).action R[31].actions[4] (List.getElem_mem ..)),
      silent _ ((fire.firingAt valid).action R[31].actions[3] (List.getElem_mem ..))⟩
  · exact ⟨silent _ ((fire.firingAt valid).action R[32].actions[10] (List.getElem_mem ..)),
      silent _ ((fire.firingAt valid).action R[32].actions[9] (List.getElem_mem ..))⟩

theorem labelCong (f : Flow) {x y : M} (h : cls x = cls y) : cls (label f x) = cls (label f y) :=
  pairClassCong rfl (pairClassCong rfl h)

theorem dataCong (f : Flow) (d : Datum) {x y : M} (h : cls x = cls y) : cls (label f (body d x)) = cls (label f (body d y)) :=
  labelCong f (pairClassCong rfl h)

end «5G_EAP_TLS».ConfirmationEvents
