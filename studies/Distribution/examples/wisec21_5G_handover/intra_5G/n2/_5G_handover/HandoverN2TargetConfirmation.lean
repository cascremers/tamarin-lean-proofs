import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2TargetCommit

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- The encrypted handover-confirm message was emitted by a UE with this
target radio key. Public encryption would require a public copy of the key. -/
theorem confirmationAuthenticated {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[27] σ) (e : Basis ex) (m : Mode)
    (value : cls (star σ) = cls (m.starKey e (σ tran))) (safe : Protected ex patternK (starGuard e m (σ tran)) (modelLaws _) network) :
    ∃ j, ex.trace.actionOccursAt (row "Running" [cls (e.subst supi),cls (σ tran),cls (agreement "TRAN" "UE" "K_gNB_star" (m.starKey e (σ tran)))]) j := by
  classical
  let want := [cls (lit "handover_confirm"),cls (m.starKey e (σ tran))]
  let input := R[27].premises[4]
  have dirty : ¬ Clear (exactArgs want) (cipherLaws _) cipherColumns (input.inst E σ) := by
    apply dirtyAt (symbol := cipher) (t := input.args[0]) (args := [.pub "handover_confirm",.var ⟨"K_gNB_star",.msg⟩])
      (cipherLaws _) cipherColumns (List.mem_singleton_self _) (by decide +kernel)
    change decide ([cls (lit "handover_confirm"),cls (star σ)] = want) = true
    exact decide_eq_true (congrArg (fun x => [cls (lit "handover_confirm"),x]) value)
  obtain ⟨ep,found,τ,u,_,made,hit⟩ := earlier cipher (exactArgs want) (cipherLaws _) cipherColumns valid finish input
    (List.getElem_mem ..) dirty
  change ep ∈ [cipherSites[0],cipherSites[1],cipherSites[2],cipherSites[3],cipherSites[4],cipherSites[5],
    cipherSites[6],cipherSites[7],cipherSites[8],cipherSites[9],cipherSites[10],cipherSites[11]] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have args := arguments_of_hit (symbol := cipher) hit
    have txt := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[0]?) args)
    have key := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[1]?) args)
    first
      | exact (pairNotPublic _ _ _ txt).elim
      | exact (distinctTags (s := "registration_complete") (t := "handover_confirm") (by decide) txt).elim
      | exact (distinctTags (s := "registration_accept") (t := "handover_confirm") (by decide) txt).elim
      | exact targetRunning valid made e m (σ tran) key
      | skip
  apply False.elim
  apply kdfInputExcluded safe made T.protocolAndDeductionRules[55].premises[1] (List.getElem_mem ..)
  change (⟨"K",true,[cls (msg τ "x2")]⟩ : GFact FV PV E) = _
  rw [show cls (msg τ "x2") = cls (m.starKey e (σ tran)) from key]

end «5G_n2_handover».Amf
