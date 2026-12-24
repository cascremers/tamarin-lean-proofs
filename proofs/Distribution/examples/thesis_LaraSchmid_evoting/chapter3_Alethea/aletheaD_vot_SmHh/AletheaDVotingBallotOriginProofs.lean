import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh.ThAletheaDVotSmHh
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.Shared.AletheaBallotProofCommands

run_cmd AletheaBallotProofCommands.reuse "aletheaD_vot_SmHh" .honest "open DY Tamarin" "instance factInv"
run_cmd AletheaBallotProofCommands.reuse "aletheaD_vot_SmHh" .server "instance factInv" "/-- What the auditor's `A_1` step established, for its proof `z` of the votes. -/"

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SecretKeyD k => k.Invariant tr ∧ k.label tr = Label.secret
    | .Learn_A_ballot _ b => ∃ m k H, b = sg(m, k) ∧
        (∃ s, ActionAt tr.erase s (LAction.user (Action.Pseudonym H pk(k)))) ∧ fwdBy H m tr.erase
    | _ => True

run_cmd AletheaBallotProofCommands.reuse "aletheaD_vot_SmHh" .honest "#tamarin_proof_invariant" "theorem setup_ok"
run_cmd AletheaBallotProofCommands.modelRule "aletheaD_vot_SmHh" "theorem setup_ok" "theorem h1_ok"
run_cmd AletheaBallotProofCommands.reuse "aletheaD_vot_SmHh" .honest "theorem h1_ok" "theorem a1_ok"

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_A0 σ.A ⟪σ.S, σ.BB, σ.pkS⟫))) (by simp [A_1])
  have hb := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "b",
    union(sg(σ.bPrimea, σ.sskDa), sg(σ.bPrimeb, σ.sskDb))⟫))) (by simp [A_1])
  have hv := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB
    ⟪pub "v", union(σ.va, σ.vb)⟫))) (by simp [A_1])
  have hk := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "spkDSG",
    union(pk(σ.sskDa), pk(σ.sskDb))⟫))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at h0 hb hv hk
  have h0 : ∀ S BB pkS, ⟪σ.S, σ.BB, σ.pkS⟫ = ⟪S, BB, pkS⟫ → BB = pub "BB" := h0
  have hb : authInv σ.BB ⟪pub "b",
    union(sg(σ.bPrimea, σ.sskDa), sg(σ.bPrimeb, σ.sskDb))⟫ tr := hb
  have hv : authInv σ.BB ⟪pub "v", union(σ.va, σ.vb)⟫ tr := hv
  have hk : authInv σ.BB ⟪pub "spkDSG",
    union(pk(σ.sskDa), pk(σ.sskDb))⟫ tr := hk
  have hBB := h0 _ _ _ rfl
  obtain ⟨hspk, jp, hjp⟩ := hk.2.1 _ rfl
  obtain ⟨Ha, Hb, hne, hda, hdb⟩ := hspk σ.sskDa σ.sskDb rfl
  have hsgs := union_args_publishable sig_multiset
    (tuple_args_publishable sig_known rfl hb.1 (by simp) _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

  refine ⟨?_, fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  repeat' first | obtain rfl | ha := ha | subst ha
  all_goals first
    | exact True.intro
    | exact ⟨_,_,Ha,rfl,hda.2,dev_fwd hda (hsgs _ (by simp))⟩
    | exact ⟨_,_,Hb,rfl,hdb.2,dev_fwd hdb (hsgs _ (by simp))⟩⟩

run_cmd AletheaBallotProofCommands.modelRule "aletheaD_vot_SmHh" "theorem bb_ok" "theorem rules_ok"
run_cmd AletheaBallotProofCommands.reuse "aletheaD_vot_SmHh" .server "theorem rules_ok" "/-- **`secretSskD`"

section

variable {es : List (Entry Fact Action)}

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- `Pseudonym(H, x)` is logged by `Setup`. -/
theorem pseud_setup (hes : ReachableE rules es) {a : Nat} {H x : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.Pseudonym H x))) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat),
      StepAt rules es pre Setup σ hs ∧ a = pre.length + Setup.nFresh ∧
      Action.Pseudonym H x ∈ Setup.actions σ (freshVec pre.length Setup.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, H_1, D_1, H_2, BB,
    A_1, H_3] at hact; done)
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

end

run_cmd AletheaBallotProofCommands.reuse "aletheaD_vot_SmHh" .honest "/-- **The key of a pseudonym is unique" "/-- **`ballotsFromVoters`"

theorem ballotsFromVoters_proof : ballotsFromVoters := by
  intro tr h _ hres S b i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, -, -, m, k, H, rfl, ⟨s, hs⟩, k', Hc, S', j, s', hc, hs'⟩ := act_inv hinv hi
  rw [Trace.erase_prefix] at hs hc hs'
  obtain rfl := pseud_unique h hres.1 (actionAt_prefix hs).2 (actionAt_prefix hs').2
  exact ⟨Hc, S', j, (actionAt_prefix hc).2⟩

end aletheaD_vot_SmHh.BallotOrigin
