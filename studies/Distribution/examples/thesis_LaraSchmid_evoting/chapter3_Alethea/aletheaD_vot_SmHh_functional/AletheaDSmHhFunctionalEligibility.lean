import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.ThAletheaDVotSmHhF
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.Shared.AletheaEligibilityProofCommands

run_cmd AletheaEligibilityProofCommands.declarations false "open DY Tamarin" "theorem setup_ok"

theorem setup_ok : RuleInvF Setup (fun _ i => setupL i) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS
  have hS : keyOf (pub "S") σ.skS tr := hS
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  have hf0 := (hfresh 0 (by decide)).1
  have hf1 := (hfresh 1 (by decide)).1
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact ⟨h0.1, h0.2.1⟩ | exact ⟨h1.1, h1.2.1⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ a ∈ Setup.actions σ fr, ActionAt tr'.erase j (LAction.user a) :=
    ⟨_, fun a ha => actionAt_of_loggedAt hlog ha⟩
  have h0' := lift3 hle h0
  have h1' := lift3 hle h1
  have hd0 : devKey fr[0] (pub "H1") tr' :=
    ⟨h0', j, hj _ (by simp [Setup] <;> first | exact Or.inl rfl | exact Or.inr rfl)⟩
  have hd1 : devKey fr[1] (pub "H2") tr' :=
    ⟨h1', j, hj _ (by simp [Setup] <;> first | exact Or.inl rfl | exact Or.inr rfl)⟩
  have hS' := lift3 hle hS
  have hskS : σ.skS.Publishable tr' := ⟨hS'.1, by rw [hS'.2.1]; exact fun _ _ _ => rfl⟩
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpk0 : pk(fr[0]).Publishable tr' := by rw [hpk]; exact pk_publishable h0'.1
  have hpk1 : pk(fr[1]).Publishable tr' := by rw [hpk]; exact pk_publishable h1'.1
  have hU : union(pk(fr[0]), pk(fr[1])).Publishable tr' := by
    refine union_pub ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hpk0, hpk1⟩
  have hspk : spkInv union(pk(fr[0]), pk(fr[1])) tr' := by
    intro ka kb hk
    rcases union_pk_eq hf0 hf1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨pub "H1", pub "H2", pub_ne (by decide), hd0, hd1⟩
    · exact ⟨pub "H2", pub "H1", pub_ne (by decide), hd1, hd0⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · refine ⟨Or.inl rfl, fun H S pkS sk hx => ?_⟩
      obtain ⟨rfl, -, rfl, rfl⟩ := tuple4_inj hx
      exact ⟨Or.inl rfl, hpkS, hd0⟩
    · refine ⟨Or.inr rfl, fun H S pkS sk hx => ?_⟩
      obtain ⟨rfl, -, rfl, rfl⟩ := tuple4_inj hx
      exact ⟨Or.inr rfl, hpkS, hd1⟩
    · intro S BB pkS hx
      exact (tuple3_inj hx).2.1.symm
    · rfl
    · refine ⟨tuple_pub (by simp) ?_, fun U hU' => ?_, fun _ hv => absurd hv (tag_ne (by decide))⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨pub_publishable _ _, hU⟩
      · obtain ⟨-, rfl⟩ := tuple2_inj hU'
        exact ⟨hspk, j, hj _ (by simp [Setup])⟩
  · intro o ho
    simp only [Setup, List.mem_singleton] at ho
    subst ho
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, hskS, hU⟩⟩

run_cmd AletheaEligibilityProofCommands.declarations false "theorem h1_ok" "theorem bb_ok"

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB
    ⟪σ.S, pub "spkDSG", union(σ.spkDa, σ.spkDb)⟫))) (by simp [BB])
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "b", union(σ.ba, σ.bbb)⟫)) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "bPrime", union(σ.bPrimea, σ.bPrimeb)⟫)) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "v", union(σ.va, σ.vb)⟫)) (by simp [BB])
  have h4 := hprems (Prem.linear (LFact.In ⟪σ.S, pub "zkp", σ.p⟫)) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h0
  simp only [Prem.fact, stateInv_In] at h1 h2 h3 h4
  have g1 : (⟪pub "b", union(σ.ba, σ.bbb)⟫).Publishable tr := tuple_pub (by simp)
    (fun a ha => tuple_args_publishable sig_known rfl h1 (by simp) a (List.mem_cons_of_mem _ ha))
  have g2 : (⟪pub "bPrime", union(σ.bPrimea, σ.bPrimeb)⟫).Publishable tr := tuple_pub (by simp)
    (fun a ha => tuple_args_publishable sig_known rfl h2 (by simp) a (List.mem_cons_of_mem _ ha))
  have g3 : (⟪pub "v", union(σ.va, σ.vb)⟫).Publishable tr := tuple_pub (by simp)
    (fun a ha => tuple_args_publishable sig_known rfl h3 (by simp) a (List.mem_cons_of_mem _ ha))
  have g4 : (⟪pub "zkp", σ.p⟫).Publishable tr := tuple_pub (by simp)
    (fun a ha => tuple_args_publishable sig_known rfl h4 (by simp) a (List.mem_cons_of_mem _ ha))
  have hBB : σ.BB = pub "BB" := h0
  refine ⟨by simp [eventInv_mkInstance, BB, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [BB]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g1)
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g2)
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle g3, fun _ hk => absurd hk (tag_ne (by decide)),
      fun _ _ _ => ⟨j, hj _ (by simp [BB])⟩⟩
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g4)⟩

run_cmd AletheaEligibilityProofCommands.declarations false "theorem rules_ok" "/-- **`secretSskD`"

end aletheaD_vot_SmHh_functional.FunctionalEligibility
