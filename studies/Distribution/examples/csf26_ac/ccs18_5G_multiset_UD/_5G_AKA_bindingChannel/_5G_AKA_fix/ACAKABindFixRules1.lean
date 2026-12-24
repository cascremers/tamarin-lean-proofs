import TamarinDyLean.ProtocolProofs.ACProofSetup
/-
  Design document §16: the rule obligations of the channels, initialisation, subscriptions, reveals,
  sequence numbers and of the steps without the MAC of `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA_fix.spthy`,
  for the invariant of `AKABindFixInvSetup.lean`.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA_fix.ACAKABindFixInvSetup

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka_fix».BF

/-! ## Helpers -/

theorem app_add (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
  app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args

theorem union2 (a b : Bytes) : add(a, b) = (mkUnionN "add") [a, b] := app_add [a, b]

theorem union_args_pub {a b : Bytes} {tr : ProofTrace} (h : (add(a, b)).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr := by
  rw [union2] at h
  exact ⟨mkUnionN_args_publishable (by decide) (by decide) (by decide) h a (by simp), mkUnionN_args_publishable (by decide) (by decide) (by decide) h b (by simp)⟩

/-- A commit whose role is not the UE's. -/
theorem commitOk_ne1 {s : String} (hs : s ≠ "UE") {c d y b : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : commitOk b ⟪pub s, c, ⟪d, y⟫⟫ acts tr :=
  fun _ e => absurd (triple_inj e).1 (pub_ne hs)

/-- A commit whose partner is not the SEAF. -/
theorem commitOk_ne2 {s : String} (hs : s ≠ "SEAF") {a d y b : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : commitOk b ⟪a, pub s, ⟪d, y⟫⟫ acts tr :=
  fun _ e => absurd (triple_inj e).2.1 (pub_ne hs)

/-- A commit on something other than `K_seaf`. -/
theorem commitOk_ne3 {s : String} (hs : s ≠ "K_seaf") {a c y b : Bytes} {acts : List (LAction Action)}
    {tr : ExecTrace} : commitOk b ⟪a, c, ⟪pub s, y⟫⟫ acts tr :=
  fun _ e => absurd (pair_inj (triple_inj e).2.2).1 (pub_ne hs)

/-! ## Channels -/

theorem send_secure_ok : RuleInvF send_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.SndS σ.cid σ.A σ.B σ.m))) (by simp [send_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.cid σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, send_secure], fun tr' hle _ _ => ⟨?_, by simp [send_secure]⟩⟩
    intro c hc
    simp only [send_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem receive_secure_ok : RuleInvF receive_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [receive_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.cid σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, receive_secure], fun tr' hle _ _ => ⟨?_, by simp [receive_secure]⟩⟩
    intro c hc
    simp only [receive_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem secureChannel_compromised_in_ok : RuleInvF secureChannel_compromised_in pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In ⟪σ.cid, σ.A, σ.B, σ.x⟫)) (by simp [secureChannel_compromised_in])
    simp only [Prem.fact, stateInv_In] at h1
    obtain ⟨hc, -, -, hx⟩ := quad_args_pub h1
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [secureChannel_compromised_in]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [secureChannel_compromised_in, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact fun k e => absurd e (pubsc_ne _ _)
      · trivial
    · intro c hc'
      simp only [secureChannel_compromised_in, List.mem_singleton] at hc'
      subst hc'
      exact chanOk_of_pub (pub_later hle hc) (pub_later hle hx)⟩

theorem secureChannel_compromised_out_ok : RuleInvF secureChannel_compromised_out pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : chanOk σ.cid σ.B σ.m tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_out, List.mem_singleton] at ha
    subst ha
    exact fun k e => absurd e (pubsc_ne _ _)
  · intro o ho
    simp only [secureChannel_compromised_out, List.mem_singleton] at ho
    subst ho
    exact pair_pub (pub_later hle h1.1) (h1.2.2.1 tr' hle
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_out])⟩)⟩

/-! ## Initialisation and subscriptions -/

theorem init_servNet_ok : RuleInvF init_servNet pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_servNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [init_servNet, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact pair_pub (pub_publishable _ _) (pub_label h0'.1 h0'.2.1)
  · intro o ho
    simp only [init_servNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    exact pair_pub (pub_publishable _ _) (pub_label h0'.1 h0'.2.1)⟩

theorem init_homeNet_ok : RuleInvF init_homeNet pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_homeNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    have hsk : (init_homeNet.sk_HN fr).Publishable tr' := pub_label h0'.1 h0'.2.1
    have hid : (init_homeNet.idHN fr).Publishable tr' := pub_label h1'.1 h1'.2.1
    have hp : (pk(init_homeNet.sk_HN fr)).Publishable tr' := by rw [hpk]; exact pk_publishable h0'.1
    intro c hc
    simp only [init_homeNet, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hid, hsk⟩
    · exact hp
  · intro o ho
    simp only [init_homeNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    exact pair_pub (pub_label h1'.1 h1'.2.1) (by rw [hpk]; exact pk_publishable h0'.1)⟩

theorem add_subscription_ok : RuleInvF add_subscription subL := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have hH := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [add_subscription])
  simp only [Prem.fact, stateInv_user] at hH
  have hH : σ.idHN.Publishable tr ∧ σ.sk_HN.Publishable tr := hH
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  have h2 := hfr 2 (by decide)
  simp only [subL, ite_true, ite_false, Nat.zero_ne_one, show (2 : Nat) ≠ 1 by decide] at h0 h1 h2
  have hp0 := (hpos 0 (by decide)).2
  have hp1 := (hpos 1 (by decide)).2
  have hp2 := (hpos 2 (by decide)).2
  have hlen : tr.length - add_subscription.nFresh + 3 = tr.length := by
    have hw : (freshAt (tr.length - add_subscription.nFresh + 2)).Invariant tr := by rw [← hp2]; exact h2.1
    have := freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ hw)
    simp only [add_subscription] at this ⊢
    omega
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [add_subscription]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [add_subscription, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨⟨_, hp0, hlen.symm⟩, _, _, rfl⟩
    · trivial
    · trivial
  · have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    have h2' := lift3 hle h2
    have hsub : subRel (add_subscription.supi fr) σ.idHN (add_subscription.k fr) (add_subscription.sqn_root fr)
        tr'.erase := by
      refine ⟨tr.length - add_subscription.nFresh + 0, hp0, hp1, hp2, ?_⟩
      rw [show tr.length - add_subscription.nFresh + 0 + 3 = tr.length by
        simp only [add_subscription] at hlen ⊢; omega]
      exact actionAt_of_loggedAt hlog (by simp [add_subscription])
    have hsqn : (add_subscription.sqn_root fr).Publishable tr' := pub_label h2'.1 h2'.2.1
    have hu : (add(pub "1", add_subscription.sqn_root fr)).Publishable tr' := app2_pub (pub_publishable _ _) hsqn
    intro c hc
    simp only [add_subscription, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨hsub, ⟨h1'.1, h1'.2.1, h1'.2.2, (hpos 1 (by decide)).1⟩, pub_label h0'.1 h0'.2.1, hsqn,
        pub_later hle hH.1⟩
    · exact ⟨hu, pub_publishable _ _⟩
    · exact ⟨hu, pub_publishable _ _⟩⟩

/-! ## Reveals -/

theorem reveal_Ltk_Sym_ok : RuleInvF reveal_Ltk_Sym pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [reveal_Ltk_Sym])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have hrev : revOk ⟪pub "k", σ.k⟫ ((reveal_Ltk_Sym.actions σ fr).map LAction.user) tr.erase := by
    intro k e
    obtain ⟨-, rfl⟩ := pair_inj e
    exact ⟨σ.supi, σ.idHN, σ.sqn_root, h1.1, by simp [reveal_Ltk_Sym]⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_Ltk_Sym], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_Ltk_Sym, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hrev
    · exact hrev
  · intro o ho
    simp only [reveal_Ltk_Sym, List.mem_singleton] at ho
    subst ho
    have hk := kOk_later hle h1.2.1
    refine pub_of_corrupt hk.1 ?_
    rw [hk.2.1]
    exact ⟨tr.length, σ.supi, actionAt_of_loggedAt hlog (by simp [reveal_Ltk_Sym])⟩⟩

theorem reveal_Ltk_Sqn_ok : RuleInvF reveal_Ltk_Sqn pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
      (by simp [reveal_Ltk_Sqn])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
    have hrev : ∀ acts, revOk ⟪pub "sqn", σ.sqn_root⟫ acts tr.erase := fun acts k e =>
      absurd e (pub_ne_tag (by decide) _ _)
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_Ltk_Sqn], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_Ltk_Sqn, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hrev _
      · exact hrev _
    · intro o ho
      simp only [reveal_Ltk_Sqn, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2.2.2.1⟩

theorem reveal_Ltk_supi_ok : RuleInvF reveal_Ltk_supi pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
      (by simp [reveal_Ltk_supi])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
    have hrev : ∀ acts, revOk ⟪pub "supi", σ.supi⟫ acts tr.erase := fun acts k e =>
      absurd e (pub_ne_tag (by decide) _ _)
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_Ltk_supi], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_Ltk_supi, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hrev _
      · exact hrev _
    · intro o ho
      simp only [reveal_Ltk_supi, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2.2.1⟩

theorem reveal_sk_HN_ok : RuleInvF reveal_sk_HN pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [reveal_sk_HN])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : σ.idHN.Publishable tr ∧ σ.sk_HN.Publishable tr := h1
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_sk_HN], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_sk_HN, List.mem_singleton] at ha
      subst ha
      exact fun k e => absurd e (pub_ne_tag (by decide) _ _)
    · intro o ho
      simp only [reveal_sk_HN, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2⟩

/-! ## Sequence numbers -/

theorem ue_sqn_increase_ok : RuleInvF ue_sqn_increase pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.Sqn σ.sqn_root σ.count)))
      (by simp [ue_sqn_increase])
    have h2 := hprems (Prem.linear (LFact.In σ.m)) (by simp [ue_sqn_increase])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.Sqn.Publishable tr ∧ σ.count.Publishable tr := h1
    refine ⟨by simp [eventInv_mkInstance, ue_sqn_increase, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [ue_sqn_increase]⟩⟩
    intro c hc
    simp only [ue_sqn_increase, List.mem_singleton] at hc
    subst hc
    exact ⟨app2_pub (pub_later hle h1.1) (pub_later hle h2), app2_pub (pub_later hle h1.2) (pub_later hle h2)⟩⟩

theorem hss_receive_authSync_ok : RuleInvF hss_receive_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sqn_HSS σ.supi σ.idHN σ.SqnHSS σ.sqn_root σ.count)))
      (by simp [hss_receive_authSync])
    have h2 := hprems (Prem.linear (LFact.In add(σ.count, σ.dif))) (by simp [hss_receive_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := h1
    have hdif := (union_args_pub h2).2
    refine ⟨by simp [eventInv_mkInstance, hss_receive_authSync, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [hss_receive_authSync]⟩⟩
    intro c hc
    simp only [hss_receive_authSync, List.mem_singleton] at hc
    subst hc
    exact ⟨app2_pub (pub_later hle h1.1) (pub_later hle hdif), pub_later hle h2⟩⟩

/-! ## The UE: attach request, synchronisation failure, key confirmation -/

theorem ue_send_attachReq_ok : RuleInvF ue_send_attachReq pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_send_attachReq])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.idHN σ.pk_HN))) (by simp [ue_send_attachReq])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.pk_HN.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, ue_send_attachReq, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_send_attachReq, List.mem_singleton] at hc
    subst hc
    exact ltkOk_later hle h1
  · intro o ho
    simp only [ue_send_attachReq, List.mem_singleton] at ho
    subst ho
    have h1' := ltkOk_later hle h1
    have h0 := lift3 hle (hfr 0 (by decide))
    have hR : (ue_send_attachReq.R fr).Publishable tr' := pub_label h0.1 h0.2.1
    exact pair_pub (app2_pub (pair_pub h1'.2.2.1 hR) (pub_later hle h2)) h1'.2.2.2.2⟩

theorem ue_receive_authReq_fail_freshness_send_sync_failure_ok :
    RuleInvF ue_receive_authReq_fail_freshness_send_sync_failure pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h2 := hprems (Prem.linear (LFact.user (Fact.Sqn_UE σ.supi σ.idHN σ.SqnUE σ.sqn_root σ.count)))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.RAND, ⟪xor(σ.SqnHSS, f5(σ.k, σ.RAND)),
      f1(σ.k, ⟪σ.SqnHSS, σ.RAND, pub "5G", σ.idSN⟫)⟫, pub "5G", σ.idSN⟫))
    (by simp [ue_receive_authReq_fail_freshness_send_sync_failure])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have h2 : σ.SqnUE.Publishable tr ∧ σ.count.Publishable tr := h2
  have hR : σ.RAND.Publishable tr := (triple_args_pub h3).1
  refine ⟨by simp [eventInv_mkInstance, ue_receive_authReq_fail_freshness_send_sync_failure, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at hc
    subst hc
    exact ⟨pub_later hle h2.1, pub_later hle h2.2⟩
  · intro o ho
    simp only [ue_receive_authReq_fail_freshness_send_sync_failure, List.mem_singleton] at ho
    subst ho
    show (⟪xor(σ.SqnUE, f5_star(σ.k, σ.RAND)), f1_star(σ.k, ⟪σ.SqnUE, σ.RAND⟫)⟫ : Bytes).Publishable tr'
    have hk := inv_later' hle h1.2.1.1
    have hR' := pub_later hle hR
    have hS := pub_later hle h2.1
    exact pair_pub (app2_pub hS (by rw [hf5s]; exact kfun_pub (by decide) hk hR'.1))
      (by rw [hf1s]; exact kfun_pub (by decide) hk (pair_inv hS.1 hR'.1))⟩

theorem ue_key_confirmation_ok : RuleInvF ue_key_confirmation pubL := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.tid σ.supi σ.idHN σ.k σ.sqn_root σ.idSN σ.K_seaf)))
    (by simp [ue_key_confirmation])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.K_seaf.Publishable tr := h1
  refine ⟨by simp [eventInv_mkInstance, ue_key_confirmation, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [ue_key_confirmation], ?_⟩⟩
  intro o ho
  simp only [ue_key_confirmation, List.mem_singleton] at ho
  subst ho
  exact app2_pub (pub_later hle h1) (pub_publishable _ _)⟩

/-! ## The SEAF and the HSS, after the MAC -/

theorem seaf_receive_attachReq_send_air_ok : RuleInvF seaf_receive_attachReq_send_air pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.SEAF σ.idSN σ.SNID))) (by simp [seaf_receive_attachReq_send_air])
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.conc_supi, σ.idHN⟫))
    (by simp [seaf_receive_attachReq_send_air])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : σ.SNID.Publishable tr := h1
  have h2 : (⟪σ.conc_supi, σ.idHN⟫ : Bytes).Publishable tr := h2
  obtain ⟨hcs, hid⟩ := pair_args_pub h2
  refine ⟨by simp [eventInv_mkInstance, seaf_receive_attachReq_send_air, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_attachReq_send_air]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1' := lift3 hle (hfr 1 (by decide))
  have htid : (seaf_receive_attachReq_send_air.tid fr).Publishable tr' := pub_label h0.1 h0.2.1
  have hcid : (seaf_receive_attachReq_send_air.cid fr).Publishable tr' := pub_label h1'.1 h1'.2.1
  intro c hc
  simp only [seaf_receive_attachReq_send_air, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨pub_later hle h1, pub_later hle hcs, pub_later hle hid, hcid⟩
  · exact chanOk_of_pub hcid (pair_pub (pub_publishable _ _) (pair_pub (pub_later hle h2) (pub_later hle h1)))⟩

theorem seaf_receive_authResp_send_ac_ok : RuleInvF seaf_receive_authResp_send_ac pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      (SHA256(σ.RES_star, σ.RAND)) σ.K_seaf σ.cid))) (by simp [seaf_receive_authResp_send_ac])
    have h2 := hprems (Prem.linear (LFact.In σ.RES_star)) (by simp [seaf_receive_authResp_send_ac])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    obtain ⟨hsn, hcs, hid, -, hK, hcid⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧
        σ.idHN.Publishable tr ∧ σ.RAND.Publishable tr ∧ σ.K_seaf.Publishable tr ∧ σ.cid.Publishable tr := h1
    refine ⟨by simp [eventInv_mkInstance, seaf_receive_authResp_send_ac, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_authResp_send_ac]⟩⟩
    intro c hc
    simp only [seaf_receive_authResp_send_ac, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact pub_later hle hK
    · exact chanOk_of_pub (pub_later hle hcid) (pub_later hle (pair_pub (pub_publishable _ _)
        (triple_pub h2 (pair_pub hcs hid) hsn)))⟩

theorem seaf_receive_syncFailure_send_authSync_ok : RuleInvF seaf_receive_syncFailure_send_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      σ.HXRES_star σ.K_seaf σ.cid))) (by simp [seaf_receive_syncFailure_send_authSync])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.SqnUEXorAKS, σ.MACS⟫))
      (by simp [seaf_receive_syncFailure_send_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    obtain ⟨-, -, -, hR, -, hcid⟩ : σ.SNID.Publishable tr ∧ σ.conc_supi.Publishable tr ∧
        σ.idHN.Publishable tr ∧ σ.RAND.Publishable tr ∧ σ.K_seaf.Publishable tr ∧ σ.cid.Publishable tr := h1
    refine ⟨by simp [eventInv_mkInstance, seaf_receive_syncFailure_send_authSync],
      fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_syncFailure_send_authSync]⟩⟩
    intro c hc
    simp only [seaf_receive_syncFailure_send_authSync, List.mem_singleton] at hc
    subst hc
    exact chanOk_of_pub (pub_later hle hcid) (pub_later hle (pair_pub (pub_publishable _ _) (pair_pub hR h2)))⟩

theorem hss_receive_ac_send_aca_ok : RuleInvF hss_receive_ac_send_aca pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_HSS σ.tid σ.idHN σ.supi σ.suci σ.idSN
      ⟪pub "5G", σ.idSN⟫ σ.k σ.Sqn σ.XRES_star σ.RAND σ.sqn_root σ.sk_HN σ.cid)))
      (by simp [hss_receive_ac_send_aca])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : σ.supi.Publishable tr ∧ σ.cid.Publishable tr := h1
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [hss_receive_ac_send_aca]⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [hss_receive_ac_send_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | trivial | exact commitOk_ne1 (by decide)
    · intro c hc
      simp only [hss_receive_ac_send_aca, List.mem_singleton] at hc
      subst hc
      exact chanOk_of_pub (pub_later hle h1.2)
        (pair_pub (pub_publishable _ _) (pair_pub (pub_publishable _ _) (pub_later hle h1.1)))⟩

theorem seaf_receive_aca_ok : RuleInvF seaf_receive_aca pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_SEAF σ.tid σ.idSN ⟪pub "5G", σ.idSN⟫
      σ.conc_supi σ.idHN σ.RAND σ.RES_star σ.K_seaf σ.cid))) (by simp [seaf_receive_aca])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : σ.K_seaf.Publishable tr := h1
    refine ⟨?_, fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [seaf_receive_aca, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | trivial | exact commitOk_ne1 (by decide)
    · intro c hc
      simp only [seaf_receive_aca, List.mem_singleton] at hc
      subst hc
      trivial
    · intro o ho
      simp only [seaf_receive_aca, List.mem_singleton] at ho
      subst ho
      exact app2_pub (pub_later hle h1) (pub_publishable _ _)⟩

theorem seaf_key_confirmation_check_ok : RuleInvF seaf_key_confirmation_check pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ _
    exact ⟨by simp [eventInv_mkInstance, seaf_key_confirmation_check, ActInv.inv],
      fun tr' _ _ _ => ⟨by simp [seaf_key_confirmation_check], by simp [seaf_key_confirmation_check]⟩⟩⟩

end «5G_aka_fix».BF
