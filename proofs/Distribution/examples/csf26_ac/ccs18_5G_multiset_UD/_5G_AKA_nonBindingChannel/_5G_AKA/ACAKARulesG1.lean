/-
  Design document §14 item 38 (D204, D205): `Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/AKAPrintedRulesG1.lean` ported to
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`, the copy of 5G AKA whose
  multiset union is the user-defined AC symbol `add` (`scripts/port_ac_multiset.py`; the label theory for
  user multisets, `TamarinDyLean/ProtocolProofs/ACLabels.lean`, and the `_ac` proof setup, `TamarinDyLean/ProtocolProofs/ACProofSetup.lean`,
  in place of `KnownEqs`). The original's description follows.
-/
/-
  Design document §16: the rule obligations of group G1 (channels, initialisation, reveals, sequence
  numbers) for the invariant of `Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/AKAPrintedInvSetup.lean` (5G AKA, printed copy).
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAInvSetup

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

/-! ## Helpers of group G1 -/

theorem g1_app_add (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
  app_acN' sig_multiset (by decide) (by decide) (by decide) sig_ac rfl (by decide) args

theorem g1_union2 (a b : Bytes) : add(a, b) = (mkUnionN "add") [a, b] := 
  g1_app_add [a, b]

theorem g1_hpk (x : Bytes) : pk(x) = node "pk" [x] :=
  app_reservedAC sig_knownAC (by simp [Semantics.Signature.dhSyms, sig_multiset, sig_dh, sig_xor]) (by decide) (by decide)

/-- A value whose label is corrupt now is publishable. -/
theorem g1_pub_of_corrupt {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hc : (x.label tr).IsCorrupt tr.erase) :
    x.Publishable tr :=
  ⟨hi, fun _ hle _ => (x.label tr).isCorrupt_mono _ _ hle hc⟩

theorem g1_union_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (add(a, b)).Publishable tr := by
  rw [g1_union2]
  exact mkUnionN_publishable (by decide) (by decide) (by decide) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)

theorem g1_union_args_pub {a b : Bytes} {tr : ProofTrace} (h : (add(a, b)).Publishable tr) :
    a.Publishable tr ∧ b.Publishable tr := by
  rw [g1_union2] at h
  exact ⟨mkUnionN_args_publishable (by decide) (by decide) (by decide) h a (by simp), mkUnionN_args_publishable (by decide) (by decide) (by decide) h b (by simp)⟩

/-- Tuples with different tags differ. -/
theorem g1_tag_ne {s t : String} (hst : s ≠ t) {b b' : Bytes} {r r' : List Bytes}
    (h : tuple sig (pub s :: b :: r) = tuple sig (pub t :: b' :: r')) : False :=
  pub_ne hst (tuple_head h)

/-- An `ac` message that is publishable has a publishable `RES_star`. -/
theorem g1_ac_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) :
    ∀ r s n, m = ⟪pub "ac", ⟪r, s, n⟫⟫ → r.Publishable tr := by
  intro r s n e
  subst e
  have h1 := tuple_args_publishableAC sig_knownAC rfl hm (by simp) ⟪r, s, n⟫ (by simp)
  exact tuple_args_publishableAC sig_knownAC rfl h1 (by simp) r (by simp)

/-- An `aia` message that is publishable has a publishable `RAND` and `AUTN`. -/
theorem g1_aia_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) :
    ∀ R HX K AU, m = ⟪pub "aia", ⟪R, HX, K, AU⟫⟫ → R.Publishable tr ∧ AU.Publishable tr := by
  intro R HX K AU e
  subst e
  have h1 := tuple_args_publishableAC sig_knownAC rfl hm (by simp) ⟪R, HX, K, AU⟫ (by simp)
  exact ⟨tuple_args_publishableAC sig_knownAC rfl h1 (by simp) R (by simp),
    tuple_args_publishableAC sig_knownAC rfl h1 (by simp) AU (by simp)⟩

/-- An `air` message that is publishable has a publishable content. -/
theorem g1_air_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) :
    ∀ x, m = ⟪pub "air", x⟫ → x.Publishable tr := by
  intro x e
  subst e
  exact tuple_args_publishableAC sig_knownAC rfl hm (by simp) x (by simp)

/-- The parts of a publishable channel message are publishable. -/
theorem g1_pubParts_of_pub {m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) : pubParts m tr :=
  ⟨g1_ac_pub hm, g1_aia_pub hm, g1_air_pub hm⟩

/-- A reveal of something other than a subscriber key, SUPI or home network key. -/
theorem g1_revOk_other {X t : Bytes} {acts : List (LAction Action)} {tr : ExecTrace}
    (hk : ∀ k, t ≠ ⟪pub "k", k⟫) (hs : ∀ s, t ≠ ⟪pub "supi", s⟫) (hsk : ∀ sk, t ≠ ⟪pub "skHN", sk⟫) :
    revOk X t acts tr :=
  ⟨fun k e => absurd e (hk k), fun s e => absurd e (hs s), fun sk e => absurd e (hsk sk)⟩

theorem g1_pubsc_ne (s : String) (x : Bytes) : pub "secureChannel" ≠ ⟪pub s, x⟫ :=
  fun e => pair_ne_pub _ _ _ e.symm

/-- `<tag, x>` differs from `<tag', y>` for different tags. -/
theorem g1_pair_tag_ne {s t : String} (hst : s ≠ t) (x y : Bytes) : (⟪pub s, x⟫ : Bytes) ≠ ⟪pub t, y⟫ :=
  fun e => g1_tag_ne hst (r := []) (r' := []) e

theorem g1_pair_inj {a b c d : Bytes} (h : (⟪a, b⟫ : Bytes) = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj_of_free pair_free (xs := [a, b]) (ys := [c, d]) (by simp) h
  simpa using this

/-- A publishable message in a secure channel that is neither `aia` nor `aca`. -/
theorem g1_chanOk_of_pub {A B m : Bytes} {tr : ProofTrace} (hm : m.Publishable tr)
    (haia : ∀ R HX K AU, m ≠ ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) (haca : ∀ s, m ≠ ⟪pub "aca", ⟪pub "confirm", s⟫⟫) :
    chanOk A B m tr :=
  ⟨hm.1, fun _ hle _ => Bytes.Publishable.mono_fast _ _ _ hle hm, g1_pubParts_of_pub hm,
    .inr ⟨fun R HX K AU e => absurd e (haia R HX K AU), fun s e => absurd e (haca s)⟩⟩

/-! ## Channels -/

theorem send_secure_ok : RuleInvF send_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.SndS σ.A σ.B σ.m))) (by simp [send_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.A σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, send_secure], fun tr' hle _ _ => ⟨?_, by simp [send_secure]⟩⟩
    intro c hc
    simp only [send_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem receive_secure_ok : RuleInvF receive_secure pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.A σ.B σ.m))) (by simp [receive_secure])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : chanOk σ.A σ.B σ.m tr := h1
    refine ⟨by simp [eventInv_mkInstance, receive_secure], fun tr' hle _ _ => ⟨?_, by simp [receive_secure]⟩⟩
    intro c hc
    simp only [receive_secure, List.mem_singleton] at hc
    subst hc
    exact chanOk_later hle h1⟩

theorem secureChannel_compromised_in_ok : RuleInvF secureChannel_compromised_in pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.A, σ.B, σ.x⟫)) (by simp [secureChannel_compromised_in])
  simp only [Prem.fact, stateInv_In] at h1
  have hx := tuple_args_publishableAC sig_knownAC rfl h1 (by simp) σ.x (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, by simp [secureChannel_compromised_in]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_in, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact g1_revOk_other (g1_pubsc_ne _) (g1_pubsc_ne _) (g1_pubsc_ne _)
    · trivial
  · intro c hc
    simp only [secureChannel_compromised_in, List.mem_singleton] at hc
    subst hc
    have hx' := pub_later hle hx
    exact ⟨hx'.1, fun tr'' hle' _ => pub_later hle' hx', g1_pubParts_of_pub hx',
      .inl ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_in])⟩⟩⟩

theorem secureChannel_compromised_out_ok : RuleInvF secureChannel_compromised_out pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : chanOk σ.A σ.B σ.m tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [secureChannel_compromised_out, List.mem_singleton] at ha
    subst ha
    exact g1_revOk_other (g1_pubsc_ne _) (g1_pubsc_ne _) (g1_pubsc_ne _)
  · intro o ho
    simp only [secureChannel_compromised_out, List.mem_singleton] at ho
    subst ho
    exact h1.2.1 tr' hle ⟨tr.length, actionAt_of_loggedAt hlog (by simp [secureChannel_compromised_out])⟩⟩

/-! ## Initialisation -/

theorem init_servNet_ok : RuleInvF init_servNet pubL := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  have h0 := hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_servNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [init_servNet, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    exact ⟨rfl, pub_label h0'.1 h0'.2.1⟩
  · intro o ho
    simp only [init_servNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨pub_publishable _ _, pub_label h0'.1 h0'.2.1⟩⟩

theorem init_homeNet_ok : RuleInvF init_homeNet homeL := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  simp only [homeL, ite_true, Nat.one_ne_zero, ite_false] at h0 h1
  have hk : hnKey (init_homeNet.idHN fr) (init_homeNet.sk_HN fr) :=
    ⟨tr.length - init_homeNet.nFresh + 0, (hpos 0 (by decide)).2, (hpos 1 (by decide)).2⟩
  refine ⟨by simp [eventInv_mkInstance, init_homeNet, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    have hsk : skOk (init_homeNet.sk_HN fr) tr' := ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩
    have hid : (init_homeNet.idHN fr).Publishable tr' := pub_label h1'.1 h1'.2.1
    intro c hc
    simp only [init_homeNet, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hk, hsk, hid⟩
    · exact ⟨_, rfl, hk, hsk, hid⟩
  · intro o ho
    simp only [init_homeNet, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    have h1' := lift3 hle h1
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨pub_label h1'.1 h1'.2.1, ?_⟩
    rw [g1_hpk]
    exact pk_publishable h0'.1⟩

theorem add_subscription_ok : RuleInvF add_subscription subL := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have hH := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [add_subscription])
  simp only [Prem.fact, stateInv_user] at hH
  have hH : hnKey σ.idHN σ.sk_HN ∧ skOk σ.sk_HN tr ∧ σ.idHN.Publishable tr := hH
  have h0 := hfr 0 (by decide)
  have h1 := hfr 1 (by decide)
  have h2 := hfr 2 (by decide)
  simp only [subL, ite_true, Nat.one_ne_zero, ite_false, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide] at h0 h1 h2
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
    rcases ha with rfl | rfl
    · exact ⟨⟨_, hp0, hlen.symm⟩, _, rfl⟩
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
    have hu : (add(pub "1", add_subscription.sqn_root fr)).Publishable tr' :=
      g1_union_pub (pub_publishable _ _) hsqn
    intro c hc
    simp only [add_subscription, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨hsub, ⟨h1'.1, h1'.2.1, h1'.2.2, (hpos 1 (by decide)).1⟩,
        ⟨h0'.1, h0'.2.1, h0'.2.2, (hpos 0 (by decide)).1⟩, hsqn, pub_later hle hH.2.2⟩
    · exact ⟨hu, pub_publishable _ _⟩
    · exact ⟨hu, pub_publishable _ _⟩⟩

/-! ## Reveals -/

theorem reveal_Ltk_Sym_ok : RuleInvF reveal_Ltk_Sym pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [reveal_Ltk_Sym])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have hrev : ∀ X, revOk X ⟪pub "k", σ.k⟫
      ((reveal_Ltk_Sym.actions σ fr).map LAction.user) tr.erase := by
    intro X
    refine ⟨fun k e => ?_, fun s e => absurd e (g1_pair_tag_ne (by decide) _ _),
      fun sk e => absurd e (g1_pair_tag_ne (by decide) _ _)⟩
    obtain ⟨-, rfl⟩ := g1_pair_inj e
    exact ⟨σ.supi, σ.idHN, σ.sqn_root, h1.1, by simp [reveal_Ltk_Sym], by simp [reveal_Ltk_Sym]⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_Ltk_Sym], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_Ltk_Sym, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hrev _
    · exact hrev _
  · intro o ho
    simp only [reveal_Ltk_Sym, List.mem_singleton] at ho
    subst ho
    have hk := kOk_later hle h1.2.1
    refine g1_pub_of_corrupt hk.1 ?_
    rw [hk.2.1]
    exact ⟨tr.length, σ.supi, actionAt_of_loggedAt hlog (by simp [reveal_Ltk_Sym])⟩⟩

theorem reveal_Ltk_Sqn_ok : RuleInvF reveal_Ltk_Sqn pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
      (by simp [reveal_Ltk_Sqn])
    simp only [Prem.fact, stateInv_user] at h1
    have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
    have hrev : ∀ X acts, revOk X ⟪pub "sqn", σ.sqn_root⟫ acts tr.erase := fun X acts =>
      g1_revOk_other (fun k => g1_pair_tag_ne (by decide) _ _) (fun s => g1_pair_tag_ne (by decide) _ _)
        (fun sk => g1_pair_tag_ne (by decide) _ _)
    refine ⟨?_, fun tr' hle _ _ => ⟨by simp [reveal_Ltk_Sqn], ?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [reveal_Ltk_Sqn, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hrev _ _
      · exact hrev _ _
    · intro o ho
      simp only [reveal_Ltk_Sqn, List.mem_singleton] at ho
      subst ho
      exact pub_later hle h1.2.2.2.1⟩

theorem reveal_Ltk_supi_ok : RuleInvF reveal_Ltk_supi pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_Sym σ.supi σ.idHN σ.k σ.sqn_root)))
    (by simp [reveal_Ltk_supi])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ltkOk σ.supi σ.idHN σ.k σ.sqn_root tr := h1
  have hrev : ∀ X, revOk X ⟪pub "supi", σ.supi⟫
      ((reveal_Ltk_supi.actions σ fr).map LAction.user) tr.erase := by
    intro X
    refine ⟨fun k e => absurd e (g1_pair_tag_ne (by decide) _ _), fun s e => ?_,
      fun sk e => absurd e (g1_pair_tag_ne (by decide) _ _)⟩
    obtain ⟨-, rfl⟩ := g1_pair_inj e
    exact ⟨σ.idHN, σ.k, σ.sqn_root, h1.1, by simp [reveal_Ltk_supi], by simp [reveal_Ltk_supi]⟩
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_Ltk_supi], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_Ltk_supi, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hrev _
    · exact hrev _
  · intro o ho
    simp only [reveal_Ltk_supi, List.mem_singleton] at ho
    subst ho
    have hs := supiOk_later hle h1.2.2.1
    refine g1_pub_of_corrupt hs.1 ?_
    rw [hs.2.1]
    exact .inl ⟨tr.length, σ.supi, actionAt_of_loggedAt hlog (by simp [reveal_Ltk_supi])⟩⟩

theorem reveal_sk_HN_ok : RuleInvF reveal_sk_HN pubL := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.HSS σ.idHN σ.sk_HN))) (by simp [reveal_sk_HN])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : hnKey σ.idHN σ.sk_HN ∧ skOk σ.sk_HN tr ∧ σ.idHN.Publishable tr := h1
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reveal_sk_HN], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reveal_sk_HN, List.mem_singleton] at ha
    subst ha
    refine ⟨fun k e => absurd e (g1_pair_tag_ne (by decide) _ _),
      fun s e => absurd e (g1_pair_tag_ne (by decide) _ _), fun sk e => ?_⟩
    obtain ⟨-, rfl⟩ := g1_pair_inj e
    exact h1.1
  · intro o ho
    simp only [reveal_sk_HN, List.mem_singleton] at ho
    subst ho
    have hs := skOk_later hle h1.2.1
    refine g1_pub_of_corrupt hs.1 ?_
    rw [hs.2.1]
    exact ⟨tr.length, σ.idHN, actionAt_of_loggedAt hlog (by simp [reveal_sk_HN])⟩⟩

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
    refine ⟨by simp [eventInv_mkInstance, ue_sqn_increase, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ue_sqn_increase]⟩⟩
    intro c hc
    simp only [ue_sqn_increase, List.mem_singleton] at hc
    subst hc
    exact ⟨g1_union_pub (pub_later hle h1.1) (pub_later hle h2), g1_union_pub (pub_later hle h1.2) (pub_later hle h2)⟩⟩

theorem hss_receive_authSync_ok : RuleInvF hss_receive_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Sqn_HSS σ.supi σ.idHN σ.SqnHSS σ.sqn_root σ.count)))
      (by simp [hss_receive_authSync])
    have h2 := hprems (Prem.linear (LFact.In add(σ.count, σ.dif))) (by simp [hss_receive_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have h1 : σ.SqnHSS.Publishable tr ∧ σ.count.Publishable tr := h1
    have hdif := (g1_union_args_pub h2).2
    refine ⟨by simp [eventInv_mkInstance, hss_receive_authSync, ActInv.inv],
      fun tr' hle _ _ => ⟨?_, by simp [hss_receive_authSync]⟩⟩
    intro c hc
    simp only [hss_receive_authSync, List.mem_singleton] at hc
    subst hc
    exact ⟨g1_union_pub (pub_later hle h1.1) (pub_later hle hdif), pub_later hle h2⟩⟩

theorem seaf_receive_syncFailure_send_authSync_ok : RuleInvF seaf_receive_syncFailure_send_authSync pubL :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SEAF σ.tid σ.idSN σ.SNID σ.conc_supi σ.idHN σ.RAND
      σ.HXRES_star σ.K_seaf))) (by simp [seaf_receive_syncFailure_send_authSync])
    have h2 := hprems (Prem.linear (LFact.In ⟪σ.SqnUEXorAKS, σ.MACS⟫))
      (by simp [seaf_receive_syncFailure_send_authSync])
    simp only [Prem.fact, stateInv_user] at h1
    simp only [Prem.fact, stateInv_In] at h2
    have hR : σ.RAND.Publishable tr := h1.2.2.2.2.1
    have ha := tuple_args_publishableAC sig_knownAC rfl h2 (by simp) σ.SqnUEXorAKS (by simp)
    have hb := tuple_args_publishableAC sig_knownAC rfl h2 (by simp) σ.MACS (by simp)
    refine ⟨by simp [eventInv_mkInstance, seaf_receive_syncFailure_send_authSync],
      fun tr' hle _ _ => ⟨?_, by simp [seaf_receive_syncFailure_send_authSync]⟩⟩
    intro c hc
    simp only [seaf_receive_syncFailure_send_authSync, List.mem_singleton] at hc
    subst hc
    have hm : (⟪pub "resync", σ.RAND, σ.SqnUEXorAKS, σ.MACS⟫ : Bytes).Publishable tr' := by
      refine tuple_pub (by simp) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, pub_later hle hR, pub_later hle ha, pub_later hle hb⟩
    exact g1_chanOk_of_pub hm (fun R HX K AU e => g1_tag_ne (by decide) e)
      (fun s e => g1_tag_ne (by decide) e)⟩

end «5G_aka»
