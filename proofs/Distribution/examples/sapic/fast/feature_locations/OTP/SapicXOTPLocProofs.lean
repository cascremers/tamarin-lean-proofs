/-
  Design document §14 item 31, §16 (D70): `unic` and `unic_2` of `examples/sapic/fast/feature-locations/OTP.spthy`, on Tamarin's translation of the
  processes, without hypotheses.

  `AskU(pw, fr)` is logged by the user's step after `new fr`, which consumes the linear state fact
  that the step of `new fr` stored. Two `AskU(pw, fr)` with the same fresh `fr` consume the fact of the
  same step of `new fr` (fresh values identify their step, `freshValue_inj₂`), and a linear fact is
  consumed once (`consumed_once`): the two events are one.

  `unic_2`: `Ask(pw, ch, fr, k)` is logged by the enclave after it received `<pw, fr>` on the private
  channel `cu` (it consumed the linear fact `Message(cu, <pw, fr>)`), which the user sent after
  `AskU(pw, fr)` (the server's `Message(pc, code)` carries a fresh `code`, no pair). Following each of
  the two events back to the step of `new fr` that generated `fr` gives the same step of `new fr`;
  forwards from it, each linear fact on the way (the user's state facts, the message, the enclave's
  `Let` and state facts) is consumed once, so the two chains are one.
-/
import Distribution.examples.sapic.fast.feature_locations.OTP.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.examples.sapic.Shared.SapicXKit

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR Tamarin.SapicX

namespace OTP

#tamarin_disjointness

#sapic_origin_kit

/-- The step of an `AskU(pw, fr)`: its event, the handle of its state fact, and the step of `new fr`
    that stored it. -/
theorem askU_step {es : List (Entry Fact Action)} (hes : ReachableE rules es) {t : Nat} {pw fr : Bytes}
    (ht : ActionAt (build es) t (LAction.user (Action.AskU pw fr))) :
    ∃ p σ hs u q, StepAt rules es p eventAskUpwfr_0_11111111111111111 σ hs ∧ t = p.length + eventAskUpwfr_0_11111111111111111.nFresh ∧
      (eventAskUpwfr_0_11111111111111111.instAt σ hs p.length).linear[0]? = some u ∧ u = q + newfr_0_1111111111111111.nFresh + 1 + 0 ∧
      fr = freshValue (q + 0) 32 := by
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes ht
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, newskV_0_, newpcchannel_0_1, newcuchannel_0_11, newpw_0_111, eventChancuchannel_0_1111, eventChanpcchannel_0_11111, outpw_0_111111, eventKeyskV_0_1111111, outpkskV_0_11111111, p_0_111111111, p_1_111111111, p_0_1111111111, userpcchannelcuchannelpw_0_11111111111, inpcchannelcode_0_111111111111, inpcchannelcode_1_111111111111, eventProvUcode_0_1111111111111, outcdecode_0_11111111111111, p_0_111111111111111, p_1_111111111111111, newfr_0_1111111111111111, outcuchannelpwfr_0_111111111111111111, outcuchannelpwfr_1_111111111111111111, p_0_1111111111111111111, p_0_11111111112, p_1_11111111112, p_0_111111111121, enclavepkskVcuchannelpw_0_1111111111211, newsharedk_0_11111111112111, eventSessionPpkskVsharedk_0_111111111121111, outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_1111111111211111, incdcode_0_11111111112111111, eventProvEdcdecdcode_0_111111111121111111, outdscodesencdcdecdcodesharedk_0_1111111111211111111, inskosenc_0_11111111112111111111, p_0_111111111121111111111, p_1_111111111121111111111, incuchannelpwfr_0_1111111111211111111111, incuchannelpwfr_1_1111111111211111111111, incypher_0_11111111112111111111111, eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111, outhpwhashsdecdskoskosencsharedksdeccyphersharedk_0_1111111111211111111111111, p_0_11111111112111111111111111, p_0_1111111111212, p_1_1111111111212, serverskVpcchannelpw_0_11111111112121, inshare_0_111111111121211, letcyphersigneddsharedshare_0_1111111111212111, letcyphersigneddsharedshare_1_1111111111212111, ifaencadeccypherskVpkskVcheckrepsignedloc_0_11111111112121111, ifaencadeccypherskVpkskVcheckrepsignedloc_1_11111111112121111, eventSessionVpkskVadeccypherskV_0_111111111121211111, newcode_0_1111111111212111111, outpcchannelcode_0_11111111112121111111, outpcchannelcode_1_11111111112121111111, insccypher_0_111111111121211111111, ifsdecdscodesccypheradeccypherskVcode_0_1111111111212111111111, ifsdecdscodesccypheradeccypherskVcode_1_1111111111212111111111, eventProvScode_0_11111111112121111111111, newkOTP_0_111111111121211111111111, outskosenckOTPadeccypherskV_0_1111111111212111111111111, p_0_11111111112121111111111111, p_1_11111111112121111111111111, newchallenge_0_111111111121211111111111111, eventChallchallengeadeccypherskV_0_1111111111212111111111111111, outsencchallengeadeccypherskV_0_11111111112121111111111111111, inhashed_0_111111111121211111111111111111, ifhashedhpwhashkOTPchallenge_0_1111111111212111111111111111111, ifhashedhpwhashkOTPchallenge_1_1111111111212111111111111111111, eventAcceptpwchallenge_0_11111111112121111111111111111111, p_0_111111111121211111111111111111111, p_0_11111111112121111111111111111112, p_0_11111111112121111111112, p_0_111111111121211112] at hm; done)
  simp only [eventAskUpwfr_0_11111111111111111, List.mem_singleton, Action.AskU.injEq] at hm
  obtain ⟨u, -, hu, hl0⟩ := prem0_linear hst rfl
  obtain ⟨q, σq, hsq, hstq, rfl, -, -, efr, -, -, -⟩ := origin_State_11111111111111111 hes hu
  refine ⟨p, σ, hs, _, q.length, hst, rfl, hl0, rfl, ?_⟩
  rw [hm.2, ← efr]
  dsimp only [newfr_0_1111111111111111.«fr.1»]
  exact freshVec_get _ _ 0 (by decide)

/-- **`unic`**: the two `AskU(pw, fr)` consume the state fact stored by the one step of `new fr` that
    generated `fr`. -/
theorem unic_proof : unic := by
  intro tr h hlin _ t1 t2 pw fr ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pa, σa, hsa, ua, qa, hsta, rfl, hla, rfl, efa⟩ := askU_step hes ha
  obtain ⟨pb, σb, hsb, ub, qb, hstb, rfl, hlb, rfl, efb⟩ := askU_step hes hb
  obtain ⟨hq, -⟩ := freshValue_inj₂ (efa.symm.trans efb)
  obtain rfl : qa = qb := by omega
  exact consumed_once hl hsta hstb hla hlb

theorem app_pair (xs : List Bytes) : Tamarin.app sig "pair" xs = node "pair" xs :=
  app_node_of_noRoot xs rfl rfl rfl rfl (by with_unfolding_all decide)

/-- The chain behind an `Ask(pw, ch, fr, k)`: the enclave's steps back to its receipt of `<pw, fr>` on
    `cu`, the user's steps back to `new fr`, and the handles that each step consumed. -/
theorem ask_chain {es : List (Entry Fact Action)} (hes : ReachableE rules es) {t : Nat} {pw ch fr k : Bytes}
    (ht : ActionAt (build es) t (LAction.user (Action.Ask pw ch fr k))) :
    ∃ (p1 p2 p3 p4 p5 p6 : List (Entry Fact Action)) (q : Nat)
      (σ1 : eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111.Vars) (hs1 : List Nat)
      (σ2 : incypher_0_11111111112111111111111.Vars) (hs2 : List Nat)
      (σ3 : incuchannelpwfr_1_1111111111211111111111.Vars) (hs3 : List Nat)
      (σ4 : incuchannelpwfr_0_1111111111211111111111.Vars) (hs4 : List Nat)
      (σ5 : outcuchannelpwfr_0_111111111111111111.Vars) (hs5 : List Nat)
      (σ6 : eventAskUpwfr_0_11111111111111111.Vars) (hs6 : List Nat),
      StepAt rules es p1 eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111 σ1 hs1 ∧ t = p1.length + eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111.nFresh ∧
      (eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111.instAt σ1 hs1 p1.length).linear[0]? =
        some (p2.length + incypher_0_11111111112111111111111.nFresh + 1 + 0) ∧
      StepAt rules es p2 incypher_0_11111111112111111111111 σ2 hs2 ∧
      (incypher_0_11111111112111111111111.instAt σ2 hs2 p2.length).linear[0]? =
        some (p3.length + incuchannelpwfr_1_1111111111211111111111.nFresh + 1 + 0) ∧
      StepAt rules es p3 incuchannelpwfr_1_1111111111211111111111 σ3 hs3 ∧
      (incuchannelpwfr_1_1111111111211111111111.instAt σ3 hs3 p3.length).linear[0]? =
        some (p4.length + incuchannelpwfr_0_1111111111211111111111.nFresh + 1 + 0) ∧
      StepAt rules es p4 incuchannelpwfr_0_1111111111211111111111 σ4 hs4 ∧
      (incuchannelpwfr_0_1111111111211111111111.instAt σ4 hs4 p4.length).linear[1]? =
        some (p5.length + outcuchannelpwfr_0_111111111111111111.nFresh + 1 + 0) ∧
      StepAt rules es p5 outcuchannelpwfr_0_111111111111111111 σ5 hs5 ∧
      (outcuchannelpwfr_0_111111111111111111.instAt σ5 hs5 p5.length).linear[0]? =
        some (p6.length + eventAskUpwfr_0_11111111111111111.nFresh + 1 + 0) ∧
      StepAt rules es p6 eventAskUpwfr_0_11111111111111111 σ6 hs6 ∧
      (eventAskUpwfr_0_11111111111111111.instAt σ6 hs6 p6.length).linear[0]? =
        some (q + newfr_0_1111111111111111.nFresh + 1 + 0) ∧
      fr = freshValue (q + 0) 32 := by
  obtain ⟨p1, r, σ1, hs1, hst1, rfl, hm⟩ := step_of trace_disjoint hes ht
  rcases mem_rules hst1.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ReportRule, Init, newskV_0_, newpcchannel_0_1, newcuchannel_0_11, newpw_0_111, eventChancuchannel_0_1111, eventChanpcchannel_0_11111, outpw_0_111111, eventKeyskV_0_1111111, outpkskV_0_11111111, p_0_111111111, p_1_111111111, p_0_1111111111, userpcchannelcuchannelpw_0_11111111111, inpcchannelcode_0_111111111111, inpcchannelcode_1_111111111111, eventProvUcode_0_1111111111111, outcdecode_0_11111111111111, p_0_111111111111111, p_1_111111111111111, newfr_0_1111111111111111, eventAskUpwfr_0_11111111111111111, outcuchannelpwfr_0_111111111111111111, outcuchannelpwfr_1_111111111111111111, p_0_1111111111111111111, p_0_11111111112, p_1_11111111112, p_0_111111111121, enclavepkskVcuchannelpw_0_1111111111211, newsharedk_0_11111111112111, eventSessionPpkskVsharedk_0_111111111121111, outsharedaencsharedkpkskVrepaencsharedkpkskVloc_0_1111111111211111, incdcode_0_11111111112111111, eventProvEdcdecdcode_0_111111111121111111, outdscodesencdcdecdcodesharedk_0_1111111111211111111, inskosenc_0_11111111112111111111, p_0_111111111121111111111, p_1_111111111121111111111, incuchannelpwfr_0_1111111111211111111111, incuchannelpwfr_1_1111111111211111111111, incypher_0_11111111112111111111111, outhpwhashsdecdskoskosencsharedksdeccyphersharedk_0_1111111111211111111111111, p_0_11111111112111111111111111, p_0_1111111111212, p_1_1111111111212, serverskVpcchannelpw_0_11111111112121, inshare_0_111111111121211, letcyphersigneddsharedshare_0_1111111111212111, letcyphersigneddsharedshare_1_1111111111212111, ifaencadeccypherskVpkskVcheckrepsignedloc_0_11111111112121111, ifaencadeccypherskVpkskVcheckrepsignedloc_1_11111111112121111, eventSessionVpkskVadeccypherskV_0_111111111121211111, newcode_0_1111111111212111111, outpcchannelcode_0_11111111112121111111, outpcchannelcode_1_11111111112121111111, insccypher_0_111111111121211111111, ifsdecdscodesccypheradeccypherskVcode_0_1111111111212111111111, ifsdecdscodesccypheradeccypherskVcode_1_1111111111212111111111, eventProvScode_0_11111111112121111111111, newkOTP_0_111111111121211111111111, outskosenckOTPadeccypherskV_0_1111111111212111111111111, p_0_11111111112121111111111111, p_1_11111111112121111111111111, newchallenge_0_111111111121211111111111111, eventChallchallengeadeccypherskV_0_1111111111212111111111111111, outsencchallengeadeccypherskV_0_11111111112121111111111111111, inhashed_0_111111111121211111111111111111, ifhashedhpwhashkOTPchallenge_0_1111111111212111111111111111111, ifhashedhpwhashkOTPchallenge_1_1111111111212111111111111111111, eventAcceptpwchallenge_0_11111111112121111111111111111111, p_0_111111111121211111111111111111111, p_0_11111111112121111111111111111112, p_0_11111111112121111111112, p_0_111111111121211112] at hm; done)
  simp only [eventAskpwsdeccyphersharedkfrsharedk_0_111111111121111111111111, List.mem_singleton, Action.Ask.injEq] at hm
  obtain ⟨u1, -, h1, l1⟩ := prem0_linear hst1 rfl
  obtain ⟨p2, σ2, hs2, hst2, rfl, -, -, -, -, -, -, -, -, f2⟩ := origin_State_111111111121111111111111 hes h1
  obtain ⟨u2, -, h2, l2⟩ := prem0_linear hst2 rfl
  obtain ⟨p3, σ3, hs3, hst3, rfl, -, -, -, -, -, -, -, f3⟩ := origin_State_11111111112111111111111 hes h2
  obtain ⟨u3, -, h3, l3⟩ := prem0_linear hst3 rfl
  obtain ⟨p4, σ4, hs4, hst4, rfl, x4, -, -, -, -, -, -, -⟩ := origin_Let_11111111112111111111111 hes h3
  obtain ⟨u4, -, h4, l4⟩ := prem1_linear hst4 rfl
  rcases origin_Message hes h4 with ⟨p5, σ5, hs5, hst5, rfl, -, x5⟩ | ⟨p5, σ5, hs5, hst5, rfl, -, x5⟩
  · obtain ⟨u5, -, h5, l5⟩ := prem0_linear hst5 rfl
    obtain ⟨p6, σ6, hs6, hst6, rfl, -, -, f6, -, -, -⟩ := origin_State_111111111111111111 hes h5
    obtain ⟨u6, -, h6, l6⟩ := prem0_linear hst6 rfl
    obtain ⟨q, σq, hsq, hstq, rfl, -, -, fq, -, -, -⟩ := origin_State_11111111111111111 hes h6
    refine ⟨p1, p2, p3, p4, p5, p6, q.length, σ1, hs1, σ2, hs2, σ3, hs3, σ4, hs4, σ5, hs5, σ6, hs6,
      hst1, rfl, l1, hst2, l2, hst3, l3, hst4, l4, hst5, l5, hst6, l6, ?_⟩
    have hfr := (pair_inj app_pair (x5.trans x4)).2
    rw [hm.2.2.1, ← f2, ← f3, ← hfr, ← f6, ← fq]
    dsimp only [newfr_0_1111111111111111.«fr.1»]
    exact freshVec_get _ _ 0 (by decide)
  · -- the server's `Message(pc, code)` carries its fresh `code`, no pair
    exfalso
    obtain ⟨u5, -, h5, -⟩ := prem0_linear hst5 rfl
    obtain ⟨p6, σ6, hs6, hst6, rfl, -, -, -, -, -, -, -, fc⟩ := origin_State_11111111112121111111 hes h5
    have hx := x5.trans x4
    have hcv : newcode_0_1111111111212111111.«code.3» (freshVec p6.length newcode_0_1111111111212111111.nFresh) =
        freshValue (p6.length + 0) 32 := by
      dsimp only [newcode_0_1111111111212111111.«code.3»]; exact freshVec_get _ _ 0 (by decide)
    rw [← fc, hcv] at hx
    simp only [Tamarin.tuple, app_pair] at hx
    have := congrArg (fun b => b.view? AppF) hx
    simp only [node_view, bytes_disjoint.app_rnd] at this
    cases this

/-- **`unic_2`**: both `Ask(pw, ch, fr, k)` go back to the same step of `new fr`; forwards from it, each
    linear fact is consumed once, so the two chains are one and the events coincide. -/
theorem unic_2_proof : unic_2 := by
  intro tr h hlin _ t1 t2 pw ch fr k ⟨ha, hb⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨a1, a2, a3, a4, a5, a6, qa, _, _, _, _, _, _, _, _, _, _, _, _, ha1, rfl, la1, ha2, la2, ha3, la3, ha4, la4,
    ha5, la5, ha6, la6, efa⟩ := ask_chain hes ha
  obtain ⟨b1, b2, b3, b4, b5, b6, qb, _, _, _, _, _, _, _, _, _, _, _, _, hb1, rfl, lb1, hb2, lb2, hb3, lb3, hb4, lb4,
    hb5, lb5, hb6, lb6, efb⟩ := ask_chain hes hb
  obtain ⟨hq, -⟩ := freshValue_inj₂ (efa.symm.trans efb)
  obtain rfl : qa = qb := by omega
  have e6 := consumed_once hl ha6 hb6 la6 lb6
  rw [show a6.length = b6.length by omega] at la5
  have e5 := consumed_once hl ha5 hb5 la5 lb5
  rw [show a5.length = b5.length by omega] at la4
  have e4 := consumed_once hl ha4 hb4 la4 lb4
  rw [show a4.length = b4.length by omega] at la3
  have e3 := consumed_once hl ha3 hb3 la3 lb3
  rw [show a3.length = b3.length by omega] at la2
  have e2 := consumed_once hl ha2 hb2 la2 lb2
  rw [show a2.length = b2.length by omega] at la1
  exact consumed_once hl ha1 hb1 la1 lb1

end OTP
