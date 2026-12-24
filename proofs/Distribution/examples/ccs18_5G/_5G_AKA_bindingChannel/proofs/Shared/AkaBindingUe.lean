import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs.Shared.AkaBindingExport

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»
namespace BB

/-- **`injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev`**, given `sqn_ue_unique` (proven in
    `AKABindPrintedSourcesProofs.lean`; the lemma's module combines them): the UE checked `f1(K_seaf, 'SEAF')`, which a
    SEAF made with that `K_seaf` (`confOk`; or `K_seaf` is known); that SEAF's `K_seaf` is an HSS session's (or
    was injected, then known: `kseaf_known`), for the UE's key, serving network and home network, and the SUPI
    it received in `aca` is the session's (the binding channel, `Orig.aca_bind`), the UE's; one key
    confirmation per `K_seaf` (`ue_conf_unique`). -/
theorem L2_core (huniq : sqn_ue_unique) : injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev := by
  intro tr h hlin hres a b t i hi
  have hu := huniq tr h hlin hres
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have toB : ∀ {q : Nat} {x : LAction Action}, ActionAt trP.erase q x → ActionAt (build es) q x := by
    intro q x hx; rw [← hes_eq]; exact hx
  have ofE : ∀ {q : Nat} {ri : RuleInstance Action} {x : LAction Action}, es[q]? = some (.ev ri) →
      x ∈ ri.actions → ActionAt trP.erase q x := by
    intro q ri x hq hm; rw [hes_eq]; exact (actionAt_build hd es q _).2 ⟨ri, hq, hm⟩
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : confOk a b ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i) := hinvc
  obtain ⟨⟨k, R, S, idHN, sqn, rfl, hsub, hk, huN, hH⟩, hA, hB, hcase⟩ := hok t rfl
  -- one key confirmation per `K_seaf`
  have hone : ¬∃ a2 b2 i2, ActionAt trP.erase i2
      (LAction.user (Action.CommitConf a2 b2 ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", kseafF k R b S⟫⟫)) ∧
      ¬i2 = i := by
    rintro ⟨a2, b2, i2, hi2, hne⟩
    exact hne (ue_conf_unique hinv hd hes hl hes_eq (by rw [← hes_eq]; exact hu) (toB hi) (toB hi2)).symm
  rcases hcase with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨X, key, r, hr, hX⟩ | ⟨j, sn, s, hj⟩
  · exact .inr ⟨X, r, act_full hr, ri, hri, hX⟩
  · exact .inl (.inr ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  have hji := act_lt hj
  have hj' := act_full hj
  -- the SEAF's step behind the `Running`
  obtain ⟨ri0, hri0, hmem0⟩ := (actionAt_build hd es j _).1 (toB hj')
  obtain ⟨pre0, r0, σ0, hs0, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri0 hmem0
  bb_act_origin hact <;> bb_tag_simp hact
  obtain ⟨rfl, rfl, eK0⟩ := hact
  rcases Orig.aca_bind hes hl hstep with ⟨q, rq, R', HX', AU', hq, -, hm⟩ |
      ⟨p6, σ6, hs6, s6, eK6, hn6, sn6, ⟨u, hu6⟩, hcase2⟩
  · -- an injected `aia` with the UE's `K_seaf`: it is known
    have hc := injected_key hinv (ofE hq hm)
    rw [← eK0] at hc
    rcases kseaf_known hinv (subRel_prefix hsub) (kOk_later (Trace.prefix_le trP i) hk) huN hc with
      ⟨r, hr⟩ | ⟨r, hr, -⟩
    · exact .inr ⟨b, r, hr, ri, hri, hB⟩
    · exact .inl (.inr ⟨a, k, r, hr, ri, hri, hA⟩)
  · have hltk : ltkOk σ6.supi σ6.idHN σ6.k σ6.sqn_root trP := stored_es hinv hes_eq hu6
    have e6 : kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
        σ6.idSN (union(pub "1", σ6.SqnHSS)) = kseafF k R b S := eK6.symm.trans eK0.symm
    obtain ⟨rfl, -, esn, -⟩ := kseafF_inj e6
    obtain ⟨esu, ehn⟩ := subRel_unique hinv hltk.1 (subRel_prefix hsub)
    rcases hcase2 with ⟨q, rq, hq, hm⟩ | ⟨q, rq, hq, hm⟩ | hsupi
    · rw [← hn6, ehn] at hm
      exact .inr ⟨idHN, q, ofE hq hm, ri, hri, hH⟩
    · rw [← sn6, esn] at hm
      exact .inr ⟨b, q, ofE hq hm, ri, hri, hB⟩
    · have e1 : σ0.idSN = b := sn6.symm.trans esn
      have e2 : σ0.supi = a := hsupi.symm.trans esu
      rw [e1, e2] at hj'
      exact .inl (.inl ⟨_, ⟨hj', hji⟩, hone⟩)

end BB
end «5G_aka»
