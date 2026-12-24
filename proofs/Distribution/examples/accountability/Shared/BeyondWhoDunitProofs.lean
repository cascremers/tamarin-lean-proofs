/-
  Beyond Tamarin (improvement item 20, D267): `acc_blamed_verif_nonempty` of
  `examples/accountability/masters-thesis-morio/WhoDunit.spthy` (and of its copy
  `examples/accountability/csf21-acc-unbounded/previous/whodunit.spthy`), a trace lemma into which
  Tamarin translates `lemma acc: blamed accounts for "…"`, on which Tamarin times out within the
  corpus's limits (`results/replay.tsv` status `tamarin-timeout`). Without hypotheses (D70); listed
  in the historical `beyond.tsv` inventory (coverage counts the lemmas that Tamarin decides, D80).

  The judge's process logs `event Unequal(sid); event Blame(sid, $x)`: in Tamarin's translation the
  step that logs `Blame` (`eventBlamesidx_0_11111112111211111121`) consumes the state that only the
  step logging `Unequal` stores (`origin_State_11111112111211111121` of the origin kit, D82), so a
  `Blame` comes after an `Unequal`.
-/
import Distribution.examples.accountability.Shared.SapicRWhoDunit
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace WhoDunit

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init p_0_ p_1_ P_0_1 newsid_0_11 newcSA_0_111 newcAJ_0_1111 newcSJ_0_11111
  inxy_0_111111 ifxy_0_1111111 ifxy_1_1111111 p_0_11111111 outpkskx_0_11111112 outpksky_0_111111121
  p_0_1111111211 p_0_11111112111 p_0_111111121111 S_0_1111111211111 inv_0_11111112111111
  outcSAsidvsigsidvskx_0_111111121111111 outcSAsidvsigsidvskx_1_111111121111111
  outcSAsidvsigsidvskx_2_111111121111111 outcSJsidvsigsidvskx_0_1111111211111111
  outcSJsidvsigsidvskx_1_1111111211111111 outcSJsidvsigsidvskx_2_1111111211111111 p_0_11111112111111111
  A_0_1111111211112 incSAsidsvsigs_0_11111112111121 incSAsidsvsigs_1_11111112111121
  incSAsidsvsigs_2_11111112111121 incSAsidsvsigs_3_11111112111121 ifverifysigssidvpkskxtrue_0_111111121111211
  ifverifysigssidvpkskxtrue_1_111111121111211 outcAJsidvsigssigsidvsky_0_1111111211112111
  outcAJsidvsigssigsidvsky_1_1111111211112111 outcAJsidvsigssigsidvsky_2_1111111211112111
  p_0_11111112111121111 p_0_1111111211112112 J_0_111111121112 incSJsidsvssigs_0_1111111211121
  incSJsidsvssigs_1_1111111211121 incSJsidsvssigs_2_1111111211121 incSJsidsvssigs_3_1111111211121
  incAJsidavasigssiga_0_11111112111211 incAJsidavasigssiga_1_11111112111211
  incAJsidavasigssiga_2_11111112111211 incAJsidavasigssiga_3_11111112111211
  ifverifysigssidvspkskxtrue_0_111111121112111 ifverifysigssidvspkskxtrue_1_111111121112111
  ifverifysigssidvapkskxtrue_0_1111111211121111 ifverifysigssidvapkskxtrue_1_1111111211121111
  ifverifysigasidvapkskytrue_0_11111112111211111 ifverifysigasidvapkskytrue_1_11111112111211111
  ifvsva_0_111111121112111111 ifvsva_1_111111121112111111 eventEqualsid_0_1111111211121111111
  p_0_11111112111211111111 eventUnequalsid_0_1111111211121111112 eventBlamesidx_0_11111112111211111121
  p_0_111111121112111111211 p_0_111111121112111112 p_0_11111112111211112 p_0_1111111211121112 p_0_11111112112
  p_1_11111112112 Adv_0_111111121121 inccorruptp_0_1111111211211 inccorruptp_1_1111111211211
  inccorruptp_2_1111111211211 inccorruptp_3_1111111211211 eventCorruptedp_0_11111112112111
  ifpx_0_111111121121111 ifpx_1_111111121121111 outcskpsidcSAcSJ_0_1111111211211111
  outcskpsidcSAcSJ_1_1111111211211111 outcskpsidcSAcSJ_2_1111111211211111 p_0_11111112112111111
  ifpy_0_1111111211211112 ifpy_1_1111111211211112 outcskpsidcSAcAJ_0_11111112112111121
  outcskpsidcSAcAJ_1_11111112112111121 outcskpsidcSAcAJ_2_11111112112111121 p_0_111111121121111211
  p_0_11111112112111122

theorem acc_blamed_verif_nonempty_proof : acc_blamed_verif_nonempty := by
  intro tr hr _ _ x sid i hi hn
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes hi
  rule_cases mem_rules hB.mem at haB
  obtain ⟨u, hu1, hu, -⟩ := step_prem hB 0 rfl
  obtain ⟨pU, σU, hsU, hU, rfl, -⟩ := origin_State_11111112111211111121 hes hu
  exact hn ⟨_, _, step_act trace_disjoint hU 0 rfl⟩

end WhoDunit
