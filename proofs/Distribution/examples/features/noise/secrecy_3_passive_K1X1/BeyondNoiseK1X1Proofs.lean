/-
  Beyond Tamarin (improvement item 20, D267): the eleven lemmas of
  `examples/features/noise/secrecy_3_passive_K1X1.spthy` that Tamarin does not decide within the
  corpus's limits (60 s, 4 GB; `results/replay.tsv` status `tamarin-timeout`), proven with the labels
  and invariants of `NoiseK1X1Proofs` (D81), without hypotheses (D70). They are listed in
  the historical `beyond.tsv` inventory with Tamarin's result under a longer limit; coverage counts in-scope lemmas
  only (D80), so it does not count them.

  The adversary is passive (`channel_send`/`channel_receive`): Tamarin must still explore every
  misdelivery of the honest messages and every order of the reveals, and the theory's tactic
  (written for Noise Explorer's oracle) does not close the search. In Lean the argument is the same
  as for the five responder lemmas that Tamarin verifies:

  * **Responder** (three lemmas): `resp_secret` of `NoiseK1X1Proofs` already states that the
    received secret is known only once the Diffie-Hellman part `dhR` of the responder's handshake
    is corrupt, a conjunction of three alternatives (`ee`: `e` or `re` revealed, `es`: `rs` or `e`,
    `se`: `re` or `s`). Each lemma names the reveals of one conjunct.
  * **Initiator** (eight lemmas): the initiator's secret `msg` (fresh in
    `Instrumentation_Initiator_3`) has the label `secL id` of its session: corrupt once a stored
    `HandshakeState_Initiator_2` of `id` has a corrupt `dhI` (`ee`: `e` or `re`; `se`: `s` or `re`;
    `es`: `rs` or `e`). The claim `Secret_K1X1_3_Initiator` of `Handshake_Initiator_Snd_3` records
    the state it consumed (the action invariant added to `NoiseK1X1Proofs` for these lemmas); a
    session's `HandshakeState_Initiator_2` is stored once (`same_HandshakeState_Initiator_2_0`,
    D82), so the corrupt state of the label is the claim's (`init_secret`).
-/
import Distribution.examples.features.noise.secrecy_3_passive_K1X1.Theory
import Distribution.examples.features.noise.secrecy_3_passive_K1X1.NoiseK1X1Proofs

open DY Tamarin
open Tamarin.Notation

namespace secrecy_3_passive_K1X1

namespace Proofs

/-- **The initiator's sent secret**: known only once the Diffie-Hellman part of its handshake
    (`ee`, `se`, `es` of its `e`, `s` and the responder's `re`, `rs`) is revealed. -/
theorem init_secret {tr : ExecTrace} (h : tr.Reachable transition) (hlin : Linear Action tr)
    {msg e me re peer : Bytes} {claim : Nat}
    (hc : ActionAt tr claim (LAction.user (Action.Secret_K1X1_3_Initiator e me re peer msg))) :
    (¬∃ attack, ActionAt tr attack (LAction.K msg : LAction Action)) ∨ (dhI e me re peer).IsCorrupt tr := by
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨-, -, -, hmi, id, hash, ck, k, e0, s0, hml, hst, rfl, rfl⟩ := act_inv hinv hc
  by_cases hK : ∃ attack, ActionAt trP.erase attack (LAction.K msg : LAction Action)
  · right
    obtain ⟨j, hj⟩ := hK
    obtain ⟨hmj, hcj⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hmj), ← label_trP (Bytes.wellFormed_of_invariant _ _ hmi),
      hml] at hcj
    obtain ⟨i2, hash', ck', k', e', re', s', rs', hi2, hdh⟩ := hcj
    obtain ⟨i3, hi3⟩ := Stored.later (prefix_erase_le trP claim) hst
    rw [hes_eq] at hi2 hi3
    have e2 := es_of_build_at trace_disjoint hi2
    have e3 := es_of_build_at trace_disjoint hi3
    obtain ⟨-, -, -, -, rfl, rfl, rfl, rfl⟩ := Fact.HandshakeState_Initiator_2.inj
      (entry_fact_eq (same_HandshakeState_Initiator_2_0 hes hl e2 e3) e2 e3)
    exact hdh
  · exact .inl hK

/-! ## The responder's lemmas: one conjunct of `dhR` each -/

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.2 with h2 | h2
    · exact .inr (.inr h2)
    · exact .inr (.inl h2)

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.1 with h2 | h2
    · exact .inr (.inr h2)
    · exact .inr (.inl h2)

theorem Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Responder_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases resp_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhR, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    exact .inr h1.1

/-! ## The initiator's lemmas: one conjunct of `dhI` each -/

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    exact .inr h1.2.1

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    exact .inr (.inl h1.2.1)

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.2 with h2 | h2
    · exact .inr (.inr h2)
    · exact .inr (.inl h2)

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    exact .inr h1.1

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    exact .inr (.inl h1.1)

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.2 with h2 | h2
    · exact .inr (.inr h2)
    · exact .inr (.inl (.inl h2))

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.1 with h2 | h2
    · exact .inr (.inl (.inr h2))
    · exact .inr (.inr h2)

theorem Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end_proof :
    Secrecy_K1X1_3_for_Initiator_unless_active_or_reveal_e_AnyTime_or_reveal_s_AnyTime_or_reveal_re_AnyTime_or_reveal_rs_AnyTime_end := by
  intro tr h hlin _ msg e me re peer claim hc
  rcases init_secret h hlin hc with h1 | h1
  · exact .inl h1
  · simp only [dhI, Label.isCorrupt_meet, Label.isCorrupt_join] at h1
    rcases h1.2.1 with h2 | h2
    · exact .inr (.inl (.inl (.inr h2)))
    · exact .inr (.inl (.inr h2))

end Proofs

end secrecy_3_passive_K1X1
