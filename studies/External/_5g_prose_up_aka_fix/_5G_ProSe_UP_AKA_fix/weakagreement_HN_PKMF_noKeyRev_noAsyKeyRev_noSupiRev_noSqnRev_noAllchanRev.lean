import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.Path

namespace UP_5G_Prose_authentication_protocol.weakagreement_HN_PKMF_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
open Tamarin.Semantics TupleTags UP_5G_Prose_authentication_protocol.Path

set_option maxHeartbeats 6000000

theorem proof : UP_5G_Prose_authentication_protocol.weakagreement_HN_PKMF_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev := by
  intro tr adm θ _ msg_a _ msg_b _ msg_t _ time_i event
  obtain ⟨ep,impossible,_⟩ := Theory.taggedEmission adm.1 signature event
    [⟨2, [.left], "HN"⟩, ⟨2, [.right, .left], "PKMF"⟩]
    (by
      intro tag member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · change some (field [.left] (cls (pair (lit "HN") (pair (lit "PKMF") msg_t)))) = some (cls (lit "HN"))
        simp only [field,fstPair,sndPair]
      · change some (field [.right, .left] (cls (pair (lit "HN") (pair (lit "PKMF") msg_t)))) = some (cls (lit "PKMF"))
        simp only [field,fstPair,sndPair])
  change ep ∈ [] at impossible
  contradiction

#tamarin_check_axioms proof
end UP_5G_Prose_authentication_protocol.weakagreement_HN_PKMF_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev_noAllchanRev
