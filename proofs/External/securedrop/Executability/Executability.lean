import External.securedrop.Executability.Exchange

namespace SecureDrop.Executability
open Tamarin.Semantics GroundExecution Exchange
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem proof : SecureDrop.Executability := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  have onlyJournalistSession (x : Message) (t : Rat)
      (seen : (actionsTrace witness).actionOccursAt ⟨"JournalistSession",false,[Msg.cls SecureDrop.deep.sig.equations x]⟩ t) :
      EqE SecureDrop.deep.sig.equations x m94.term ∨ EqE SecureDrop.deep.sig.equations x m95.term := by
    have rows := possibilities_JournalistSession (xs := [Msg.cls SecureDrop.deep.sig.equations x]) seen
    simp only [List.cons.injEq,and_true] at rows
    simp only [← Msg.cls_eq_iff]
    grind only
  have onlySourceSession (x : Message) (t : Rat)
      (seen : (actionsTrace witness).actionOccursAt ⟨"SourceSession",false,[Msg.cls SecureDrop.deep.sig.equations x]⟩ t) :
      EqE SecureDrop.deep.sig.equations x m93.term ∨ EqE SecureDrop.deep.sig.equations x m92.term := by
    have rows := possibilities_SourceSession (xs := [Msg.cls SecureDrop.deep.sig.equations x]) seen
    simp only [List.cons.injEq,and_true] at rows
    simp only [← Msg.cls_eq_iff]
    grind only
  exact ⟨76, 38, 40, 59, m49.term, m49.built, m58.term, m58.built, m6.term, m6.built, m55.term, m55.built, m93.term, m93.built, m74.term, m74.built, m97.term, m97.built, m22.term, m22.built, m4.term, m4.built, m51.term, m51.built, m92.term, m92.built, m94.term, m94.built, m98.term, m98.built, m49.term, m49.built, m95.term, m95.built,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨(hasAction_sound (i := 75) (rep := rep) («as» := witness) (name := "Source_Received") (args := [m58.term, m49.term, m6.term, m55.term, m74.term]) (by decide +kernel)),
        (hasAction_sound (i := 75) (rep := rep) («as» := witness) (name := "SourceSession") (args := [m93.term]) (by decide +kernel))⟩,
        (hasAction_sound (i := 37) (rep := rep) («as» := witness) (name := "SourceSubmission") (args := [m97.term, m49.term, m58.term, m22.term, m4.term, m55.term, m51.term]) (by decide +kernel))⟩,
        (hasAction_sound (i := 37) (rep := rep) («as» := witness) (name := "SourceSession") (args := [m92.term]) (by decide +kernel))⟩,
        (hasAction_sound (i := 39) (rep := rep) («as» := witness) (name := "JournalistQuery") (args := [m94.term]) (by decide +kernel))⟩,
        (hasAction_sound (i := 58) (rep := rep) («as» := witness) (name := "JournalistSubmission") (args := [m98.term, m6.term, m22.term, m55.term, m58.term, m49.term, m74.term]) (by decide +kernel))⟩,
        (hasAction_sound (i := 58) (rep := rep) («as» := witness) (name := "JournalistSession") (args := [m95.term]) (by decide +kernel))⟩, (fun x _ t => onlyJournalistSession x t)⟩, (fun x _ t => onlySourceSession x t)⟩, (by rintro ⟨_,bad⟩; exact absent (steps := witness) (by rfl) bad)⟩⟩

#tamarin_check_axioms proof
end SecureDrop.Executability
