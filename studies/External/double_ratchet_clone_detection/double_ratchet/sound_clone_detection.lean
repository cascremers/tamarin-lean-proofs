import External.double_ratchet_clone_detection.double_ratchet.sound_clone_detection_epoch_key
import External.double_ratchet_clone_detection.double_ratchet.sound_clone_detection_message_number

namespace double_ratchet.sound_clone_detection
open Tamarin.Semantics ThreadOrigin
private abbrev T := double_ratchet.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

theorem proof : double_ratchet.sound_clone_detection := by
  intro tr adm θ sorted th ht user hu partner hp epoch he count hn tag hm t ⟨detected,clean⟩
  by_cases invalid : ∃ expected : Msg FV PV, expected.Built T.sig ∧
      tr.actionOccursAt (row "InvalidMAC" [cls tag,cls expected]) t
  · exact sound_clone_detection_epoch_key.proof tr adm θ sorted th ht user hu partner hp epoch he count hn tag hm t
      ⟨detected,invalid,clean⟩
  · exact sound_clone_detection_message_number.proof tr adm θ sorted th ht user hu partner hp epoch he count hn tag hm t
      ⟨detected,invalid,clean⟩

#tamarin_check_axioms proof
end double_ratchet.sound_clone_detection
