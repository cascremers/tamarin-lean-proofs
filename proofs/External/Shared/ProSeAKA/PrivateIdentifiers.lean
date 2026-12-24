import External.Shared.ProSeAKA.TrafficPolicy
import TamarinDyLean.ProtocolProofs.SealedFlow

namespace CorpusLarge.Prose.PrivateIdentifiers
open Tamarin.Semantics Derivation SealedExposure ConstructorOccurrence Exposure
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private def channels := ["SndS","Sec","RcvS"]

private def subscriberSlots : Variant → List (String × Nat)
  | .cp => [("Ltk_Sym",0),("Sqn_UE",0),("Sqn_HN",0),("St_1_UE",0),("St_1_relay",2),("St_1_AMF",2),("St_1_HN",1),("St_2_AMF",2),("St_2_relay",2),("St_2_UE",0),("St_3_relay",2),("St_3_AMF",2),("St_2_HN",1),("St_4_AMF",2),("St_4_relay",2),("St_3_UE",0)]
  | .up => [("Ltk_Sym",0),("Sqn_UE",0),("Sqn_HN",0),("St_1_UE",1),("St_1_relay",2),("St_1_PKMF",3),("St_1_HN",2),("St_2_PKMF",3),("St_2_relay",2),("St_2_UE",1)]

def subscriberPolicy (m : Variant) : PacketPolicy where
  columns := columns m (("Fr",0) :: channels.map (·,3) ++ subscriberSlots m)
  channels := channels
  index := 3
  paths _ := [[]]

def idPolicy : PacketPolicy where
  columns := columns .up ([("Fr",0),("St_1_HN",15),("St_2_relay",15),("St_2_UE",17)] ++ channels.map (·,3))
  channels := channels
  index := 3
  paths s := if ["ProseAuthenticateResponse","relay_auth_request"].contains s then
    [[.left],[.right,.left],[.right,.right,.right]] else [[]]

abbrev R := Variant.up.theory.rules
abbrev idTerm : TheoryTerm := .var ⟨"UP_PRUKID",.msg⟩
abbrev gpiKeyTerm : TheoryTerm := (.app "KDF" [(.app "pair" [(.app "f3" [(.var ⟨"k",.fresh⟩),(.var ⟨"RAND",.fresh⟩)]),(.app "f4" [(.var ⟨"k",.fresh⟩),(.var ⟨"RAND",.fresh⟩)])]),(.app "pair" [(.var ⟨"RAND",.fresh⟩),(.app "pair" [(.var ⟨"supi",.fresh⟩),(.pub "GPI_confidentiality")])])])
abbrev idCipher : Atom := .box "senc" [idTerm,gpiKeyTerm]

def idExtra (r : Rule) : Atom → Bool
  | .variable v => independent "Start_HN_Session" r v ||
      (r.name == R[21].name && [⟨"RAND",.fresh⟩,⟨"Nonce2",.fresh⟩].contains v)
  | a => r.name == R[21].name && a == idCipher

abbrev suci : Atom := .box "aenc" [(.app "pair" [(.var ⟨"supi",.fresh⟩),(.var ⟨"R",.fresh⟩)]),(.var ⟨"pk_HN",.msg⟩)]
def subExtra (m : Variant) (r : Rule) : Atom → Bool
  | .variable v => independent "Subscribe" r v ||
      (r.name == register.name && [⟨"k",.fresh⟩,⟨"sqn_root",.fresh⟩,⟨"User_info_remote",.fresh⟩].contains v) ||
      (r.name == R[11].name && v == ⟨"supi",.fresh⟩) ||
      (m == .up && r.name == R[21].name && v == ⟨"UP_PRUKID",.msg⟩)
  | a => r.name == (clientStart m).name && a == suci

theorem idPolicyChecked : (allRules .up).all (fun r => skipChannel r || SealedExposure.check .symmetric idPolicy idExtra r) = true := by decide +kernel

theorem subscriberPolicyChecked (m : Variant) : (allRules m).all (fun r => skipChannel r || SealedExposure.check .asymmetric (subscriberPolicy m) (subExtra m) r) = true := by
  cases m <;> decide +kernel

end CorpusLarge.Prose.PrivateIdentifiers
