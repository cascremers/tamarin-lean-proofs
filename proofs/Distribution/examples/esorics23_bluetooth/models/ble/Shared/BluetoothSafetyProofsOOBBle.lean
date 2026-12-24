import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothSafetyProofsOOB
import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioSecOOBio.ReplayModel

/-! The secure out-of-band rules share a fixed order. Only the two
mode selections and their two corresponding local transitions vary.
Each caller checks that the template equals the configured rules. -/

namespace Bluetooth.DH.Ble
open Tamarin.Semantics

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private abbrev base := BluetoothLowEnergyPairing_SecOOBioSecOOBio.deep

theorem sound (sel : FV → Bool) : (model sel).Respects base.sig.equations := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first
    | rfl | apply mulAssoc | apply mulComm | apply mulZero | apply mulInv
    | apply powerPower | apply powerZero | apply addAssoc | apply addComm | apply addZero | apply addSelf

abbrev template (chooseI chooseR actI actR : Rule) : List Rule :=
  [ base.rules[0], base.rules[1], base.rules[2], base.rules[3], base.rules[4],
    chooseI, chooseR, base.rules[7], base.rules[8], base.rules[9],
    base.rules[10], base.rules[11], base.rules[12], base.rules[13], actI,
    actR, base.rules[16], base.rules[17], base.rules[18], base.rules[19],
    base.rules[20], base.rules[21], base.rules[22], base.rules[23], base.rules[24],
    base.rules[25], base.rules[26], base.rules[27], base.rules[28], base.rules[29],
    base.rules[30], base.rules[31], base.rules[32], base.rules[33], base.rules[34],
    base.rules[35], base.rules[36], base.rules[37], base.rules[38], base.rules[39],
    base.rules[40], base.rules[41] ]

variable {T : Theory} (C : Setup T) {ex : Execution FV PV T.sig.equations}

theorem protocol (valid : ex.Valid T.sig T.protocolAndDeductionRules) (I R : Bool)
    {chooseI chooseR actI actR : Rule} (rules : T.rules = template chooseI chooseR actI actR)
    (ci : preserves C ex 6 I R chooseI) (cr : preserves C ex 6 I R chooseR)
    (ai : preserves C ex 6 I R actI) (ar : preserves C ex 6 I R actR) :
    ∀ r ∈ T.rules, preserves C ex 6 I R r := by
  intro r hr
  rw [rules] at hr
  simp only [template,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · intro _ σ fire _
    change True ∧ Public (branch (observation (T := T) ex σ ⟨"id",.pub⟩)
      (branch (observation (T := T) ex σ ⟨"cap",.pub⟩) literal)) ∧ True
    rw [publicVar fire "id",publicVar fire "cap"]
    exact ⟨trivial,publicPair publicLiteral (publicPair publicLiteral publicLiteral),trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩
  · exact ci
  · exact cr
  · intro _ σ fire _
    have h := allocated C valid fire "is" (.tail _ (.head _))
    let x := observation (T := T) ex σ ⟨"is",.fresh⟩
    let pk := power literal x
    change ((x []).1 = 1 ∧ Share pk) ∧ Public (branch pk pk) ∧ ((x []).1 = 1 ∧ Share pk) ∧ True
    unfold pk x
    rw [h]
    exact ⟨⟨rfl,rfl⟩,publicPair publicShare publicShare,⟨rfl,rfl⟩,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,pre.1,trivial⟩
  · intro _ σ _ pre
    have result := And.intro pre.1.2 (shift pre.1.1 (x := observation (T := T) ex σ ⟨"n",.msg⟩))
    exact ⟨result,trivial,trivial,result,trivial⟩
  · intro _ σ fire _
    have h := allocated C valid fire "rs" (.tail _ (.head _))
    let x := observation (T := T) ex σ ⟨"rs",.fresh⟩
    let pk := power literal x
    change ((x []).1 = 1 ∧ Share pk) ∧ Public (branch pk pk) ∧ ((x []).1 = 1 ∧ Share pk) ∧ True
    unfold pk x
    rw [h]
    exact ⟨⟨rfl,rfl⟩,publicPair publicShare publicShare,⟨rfl,rfl⟩,trivial⟩
  · intro _ σ _ pre
    have result := And.intro pre.1.2 (shift pre.1.1 (x := observation (T := T) ex σ ⟨"n",.msg⟩))
    exact ⟨result,trivial,trivial,result,trivial⟩
  · exact fun _ _ _ pre => False.elim pre.1
  · exact fun _ _ _ pre => False.elim pre.1
  · exact ai
  · exact ar
  -- A receive transition links the peer share to the previous ECDH result.
  · exact fun _ _ _ pre => ⟨fun h => Bool.noConfusion (h.symm.trans pre.2.1),pre.1.1,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨fun _ => pre.1.2 pre.2.2.1,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,pre.1.1,trivial⟩
  · exact fun _ _ _ pre => ⟨fun _ => pre.1.2 pre.2.1,trivial⟩
  · intro _ σ fire pre
    have h := allocated C valid fire "ni" (.tail _ (.head _))
    have pub : Public (observation (T := T) ex σ ⟨"ni",.fresh⟩) := by rw [h]; exact publicScalar
    exact ⟨⟨pre.1,pub⟩,pub,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,trivial,pre.1,trivial⟩
  · exact fun _ _ _ pre => ⟨fun h => Bool.noConfusion (h.symm.trans pre.2.1),pre.1.1,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨fun _ => pre.1.2 pre.2.2.1,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,pre.1.1,trivial⟩
  · exact fun _ _ _ pre => ⟨fun _ => pre.1.2 pre.2.1,trivial⟩
  · intro _ σ fire pre
    have h := allocated C valid fire "nr" (.tail _ (.head _))
    have pub : Public (observation (T := T) ex σ ⟨"nr",.fresh⟩) := by rw [h]; exact publicScalar
    exact ⟨trivial,pub,⟨pre.1,pub⟩,trivial,⟨pre.1,pub⟩,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1.1,publicPair publicZero pre.1.2,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1.1,publicPair publicZero pre.1.2,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,trivial,publicLiteral,pre.1,trivial,trivial⟩
  · exact fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩
  · exact fun _ _ _ pre => ⟨pre.1,trivial,publicLiteral,pre.1,trivial,trivial⟩
  all_goals exact fun _ _ _ _ => ⟨trivial,trivial⟩

end Bluetooth.DH.Ble
