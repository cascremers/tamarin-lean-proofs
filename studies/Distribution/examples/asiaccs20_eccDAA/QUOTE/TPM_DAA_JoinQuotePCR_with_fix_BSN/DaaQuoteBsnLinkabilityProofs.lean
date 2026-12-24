import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.Shared.DaaLinkability

namespace TPM_DAA_JoinQuote_with_fix_BSN
open Tamarin.Semantics DaaLinkability

theorem auto_SP2_UserControlledLinkability_proof : auto_SP2_UserControlledLinkability := by
  intro tr adm θ sorted b _ s _ u _ f _ g _ t i j ⟨unlinked, _, first, second⟩ sameKey
  have checks : Checks deep "VerifiedQuotedPCRDeAnonymised" 6 := by
    constructor
    · decide +kernel
    · decide +kernel
    · intro enabled
      first | contradiction | intro n; exact ⟨rfl, rfl⟩
    all_goals decide +kernel
  have eq := adm.2 deep.restrictions[0] (List.getElem_mem ..) θ sorted
  have diff := adm.2 deep.restrictions[1] (List.getElem_mem ..) θ sorted
  obtain ⟨j1, k1⟩ := verified checks adm.1 eq (b := b) (s := s) (f := f) first
  obtain ⟨j2, k2⟩ := verified checks adm.1 eq (b := b) (s := u) (f := g) second
  have equal : cls deep f = cls deep g := Msg.cls_eq_iff.mpr sameKey
  rw [equal] at k1
  exact distinct checks adm.1 diff (s := s) (u := u) unlinked
    (j1.trans j2.symm) (k1.trans k2.symm)

end TPM_DAA_JoinQuote_with_fix_BSN
