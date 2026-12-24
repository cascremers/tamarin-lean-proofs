import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.ReplayModel
import Distribution.examples.fm24_cardpayments.Shared.Transactions.CardIncompatibility

set_option tamarin.corpusLemmas true

namespace C8_NoLocalAuth_NoCopyIAD_NoCVM_High.Replay
open Tamarin.Semantics GroundExecution

#tamarin_model_correspondence

theorem signatureOK : TamarinDyLean.SigOK theoryData.sig :=
  TamarinDyLean.SigOK.of_fragment bytes_disjoint confluent
    (TamarinDyLean.parts_of_report fragment).1

theorem executable_refutation : ¬ executable := by
  rintro ⟨tr, adm, claim⟩
  let b : GroundBindings theoryData.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  obtain ⟨issuer, _, pan, _, tx, _, i, j, k, l, _, _, commit, _⟩ := claim θ b.sorted
  exact CardIncompatibility.noHigh (pan := pan) (transaction := tx) (T := theoryData)
    signatureOK (by decide) (by decide +kernel) (by decide +kernel)
    adm.1 (by decide +kernel) commit

end C8_NoLocalAuth_NoCopyIAD_NoCVM_High.Replay
