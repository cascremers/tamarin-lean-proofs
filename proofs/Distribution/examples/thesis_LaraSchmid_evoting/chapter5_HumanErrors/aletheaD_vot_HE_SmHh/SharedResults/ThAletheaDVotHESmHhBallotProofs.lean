import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhBallotProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.ThAletheaDVotHESmHhBallotProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `aletheaD_vot_HE_SmHh.EligVerif` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem aletheaD_vot_HE_SmHh.EligVerif.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV aletheaD_vot_HE_SmHh.deep aletheaD_vot_HE_SmHh.EligVerif.deep :=
  aletheaD_vot_HE_SmHh.EligVerif.semantics_iff.2 aletheaD_vot_HE_SmHh.EligVerif_proof
#semantics_holds_axioms aletheaD_vot_HE_SmHh.EligVerif.holds via aletheaD_vot_HE_SmHh.EligVerif_proof

/-- `aletheaD_vot_HE_SmHh.ballotsFromVoters_HE` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem aletheaD_vot_HE_SmHh.ballotsFromVoters_HE.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV aletheaD_vot_HE_SmHh.deep aletheaD_vot_HE_SmHh.ballotsFromVoters_HE.deep :=
  aletheaD_vot_HE_SmHh.ballotsFromVoters_HE.semantics_iff.2 aletheaD_vot_HE_SmHh.ballotsFromVoters_HE_proof
#semantics_holds_axioms aletheaD_vot_HE_SmHh.ballotsFromVoters_HE.holds via aletheaD_vot_HE_SmHh.ballotsFromVoters_HE_proof

/-- `aletheaD_vot_HE_SmHh.secretSskD` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem aletheaD_vot_HE_SmHh.secretSskD.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV aletheaD_vot_HE_SmHh.deep aletheaD_vot_HE_SmHh.secretSskD.deep :=
  aletheaD_vot_HE_SmHh.secretSskD.semantics_iff.2 aletheaD_vot_HE_SmHh.secretSskD_proof
#semantics_holds_axioms aletheaD_vot_HE_SmHh.secretSskD.holds via aletheaD_vot_HE_SmHh.secretSskD_proof
