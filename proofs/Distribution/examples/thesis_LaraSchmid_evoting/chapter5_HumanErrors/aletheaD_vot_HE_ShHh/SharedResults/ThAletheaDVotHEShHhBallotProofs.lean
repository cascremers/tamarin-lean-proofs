import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhBallotProofs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.ThAletheaDVotHEShHhBallotProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `aletheaD_vot_HE_ShHh.EligVerif` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem aletheaD_vot_HE_ShHh.EligVerif.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV aletheaD_vot_HE_ShHh.deep aletheaD_vot_HE_ShHh.EligVerif.deep :=
  aletheaD_vot_HE_ShHh.EligVerif.semantics_iff.2 aletheaD_vot_HE_ShHh.EligVerif_proof
#semantics_holds_axioms aletheaD_vot_HE_ShHh.EligVerif.holds via aletheaD_vot_HE_ShHh.EligVerif_proof

/-- `aletheaD_vot_HE_ShHh.ballotsFromVoters_HE` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem aletheaD_vot_HE_ShHh.ballotsFromVoters_HE.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV aletheaD_vot_HE_ShHh.deep aletheaD_vot_HE_ShHh.ballotsFromVoters_HE.deep :=
  aletheaD_vot_HE_ShHh.ballotsFromVoters_HE.semantics_iff.2 aletheaD_vot_HE_ShHh.ballotsFromVoters_HE_proof
#semantics_holds_axioms aletheaD_vot_HE_ShHh.ballotsFromVoters_HE.holds via aletheaD_vot_HE_ShHh.ballotsFromVoters_HE_proof

/-- `aletheaD_vot_HE_ShHh.secretSskD` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem aletheaD_vot_HE_ShHh.secretSskD.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV aletheaD_vot_HE_ShHh.deep aletheaD_vot_HE_ShHh.secretSskD.deep :=
  aletheaD_vot_HE_ShHh.secretSskD.semantics_iff.2 aletheaD_vot_HE_ShHh.secretSskD_proof
#semantics_holds_axioms aletheaD_vot_HE_ShHh.secretSskD.holds via aletheaD_vot_HE_ShHh.secretSskD_proof
