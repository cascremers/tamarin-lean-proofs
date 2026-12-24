import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKALabelProofs
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKALabelProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `5G_aka.injectiveagreement_hss_seaf_kseaf_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».injectiveagreement_hss_seaf_kseaf_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».injectiveagreement_hss_seaf_kseaf_noChanRev.deep :=
  «5G_aka».injectiveagreement_hss_seaf_kseaf_noChanRev.semantics_iff.2 «5G_aka».injectiveagreement_hss_seaf_kseaf_noChanRev_proof
#semantics_holds_axioms «5G_aka».injectiveagreement_hss_seaf_kseaf_noChanRev.holds via «5G_aka».injectiveagreement_hss_seaf_kseaf_noChanRev_proof

/-- `5G_aka.injectiveagreement_hss_ue_kseaf_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».injectiveagreement_hss_ue_kseaf_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».injectiveagreement_hss_ue_kseaf_noKeyRev.deep :=
  «5G_aka».injectiveagreement_hss_ue_kseaf_noKeyRev.semantics_iff.2 «5G_aka».injectiveagreement_hss_ue_kseaf_noKeyRev_proof
#semantics_holds_axioms «5G_aka».injectiveagreement_hss_ue_kseaf_noKeyRev.holds via «5G_aka».injectiveagreement_hss_ue_kseaf_noKeyRev_proof

/-- `5G_aka.injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev.deep :=
  «5G_aka».injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev.holds via «5G_aka».injectiveagreement_seaf_hss_kseaf_noKeyRev_noChanRev_proof

/-- `5G_aka.noninjectiveagreement_hss_ue_snname_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_hss_ue_snname_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_hss_ue_snname_noKeyRev.deep :=
  «5G_aka».noninjectiveagreement_hss_ue_snname_noKeyRev.semantics_iff.2 «5G_aka».noninjectiveagreement_hss_ue_snname_noKeyRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_hss_ue_snname_noKeyRev.holds via «5G_aka».noninjectiveagreement_hss_ue_snname_noKeyRev_proof

/-- `5G_aka.noninjectiveagreement_hss_ue_supi_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_hss_ue_supi_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_hss_ue_supi_noKeyRev.deep :=
  «5G_aka».noninjectiveagreement_hss_ue_supi_noKeyRev.semantics_iff.2 «5G_aka».noninjectiveagreement_hss_ue_supi_noKeyRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_hss_ue_supi_noKeyRev.holds via «5G_aka».noninjectiveagreement_hss_ue_supi_noKeyRev_proof

/-- `5G_aka.noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev.deep :=
  «5G_aka».noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev.semantics_iff.2 «5G_aka».noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev.holds via «5G_aka».noninjectiveagreement_seaf_hss_keyConf_supi_noChanRev_proof

/-- `5G_aka.noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev.deep :=
  «5G_aka».noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev.semantics_iff.2 «5G_aka».noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev.holds via «5G_aka».noninjectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_proof

/-- `5G_aka.noninjectiveagreement_seaf_hss_kseaf_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_seaf_hss_kseaf_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_seaf_hss_kseaf_noChanRev.deep :=
  «5G_aka».noninjectiveagreement_seaf_hss_kseaf_noChanRev.semantics_iff.2 «5G_aka».noninjectiveagreement_seaf_hss_kseaf_noChanRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_seaf_hss_kseaf_noChanRev.holds via «5G_aka».noninjectiveagreement_seaf_hss_kseaf_noChanRev_proof

/-- `5G_aka.noninjectiveagreement_seaf_hss_supi_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_seaf_hss_supi_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_seaf_hss_supi_noChanRev.deep :=
  «5G_aka».noninjectiveagreement_seaf_hss_supi_noChanRev.semantics_iff.2 «5G_aka».noninjectiveagreement_seaf_hss_supi_noChanRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_seaf_hss_supi_noChanRev.holds via «5G_aka».noninjectiveagreement_seaf_hss_supi_noChanRev_proof

/-- `5G_aka.noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev.deep :=
  «5G_aka».noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev.holds via «5G_aka».noninjectiveagreement_seaf_ue_keyConf_supi_noKeyRev_noChanRev_proof

/-- `5G_aka.noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev.deep :=
  «5G_aka».noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev.holds via «5G_aka».noninjectiveagreement_seaf_ue_supi_noKeyRev_noChanRev_proof

/-- `5G_aka.noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev.deep :=
  «5G_aka».noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev.semantics_iff.2 «5G_aka».noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev.holds via «5G_aka».noninjectiveagreement_ue_hss_keyConf_supi_noKeyRev_proof

/-- `5G_aka.noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.deep :=
  «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.semantics_iff.2 «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.holds via «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_proof

/-- `5G_aka.noninjectiveagreement_ue_hss_supi_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».noninjectiveagreement_ue_hss_supi_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».noninjectiveagreement_ue_hss_supi_noKeyRev.deep :=
  «5G_aka».noninjectiveagreement_ue_hss_supi_noKeyRev.semantics_iff.2 «5G_aka».noninjectiveagreement_ue_hss_supi_noKeyRev_proof
#semantics_holds_axioms «5G_aka».noninjectiveagreement_ue_hss_supi_noKeyRev.holds via «5G_aka».noninjectiveagreement_ue_hss_supi_noKeyRev_proof

/-- `5G_aka.secrecy_hss_k_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_hss_k_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_hss_k_noKeyRev.deep :=
  «5G_aka».secrecy_hss_k_noKeyRev.semantics_iff.2 «5G_aka».secrecy_hss_k_noKeyRev_proof
#semantics_holds_axioms «5G_aka».secrecy_hss_k_noKeyRev.holds via «5G_aka».secrecy_hss_k_noKeyRev_proof

/-- `5G_aka.secrecy_hss_kseaf_noChanRev_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_hss_kseaf_noChanRev_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_hss_kseaf_noChanRev_noKeyRev.deep :=
  «5G_aka».secrecy_hss_kseaf_noChanRev_noKeyRev.semantics_iff.2 «5G_aka».secrecy_hss_kseaf_noChanRev_noKeyRev_proof
#semantics_holds_axioms «5G_aka».secrecy_hss_kseaf_noChanRev_noKeyRev.holds via «5G_aka».secrecy_hss_kseaf_noChanRev_noKeyRev_proof

/-- `5G_aka.secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.deep :=
  «5G_aka».secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.semantics_iff.2 «5G_aka».secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof
#semantics_holds_axioms «5G_aka».secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.holds via «5G_aka».secrecy_hss_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof

/-- `5G_aka.secrecy_seaf_kseaf_noChanRev_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_seaf_kseaf_noChanRev_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_seaf_kseaf_noChanRev_noKeyRev.deep :=
  «5G_aka».secrecy_seaf_kseaf_noChanRev_noKeyRev.semantics_iff.2 «5G_aka».secrecy_seaf_kseaf_noChanRev_noKeyRev_proof
#semantics_holds_axioms «5G_aka».secrecy_seaf_kseaf_noChanRev_noKeyRev.holds via «5G_aka».secrecy_seaf_kseaf_noChanRev_noKeyRev_proof

/-- `5G_aka.secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.deep :=
  «5G_aka».secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.semantics_iff.2 «5G_aka».secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof
#semantics_holds_axioms «5G_aka».secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.holds via «5G_aka».secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof

/-- `5G_aka.secrecy_ue_k_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_ue_k_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_ue_k_noKeyRev.deep :=
  «5G_aka».secrecy_ue_k_noKeyRev.semantics_iff.2 «5G_aka».secrecy_ue_k_noKeyRev_proof
#semantics_holds_axioms «5G_aka».secrecy_ue_k_noKeyRev.holds via «5G_aka».secrecy_ue_k_noKeyRev_proof

/-- `5G_aka.secrecy_ue_kseaf_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_ue_kseaf_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_ue_kseaf_noKeyRev_noChanRev.deep :=
  «5G_aka».secrecy_ue_kseaf_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».secrecy_ue_kseaf_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».secrecy_ue_kseaf_noKeyRev_noChanRev.holds via «5G_aka».secrecy_ue_kseaf_noKeyRev_noChanRev_proof

/-- `5G_aka.secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.deep :=
  «5G_aka».secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.semantics_iff.2 «5G_aka».secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof
#semantics_holds_axioms «5G_aka».secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev.holds via «5G_aka».secrecy_ue_supi_noChanRevAtAll_noSupiRev_noAsyKeyRev_proof

/-- `5G_aka.weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.deep :=
  «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.holds via «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_proof

/-- `5G_aka.weakagreement_seaf_ue_noKeyRev_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem «5G_aka».weakagreement_seaf_ue_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV «5G_aka».deep «5G_aka».weakagreement_seaf_ue_noKeyRev_noChanRev.deep :=
  «5G_aka».weakagreement_seaf_ue_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».weakagreement_seaf_ue_noKeyRev_noChanRev_proof
#semantics_holds_axioms «5G_aka».weakagreement_seaf_ue_noKeyRev_noChanRev.holds via «5G_aka».weakagreement_seaf_ue_noKeyRev_noChanRev_proof
