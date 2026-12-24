import External.bluetooth_ctkd.br_tg.Confidentiality
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `br.Confidentiality` of `corpus-large/bluetooth-ctkd/br.tg.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.bluetooth_ctkd.br_tg.Confidentiality.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.br.deep _root_.br.Confidentiality.deep :=
  br.Confidentiality.refutation
#semantics_holds_axioms TamarinProofs.Large.bluetooth_ctkd.br_tg.Confidentiality.fails via br.Confidentiality.refutation
