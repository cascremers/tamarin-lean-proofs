import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Dnp3SymmUniqueProofs
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.Correspondence.Dnp3Symm
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DNP3.asdu_injective_agreement` of `examples/jcs18/ESORICS-symmetric-only/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.asdu_injective_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3.deep _root_.DNP3.asdu_injective_agreement.deep :=
  DNP3.asdu_injective_agreement.semantics_iff.2 DNP3.asdu_injective_agreement_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3.asdu_injective_agreement.holds via DNP3.asdu_injective_agreement_proof
