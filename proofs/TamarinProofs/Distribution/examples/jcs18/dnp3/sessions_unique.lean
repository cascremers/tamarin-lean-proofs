import Distribution.examples.jcs18.dnp3.Dnp3UniqueProofs
import Generated.Correspondence.Distribution.examples.jcs18.dnp3.Dnp3
import TamarinDyLean.SemanticsHolds

/-- `DNP3Asymm.sessions_unique` of `examples/jcs18/dnp3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs18.dnp3.sessions_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DNP3Asymm.deep _root_.DNP3Asymm.sessions_unique.deep :=
  DNP3Asymm.sessions_unique.semantics_iff.2 DNP3Asymm.sessions_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs18.dnp3.sessions_unique.holds via DNP3Asymm.sessions_unique_proof
