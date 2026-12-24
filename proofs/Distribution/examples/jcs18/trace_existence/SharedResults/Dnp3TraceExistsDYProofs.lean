import Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsDYProofs
import Distribution.examples.jcs18.trace_existence.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsDYProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `DNP3AsymmTraceExists.session_key_secrecy` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.session_key_secrecy.deep :=
  DNP3AsymmTraceExists.session_key_secrecy.semantics_iff.2 DNP3AsymmTraceExists.session_key_secrecy_proof
#semantics_holds_axioms DNP3AsymmTraceExists.session_key_secrecy.holds via DNP3AsymmTraceExists.session_key_secrecy_proof

/-- `DNP3AsymmTraceExists.sessionkeys_sourced` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.sessionkeys_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.sessionkeys_sourced.deep :=
  DNP3AsymmTraceExists.sessionkeys_sourced.semantics_iff.2 DNP3AsymmTraceExists.sessionkeys_sourced_proof
#semantics_holds_axioms DNP3AsymmTraceExists.sessionkeys_sourced.holds via DNP3AsymmTraceExists.sessionkeys_sourced_proof

/-- `DNP3AsymmTraceExists.skiup_agreement` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.skiup_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.skiup_agreement.deep :=
  DNP3AsymmTraceExists.skiup_agreement.semantics_iff.2 DNP3AsymmTraceExists.skiup_agreement_proof
#semantics_holds_axioms DNP3AsymmTraceExists.skiup_agreement.holds via DNP3AsymmTraceExists.skiup_agreement_proof

/-- `DNP3AsymmTraceExists.update_key_agreement` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.update_key_agreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.update_key_agreement.deep :=
  DNP3AsymmTraceExists.update_key_agreement.semantics_iff.2 DNP3AsymmTraceExists.update_key_agreement_proof
#semantics_holds_axioms DNP3AsymmTraceExists.update_key_agreement.holds via DNP3AsymmTraceExists.update_key_agreement_proof

/-- `DNP3AsymmTraceExists.update_key_secrecy` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.update_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.update_key_secrecy.deep :=
  DNP3AsymmTraceExists.update_key_secrecy.semantics_iff.2 DNP3AsymmTraceExists.update_key_secrecy_proof
#semantics_holds_axioms DNP3AsymmTraceExists.update_key_secrecy.holds via DNP3AsymmTraceExists.update_key_secrecy_proof

/-- `DNP3AsymmTraceExists.update_key_sourced` of `examples/jcs18/trace-existence.spthy` holds in Tamarin's trace semantics. -/
theorem DNP3AsymmTraceExists.update_key_sourced.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep DNP3AsymmTraceExists.update_key_sourced.deep :=
  DNP3AsymmTraceExists.update_key_sourced.semantics_iff.2 DNP3AsymmTraceExists.update_key_sourced_proof
#semantics_holds_axioms DNP3AsymmTraceExists.update_key_sourced.holds via DNP3AsymmTraceExists.update_key_sourced_proof
