import Distribution.examples.csf17.keylessssl_modified.Csf17KeylessDYProofs
import Distribution.examples.csf17.keylessssl_modified.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Keyless_SSL_Modified.correct_dolevyao` of `examples/csf17/keylessssl-modified.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.keylessssl_modified.correct_dolevyao.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Keyless_SSL_Modified.deep _root_.Keyless_SSL_Modified.correct_dolevyao.deep :=
  Keyless_SSL_Modified.correct_dolevyao.semantics_iff.2 Keyless_SSL_Modified.correct_dolevyao_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.keylessssl_modified.correct_dolevyao.holds via Keyless_SSL_Modified.correct_dolevyao_proof
