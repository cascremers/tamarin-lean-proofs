import Distribution.examples.ake.bilinear.Chen_Kudla.Proofs
import Distribution.examples.ake.bilinear.Chen_Kudla.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.ake.bilinear.Chen_Kudla.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Chen_Kudla.key_secrecy_ephemeral_no_WPFS` of `examples/ake/bilinear/Chen_Kudla.spthy` holds in Tamarin's trace semantics. -/
theorem Chen_Kudla.key_secrecy_ephemeral_no_WPFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Chen_Kudla.deep Chen_Kudla.key_secrecy_ephemeral_no_WPFS.deep :=
  Chen_Kudla.key_secrecy_ephemeral_no_WPFS.semantics_iff.2 Chen_Kudla.key_secrecy_ephemeral_no_WPFS_proof
#semantics_holds_axioms Chen_Kudla.key_secrecy_ephemeral_no_WPFS.holds via Chen_Kudla.key_secrecy_ephemeral_no_WPFS_proof
