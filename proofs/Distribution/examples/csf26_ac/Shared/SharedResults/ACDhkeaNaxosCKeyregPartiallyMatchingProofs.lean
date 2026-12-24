import Distribution.examples.csf26_ac.Shared.ACDhkeaNaxosCKeyregPartiallyMatchingProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACDhkeaNaxosCKeyregPartiallyMatching
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACDhkeaNaxosCKeyregPartiallyMatchingProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.eCK_key_secrecy` of `examples/csf26-ac/fast/DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.spthy`, `examples/csf26-ac/multiset-UD/dh/DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.spthy` holds in Tamarin's trace semantics. -/
theorem DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.eCK_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.deep DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.eCK_key_secrecy.deep :=
  DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.eCK_key_secrecy.semantics_iff.2 DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.eCK_key_secrecy_proof
#semantics_holds_axioms DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.eCK_key_secrecy.holds via DHKEA_NAXOS_C_eCK_PFS_keyreg_partially_matching.eCK_key_secrecy_proof
