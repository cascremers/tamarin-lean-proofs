/-
  Design document §16 (D70): `no_link_chain`, from the restriction `no_link_chains`, of `examples/regression/trace/export-restriction-disjunction.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.export_restriction_disjunction.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace export_restriction_disjunction

theorem no_link_chain_proof : no_link_chain := by
  rintro tr - - hres ⟨x, y, z, i, j, hi, hj⟩
  exact (hres.1 x y i hi).1 ⟨z, j, hj⟩

end export_restriction_disjunction
