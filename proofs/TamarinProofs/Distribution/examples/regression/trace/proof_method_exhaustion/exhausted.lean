import Generated.SemanticResults.Distribution.examples.regression.trace.proof_method_exhaustion.BeyondProofMethodExhaustionProofs

theorem TamarinProofs.Distribution.examples.regression.trace.proof_method_exhaustion.exhausted.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ProofMethodExhaustion.deep _root_.ProofMethodExhaustion.exhausted.deep :=
  _root_.ProofMethodExhaustion.exhausted.fails
