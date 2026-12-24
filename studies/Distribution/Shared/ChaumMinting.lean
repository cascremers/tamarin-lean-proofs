import Distribution.Shared.ChaumMintingCommands
import TamarinDyLean.ProofFixture
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.SemanticsIff

/- Elaborate the features/xor source with the named DyLean interface used by
the minting invariant. A separate namespace lets importing models compare their
rules and signatures with the model in which that invariant was proved. -/
#tamarin_proof_fixture
set_option tamarin.corpusLemmas false

run_cmd ChaumMintingCommands.model ChaumMintingInputs.theorySource "ChaumMintWitness"
run_cmd ChaumMintingCommands.declarations "ChaumMintWitness" "open DY Tamarin\n" "end Chaum_Offline_Anonymity"
end ChaumMintWitness

namespace ChaumMintWitness
#tamarin_semantics_iff

theorem minted_coins : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep coins.deep :=
  coins.semantics_iff.2 Coins.coins_proof

end ChaumMintWitness
