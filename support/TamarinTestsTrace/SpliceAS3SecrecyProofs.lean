import TamarinTests.BeyondSpliceAS3
import TamarinTestsTrace.SpliceAS3SecrecyInvariant
import TamarinTestsTrace.SpliceAS3ResponderAgreementProofs

namespace SpliceAS_3

theorem Secrecy_proof : Secrecy := NonceSecurity.confidential agreement_B_proof

end SpliceAS_3
