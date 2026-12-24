import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Theory
import Distribution.examples.features.auto_sources.spore.SpliceAS_3.SpliceAS3SecrecyInvariant
import Distribution.examples.features.auto_sources.spore.SpliceAS_3.SpliceAS3ResponderAgreementProofs

namespace SpliceAS_3

theorem Secrecy_proof : Secrecy := NonceSecurity.confidential agreement_B_proof

end SpliceAS_3
