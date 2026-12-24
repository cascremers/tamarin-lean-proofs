import Distribution.examples.idbased.Shared.IdBasedIBS4Signature

namespace BP_IBS_4.Signature

abbrev smI (s r : M) := pair (lit "Initiator") (pair s r)
abbrev smR (a b id : M) := pair (lit "Responder") (pair a (pair b id))

end BP_IBS_4.Signature
