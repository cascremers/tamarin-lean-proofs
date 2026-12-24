import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.PeerCredentials

namespace spdm_pk_auth.TranscriptTerms
open Tamarin.Semantics PeerCredentials

def arg (t : TheoryTerm) (i : Nat) : TheoryTerm :=
  match t with | .app _ xs => xs[i]?.getD (.pub "") | _ => .pub ""

def tail : Nat → TheoryTerm → TheoryTerm
  | 0,t => t
  | n+1,t => tail n (arg t 1)

abbrev signedR := arg (arg (arg (tail 6 R[15].conclusions[1].args[0]) 0) 0) 0
abbrev signedI := R[16].actions[8].args[1]
abbrev responseBag := tail 4 signedR
abbrev acceptedBag := tail 4 signedI

end spdm_pk_auth.TranscriptTerms
