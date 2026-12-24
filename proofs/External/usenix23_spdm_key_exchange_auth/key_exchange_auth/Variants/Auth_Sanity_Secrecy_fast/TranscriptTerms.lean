import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Certificates

namespace spdm_kex.TranscriptTerms
open Tamarin.Semantics Certificates

def arg (t : TheoryTerm) (i : Nat) : TheoryTerm :=
  match t with | .app _ xs => xs[i]?.getD (.pub "") | _ => .pub ""

def tail : Nat → TheoryTerm → TheoryTerm
  | 0,t => t
  | n+1,t => tail n (arg t 1)

abbrev signedR := arg (arg (arg (tail 6 R[16].conclusions[1].args[0]) 0) 0) 0
abbrev signedI := R[17].actions[8].args[1]
abbrev responseBag := tail 4 signedR
abbrev acceptedBag := tail 4 signedI

end spdm_kex.TranscriptTerms
