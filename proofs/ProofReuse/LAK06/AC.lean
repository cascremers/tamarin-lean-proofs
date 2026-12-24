import Distribution.Shared.SharedProofCommands

namespace AcLAK06Commands
open Lean Elab Command

inductive Source | algebra | invariant

/-- Use the named AC operation and its component lemmas. -/
def port (body : String) (extra : List (String × String) := []) : String := Id.run do
  let names := [("xorArgs_node","xorArgs_nodeU"),("xorArgs ","xorArgsU "),
    ("XAtom ","XAtomU "),("count_xatom ","count_xatomU "),("count_atom ","count_atomU "),
    ("count_xor2 ","count_xor2U "),("mkXor_good","mkXor_goodU"),("mkXor [","mkXorU ["),
    ("XGood","XGoodU"),("#tamarin_proof_invariant","#tamarin_proof_invariant_ac"),
    ("#tamarin_proof_kit","#tamarin_proof_kit_ac"),("xorArgs_Invariant'","componentInv"),
    ("xorArgs_publishable","componentPub"),("pub_of_count","publicBit")]
  return (names ++ extra).foldl (fun text p => text.replace p.1 p.2) body

/-- Recheck a group of shared declarations against the printed model. Its XOR
normalizer, public-component lemmas and tuple kit use the named AC symbol. -/
def reuse (part : Source) (start stop : String) (extra : List (String × String) := []) : CommandElabM Unit := do
  let src := match part with
    | .algebra => include_str "../../Distribution/Shared/FeatureLAK06AgreementAlgebra.lean"
    | .invariant => include_str "../../Distribution/Shared/FeatureLAK06AgreementInvariant.lean"
  let [_,tail] := src.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body,_] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "LAK06 named XOR" (port (start ++ body) extra)

end AcLAK06Commands
