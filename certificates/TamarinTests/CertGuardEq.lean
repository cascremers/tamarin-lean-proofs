/- Check guard equality using actual equations under congruence. -/
import TamarinCertCore.GuardEq

set_option autoImplicit false

namespace CertGuardEq
open Tamarin.Semantics Tamarin.Cert

private def sig := Signature.symmetricEncryption.merge Signature.pairing
private def key : TheoryTerm := .var ⟨"k", .fresh⟩
private def msg : TheoryTerm := .var ⟨"body", .msg⟩
private def plain : TheoryTerm := .app "snd" [msg]
private def encrypted (k : TheoryTerm) : TheoryTerm :=
  .app "snd" [.app "sdec" [.app "senc" [msg, key], k]]
private def sub : Subst := [(⟨"x.0", .msg⟩, msg), (⟨"x.1", .msg⟩, key)]
private def useEq : EqUse := (0, sub, [("snd", [], [])])

#guard equationChain sig plain [useEq] (encrypted key)
-- No permission to change an argument, the function, the index or the key.
#guard !equationChain sig plain [] (encrypted key)
#guard !equationChain sig plain [useEq] (encrypted (.pub "other"))
#guard !equationChain sig plain [(0, sub, [("fst", [], [])])] (encrypted key)
#guard !equationChain sig plain [(0, sub, [("snd", [msg], [])])] (encrypted key)
#guard !equationChain sig plain [(10, sub, [("snd", [], [])])] (encrypted key)
#guard !equationChain sig (.pub "other") [useEq] (encrypted key)

#print axioms guardEqStep_complete
end CertGuardEq
