/- Regression tests for public reductions whose results must be rebuilt. -/
import TamarinCertCore.NormalForm.Realize
import TamarinCertCore.Chains

set_option autoImplicit false

namespace CertResults

open Tamarin Tamarin.Semantics Tamarin.Cert

private def sign (x y z : EquationTerm) : EquationTerm := .app "sign" [x, y, z]
private def msg := sign (.var 0) (.var 1) (.var 2)
private def lhs : EquationTerm := .app "mangle" [msg, .var 3]
private def rhs := sign (.var 0) (.var 3) (.var 2)
private def rerandomize : Signature :=
  Signature.pairing.merge {
    funs := [⟨"mangle", 2, false⟩, ⟨"sign", 3, true⟩]
    rules := [⟨lhs, rhs⟩] }

-- A private result needs the whole input signature and the fresh randomness.
-- No projection exposes the signing key or either of the hidden arguments.
#guard !sigCertOk rerandomize && sigCertBOk rerandomize
#guard (resultRules rerandomize).map (fun r => (r.rule.premises, r.rule.conclusions)) ==
  [([kdFact msg.toTerm, kuFact (EquationTerm.toTerm (.var 3))], [kdFact rhs.toTerm])]
#guard (NDSpec.std.rules rerandomize).any (·.ref == .destr "_0_mangle")
#guard !(NDSpec.std.rules rerandomize).any (·.ref == .constr "sign")
#guard (resultRules { rerandomize with
  funs := [⟨"mangle", 2, true⟩, ⟨"sign", 3, true⟩] }).isEmpty
#guard !sigCertBOk { rerandomize with rules := [⟨lhs, sign (.var 0) (.var 4) (.var 2)⟩] }
#guard !sigCertBOk { rerandomize with rules := [⟨lhs, .app "missing" [.var 0]⟩] }
#guard !sigCertBOk { rerandomize with rules := [⟨.var 0, sign (.var 0) (.var 0) (.var 0)⟩] }
#guard (resultRules (Signature.pairing.merge Signature.symmetricEncryption)).isEmpty

-- A repeatable reduction need not ever reach a name. The argument where
-- randomness was changed stays a message variable. A destructor that opens
-- the signature invalidates the check, as does an unconstrained endpoint.
private def publicSign : Signature := { rerandomize with
  funs := rerandomize.funs.map (fun fn => { fn with priv := false }) }
private def rs := NDSpec.std.rules publicSign
private def fresh := kdFact (.var ⟨"n", .fresh⟩)
private def openSig : NRule :=
  ⟨.destr "_0_open", ⟨"d_0_open", [kdFact msg.toTerm], [], [kdFact (EquationTerm.toTerm (.var 0))]⟩⟩
#guard sigCertBOk publicSign && (resultRules publicSign).length == 1
#guard ChainHead.clash rs (kdFact rhs.toTerm) fresh
#guard ChainHead.clash rs (kdFact rhs.toTerm) (kdFact (.pub "p"))
#guard ChainHead.clash rs (kdFact rhs.toTerm) (kdFact (.var ⟨"p", .pub⟩))
#guard !ChainHead.clash (openSig :: rs) (kdFact rhs.toTerm) fresh
#guard !ChainHead.clash rs (kdFact rhs.toTerm) (kdFact (.var ⟨"m", .msg⟩))
#guard !ChainHead.clash rs (kdFact rhs.toTerm) (kdFact msg.toTerm)

private def chainTest (rules : List NRule) (linked : Bool) : Option Nat :=
  let c : NodePos := (⟨"c"⟩, 0)
  let p : NodePos := (⟨"p"⟩, 0)
  let Γ : System := {
    nodes := [⟨c.1, .destr "_0_mangle", [], [], [kdFact rhs.toTerm]⟩,
              ⟨p.1, .coerce, [fresh], [], []⟩]
    chains := if linked then [(c, p)] else [] }
  (chainStep synUnifier ⟨publicSign, [], [], []⟩ rules (fun _ _ => false) c p false [] Γ).map List.length
#guard chainTest rs true == some 0
#guard chainTest rs false == none
#guard chainTest (openSig :: rs) true == none

-- Repeatedly overwriting one field uses the original signature and the
-- final input. Names shared by multiple destructors must stay unrestricted.
private def mangler := RuleRef.destr "_0_mangle"
private def repeated : Signature := { publicSign with rules := publicSign.rules ++ publicSign.rules }
private def copyOld : Signature := { publicSign with
  rules := [⟨.app "mangle" [msg, .var 3], sign (.var 1) (.var 3) (.var 2)⟩] }
#guard overwrite publicSign mangler == some "sign"
#guard overwriteEdge publicSign mangler mangler
#guard !overwriteEdge publicSign (.destr "_0_fst") mangler
#guard !overwriteEdge repeated mangler mangler
#guard !overwriteEdge copyOld mangler mangler

private def signedGoal (forbid : RuleRef → RuleRef → Bool) : Option Nat :=
  let c : NodePos := (⟨"c"⟩, 0)
  let p : NodePos := (⟨"p"⟩, 0)
  let Γ : System := {
    nodes := [⟨c.1, mangler, [], [], [kdFact rhs.toTerm]⟩,
              ⟨p.1, .coerce, [kdFact msg.toTerm], [], []⟩]
    chains := [(c, p)] }
  (chainStep synUnifier ⟨publicSign, [], [], []⟩ rs forbid c p true [] Γ).map List.length
#guard signedGoal (NDSpec.std.noEdge publicSign) == some 1
#guard signedGoal (fun _ _ => false) == none

-- A chain marker supplies no evidence for discarded alternatives.
-- With no extensions listed, the checker has to refute each candidate.
private def omittedCases (rules : List NRule) (target : TheoryTerm) : Option Nat :=
  let c : NodePos := (⟨"c"⟩, 0)
  let p : NodePos := (⟨"p"⟩, 0)
  let Γ : System := {
    nodes := [⟨c.1, mangler, [], [], [kdFact msg.toTerm]⟩,
              ⟨p.1, .coerce, [kdFact target], [], []⟩]
    chains := [(c, p)] }
  (chainStep synUnifier ⟨publicSign, [], [], []⟩ rules (fun _ _ => false) c p false [] Γ).map List.length

#guard omittedCases [] (.pub "p") == some 0
#guard omittedCases [] msg.toTerm == none
#guard omittedCases [openSig] (.pub "p") == none

-- Distinct reductions at the same position share their destructor reference.
private def blind : EquationTerm := .app "blind" [.var 0, .var 1]
private def unblind (t : EquationTerm) : EquationTerm := .app "unblind" [t, .var 1]
private def signed (t : EquationTerm) : EquationTerm := .app "sign" [t, .var 2]
private def blindSignature : Signature :=
  Signature.pairing.merge {
    funs := [⟨"unblind", 2, false⟩, ⟨"blind", 2, false⟩, ⟨"sign", 2, false⟩]
    rules := [⟨unblind blind, .var 0⟩, ⟨unblind (signed blind), signed (.var 0)⟩] }
#guard sigCertBOk blindSignature
#guard ((NDSpec.std.rules blindSignature).filter (·.ref == .destr "_0_unblind")).length == 2
#guard (resultRules blindSignature).map (·.ref) ==
  [.destr "_0_unblind", .destr "_0_0_unblind_sign"]

-- The root symbol on the right can itself reduce in the general case.
-- A redex in the result of this equation would already occur in its second
-- argument. This is the key overlap in Okamoto's trapdoor commitment.
private def trap (a b c d : EquationTerm) : EquationTerm := .app "trap" [a, b, c, d]
private def flatten : Equation :=
  ⟨trap (.var 1) (trap (.var 0) (.var 2) (.var 3) (.var 1)) (.var 3) (.var 4),
    trap (.var 0) (.var 2) (.var 3) (.var 4)⟩
private def stable : Signature := { funs := [⟨"trap", 4, false⟩], rules := [flatten] }
#guard !Term.irreducible stable flatten.rhs.toTerm && sigCertBOk stable
#guard !sigCertBOk (Signature.multisets.merge stable)

-- Although first-match root normalization succeeds, the broader equation
-- f(x) = d(x) need not return a normal result for x = s(y). Checking the
-- entire list only in its original order would miss this overlap.
private def unstable : Signature :=
  { funs := [⟨"f", 1, false⟩, ⟨"d", 1, false⟩, ⟨"s", 1, false⟩]
    rules := [⟨.app "f" [.app "s" [.var 0]], .var 0⟩,
      ⟨.app "f" [.var 0], .app "d" [.var 0]⟩,
      ⟨.app "d" [.app "s" [.var 0]], .var 0⟩] }
#guard rulesStable unstable.rules && !sigCertBOk unstable

-- A reduction can inspect both operands. Its general result can itself
-- reduce, so a consequence of the stated equations must take precedence.
private def parts (c : EquationTerm) : EquationTerm :=
  .app "comb" [.app "pdec" [c, .var 1], .app "pdec" [c, .var 2]]
private def key : EquationTerm := .app "plus" [.var 1, .var 2]
private def combine : Equation := ⟨parts (.var 0), .app "dec" [.var 0, key]⟩
private def ciphertext (k : EquationTerm) : EquationTerm :=
  .app "enc" [.var 0, .app "pk" [k]]
private def decrypt : Equation := ⟨.app "dec" [ciphertext (.var 1), .var 1], .var 0⟩
private def applied : Equation := ⟨parts (ciphertext key), .var 0⟩
private def completed (e : Equation) : Signature :=
  { funs := [⟨"pdec", 2, false⟩, ⟨"comb", 2, false⟩, ⟨"plus", 2, false⟩,
      ⟨"dec", 2, false⟩, ⟨"enc", 2, false⟩, ⟨"pk", 1, false⟩]
    rules := [decrypt, e, combine], derived := [e] }

#guard sigCertBOk (completed applied)
#guard (resultRules (completed applied)).map (·.ref) == [.destr "_0_comb", .destr "_1_comb"]
#guard !sigCertBOk (completed { applied with rhs := .var 1 })
#guard !sigCertBOk { completed applied with rules := [decrypt, combine, applied] }
#guard !sigCertBOk { completed applied with rules := [decrypt, combine], derived := [] }
#guard !jointResult (completed applied) combine.lhs.toTerm
  (EquationTerm.toTerm (.app "dec" [.var 3, key]))

end CertResults
