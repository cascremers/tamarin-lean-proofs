/-
  `CertFixtures` decodes the proof records in `TamarinTests/certs/`.
  The builder reconstructs the sources and the claim for `checkS`. Each
  theorem assumes only that the theory's rewrite rules are confluent (`Confluent`) and that
  public names are injective (`ConstInj`): the normal-form theorem
  (`holds_of_certS_nf`) discharges the normal-form hypothesis from conditions checked here
  (the theory is in the fragment, its rules are their own only variants, pairing, and only
  public symbols in ground right-hand sides).
-/
import TamarinTests.CertFixtures
import TamarinCertCore.Variants
import TamarinCertCore.NormalForm
import TamarinTests.CertModels.Artificial
import TamarinTests.CertModels.SecrecyAsymm
import TamarinTests.CertModels.LoweAsConcreteRPC
import Tamarin.DSL

set_option autoImplicit false

namespace CertPilot

open CertFixtures Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.NormalForm CertModels

/-! ## The protocol rules are their own only variants (`Cert/Variants.lean`)

  The normal-form theorem needs every protocol rule to be its own only variant modulo the
  equations; these theories pass the check (no protocol rule uses a reducible function
  symbol). -/

theorem artificial_trivialVariants : trivialVariants Artificial.deep = true := by native_decide
theorem secrecyAsymm_trivialVariants : trivialVariants secrecy_asym_enc.deep = true := by
  native_decide
theorem lowe_trivialVariants : trivialVariants LoweBanConcreteAndrewSecureRPC.deep = true := by
  native_decide

/-! ## `Fin_unique` of `examples/csf12/Artificial.spthy` -/

def finUnique : Lemma := (Artificial.deep.lemmas.find? (·.name == "Fin_unique")).getD ⟨"", .existsTrace, .true⟩

def finUniqueBuilt : GF × List SrcCert × Cert :=
  certOf (buildFixture Artificial.deep finUnique (include_str "certs/Artificial.Fin_unique.json"))

theorem finUnique_conv : convert 100 true finUnique.formula = some finUniqueBuilt.1 := by
  native_decide

theorem finUnique_check : checkS synUnifier Artificial.deep [] finUniqueBuilt.2.1 finUniqueBuilt.2.2 (.ofGFs [finUniqueBuilt.1]) = true := by
  native_decide

/-- `Fin_unique` holds in the book's semantics of `Artificial`, by Tamarin's own proof. -/
theorem finUnique_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hconf : Tamarin.Confluent FN PN Artificial.deep.sig.rules) (hci : ConstInj PN) :
    Holds FN PN Artificial.deep finUnique :=
  holds_of_certS_nf (sextra := []) (extra := []) (by native_decide) artificial_trivialVariants (by native_decide)
    (by native_decide) hconf hci (by unfold finUnique; exact mem_of_find (by native_decide))
    (by native_decide) finUnique_conv (fun _ h => nomatch h) (fun _ h => nomatch h) finUniqueBuilt.2.1
    finUniqueBuilt.2.2 finUnique_check

/-! ## `Keys_must_be_revealed` of `examples/csf12/Artificial.spthy` -/

def keysRevealed : Lemma :=
  (Artificial.deep.lemmas.find? (·.name == "Keys_must_be_revealed")).getD ⟨"", .existsTrace, .true⟩

def keysRevealedBuilt : GF × List SrcCert × Cert :=
  certOf (buildFixture Artificial.deep keysRevealed (include_str "certs/Artificial.Keys_must_be_revealed.json"))

theorem keysRevealed_conv : convert 100 true keysRevealed.formula = some keysRevealedBuilt.1 := by
  native_decide

theorem keysRevealed_check :
    checkS synUnifier Artificial.deep [] keysRevealedBuilt.2.1 keysRevealedBuilt.2.2 (.ofGFs [keysRevealedBuilt.1]) = true := by
  native_decide

/-- `Keys_must_be_revealed` holds in the book's semantics of `Artificial`, by Tamarin's own
    proof (with its precomputed sources for `KU(~x)`). -/
theorem keysRevealed_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hconf : Tamarin.Confluent FN PN Artificial.deep.sig.rules) (hci : ConstInj PN) :
    Holds FN PN Artificial.deep keysRevealed :=
  holds_of_certS_nf (sextra := []) (extra := []) (by native_decide) artificial_trivialVariants (by native_decide)
    (by native_decide) hconf hci (by unfold keysRevealed; exact mem_of_find (by native_decide))
    (by native_decide) keysRevealed_conv (fun _ h => nomatch h) (fun _ h => nomatch h) keysRevealedBuilt.2.1
    keysRevealedBuilt.2.2 keysRevealed_check

/-! ## `secret_A` of `manual/code/secrecy-asymm.spthy` -/

def secretA : Lemma :=
  (secrecy_asym_enc.deep.lemmas.find? (·.name == "secret_A")).getD ⟨"", .existsTrace, .true⟩

def secretABuilt : GF × List SrcCert × Cert :=
  certOf (buildFixture secrecy_asym_enc.deep secretA (include_str "certs/secrecy_asym_enc.secret_A.json"))

theorem secretA_conv : convert 100 true secretA.formula = some secretABuilt.1 := by
  native_decide

theorem secretA_check : checkS synUnifier secrecy_asym_enc.deep [] secretABuilt.2.1 secretABuilt.2.2 (.ofGFs [secretABuilt.1]) = true := by
  native_decide

/-- `secret_A` holds in the book's semantics of `secrecy_asym_enc`, by Tamarin's own proof. -/
theorem secretA_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hconf : Tamarin.Confluent FN PN secrecy_asym_enc.deep.sig.rules) (hci : ConstInj PN) :
    Holds FN PN secrecy_asym_enc.deep secretA :=
  holds_of_certS_nf (sextra := []) (extra := []) (by native_decide) secrecyAsymm_trivialVariants (by native_decide)
    (by native_decide) hconf hci (by unfold secretA; exact mem_of_find (by native_decide))
    (by native_decide) secretA_conv (fun _ h => nomatch h) (fun _ h => nomatch h) secretABuilt.2.1
    secretABuilt.2.2 secretA_check

/-! ## `noninjectiveagreement_A` of `examples/features/auto-sources/spore/Lowe_AS_Concrete_RPC.spthy`

  With an equation (`pred(succ(x)) = x`), the sources Tamarin precomputes, and node merges by
  fresh values. -/

def loweAgreeA : Lemma :=
  (LoweBanConcreteAndrewSecureRPC.deep.lemmas.find? (·.name == "noninjectiveagreement_A")).getD
    ⟨"", .existsTrace, .true⟩

def loweAgreeABuilt : GF × List SrcCert × Cert :=
  certOf (buildFixture LoweBanConcreteAndrewSecureRPC.deep loweAgreeA
    (include_str "certs/LoweBanConcreteAndrewSecureRPC.noninjectiveagreement_A.json"))

theorem loweAgreeA_conv : convert 100 true loweAgreeA.formula = some loweAgreeABuilt.1 := by
  native_decide

theorem loweAgreeA_check :
    checkS synUnifier LoweBanConcreteAndrewSecureRPC.deep [] loweAgreeABuilt.2.1 loweAgreeABuilt.2.2 (.ofGFs [loweAgreeABuilt.1]) = true := by
  native_decide

/-- `noninjectiveagreement_A` holds in the book's semantics of the Lowe-modified BAN concrete
    Andrew Secure RPC protocol, by Tamarin's own proof. -/
theorem loweAgreeA_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hconf : Tamarin.Confluent FN PN LoweBanConcreteAndrewSecureRPC.deep.sig.rules)
    (hci : ConstInj PN) :
    Holds FN PN LoweBanConcreteAndrewSecureRPC.deep loweAgreeA :=
  holds_of_certS_nf (sextra := []) (extra := []) (by native_decide) lowe_trivialVariants (by native_decide)
    (by native_decide) hconf hci (by unfold loweAgreeA; exact mem_of_find (by native_decide))
    (by native_decide) loweAgreeA_conv (fun _ h => nomatch h) (fun _ h => nomatch h) loweAgreeABuilt.2.1
    loweAgreeABuilt.2.2 loweAgreeA_check


/-! ## A data-only lemma, reused: `examples/loops/Minimal_Typing_Example.spthy`

  The `[sources]` lemma `sources_assertion` uses Tamarin's internal fact `KU`: the reader emits it
  as data only (`sources_assertion.deep`, not a lemma of `deep`, no statement). Its certificate (a
  proof by induction, `checkSI`) gives `no`: no admitted normal dependency graph of `T'` violates
  it. `Responder_secrecy`, which Tamarin proves reusing it, takes that as the validity of its
  `extra` (`validExtra_valid`) and gets `Holds` for the same `T'` and `NDSpec.std`. The negative
  tests check that the builder refuses `K` for `KU`,
  a persistent `!KU`, and `Responder_secrecy` without the reused lemma. -/

open Tamarin.DSL in
#guard_msgs (drop warning) in
set_option tamarin.corpusLemmas true in
theory MinimalTypingDataOnly
begin
builtins: symmetric-encryption, hashing
rule Setup_Key: [ Fr(~k) ] --> [ !Key(~k) ]
rule Reveal_Key: [ !Key(k) ] --[ Rev(k) ]-> [ Out(k) ]
rule Initiator:
  let msg = senc{~sec,~pub}k
  in [ !Key(k), Fr(~sec), Fr(~pub) ] --[ Out_Initiator(msg), Public(~pub) ]-> [ Out( msg ) ]
rule Responder:
  let msg = senc{sec,pub}key
  in [ !Key(key), In( msg ) ] --[ In_Responder(msg, pub), Secret(sec, key) ]-> [ Out( pub ) ]
lemma sources_assertion [sources]:
  "(All m k #i. In_Responder(m, k) @ i ==> ((Ex #j. KU(k) @ j & j < i) | (Ex #j. Out_Initiator(m) @ j)))"
lemma Responder_secrecy:
  "All sec key #i #j. Secret(sec, key) @ #i & K(sec) @ #j ==> (Ex #r. Rev(key) @ r)"
end

namespace MinimalTypingDataOnly.Certified

open Tamarin.Cert.NormalForm

def T : Theory := MinimalTypingDataOnly.deep
def T' : Theory := T.withRules T.rules
def S : Lemma := MinimalTypingDataOnly.sources_assertion.deep
def R : Lemma := MinimalTypingDataOnly.Responder_secrecy.deep

-- by construction: the data-only lemma is not a lemma of the theory
example : T.lemmas.map (·.name) = ["Responder_secrecy"] := rfl

/-- `sources_assertion` with its `KU` atom as action `act` (persistent if `p`). -/
def srcLemma (act : String) (p : Bool) : Lemma :=
  let mv (n : String) : Var := ⟨n, .msg⟩
  { name := "sources_assertion", traceQuantifier := .allTraces,
    formula := .all (.msg (mv "m")) (.all (.msg (mv "k")) (.all (.time ⟨"i"⟩)
      (.imp (.action ⟨"In_Responder", false, [.var (mv "m"), .var (mv "k")]⟩ ⟨"i"⟩)
        (.or (.ex (.time ⟨"j"⟩) (.and (.action ⟨act, p, [.var (mv "k")]⟩ ⟨"j"⟩) (.tless ⟨"j"⟩ ⟨"i"⟩)))
             (.ex (.time ⟨"j"⟩) (.action ⟨"Out_Initiator", false, [.var (mv "m")]⟩ ⟨"j"⟩)))))) }

-- the reader's data: Tamarin's `KU` as the checker's non-persistent action
example : S = srcLemma "KU" false := rfl

set_option maxRecDepth 100000 in
theorem triv : trivialVariants T = true := by decide +kernel
theorem frag : certFragment T = true := by native_decide
set_option maxRecDepth 100000 in
theorem pair : pairingOk T.sig = true := by decide +kernel
theorem ground : groundRhsOk T.sig = true := by native_decide
set_option maxRecDepth 100000 in
theorem confC : Tamarin.equationsCheckC T.sig.rules = true := by decide +kernel
theorem conf {FN PN : Type} [DecidableEq FN] [DecidableEq PN] : Tamarin.Confluent FN PN T.sig.equations := by
  rw [(SigCert.of_theory frag).equations_eq]
  exact Tamarin.confluent_of_checkC confC

/-! ### `sources_assertion`: checked, `no` only -/

def srcJson : String := include_str "certs/Minimal_Typing_Example.sources_assertion.json"
def gS : GF := (convert formulaFuel true S.formula).getD gfalse
theorem convS : convert formulaFuel true S.formula = some gS := rfl
def extraS : List GF := validExtra T' []
def builtS : GF × List SrcCert × LCert × TimepointVar := certOfI (buildInductionFixture T' S srcJson extraS)

theorem checkS_ : checkSI synUnifier T' formulaFuel extraS builtS.2.1 builtS.2.2.1 gS extraS builtS.2.2.2 = true := by
  native_decide

theorem validS {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (_hci : ConstInj PN) : ∀ e ∈ extraS, Valid FN PN T' e :=
  validExtra_valid (Ls := []) (fun _ h => nomatch h)

/-- No admitted normal dependency graph of `T'` violates `sources_assertion`. -/
theorem noS {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] (hci : ConstInj PN) :
    NoCounterexample FN PN T' (.not S.formula) :=
  (noCounterexampleMod_of_certSI (T := T') (EqFacts.of_sigCert (SigCert.of_theory (T := T) frag) conf)
    (synUnifier_sound (SigCert.of_theory (T := T) frag).noAxioms hci) (NDSpec.std_dropLastClosed _) convS
    (fun e he => (validS hci e he).toMod (SigCert.of_theory (T := T) frag).noAxioms)
    (fun e he => (validS hci e he).toMod (SigCert.of_theory (T := T) frag).noAxioms) _ _ checkS_).toSyn
    (SigCert.of_theory (T := T) frag).noAxioms

/-! ### `Responder_secrecy`, reusing it: `Holds` -/

def secJson : String := include_str "certs/Minimal_Typing_Example.Responder_secrecy.json"
theorem quantR : R.traceQuantifier = .allTraces := rfl
theorem memR : R ∈ T.lemmas := List.mem_of_find?_eq_some (rfl : T.lemmas.find? (·.name == "Responder_secrecy") = some R)
def gR : GF := (convert formulaFuel true R.formula).getD gfalse
theorem convR : convert formulaFuel true R.formula = some gR := rfl
def extraR : List GF := validExtra T' [S]
def builtR : GF × List SrcCert × Cert := certOf (buildFixture T' R secJson extraR)

theorem checkR : checkS synUnifier T' extraR builtR.2.1 builtR.2.2 (.ofGFs (gR :: extraR)) = true := by
  native_decide

theorem validR {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : ∀ e ∈ extraR, Valid FN PN T' e :=
  validExtra_valid (Ls := [S]) (List.forall_mem_cons.2 ⟨noS hci, fun _ h => nomatch h⟩)

/-- `Responder_secrecy` holds in the semantics, from Tamarin's proof that reuses the data-only
    lemma `sources_assertion`. -/
theorem holdsR {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : Holds FN PN T R :=
  holds_of_certS_nf_checked (V := T.rules) frag ((SigCert.of_theory frag).toB.variantsComplete_of_trivial triv)
    pair ground confC hci memR quantR convR (validR hci) (validR hci) _ _ checkR

/-! ### Negative controls: the builder refuses -/

/-- The builder's error on `r`, or `""`. -/
def errOf {α : Type} (r : Except String α) : String := match r with | .error e => e | .ok _ => ""

-- `K` in place of `KU`: Tamarin's inducted formula is not the checker's
#guard (errOf (buildInductionFixture T' (srcLemma "K" false) srcJson extraS)).startsWith
  "induction: Tamarin's `neg` of empty_trace is not the checker's"
-- a persistent `!KU`: refused at once, before the proof is replayed
#guard (errOf (buildInductionFixture T' (srcLemma "KU" true) srcJson extraS)).startsWith
  "a formula of the lemma or of a reused lemma has the persistent action `!KU`"
-- `Responder_secrecy` without the reused lemma: its initial system lacks the formula
#guard (errOf (buildFixture T' R secJson (validExtra T' []))).startsWith "formula not in the system"

end MinimalTypingDataOnly.Certified

end CertPilot
