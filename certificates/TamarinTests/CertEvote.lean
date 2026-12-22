/-
  Certified from Tamarin's own proofs, with restrictions and reused lemmas
  (`Cert/Reuse.lean`): the lemmas of
  `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh.spthy`
  marked `[reuse]` (`onlyonce1`–`onlyonce7`, `secretSskD`, `ballotsFromVoters_HE`), each
  proven by Tamarin from the theory's restrictions and the `[reuse]` lemmas before it. Each certificate gives `NoCounterexample` for its lemma (no admitted
  normal dependency graph violates it), which the next lemma's initial system uses; `Holds`
  in the book's semantics follows by the normal-form theorem
  (`normalFormHyp_of_inFragment`), from conditions checked here. Each theorem assumes only
  `Confluent` and `ConstInj`.
-/
import TamarinTests.CertFixtures
import TamarinCertCore.Variants
import TamarinCertCore.NormalForm
import TamarinTests.CertModels.ThAletheaDVotHESmHh

set_option autoImplicit false

namespace CertEvote

open CertFixtures Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.NormalForm CertModels

def T : Theory := aletheaD_vot_HE_SmHh.deep

/-- The signature is in the checker's fragment (`Cert/Fragment.lean`). -/
theorem sc : SigCert T.sig := sigCert_of_ok (by native_decide)

/-- Confluence of the theory's equations, from that of its stated rewrite rules. -/
theorem conf {FN PN : Type} (hconf : Tamarin.Confluent FN PN T.sig.rules) :
    Tamarin.Confluent FN PN T.sig.equations := by rw [sc.equations_eq]; exact hconf

/-- Every protocol rule is its own only variant (`Cert/Variants.lean`), which the
    normal-form theorem needs, as the other conditions below. -/
theorem trivialVariants_T : trivialVariants T = true := by native_decide
theorem inFragment_T : certFragment T = true := by native_decide
theorem pairingOk_T : pairingOk T.sig = true := by native_decide
theorem groundRhsOk_T : groundRhsOk T.sig = true := by native_decide

def lem (n : String) : Lemma := (T.lemmas.find? (·.name == n)).getD ⟨"", .existsTrace, .true⟩

/-! ## The certificates -/

def built1 : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "onlyonce1") (include_str "certs/aletheaD_vot_HE_SmHh.onlyonce1.json")
    (validExtra T []))
def built2 : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "onlyonce2") (include_str "certs/aletheaD_vot_HE_SmHh.onlyonce2.json")
    (validExtra T [lem "onlyonce1"]))
def built3 : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "onlyonce3") (include_str "certs/aletheaD_vot_HE_SmHh.onlyonce3.json")
    (validExtra T [lem "onlyonce1", lem "onlyonce2"]))
def built4 : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "onlyonce4") (include_str "certs/aletheaD_vot_HE_SmHh.onlyonce4.json")
    (validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3"]))
def built6 : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "onlyonce6") (include_str "certs/aletheaD_vot_HE_SmHh.onlyonce6.json")
    (validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3", lem "onlyonce4"]))
def built7 : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "onlyonce7") (include_str "certs/aletheaD_vot_HE_SmHh.onlyonce7.json")
    (validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3", lem "onlyonce4",
      lem "onlyonce6"]))

/-- The `[reuse]` lemmas before `secretSskD`, and before `ballotsFromVoters_HE`. -/
def beforeS : List Lemma :=
  [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3", lem "onlyonce4", lem "onlyonce6", lem "onlyonce7"]
def beforeB : List Lemma := beforeS ++ [lem "secretSskD"]

def builtS : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "secretSskD") (include_str "certs/aletheaD_vot_HE_SmHh.secretSskD.json")
    (validExtra T beforeS))
def builtB : GF × List SrcCert × Cert :=
  certOf (buildFixture T (lem "ballotsFromVoters_HE")
    (include_str "certs/aletheaD_vot_HE_SmHh.ballotsFromVoters_HE.json") (validExtra T beforeB))

theorem conv1 : convert 100 true (lem "onlyonce1").formula = some built1.1 := by native_decide
theorem conv2 : convert 100 true (lem "onlyonce2").formula = some built2.1 := by native_decide
theorem conv3 : convert 100 true (lem "onlyonce3").formula = some built3.1 := by native_decide
theorem conv4 : convert 100 true (lem "onlyonce4").formula = some built4.1 := by native_decide
theorem conv6 : convert 100 true (lem "onlyonce6").formula = some built6.1 := by native_decide
theorem conv7 : convert 100 true (lem "onlyonce7").formula = some built7.1 := by native_decide

theorem convS : convert 100 true (lem "secretSskD").formula = some builtS.1 := by native_decide
theorem convB : convert 100 true (lem "ballotsFromVoters_HE").formula = some builtB.1 := by
  native_decide

theorem check1 : checkS synUnifier T (validExtra T []) built1.2.1 built1.2.2 (.ofGFs (built1.1 :: validExtra T [])) = true := by
  native_decide
theorem check2 : checkS synUnifier T (validExtra T [lem "onlyonce1"]) built2.2.1 built2.2.2 (.ofGFs (built2.1 :: validExtra T [lem "onlyonce1"])) = true := by
  native_decide
theorem check3 : checkS synUnifier T (validExtra T [lem "onlyonce1", lem "onlyonce2"]) built3.2.1 built3.2.2
    (.ofGFs (built3.1 :: validExtra T [lem "onlyonce1", lem "onlyonce2"])) = true := by
  native_decide
theorem check4 : checkS synUnifier T (validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3"]) built4.2.1 built4.2.2
    (.ofGFs (built4.1 :: validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3"])) =
      true := by
  native_decide
theorem check6 : checkS synUnifier T (validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3",
      lem "onlyonce4"]) built6.2.1 built6.2.2
    (.ofGFs (built6.1 :: validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3",
      lem "onlyonce4"])) = true := by
  native_decide
theorem check7 : checkS synUnifier T (validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3",
      lem "onlyonce4", lem "onlyonce6"]) built7.2.1 built7.2.2
    (.ofGFs (built7.1 :: validExtra T [lem "onlyonce1", lem "onlyonce2", lem "onlyonce3",
      lem "onlyonce4", lem "onlyonce6"])) = true := by
  native_decide

theorem checkSsk : checkS synUnifier T (validExtra T beforeS) builtS.2.1 builtS.2.2 (.ofGFs (builtS.1 :: validExtra T beforeS)) = true := by
  native_decide
theorem checkB : checkS synUnifier T (validExtra T beforeB) builtB.2.1 builtB.2.2 (.ofGFs (builtB.1 :: validExtra T beforeB)) = true := by
  native_decide

/-- The normal-form hypothesis for a lemma of `T`. -/
theorem nf {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {n : String}
    (h : (T.lemmas.find? (·.name == n)).isSome = true)
    (hconf : Tamarin.Confluent FN PN T.sig.equations) :
    NormalFormHyp FN PN T T.rules (.not (lem n).formula) :=
  normalFormHyp_of_inFragment inFragment_T (sc.toB.variantsComplete_of_trivial trivialVariants_T)
    pairingOk_T groundRhsOk_T hconf
    (mem_of_find h)

/-! ## No counterexample, lemma by lemma -/

section

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
  (hconf : Tamarin.Confluent FN PN T.sig.rules) (hci : ConstInj PN)

include hconf hci

theorem no1 : NoCounterexample FN PN T (.not (lem "onlyonce1").formula) :=
  have hv := (validExtra_valid (fun _ h => by cases h))
  noCounterexample_of_certS sc (conf hconf) hci conv1 hv hv _ _ check1

theorem no2 : NoCounterexample FN PN T (.not (lem "onlyonce2").formula) :=
  have hv := (validExtra_valid (List.forall_mem_cons.2 ⟨no1 hconf hci, fun _ h => by cases h⟩))
  noCounterexample_of_certS sc (conf hconf) hci conv2 hv hv _ _ check2

theorem no3 : NoCounterexample FN PN T (.not (lem "onlyonce3").formula) :=
  have hv := (validExtra_valid (List.forall_mem_cons.2 ⟨no1 hconf hci,
      List.forall_mem_cons.2 ⟨no2 hconf hci, fun _ h => by cases h⟩⟩))
  noCounterexample_of_certS sc (conf hconf) hci conv3 hv hv _ _ check3

theorem no4 : NoCounterexample FN PN T (.not (lem "onlyonce4").formula) :=
  have hv := (validExtra_valid (List.forall_mem_cons.2 ⟨no1 hconf hci,
      List.forall_mem_cons.2 ⟨no2 hconf hci,
      List.forall_mem_cons.2 ⟨no3 hconf hci, fun _ h => by cases h⟩⟩⟩))
  noCounterexample_of_certS sc (conf hconf) hci conv4 hv hv _ _ check4

theorem no6 : NoCounterexample FN PN T (.not (lem "onlyonce6").formula) :=
  have hv := (validExtra_valid (List.forall_mem_cons.2 ⟨no1 hconf hci,
      List.forall_mem_cons.2 ⟨no2 hconf hci,
      List.forall_mem_cons.2 ⟨no3 hconf hci,
      List.forall_mem_cons.2 ⟨no4 hconf hci, fun _ h => by cases h⟩⟩⟩⟩))
  noCounterexample_of_certS sc (conf hconf) hci conv6 hv hv _ _ check6

theorem no7 : NoCounterexample FN PN T (.not (lem "onlyonce7").formula) :=
  have hv := (validExtra_valid (List.forall_mem_cons.2 ⟨no1 hconf hci,
      List.forall_mem_cons.2 ⟨no2 hconf hci,
      List.forall_mem_cons.2 ⟨no3 hconf hci,
      List.forall_mem_cons.2 ⟨no4 hconf hci,
      List.forall_mem_cons.2 ⟨no6 hconf hci, fun _ h => by cases h⟩⟩⟩⟩⟩))
  noCounterexample_of_certS sc (conf hconf) hci conv7 hv hv _ _ check7

theorem noS : NoCounterexample FN PN T (.not (lem "secretSskD").formula) :=
  have hv := (validExtra_valid (List.forall_mem_cons.2 ⟨no1 hconf hci,
      List.forall_mem_cons.2 ⟨no2 hconf hci,
      List.forall_mem_cons.2 ⟨no3 hconf hci,
      List.forall_mem_cons.2 ⟨no4 hconf hci,
      List.forall_mem_cons.2 ⟨no6 hconf hci,
      List.forall_mem_cons.2 ⟨no7 hconf hci, fun _ h => by cases h⟩⟩⟩⟩⟩⟩))
  noCounterexample_of_certS sc (conf hconf) hci convS hv hv _ _ checkSsk

theorem noB : NoCounterexample FN PN T (.not (lem "ballotsFromVoters_HE").formula) :=
  have hv := (validExtra_valid (List.forall_mem_cons.2 ⟨no1 hconf hci,
      List.forall_mem_cons.2 ⟨no2 hconf hci,
      List.forall_mem_cons.2 ⟨no3 hconf hci,
      List.forall_mem_cons.2 ⟨no4 hconf hci,
      List.forall_mem_cons.2 ⟨no6 hconf hci,
      List.forall_mem_cons.2 ⟨no7 hconf hci,
      List.forall_mem_cons.2 ⟨noS hconf hci, fun _ h => by cases h⟩⟩⟩⟩⟩⟩⟩))
  noCounterexample_of_certS sc (conf hconf) hci convB hv hv _ _ checkB

/-- **`ballotsFromVoters_HE` holds** in the book's semantics of `aletheaD_vot_HE_SmHh`, by
    Tamarin's proof from the restrictions and the `[reuse]` lemmas before it
    (`onlyonce1`–`onlyonce7`, `secretSskD`), each certified from Tamarin's proof too. -/
theorem ballotsFromVoters_HE_holds : Holds FN PN T (lem "ballotsFromVoters_HE") :=
  holds_of_no_counterexample (by native_decide) (nf (by native_decide) (conf hconf)) (noB hconf hci)

/-- `secretSskD` holds in the book's semantics of `aletheaD_vot_HE_SmHh`. -/
theorem secretSskD_holds : Holds FN PN T (lem "secretSskD") :=
  holds_of_no_counterexample (by native_decide) (nf (by native_decide) (conf hconf)) (noS hconf hci)

/-- `onlyonce7` holds in the book's semantics of `aletheaD_vot_HE_SmHh`, by Tamarin's proof
    from the restrictions and the `[reuse]` lemmas `onlyonce1`–`onlyonce6`, each certified
    from Tamarin's proof too. -/
theorem onlyonce7_holds : Holds FN PN T (lem "onlyonce7") :=
  holds_of_no_counterexample (by native_decide) (nf (by native_decide) (conf hconf)) (no7 hconf hci)

end

end CertEvote
