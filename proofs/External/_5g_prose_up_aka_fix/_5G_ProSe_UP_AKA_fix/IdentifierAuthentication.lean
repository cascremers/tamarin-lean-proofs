import External.Shared.ProSeAKA.AuthenticatorFields

namespace UP_5G_Prose_authentication_protocol.IdentifierAuthentication
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.Derivation ConstructorOccurrence Exposure
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev cls := m.cls
abbrev E := m.equations
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

abbrev gpiKey (k n sub : M) (label : String) := deriveKey (cipherPair k n) (pair n (pair sub (lit label)))
abbrev gpiCipher (k n sub id : M) := call "senc" id (gpiKey k n sub "GPI_confidentiality")

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- The encrypted relay-key identifier is covered by the GPI integrity tag.
Its authentication relies on the registered subscriber's derived GPI key. -/
theorem sender {i σ} (recv : Execution.Fired T ex i R[24] σ) (clean : Uncompromised m ex σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[21] τ ∧ Identity m τ σ ∧ m.cls (v τ "UP_PRUKID") = m.cls (v σ "UP_PRUKID") := by
  classical
  let C : Context m ex := ⟨valid,σ,clientRecord (m := m) valid recv,clean⟩
  let input := R[24].premises[3].args[0]
  let xs := argumentList "Int" input
  let want := xs.map fun t => m.cls (t.inst σ)
  let law := cryptoLaws m "Int" (by decide) (exactArgs want)
  have dirty := dirtyAt law (columns m) (σ := σ) (p := R[24].premises[3]) (t := input)
    (by decide +kernel) (args := xs) (by decide +kernel) (decide_eq_true rfl)
  have marked := C.seedMarked (v σ "RAND") (pair (v σ "RAND") (pair (fr σ "supi") (lit "GPI_integrity")))
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := C.seed.origin valid (observe "Int") (columns m) want law 0 [] marked recv R[24].premises[3] (List.getElem_mem ..) dirty
  change ep ∈ [(R[21],.application (argumentList "Int" R[21].conclusions[2].args[3]))] at he
  obtain rfl := List.mem_singleton.mp he
  have args := arguments_of_hit hit
  have matchKey : m.cls (gpiKey (fr τ "k") (fr τ "RAND") (fr τ "supi") "GPI_integrity") =
      m.cls (gpiKey (fr σ "k") (v σ "RAND") (fr σ "supi") "GPI_integrity") := Option.some.inj (col args 0)
  have stems := binaryFields m (name := "KDF") (by decide) matchKey
  have ck := (AgreementEvents.parts m stems.1).1
  have fields := binaryFields m (name := "f3") (by decide) ck
  have id := matchingRecords valid (homeRecord (m := m) valid made) C.enrolled fields.1
  have payload := Option.some.inj (col args 1)
  have cipher : m.cls (gpiCipher (fr τ "k") (fr τ "RAND") (fr τ "supi") (v τ "UP_PRUKID")) =
      m.cls (gpiCipher (fr σ "k") (v σ "RAND") (fr σ "supi") (v σ "UP_PRUKID")) :=
    (AgreementEvents.parts m (AgreementEvents.parts m payload).2).2
  have enc := binaryCong m "KDF" stems.1 (pairClassCong fields.2 (pairClassCong id.sub (Eq.refl (m.cls (lit "GPI_confidentiality")))))
  exact ⟨j,τ,lt,made,id,decryptSame m cipher enc⟩

end UP_5G_Prose_authentication_protocol.IdentifierAuthentication
