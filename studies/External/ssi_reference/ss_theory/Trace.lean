import External.ssi_reference.ss_theory.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.GroundObservations
import TamarinDyLean.ProtocolProofs.PairingModel

namespace Reference_SSI
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 8192

private theorem fresh_injective {i j : Nat} (h : Msg.cls deep.sig.equations (.fresh i : Message) =
    Msg.cls deep.sig.equations (.fresh j : Message)) : i = j :=
  TamarinDyLean.fresh_cls_inj (TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint
    Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1) h

private abbrev messageAlgebra := EquationModel.pairing FV PV

private theorem messageAlgebra_respects : messageAlgebra.Respects deep.sig.equations := by
  intro e he θ
  change e ∈ [deep.sig.equations[0], deep.sig.equations[1], deep.sig.equations[2]] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

def messageValue : MsgE FV PV deep.sig.equations → Message :=
  messageAlgebra.onClass messageAlgebra_respects

private def compareKey (k : Nat) (args : List (MsgE FV PV deep.sig.equations)) :=
  args[k]?.map messageValue

private def validValue (_ : List (MsgE FV PV deep.sig.equations)) :=
  some (messageValue (Msg.cls deep.sig.equations (.pub "valid".toUTF8 : Message)))

/-- Check the SSI restrictions with the matching arguments of each guarded pair. -/
theorem admissibleScenarioByKeys (steps : List (Application deep))
    (run : executable [] steps = true) (distinct : freshCheck steps)
    (equal : ∀ xs ∈ arguments steps "Eq", ∃ a b, xs = [a, b] ∧ EqE deep.sig.equations a b)
    (h2 : ∀ i ∈ positions steps "SetupCompleted", ∀ j ∈ positions steps "SetupCompleted",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h3 : ∀ a ∈ observations steps "AttributesSelected" (compareKey 4),
      ∀ b ∈ observations steps "AttributesSelected" (compareKey 4),
      a.2 = b.2 → ((a.1 + 1 : Nat) : Rat) = ((b.1 + 1 : Nat) : Rat))
    (h4 : ∀ i ∈ positions steps "PresentationRequested", ∀ j ∈ positions steps "PresentationRequested",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h5 : ∀ a ∈ observations steps "PersonalDataRequested" (compareKey 0),
      ∀ b ∈ observations steps "PersonalDataRequested" (compareKey 0),
      a.2 = b.2 → ((a.1 + 1 : Nat) : Rat) = ((b.1 + 1 : Nat) : Rat))
    (h6 : ∀ i ∈ positions steps "IssuerRegistrationRequested", ∀ j ∈ positions steps "IssuerRegistrationRequested",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h7 : ∀ i ∈ positions steps "IssuerRegistered", ∀ j ∈ positions steps "IssuerRegistered",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h8 : ∀ a ∈ observations steps "CredentialIssued" (compareKey 0),
      ∀ b ∈ observations steps "CredentialIssued" (compareKey 0),
      a.2 = b.2 → ((a.1 + 1 : Nat) : Rat) = ((b.1 + 1 : Nat) : Rat))
    (h9 : ∀ i ∈ positions steps "CredentialStatusChecked", ∀ j ∈ positions steps "CredentialStatusChecked",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h10 : ∀ a ∈ observations steps "CredentialStatusChecked" (compareKey 3),
      ∀ b ∈ observations steps "CredentialStatusUpdated" validValue,
      a.2 = b.2 → ((a.1 + 1 : Nat) : Rat) < ((b.1 + 1 : Nat) : Rat))
    (h11 : ∀ i ∈ positions steps "CredentialStatusRevalidated", ∀ j ∈ positions steps "CredentialStatusUpdated",
      ((i + 1 : Nat) : Rat) < ((j + 1 : Nat) : Rat)) :
    deep.IsAdmissibleTrace (actionsTrace steps) := by
  refine ⟨isTrace_distinctFresh run distinct fresh_injective, ?_⟩
  intro ρ hρ
  change ρ ∈ [Equality.deep, OnlyOneSystemSetup.deep, OnlyOneCredentialSelectionPerSession.deep, OnlyOnePresentationRequestPerSession.deep, OnlyOneDataRequestPerIssuanceInteraction.deep, OnlyOneRegistrationRequestPerIssuerKeyAndType.deep, OnlyOneRegistrationPerIssuerKeyAndType.deep, OnlyOneCredentialIssuancePerInteraction.deep, OnlyOneCredentialStatusCheckPerVerification.deep, ValidCredentialStatusRequiresNoPriorRevocation.deep, ValidAcceptanceRecheckRequiresNoPriorRevocation.deep] at hρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro θ _ v0 _ v1 _ v2 h
    exact equal_arguments equal h
  · intro θ _ v0 v1 h
    exact times_related (· = ·) h2 h.1 h.2
  · intro θ _ v0 _ v1 _ v2 _ v3 _ v4 _ v5 _ v6 _ v7 v8 h
    exact times_matching (compareKey 4) (compareKey 4) (· = ·) h3 h.1 h.2 rfl
  · intro θ _ v0 _ v1 _ v2 _ v3 _ v4 _ v5 v6 h
    exact times_related (· = ·) h4 h.1 h.2
  · intro θ _ v0 _ v1 _ v2 _ v3 _ v4 _ v5 _ v6 v7 h
    exact times_matching (compareKey 0) (compareKey 0) (· = ·) h5 h.1 h.2 rfl
  · intro θ _ v0 _ v1 _ v2 _ v3 v4 h
    exact times_related (· = ·) h6 h.1 h.2
  · intro θ _ v0 _ v1 _ v2 _ v3 v4 h
    exact times_related (· = ·) h7 h.1 h.2
  · intro θ _ v0 _ v1 _ v2 _ v3 _ v4 _ v5 _ v6 v7 h
    exact times_matching (compareKey 0) (compareKey 0) (· = ·) h8 h.1 h.2 rfl
  · intro θ _ v0 _ v1 _ v2 _ v3 v4 h
    exact times_related (· = ·) h9 h.1 h.2
  · intro θ _ v0 _ v1 _ v2 _ v3 v4 h
    exact times_matching (compareKey 3) validValue (· < ·) h10 h.1 h.2 rfl
  · intro θ _ v0 _ v1 _ v2 _ v3 v4 h
    exact times_related (· < ·) h11 h.1 h.2


/-- Label-only checks suffice when each relevant label occurs once or all
occurrences have the requested order. -/
theorem admissibleScenario (steps : List (Application deep))
    (run : executable [] steps = true) (distinct : freshCheck steps)
    (equal : ∀ xs ∈ arguments steps "Eq", ∃ a b, xs = [a, b] ∧ EqE deep.sig.equations a b)
    (h2 : ∀ i ∈ positions steps "SetupCompleted", ∀ j ∈ positions steps "SetupCompleted",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h3 : ∀ i ∈ positions steps "AttributesSelected", ∀ j ∈ positions steps "AttributesSelected",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h4 : ∀ i ∈ positions steps "PresentationRequested", ∀ j ∈ positions steps "PresentationRequested",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h5 : ∀ i ∈ positions steps "PersonalDataRequested", ∀ j ∈ positions steps "PersonalDataRequested",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h6 : ∀ i ∈ positions steps "IssuerRegistrationRequested", ∀ j ∈ positions steps "IssuerRegistrationRequested",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h7 : ∀ i ∈ positions steps "IssuerRegistered", ∀ j ∈ positions steps "IssuerRegistered",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h8 : ∀ i ∈ positions steps "CredentialIssued", ∀ j ∈ positions steps "CredentialIssued",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h9 : ∀ i ∈ positions steps "CredentialStatusChecked", ∀ j ∈ positions steps "CredentialStatusChecked",
      ((i + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat))
    (h10 : ∀ i ∈ positions steps "CredentialStatusChecked", ∀ j ∈ positions steps "CredentialStatusUpdated",
      ((i + 1 : Nat) : Rat) < ((j + 1 : Nat) : Rat))
    (h11 : ∀ i ∈ positions steps "CredentialStatusRevalidated", ∀ j ∈ positions steps "CredentialStatusUpdated",
      ((i + 1 : Nat) : Rat) < ((j + 1 : Nat) : Rat)) :
    deep.IsAdmissibleTrace (actionsTrace steps) := by
  apply admissibleScenarioByKeys steps run distinct equal h2 ?_ h4 ?_ h6 h7 ?_ h9 ?_ h11
  · intro a ha b hb _
    exact h3 a.1 (position_of_observation ha) b.1 (position_of_observation hb)
  · intro a ha b hb _
    exact h5 a.1 (position_of_observation ha) b.1 (position_of_observation hb)
  · intro a ha b hb _
    exact h8 a.1 (position_of_observation ha) b.1 (position_of_observation hb)
  · intro a ha b hb _
    exact h10 a.1 (position_of_observation ha) b.1 (position_of_observation hb)

end Reference_SSI
