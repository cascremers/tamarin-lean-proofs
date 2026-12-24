import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationSignatures
import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationPublic

namespace edhoc.Authentication
open Tamarin.Semantics ConstructorOccurrence
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev enc (a b : M) : M := .app "senc" [a,b]
abbrev expand (a b : M) : M := .app "hkdfexpand" [a,b]
theorem encParts {a b x y : M} (eq : Q (enc a b) = Q (enc x y)) : Q a = Q x ∧ Q b = Q y := by
  have h := application_fields cipher [a,b] [x,y] (constructorOK _ (.inr (.inl rfl)) _) eq
  exact ⟨(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩
theorem expandParts {a b x y : M} (eq : Q (expand a b) = Q (expand x y)) : Q a = Q x ∧ Q b = Q y := by
  have h := application_fields expander [a,b] [x,y] (constructorOK _ (.inr (.inr (.inr (.inl rfl)))) _) eq
  exact ⟨(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩
theorem hashPart {a x : M} (eq : Q (hash a) = Q (hash x)) : Q a = Q x :=
  (List.cons.inj (application_fields hasher [a] [x] (constructorOK _ (.inr (.inr (.inr (.inr rfl)))) _) eq)).1

abbrev tagBit (s : String) (x : C) := (tagModel s).onClass (tagOK s) x []
theorem badTag {x y : C} (eq : x=y) (s : String) (l : tagBit s x = true) (r : tagBit s y = false) : False :=
  Bool.noConfusion (l.symm.trans ((congrArg (tagBit s) eq).trans r))

abbrev macNo (resp : Bool) := if resp then 48 else 68
abbrev macPeer (resp : Bool) := if resp then "gR.1" else "gI.2"
abbrev macVar (resp : Bool) := mv (if resp then "mac.1" else "mac3.1")
abbrev macArg (resp : Bool) (i : Nat) := sub (eventArg (macNo resp) 0) i

/-- A DH-mode MAC authenticates a group share. The Honnest event of these
two source lemmas instead records a signing public key. -/
theorem macNotSigningKey {ex i σ k} (resp : Bool) (valid : Valid ex) (fire : Fire ex i (ruleAt (macNo resp)) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (peer : Q (V σ (macPeer resp)) = Q (pk k)) : False := by
  let body := (macArg resp 0).inst σ
  let key := (macArg resp 1).inst σ
  have checked : Q (σ (macVar resp)) = Q (enc body key) := by
    have eq := restrictedEquality (macNo resp) (by cases resp <;> decide) valid fire adm θ sorts
    cases resp <;> exact eq.symm
  have marked : DHObservation.marked (Domain.view (Domain.selected ex) (Q key)) = true := by
    cases resp
    · exact Domain.markedPower peer (Domain.scalarObservation valid fire "y.1" 56 (by decide) (arg0 68) (.head _) rfl)
    · exact Domain.markedPower peer (Domain.scalarObservation valid fire "x1.1" 39 (by decide) (arg0 48) (.head _) rfl)
  let p := arg0 (macNo resp)
  have dirty := dirtyVariable (symbol := cipher) (guard := exactArgs [Q body,Q key]) (σ := σ) (p := p)
    (t := .var (macVar resp)) (v := macVar resp) (args := [body,key])
    (constructorOK _ (.inr (.inl rfl)) _) columns (by cases resp <;> decide +kernel) (by cases resp <;> decide +kernel)
    checked (decide_eq_true rfl)
  obtain ⟨ep,found,τ,j,lt,made,hit⟩ := earlier cipher _ _ columns valid fire p (by cases resp <;> exact .head _) dirty
  change ep ∈ [originSite cipher 35 0,originSite cipher 51 0,originSite cipher 51 1,originSite cipher 61 0,
    originSite cipher 61 1,originSite cipher 75 0,originSite cipher 124 0] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have fields := arguments_of_hit hit
  all_goals have first := (List.cons.inj fields).1
  all_goals have second := (List.cons.inj (List.cons.inj fields).2).1
  all_goals try
    cases resp <;> first | exact badTag (pairParts (expandParts second).2).2 "TagK_3ae" rfl rfl |
                            exact badTag (pairParts (expandParts second).2).2 "TagK_2e" rfl rfl
  all_goals try
    cases resp <;> exact Domain.distinctShare _ _ (((pairParts (pairParts first).2).1).trans peer)
  have known := Domain.premise valid made ((ruleAt 124).premises.getD 1 noFact) (.tail _ (.head _))
  have clear : DHObservation.marked (Domain.view (Domain.selected ex) (Q (V τ "x2"))) = false := (known.1 []).2
  change Q (V τ "x2") = Q key at second
  rw [second,marked] at clear
  contradiction

end
end edhoc.Authentication
