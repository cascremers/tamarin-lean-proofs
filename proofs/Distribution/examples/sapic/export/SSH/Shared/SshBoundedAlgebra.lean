import Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.Theory
import TamarinDyLean.ProtocolProofs.ConstructorVerification
import TamarinDyLean.ProtocolProofs.AllocationCheck
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.ColumnInvariant
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace SSH.Bounded
open Tamarin.Semantics
open ConstructorOccurrence (Pattern Guard)
open Classical
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev pk (x : M) : M := .app "pk" [x]
abbrev hash (x : M) : M := .app "hash" [x]
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev share (s : M) : M := .app "exp" [lit "g",s]
abbrev payload (k a b : M) := pair (lit "server_sign") (hash (pair k (pair a b)))
abbrev R := deep.protocolAndDeductionRules
abbrev rules := R ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev Fire (ex : Exe) := Execution.Fired deep ex
abbrev Valid (ex : Exe) := ex.Valid deep.sig R
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s,false,xs⟩
abbrev tick (i : Nat) := ((i+1 : Nat) : Rat)
abbrev tests := ["ishash","isnest","issign"]
abbrev signer : Pattern := "sign_u"

theorem exposureOK (n : FV) : (Exposure.model n).Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | funext p; exact (Bool.xor_assoc ..).symm | funext p; exact Bool.xor_comm .. |
    funext p; exact Bool.xor_self .. | funext p; exact Bool.xor_false ..

theorem constructorOK (sym : String) (kind : sym = "sign_u" ∨ sym = "pk" ∨ sym = "hash")
    (g : Guard E) : (ConstructorOccurrence.model sym g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals rcases kind with rfl | rfl | rfl
    all_goals first | rfl | funext p; exact (Bool.xor_assoc ..).symm | funext p; exact Bool.xor_comm .. |
      funext p; exact Bool.xor_self .. | funext p; exact Bool.xor_false ..

theorem verifyOK (g : ConstructorOccurrence.SignatureGuard E) :
    (ConstructorOccurrence.verificationWithTests tests signer g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.verificationWithTests_fst,ConstructorOccurrence.verificationWithTests_fst]
    exact constructorOK _ (.inl rfl) _ e he σ
  · repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
    all_goals first | rfl | funext p; exact (Bool.xor_assoc ..).symm | funext p; exact Bool.xor_comm .. |
      funext p; exact Bool.xor_self .. | funext p; exact Bool.xor_false .. | funext p; exact Bool.not_or_self ..

theorem pkInjective {x y : M} (eq : Q (pk x) = Q (pk y)) : Q x = Q y :=
  (List.cons.inj (ConstructorOccurrence.application_fields "pk" [x] [y] (constructorOK _ (.inr (.inl rfl)) _) eq)).1
theorem hashInjective {x y : M} (eq : Q (hash x) = Q (hash y)) : Q x = Q y :=
  (List.cons.inj (ConstructorOccurrence.application_fields "hash" [x] [y] (constructorOK _ (.inr (.inr rfl)) _) eq)).1

theorem pairParts {a b x y : M} (eq : Q (pair a b) = Q (pair x y)) : Q a = Q x ∧ Q b = Q y := by
  have left := congrArg (fun q : C => MsgE.applySym "fst" [q]) eq
  have right := congrArg (fun q : C => MsgE.applySym "snd" [q]) eq
  rw [TupleTags.left_pair (by exact .head _),TupleTags.left_pair (by exact .head _)] at left
  rw [TupleTags.right_pair (by exact .tail _ (.head _)),TupleTags.right_pair (by exact .tail _ (.head _))] at right
  exact ⟨left,right⟩

theorem serverFields {k a b k' a' b'} (eq : Q (payload k a b) = Q (payload k' a' b')) :
    Q k = Q k' ∧ Q a = Q a' ∧ Q b = Q b' := by
  have h := pairParts (hashInjective (pairParts eq).2)
  exact ⟨h.1,pairParts h.2⟩

end
end SSH.Bounded
