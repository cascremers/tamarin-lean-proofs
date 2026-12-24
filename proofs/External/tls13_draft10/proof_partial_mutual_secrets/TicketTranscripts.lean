import External.tls13_draft10.proof_partial_mutual_secrets.TicketOrigin
import TamarinDyLean.ProtocolProofs.FreeConstructors

namespace TLS_13_secrets.TicketTranscripts
open Tamarin.Semantics GroundExecution ServerCredentials CachedConfig TicketOrigin

abbrev bare (pre ext y req sk sig : Message) :=
  pair (pair pre (pair ext (pair y (pair req (pk sk))))) sig
abbrev wrapped (prev sk sig : Message) := pair (pair prev (pk sk)) sig

inductive Record (ex : Exe) (owner : Q) : Q → Prop where
  | base {ρ i sk} (made : Execution.Fired T ex i R[0] ρ) (who : cls (pub ρ "A") = owner)
      (key : cls (fresh ρ "ltkA") = cls sk) (pre ext y req sig : Message) :
      Record ex owner (cls (bare pre ext y req sk sig))
  | wrap {m : Message} (prev : Record ex owner (cls m)) (sk sig : Message) :
      Record ex owner (cls (wrapped m sk sig))

private theorem different {a b k : Message} : cls (pair a b) ≠ cls (pk k) := by
  intro eq
  have name := (TamarinDyLean.free_application_fields ok (xs := [a,b]) (ys := [k]) (by decide : TamarinDyLean.freeSym T.sig "pair" = true)
    (by decide : TamarinDyLean.freeSym T.sig "pk" = true) (by decide : T.sig.hasSym "pair" 2 = true)
    (by decide : T.sig.hasSym "pk" 1 = true) eq).1
  exact (by decide : "pair" ≠ "pk") name

theorem sameOwner {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b x y}
    (client : Record ex a x) (server : Record ex b y) (same : x = y) : a = b := by
  induction client generalizing y with
  | base first who key pre ext power req sig =>
    cases server with
    | base other owner key' _ _ _ _ _ =>
      have pkEq := (parts (parts (parts (parts (parts same).1).2).2).2).2
      have skEq := SignatureOccurrence.publicKey_injective allowed pkEq
      exact (who.symm.trans (ServerCredentials.sameOwner valid first other ((key.trans skEq).trans key'.symm))).trans owner
    | wrap _ _ _ => exact False.elim (different (parts (parts same).1).2)
  | wrap old sk sig ih =>
    cases server with
    | base _ _ _ _ _ _ _ _ => exact False.elim (different (parts (parts same).1).2.symm)
    | wrap other _ _ => exact ih other (parts (parts same).1).1

def Session (ex : Exe) (client : Bool) (bound : Nat) (owner ss msg : Q) :=
  (Group ss ∧ Record ex owner msg) ∨ Use ex client bound owner ss

theorem later {ex : Exe} {client i j owner ss msg} (lt : i < j) (s : Session ex client i owner ss msg) :
    Session ex client j owner ss msg := by
  rcases s with full | ⟨σ,k,earlier,step,id,key⟩
  · exact Or.inl full
  · exact Or.inr ⟨σ,k,Nat.lt_trans earlier lt,step,id,key⟩

theorem wrap {ex : Exe} {client i owner ss} {m : Message} (sk sig : Message) (s : Session ex client i owner ss (cls m)) :
    Session ex client i owner ss (cls (wrapped m sk sig)) := by
  rcases s with ⟨group,cert⟩ | prior
  · exact Or.inl ⟨group,.wrap cert sk sig⟩
  · exact Or.inr prior

end TLS_13_secrets.TicketTranscripts
