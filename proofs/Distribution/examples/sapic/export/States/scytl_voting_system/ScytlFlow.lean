import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlOrigin

namespace Scytl_Voting_System.Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

abbrev Cast (ctx : Context) (xs : List M) :=
  ∃ p g k id c w ec pk z y j, xs = [p,key g,k,id,box c w ec pk z,y,signed k (fc g id)] ∧
    Built j ∧ Built c ∧ Built w ∧ Built ec ∧ Built z ∧ ValidBallot p id j c w ec pk z ∧
    ∀ a, id = honest a → Confirmed ctx id g j

abbrev Happy (ctx : Context) (xs : List M) :=
  ∃ id g j, xs = [id,key g,j] ∧ Recorded ctx id g j

-- Only retain fields used by a later check on a successful branch.
def state (ctx : Context) (name : String) (xs : List M) : Prop :=
  let v := fun n => xs.getD n yes
  match name with
  | "In" | "K" | "Out" => Safe ctx (v 0)
  | "Fr" => Atom (v 0)
  | "HasVoted" => Cast ctx xs
  | "HappyUser" => Happy ctx xs
  | "State_1" =>
      Atom (v 0)
  | "State_11" =>
      Atom (v 0)
  | "State_111" =>
      Atom (v 0) ∧ Atom (v 1)
  | "State_1111" =>
      Atom (v 0) ∧ Atom (v 1)
  | "State_11111" =>
      (Atom (v 0) ∧ Atom (v 2)) ∧ (Global ctx (v 1))
  | "State_111111" =>
      (Atom (v 0) ∧ Atom (v 2)) ∧ (Global ctx (v 1))
  | "State_1111111" =>
      (Atom (v 0) ∧ Atom (v 3)) ∧ (Global ctx (v 1) ∧ Atom (v 2))
  | "State_11111111" =>
      (Atom (v 1) ∧ Atom (v 4)) ∧ (Global ctx (v 2) ∧ Atom (v 3) ∧ Atom (v 0))
  | "State_111111111" =>
      (Atom (v 1) ∧ Atom (v 4)) ∧ (Global ctx (v 2))
  | "State_1111111111" =>
      (Atom (v 1) ∧ Atom (v 5)) ∧ (Global ctx (v 2) ∧ Atom (v 4))
  | "State_11111111111" =>
      (Atom (v 1) ∧ Atom (v 6)) ∧ (Global ctx (v 2) ∧ Atom (v 4) ∧ Atom (v 5))
  | "State_111111111111" =>
      (Atom (v 1) ∧ Atom (v 7)) ∧ (Global ctx (v 2) ∧ Atom (v 4) ∧ Atom (v 5) ∧ Atom (v 6))
  | "State_1111111111111" =>
      (Atom (v 1) ∧ Atom (v 8)) ∧ (Global ctx (v 2) ∧ Atom (v 4) ∧ Atom (v 5) ∧ Atom (v 6) ∧ Atom (v 7))
  | "State_11111111111111" =>
      (Atom (v 1) ∧ Atom (v 8)) ∧ (Global ctx (v 2) ∧ Atom (v 4) ∧ Atom (v 5))
  | "State_111111111111111" =>
      Global ctx (v 2) ∧ Atom (v 4) ∧ Atom (v 5)
  | "State_1111111111111111" =>
      Session ctx (v 2) (v 3) ∧ Atom (v 5) ∧ Atom (v 6)
  | "State_11111111111111111" =>
      Session ctx (v 2) (v 3) ∧ Atom (v 5) ∧ Atom (v 6)
  | "State_11111111111111112" =>
      Session ctx (v 2) (v 3) ∧ Atom (v 5) ∧ Atom (v 6)
  | "State_111111111111111111" =>
      Session ctx (v 2) (v 3) ∧ Atom (v 5) ∧ Atom (v 6)
  | "State_111111111111111112" =>
      Session ctx (v 2) (v 3) ∧ Atom (v 5) ∧ Atom (v 6)
  | "Semistate_1111111111111111111" =>
      Session ctx (v 2) (v 3) ∧ Atom (v 5) ∧ Atom (v 6)
  | "State_1111111111111111111" =>
      Session ctx (v 2) (v 3) ∧ Atom (v 5) ∧ Atom (v 6)
  | "State_11111111111111111111" =>
      Session ctx (v 3) (v 4) ∧ Atom (v 6) ∧ Atom (v 7) ∧ Safe ctx (v 0)
  | "State_111111111111111111111" =>
      Session ctx (v 3) (v 5) ∧ Atom (v 7) ∧ Atom (v 8) ∧ Safe ctx (v 0)
  | "State_1111111111111111111111" =>
      Session ctx (v 3) (v 5) ∧ Atom (v 7) ∧ Atom (v 8) ∧ Safe ctx (v 0)
  | "State_11111111111111111111111" =>
      Session ctx (v 3) (v 5) ∧ Atom (v 7) ∧ Atom (v 8) ∧ Safe ctx (v 0)
  | "State_111111111111111111111111" =>
      Session ctx (v 3) (v 5) ∧ Atom (v 8)
  | "State_1111111111111111111111111" =>
      Session ctx (v 5) (v 7) ∧ Atom (v 10) ∧ Safe ctx (v 0)
  | "State_11111111111111111111111111" =>
      Session ctx (v 5) (v 7) ∧ Atom (v 10) ∧ Safe ctx (v 0)
  | "State_111111111111111111111111111" =>
      Session ctx (v 5) (v 7) ∧ Atom (v 10) ∧ (v 1) = (v 7)
  | "State_1111111111111111111111111111" =>
      Session ctx (v 5) (v 7) ∧ Atom (v 10) ∧ (v 1) = (v 7) ∧ Confirmed ctx (honest (v 6)) (v 5) (v 1)
  | "State_11111111111111111111111111111" =>
      Session ctx (v 5) (v 7) ∧ (v 1) = (v 7)
  | "State_111111111111111111111111111111" =>
      Session ctx (v 6) (v 8) ∧ (v 1) = (v 8) ∧ Safe ctx (v 14)
  | "State_1111111111111111111111111111111" =>
      Session ctx (v 6) (v 8) ∧ (v 1) = (v 8) ∧ Safe ctx (v 14)
  | "State_11111111111111111111111111111111" =>
      Recorded ctx (honest (v 7)) (v 6) (v 1)
  | "State_111111111111111112111" =>
      Voter ctx (v 2)
  | "State_1111111111111111121111" =>
      Voter ctx (v 2)
  | "Semistate_111111111111111121" =>
      Session ctx (v 2) (v 3)
  | "State_111111111111111121" =>
      Session ctx (v 2) (v 3)
  | "State_1111111111111111211" =>
      Session ctx (v 2) (v 3)
  | "State_11111111111111112111" =>
      Session ctx (v 8) (v 9)
  | "State_111111111111111121111" =>
      Session ctx (v 8) (v 9) ∧ (v 4) = pkey (key (v 1))
  | "State_1111111111111111211111" =>
      Session ctx (v 8) (v 9) ∧ (v 4) = pkey (key (v 1)) ∧ Checked (pkey (key (v 7))) (v 1) (v 0) (v 2) (v 5) (v 3)
  | "State_11111111111111112111111" =>
      Session ctx (v 8) (v 9) ∧ (v 4) = pkey (key (v 1)) ∧ Checked (pkey (key (v 7))) (v 1) (v 0) (v 2) (v 5) (v 3)
  | "State_111111111111111121111111" =>
      Session ctx (v 9) (v 10) ∧ (v 5) = pkey (key (v 2)) ∧ Checked (pkey (key (v 8))) (v 2) (v 1) (v 3) (v 6) (v 4)
  | "State_1111111111111111211111112" =>
      Session ctx (v 9) (v 10) ∧ (v 5) = pkey (key (v 2)) ∧ Checked (pkey (key (v 8))) (v 2) (v 1) (v 3) (v 6) (v 4)
  | "State_11111111111111112111111121" =>
      Session ctx (v 9) (v 10) ∧ (v 5) = pkey (key (v 2)) ∧ Checked (pkey (key (v 8))) (v 2) (v 1) (v 3) (v 6) (v 4)
  | "State_111111111111111121111111211" =>
      Session ctx (v 9) (v 10) ∧ (v 5) = pkey (key (v 2)) ∧ Checked (pkey (key (v 8))) (v 2) (v 1) (v 3) (v 6) (v 4)
  | "State_1111111111111111211111112111" =>
      Session ctx (v 9) (v 10) ∧ ValidBallot (pkey (key (v 8))) (v 2) (v 10) (v 1) (v 6) (v 3) (v 5) (v 4)
  | "State_11111111111111112111111121111" =>
      Session ctx (v 9) (v 10) ∧ ValidBallot (pkey (key (v 8))) (v 2) (v 10) (v 1) (v 6) (v 3) (v 5) (v 4)
  | "State_111111111111111121111111211111" =>
      Session ctx (v 10) (v 11) ∧ ValidBallot (pkey (key (v 9))) (v 3) (v 11) (v 1) (v 7) (v 4) (v 6) (v 5) ∧ Safe ctx (v 2)
  | "State_1111111111111111211111112111111" =>
      Session ctx (v 10) (v 11) ∧ ValidBallot (pkey (key (v 9))) (v 3) (v 11) (v 1) (v 7) (v 4) (v 6) (v 5) ∧ (v 2) = weight (key (v 3)) (auth (v 3)) ∧ (∀ b, (v 3) = honest b → Confirmed ctx (v 3) (v 10) (v 11))
  | "State_11111111111111112111111121111111" =>
      Session ctx (v 10) (v 11) ∧ Recorded ctx (v 3) (v 10) (v 11) ∧ (v 2) = weight (key (v 3)) (auth (v 3))
  | _ => True

abbrev HoldsAt (ctx : Context) (p : GFact FV PV E) := state ctx p.name (p.args.map view)
abbrev Rules := deep.protocolAndDeductionRules

abbrev Preserves (ctx : Context) (r : Rule) :=
  ∀ {i σ}, IsFire ctx.ex i r σ →
    (∀ p ∈ r.premises, HoldsAt ctx (p.inst E σ)) →
    ∀ q ∈ r.conclusions ++ r.actions, HoldsAt ctx (q.inst E σ)

end Scytl_Voting_System.Safety.Check
