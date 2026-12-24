import Distribution.examples.experiments.DJB.DjbPartner

namespace DJB.Protection
open Tamarin.Semantics DHObservation
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {ex : Exe} {σ : GS} {i : Nat}

/-- Before acceptance protect the client's exponent together with the server's
long-term exponent. For the entire run protect it together with the responder's
fresh exponent, whose origin was established in the first phase. -/
def Selected (ex : Exe) (i : Nat) (σ : GS) (cut : Nat) (b : C) : Prop :=
  (cut = i ∧ Registered ex (Q (P σ "R")) b) ∨
    (∃ j τ, Fire ex j R[3] τ ∧ Q (F τ "ekR") = b ∧ Q (share (F τ "ekR")) = Q (V σ "Y"))

theorem checked (t : Test ex i σ) {cut b} (choice : Selected ex i σ cut b) :
    Checks ex (policy ex i σ cut b) cut := by
  have a := (initOrigin t.ok t.fire).1
  have diff {tag x} (src : Origin ex tag x) (h : tag ≠ "Ltk") (g : tag ≠ "Resp_1") : x ≠ b := by
    rcases choice with ⟨_,_,_,f,_,rfl⟩|⟨_,_,f,rfl,_⟩
    · exact distinct t.ok src (registration f) h
    · exact distinct t.ok src (origin f (.tail _ (.head _)) rfl : Origin ex "Resp_1" _) g
  let p := policy ex i σ cut b
  refine ⟨t.ok,.inl (.inl rfl),fun {_ _} _ => .inl (.inr ⟨_,rfl⟩),?_,?_,?_,?_,?_⟩
  · intro j τ f
    have src : Origin ex "Resp_1" (Q (F τ "cookie")) := origin f (.tail _ (.tail _ (.head _))) rfl
    refine ⟨.inr (.inl ⟨j,τ,f,rfl⟩),safeFresh f (distinct t.ok src a (by decide)) ?_⟩
    rcases choice with ⟨_,_,_,g,_,rfl⟩|⟨_,_,g,rfl,_⟩
    · exact distinct t.ok src (registration g) (by decide)
    · exact cookieDiff t.ok f g
  · intro j τ lt f hy
    by_cases same : Q (F τ "ekI") = Q (F σ "ekI")
    · have ij := initUnique t.ok f t.fire same
      exact ⟨.inr (.inr (.inr ⟨ij ▸ lt,samePayload t.ok t.fire f same⟩)),fun released => (t.self (same ▸ released)).elim⟩
    · have src := (initOrigin t.ok f).1
      have unmarked := excluded f same (diff src (by decide) (by decide))
      have safe := p.hashSafe (p.powSafe hy unmarked)
      exact ⟨.inl safe.1,fun _ => safe⟩
  · intro j τ _ f hx key rev
    have src := (respOrigin t.ok f).1
    have ne := distinct t.ok src a (by decide)
    by_cases same : Q (F τ "ekR") = b
    · rcases choice with ⟨_,_,_,g,_,rfl⟩|⟨k,δ,g,rfl,shareEq⟩
      · exact (distinct t.ok src (registration g) (by decide) same).elim
      rcases key with pub|marked
      · exact ⟨pub,hx.2⟩
      obtain ⟨ci,cr,cx⟩ := bindNames t.ok t.fire f (payloadOf marked)
      have er : Q (share (F τ "ekR")) = Q (share (F δ "ekR")) := by
        unfold share pow Q
        simp only [Msg.cls_app,List.map_cons,List.map_nil,same]
      exact (t.partner f ci cr cx (er.trans shareEq) rev).elim
    · exact p.powSafe hx (excluded f ne same)
  · intro j τ lt f
    obtain ⟨ep,found,δ,_,_,g,eq⟩ := f.origin t.ok R[5].premises[0] (.head _)
    change ep ∈ [(R[0],R[0].conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    have key : Q (F δ "ltk") = Q (V τ "k") := congrArg (field 1) eq
    rw [← key]
    refine safeFresh g (distinct t.ok (registration g) a (by decide)) ?_
    rcases choice with ⟨rfl,reg⟩|⟨_,_,l,rfl,_⟩
    · intro same
      have id := owner t.ok ⟨_,δ,g,show Q (P δ "A") = Q (P τ "A") from congrArg (field 0) eq,same⟩ reg
      apply t.quiet j lt
      rw [← id]
      exact (f.firingAt t.ok).action _ (.head _)
    · exact distinct t.ok (registration g) (origin l (.tail _ (.head _)) rfl : Origin ex "Resp_1" _) (by decide)
  · intro j τ f
    have src : Origin ex "K" (Q (F τ "x")) := origin f (.head _) rfl
    exact safeFresh f (distinct t.ok src a (by decide)) (diff src (by decide) (by decide))

theorem authenticated (t : Test ex i σ) : ∃ j τ, Fire ex j R[3] τ ∧ Q (share (F τ "ekR")) = Q (V σ "Y") := by
  obtain ⟨_,_,j,δ,g,id,pk⟩ := initOrigin t.ok t.fire
  let b := Q (F δ "ltk")
  let p := policy ex i σ i b
  have checks := checked t (cut := i) (b := b) (.inl ⟨rfl,j,δ,g,id,rfl⟩)
  have input : p.Safe (Q (tup (P σ "R") (tup (P σ "I") (enc (tup (V σ "Y") (V σ "cookie"))
      (hash (pow (V σ "pkR") (F σ "ekI"))))))) :=
    checks.earlier t.fire (Nat.le_refl _) R[2].premises[1] (.tail _ (.head _))
  simp only [p.pairSafe,p.encSafe] at input
  exact replyOf (input.2.2.2.resolve_left (secret t.fire g "ekI" "ltk" _ pk))

theorem hidden (t : Test ex i σ) {time : Rat} (obs : ex.trace.actionOccursAt (row "K" [Q (ikey σ)]) time) : False := by
  obtain ⟨j,τ,g,eq⟩ := authenticated t
  let b := Q (F τ "ekR")
  let p := policy ex i σ ex.seq.length b
  have checks := checked t (cut := ex.seq.length) (b := b) (.inr ⟨j,τ,g,rfl,eq⟩)
  have safe : p.Safe (Q (ikey σ)) :=
    Execution.valid_action_invariant (T := deep) t.ok (p.holds ex)
      (fun f => checks.preserve f.within f) obs
  exact secret t.fire g "ekI" "ekR" _ eq safe.1

end
end DJB.Protection
