import Distribution.examples.experiments.DJB.DjbMessages

namespace DJB.Protection
open Tamarin.Semantics DHObservation
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem hashPow {a b x y : M} (h : Q a = Q b) (e : Q x = Q y) :
    Q (hash (pow a x)) = Q (hash (pow b y)) := by
  unfold hash pow Q
  simp only [Msg.cls_app,List.map_cons,List.map_nil,h,e]

theorem exchange (x y : M) : Q (hash (pow (share x) y)) = Q (hash (pow (share y) x)) := by
  let mul (u v : M) : M := .app "mult" [u,v]
  have commute : Q (mul x y) = Q (mul y x) :=
    Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 4) (by decide)) (fun i => if i = 0 then x else y))
  have nested (u v : M) : Q (pow (share u) v) = Q (pow (lit "g") (mul u v)) :=
    Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 5) (by decide))
      (fun i => if i = 0 then lit "g" else if i = 1 then u else v))
  have cong {u v : M} (h : Q u = Q v) : Q (hash u) = Q (hash v) :=
    by unfold Q hash; rw [Msg.cls_app,Msg.cls_app]; exact congrArg (fun q : C => MsgE.applySym "h" [q]) h
  exact (cong (nested x y)).trans ((hashPow rfl commute).trans (cong (nested y x)).symm)

variable {ex : Exe} {σ τ : GS} {i j : Nat}
theorem bindNames (ok : Valid ex) (test : Fire ex i R[2] σ) (resp : Fire ex j R[4] τ)
    (payload : Q (finalPayload τ) = Q (outer σ)) :
    Q (P τ "I") = Q (P σ "I") ∧ Q (P τ "R") = Q (P σ "R") ∧ Q (V τ "X") = Q (share (F σ "ekI")) := by
  obtain ⟨_,regI,_,α,fa,ea,pa⟩ := initOrigin ok test
  obtain ⟨_,regR,_,β,fb,eb,pb⟩ := respOrigin ok resp
  obtain ⟨pk,ciph⟩ := parts payload
  obtain ⟨x,keys⟩ := encParts ciph
  have sk := shareInj fb test (pb.trans pk)
  have he := (hashPow pk.symm rfl).trans (keys.trans (hashPow pa.symm rfl))
  have swapped := he.trans (exchange (F α "ltk") (F σ "ltkI"))
  have same := staticInj resp fa swapped ⟨_,rfl⟩
  exact ⟨owner ok ⟨_,β,fb,eb,sk⟩ regI,owner ok regR ⟨_,α,fa,ea,same.symm⟩,x⟩

theorem samePayload (ok : Valid ex) (test : Fire ex i R[2] σ) (other : Fire ex j R[2] τ)
    (same : Q (F τ "ekI") = Q (F σ "ekI")) : Q (outer τ) = Q (outer σ) := by
  obtain rfl := initUnique ok other test same
  have eq := other.same.symm.trans test.same
  have out := congrArg (fun g : GroundRuleInstance FV PV E => field 0 (g.conclusions.getD 1 (row "" []))) eq
  have whole : Q (tup (P τ "I") (tup (P τ "R") (tup (share (F τ "ekI")) (tup (V τ "cookie") (enc (outer τ) (ikey τ)))))) =
      Q (tup (P σ "I") (tup (P σ "R") (tup (share (F σ "ekI")) (tup (V σ "cookie") (enc (outer σ) (ikey σ)))))) := out
  exact (encParts (parts (parts (parts (parts whole).2).2).2).2).1

structure Test (ex : Exe) (i : Nat) (σ : GS) : Prop where
  ok : Valid ex
  fire : Fire ex i R[2] σ
  quiet : ∀ j, j < i → ¬ ex.trace.actionOccursAt (row "LtkRev" [Q (P σ "R")]) (tick j)
  self : ¬ Released ex (Q (F σ "ekI"))
  partner : ∀ {j τ}, Fire ex j R[4] τ →
    Q (P τ "I") = Q (P σ "I") → Q (P τ "R") = Q (P σ "R") →
    Q (V τ "X") = Q (share (F σ "ekI")) → Q (share (F τ "ekR")) = Q (V σ "Y") →
    ¬ Released ex (Q (F τ "ekR"))

def allowed (ex : Exe) (i : Nat) (σ : GS) (cut : Nat) (x : C) : Prop :=
  (x = Q (lit "0") ∨ ∃ u, x = Q (share u)) ∨
  (∃ j τ, Fire ex j R[3] τ ∧ x = Q (answer τ)) ∨
  (i < cut ∧ x = Q (outer σ))

abbrev policy (ex : Exe) (i : Nat) (σ : GS) (cut : Nat) (b : C) :=
  Policy.mk (select (Q (F σ "ekI")) b) (allowed ex i σ cut)

theorem payloadOf {cut} (h : allowed ex i σ cut (Q (finalPayload τ))) : Q (finalPayload τ) = Q (outer σ) := by
  rcases h with (h|⟨u,h⟩)|⟨k,δ,f,h⟩|⟨_,h⟩
  · exact (notPair (x := lit "0") (.inl h)).elim
  · exact (notPair (.inr h)).elim
  · exact (freshNotEnc f "cookie" (parts h).2).elim
  · exact h

theorem replyOf {x y : M} (h : allowed ex i σ i (Q (tup x y))) :
    ∃ j τ, Fire ex j R[3] τ ∧ Q (share (F τ "ekR")) = Q x := by
  rcases h with (h|⟨u,h⟩)|⟨k,δ,f,h⟩|⟨lt,_⟩
  · exact (notPair (x := lit "0") (.inl h)).elim
  · exact (notPair (.inr h)).elim
  · exact ⟨k,δ,f,(parts h).1.symm⟩
  · omega

end
end DJB.Protection
