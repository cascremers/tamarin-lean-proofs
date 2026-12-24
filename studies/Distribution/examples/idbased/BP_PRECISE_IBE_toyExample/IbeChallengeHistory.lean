import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeChallengeMask
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.ExecutionInvariant

namespace PreciseIBE
open Tamarin.Semantics
open Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev GS := GSubst FV PV
abbrev F (σ : GS) (s : String) := σ ⟨s,.fresh⟩
abbrev V (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev P (σ : GS) (s : String) := σ ⟨s,.pub⟩
abbrev R (i : Nat) := theory.rules.getD i freshRule
abbrev row (s : String) (xs : List C) : GFact FV PV E := ⟨s,false,xs⟩
abbrev Run := Execution FV PV E
abbrev Fire (ex : Run) := Execution.Fired theory ex
abbrev Valid (ex : Run) := ex.Valid theory.sig theory.protocolAndDeductionRules
abbrev G := GroundRuleInstance FV PV E
abbrev Bob := Q (lit "Bob")
abbrev Alice := Q (lit "Alice")
abbrev reveal (kind : String) (x : C) := row "Reveal" [Q (lit kind),x]
abbrev noFr := theory.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr"))

structure History where
  ex : Run
  valid : Valid ex
  both : Bool
  noMaster : ∀ t, ¬ ex.trace.actionOccursAt (reveal "MASTER_KEY" (Q (lit "PKG"))) t
  noBob : ∀ t, ¬ ex.trace.actionOccursAt (reveal "USER_KEY" Bob) t
  noAlice : both = true → ∀ t, ¬ ex.trace.actionOccursAt (reveal "USER_KEY" Alice) t
  noResponse : both = false → ∀ {i σ}, ¬ Fire ex i (R 5) σ

def History.select (h : History) (test : G → C → Bool) (n : FV) : Bool :=
  let q := Q (.fresh n)
  decide (∃ (i : Nat) (hi : i < h.ex.seq.length), row "Fr" [q] ∈ h.ex.seq[i].1.premises ∧ test h.ex.seq[i].1 q = true)

theorem History.read {i r σ} (h : History) (fire : Fire h.ex i r σ) (test : G → C → Bool) (n : FV)
    (fr : row "Fr" [Q (.fresh n)] ∈ (r.inst E σ).premises) :
    h.select test n = test (r.inst E σ) (Q (.fresh n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [History.select,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hfr,marked⟩
    have clean : noFr = true := by decide +kernel
    obtain rfl := h.ex.fresh_consumers_unique h.valid (fun rr hr p hp =>
      bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) _
      fire.within hj (fire.same ▸ fr) hfr
    exact fire.same ▸ marked
  · exact fun marked => ⟨i,fire.within,fire.same ▸ fr,fire.same ▸ marked⟩

abbrev arg (g : G) (prem field : Nat) : C := (((g.premises[prem]?).bind (fun f => f.args[field]?))).getD (Q (lit ""))
abbrev has (g : G) (action : String) : Bool := g.actions.any (·.name == action)
def firstTag (g : G) (q : C) := has g "Once" || (has g "Step" && decide (arg g 2 0 = q))
def challengeTag (g : G) (q : C) := has g "Step" && decide (arg g 1 0 = q)
abbrev History.first (h : History) := h.select firstTag
abbrev History.incoming (h : History) (q : C) := marked Bob h.first q
abbrev decryptKey (g : G) := MsgE.applySym "em" [arg g 0 3,MsgE.applySym "fst" [arg g 1 0]]
/-- Mark a responder's ephemeral scalar exactly when its input pad protects
a challenge. Repeating the test on the ground premises makes the choice
independent of the substitution used to describe this firing. -/
def History.secondTag (h : History) (g : G) (q : C) := has g "Once" ||
  (has g "Running" && decide (arg g 2 0 = q) && h.incoming (decryptKey g))
abbrev History.second (h : History) := h.select h.secondTag
abbrev History.outgoing (h : History) (q : C) := h.both && marked Alice h.second q
def History.masks (h : History) : Masks := ⟨h.incoming,h.outgoing,h.select challengeTag⟩

theorem decryptBob (σ : GS) : decryptKey ((R 5).inst E σ) = Q (em (V σ "User_sk") (V σ "U")) := by
  change MsgE.applySym "em" [Q (V σ "User_sk"), MsgE.applySym "fst" [Q (tuple (V σ "U") (V σ "V"))]] = _
  rw [TupleTags.left_pair (by exact .head _)]
  exact (Msg.cls_app (E := E) "em" [V σ "User_sk",V σ "U"]).symm

/-- Scalar weights track the two kinds of ephemeral keys independently.
The payload interpretation classifies freshly allocated challenges. -/
theorem History.tags {i r σ} (h : History) (fire : Fire h.ex i r σ) (s : String)
    (fr : row "Fr" [Q (F σ s)] ∈ (r.inst E σ).premises) :
    let g := r.inst E σ
    let x := F σ s
    (weight Bob h.first x = if firstTag g (Q x) then 1 else 0) ∧
    (weight Alice h.second x = if h.secondTag g (Q x) then 1 else 0) ∧
    (h.masks.bits (Q x) = fun _ => challengeTag g (Q x)) := by
  obtain ⟨n,value⟩ := fire.sorted ⟨s,.fresh⟩
  change F σ s = .fresh n at value
  dsimp only
  rw [value] at fr ⊢
  exact ⟨congrArg (fun b => if b then (1 : Int) else 0) (h.read fire _ n fr),
    congrArg (fun b => if b then (1 : Int) else 0) (h.read fire _ n fr),
    congrArg (fun b => fun _ : List Bool => b) (h.read fire _ n fr)⟩

end
end PreciseIBE
