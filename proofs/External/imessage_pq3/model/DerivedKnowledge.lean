import External.imessage_pq3.model.AuthenticatedPacket
import TamarinDyLean.ProtocolProofs.BranchingConstructor

namespace iMessagePQ3.DerivedKnowledge
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site exactArgs)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

abbrev hk (x y : M) : M := .app "hkdf" [x,y]
noncomputable abbrev marked (xs : List Q) := model ops (some "hkdf") (exactArgs xs) (fun _ => clear)

theorem mark (wanted : List Q) (x y : M) : ((marked wanted).eval (hk x y)).2 =
    fun _ => exactArgs wanted [cls x,cls y] := by
  exact markedApplication ops "hkdf" _ [x,y]

theorem arguments {τ : GSubst FV PV} {args : List TheoryTerm} {wanted : List Q}
    (hit : value ops (some "hkdf") (exactArgs wanted) (fun _ => clear) τ (.application args) ≠ clear) :
    members (E := E) τ args = wanted := by
  exact argumentsOfHit ops _ hit

private def distinct (tag : String) : TheoryTerm → Bool
  | .pub s => s.toUTF8 != tag.toUTF8
  | .app "pair" [_,_] => true
  | _ => false

private theorem distinctClass (tag : String) (σ : GSubst FV PV) (x : TheoryTerm) (h : distinct tag x = true) :
    cls (x.inst σ) ≠ cls (lit tag) := by
  unfold distinct at h
  split at h
  next s =>
    intro eq
    have same := AuthenticatedPacket.ok.respects TamarinDyLean.inj_id eq
    change TamarinDyLean.vl T.sig id (.pub s.toUTF8) = TamarinDyLean.vl T.sig id (.pub tag.toUTF8) at same
    rw [TamarinDyLean.vl_pub,TamarinDyLean.vl_pub] at same
    have e := TamarinDyLean.pvOf_inj same
    exact (bne_iff_ne.mp h) e
  next a b =>
    exact Ne.symm (TamarinDyLean.public_ne_constructor AuthenticatedPacket.ok tag.toUTF8 (f := "pair")
      (by decide +kernel) [a.inst σ,b.inst σ] (by decide : T.sig.hasSym "pair" 2 = true))
  next => contradiction

def ignoreTag (tag : String) (_ : Rule) : Site → Bool
  | .variable v => v.sort != .msg
  | .application [_,t] => distinct tag t
  | _ => false

theorem ignoreClear (key : Q) (tag : String) {ex : Exe} {r i σ} (fire : Execution.Fired T ex i r σ)
    (s : Site) (skip : ignoreTag tag r s = true) :
    value ops (some "hkdf") (exactArgs [key,cls (lit tag)]) (fun _ => clear) σ s = clear := by
  classical
  cases s with
  | «variable» v =>
    change ((marked _).eval (σ v)).2 = clear
    have sort := fire.sorted v
    cases hv : v.sort <;> rw [hv] at sort
    all_goals first
      | obtain ⟨_,raw⟩ := sort; rw [raw]; rfl
      | exact naturalClear .derivation _ _ _ sort
      | simp [ignoreTag,hv] at skip
  | application xs =>
    cases xs with | nil => contradiction | cons a xs =>
    cases xs with | nil => contradiction | cons b xs =>
    cases xs with
    | nil =>
      funext path
      apply decide_eq_false
      exact fun eq => distinctClass tag σ b skip (List.cons.inj (List.cons.inj eq).2).1
    | cons => contradiction

/-- Only sites with the selected derivation tag can explain a matching key in an input. -/
theorem origin (cols : Columns) {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {t : TheoryTerm} (sel : t ∈ select cols p) (x : M) (tag : String)
    (same : cls (t.inst σ) = cls (hk x (lit tag))) :
    ∃ ep ∈ sites ops (some "hkdf") cols (ignoreTag tag) rules, ∃ τ j, j < i ∧ Execution.Fired T ex j ep.1 τ ∧
      value ops (some "hkdf") (exactArgs [cls x,cls (lit tag)]) (fun _ => clear) τ ep.2 ≠ clear := by
  exact applicationOrigin ops "hkdf" [x,lit tag] cols (ignoreTag tag) (laws .derivation _ _) valid fire p mem sel same
    (fun _ cur _ s h => ignoreClear _ _ cur s h)

end iMessagePQ3.DerivedKnowledge
