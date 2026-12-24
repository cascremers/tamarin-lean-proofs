import External.imessage_pq3.model.SessionIndex
import TamarinDyLean.ProtocolProofs.FiringInduction
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace iMessagePQ3.RatchetKeys

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
open Tamarin.Semantics GroundExecution SessionIndex

abbrev Q := MsgE FV PV E
abbrev V := Value sourceTheory.sig
abbrev M := Msg FV PV
abbrev chainTag : V := .pub "chain_key"
abbrev derive (a b : V) : V := .app "hkdf" [a,b] (show sourceTheory.sig.hasSym "hkdf" 2 = true by decide)
abbrev left (a : V) : V := .app "prefix" [a] (show sourceTheory.sig.hasSym "prefix" 1 = true by decide)
abbrev right (a : V) : V := .app "suffix" [a] (show sourceTheory.sig.hasSym "suffix" 1 = true by decide)
structure Material where
  dh : V
  previous : V
  kem : V
  context : V

def Material.seed (m : Material) : V := derive (derive (derive m.dh m.previous) m.kem) m.context

/-- Symmetric ratchets advance the chain key and preserve the root and DH
secret from the most recent public-key ratchet. -/
inductive Linked : Q → Q → Q → Prop where
  | initial (m : Material) : Linked (cls (left m.seed).term) (cls m.dh.term) (cls (right m.seed).term)
  | advance {root dh : Q} (ck : V) (prior : Linked root dh (cls ck.term)) :
    Linked root dh (cls (derive ck chainTag).term)

theorem Linked.material {r d c} (h : Linked r d c) :
    ∃ m : Material, r = cls (left m.seed).term ∧ d = cls m.dh.term := by
  induction h with
  | initial m => exact ⟨m,rfl,rfl⟩
  | advance _ _ ih => exact ih

private theorem ok : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem cancel1 (f : String) (free : TamarinDyLean.freeSym sourceTheory.sig f = true)
    (decl : sourceTheory.sig.hasSym f 1 = true) {a b : V}
    (eq : cls (.app f [a.term]) = cls (.app f [b.term])) : cls a.term = cls b.term :=
  TamarinDyLean.free_application_argument ok (xs := [a.term]) (ys := [b.term]) free decl decl eq 0 rfl rfl a.built b.built

private theorem cancelFirst {a b c d : V} (eq : cls (derive a b).term = cls (derive c d).term) :
    cls a.term = cls c.term :=
  TamarinDyLean.free_application_argument ok (xs := [a.term,b.term]) (ys := [c.term,d.term]) (f := "hkdf") (by decide +kernel)
    (show sourceTheory.sig.hasSym "hkdf" 2 = true by decide)
    (show sourceTheory.sig.hasSym "hkdf" 2 = true by decide) eq 0 rfl rfl a.built c.built

private theorem cancelSecond {a b c d : V} (eq : cls (derive a b).term = cls (derive c d).term) :
    cls b.term = cls d.term :=
  TamarinDyLean.free_application_argument ok (xs := [a.term,b.term]) (ys := [c.term,d.term]) (f := "hkdf")
    (by decide +kernel) (show sourceTheory.sig.hasSym "hkdf" 2 = true by decide)
    (show sourceTheory.sig.hasSym "hkdf" 2 = true by decide) eq 1 rfl rfl b.built d.built

/-- The root fixes the complete direction-specific context used in its derivation. -/
theorem Material.sameContext {m n : Material} (h : cls (left m.seed).term = cls (left n.seed).term) :
    cls m.context.term = cls n.context.term :=
  cancelSecond (cancel1 "prefix" (by decide +kernel) (by decide) h)

/-- The previous root and the fresh KEM input are determined by the new root. -/
theorem Material.sameInputs {m n : Material} (h : cls (left m.seed).term = cls (left n.seed).term) :
    cls m.previous.term = cls n.previous.term ∧ cls m.kem.term = cls n.kem.term := by
  have mid := cancelFirst (cancel1 "prefix" (by decide +kernel) (by decide) h)
  exact ⟨cancelSecond (cancelFirst mid),cancelSecond mid⟩

theorem Linked.sameDH {r d c r' d' c'} (h : Linked r d c) (h' : Linked r' d' c') (same : r = r') : d = d' := by
  obtain ⟨m,rfl,rfl⟩ := h.material
  obtain ⟨n,rfl,rfl⟩ := h'.material
  exact cancelFirst (cancelFirst (cancelFirst (cancel1 "prefix" (by decide +kernel) (by decide) same)))

private theorem suffix_ne_advance (x a : V) : cls (right x).term ≠ cls (derive a chainTag).term := by
  intro eq
  have roots := (TamarinDyLean.free_application_fields ok (xs := [x.term]) (ys := [a.term,chainTag.term]) (f := "suffix") (g := "hkdf")
    (by decide +kernel) (by decide +kernel)
    (show sourceTheory.sig.hasSym "suffix" 1 = true by decide)
    (show sourceTheory.sig.hasSym "hkdf" 2 = true by decide) eq).1
  exact (by decide : ("suffix" : String) ≠ "hkdf") roots

theorem Linked.sameRoot {r d c r' d' c'} (h : Linked r d c) (h' : Linked r' d' c') (same : c = c') : r = r' := by
  induction h generalizing r' d' c' with
  | initial m =>
    cases h' with
    | initial n =>
      have seed := cancel1 "suffix" (by decide +kernel) (by decide) same
      exact Msg.cls_eq_iff.mpr (EqE.cong "prefix" [] [] (Msg.cls_eq_iff.mp seed))
    | advance ck _ => exact (suffix_ne_advance m.seed ck same).elim
  | advance ck _ ih =>
    cases h' with
    | initial m => exact (suffix_ne_advance m.seed ck same.symm).elim
    | advance ck' prev => exact ih prev (cancelFirst same)

private abbrev R := sourceTheory.rules
private def arg (f : GFact FV PV E) (i : Nat) : Q := f.args[i]?.getD (cls one)
private def stateLink (f : GFact FV PV E) : Prop :=
  Linked (arg f 13) (MsgE.applySym "exp" [arg f 8,arg f 4]) (arg f 14)

private theorem dhClass (p k : M) : MsgE.applySym "exp" [cls p,cls k] = cls (.app "exp" [p,k]) :=
  (Msg.cls_app "exp" [p,k]).symm

private def value {tr : Trace FV PV E} {t r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : TheoryTerm) (decl : p.declared sourceTheory.sig = true) : V :=
  ⟨p.inst σ, sourceTheory.built_term ok.natsyms fire.sorted p decl⟩

def material12 {tr : Trace FV PV E} {t σ} (current : FiringAt sourceTheory tr t R[12] σ) : Material :=
  ⟨value current (.app "exp" [(.var ⟨"theirEcdhPk", .msg⟩), (.var ⟨"ecdhSk", .fresh⟩)]) (by decide +kernel),
   value current (.pub "0") (by decide +kernel),
   value current (.var ⟨"kemSS", .fresh⟩) (by decide +kernel),
   value current (.app "pair" [(.var ⟨"Me", .pub⟩), (.app "pair" [(.app "pk" [(.var ⟨"idKey", .fresh⟩)]), (.app "pair" [(.var ⟨"Them", .pub⟩), (.var ⟨"theirIdPk", .msg⟩)])])]) (by decide +kernel)⟩

def material14 {tr : Trace FV PV E} {t σ} (current : FiringAt sourceTheory tr t R[14] σ) : Material :=
  ⟨value current (.app "exp" [(.var ⟨"theirEcdhPk", .msg⟩), (.var ⟨"ecdhSk", .fresh⟩)]) (by decide +kernel),
   value current (.pub "0") (by decide +kernel),
   value current (.app "decap" [(.var ⟨"kemEncap", .msg⟩), (.var ⟨"kemSk", .fresh⟩)]) (by decide +kernel),
   value current (.app "pair" [(.var ⟨"Them", .pub⟩), (.app "pair" [(.var ⟨"theirIdPk", .msg⟩), (.app "pair" [(.var ⟨"Me", .pub⟩), (.app "pk" [(.var ⟨"idKey", .fresh⟩)])])])]) (by decide +kernel)⟩

def material18 {tr : Trace FV PV E} {t σ} (current : FiringAt sourceTheory tr t R[18] σ) : Material :=
  ⟨value current (.app "exp" [(.var ⟨"theirEcdhPk", .msg⟩), (.var ⟨"ecdhSk", .fresh⟩)]) (by decide +kernel),
   value current (.var ⟨"rootKey", .msg⟩) (by decide +kernel),
   value current (.var ⟨"kemSS", .fresh⟩) (by decide +kernel),
   value current (.app "pair" [(.var ⟨"Me", .pub⟩), (.app "pair" [(.app "pk" [(.var ⟨"idKey", .fresh⟩)]), (.app "pair" [(.var ⟨"Them", .pub⟩), (.var ⟨"theirIdPk", .msg⟩)])])]) (by decide +kernel)⟩

def material19 {tr : Trace FV PV E} {t σ} (current : FiringAt sourceTheory tr t R[19] σ) : Material :=
  ⟨value current (.app "exp" [(.var ⟨"theirEcdhPk", .msg⟩), (.var ⟨"ecdhSk", .fresh⟩)]) (by decide +kernel),
   value current (.var ⟨"rootKey", .msg⟩) (by decide +kernel),
   value current (.pub "0") (by decide +kernel),
   value current (.app "pair" [(.var ⟨"Me", .pub⟩), (.app "pair" [(.app "pk" [(.var ⟨"idKey", .fresh⟩)]), (.app "pair" [(.var ⟨"Them", .pub⟩), (.var ⟨"theirIdPk", .msg⟩)])])]) (by decide +kernel)⟩

def material20 {tr : Trace FV PV E} {t σ} (current : FiringAt sourceTheory tr t R[20] σ) : Material :=
  ⟨value current (.app "exp" [(.var ⟨"theirEcdhPk", .msg⟩), (.var ⟨"ecdhSk", .fresh⟩)]) (by decide +kernel),
   value current (.var ⟨"rootKey", .msg⟩) (by decide +kernel),
   value current (.pub "0") (by decide +kernel),
   value current (.app "pair" [(.var ⟨"Them", .pub⟩), (.app "pair" [(.var ⟨"theirIdPk", .msg⟩), (.app "pair" [(.var ⟨"Me", .pub⟩), (.app "pk" [(.var ⟨"idKey", .fresh⟩)])])])]) (by decide +kernel)⟩

def material21 {tr : Trace FV PV E} {t σ} (current : FiringAt sourceTheory tr t R[21] σ) : Material :=
  ⟨value current (.app "exp" [(.var ⟨"theirEcdhPk", .msg⟩), (.var ⟨"ecdhSk", .fresh⟩)]) (by decide +kernel),
   value current (.var ⟨"rootKey", .msg⟩) (by decide +kernel),
   value current (.app "decap" [(.var ⟨"kemEncap", .msg⟩), (.var ⟨"kemSk", .fresh⟩)]) (by decide +kernel),
   value current (.app "pair" [(.var ⟨"Them", .pub⟩), (.app "pair" [(.var ⟨"theirIdPk", .msg⟩), (.app "pair" [(.var ⟨"Me", .pub⟩), (.app "pk" [(.var ⟨"idKey", .fresh⟩)])])])]) (by decide +kernel)⟩

private theorem sessionLink {tr : Trace FV PV E} {t r σ} (fire : FiringAt sourceTheory tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (h : p.name = "Session") :
    ∃ u, u < t ∧ stateLink (p.inst E σ) := by
  apply fire.tracked_premise ["Session"] (fun _ f => stateLink f) _ p hp (by simp [h])
  intro name hn ep he t σ current ih
  obtain rfl := List.mem_singleton.mp hn
  change ep ∈ [(R[12],R[12].conclusions[1]), (R[13],R[13].conclusions[1]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold stateLink
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _
    rw [dhClass]
    exact .advance (right (material12 current).seed) (.initial (material12 current))
  · obtain ⟨_,_,prior⟩ := ih R[13].premises[2] (List.getElem_mem ..) (by decide +kernel)
    exact .advance (value current (.var ⟨"chainKey", .msg⟩) (by decide +kernel)) prior
  · unfold stateLink
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _
    rw [dhClass]
    exact .advance (right (material14 current).seed) (.initial (material14 current))
  · obtain ⟨_,_,prior⟩ := ih R[15].premises[1] (List.getElem_mem ..) (by decide +kernel)
    exact .advance (value current (.var ⟨"chainKey", .msg⟩) (by decide +kernel)) prior
  · unfold stateLink
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _
    rw [dhClass]
    exact .advance (right (material18 current).seed) (.initial (material18 current))
  · unfold stateLink
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _
    rw [dhClass]
    exact .advance (right (material19 current).seed) (.initial (material19 current))
  · unfold stateLink
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _
    rw [dhClass]
    exact .advance (right (material20 current).seed) (.initial (material20 current))
  · unfold stateLink
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _
    rw [dhClass]
    exact .advance (right (material21 current).seed) (.initial (material21 current))

/-- Each observed key tuple belongs to the chain of its public-key ratchet. -/
theorem keysLink {tr : Trace FV PV E} (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {t args} (seen : tr.actionOccursAt ⟨"KeysUsed",false,args⟩ t) :
    Linked (args[9]?.getD (cls one)) (args[3]?.getD (cls one)) (args[10]?.getD (cls one)) := by
  obtain ⟨ep,he,σ,current,same⟩ := sourceTheory.firing_of_action valid seen
  have fields := congrArg Fact.args same
  change _ = args at fields
  rw [← fields]
  change ep ∈ [(R[12],R[12].actions[9]), (R[13],R[13].actions[5]), (R[14],R[14].actions[16]), (R[15],R[15].actions[9]), (R[18],R[18].actions[7]), (R[19],R[19].actions[7]), (R[20],R[20].actions[12]), (R[21],R[21].actions[13])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .initial (material12 current)
  · obtain ⟨_,_,prior⟩ := sessionLink current R[13].premises[2] (List.getElem_mem ..) rfl
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _ at prior
    rw [dhClass] at prior
    exact prior
  · exact .initial (material14 current)
  · obtain ⟨_,_,prior⟩ := sessionLink current R[15].premises[1] (List.getElem_mem ..) rfl
    change Linked _ (MsgE.applySym "exp" [cls (σ ⟨"theirEcdhPk",.msg⟩),cls (σ ⟨"ecdhSk",.fresh⟩)]) _ at prior
    rw [dhClass] at prior
    exact prior
  · exact .initial (material18 current)
  · exact .initial (material19 current)
  · exact .initial (material20 current)
  · exact .initial (material21 current)

end iMessagePQ3.RatchetKeys
