import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.Theory
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.ExecutionAgreement
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.Replay.Kernel

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev T := Yubikey.deep
abbrev E := T.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev F := GFact FV PV E
abbrev S := GSubst FV PV
abbrev X := Execution FV PV E
abbrev Valid (ex : X) := ex.Valid T.sig T.protocolAndDeductionRules
abbrev Fire (ex : X) := Execution.Fired T ex
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev v (σ : S) (x : String) := σ ⟨x,.msg⟩
abbrev q (σ : S) (x : String) := cls (v σ x)
abbrev row (name : String) (xs : List C) : F := ⟨name,false,xs⟩
abbrev time (i : Nat) : Rat := ↑(i+1 : Nat)
abbrev Occ (ex : X) (name : String) (xs : List C) (t : Rat) :=
  ex.trace.actionOccursAt (row name xs) t
abbrev Admits (ex : X) := T.Admits ex.trace
abbrev pid (σ : S) := q σ "L_pid"
abbrev key (σ : S) := q σ "k"
abbrev tc (σ : S) := q σ "tc"
abbrev sid (σ : S) := q σ "secretid"
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev server (p : M) := pair (lit "Server") p
abbrev plus (x y : M) : M := .app "union" [x,y]
abbrev record (s k t : M) := pair s (pair k t)
abbrev tuple (σ : S) := v σ "tuple"
abbrev store (σ : S) := server (v σ "L_pid")
abbrev value (σ : S) (t : M) := record (v σ "secretid") (v σ "k") t
abbrev r3 := T.rules[4]
abbrev r4 := T.rules[5]
abbrev r5 := T.rules[6]
abbrev r7 := T.rules[8]
abbrev r9 := T.rules[10]
abbrev r11 := T.rules[12]
abbrev r12 := T.rules[13]
abbrev r14 := T.rules[15]
abbrev r16 := T.rules[17]
abbrev r17 := T.rules[18]
abbrev r18 := T.rules[19]
abbrev r19 := T.rules[20]
abbrev r25 := T.rules[29]
abbrev r26 := T.rules[30]
abbrev r27 := T.rules[31]
abbrev r28 := T.rules[32]
abbrev r29 := T.rules[33]
abbrev r30 := T.rules[34]
abbrev r31 := T.rules[35]
abbrev r37 := T.rules[42]
abbrev r38 := T.rules[43]
abbrev r43 := T.rules[50]
abbrev r44 := T.rules[51]
abbrev r45 := T.rules[52]
abbrev r46 := T.rules[53]
abbrev r47 := T.rules[54]
abbrev r48 := T.rules[55]
abbrev lockName := "lock12"
abbrev eqNo := 5
abbrev smallNo := 9
abbrev eventPos := 0
abbrev freshLock (σ : S) := σ ⟨lockName,.fresh⟩
abbrev lock (σ : S) := cls (freshLock σ)

theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true :=
  by decide +kernel

def blank : GroundExecution.GroundBindings T.sig := {}
def env : Valuation FV PV := ⟨blank.subst,fun _ => 0⟩
theorem sorted : env.RespectsSorts T.sig := blank.sorted

theorem earlier {i j : Nat} (h : i < j) : time i < time j := by
  unfold time
  exact_mod_cast Nat.succ_lt_succ h

theorem index_lt {i j : Nat} (h : time i < time j) : i < j := by
  unfold time at h
  exact Nat.lt_of_succ_lt_succ (by exact_mod_cast h)

theorem index_eq {i j : Nat} (h : time i = time j) : i = j := by
  unfold time at h
  exact Nat.succ.inj (by exact_mod_cast h)

theorem buildPair {a b : M} (ha : a.Built T.sig) (hb : b.Built T.sig) : (pair a b).Built T.sig :=
  .app _ _ rfl (by simpa using And.intro ha hb)

theorem serverBuilt {a : M} (h : a.Built T.sig) : (server a).Built T.sig := buildPair (.pub _) h

theorem parts {a b c d : M} (same : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d :=
  pairClassParts (E := E) (by decide +kernel) (by decide +kernel) same

theorem serverEq {a b : M} (h : cls a = cls b) : cls (server a) = cls (server b) :=
  pairClassCong rfl h

variable {ex : X} {i j : Nat} {σ τ : S} {r : Rule} (valid : Valid ex) (adm : Admits ex)
include valid in
theorem prev (f : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (rr : Rule) (c : Fact TheoryTerm) (onlyOne : T.producers p.name = [(rr,c)]) :
    ∃ j τ, j < i ∧ Fire ex j rr τ ∧ (c.inst E τ).args = (p.inst E σ).args := by
  obtain ⟨ep,found,τ,j,lt,g,same⟩ := f.origin valid p mem
  rw [onlyOne] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,lt,g,congrArg Fact.args same⟩

/-- Strict extension by a nonempty multiset, witnessed by a built message. -/
def Ext (x y : C) := ∃ a b : M, a.Built T.sig ∧ b.Built T.sig ∧ cls a = x ∧ cls (plus a b) = y

def Written (ex : X) (p t : M) (u : Rat) := Occ ex "Insert" [cls (server p),cls t] u

def Last (ex : X) (p t : M) (w : Rat) :=
  ∃ u, Written ex p t u ∧ u < w ∧
    ∀ z y, (y : M).Built T.sig → Written ex p y z → z < u ∨ z = u ∨ w < z

include adm in
theorem pred {t : Rat} {x y : M} (hx : x.Built T.sig) (hy : y.Built T.sig)
    (event : Occ ex "Pred_eq" [cls x,cls y] t) : cls x = cls y :=
  Msg.cls_eq_iff.mpr (adm T.restrictions[eqNo] (List.getElem_mem ..) env sorted t x hx y hy event)

include adm in
theorem smaller {t : Rat} {x y : M} (hx : x.Built T.sig) (hy : y.Built T.sig)
    (event : Occ ex "Pred_smaller" [cls x,cls y] t) : Ext (cls x) (cls y) := by
  obtain ⟨z,hz,eq⟩ := adm T.restrictions[smallNo] (List.getElem_mem ..) env sorted t x hx y hy event
  exact ⟨x,z,hx,hz,rfl,Msg.cls_eq_iff.mpr eq⟩

include adm in
theorem lookup {t : Rat} {p a : M} (hp : p.Built T.sig) (ha : a.Built T.sig)
    (event : Occ ex "IsIn" [cls (server p),cls a] t) : Last ex p a t := by
  obtain ⟨u,ins,lt,last⟩ := adm T.restrictions[0] (List.getElem_mem ..) env sorted
    t (server p) (serverBuilt hp) a ha event
  exact ⟨u,ins,lt,last⟩

include valid adm in
theorem unlock_between (f : Fire ex i r4 σ) (g : Fire ex j r4 τ) (h : i < j)
    (same : pid σ = pid τ) :
    ∃ z, time i < z ∧ z < time j ∧
      Occ ex "Unlock_12" [cls (σ ⟨"12",.pub⟩),lock σ,cls (store σ)] z := by
  have hs : cls (store τ) = cls (store σ) := serverEq same.symm
  have l : (freshLock σ).Built T.sig := by
    obtain ⟨n,h⟩ := f.sorted ⟨lockName,.fresh⟩
    unfold freshLock
    rw [h]
    exact .fresh _
  have l' : (freshLock τ).Built T.sig := by
    obtain ⟨n,h⟩ := g.sorted ⟨lockName,.fresh⟩
    unfold freshLock
    rw [h]
    exact .fresh _
  have second : Occ ex "Lock" [cls (τ ⟨"12",.pub⟩),lock τ,cls (store τ)] (time j) :=
    (g.firingAt valid).action r4.actions[0] (.head _)
  rw [hs] at second
  have order := earlier h
  have p : (σ ⟨"12",.pub⟩).Built T.sig := by
    obtain ⟨a,ha⟩ := f.sorted ⟨"12",.pub⟩
    rw [ha]
    exact .pub _
  have pp : (τ ⟨"12",.pub⟩).Built T.sig := by
    obtain ⟨a,ha⟩ := g.sorted ⟨"12",.pub⟩
    rw [ha]
    exact .pub _
  have outcome := adm T.restrictions[2] (List.getElem_mem ..) env sorted
    (time i) (time j) (freshLock σ) l (freshLock τ) l' _ p _ pp
    (store σ) (serverBuilt (f.sorted ⟨"L_pid",.msg⟩))
    ⟨(f.firingAt valid).action r4.actions[1] (.tail _ (.head _)),second⟩
  rcases outcome with ⟨_,u,seen,lt,gt,_⟩|rev|eq
  · exact ⟨u,lt,gt,seen⟩
  · exact (Std.ne_of_lt (Std.lt_trans order rev) rfl).elim
  · exact (Std.ne_of_lt order eq).elim

end Yubikey.Counter
