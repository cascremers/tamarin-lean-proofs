import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2Subscriber
import TamarinDyLean.ProtocolProofs.ConstructorLayers

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution CausalPredecessor Seaf Subscriber
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev kd (a b : M) : M := .app "KDF" [a,b]
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev count := lit "MAX_NAS_COUNT"
abbrev rekey := lit "0x01"
abbrev sid := var "PDU_SESSION_ID"
abbrev src := var "PDU_SESSION_ID_SRAN"
abbrev dst := var "PDU_SESSION_ID_TRAN"
abbrev amf (σ : GSubst FV PV) := msg σ "K_AMF"
abbrev nh (σ : GSubst FV PV) := msg σ "NH"
theorem signatureOK : TamarinDyLean.SigOK T.sig := TamarinDyLean.SigOK.of_fragment
  SeafModel.bytes_disjoint SeafModel.confluent (TamarinDyLean.parts_of_report SeafModel.fragment).1
theorem tagParts {s t : String} {x y : M} (h : cls (tag s x) = cls (tag t y)) :
    s.toUTF8 = t.toUTF8 ∧ cls x = cls y := by
  have p := pairClassParts (by decide +kernel) (by decide +kernel) h
  exact ⟨Term.pub.inj (TamarinDyLean.freeMessage_injective signatureOK (by decide) rfl rfl p.1),p.2⟩
abbrev kCong {a b c d : M} (h : cls a = cls c) (k : cls b = cls d) : cls (kd a b) = cls (kd c d) :=
  Msg.cls_eq_iff.mpr ((EqE.cong "KDF" [] [b] (Msg.cls_eq_iff.mp h)).trans (EqE.cong "KDF" [c] [] (Msg.cls_eq_iff.mp k)))
structure Basis (ex : Exe) where
  epoch : Seaf.Epoch
  subst : GSubst FV PV
  time : Nat
  made : Execution.Fired T ex time epoch.rule subst
abbrev Basis.base {ex} (e : Basis ex) := kd (e.subst key) (e.subst supi)
abbrev Basis.radio {ex} (e : Basis ex) := kd e.base count
abbrev Basis.hop {ex} (e : Basis ex) := kd e.base e.radio
inductive Mode where | keep | change
def Mode.forward : Mode → Rule | .keep => R[17] | .change => R[18]
def Mode.user : Mode → Rule | .keep => R[23] | .change => R[24]
def Mode.value (m : Mode) (x : M) := match m with | .keep => x | .change => kd x rekey

/-- A packet-data session keeps its subscriber when the record moves. The
initial setup and the two forwarding rules allocate the only new identifiers. -/
private abbrev pduView : List TermProjection := [⟨"PDU_Session",false,[.arg 0,.arg 2]⟩]
private abbrev pduStarts := [(R[8],R[8].conclusions[4]),(R[17],R[17].conclusions[4]),(R[18],R[18].conclusions[6])]
private inductive Creator where | setup | keep | change
private def Creator.rule : Creator → Rule | .setup => R[8] | .keep => R[17] | .change => R[18]
private def Creator.id : Creator → Var | .setup => sid | _ => dst
private def Creator.slot : Creator → Nat | .setup => 7 | .keep => 4 | .change => 5
private theorem freshSlot (k : Creator) : k.rule.premises[k.slot]? = some (Execution.freshSlot k.id) := by cases k <;> rfl
private abbrev Registered (ex : Exe) (id sub : Q) := ∃ (k : Creator), ∃ i σ,
  Execution.Fired T ex i k.rule σ ∧ cls (σ k.id) = id ∧ cls (σ supi) = sub
private theorem register {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (used : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) {id sub}
    (proj : StateProvenance.key (KeyExpr.classAlgebra FV PV E) pduView (p.inst E σ) = some [id,sub]) : Registered ex id sub := by
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := StateProvenance.originIn pduView pduStarts (by decide +kernel) valid used p mem proj
  simp only [pduStarts,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl
  all_goals first
    | refine ⟨.setup,j,τ,step,?_⟩
    | refine ⟨.keep,j,τ,step,?_⟩
    | refine ⟨.change,j,τ,step,?_⟩
  all_goals
    have cols := Option.some.inj eq
    exact ⟨(List.cons.inj cols).1,(List.cons.inj (List.cons.inj cols).2).1⟩
private theorem registeredUnique {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {id x y} (a : Registered ex id x) (b : Registered ex id y) : x = y := by
  obtain ⟨k,i,σ,first,one,sub⟩ := a
  obtain ⟨l,j,τ,second,two,other⟩ := b
  have eq := first.sameAllocation second valid clean (one.trans two.symm)
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (freshSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (freshSlot l)))
  have field := congrArg (fun g : GroundRuleInstance FV PV E =>
    (g.conclusions.find? (fun p => p.name == "PDU_Session")).bind fun p => p.args[2]?) eq
  cases k <;> cases l <;> exact sub.symm.trans ((Option.some.inj field).trans other)

private theorem basisSession {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) :
    Registered ex (cls (e.subst sid)) (cls (e.subst supi)) := by
  rcases e with ⟨k,σ,i,start⟩
  cases k
  · exact ⟨.setup,i,σ,start,rfl,rfl⟩
  · exact register valid start R[44].premises[5] (List.getElem_mem ..) rfl

theorem targetSubscriber {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    {i σ} (f : Execution.Fired T ex i R[19] σ) (session : cls (e.subst sid) = cls (σ sid)) :
    cls (e.subst supi) = cls (σ supi) := by
  have found := register valid f R[19].premises[0] (List.getElem_mem ..) (id := cls (σ sid)) (sub := cls (σ supi)) rfl
  exact registeredUnique valid (basisSession valid e) (session.symm ▸ found)

/-- The allocated PDU identifier fixes the core and subscriber jointly, across
all transfers of the session record. -/
theorem pduParticipants {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j r v σ τ}
    (f : Execution.Fired T ex i r σ) (g : Execution.Fired T ex j v τ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (q : Fact TheoryTerm) (hq : q ∈ v.premises)
    {id c s d t x y : Q}
    (left : p.inst E σ = row "PDU_Session" [id,c,s,x]) (right : q.inst E τ = row "PDU_Session" [id,d,t,y]) :
    c = d ∧ s = t := by
  let view : List TermProjection := [⟨"PDU_Session",false,[.arg 0,.arg 1,.arg 2]⟩]
  have origin {i r σ} (f : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) {c s x}
      (inRow : p.inst E σ = row "PDU_Session" [id,c,s,x]) :
      ∃ (k : Creator), ∃ i ρ, Execution.Fired T ex i k.rule ρ ∧ cls (ρ k.id) = id ∧ cls (ρ cn) = c ∧ cls (ρ supi) = s := by
    obtain ⟨ep,found,ρ,u,_,made,eq⟩ := StateProvenance.originIn view pduStarts (by decide +kernel) valid f p hp
      (k := [id,c,s]) (by rw [inRow]; rfl)
    simp only [pduStarts,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl
    all_goals
      have args := Option.some.inj eq
      first | refine ⟨.setup,u,ρ,made,?_⟩ | refine ⟨.keep,u,ρ,made,?_⟩ | refine ⟨.change,u,ρ,made,?_⟩
      exact ⟨(List.cons.inj args).1,(List.cons.inj (List.cons.inj args).2).1,(List.cons.inj (List.cons.inj (List.cons.inj args).2).2).1⟩
  obtain ⟨k,_,ρ,a,aid,ac,asub⟩ := origin f p hp left
  obtain ⟨n,_,δ,b,bid,bc,bsub⟩ := origin g q hq right
  have eq := a.sameAllocation b valid clean (aid.trans bid.symm)
    (List.mem_map_of_mem (f := Fact.inst E ρ) (List.mem_of_getElem? (freshSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E δ) (List.mem_of_getElem? (freshSlot n)))
  have col (i : Nat) := congrArg (fun z : GroundRuleInstance FV PV E =>
    (z.conclusions.find? (fun v => v.name == "PDU_Session")).bind (fun v => v.args[i]?)) eq
  cases k <;> cases n <;> exact ⟨ac.symm.trans ((Option.some.inj (col 1)).trans bc),asub.symm.trans ((Option.some.inj (col 2)).trans bsub)⟩

structure CoreFields {ex : Exe} (e : Basis ex) (σ : GSubst FV PV) : Prop where
  owner : cls (e.subst cn) = cls (σ cn)
  seed : cls (e.subst key) = cls (σ key)
  amf : cls e.base = cls (Amf.amf σ)
  hop : cls e.hop = cls (nh σ)
  session : cls (e.subst sid) = cls (σ src)
  subscriber : cls (e.subst supi) = cls (σ supi)

theorem coreStart {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (m : Mode) {i σ}
    (fire : Execution.Fired T ex i m.forward σ) : ∃ e : Basis ex, CoreFields e σ := by
  have session : Registered ex (cls (σ src)) (cls (σ supi)) := by
    cases m
    · exact register valid fire R[17].premises[3] (List.getElem_mem ..) rfl
    · exact register valid fire R[18].premises[4] (List.getElem_mem ..) rfl
  obtain ⟨ep,found,τ,j,_,start,eq⟩ := fire.origin valid (m.forward.premises[0]'(by cases m <;> decide)) (List.getElem_mem ..)
  have sources : ep ∈ [(R[8],R[8].conclusions[7]),(R[44],R[44].conclusions[7])] := by cases m <;> exact found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl|rfl
  · let e : Basis ex := ⟨.initial,τ,j,start⟩
    refine ⟨e,?_⟩
    have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    have same : cls (τ sid) = cls (σ src) := by cases m <;> exact Option.some.inj (col 5)
    have sub := registeredUnique valid (basisSession valid e) (same.symm ▸ session)
    cases m <;> exact ⟨Option.some.inj (col 0),Option.some.inj (col 1),Option.some.inj (col 2),Option.some.inj (col 6),same,sub⟩
  · let e : Basis ex := ⟨.reset,τ,j,start⟩
    refine ⟨e,?_⟩
    have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    have same : cls (τ sid) = cls (σ src) := by cases m <;> exact Option.some.inj (col 5)
    have sub := registeredUnique valid (basisSession valid e) (same.symm ▸ session)
    cases m <;> exact ⟨Option.some.inj (col 0),Option.some.inj (col 1),Option.some.inj (col 2),Option.some.inj (col 6),same,sub⟩

private def coreViews : List TermProjection := [
  ("St_2_CN",7),("St_3_CN",8),("St_4_CN",6),("St_5_CN",6),("St_6_CN",6),
  ("St_6a_CN",7),("St_6b_CN",7),("St_7_CN",7),("St_8_CN",7),("St_9_CN",7)].map
  fun (name,n) => ⟨name,false,[.arg 0,.arg 1,.arg 2,.arg n]⟩
private abbrev forwarders := [(R[17],R[17].conclusions[0]),(R[18],R[18].conclusions[0])]
/-- Both registration completion and context release retain the seed and source session of the forwarding branch. -/
theorem coreBasis {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (finish : Execution.Fired T ex i r σ) (stage : r = R[39] ∨ r = R[43]) : ∃ (e : Basis ex) (m : Mode),
    cls (e.subst cn) = cls (σ cn) ∧ cls (e.subst supi) = cls (σ supi) ∧ cls (e.subst key) = cls (σ key) ∧ cls (m.value e.base) = cls (amf σ) := by
  let fields := [cls (σ cn),cls (σ key),cls (amf σ),cls (σ src)]
  obtain ⟨ep,mem,τ,j,_,step,eq⟩ := StateProvenance.originIn coreViews forwarders (by decide +kernel) valid finish
    (r.premises[0]'(by rcases stage with rfl|rfl <;> decide)) (List.getElem_mem (h := by rcases stage with rfl|rfl <;> decide)) (k := fields) (by rcases stage with rfl|rfl <;> rfl)
  have pdu : Registered ex (cls (σ src)) (cls (σ supi)) := by
    rcases stage with rfl|rfl
    · exact register valid finish R[39].premises[2] (List.getElem_mem ..) rfl
    · exact register valid finish R[43].premises[2] (List.getElem_mem ..) rfl
  simp only [forwarders,List.mem_cons,List.not_mem_nil,or_false] at mem
  have derive (m : Mode) (f : Execution.Fired T ex j m.forward τ)
      (owner : cls (τ cn) = cls (σ cn)) (id : cls (τ src) = cls (σ src)) (seed : cls (τ key) = cls (σ key))
      (result : cls (m.value (amf τ)) = cls (amf σ)) : ∃ (e : Basis ex) (n : Mode),
      cls (e.subst cn) = cls (σ cn) ∧ cls (e.subst supi) = cls (σ supi) ∧ cls (e.subst key) = cls (σ key) ∧ cls (n.value e.base) = cls (amf σ) := by
    obtain ⟨e,base⟩ := coreStart valid m f
    have same := base.session.trans id
    have sub := registeredUnique valid (basisSession valid e) (same.symm ▸ pdu)
    refine ⟨e,m,base.owner.trans owner,sub,base.seed.trans seed,?_⟩
    cases m
    · exact base.amf.trans result
    · exact (kCong base.amf rfl).trans result
  rcases mem with rfl|rfl
  all_goals
    have h := Option.some.inj eq
    first | apply derive .keep step | apply derive .change step
    · exact (List.cons.inj h).1
    · exact (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).2).1
    · exact (List.cons.inj (List.cons.inj h).2).1
    · exact (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1

theorem finishBasis {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[43] σ) : ∃ (e : Basis ex) (m : Mode),
    cls (e.subst cn) = cls (σ cn) ∧ cls (e.subst supi) = cls (σ supi) ∧ cls (m.value e.base) = cls (amf σ) := by
  obtain ⟨e,m,owner,sub,_,value⟩ := coreBasis valid finish (.inr rfl)
  exact ⟨e,m,owner,sub,value⟩

theorem userAtStart {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (m : Mode) {i σ}
    (step : Execution.Fired T ex i m.user σ) : ∃ e : Basis ex,
    cls (e.subst supi) = cls (σ supi) ∧ cls (e.subst key) = cls (σ key) ∧
    cls e.base = cls (amf σ) ∧ cls e.radio = cls (msg σ "K_gNB") ∧ cls (e.subst cn) = cls (σ cn) := by
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := step.origin valid (m.user.premises[0]'(by cases m <;> decide)) (List.getElem_mem ..)
  have sources : ep ∈ [(R[8],R[8].conclusions[6]),(R[44],R[44].conclusions[6])] := by cases m <;> exact mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl|rfl
  · refine ⟨⟨.initial,τ,j,made⟩,?_⟩
    have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    cases m <;> exact ⟨Option.some.inj (col 0),Option.some.inj (col 3),Option.some.inj (col 4),Option.some.inj (col 5),Option.some.inj (col 9)⟩
  · refine ⟨⟨.reset,τ,j,made⟩,?_⟩
    have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    cases m <;> exact ⟨Option.some.inj (col 0),Option.some.inj (col 3),Option.some.inj (col 4),Option.some.inj (col 5),Option.some.inj (col 9)⟩

end «5G_n2_handover».Amf
