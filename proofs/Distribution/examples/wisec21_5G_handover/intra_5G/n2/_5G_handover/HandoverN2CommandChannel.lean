import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2CommandOrigins
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2NextHop

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev pairParts {a b c d : Seaf.M} (h : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

abbrev flag (σ : GSubst FV PV) := msg σ "K_AMF_change_flag"
def Mode.flag : Mode → Seaf.M | .keep => lit "0" | .change => lit "1"

abbrev OriginOn (ex : Exe) (args : List Seaf.Q) := ∃ ep ∈ T.producers "SndS", ∃ τ j,
  Execution.Fired T ex j ep.1 τ ∧ (ep.2.inst E τ).args = args

/-- Each secure receive descends from a matching send or records compromise
of the recipient when the message enters the channel. -/
theorem recvOrigin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (used : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) {cid from_ to_ data : Seaf.Q}
    (value : p.inst E σ = row "RcvS" [cid,from_,to_,data]) :
    OriginOn ex [cid,from_,to_,data] ∨ ChannelRelease ex to_ := by
  obtain ⟨ep,found,τ,u,_,recv,eq⟩ := used.origin valid p mem
  have name : p.name = "RcvS" := congrArg Fact.name value
  rw [name] at found
  change ep ∈ [(R[1],R[1].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have one := congrArg (fun f : GFact FV PV E => f.args) (eq.trans value)
  obtain ⟨ep,found,ρ,v,_,send,eq2⟩ := recv.origin valid R[1].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[0],R[0].conclusions[0]),(R[2],R[2].conclusions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  have two := (congrArg (fun f : GFact FV PV E => f.args) eq2).trans one
  rcases found with rfl|rfl
  · obtain ⟨ep,found,ω,w,_,source,eq3⟩ := send.origin valid R[0].premises[0] (List.getElem_mem ..)
    exact Or.inl ⟨ep,found,ω,w,source,(congrArg (fun f : GFact FV PV E => f.args) eq3).trans two⟩
  · have receiver : cls (msg ρ "B") = to_ := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[2]?) two)
    have event := (send.firingAt valid).action R[2].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (msg ρ "B"),cls (lit "secureChannel")]) _ at event
    exact .inr ⟨_,receiver ▸ event⟩

abbrev coreSends := [(R[16],R[16].conclusions[1]),(R[17],R[17].conclusions[5]),(R[18],R[18].conclusions[7]),
  (R[19],R[19].conclusions[2]),(R[21],R[21].conclusions[2]),(R[22],R[22].conclusions[2]),
  (R[25],R[25].conclusions[1]),(R[27],R[27].conclusions[2]),(R[30],R[30].conclusions[1]),
  (R[39],R[39].conclusions[2]),(R[41],R[41].conclusions[1]),(R[42],R[42].conclusions[0])]

theorem commandSource {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[22] σ) (quiet : ¬ ChannelRelease ex (cls (σ sran))) :
    ∃ τ j, Execution.Fired T ex j R[21] τ ∧ cls (τ src) = cls (σ sid) ∧ cls (flag τ) = cls (flag σ) := by
  rcases recvOrigin valid f R[22].premises[2] (List.getElem_mem ..) rfl with ⟨ep,found,τ,j,made,args⟩|rev
  · change ep ∈ coreSends at found
    simp only [coreSends,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have raw := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[3]?) args)
    all_goals first
      | exact False.elim ((by decide : "ho_req".toUTF8 ≠ "ho_cmd".toUTF8) (Amf.tagParts (s := "ho_req") (t := "ho_cmd") raw).1)
      | exact False.elim ((by decide : "ho_req_ack".toUTF8 ≠ "ho_cmd".toUTF8) (Amf.tagParts (s := "ho_req_ack") (t := "ho_cmd") raw).1)
      | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_cmd".toUTF8) (Amf.tagParts (s := "MRU") (t := "ho_cmd") raw).1)
      | exact False.elim (pairNotPublic _ _ _ raw.symm)
      | skip
    have tail := (Amf.tagParts (s := "ho_cmd") (t := "ho_cmd") raw).2
    have core := pairParts (pairParts tail).2
    exact ⟨τ,j,made,(pairParts core.2).2,(Amf.tagParts (s := "NASC") (t := "NASC") core.1).2⟩
  · exact (quiet rev).elim

/-- The core keeps the NASC flag and the source session together across the
handover acknowledgment. The flag identifies the precise derivation branch. -/
theorem commandForward {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (source : Execution.Fired T ex i R[21] σ) :
    ∃ (m : Mode), ∃ τ j, Execution.Fired T ex j m.forward τ ∧ cls (τ src) = cls (σ src) ∧ cls m.flag = cls (flag σ) := by
  obtain ⟨ep,found,ρ,j,_,recv,eq⟩ := source.origin valid R[21].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have col (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq
  obtain ⟨ep,found,τ,k,_,forward,eq2⟩ := recv.origin valid R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[17],R[17].conclusions[0]),(R[18],R[18].conclusions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl
  all_goals have old (n : Nat) := congrArg (fun p : GFact FV PV E => p.args[n]?) eq2
  · refine ⟨.keep,τ,k,forward,(Option.some.inj (old 7)).trans (Option.some.inj (col 8)),?_⟩
    exact (Amf.tagParts (s := "NASC") (t := "NASC") ((Option.some.inj (old 6)).trans (Option.some.inj (col 7)))).2
  · refine ⟨.change,τ,k,forward,(Option.some.inj (old 7)).trans (Option.some.inj (col 8)),?_⟩
    exact (Amf.tagParts (s := "NASC") (t := "NASC") ((Option.some.inj (old 6)).trans (Option.some.inj (col 7)))).2

end «5G_n2_handover».Amf
