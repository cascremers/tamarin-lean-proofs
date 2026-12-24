import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnCommandCipher
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnStarInvariant

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev OriginOn (ex : Exe) (args : List Q) := ∃ ep ∈ T.producers "SndS", ∃ τ j,
  Execution.Fired T ex j ep.1 τ ∧ (ep.2.inst E τ).args = args

/-- Each secure receive descends from a matching send or records compromise
of the sender when the message enters the channel. -/
theorem recvOrigin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (used : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) {cid from_ to_ data : Q}
    (value : p.inst E σ = row "RcvS" [cid,from_,to_,data]) :
    OriginOn ex [cid,from_,to_,data] ∨ ChannelRelease ex from_ := by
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
  · have receiver : cls (msg ρ "A") = from_ := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) two)
    have event := (send.firingAt valid).action R[2].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (msg ρ "A"),cls (lit "secureChannel")]) _ at event
    exact .inr ⟨_,receiver ▸ event⟩

abbrev sends := [(R[15],R[15].conclusions[1]),
  (R[16],R[16].conclusions[1]),
  (R[17],R[17].conclusions[2]),
  (R[19],R[19].conclusions[2]),
  (R[24],R[24].conclusions[1]),
  (R[25],R[25].conclusions[1]),
  (R[26],R[26].conclusions[1]),
  (R[27],R[27].conclusions[3]),
  (R[28],R[28].conclusions[1]),
  (R[31],R[31].conclusions[1])]
abbrev cid := var "cid_Xn"
abbrev sran := var "SRAN_ID"
abbrev sid := var "PDU_SESSION_ID"
inductive Preparation where | horizontal | vertical
def Preparation.rule : Preparation → Rule | .horizontal => R[15] | .vertical => R[16]
def Preparation.parent (p : Preparation) (σ : GSubst FV PV) : M := match p with
  | .horizontal => msg σ "K_gNB" | .vertical => msg σ "NH"
abbrev Preparation.child (p : Preparation) (σ : GSubst FV PV) := kd (p.parent σ) (σ target)

theorem ackSource {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[18] σ) (quiet : ¬ ChannelRelease ex (cls (σ target))) :
    ∃ τ j, Execution.Fired T ex j R[17] τ ∧ cls (τ cid) = cls (σ cid) ∧ cls (τ target) = cls (σ target) ∧ cls (τ sran) = cls (σ sran) := by
  rcases recvOrigin valid f R[18].premises[1] (List.getElem_mem ..) rfl with ⟨ep,found,τ,j,made,args⟩|rev
  · change ep ∈ sends at found
    simp only [sends,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have col (i : Nat) := congrArg (fun xs : List Q => xs[i]?) args
    all_goals have raw := Option.some.inj (col 3)
    all_goals first
      | exact False.elim (pairNotPublic _ _ _ raw.symm)
      | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_req_ack".toUTF8) (tagParts (s := "MRU") (t := "ho_req_ack") raw).1)
      | exact False.elim ((by decide : "ho_req".toUTF8 ≠ "ho_req_ack".toUTF8) (tagParts (s := "ho_req") (t := "ho_req_ack") raw).1)
      | exact False.elim ((by decide : "n2_path_switch_req".toUTF8 ≠ "ho_req_ack".toUTF8) (tagParts (s := "n2_path_switch_req") (t := "ho_req_ack") raw).1)
      | exact False.elim ((by decide : "n2_path_switch_req_ack".toUTF8 ≠ "ho_req_ack".toUTF8) (tagParts (s := "n2_path_switch_req_ack") (t := "ho_req_ack") raw).1)
      | skip
    exact ⟨τ,j,made,Option.some.inj (col 0),Option.some.inj (col 1),Option.some.inj (col 2)⟩
  · exact (quiet rev).elim

theorem requestSource {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (f : Execution.Fired T ex i R[17] σ) (quiet : ¬ ChannelRelease ex (cls (σ sran))) :
    ∃ (l : Preparation), ∃ τ j, Execution.Fired T ex j l.rule τ ∧ cls (τ cid) = cls (σ cid) ∧
      cls (τ sid) = cls (σ sid) ∧ cls (l.child τ) = cls (star σ) := by
  rcases recvOrigin valid f R[17].premises[3] (List.getElem_mem ..) rfl with ⟨ep,found,τ,j,made,args⟩|rev
  · change ep ∈ sends at found
    simp only [sends,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have col (i : Nat) := congrArg (fun xs : List Q => xs[i]?) args
    all_goals have raw := Option.some.inj (col 3)
    all_goals first
      | exact False.elim (pairNotPublic _ _ _ raw.symm)
      | exact False.elim ((by decide : "MRU".toUTF8 ≠ "ho_req".toUTF8) (tagParts (s := "MRU") (t := "ho_req") raw).1)
      | exact False.elim ((by decide : "ho_req_ack".toUTF8 ≠ "ho_req".toUTF8) (tagParts (s := "ho_req_ack") (t := "ho_req") raw).1)
      | exact False.elim ((by decide : "n2_path_switch_req".toUTF8 ≠ "ho_req".toUTF8) (tagParts (s := "n2_path_switch_req") (t := "ho_req") raw).1)
      | exact False.elim ((by decide : "n2_path_switch_req_ack".toUTF8 ≠ "ho_req".toUTF8) (tagParts (s := "n2_path_switch_req_ack") (t := "ho_req") raw).1)
      | skip
    all_goals
      have afterTarget := pairParts (pairParts (tagParts (s := "ho_req") (t := "ho_req") raw).2).2
      have tail := pairParts (pairParts afterTarget.2).2
      first | exact ⟨.horizontal,τ,j,made,Option.some.inj (col 0),tail.2,afterTarget.1⟩
            | exact ⟨.vertical,τ,j,made,Option.some.inj (col 0),tail.2,afterTarget.1⟩
  · exact (quiet rev).elim

end «5G_xn_handover».KeySecurity
