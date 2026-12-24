import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerRequestHistory

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev body (role : M) (t : M) := tuple role (tuple (lit "Issuer") t)
abbrev commitTx (σ : GS) := R[39].premises[0].args[2].inst σ
abbrev before (ex : Exe) (i : Nat) (actor peer : C) (role : M) (t : C) :=
  ∃ j, ex.trace.actionOccursAt (row "Running" [actor,peer,pair (cls role) (pair (cls (lit "Issuer")) t)]) j ∧ j < tick i

theorem earlierTick {i j : Nat} (h : i < j) : tick i < tick j := by
  unfold tick
  exact_mod_cast Nat.succ_lt_succ h

private def field (t : TheoryTerm) (i : Nat) : TheoryTerm :=
  match t with | .app _ xs => xs.getD i (.pub "") | _ => .pub ""

private def terminalShape (a : Fact TheoryTerm) : Bool :=
  let t := a.args.getD 2 (.pub "")
  a.args[2]? == some (.app "pair" [field t 0,.app "pair" [.pub "Terminal",field (field t 1) 1]])

private theorem terminalExcluded {p : Fact TheoryTerm} {σ : GS} {bank peer role t : M}
    (shape : terminalShape p = true)
    (same : p.inst E σ = row "Commit" [cls bank,cls peer,cls (body role t)]) : False := by
  let a := p.args.getD 2 (.pub "")
  have raw : p.args[2]? = some (.app "pair" [field a 0,.app "pair" [.pub "Terminal",field (field a 1) 1]]) :=
    beq_iff_eq.mp shape
  have third := congrArg (fun f : GFact FV PV E => f.args[2]?) same
  change (p.args.map (fun x => cls (x.inst σ)))[2]? = some (cls (body role t)) at third
  rw [List.getElem?_map,raw] at third
  exact publicApart "Terminal".toUTF8 "Issuer".toUTF8 (by decide +kernel)
    (rawParts (rawParts (Option.some.inj third)).2).1

/-- Only issuer commits carry the issuer role in the second tag, including in
models with an extra terminal commit for offline transactions. -/
theorem commitOrigin {ex u bank peer role t} (valid : Valid ex)
    (seen : ex.trace.actionOccursAt (row "Commit" [cls bank,cls peer,cls (body role t)]) u) :
    ∃ i σ, Fire ex i R[39] σ ∧ u = tick i ∧ cls bank = cls (Pub σ "Issuer") ∧
      cls t = cls (commitTx σ) ∧ ((cls role = cls (lit "Card") ∧ cls peer = cls (F σ "PAN")) ∨
        (cls role = cls (lit "Terminal") ∧ cls peer = cls (Pub σ "Terminal"))) := by
  obtain ⟨ep,he,σ,i,fire,time,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ deep.emitters "Commit" at he
  by_cases issuer : ep.1.name = "Issuer_Commits"
  · have main : ep ∈ (deep.emitters "Commit").filter (·.1.name == "Issuer_Commits") :=
      List.mem_filter.mpr ⟨he,beq_iff_eq.mpr issuer⟩
    change ep ∈ [(R[39],R[39].actions[0]),(R[39],R[39].actions[1])] at main
    simp only [List.mem_cons,List.not_mem_nil,or_false] at main
    rcases main with rfl | rfl
    all_goals
      have args := congrArg Fact.args same
      have ⟨bankEq,others⟩ := List.cons.inj args
      have ⟨peerEq,third⟩ := List.cons.inj others
      have ⟨roleEq,types⟩ := rawParts (List.cons.inj third).1
      refine ⟨i,σ,fire,time,bankEq.symm,(rawParts types).2.symm,?_⟩
    · exact Or.inl ⟨roleEq.symm,peerEq.symm⟩
    · exact Or.inr ⟨roleEq.symm,peerEq.symm⟩
  · have others : ep ∈ (deep.emitters "Commit").filter (·.1.name != "Issuer_Commits") :=
      List.mem_filter.mpr ⟨he,bne_iff_ne.mpr issuer⟩
    have checked : ((deep.emitters "Commit").filter (·.1.name != "Issuer_Commits")).all (terminalShape ·.2) = true := by decide +kernel
    exact (terminalExcluded (List.all_eq_true.mp checked ep others) same).elim

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
