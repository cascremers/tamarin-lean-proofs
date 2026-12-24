import External.tls13_draft10.proof_partial_mutual_secrets.ReplaySetup
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.AllocationSeparation
import TamarinDyLean.ProtocolProofs.GeneratorExponent
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.SignatureExecution
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace TLS_13_secrets.ServerCredentials
open Tamarin.Semantics GroundExecution Exposure
abbrev T := TLS_13_secrets.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev Q := MsgE FV PV E
abbrev Exe := Execution FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev fresh (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩
abbrev pub (σ : GSubst FV PV) (s : String) := σ ⟨s,.pub⟩
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev pk (a : Message) : Message := .app "pk" [a]
abbrev share (a : Message) : Message := .app "exp" [.pub "g".toUTF8,a]
abbrev pair (a b : Message) : Message := .app "pair" [a,b]
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev Revealed (ex : Exe) (owner : Q) (bound : Nat) :=
  ∃ t, ex.trace.actionOccursAt (row "RevLtk" [owner]) t ∧ t < ((bound+1 : Nat) : Rat)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem ok : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem allowed : ∀ e ∈ E, e ∈ Exposure.equations := by decide +kernel

theorem col {f g : GFact FV PV E} (eq : f = g) (n : Nat) : f.args[n]? = g.args[n]? :=
  congrArg (fun x : GFact FV PV E => x.args[n]?) eq

theorem sameOwner {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (a : Execution.Fired T ex i R[0] σ) (b : Execution.Fired T ex j R[0] τ)
    (key : cls (fresh σ "ltkA") = cls (fresh τ "ltkA")) : cls (pub σ "A") = cls (pub τ "A") := by
  have eq := a.sameAllocation b valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide)))
  have same := congrArg (fun r : GroundRuleInstance FV PV E => r.actions[0]?.bind (fun f => f.args[0]?)) eq
  exact Option.some.inj same

theorem privateKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Ltk")
    {owner key} (who : (p.inst E σ).args[0]? = some owner) (what : (p.inst E σ).args[1]? = some key) :
    ∃ τ k, Execution.Fired T ex k R[0] τ ∧ cls (pub τ "A") = owner ∧ cls (fresh τ "ltkA") = key := by
  obtain ⟨ep,he,τ,k,_,made,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,k,made,Option.some.inj ((col eq 0).trans who),Option.some.inj ((col eq 1).trans what)⟩

private def cols : Columns := [("DHExp",[0, 1]), ("F_St_C_1_init_KC",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), ("F_St_C_1_init_PSK",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), ("F_St_S_1a_init_PSK",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), ("In",[0]), ("K",[0]), ("KnownConfig",[0, 1, 2, 3]), ("L_ClientPSK",[0, 1, 2, 3, 4, 5]), ("L_St_C_loop",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("L_St_S_loop",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]), ("Ltk",[0]), ("Out",[0]), ("Pk",[0, 1]), ("ServerConfig",[0, 1, 2]), ("ServerDH",[0, 1]), ("ServerPSK",[0, 1, 2, 3, 4, 5]), ("St_C_1_init",[0, 1, 2, 3, 4, 5, 6, 7]), ("St_C_2_init",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), ("St_C_2a_init",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), ("St_S_1_init",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), ("St_S_1a_init",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), ("St_S_2_init",[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), ("StoreClientPSK",[0, 1, 2, 3, 4, 5]), ("StoreServerDH",[0, 1]), ("StoreServerPSK",[0, 1, 2, 3, 4, 5])]
private def extra (r : Rule) (z : Var) := independent "GenLtk" r z || (r.name == R[1].name && z == ⟨"ltkA",.fresh⟩)

theorem hidden {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (made : Execution.Fired T ex j R[0] τ) (app : Execution.Fired T ex i rules[65] σ)
    (clean : ¬ Revealed ex (cls (pub τ "A")) i) (matchKey : cls (v σ "x2") = cls (fresh τ "ltkA")) : False := by
  obtain ⟨tag,hTag⟩ := made.sorted ⟨"ltkA",.fresh⟩
  change fresh τ "ltkA" = .fresh tag at hTag
  have used : row "Fr" [cls (fresh τ "ltkA")] ∈ (R[0].inst E τ).premises :=
    List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide))
  have allocated := (made.allocated_iff valid (by decide +kernel) used "GenLtk").mpr ⟨R[0].actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have sound := Exposure.respects allowed tag
  have safe := safePremiseBefore sound cols extra (by decide +kernel) valid (cutoff := i) (by
    intro l r κ lt fire member x h
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ind | ⟨name,rfl⟩
    · exact clearIndependentAllocation valid (by decide +kernel) allocated fire ind
    · have only : r ∈ rules.filter (·.name == R[1].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[1]] at only
      obtain rfl := List.mem_singleton.mp only
      apply clear_of_separate_fresh (fire.firingAt valid) _ rfl
      intro clash
      obtain ⟨ρ,k,registered,id,key⟩ := privateKey valid fire R[1].premises[0] (List.getElem_mem ..) rfl
        (owner := cls (pub κ "A")) (key := cls (fresh κ "ltkA")) rfl rfl
      have peer := id.symm.trans (sameOwner valid registered made (key.trans (clash.trans (congrArg cls hTag).symm)))
      have leak := (fire.firingAt valid).action R[1].actions[0] (List.getElem_mem ..)
      change ex.trace.actionOccursAt (row "RevLtk" [cls (pub κ "A")]) _ at leak
      rw [peer] at leak
      exact clean ⟨_,leak,by exact_mod_cast Nat.succ_lt_succ lt⟩)
    app (Nat.le_refl _) rules[65].premises[1] (List.getElem_mem ..)
  have impossible := congrFun (safe (cls (v σ "x2")) (List.mem_singleton_self _)) []
  rw [matchKey,hTag] at impossible
  change decide (tag = tag) = false at impossible
  simp at impossible

end TLS_13_secrets.ServerCredentials
