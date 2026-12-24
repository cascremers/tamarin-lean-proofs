import External.tls13_draft21.Shared.ModelChecks.Fields

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Credentials
open Tamarin.Semantics Marks
open Tamarin.Semantics.Exposure
def cols : Columns :=
  [("K",[0]),("In",[0]),("Out",[0]),("DHExp",[0,1]),("F_SecretPSK",[1]),("SecretPSK",[1]),
  ("ClientPSK",[2,3,4,5]),("ServerPSK",[2,3,4,5]),("L_ServerCertReq",[3]),("L_ClientCertReq",[3]),
  ("SendStream",[3,4]),("RecvStream",[3,4]),("EarlySendStream",[3,4,5]),("EarlyRecvStream",[3,4,5])] ++
  (["F_State_C1","F_State_C2a","F_State_C2b","F_State_C2c","F_State_C2d","F_State_C3",
    "F_State_S0","F_State_S1","F_State_S2a","F_State_S2b","F_State_S2c","F_State_S2d","F_State_S3",
    "F_State_C4","F_State_S4","L_State_C4","L_State_S4","F_CachePSK"].map fun s => (s,List.range 29))
def extra (r : Rule) (z : Var) := independent "GenLtk" r z || (r.name == "Reveal_Ltk" && z == ⟨"ltkA",.fresh⟩)

abbrev theory (T : Theory) := TLS13Draft21.model T
abbrev allRules (T : Theory) := (theory T).protocolAndDeductionRules ++ [freshRule]
abbrev Valid (T : Theory) (ex : Exe) := ex.Valid sig (theory T).protocolAndDeductionRules
abbrev Fired (T : Theory) (ex : Exe) := Execution.Fired (theory T) ex
abbrev Revealed (ex : Exe) (owner : Q) (bound : Rat) :=
  ∃ t, ex.trace.actionOccursAt (row "RevLtk" [owner]) t ∧ t < bound

structure Layout (T : Theory) : Prop where
  clean : (theory T).protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true
  ltk : (theory T).producers "Ltk" = [(R[0],R[0].conclusions[0])]
  pubkey : (theory T).producers "Pk" = [(R[0],R[0].conclusions[1])]
  reveal : (allRules T).filter (·.name == "Reveal_Ltk") = [R[1]]
  flow : (allRules T).all (checkedUsing cols extra) = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
include layout valid

theorem sameOwner {i j σ τ} (a : Fired T ex i R[0] σ) (b : Fired T ex j R[0] τ)
    (key : cls (fresh σ "ltkA") = cls (fresh τ "ltkA")) : cls (pub σ "A") = cls (pub τ "A") := by
  have eq := a.sameAllocation b valid layout.clean key
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide)))
  have same := congrArg (fun r : GroundRuleInstance FV PV E => r.actions[0]?.bind (fun f => f.args[0]?)) eq
  exact Option.some.inj same

omit layout valid in
theorem col {f g : G} (eq : f = g) (n : Nat) : f.args[n]? = g.args[n]? :=
  congrArg (fun x => x.args[n]?) eq

omit layout valid in
theorem samePk {x y : M} (h : cls (pk x) = cls (pk y)) : cls x = cls y := by
  have h' : Fields.app "pk" [cls x] = Fields.app "pk" [cls y] :=
    (Fields.applied "pk" [x]).symm.trans (h.trans (Fields.applied "pk" [y]))
  exact (List.cons.inj (Fields.args rfl h')).1

theorem privateKey {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "Ltk") {owner key}
    (who : (p.inst E σ).args[0]? = some owner) (what : (p.inst E σ).args[1]? = some key) :
    ∃ τ k, Fired T ex k R[0] τ ∧ cls (pub τ "A") = owner ∧ cls (fresh τ "ltkA") = key := by
  obtain ⟨ep,he,τ,k,_,made,eq⟩ := fire.origin valid p mem
  rw [name,layout.ltk] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,k,made,Option.some.inj ((col eq 0).trans who),Option.some.inj ((col eq 1).trans what)⟩

theorem publicKey {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "Pk") {owner} {key : M}
    (who : (p.inst E σ).args[0]? = some owner) (what : (p.inst E σ).args[1]? = some (cls (pk key))) :
    ∃ τ k, Fired T ex k R[0] τ ∧ cls (pub τ "A") = owner ∧ cls (fresh τ "ltkA") = cls key := by
  obtain ⟨ep,he,τ,k,_,made,eq⟩ := fire.origin valid p mem
  rw [name,layout.pubkey] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,k,made,Option.some.inj ((col eq 0).trans who),samePk (Option.some.inj ((col eq 1).trans what))⟩

theorem hidden {i j σ τ} (made : Fired T ex j R[0] τ) (app : Fired T ex i rules[74] σ)
    (clean : ¬ Revealed ex (cls (pub τ "A")) (tick i)) (matchKey : cls (v σ "x2") = cls (fresh τ "ltkA")) : False := by
  obtain ⟨tag,hTag⟩ := made.sorted ⟨"ltkA",.fresh⟩
  change fresh τ "ltkA" = .fresh tag at hTag
  have used : row "Fr" [cls (fresh τ "ltkA")] ∈ (R[0].inst E τ).premises :=
    List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide))
  have allocated := (made.allocated_iff valid layout.clean used "GenLtk").mpr ⟨R[0].actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have safe := safePremiseBefore (T := theory T) (ex := ex) (secrets tag) cols extra layout.flow valid (cutoff := i) (by
    intro l r κ lt fire member x h
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ind | ⟨name,rfl⟩
    · exact clearIndependentAllocation valid layout.clean allocated fire ind
    · have only : r ∈ (allRules T).filter (·.name == "Reveal_Ltk") :=
        List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      rw [layout.reveal] at only
      obtain rfl := List.mem_singleton.mp only
      obtain ⟨n,hn⟩ := fire.sorted ⟨"ltkA",.fresh⟩
      change fresh κ "ltkA" = .fresh n at hn
      change (Exposure.model tag).eval (fresh κ "ltkA") = clear
      rw [hn]
      change (fun _ => decide (n = tag)) = clear
      have ne : n ≠ tag := by
        intro clash
        obtain ⟨ρ,k,registered,id,key⟩ := privateKey layout valid fire R[1].premises[0] (List.getElem_mem ..) rfl
          (owner := cls (pub κ "A")) (key := cls (fresh κ "ltkA")) rfl rfl
        have peer := id.symm.trans (sameOwner layout valid registered made (key.trans
          (congrArg cls ((hn.trans (congrArg Term.fresh clash)).trans hTag.symm))))
        have leak := (fire.firingAt valid).action R[1].actions[0] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "RevLtk" [cls (pub κ "A")]) _ at leak
        rw [peer] at leak
        exact clean ⟨_,leak,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)⟩
      simp [ne]
      rfl)
    app (Nat.le_refl _) rules[74].premises[1] (List.getElem_mem ..)
  have impossible := congrFun (safe (cls (v σ "x2")) (List.mem_singleton_self _)) []
  rw [matchKey,hTag] at impossible
  change decide (tag = tag) = false at impossible
  simp at impossible

#tamarin_check_axioms hidden
end TLS13Draft21.Credentials
