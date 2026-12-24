import External.tls13_draft21.Shared.Handshake.Exchange

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.External
open Tamarin.Semantics Marks Credentials Exposure

def columns := Knowledge.selected ++ [("Ltk",[1]),("DHExp",[0])]
def exceptional (r : Rule) (z : Var) := independent "FreshPSK" r z ||
 (r.name == "out_of_band_psk" && (z == ⟨"ticket",.fresh⟩ || z == ⟨"ticket_age_add",.fresh⟩)) ||
 (r.name == "Reveal_PSK" && z == ⟨"res_psk",.msg⟩)

structure Layout (T : Theory) : Prop where
  clean : (theory T).protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true
  sources : Release.Sources T
  oob : (allRules T).filter (·.name == "out_of_band_psk") = [R[38]]
  release : (allRules T).filter (·.name == "Reveal_PSK") = [R[52]]
  flow : (allRules T).all (checkedUsing columns exceptional) = true

noncomputable abbrev secret (σ : Sub) := cls (fresh σ "res_psk")
noncomputable abbrev party (σ : Sub) (c : Bool) := cls (pub σ (if c then "C" else "S"))
def Assigned (T : Theory) (ex : Exe) (c : Bool) (a k : Q) :=
  ∃ i σ, Fired T ex i R[38] σ ∧ a = party σ c ∧ k = secret σ

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

private theorem fr (σ : Sub) : row "Fr" [secret σ] ∈ (R[38].inst E σ).premises :=
  List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[38].premises) (n := 1) (by decide))

include layout valid

theorem same {i j σ τ} (one : Fired T ex i R[38] σ) (two : Fired T ex j R[38] τ)
    (key : secret σ = secret τ) (c : Bool) : party σ c = party τ c := by
  have eq := one.sameAllocation two valid layout.clean key (fr σ) (fr τ)
  have both := congrArg (fun r : GroundRuleInstance FV PV E =>
    r.actions[if c then 1 else 0]?.bind (fun f => f.args[0]?)) eq
  cases c <;> exact Option.some.inj both

private theorem disclosure {i j σ τ n} (made : Fired T ex i R[38] σ)
    (key : fresh σ "res_psk" = .fresh n) (fire : Fired T ex j R[52] τ)
    {t} (lt : tick j < t) (safe : Inheritance.Private ex (party σ true) (party σ false) t) :
    env n τ ⟨"res_psk",.msg⟩ = clear := by
  obtain ⟨ep,he,κ,k,_,issued,eq⟩ := fire.origin valid R[52].premises[0] (List.getElem_mem ..)
  change ep ∈ (theory T).producers "SecretPSK" at he
  rw [show (theory T).producers "SecretPSK" = _ from layout.sources] at he
  have seen : Release.leaked ex (cls (pub τ "A")) (cls (v τ "res_psk")) (tick j) :=
    (fire.firingAt valid).action R[52].actions[0] (List.getElem_mem ..)
  have zero : ∀ (x : M), cls (v τ "res_psk") = cls x →
      (Exposure.model n).eval x = clear → env n τ ⟨"res_psk",.msg⟩ = clear :=
    fun x same blank => ((Exposure.model n).sound (secrets n) (Msg.cls_eq_iff.mp same)).trans blank
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · apply zero (fresh κ "res_psk") (Option.some.inj (col eq 1)).symm
    by_cases h : secret κ = secret σ
    · have who : cls (pub τ "A") = party κ false := (Option.some.inj (col eq 0)).symm
      exact (safe _ _ _ (.inr (who.trans (same layout valid issued made h false))) lt seen).elim
    exact clear_of_separate_fresh (issued.firingAt valid) ⟨"res_psk",.fresh⟩ rfl n
      (fun clash => h (clash.trans (congrArg cls key.symm)))
  · apply zero (fresh κ "res_psk") (Option.some.inj (col eq 1)).symm
    by_cases h : secret κ = secret σ
    · have who : cls (pub τ "A") = party κ true := (Option.some.inj (col eq 0)).symm
      exact (safe _ _ _ (.inl (who.trans (same layout valid issued made h true))) lt seen).elim
    exact clear_of_separate_fresh (issued.firingAt valid) ⟨"res_psk",.fresh⟩ rfl n
      (fun clash => h (clash.trans (congrArg cls key.symm)))
  · exact zero (Release.raw κ) (Option.some.inj (col eq 1)).symm rfl
  · exact zero (Release.raw κ) (Option.some.inj (col eq 1)).symm rfl

theorem hidden {i σ t} (made : Fired T ex i R[38] σ)
    (safe : Inheritance.Private ex (party σ true) (party σ false) t) :
    ¬ Knowledge.Uses T ex t (secret σ) := by
  rintro ⟨j,r,τ,p,le,fire,mem,eq⟩
  obtain ⟨n,key⟩ := made.sorted ⟨"res_psk",.fresh⟩
  change fresh σ "res_psk" = .fresh n at key
  have source := (made.allocated_iff valid layout.clean (fr σ) "FreshPSK").mpr
    ⟨R[38].actions[2],List.getElem_mem ..,rfl⟩
  unfold secret at source
  rw [key] at source
  have result := safePremiseBefore (T := theory T) (ex := ex) (secrets n) columns exceptional
    layout.flow valid (cutoff := j) (by
      intro k q κ lt here member z hz
      simp only [exceptional,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hz
      rcases hz with (ind | ⟨name,slot⟩) | ⟨name,rfl⟩
      · exact clearIndependentAllocation valid layout.clean source here ind
      · have only : q ∈ (allRules T).filter (·.name == "out_of_band_psk") :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
        rw [layout.oob] at only
        obtain rfl := List.mem_singleton.mp only
        rcases slot with rfl | rfl
        all_goals
          apply clear_of_separate_fresh (here.firingAt valid) _ rfl
          rw [← key]
          exact here.separateSlots made valid layout.clean (.var ⟨"res_psk",.fresh⟩)
            (.var _) 1 rfl (by decide +kernel)
      · have only : q ∈ (allRules T).filter (·.name == "Reveal_PSK") :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
        rw [layout.release] at only
        obtain rfl := List.mem_singleton.mp only
        exact disclosure layout valid made key here (Std.lt_of_lt_of_le (Tickets.earlier lt) le) safe)
    fire (Nat.le_refl _) p mem
  rw [eq] at result
  have clash := congrFun (result (secret σ) (.head _)) []
  unfold secret at clash
  rw [key] at clash
  change decide (n = n) = false at clash
  simp at clash

#tamarin_check_axioms hidden
end TLS13Draft21.External
