import External.tls13_draft21.Shared.Resumption.Post
import TamarinDyLean.ProtocolProofs.StateInvariant

namespace TLS13Draft21
open Tamarin.Semantics

/- Propagate two facts about every state. The authentication status is a pair
of messages in the domain, and the key columns are computed from the handshake
secret. Saved files use either F_State or L_State in the last phase. -/
namespace State
inductive Claim (α : Type) where
  | auth (status : α)
  | master (hs ms : α)
  | resume (hs rms m : α)
  deriving DecidableEq, Repr

def Claim.map {α β} (f : α → β) : Claim α → Claim β
  | .auth s => .auth (f s)
  | .master h k => .master (f h) (f k)
  | .resume h k m => .resume (f h) (f k) (f m)

def fields (n : String) (arg : Nat → α) : List (Claim α) :=
  if ["ServerPSK","ClientPSK","F_CachePSK"].contains n then [.auth (arg 3)]
  else if ["F_State_C1","F_State_S0","F_State_S1","F_State_C2a","F_State_S2a"].contains n then
    [.auth (arg 25)]
  else if ["F_State_C2b","F_State_C2c","F_State_C2d","F_State_C3",
           "F_State_S2b","F_State_S2c","F_State_S2d","F_State_S3"].contains n then
    [.auth (arg 25), .master (arg 19) (arg 20)]
  else if ["F_State_C4","F_State_S4","L_State_C4","L_State_S4"].contains n then
    [.auth (arg 25), .resume (arg 19) (arg 27) (arg 4)]
  else []

def raw (f : Fact TheoryTerm) := fields f.name fun i => f.args[i]?.getD (.pub "")
noncomputable def ground (f : GFact FV PV sig.equations) :=
  fields f.name fun i => f.args[i]?.getD (cls (.pub "".toUTF8))
abbrev inst (σ : GSubst FV PV) (x : TheoryTerm) := cls (x.inst σ)

theorem natural (f : Fact TheoryTerm) (σ : GSubst FV PV) :
    ground (f.inst sig.equations σ) = (raw f).map (Claim.map (inst σ)) := by
  have eq (i : Nat) : (f.inst sig.equations σ).args[i]?.getD (cls (.pub "".toUTF8)) =
      inst σ (f.args[i]?.getD (.pub "")) := by
    simp only [Fact.inst,List.getElem?_map]
    cases f.args[i]? <;> rfl
  unfold ground raw
  simp only [eq]
  change fields f.name _ = _
  unfold fields
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl

def Status (s : Q) : Prop := ∃ a b : M, a.Built sig ∧ b.Built sig ∧ s = cls (pair a b)

def Holds : Claim Q → Prop
  | .auth s => Status s
  | .master h ms => ms = MsgE.applySym "Extract" [cls (.pub "0".toUTF8),h]
  | .resume h rms m => rms = MsgE.applySym "Expand" [
      MsgE.applySym "Extract" [cls (.pub "0".toUTF8),h],
      MsgE.applySym "pair" [cls (.pub "rms".toUTF8), MsgE.applySym "h" [m]], cls (.pub "32".toUTF8)]

def valid (prem : List (Claim TheoryTerm)) (c : Claim TheoryTerm) : Bool :=
  prem.contains c || match c with
    | .auth s =>
      let a := component s 0
      let b := component s 1
      s == .app "pair" [a,b] && a.declared sig && b.declared sig
    | .master h ms => ms == .app "Extract" [.pub "0",h]
    | .resume h rms m =>
      let ms := component rms 0
      prem.contains (.master h ms) &&
        rms == .app "Expand" [ms,.app "pair" [.pub "rms",.app "h" [m]],.pub "32"]

theorem sound {σ : GSubst FV PV} (sorted : σ.RespectsSorts sig) {prem : List (Claim TheoryTerm)}
    (prior : ∀ c ∈ prem, Holds (c.map (inst σ))) {c} (hyp : valid prem c = true) :
    Holds (c.map (inst σ)) := by
  unfold valid at hyp
  rcases Bool.or_eq_true_iff.mp hyp with old | new
  · exact prior _ (List.contains_iff_mem.mp old)
  cases c with
  | auth s =>
    simp only [Bool.and_eq_true,beq_iff_eq] at new
    refine ⟨(component s 0).inst σ, (component s 1).inst σ,
      Term.inst_built ok.natsyms sorted _ new.1.2, Term.inst_built ok.natsyms sorted _ new.2, ?_⟩
    conv => lhs; rw [new.1.1]
    rfl
  | master h ms =>
    have eq : ms = .app "Extract" [.pub "0",h] := beq_iff_eq.mp new
    subst ms
    simp only [Holds, Claim.map, inst, Term.inst_app, Term.inst_pub, List.map_cons, List.map_nil,
      cls, Msg.cls_app]
    rfl
  | resume h rms m =>
    simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at new
    have ms := prior _ new.1
    change inst σ (component rms 0) = _ at ms
    change inst σ rms = _
    conv => lhs; rw [new.2]
    simp only [inst, Term.inst_app, Term.inst_pub,List.map_cons,List.map_nil,cls,Msg.cls_app] at ms ⊢
    rw [ms]
    rfl

def event (prem : List (Claim TheoryTerm)) (a : Fact TheoryTerm) :=
  let v := a.args[3]?.getD (.pub "")
  let hs := component v 0
  let tail := component v 1
  let rms := component tail 0
  let peer := component (component tail 1) 0
  let auth := component (component (component tail 1) 1) 0
  let m := component (component (component tail 1) 1) 1
  a.name != "RPostHS" ||
    (a.args[3]? == some (packed hs rms peer auth m) && valid prem (.auth auth) &&
      valid prem (.resume hs rms m))

def check (r : Rule) :=
  let prem := r.premises.flatMap raw
  (r.conclusions.flatMap raw).all (valid prem) && r.actions.all (event prem)

variable {tid actor role hs rms peer status m : M}

private theorem fromFields {σ : GSubst FV PV} {h k p a t : TheoryTerm}
    (eq : cls ((packed h k p a t).inst σ) = cls (payload hs rms peer status m))
    (auth : Holds ((Claim.auth a).map (inst σ)))
    (resume : Holds ((Claim.resume h k t).map (inst σ))) :
    Status (cls status) ∧ cls rms = cls (expand (derive hs) m) := by
  simp only [packed,Term.inst_app,List.map_cons,List.map_nil] at eq
  obtain ⟨eh, rest⟩ := pairParts eq
  obtain ⟨ek, rest⟩ := pairParts rest
  obtain ⟨ea, em⟩ := pairParts (pairParts rest).2
  constructor
  · rw [← ea]
    exact auth
  · rw [← ek, ← expandCong (deriveCong eh) em]
    simp only [expand, derive, info, digest, pair, cls, Msg.cls_app, List.map_cons, List.map_nil]
    exact resume

theorem postFacts {T : Theory} {tr : Trace FV PV sig.equations} {time : Rat}
    (trace : IsTrace sig (model T).protocolAndDeductionRules tr)
    (checked : ((model T).protocolAndDeductionRules ++ [freshRule]).all check = true)
    (seen : tr.actionOccursAt (post tid actor role hs rms peer status m) time) :
    Status (cls status) ∧ cls rms = cls (expand (derive hs) m) := by
  let predicate := fun f : GFact FV PV sig.equations => ∀ c ∈ ground f, Holds c
  let result := fun f : GFact FV PV sig.equations => f = post tid actor role hs rms peer status m →
    Status (cls status) ∧ cls rms = cls (expand (derive hs) m)
  apply Theory.action_invariant (T := model T) trace predicate result _ seen rfl
  rintro _ ⟨r, hr, σ, sorted, rfl⟩ _ inputs
  have prior : ∀ c ∈ r.premises.flatMap raw, Holds (c.map (inst σ)) := by
    intro c hc
    obtain ⟨f, hf, member⟩ := List.mem_flatMap.mp hc
    apply inputs (f.inst _ σ) (List.mem_map_of_mem hf)
    rw [natural]
    exact List.mem_map_of_mem member
  obtain ⟨outputs, actions⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)
  constructor
  · intro f hf c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    rw [natural] at hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact sound sorted prior (List.all_eq_true.mp outputs v (List.mem_flatMap.mpr ⟨b,hb,hv⟩))
  · intro f hf eq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    have name : a.name = "RPostHS" := congrArg Fact.name eq
    have data := List.all_eq_true.mp actions a ha
    simp only [event,name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at data
    have e : (a.inst sig.equations σ).args[3]? = some (cls (payload hs rms peer status m)) :=
      congrArg (fun f => f.args[3]?) eq
    simp only [Fact.inst,List.getElem?_map] at e
    rw [data.1.1,Option.map_some,Option.some.injEq] at e
    exact fromFields e (sound sorted prior data.1.2) (sound sorted prior data.2)

#tamarin_check_axioms postFacts

end State
end TLS13Draft21
