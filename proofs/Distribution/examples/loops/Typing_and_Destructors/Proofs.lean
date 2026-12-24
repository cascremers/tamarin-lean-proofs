import Distribution.examples.loops.Typing_and_Destructors.ReplayModel
import TamarinDyLean.ProtocolProofs.ExecutionInvariant
import TamarinDyLean.ProtocolProofs.SealedMessages

namespace Typing_and_Destructors
open Tamarin.Semantics SealedMessages
namespace Protection

abbrev E := deep.sig.equations
abbrev M := MsgE FV PV E
abbrev G := GFact FV PV E
abbrev Exe := Execution FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev Step := GroundRuleInstance FV PV E

/-- Only initiator ciphertexts have the protected form. A failed decryption
    under the distinguished key has the same projection policy as these. -/
def accessible : View → Prop
  | .ordinary => True
  | .pair a b => accessible a ∧ accessible b
  | .sealed b => b = .pair .secret .ordinary
  | _ => False

def enc (x : View) : View → View
  | .key => .sealed x
  | _ => x

def dec (x : View) : View → View
  | .key => match x with | .sealed b => b | _ => .pair .secret .ordinary
  | _ => x

def op (f : FunctionSymbolName) (xs : List View) :=
  match f.text, xs with
  | "pair", [a,b] => View.pair a b
  | "fst", [a] => left a
  | "snd", [a] => right a
  | "senc", [a,k] => enc a k
  | "sdec", [a,k] => dec a k
  | _, _ => .ordinary

theorem decrypt_enc (x k : View) : dec (enc x k) k = x := by cases k <;> rfl

theorem protected_body (x : View) (h : accessible x) : dec x .key = .pair .secret .ordinary := by
  cases x <;> first | rfl | exact h

theorem fst_ok {x} (h : accessible x) : accessible (left x) := by
  cases x <;> first | exact h.1 | trivial
theorem snd_ok {x} (h : accessible x) : accessible (right x) := by
  cases x <;> first | exact h.2 | trivial
theorem enc_ok {x k} (h : accessible x) (hk : accessible k) : accessible (enc x k) := by
  cases k <;> first | exact h | exact False.elim hk
theorem dec_ok {x k} (h : accessible x) (hk : accessible k) : accessible (dec x k) := by
  cases k <;> first | exact h | exact False.elim hk

open Classical in
noncomputable def classify (target x : M) (g : Step) : View :=
  if g.actions = [⟨"IsKey",false,[x]⟩] ∧ x = target then .key
  else if g.premises[0]? = some ⟨"Key",true,[target]⟩ ∧
          g.premises[1]? = some ⟨"Fr",false,[x]⟩ then .secret
  else .ordinary

def consumes (ex : Exe) (x : M) (i : Fin ex.seq.length) :=
  (⟨"Fr",false,[x]⟩ : G) ∈ ex.seq[i.val].1.premises

open Classical in
noncomputable def tag (ex : Exe) (target : M) (n : FV) : View :=
  let x := cls (.fresh n)
  if h : ∃ i, consumes ex x i then classify target x ex.seq[h.choose.val].1 else .ordinary

noncomputable def interpretation (ex : Exe) (target : M) : EquationModel FV PV View :=
  ⟨tag ex target, fun _ => .ordinary, op⟩

theorem laws (ex : Exe) (target : M) : (interpretation ex target).Respects E := by
  intro e he σ
  change e ∈ [Signature.pairing.rules[0],Signature.pairing.rules[1],Signature.symmetricEncryption.rules[0]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals first | rfl | apply decrypt_enc

noncomputable abbrev view (ex : Exe) (target : M) :=
  (interpretation ex target).onClass (laws ex target)

variable {ex : Exe} {target : M}

theorem clean : deep.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by
  decide +kernel

theorem allocated (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired deep ex i r σ) (k : M) (v : String)
    (fresh : ⟨"Fr",false,[cls (σ ⟨v,.fresh⟩)]⟩ ∈ (r.inst E σ).premises) :
    view ex k (cls (σ ⟨v,.fresh⟩)) = classify k (cls (σ ⟨v,.fresh⟩)) (r.inst E σ) := by
  obtain ⟨n,eq⟩ := fire.sorted ⟨v,.fresh⟩
  rw [eq] at fresh ⊢
  let x := cls (.fresh n)
  have h : ∃ j, consumes ex x j := ⟨⟨i,fire.within⟩, by unfold consumes; simp only [fire.same]; exact fresh⟩
  have same := ex.fresh_consumers_unique valid (fun rr hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) x
    h.choose.isLt fire.within h.choose_spec (fire.same ▸ fresh)
  change tag ex k n = _
  unfold tag
  dsimp only
  rw [dite_eq_left h]
  have hit : h.choose = ⟨i,fire.within⟩ := Fin.ext same
  apply congrArg (classify k x)
  exact (congrArg (fun j : Fin ex.seq.length => ex.seq[j.val].1) hit).trans fire.same

open Classical in
noncomputable def keyView (x target : M) : View := if x = target then .key else .ordinary

def safe (ex : Exe) (k : M) (g : G) : Prop :=
  match g.name, g.args with
  | "In", [x] | "Out", [x] | "K", [x] => accessible (view ex k x)
  | "Key", [x] => view ex k x = keyView x k
  | "Secret", [s,x] => x = k → view ex k s = .secret
  | _, _ => True

abbrev msg (σ : GSubst FV PV) (v : String) := cls (σ ⟨v,.msg⟩)
abbrev fr (σ : GSubst FV PV) (v : String) := cls (σ ⟨v,.fresh⟩)

set_option maxHeartbeats 1600000 in
theorem preserve (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    (noRev : ¬ ∃ t, ex.trace.actionOccursAt ⟨"Rev",false,[target]⟩ t)
    {i r σ} (fire : Execution.Fired deep ex i r σ)
    (mem : r ∈ deep.protocolAndDeductionRules ++ [freshRule])
    (pre : ∀ p ∈ r.premises, safe ex target (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) :
    safe ex target (p.inst E σ) := by
  classical
  change r ∈ [Setup_Key.deep,Reveal_Key.deep,Initiator.deep,Responder.deep,
    outRule,inRule,freshKRule,pubKRule,appKRule ⟨"pair",2,false⟩,appKRule ⟨"fst",1,false⟩,
    appKRule ⟨"snd",1,false⟩,appKRule ⟨"senc",2,false⟩,appKRule ⟨"sdec",2,false⟩,
    appKRule ⟨"h",1,false⟩,freshRule] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Setup_Key.deep,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · change view ex target (fr σ "k") = keyView (fr σ "k") target
      rw [allocated valid fire target "k" (.head _)]
      simp [classify,Rule.inst,Fact.inst,Setup_Key.deep,Term.inst,Term.subst,fr,keyView,cls]
    · trivial
  · have key : view ex target (msg σ "k") = keyView (msg σ "k") target :=
      pre _ (.head _)
    have ne : msg σ "k" ≠ target := by
      intro eq
      subst target
      exact noRev ⟨_, (fire.firingAt valid).action _ (.head _)⟩
    simp only [Reveal_Key.deep,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · change accessible (view ex target (msg σ "k"))
      rw [key,keyView,ite_eq_right ne]
      trivial
    · trivial
  · have key : view ex target (msg σ "k") = keyView (msg σ "k") target :=
      pre _ (.head _)
    have distinct : fr σ "sec" ≠ fr σ "pub" :=
      (fire.firingAt valid).distinctFreshPremises clean (.cons _ (.refl _))
    have sec := allocated valid fire target "sec" (.tail _ (.head _))
    have pub := allocated valid fire target "pub" (.tail _ (.tail _ (.head _)))
    unfold fr cls at distinct
    simp [classify,Rule.inst,Fact.inst,Initiator.deep,Term.inst,Term.subst,cls,distinct] at sec pub
    simp only [Initiator.deep,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · change accessible (enc (.pair (view ex target (fr σ "sec")) (view ex target (fr σ "pub")))
        (view ex target (msg σ "k")))
      rw [key,keyView]
      unfold fr msg cls
      rw [sec,pub]
      split <;> first | exact And.intro trivial trivial | rfl
    · trivial
    · trivial
  · have key : view ex target (msg σ "key") = keyView (msg σ "key") target :=
      pre _ (.head _)
    have body : accessible (view ex target (msg σ "msg")) := pre _ (.tail _ (.head _))
    simp only [Responder.deep,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · change accessible (right (dec (view ex target (msg σ "msg")) (view ex target (msg σ "key"))))
      rw [key,keyView]
      split
      · rw [protected_body _ body]; trivial
      · exact snd_ok body
    · trivial
    · change msg σ "key" = target → left (dec (view ex target (msg σ "msg")) (view ex target (msg σ "key"))) = .secret
      intro eq
      rw [key,keyView,ite_eq_left eq,protected_body _ body]
      rfl
    · trivial
  · obtain rfl := List.mem_singleton.mp hp
    exact pre outRule.premises[0] (.head _)
  · change p ∈ [_,_] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact pre inRule.premises[0] (.head _)
  · obtain rfl := List.mem_singleton.mp hp
    have pub := allocated valid fire target "x" (.head _)
    change accessible (view ex target (fr σ "x"))
    rw [pub]
    trivial
  · obtain rfl := List.mem_singleton.mp hp
    obtain ⟨a,ha⟩ := fire.sorted ⟨"x",.pub⟩
    change accessible (view ex target (cls (σ ⟨"x",.pub⟩)))
    rw [ha]
    trivial
  · obtain rfl := List.mem_singleton.mp hp
    exact And.intro (pre _ (.head _)) (pre _ (.tail _ (.head _)))
  · obtain rfl := List.mem_singleton.mp hp
    exact fst_ok (pre _ (.head _))
  · obtain rfl := List.mem_singleton.mp hp
    exact snd_ok (pre _ (.head _))
  · obtain rfl := List.mem_singleton.mp hp
    exact enc_ok (pre _ (.head _)) (pre _ (.tail _ (.head _)))
  · obtain rfl := List.mem_singleton.mp hp
    exact dec_ok (pre _ (.head _)) (pre _ (.tail _ (.head _)))
  · obtain rfl := List.mem_singleton.mp hp
    trivial
  · obtain rfl := List.mem_singleton.mp hp
    trivial

end Protection
open Protection

theorem Responder_secrecy_proof : Responder_secrecy := by
  intro tr adm θ _ s _ key _ i j actions
  obtain ⟨⟨ex,valid,rfl⟩,_⟩ := adm
  change ex.trace.actionOccursAt ⟨"Secret",false,[cls s,cls key]⟩ i ∧
    ex.trace.actionOccursAt ⟨"K",false,[cls s]⟩ j at actions
  change ∃ t, ex.trace.actionOccursAt ⟨"Rev",false,[cls key]⟩ t
  apply Classical.byContradiction
  intro unrevealed
  have inv : ∀ {f t}, ex.trace.actionOccursAt f t → safe ex (cls key) f := @Execution.valid_action_invariant _ _ _ deep ex valid
    (safe ex (cls key)) (preserve valid unrevealed)
  have hidden : view ex (cls key) (cls s) = .secret := inv actions.1 rfl
  have visible : accessible (view ex (cls key) (cls s)) := inv actions.2
  rw [hidden] at visible
  exact visible

end Typing_and_Destructors
