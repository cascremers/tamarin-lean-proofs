import Distribution.examples.csf26_ac.toy_voting_system.toy_voting_system_not_diff.Theory
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.PremiseBefore
import TamarinDyLean.ProtocolProofs.EquationModel
import TamarinDyLean.ProtocolProofs.QuotientApplication

namespace toyVotingSystem
open Tamarin.Semantics GroundExecution
namespace Ballots

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
abbrev E := deep.sig.equations
abbrev V := Value deep.sig
abbrev M := MsgE FV PV E
abbrev G := GFact FV PV E
abbrev Exe := Execution FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

/-- The equation laws quantify over arbitrary terms, but the eventual
    registration witnesses must be built from declared symbols. Replace
    undeclared applications by a fixed public constant. -/
def bounded : EquationModel FV PV V where
  fresh := .fresh
  pub p := ⟨.pub p,.pub p⟩
  app f xs := if h : deep.sig.hasSym f xs.length = true then .app f xs h else .pub ""

theorem unchanged {x : Message} (h : x.Built deep.sig) : (bounded.eval x).term = x := by
  induction h with
  | fresh | pub => rfl
  | nat _ hn => contradiction
  | app f xs hf _ ih =>
    rw [EquationModel.eval,EquationModel.evalList_eq_map]
    simp only [bounded,List.length_map,hf,Value.app,List.map_map]
    exact congrArg (Term.app f) (List.map_congr_left ih |>.trans (List.map_id _))

noncomputable def base (f : FunctionSymbolName) (xs : List M) :=
  if deep.sig.hasSym f xs.length then MsgE.applySym f xs else cls (.pub "".toUTF8)

abbrev Paths := List Bool → Prop
def fork (x y : Paths) : Paths
  | [] => False
  | false :: p => x p
  | true :: p => y p

def ciphertext (v p r : Message) : Message := .app "enc" [v,p,r]
def marked (v : Message) (x : M) := ∃ p r : V, x = cls (ciphertext v p.term r.term)
def guardRoot (x : Paths) (h : Prop) : Paths
  | [] => x [] ∧ h
  | p :: ps => x (p :: ps)

/-- The root tracks ballots for v. Partial decryption preserves the mark,
    and re-encryption requires the input to be an actual encryption of v.
    The rest of the path handles projections and decryption equations. -/
noncomputable def observeVote (v : Message) (f : FunctionSymbolName) (xs : List (M × Paths)) : Paths :=
  match f.text,xs with
  | "pair",[x,y] => fork x.2 y.2
  | "fst",[x] => fun p => x.2 (false :: p)
  | "snd",[x] => fun p => x.2 (true :: p)
  | "enc",[x,_,_] => fun p => match p with | [] => x.1 = cls v | _ :: q => x.2 q
  | "reenc",[x,_,_] => guardRoot x.2 (marked v x.1)
  | "pdec",[x,_] | "comb",[x,_] => x.2
  | "dec",[x,_] | "transform",[x] => fun p => x.2 (false :: p)
  | "union",[x,y] => fun p => x.2 p ∨ y.2 p
  | _,_ => fun _ => False

noncomputable def model (v : Message) : EquationModel FV PV (M × Paths) where
  fresh n := (cls (.fresh n),fun _ => False)
  pub p := (cls (.pub p),fun _ => False)
  app f xs := (base f (xs.map Prod.fst),observeVote v f xs)

theorem payload (v x : Message) : ((model v).eval x).1 = cls (bounded.eval x).term := by
  induction x using Msg.ind with
  | hfresh | hpub => rfl
  | happ f xs ih =>
    change base f (((model v).evalList xs).map Prod.fst) = _
    rw [EquationModel.eval,EquationModel.evalList_eq_map,EquationModel.evalList_eq_map,List.map_map]
    unfold base
    simp only [List.length_map]
    split
    next h =>
      have app : (bounded.eval (.app f xs)).term = .app f ((xs.map bounded.eval).map Value.term) := by
        rw [EquationModel.eval,EquationModel.evalList_eq_map]
        simp only [bounded,List.length_map,h,dite_eq_left,Value.app]
      rw [← EquationModel.evalList_eq_map,← EquationModel.eval,app]
      unfold cls
      rw [Msg.cls_app]
      simp only [List.map_map]
      exact congrArg (MsgE.applySym f) (List.map_congr_left ih)
    next h => simp only [bounded,List.length_map,h]; rfl

theorem respects (v : Message) : (model v).Respects E := by
  intro e he σ
  have mem := he
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  apply Prod.ext
  · rw [payload,payload]
    apply Msg.cls_eq_iff.mpr
    have eq := EqE.inst he (fun j => (bounded.eval (σ j)).term)
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact eq
  · rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try rfl
    · funext p
      cases p with
      | cons => rfl
      | nil =>
        let m := ciphertext (σ 0) (.app "pk" [σ 1]) (σ 2)
        change (((model v).eval (σ 0)).1 = cls v ∧ marked v ((model v).eval m).1) =
          (((model v).eval (σ 0)).1 = cls v)
        apply propext
        refine ⟨And.left,fun h => ⟨h,?_⟩⟩
        rw [payload] at h ⊢
        refine ⟨bounded.eval (.app "pk" [σ 1]),bounded.eval (σ 2),?_⟩
        change cls (ciphertext (bounded.eval (σ 0)).term _ _) = _
        unfold ciphertext
        unfold cls at h ⊢
        rw [Msg.cls_app,Msg.cls_app]
        simp only [List.map_cons,List.map_nil]
        rw [h]
    · funext p; exact propext (or_assoc ..).symm
    · funext p; exact propext (or_comm ..)

def ticket (x k : Message) : G :=
  ⟨"Registered",false,[cls (.app "pair" [x,.app "sign" [x,k]])]⟩

theorem same_ticket {x y : Message} (h : cls x = cls y) (k : Message) : ticket x k = ticket y k := by
  unfold ticket cls
  unfold cls at h
  simp only [Msg.cls_app,List.map_cons,List.map_nil,h]

def prior (ex : Exe) (v : Message) (j : Nat) :=
  ∃ (p r k : V) (t : Rat), ex.trace.actionOccursAt (ticket (ciphertext v p.term r.term) k.term) t ∧
    t < ((j+1 : Nat) : Rat)

def channel (name : String) := ["Auth","AuthRecv","AuthSend"].contains name

def carried (ex : Exe) (v : Message) (j : Nat) (g : G) : Prop :=
  channel g.name = true →
    match g.args with
    | [_,x] | [_,_,x] => ((model v).onClass (respects v) x).2 [] → prior ex v j
    | _ => True

abbrev term (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩

theorem registration {ex : Exe} {i j : Nat} {σ : GSubst FV PV}
    (_valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    (v : Message) (lt : i < j) (fire : Execution.Fired deep ex i mixnet.deep σ)
    (x k : String) (seen : ex.trace.actionOccursAt (ticket (term σ x) (term σ k)) ((i+1 : Nat) : Rat))
    (ok : marked v ((model v).eval (term σ x)).1) : prior ex v j := by
  rw [payload,unchanged (fire.sorted ⟨x,.msg⟩)] at ok
  obtain ⟨p,r,eq⟩ := ok
  rw [same_ticket eq] at seen
  exact ⟨p,r,⟨term σ k,fire.sorted ⟨k,.msg⟩⟩,_,seen,Rat.natCast_lt_natCast.mpr (by omega)⟩

theorem routes :
    (deep.protocolAndDeductionRules ++ [freshRule]).filter
      (fun r => r.conclusions.any (fun p => channel p.name)) =
    [authentic_channel_send.deep,authentic_channel_receive.deep,mixnet.deep,authorityK1.deep,authorityK2.deep] := by
  rfl

/-- All marked ballots carried on authenticated channels before the cutoff
    have been registered before that cutoff. The mixnet is the only source. -/
theorem preserve {ex : Exe} (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    (v : Message) {j i : Nat} {r σ} (lt : i < j) (fire : Execution.Fired deep ex i r σ)
    (hr : r ∈ deep.protocolAndDeductionRules ++ [freshRule])
    (pre : ∀ p ∈ r.premises,carried ex v j (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions) : carried ex v j (p.inst E σ) := by
  intro ch
  have relevant : r ∈ (deep.protocolAndDeductionRules ++ [freshRule]).filter
      (fun r => r.conclusions.any (fun p => channel p.name)) :=
    List.mem_filter.mpr ⟨hr,List.any_eq_true.mpr ⟨p,hp,ch⟩⟩
  rw [routes] at relevant
  simp only [List.mem_cons,List.not_mem_nil,or_false] at relevant
  rcases relevant with rfl|rfl|rfl|rfl|rfl
  · change p ∈ [_,_] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact pre authentic_channel_send.deep.premises[0] (.head _) rfl
    · contradiction
  · obtain rfl := List.mem_singleton.mp hp
    exact pre authentic_channel_receive.deep.premises[0] (.head _) rfl
  · have fromMix :
        ((((model v).eval (term σ "voteA")).2 [] ∧ marked v ((model v).eval (term σ "voteA")).1) ∨
         (((model v).eval (term σ "voteB")).2 [] ∧ marked v ((model v).eval (term σ "voteB")).1)) → prior ex v j := by
      rintro (⟨_,ha⟩|⟨_,hb⟩)
      · exact registration valid v lt fire "voteA" "kA"
          ((fire.firingAt valid).action mixnet.deep.actions[1] (.tail _ (.head _))) ha
      · exact registration valid v lt fire "voteB" "kB"
          ((fire.firingAt valid).action mixnet.deep.actions[2] (.tail _ (.tail _ (.head _)))) hb
    change p ∈ [_,_] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact fromMix
  · obtain rfl := List.mem_singleton.mp hp
    exact pre authorityK1.deep.premises[1] (.tail _ (.head _)) rfl
  · obtain rfl := List.mem_singleton.mp hp
    exact pre authorityK2.deep.premises[1] (.tail _ (.head _)) rfl

theorem publications : deep.emitters "VotePublished" =
    [(authority.deep,authority.deep.actions[1]),(authority.deep,authority.deep.actions[2])] := by rfl

theorem before {ex : Exe} (valid : ex.Valid deep.sig deep.protocolAndDeductionRules)
    {j σ} (fire : Execution.Fired deep ex j authority.deep σ) (v : Message)
    (eq : cls (term σ "voteA") = cls v ∨ cls (term σ "voteB") = cls v) : prior ex v j := by
  have carriedPair := fire.premiseBefore valid (cutoff := j) (carried ex v j) (preserve valid v)
    (Nat.le_refl j) authority.deep.premises[1] (.tail _ (.head _)) rfl
  apply carriedPair
  change ((model v).eval (term σ "voteA")).1 = cls v ∨ ((model v).eval (term σ "voteB")).1 = cls v
  rw [payload,payload,unchanged (fire.sorted ⟨"voteA",.msg⟩),unchanged (fire.sorted ⟨"voteB",.msg⟩)]
  exact eq

end Ballots
open Ballots

theorem eligibility_proof : eligibility := by
  intro tr adm θ _ v _ t seen
  obtain ⟨⟨ex,valid,rfl⟩,_⟩ := adm
  change ex.trace.actionOccursAt ⟨"VotePublished",false,[cls v]⟩ t at seen
  obtain ⟨ep,mem,σ,j,fire,rfl,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ deep.emitters "VotePublished" at mem
  rw [publications] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have earlier : prior ex v j := by
    rcases mem with rfl|rfl
    · exact before valid fire v (.inl (List.cons.inj (Fact.mk.inj same).2.2).1)
    · exact before valid fire v (.inr (List.cons.inj (Fact.mk.inj same).2.2).1)
  obtain ⟨p,r,k,i,action,lt⟩ := earlier
  exact ⟨p.term,p.built,r.term,r.built,k.term,k.built,i,action,lt⟩

end toyVotingSystem
