import External.imessage_pq3.model.MessageKeyKnowledge
import External.imessage_pq3.model.ChainSubterms

namespace iMessagePQ3.ChainKnowledge
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews DerivedKnowledge RegisteredKeys ChainOwners
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site exactArgs)
open RatchetKeys (Material V)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def cols : Columns := IdentityKeys.cols.filter (fun x => x.1 != "ChainKey" && x.1 != "Session") ++
  [("Session",[8,9,10,11,12]),("NonPQSecKey",[0])]

private noncomputable abbrev view (wanted : List Q) (c : Q) :=
  ((marked wanted).onClass (laws .derivation (exactArgs wanted) (fun _ => clear)) c).2

private theorem matchingKey {a b root ck x} (shape : Ordered a b root ck)
    (hit : view [x,cls (lit "chain_key")] ck ≠ clear) :
    ck = MsgE.applySym "hkdf" [x,cls (lit "chain_key")] := by
  classical
  let wanted := [x,cls (lit "chain_key")]
  cases shape with
  | start m paired _ _ =>
    obtain ⟨first,last,ctx⟩ := paired
    change ((marked wanted).eval (hk (RatchetKeys.derive (RatchetKeys.derive m.dh m.previous) m.kem).term m.context.term)).2 ≠ clear at hit
    rw [mark] at hit
    apply False.elim (hit ?_)
    funext p
    apply decide_eq_false
    intro eq
    have second : cls m.context.term = cls (lit "chain_key") := (List.cons.inj (List.cons.inj eq).2).1
    rw [ctx] at second
    exact TamarinDyLean.public_ne_constructor AuthenticatedPacket.ok _ (f := "pair") (by decide +kernel)
      [first,last] (by decide : T.sig.hasSym "pair" 2 = true) second.symm
  | advance prev _ =>
    change ((marked wanted).eval (hk prev.term (lit "chain_key"))).2 ≠ clear at hit
    rw [mark] at hit
    have args : [cls prev.term,cls (lit "chain_key")] = wanted := by
      apply Classical.byContradiction
      intro absent
      exact hit (by funext p; exact decide_eq_false absent)
    exact (Msg.cls_app "hkdf" [prev.term,lit "chain_key"]).trans (congrArg (MsgE.applySym "hkdf") args)

theorem advance {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (used : Execution.Fired T ex i rules[40] σ) (prev : M)
    (eq : cls (msg σ "x1") = cls (hk prev (lit "chain_key"))) :
    (∃ j τ, j < i ∧ Execution.Fired T ex j rules[40] τ ∧ cls (msg τ "x1") = cls prev) ∨
    (∃ j τ, Execution.Fired T ex j R[9] τ ∧ cls (msg τ "ck") = cls (hk prev (lit "chain_key")) ∧
      ∃ k : Step, ∃ u ν, Execution.Fired T ex u k.rule ν ∧
        cls (pub τ "A") = cls (pub ν "Me") ∧ cls (msg τ "ck") = cls (k.chain.inst ν)) := by
  classical
  obtain ⟨ep,he,τ,j,lt,fire,hit⟩ := DerivedKnowledge.origin cols valid used rules[40].premises[0]
    (t := .var ⟨"x1",.msg⟩) (List.getElem_mem ..) (by decide +kernel) prev "chain_key" eq
  change ep ∈ [(R[9],.variable ⟨"ck",.msg⟩),(rules[40],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨k,ν,u,_,gen,who,ck⟩ := chain valid fire
    have h := participants valid k gen
    change view [cls prev,cls (lit "chain_key")] (cls (msg τ "ck")) ≠ clear at hit
    rw [ck] at hit
    have matched := h.elim (fun f => matchingKey f hit) (fun f => matchingKey f hit)
    exact Or.inr ⟨j,τ,fire,ck.trans (matched.trans (Msg.cls_app "hkdf" [prev,lit "chain_key"]).symm),k,u,ν,gen,who,ck⟩
  · exact Or.inl ⟨j,τ,lt,fire,(List.cons.inj (arguments hit)).1⟩

end iMessagePQ3.ChainKnowledge
