import External.imessage_pq3.model.DerivedKnowledge
import External.imessage_pq3.model.ChainOwners
import External.imessage_pq3.model.MessageProtection

namespace iMessagePQ3.MessageKeyKnowledge
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews SignedPackets DerivedKnowledge RegisteredKeys
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site exactArgs)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private def cols : Columns := IdentityKeys.cols.filter (·.1 != "MessageKey") ++ [("NonPQSecKey",[0])]

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (used : Execution.Fired T ex i rules[34] σ) (chain : M)
    (same : cls (msg σ "x2") = cls (hk chain (lit "msg_key"))) :
    (∃ j τ, j < i ∧ Execution.Fired T ex j rules[40] τ ∧ cls (msg τ "x1") = cls chain) ∨
    (∃ k : Step, ∃ u ν j τ, Execution.Fired T ex u k.rule ν ∧ Execution.Fired T ex j R[10] τ ∧
      cls (pub τ "A") = cls (pub ν "Me") ∧ cls (k.chain.inst ν) = cls chain ∧
      cls (msg τ "mk") = cls (hk chain (lit "msg_key"))) := by
  classical
  obtain ⟨ep,he,τ,j,lt,fire,hit⟩ := DerivedKnowledge.origin cols valid used rules[34].premises[1]
    (List.getElem_mem ..) (t := .var ⟨"x2",.msg⟩) (by decide +kernel) chain "msg_key" same
  change ep ∈ [(R[10],.variable ⟨"mk",.msg⟩),(rules[40],.application [.var ⟨"x1",.msg⟩,.var ⟨"x2",.msg⟩])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨k,ν,u,_,gen,who,key⟩ := message valid fire
    rw [keyForm] at key
    let wanted := [cls chain,cls (lit "msg_key")]
    have ok := laws .derivation (exactArgs wanted) (fun _ => clear)
    have transport := congrArg Prod.snd ((marked wanted).sound ok (Msg.cls_eq_iff.mp key))
    change ((marked wanted).eval (msg τ "mk")).2 ≠ clear at hit
    rw [transport,mark] at hit
    have sameArgs : [cls (k.chain.inst ν),cls (lit "msg_key")] = wanted := by
      apply Classical.byContradiction
      intro absent
      exact hit (by funext p; exact decide_eq_false absent)
    have ck := (List.cons.inj sameArgs).1
    exact Or.inr ⟨k,u,ν,j,τ,gen,fire,who,ck,key.trans (Msg.cls_eq_iff.mpr (.cong "hkdf" [] [lit "msg_key"] (Msg.cls_eq_iff.mp ck)))⟩
  · exact Or.inl ⟨j,τ,lt,fire,(List.cons.inj (arguments hit)).1⟩

/-- Attacker knowledge of a sent plaintext requires use of its chain key
in key derivation or a recorded disclosure of that exact message key. -/
theorem alternatives {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (s : Send) {t i σ} (send : Execution.Fired T ex i s.rule σ)
    (known : ex.trace.actionOccursAt (row "K" [cls (fr σ "msg")]) t) :
    (∃ j τ, Execution.Fired T ex j rules[40] τ ∧ cls (msg τ "x1") = cls ((Step.send s).chain.inst σ)) ∨
    (∃ k : Step, ∃ u ν j τ, Execution.Fired T ex u k.rule ν ∧ Execution.Fired T ex j R[10] τ ∧
      cls (pub τ "A") = cls (pub ν "Me") ∧ cls (k.chain.inst ν) = cls ((Step.send s).chain.inst σ) ∧
      cls (msg τ "mk") = cls (s.key.inst σ)) := by
  obtain ⟨j,τ,openKey,eq⟩ := MessageProtection.decryption valid s send known
  have form := keyForm (.send s) σ
  change s.key.inst σ = _ at form
  rw [form] at eq ⊢
  rcases origin valid openKey _ eq with ⟨u,ν,_,derive,key⟩ | logged
  · exact Or.inl ⟨u,ν,derive,key⟩
  · exact Or.inr logged


theorem participants {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (s : Send) {t i σ} (send : Execution.Fired T ex i s.rule σ)
    (known : ex.trace.actionOccursAt (row "K" [cls (fr σ "msg")]) t) :
    (∃ j τ, Execution.Fired T ex j rules[40] τ ∧ cls (msg τ "x1") = cls ((Step.send s).chain.inst σ)) ∨
    (∃ u, ex.trace.actionOccursAt (row "RevealMessageKey" [cls (pub σ "Me"),cls (s.key.inst σ)]) u) ∨
    (∃ u, ex.trace.actionOccursAt (row "RevealMessageKey" [cls (pub σ "Them"),cls (s.key.inst σ)]) u) := by
  rcases alternatives valid s send known with derived | ⟨k,u,ν,j,τ,gen,fire,who,ck,key⟩
  · exact Or.inl derived
  have endpoints := (ChainOwners.participants valid k gen).agree (ChainOwners.participants valid (.send s) send) ck
  have seen := (fire.firingAt valid).action R[10].actions[1] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "RevealMessageKey" [cls (pub τ "A"),cls (msg τ "mk")]) _ at seen
  rw [who,key] at seen
  rcases endpoints with h | h <;> rw [h] at seen
  · exact Or.inr (Or.inl ⟨_,seen⟩)
  · exact Or.inr (Or.inr ⟨_,seen⟩)

end iMessagePQ3.MessageKeyKnowledge
