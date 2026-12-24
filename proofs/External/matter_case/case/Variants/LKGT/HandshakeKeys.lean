import External.matter_case.case.Variants.LKGT.SigmaShares
import External.matter_case.case.Variants.LKGT.DHNetwork

namespace MatterCASE.HandshakeKeys
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH SigmaKeys SigmaShares

theorem macPayload {a b c d : M} (h : cls (.app "hmac" [a,b]) = cls (.app "hmac" [c,d])) :
    cls b = cls d := (List.cons.inj (List.cons.inj (ConstructorOccurrence.application_fields "hmac"
      [a,b] [c,d] (symbolSound (by decide) _) h)).2).1

theorem matchedI {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (fire : Execution.Fired T ex i R[10] σ) (sent : Execution.Fired T ex j R[9] τ)
    (key : keyArgs outputR τ = keyArgs inputI σ) :
    ex.trace.actionOccursAt (row "Running_R_Sigma2" [cls (v σ "rNid"),cls (R[10].actions[2].args[3].inst σ)])
       ((j+1 : Nat) : Rat) := by
  have salt := (List.cons.inj (List.cons.inj key).2).1
  have values := parts (parts salt).2
  have rest := parts values.2
  have m1 := digestInj rest.2
  obtain ⟨ep,he,ρ,k,_,start,eq⟩ := fire.origin valid R[10].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have msg := m1.trans (Option.some.inj (col eq 4)).symm
  have fields := parts (parts (parts (parts msg).2).2).2
  have node := ((parts (parts (parts (macPayload fields.1)).2).2).2).trans (Option.some.inj (col eq 1))
  have raw : cls (fresh ρ "iEphsK") = cls (fresh σ "iEphsK") := Option.some.inj (col eq 3)
  have own := (parts fields.2).1.trans (Msg.cls_eq_iff.mpr (EqE.cong "exp" [.pub "g".toUTF8] [] (Msg.cls_eq_iff.mp raw)))
  have data := pairClassCong own (pairClassCong rest.1 (pairClassCong values.1 rest.2))
  change cls (v τ "rNid") = cls (v σ "rNid") at node
  change cls (R[9].actions[1].args[1].inst τ) = cls (R[10].actions[2].args[3].inst σ) at data
  rw [← node,← data]
  exact (sent.firingAt valid).action R[9].actions[1] (List.getElem_mem ..)

theorem publicI {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i j σ τ} (fire : Execution.Fired T ex i R[10] σ) (app : Execution.Fired T ex j rules[31] τ)
    (ss : cls (v τ "x1") = cls (.app "exp" [v σ "rEphpK",fresh σ "iEphsK"])) :
    LeakBefore ex "Leak_NOsK" (cls (v σ "rNid")) i ∨ ¬ Clean ex (cls (share (fresh σ "iEphsK"))) ∨
      ¬ Clean ex (cls (v σ "rEphpK")) := by
  classical
  by_cases leak : LeakBefore ex "Leak_NOsK" (cls (v σ "rNid")) i
  · exact Or.inl leak
  by_cases own : Clean ex (cls (share (fresh σ "iEphsK")))
  case neg => exact Or.inr (Or.inl own)
  by_cases peer : Clean ex (cls (v σ "rEphpK"))
  case neg => exact Or.inr (Or.inr peer)
  have key := shared (PeerCertificates.localI valid fire) (AuthenticatedShares.initiator adm valid fire leak) own peer
  have pre := DHNetwork.premise valid app rules[31].premises[0] (List.getElem_mem ..)
    (cls (v τ "x1")) (List.mem_singleton_self _)
  rw [ss] at pre
  exact False.elim (Bool.noConfusion (key.symm.trans (pre []).2))

theorem publicR {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i j σ τ} (fire : Execution.Fired T ex i R[11] σ) (app : Execution.Fired T ex j rules[31] τ)
    (ss : cls (v τ "x1") = cls (.app "exp" [v σ "iEphpK",fresh σ "rEphsK"])) :
    LeakBefore ex "Leak_NOsK" (cls (v σ "iNid")) i ∨ ¬ Clean ex (cls (share (fresh σ "rEphsK"))) ∨
      ¬ Clean ex (cls (v σ "iEphpK")) := by
  classical
  by_cases leak : LeakBefore ex "Leak_NOsK" (cls (v σ "iNid")) i
  · exact Or.inl leak
  by_cases own : Clean ex (cls (share (fresh σ "rEphsK")))
  case neg => exact Or.inr (Or.inl own)
  by_cases peer : Clean ex (cls (v σ "iEphpK"))
  case neg => exact Or.inr (Or.inr peer)
  have key := shared (PeerCertificates.localR valid fire) (AuthenticatedShares.responder adm valid fire leak) own peer
  have pre := DHNetwork.premise valid app rules[31].premises[0] (List.getElem_mem ..)
    (cls (v τ "x1")) (List.mem_singleton_self _)
  rw [ss] at pre
  exact False.elim (Bool.noConfusion (key.symm.trans (pre []).2))

end MatterCASE.HandshakeKeys
