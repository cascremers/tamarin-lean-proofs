import External.ikev2_rfc8784_psk.IKEv2_PSK_main.AuthRegistration

namespace IKEv2PSK_main.AuthOrigin
open Tamarin.Semantics PresharedKeys AuthPayload AuthRegistration
open ConstructorOccurrence (exactArgs)

abbrev prf (a b : M) : M := .app "prf" [a,b]
abbrev selectKey (a : M) (l : String) : M := hash (.app "select" [a,lit l])
abbrev authKey (ppk generated : M) (l : String) := prf ppk (pair (selectKey generated l) (lit "0x01"))
abbrev mac (a b : M) : M := .app "hmac" [a,b]
abbrev materialI (σ : GSubst FV PV) :=
  pair (prf (pair (v σ "n_init") (v σ "n_resp")) (.app "exp" [v σ "KEr",v σ "e_init"]))
    (pair (v σ "n_init") (pair (v σ "n_resp") (pair (v σ "SPI_init") (v σ "SPI_resp"))))
abbrev materialR (σ : GSubst FV PV) := pair (v σ "SKEYSEED") (v σ "S")
abbrev macI (σ : GSubst FV PV) (generated : M) := mac (v σ "ID_init") (authKey (v σ "ppk") generated "pi")
abbrev macR (σ : GSubst FV PV) (generated : M) := mac (v σ "ID_resp") (authKey (v σ "ppk") generated "pr")
abbrev sentI (σ : GSubst FV PV) := body (key σ) (v σ "msg1") (v σ "n_resp") (macI σ (materialI σ))
abbrev recvR (σ : GSubst FV PV) := body (key σ) (v σ "msg1") (v σ "n_resp") (macI σ (materialR σ))
abbrev sentR (σ : GSubst FV PV) := body (key σ) (v σ "msg2") (v σ "n_init") (macR σ (materialR σ))
abbrev recvI (σ : GSubst FV PV) := body (key σ) (v σ "msg2") (v σ "n_init") (mac (v σ "ID_resp") (v σ "SK_pr"))

private def sitesIn (t : TheoryTerm) := (ConstructorOccurrence.encode "h" t).fields.filterMap fun
  | .application args => some args
  | _ => none

variable {ex : Execution FV PV E}

private theorem origin {i r σ} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (wanted : M)
    (dirty : ¬ ConstructorOccurrence.Clear (exactArgs [cls wanted]) (ok _) network (p.inst E σ)) :
    (∃ τ j, j < i ∧ Execution.Fired T ex j R[6] τ ∧ cls (sentI τ) = cls wanted) ∨
    (∃ τ j, j < i ∧ Execution.Fired T ex j R[7] τ ∧ cls (sentR τ) = cls wanted) ∨
    (∃ τ j, j < i ∧ Execution.Fired T ex j rules[22] τ ∧ cls (v τ "x1") = cls wanted) := by
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := ConstructorOccurrence.earlier "h" _ (ok _) network valid fire p mem dirty
  change ep ∈ [sites[0],sites[1],sites[2]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl ⟨τ,j,lt,made,(List.cons.inj (ConstructorOccurrence.arguments_of_hit hit)).1⟩
  · exact Or.inr (Or.inl ⟨τ,j,lt,made,(List.cons.inj (ConstructorOccurrence.arguments_of_hit hit)).1⟩)
  · exact Or.inr (Or.inr ⟨τ,j,lt,made,(List.cons.inj (ConstructorOccurrence.arguments_of_hit hit)).1⟩)

private theorem cannotBuild {σ ρ τ i j} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (registered : Execution.Fired T ex i R[2] ρ) (reg : Enrolled σ ρ)
    (app : Execution.Fired T ex j rules[22] τ) (msg nonce mac : M) :
    cls (v τ "x1") ≠ cls (body (key σ) msg nonce mac) := by
  classical
  intro target
  let want := pad (key σ)
  let guard := exactArgs [cls want]
  have dirty : ¬ ConstructorOccurrence.Clear guard (ok guard) network (rules[22].premises[0].inst E τ) := by
    intro clean
    have h := clean (cls (v τ "x1")) (List.mem_singleton_self _)
    rw [target] at h
    have left := congrFun h [false]
    change ((ConstructorOccurrence.model "h" guard).eval (hash want)).2 [] = false at left
    rw [ConstructorOccurrence.observedApplication "h"] at left
    simp [guard,exactArgs] at left
  rcases origin valid app _ (List.getElem_mem (l := rules[22].premises) (n := 0) (by decide)) want dirty with
    ⟨κ,l,_,_,eq⟩ | ⟨κ,l,_,_,eq⟩ | ⟨κ,l,_,op,eq⟩
  · exact pairNePub _ _ _ (parts eq).2
  · exact pairNePub _ _ _ (parts eq).2
  · exact hidden valid registered reg op eq

private theorem fromNetwork {σ ρ t k r} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (fire : Execution.Fired T ex t r σ) (registered : Execution.Fired T ex k R[2] ρ) (reg : Enrolled σ ρ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (term : TheoryTerm) (selected : term ∈ Exposure.select network p)
    (msg nonce mac : M) (args : List TheoryTerm)
    (site : .application args ∈ (ConstructorOccurrence.encode "h" term).fields)
    (value : args.map (fun x => cls (x.inst σ)) = [cls (body (key σ) msg nonce mac)]) :
    (∃ τ j, j < t ∧ Execution.Fired T ex j R[6] τ ∧ cls (sentI τ) = cls (body (key σ) msg nonce mac)) ∨
    (∃ τ j, j < t ∧ Execution.Fired T ex j R[7] τ ∧ cls (sentR τ) = cls (body (key σ) msg nonce mac)) := by
  classical
  let wanted := body (key σ) msg nonce mac
  have dirty := ConstructorOccurrence.dirtyAt (σ := σ) (ok (exactArgs [cls wanted])) network selected site (decide_eq_true value)
  rcases origin valid fire p mem wanted dirty with sent | sent | ⟨τ,j,_,app,eq⟩
  · exact Or.inl sent
  · exact Or.inr sent
  · exact (cannotBuild valid registered reg app msg nonce mac eq).elim

theorem atResponder {σ t} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex t R[7] σ) :
    (∃ τ j, j < t ∧ Execution.Fired T ex j R[6] τ ∧ cls (sentI τ) = cls (recvR σ)) ∨
    (∃ τ j, j < t ∧ Execution.Fired T ex j R[7] τ ∧ cls (sentR τ) = cls (recvR σ)) := by
  obtain ⟨ρ,k,registered,reg⟩ := responder valid fire
  exact fromNetwork valid fire registered reg R[7].premises[0] (List.getElem_mem ..) R[7].premises[0].args[0]
    (List.mem_singleton_self _) _ _ _ (sitesIn R[7].premises[0].args[0])[0] (by decide +kernel) rfl

theorem atInitiator {σ t} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex t R[8] σ) :
    (∃ τ j, j < t ∧ Execution.Fired T ex j R[6] τ ∧ cls (sentI τ) = cls (recvI σ)) ∨
    (∃ τ j, j < t ∧ Execution.Fired T ex j R[7] τ ∧ cls (sentR τ) = cls (recvI σ)) := by
  obtain ⟨ρ,k,registered,reg⟩ := initiator valid fire R[8].premises[3] (List.getElem_mem ..) rfl rfl rfl rfl
  exact fromNetwork valid fire registered reg R[8].premises[0] (List.getElem_mem ..) R[8].premises[0].args[0]
    (List.mem_singleton_self _) _ _ _ (sitesIn R[8].premises[0].args[0])[0] (by decide +kernel) rfl

end IKEv2PSK_main.AuthOrigin
