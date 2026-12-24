import TamarinDyLean.ProtocolProofs.PublicKeyFields
import External.tls13_draft10.proof_partial_mutual_secrets.ServerCredentials
import External.tls13_draft10.proof_partial_mutual_secrets.static_dh_invariant

namespace TLS_13_secrets.CachedConfig
open Tamarin.Semantics GroundExecution ServerCredentials SignatureOccurrence
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev lit (s : String) : Message := .pub s.toUTF8
abbrev payload (pre ex e more : Message) := pair (pair pre (pair ex (pair (share e) more))) (lit "server_cert_verify")
abbrev sites := obligations rules
abbrev Generated (ex : Exe) (who e : Q) := ∃ t, ex.trace.actionOccursAt (row "GenServerDH" [who,e]) t
theorem parts {a b c d : Message} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

theorem built {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (x : Var)
    (decl : (Term.var x : TheoryTerm).declared T.sig = true := by decide +kernel) : (σ x).Built T.sig :=
  T.built_term (by intro h; contradiction) fire.sorted (.var x) decl

theorem publicRegistration {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Pk")
    {owner sk} (id : (p.inst E σ).args[0]? = some owner) (key : (p.inst E σ).args[1]? = some (cls (pk sk))) :
    ∃ ρ l, Execution.Fired T ex l R[0] ρ ∧ cls (pub ρ "A") = owner ∧ cls (fresh ρ "ltkA") = cls sk := by
  obtain ⟨ep,he,ρ,l,_,made,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨ρ,l,made,Option.some.inj ((col eq 0).trans id),publicKey_injective allowed (Option.some.inj ((col eq 1).trans key))⟩

theorem generated {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "ServerDH")
    {who e} (id : (p.inst E σ).args[0]? = some who) (exp : (p.inst E σ).args[1]? = some e) : Generated ex who e := by
  obtain ⟨ep,he,ρ,l,_,used,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[3],R[3].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have act := (used.firingAt valid).action R[3].actions[0] (List.getElem_mem ..)
  obtain ⟨t,earlier,_⟩ := static_dh_invariant.proof ex.trace adm θ b.sorted (pub ρ "S") (built used _) (fresh ρ "y") (built used _) _ act
  change ex.trace.actionOccursAt (row "GenServerDH" [cls (pub ρ "S"),cls (fresh ρ "y")]) _ at earlier
  have a : cls (pub ρ "S") = who := Option.some.inj ((col eq 0).trans id)
  have f : cls (fresh ρ "y") = e := Option.some.inj ((col eq 1).trans exp)
  exact ⟨t,by rwa [a,f] at earlier⟩

private theorem matched {m k : ServerCredentials.Q} {τ : GSubst FV PV} {v w : TheoryTerm}
    (hit : value (byPublicKey (exactPair m k)) τ (.signature v w) ≠ Exposure.clear) :
    cls (v.inst τ) = m ∧ cls (pk (w.inst τ)) = k := by
  classical
  apply Classical.byContradiction
  intro no
  apply hit
  funext p
  apply decide_eq_false
  exact fun ⟨msg,key⟩ => no ⟨msg,(Msg.cls_app "pk" [w.inst τ]).trans key⟩

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i bound r σ} (fire : Execution.Fired T ex i r σ) (limit : i ≤ bound)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (t : TheoryTerm) (arg : t ∈ p.args)
    (visible : .variable ⟨"s_signature",.msg⟩ ∈ (encode t).fields)
    {ρ l} (enrolled : Execution.Fired T ex l R[0] ρ) (who : cls (pub ρ "A") = cls (pub σ "S"))
    (key : cls (fresh ρ "ltkA") = cls (fresh σ "ltkS"))
    (pre exts more : Message)
    (success : cls (.app "verify" [v σ "s_signature",payload pre exts (v σ "y") more,pk (fresh σ "ltkS")]) = cls (.app "true" [])) :
    Revealed ex (cls (pub σ "S")) bound ∨ Generated ex (cls (pub σ "S")) (cls (v σ "y")) := by
  classical
  let data := payload pre exts (v σ "y") more
  let g := exactPair (cls data) (cls (pk (fresh σ "ltkS")))
  have bit := marked_of_verified g allowed _ _ _ success (by simp [g,exactPair,data])
  have dirty : ¬ Clean (byPublicKey g) (respects (byPublicKey g) allowed) (p.inst E σ) := by
    intro clean
    have clear := visible_clear (respects (byPublicKey g) allowed) σ arg visible clean
    exact Bool.noConfusion (bit.symm.trans (congrFun clear []))
  obtain ⟨ep,he,τ,j,lt,sent,hit⟩ := earlierIn _ (respects (byPublicKey g) allowed) valid fire p mem dirty
  change ep ∈ [sites[0],sites[0],sites[2],sites[2],sites[4],sites[4],sites[6],sites[6],sites[8],sites[8],sites[10],sites[11]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨msg,signer⟩ := matched hit
    have exponent := TamarinDyLean.generator_exponent ok (by decide) (by decide) (by decide) "g".toUTF8
      (a := fresh τ "y") (b := v σ "y") (built sent _) (built fire _) (parts (parts (parts (parts msg).1).2).2).1
    obtain ⟨κ,k,reg,id,sk⟩ := privateKey valid sent R[8].premises[1] (List.getElem_mem ..) rfl
      (owner := cls (pub τ "S")) (key := cls (fresh τ "ltkS")) rfl rfl
    have peer := (id.symm.trans (sameOwner valid reg enrolled ((sk.trans (publicKey_injective allowed signer)).trans key.symm))).trans who
    right
    exact generated valid adm sent R[8].premises[0] (List.getElem_mem ..) rfl (congrArg some peer) (congrArg some exponent)
  · obtain ⟨msg,signer⟩ := matched hit
    have exponent := TamarinDyLean.generator_exponent ok (by decide) (by decide) (by decide) "g".toUTF8
      (a := fresh τ "y2") (b := v σ "y") (built sent _) (built fire _) (parts (parts (parts (parts msg).1).2).2).1
    obtain ⟨κ,k,reg,id,sk⟩ := privateKey valid sent R[31].premises[2] (List.getElem_mem ..) rfl
      (owner := cls (pub τ "S")) (key := cls (fresh τ "ltkS")) rfl rfl
    have peer := (id.symm.trans (sameOwner valid reg enrolled ((sk.trans (publicKey_injective allowed signer)).trans key.symm))).trans who
    right
    exact generated valid adm sent R[31].premises[1] (List.getElem_mem ..) rfl (congrArg some peer) (congrArg some exponent)
  · have conflict := (parts (matched hit).1).2
    exact False.elim ((by decide : "client_cert_verify" ≠ "server_cert_verify")
      (String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok (by decide) rfl rfl conflict))))
  · obtain ⟨msg,signer⟩ := matched hit
    have exponent := TamarinDyLean.generator_exponent ok (by decide) (by decide) (by decide) "g".toUTF8
      (a := fresh τ "y2") (b := v σ "y") (built sent _) (built fire _) (parts (parts (parts (parts msg).1).2).2).1
    obtain ⟨κ,k,reg,id,sk⟩ := privateKey valid sent R[34].premises[3] (List.getElem_mem ..) rfl
      (owner := cls (pub τ "S")) (key := cls (fresh τ "ltkS")) rfl rfl
    have peer := (id.symm.trans (sameOwner valid reg enrolled ((sk.trans (publicKey_injective allowed signer)).trans key.symm))).trans who
    right
    exact generated valid adm sent R[34].premises[2] (List.getElem_mem ..) rfl (congrArg some peer) (congrArg some exponent)
  · have conflict := (parts (matched hit).1).2
    exact False.elim ((by decide : "client_cert_verify" ≠ "server_cert_verify")
      (String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok (by decide) rfl rfl conflict))))
  · have conflict := (parts (matched hit).1).2
    exact False.elim ((by decide : "client_cert_verify" ≠ "server_cert_verify")
      (String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok (by decide) rfl rfl conflict))))
  · left
    apply Classical.byContradiction
    intro clean
    apply hidden valid enrolled sent (matchKey := (publicKey_injective allowed (matched hit).2).trans key.symm)
    rintro ⟨u,rev,early⟩
    rw [who] at rev
    apply clean
    exact ⟨u,rev,Std.lt_trans early (by exact_mod_cast Nat.succ_lt_succ (Nat.lt_of_lt_of_le lt limit))⟩

end TLS_13_secrets.CachedConfig
