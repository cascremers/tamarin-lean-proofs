import External.securedrop.Executability.FetchOrigin
import TamarinDyLean.ProtocolProofs.SymmetricProjection

namespace SecureDrop.ChallengeProtection
open Tamarin.Semantics GroundExecution Exposure CipherFields
open SourceKeys (col)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem laws (lock : C → Bool) (tag : Nat) : (SealedExposure.SymmetricProjection.model PrivateKeys.ops lock tag).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [SealedExposure.SymmetricProjection.payload,SealedExposure.SymmetricProjection.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact SealedExposure.SymmetricProjection.round _ _
      | funext p; exact Exposure.bitCancelRight ..
      | funext p; exact Exposure.bitCancelLeft ..
      | funext p; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

private abbrev ops := SealedExposure.SymmetricProjection.views PrivateKeys.ops
private abbrev cols := MessageProtection.columns
private def channel (s : String) := ["Server","Client","Server_In","Client_In","Server_Out","Client_Out"].contains s
private def route (r : Rule) (q p : Fact TheoryTerm) :=
  if channel p.name then
    (channel q.name && p.args.take 2 == q.args.take 2) ||
      r.name == "ServerToAdversaryClient" || r.name == "ServerAdversaryFromClient"
  else true
private def plan (r : Rule) (q : Fact TheoryTerm) : Rule :=
  { r with premises := r.premises.filter (route r q), conclusions := [q] }
private abbrev variableChall : Var := ⟨"chall",.fresh⟩
private def other (r : Rule) : SealedExposure.Atom → Bool
  | .variable v => Execution.otherByActions R[37] variableChall r v
  | .box .. => false
private def exceptions := rules.flatMap fun r => r.conclusions.flatMap fun q =>
  ((OpaqueFlow.exceptions ops cols [plan r q]).filter fun x => !other r x.2).map fun x => (r,q,x.2)

private def edges := rules.flatMap fun r => r.conclusions.flatMap fun q =>
  ((plan r q).premises.filter fun p => channel p.name && !(select cols q).isEmpty).map (r,q,·)

private def Exempt (ex : PrivateKeys.Exe) (nr : C) (f : GFact FV PV E) :=
  channel f.name = true ∧ f.args[1]? = some nr ∧ ∃ s, f.args[0]? = some s ∧ ¬ Mailbox.Known ex s

abbrev key (nr shared : M) : M := .app "kdf" [pair nr shared]
abbrev shared (σ : GSubst FV PV) : M := FetchOrigin.dh (FetchOrigin.power (msg σ "k2")) (fr σ "r")
abbrev challengeKey (σ : GSubst FV PV) := key (pub σ "NR") (shared σ)



private theorem protectedEdge {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {nr : C} (active : Mailbox.Uncompromised ex nr)
    {u r ρ q p} (fire : Execution.Fired T ex u r ρ) (edge : (r,q,p) ∈ edges)
    (input : Exempt ex nr (p.inst E ρ)) : Exempt ex nr (q.inst E ρ) := by
  change (r,q,p) ∈ [edges[0],edges[1],edges[2],edges[3],edges[4],edges[5],edges[6],edges[7],edges[8],edges[9],edges[10]] at edge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at edge
  rcases edge with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals obtain ⟨rfl,rest⟩ := Prod.mk.inj eq
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  all_goals first | exact input | skip
  · obtain ⟨_,_,s,hs,hidden⟩ := input
    obtain rfl : cls (msg ρ "adversarySess") = s := Option.some.inj hs
    obtain ⟨ep,he,ν,v,_,net,eq⟩ := fire.origin valid R[10].premises[0] (List.getElem_mem ..)
    change ep ∈ [(rules[42],rules[42].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (msg ν "x") = cls (msg ρ "adversarySess") := Option.some.inj (col eq 0)
    apply False.elim ∘ hidden
    refine ⟨((v+1 : Nat) : Rat),?_⟩
    rw [← same]
    exact (net.firingAt valid).action rules[42].actions[0] (List.getElem_mem ..)
  · have room : cls (pub ρ "Server") = nr := Option.some.inj input.2.1
    obtain ⟨ep,he,ν,v,_,attack,eq⟩ := fire.origin valid R[11].premises[1] (List.getElem_mem ..)
    change ep ∈ [(R[8],R[8].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (pub ν "Server") = nr := (Option.some.inj (col eq 0)).trans room
    apply False.elim ∘ active ((v+1 : Nat) : Rat)
    rw [← same]
    exact (attack.firingAt valid).action R[8].actions[1] (List.getElem_mem ..)

private def encryptedArgs : TheoryTerm → List TheoryTerm
  | .app _ [_,.app _ args] => args
  | _ => []

private def responseKey (k : QuerySessions.Role) (σ : GSubst FV PV) :=
  key (pub σ "NR") (FetchOrigin.dh (FetchOrigin.power (msg σ "k")) (match k with
    | .source => msg σ "s_fetching_sk" | .journalist => fr σ "j_fetching_sk"))

private theorem responseClear {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : QuerySessions.Role) {i σ} (answer : Execution.Fired T ex i k.response σ) (nr : C) (lock : C → Bool) (tag : Nat)
    (same : ∀ room secret, lock (cls (key room secret)) = true → cls room = nr)
    (ordinary : ¬ Exempt ex nr ((k.response.conclusions[0]'(by cases k <;> decide)).inst E σ))
    (safe : SealedExposure.SymmetricProjection.inspect PrivateKeys.ops lock tag
      (.app "senc" [msg σ "id",responseKey k σ]) = clear) :
    SealedExposure.SymmetricProjection.inspect PrivateKeys.ops lock tag (msg σ "id") = clear := by
  by_cases yes : lock (cls (responseKey k σ)) = true
  · have room := same (pub σ "NR") _ yes
    have hidden := QuerySessions.responsePrivate valid k answer
    apply False.elim ∘ ordinary
    cases k <;> exact ⟨rfl,congrArg some room,_,rfl,hidden⟩
  · exact (SealedExposure.SymmetricProjection.transparent (openKey := Bool.eq_false_iff.mpr yes)).symm.trans safe

private theorem sealedChallenge {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i j σ τ tag} (fire : Execution.Fired T ex i R[37] σ) (issue : Execution.Fired T ex j R[37] τ)
    (val : fr τ "chall" = .fresh tag) (lock : C → Bool) (locked : lock (cls (challengeKey τ)) = true) :
    SealedExposure.SymmetricProjection.inspect PrivateKeys.ops lock tag (.app "senc" [fr σ "chall",challengeKey σ]) = clear := by
  obtain ⟨n,raw⟩ := (show ∃ n, fr σ "chall" = .fresh n from fire.sorted variableChall)
  by_cases eq : n = tag
  · have ground := fire.sameAllocation issue valid (by decide +kernel) (congrArg cls (raw.trans (eq ▸ val.symm)))
      (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[37].premises) (n := 3) (by decide)))
      (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[37].premises) (n := 3) (by decide)))
    have data (n : Nat) := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[2]?.bind fun f => f.args[n]?) ground
    have room : cls (pub σ "NR") = cls (pub τ "NR") := Option.some.inj (data 1)
    have secret : cls (shared σ) = cls (shared τ) := Option.some.inj (data 2)
    apply SealedExposure.SymmetricProjection.protectedPayload
    have same : cls (challengeKey σ) = cls (challengeKey τ) := by
      change cls (.app "kdf" [_]) = cls (.app "kdf" [_])
      simp only [Msg.cls_app,List.map_cons,List.map_nil,room,secret]
    exact (congrArg lock same).trans locked
  · apply SealedExposure.SymmetricProjection.sealClear
    rw [raw]
    funext p
    exact decide_eq_false eq


/-- A public-session fetch implies that the matching symmetric challenge was
opened before acceptance, unless the newsroom's channel was compromised. -/
theorem decryption {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fetch : Execution.Fired T ex i R[38] σ) {j τ} (issue : Execution.Fired T ex j R[37] τ)
    (nonce : cls (fr τ "chall") = cls (fr σ "chall"))
    (active : Mailbox.Uncompromised ex (cls (pub τ "NR"))) (known : Mailbox.Known ex (cls (fr σ "sess"))) :
    ∃ u ρ, u < i ∧ Execution.Fired T ex u rules[61] ρ ∧ cls (msg ρ "x2") = cls (challengeKey τ) := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨tag,val⟩ := (show ∃ n, fr τ "chall" = .fresh n from issue.sorted variableChall)
  let lock := fun k : C => decide (k = cls (challengeKey τ))
  have locked : lock (cls (challengeKey τ)) = true := decide_eq_true rfl
  have sameRoom (r s : M) (yes : lock (cls (key r s)) = true) : cls r = cls (pub τ "NR") := by
    have eq := of_decide_eq_true yes
    have args := ConstructorOccurrence.application_fields (target .derivation) [pair r s] [pair (pub τ "NR") (shared τ)] (respects .derivation _) eq
    exact (SourceKeys.parts (List.cons.inj args).1).1
  let obs := SealedExposure.SymmetricProjection.observer (laws lock tag)
  let exempt := Exempt ex (cls (pub τ "NR"))
  obtain ⟨ν,u,lt,answer,token⟩ := FetchOrigin.networkAnswer valid fetch known
  have invariant := answer.premiseBefore valid (cutoff := i) (fun f => ¬ exempt f → OpaqueFlow.Safe obs cols f) (by
    intro w r ρ before fire member pre q hq ordinary
    by_cases empty : (select cols q).isEmpty = true
    · intro x hx
      rw [select_inst,List.isEmpty_iff.mp empty] at hx
      contradiction
    have inputs (p : Fact TheoryTerm) (hp : p ∈ (plan r q).premises) : OpaqueFlow.Safe obs cols (p.inst E ρ) := by
      apply pre p (List.mem_filter.mp hp).1
      intro excluded
      apply ordinary
      apply protectedEdge valid active fire _ excluded
      exact List.mem_flatMap.mpr ⟨r,member,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨hp,by have chan : channel p.name = true := excluded.1; simp [chan,empty]⟩,rfl⟩⟩⟩
    apply OpaqueFlow.preserves (T := T) obs cols (r := plan r q) (List.mem_singleton_self _) fire.sorted
      (fun x hx => by cases hx <;> rfl) inputs _ q (List.mem_singleton_self _)
    intro a ha
    by_cases oth : other r a = true
    · cases a with
      | box => contradiction
      | «variable» v =>
        have sort : v.sort = .fresh := by
          simp only [other,Execution.otherByActions,Bool.and_eq_true,beq_iff_eq] at oth
          exact oth.1.1
        have typed := fire.sorted v
        rw [sort] at typed
        obtain ⟨n,raw⟩ := typed
        change SealedExposure.SymmetricProjection.inspect PrivateKeys.ops lock tag (ρ v) = clear
        rw [raw]
        funext path
        apply decide_eq_false
        rintro rfl
        exact fire.otherByActions_ne issue valid (by decide +kernel) rfl (slot := 3) rfl member oth (congrArg cls (raw.trans val.symm))
    · have he : (r,q,a) ∈ exceptions := List.mem_flatMap.mpr ⟨r,member,List.mem_flatMap.mpr ⟨q,hq,
        List.mem_map.mpr ⟨(plan r q,a),List.mem_filter.mpr ⟨ha,by simp [oth]⟩,rfl⟩⟩⟩
      change (r,q,a) ∈ [exceptions[0],exceptions[1],exceptions[2],exceptions[3],exceptions[4]] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with eq | eq | eq | eq | eq
      all_goals obtain ⟨rfl,rest⟩ := Prod.mk.inj eq
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      · apply responseClear valid .source fire _ lock tag sameRoom ordinary
        exact obs.input cols inputs (.box "senc" (encryptedArgs R[31].premises[1].args[2])) (by decide +kernel)
      · apply responseClear valid .journalist fire _ lock tag sameRoom ordinary
        exact obs.input cols inputs (.box "senc" (encryptedArgs R[34].premises[2].args[2])) (by decide +kernel)
      · exact sealedChallenge valid fire issue val lock locked
      · have openKey : lock (cls (msg ρ "x2")) = false := decide_eq_false (fun eq => absent ⟨w,ρ,before,fire,eq⟩)
        exact (SealedExposure.SymmetricProjection.decrypt (body := msg ρ "x1") openKey).trans
          (obs.input cols inputs (.variable ⟨"x1",.msg⟩) (by decide +kernel))
      · apply SealedExposure.SymmetricProjection.sealClear (body := msg ρ "x1") (key := msg ρ "x2")
        exact obs.input cols inputs (.variable ⟨"x1",.msg⟩) (by decide +kernel)) (Nat.le_of_lt lt) R[7].premises[1] (List.getElem_mem ..)
  have off := invariant (by rintro ⟨channel,_,_⟩; contradiction) (cls (msg ν "msg")) (List.mem_singleton_self _)
  rw [token,← nonce,val] at off
  have bit := congrFun off []
  change decide (tag = tag) = false at bit
  simp at bit

end SecureDrop.ChallengeProtection
