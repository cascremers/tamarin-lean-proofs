import External.imessage_pq3.model.KemHistory

namespace iMessagePQ3.HistoricalDisclosure
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews KemUse RootPhases KemHistory RootGrowth
open SessionEvents (T R Q row)
open RatchetKeys (Material)
open RatchetDerivation (Input openSalt)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def Ancestor (ex : Exe) (me them kem root : Q) (strict : Bool) := ∃ i σ, Execution.Fired T ex i R[8] σ ∧
  (cls (pub σ "A") = me ∨ cls (pub σ "A") = them) ∧ cls (msg σ "kemSS") = kem ∧ Growth (cls (msg σ "rk")) strict root

private def Resolved (ex : Exe) (k : Phase) (σ : GSubst FV PV) :=
  KeyDisclosure ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 3)) ∨
  ∃ strict, Ancestor ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 2)) (cls (k.step.root.inst σ)) strict

private theorem fromPrior {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (k : Phase)
    (fire : Execution.Fired T ex i k.step.rule σ) (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i)
    (prior : Prior ex i (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 2)) (cls (k.secret σ 3))
      (cls (k.material valid fire).previous.term)) (input : Input ex (cls (k.material valid fire).previous.term))
    (ih : ∀ j, j < i → ∀ (l : Phase) (τ : GSubst FV PV), Execution.Fired T ex j l.step.rule τ →
      IdentityKeys.Quiet ex.trace (cls (pub τ "Them")) j → Input ex (cls (l.step.root.inst τ)) → Resolved ex l τ) :
    KeyDisclosure ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 3)) ∨
    Ancestor ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 2)) (cls (k.step.root.inst σ)) true := by
  obtain ⟨l,j,τ,lt,src,data⟩ := prior
  simp only [frame,List.cons.injEq,and_true] at data
  obtain ⟨me,them,ss,pk,rk⟩ := data
  have earlier : IdentityKeys.Quiet ex.trace (cls (pub τ "Them")) j := by
    rw [them]
    exact fun t before => quiet t (Std.lt_trans before (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)))
  rcases ih j lt l τ src earlier (rk.symm ▸ input) with key | ⟨strict,w,ν,leak,who,salt,growth⟩
  · rw [me,them,pk] at key
    exact Or.inl key
  · rw [me,them] at who
    rw [rk] at growth
    exact Or.inr ⟨w,ν,leak,who,salt.trans ss,(k.root valid fire).symm ▸ Growth.extend (k.material valid fire) growth⟩

private theorem resolve {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules) (i : Nat)
    (k : Phase) (σ : GSubst FV PV) (fire : Execution.Fired T ex i k.step.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) (input : Input ex (cls (k.step.root.inst σ))) : Resolved ex k σ := by
  induction i using Nat.strongRecOn generalizing k σ with
  | ind i ih =>
    rcases RootKnowledge.origin adm valid k fire input with ⟨u,ρ,outer,atMid⟩ | ⟨u,ρ,leak,who,salt,rk⟩
    · let m := k.material valid fire
      let inner := RatchetKeys.derive m.dh m.previous
      rcases alternatives adm valid k fire quiet with ⟨⟨source⟩,ss⟩ | ⟨zero,prior⟩
      · obtain ⟨j,τ,derive,_,used⟩ := openSalt valid outer inner.term m.kem.term source.salt atMid
        exact Or.inl (source.disclose valid ⟨j,τ,derive,Or.inr used⟩)
      · have z : RatchetInputs.Salt (cls m.kem.term) := zero.symm ▸ RatchetInputs.Salt.zero
        obtain ⟨j,τ,derive,atInner,_⟩ := openSalt valid outer inner.term m.kem.term z atMid
        obtain ⟨l,v,ν,_,gen,data⟩ := (show Prior _ _ _ _ _ _ _ from prior)
        have prev := Option.some.inj (congrArg (fun xs : List Q => xs[4]?) data)
        have eq : cls (l.step.root.inst ν) = cls m.previous.term := prev
        have rootSalt : RatchetInputs.Salt (cls m.previous.term) := by
          rw [← eq,l.root valid gen]
          exact .previous _
        obtain ⟨w,μ,base,_,used⟩ := openSalt valid derive m.dh.term m.previous.term rootSalt atInner
        rcases fromPrior valid k fire quiet prior ⟨w,μ,base,Or.inr used⟩ ih with key | ancestor
        · exact Or.inl key
        · exact Or.inr ⟨true,ancestor⟩
    · exact Or.inr ⟨false,u,ρ,leak,who,salt,rk ▸ Growth.initial⟩

/-- At the currently sending ratchet, a root disclosure can account for the
inherited KEM secret only at a strictly earlier root in its derivation. -/
theorem current {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Phase) {i σ} (fire : Execution.Fired T ex i k.step.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) (kem : Input ex (cls (k.material valid fire).kem.term))
    (prev : Input ex (cls (k.material valid fire).previous.term)) :
    KeyDisclosure ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 3)) ∨
    Ancestor ex (cls (pub σ "Me")) (cls (pub σ "Them")) (cls (k.secret σ 2)) (cls (k.step.root.inst σ)) true := by
  rcases alternatives adm valid k fire quiet with ⟨⟨s⟩,_⟩ | ⟨_,prior⟩
  · exact Or.inl (s.disclose valid kem)
  · exact fromPrior valid k fire quiet prior prev (fun j _ => resolve adm valid j)

end iMessagePQ3.HistoricalDisclosure
