import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Options
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace composition_spdm_fix.Stored
open Tamarin.Semantics GroundExecution CausalPredecessor Options
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/- Track (peer, public key, digest) through the persistent thread state
and all of its session copies. The two directions have different peer
columns. The public key can be cleared or installed on either path. -/
def views : List TermProjection :=
  [⟨"StateInit", false, [.arg 2,.arg 8,.arg 9]⟩,
   ⟨"KeyExchangeInit", false, [.arg 3,.arg 4,.arg 5]⟩,
   ⟨"StateResp", false, [.arg 1,.arg 8,.arg 9]⟩,
   ⟨"KeyExchangeResp", false, [.arg 2,.arg 4,.arg 5]⟩]

def sources := [(R[6],R[6].conclusions[0]),(R[7],R[7].conclusions[0]),
  (R[15],R[15].conclusions[0]),(R[35],R[35].conclusions[0]),
  (R[20],R[20].conclusions[0]),(R[37],R[37].conclusions[0]),(R[37],R[37].conclusions[1])]

theorem checked : (T.protocolAndDeductionRules ++ [freshRule]).all
    (StateProvenance.check views sources) = true := by decide +kernel

local instance : DecidableEq Rule := fun a b =>
  decidable_of_iff (a.name = b.name ∧ a.premises = b.premises ∧ a.actions = b.actions ∧ a.conclusions = b.conclusions)
    (by cases a; cases b; simp)

def starts (target : TermProjection) :=
  (T.emitters target.name).all fun (r,a) => (target.raw a).all fun k =>
    (r.premises.any fun p => StateProvenance.key ⟨.pub,.app⟩ views p == some k) ||
    (r.conclusions.any fun c => sources.contains (r,c) && StateProvenance.key ⟨.pub,.app⟩ views c == some k)

def requester : TermProjection := ⟨"IStoredCert",false,[.arg 2,.arg 3,.arg 4]⟩
def responder : TermProjection := ⟨"RStoredCert",false,[.arg 1,.arg 3,.arg 4]⟩

theorem initOK : starts requester = true := by decide +kernel
theorem respOK : starts responder = true := by decide +kernel

variable {tr : Trace FV PV E} {i : Rat}

theorem source (target : TermProjection) (check : starts target = true)
    (adm : T.IsAdmissibleTrace tr) {f : GFact FV PV E}
    (seen : tr.actionOccursAt f i) (name : f.name = target.name)
    {k : List (MsgE FV PV E)} (held : TermProjection.ground _ target f = some k) :
    ∃ ep ∈ sources, ∃ σ t, t ≤ i ∧ FiringAt T tr t ep.1 σ ∧
      StateProvenance.key (KeyExpr.classAlgebra FV PV E) views (ep.2.inst E σ) = some k := by
  obtain ⟨ep,he,σ,fire,rfl⟩ := T.firing_of_action adm.1 seen
  rw [TermProjection.natural,Option.map_eq_some_iff] at held
  obtain ⟨raw,rawEq,rfl⟩ := held
  rw [name] at he
  have start := List.all_eq_true.mp check ep he
  change (target.raw ep.2).all _ = true at start
  rw [rawEq] at start
  rcases Bool.or_eq_true_iff.mp start with h | h
  · obtain ⟨p,hp,e⟩ := List.any_eq_true.mp h
    obtain ⟨s,hs,τ,t,lt,made,data⟩ := StateProvenance.origin views sources checked fire p hp
      (k := raw.map (fun x => (x.inst σ).cls E)) (by rw [StateProvenance.key_inst,beq_iff_eq.mp e]; rfl)
    exact ⟨s,hs,τ,t,Rat.le_of_lt lt,made,data⟩
  · obtain ⟨p,_,h⟩ := List.any_eq_true.mp h
    have ⟨mem,e⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,List.contains_iff_mem.mp mem,σ,i,Rat.le_refl,fire,by
      rw [StateProvenance.key_inst,beq_iff_eq.mp e]; rfl⟩

/-- For non-null keys there are only two installing rules. An installation
can be simultaneous with an IStoredCert observation. -/
def Installed (tr : Trace FV PV E) (i : Rat) (peer pk digest : MsgE FV PV E) :=
  ∃ (σ : GSubst FV PV) (t : Rat), t ≤ i ∧
    ((FiringAt T tr t R[20] σ ∧ peer = cls (σ ⟨"oidR",.fresh⟩) ∧
      pk = cls (.app "pk" [σ ⟨"ltk",.fresh⟩]) ∧ digest = cls (σ ⟨"digest",.msg⟩)) ∨
     (FiringAt T tr t R[37] σ ∧ peer = cls (σ ⟨"oidI",.fresh⟩) ∧
      pk = cls (.app "pk" [σ ⟨"ltkI",.fresh⟩]) ∧ digest = cls (σ ⟨"digest_init",.msg⟩)))

theorem installed (target : TermProjection) (check : starts target = true)
    (adm : T.IsAdmissibleTrace tr) {f : GFact FV PV E}
    (seen : tr.actionOccursAt f i) (name : f.name = target.name)
    {peer pk digest : MsgE FV PV E}
    (held : TermProjection.ground _ target f = some [peer,pk,digest])
    (nonNull : pk ≠ cls (.pub "NULL".toUTF8)) : Installed tr i peer pk digest := by
  obtain ⟨ep,he,σ,t,le,fire,data⟩ := source target check adm seen name held
  refine ⟨σ,t,le,?_⟩
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  all_goals first
    | exact (nonNull (Option.some.inj (congrArg (fun xs => xs[1]?) (Option.some.inj data))).symm).elim
    | skip
  · change some [cls (σ ⟨"oidR",.fresh⟩),cls (.app "pk" [σ ⟨"ltk",.fresh⟩]),
      cls (σ ⟨"digest",.msg⟩)] = some [peer,pk,digest] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    exact Or.inl ⟨fire,data.1.symm,data.2.1.symm,data.2.2.symm⟩
  all_goals
    change some [cls (σ ⟨"oidI",.fresh⟩),cls (.app "pk" [σ ⟨"ltkI",.fresh⟩]),
      cls (σ ⟨"digest_init",.msg⟩)] = some [peer,pk,digest] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    exact Or.inr ⟨fire,data.1.symm,data.2.1.symm,data.2.2.symm⟩

theorem fromRequester (adm : T.IsAdmissibleTrace tr) {tid oid peer pk digest : Message}
    (seen : tr.actionOccursAt (row "IStoredCert" [cls tid,cls oid,cls peer,cls pk,cls digest]) i)
    (nonNull : cls pk ≠ cls (.pub "NULL".toUTF8)) :
    Installed tr i (cls peer) (cls pk) (cls digest) :=
  installed requester initOK adm seen rfl rfl nonNull

theorem fromResponder (adm : T.IsAdmissibleTrace tr) {tid oid peer pk digest : Message}
    (seen : tr.actionOccursAt (row "RStoredCert" [cls tid,cls peer,cls oid,cls pk,cls digest]) i)
    (nonNull : cls pk ≠ cls (.pub "NULL".toUTF8)) :
    Installed tr i (cls peer) (cls pk) (cls digest) :=
  installed responder respOK adm seen rfl rfl nonNull

end composition_spdm_fix.Stored
