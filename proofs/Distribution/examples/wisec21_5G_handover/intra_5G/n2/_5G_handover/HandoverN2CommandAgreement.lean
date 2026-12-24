import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2CommandCipher

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem sameUser {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : Basis ex}
    (seed : cls (a.subst key) = cls (b.subst key)) : cls (a.subst supi) = cls (b.subst supi) := by
  obtain ⟨k,σ,i,left⟩ := a
  obtain ⟨n,τ,j,right⟩ := b
  have eq := left.sameAllocation right valid clean seed
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (atSlot k)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (atSlot n)))
  have col := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind (fun f => f.args[0]?)) eq
  cases k <;> cases n <;> exact Option.some.inj col

theorem flagMode {m n : Mode} (eq : cls m.flag = cls n.flag) : m = n := by
  cases m <;> cases n <;> first | rfl | exact False.elim (distinctTags (s := "0") (t := "1") (by decide) eq)
                                       | exact False.elim (distinctTags (s := "1") (t := "0") (by decide) eq)

structure CoreCommand (ex : Exe) (m : Mode) (e : Basis ex) where
  sender : GSubst FV PV
  sent : Nat
  command : Execution.Fired T ex sent R[21] sender
  session : cls (sender src) = cls (e.subst sid)
  commandFlag : cls (flag sender) = cls m.flag
  forwarder : GSubst FV PV
  atStep : Nat
  start : Execution.Fired T ex atStep m.forward forwarder
  original : cls (forwarder src) = cls (sender src)
  user : cls (forwarder supi) = cls (e.subst supi)
  core : cls (forwarder cn) = cls (e.subst cn)
  value : cls (amf forwarder) = cls e.base

abbrev Honest (ex : Exe) (t : Rat) (x : M) := ex.trace.actionOccursAt (row "Honest" [cls x]) t
theorem userHonesty {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Mode) {i σ}
    (f : Execution.Fired T ex i l.user σ) : Honest ex ((i+1 : Nat) : Rat) (σ supi) ∧
    Honest ex ((i+1 : Nat) : Rat) (σ cn) ∧ Honest ex ((i+1 : Nat) : Rat) (σ sran) ∧ Honest ex ((i+1 : Nat) : Rat) (σ tran) := by
  cases l
  · exact ⟨(f.firingAt valid).action R[23].actions[9] (List.getElem_mem ..),(f.firingAt valid).action R[23].actions[10] (List.getElem_mem ..),
      (f.firingAt valid).action R[23].actions[8] (List.getElem_mem ..),(f.firingAt valid).action R[23].actions[7] (List.getElem_mem ..)⟩
  · exact ⟨(f.firingAt valid).action R[24].actions[10] (List.getElem_mem ..),(f.firingAt valid).action R[24].actions[11] (List.getElem_mem ..),
      (f.firingAt valid).action R[24].actions[9] (List.getElem_mem ..),(f.firingAt valid).action R[24].actions[8] (List.getElem_mem ..)⟩

/-- Follow the ciphertext to the serving RAN, authenticate the core command on
its channel, and bind the core session's fresh identifier to the UE epoch. -/
theorem userCommandSource {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Mode) {i σ}
    (f : Execution.Fired T ex i l.user σ) (e : Basis ex)
    (user : cls (e.subst supi) = cls (σ supi)) (core : cls (e.subst cn) = cls (σ cn))
    (radio : cls e.radio = cls (msg σ "K_gNB")) (quiet : ¬ Compromised ex ((i+1 : Nat) : Rat)) :
    ∃ path : CoreCommand ex l e, ∃ δ v, Execution.Fired T ex v R[22] δ ∧
      cls (msg δ "K_gNB") = cls e.radio ∧ cls (δ tran) = cls (σ tran) := by
  obtain ⟨uh,ch,sh,_⟩ := userHonesty valid l f
  have base : Shielded e .keep := shieldForAgreement valid e .keep quiet (user.symm ▸ uh) (core.symm ▸ ch)
  have noRadio : ¬ Disclosure ex (cls (e.subst supi)) "K_gNB" e.radio := by
    rintro ⟨u,rev⟩
    rw [user] at rev
    exact quiet ⟨σ supi,T.built_term (by intro h; contradiction) f.sorted (.var supi) rfl,tag "K_gNB" e.radio,
      T.built_term (by intro h; contradiction) e.made.sorted (.app "pair" [.pub "K_gNB",.app "KDF" [.app "KDF" [.var key,.var supi],.pub "MAX_NAS_COUNT"]]) (by decide +kernel),u,rev,uh⟩
  obtain ⟨δ,v,sent,old,branch,node⟩ := commandAuthenticated valid l f e radio.symm (protectRadio valid e noRadio base)
  obtain ⟨ran,rs,owns,srcId⟩ := servingRAN valid sent
  obtain ⟨ue,us,uOwn⟩ := servingUE valid l f
  have ground := (fieldsK (fieldsK (rs.trans old)).1).1
  have uSeed := (fieldsK (fieldsK (us.trans radio.symm)).1).1
  have actor := owns.symm.trans ((basisAgreement valid ground).1.trans (((basisAgreement valid uSeed).1.symm).trans uOwn))
  have noChannel : ¬ ChannelRelease ex (cls (δ sran)) := by
    rintro ⟨k,rev⟩
    rw [actor] at rev
    exact quiet ⟨σ sran,T.built_term (by intro h; contradiction) f.sorted (.var sran) rfl,lit "secureChannel",.pub _,k,rev,sh⟩
  obtain ⟨τ,j,command,session,flagEq⟩ := commandSource valid sent noChannel
  obtain ⟨n,ρ,u,start,id,mode⟩ := commandForward valid command
  obtain rfl := flagMode (mode.trans (flagEq.trans branch))
  have same := session.trans (srcId.symm.trans (basisAgreement valid ground).2)
  obtain ⟨b,fields⟩ := coreStart valid n start
  have seed := sessionBasis valid (fields.session.trans (id.trans same))
  have sub := sameUser valid seed
  exact ⟨⟨τ,j,command,same,flagEq.trans branch,ρ,u,start,id,fields.subscriber.symm.trans sub,fields.owner.symm.trans (sameCore valid seed),
    fields.amf.symm.trans (kCong seed sub)⟩,δ,v,sent,old,node⟩

theorem userCommand {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Mode) {i σ}
    (f : Execution.Fired T ex i l.user σ) (e : Basis ex)
    (user : cls (e.subst supi) = cls (σ supi)) (core : cls (e.subst cn) = cls (σ cn))
    (radio : cls e.radio = cls (msg σ "K_gNB")) (quiet : ¬ Compromised ex ((i+1 : Nat) : Rat)) :
    Nonempty (CoreCommand ex l e) := by
  obtain ⟨path,_⟩ := userCommandSource valid l f e user core radio quiet
  exact ⟨path⟩

theorem oneUserCommand {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ} (l n : Mode)
    (f : Execution.Fired T ex i l.user σ) (g : Execution.Fired T ex j n.user τ) (seed : cls (σ key) = cls (τ key)) : i = j := by
  let outputs : IndexedBudget.Fields := [("St_2_UE",3)]
  let states : IndexedBudget.Fields := [("St_1_UE",3)]
  have out (m : Mode) {i σ} (f : Execution.Fired T ex i m.user σ) :
      (m.user.conclusions[0]'(by cases m <;> decide)).inst E σ ∈ (ex.seq[i]'f.within).1.conclusions := by
    rw [f.same]; apply List.mem_map_of_mem; exact List.getElem_mem ..
  have field (m : Mode) (σ : GSubst FV PV) : IndexedBudget.field outputs
      ((m.user.conclusions[0]'(by cases m <;> decide)).inst E σ) = some (cls (σ key)) := by cases m <;> rfl
  exact IndexedBudget.uniqueOutput valid states outputs (by decide +kernel) clean (cls (σ key)) f.within g.within
    (out l f) (out n g) (field l σ) ((field n τ).trans (congrArg some seed.symm))

end «5G_n2_handover».Amf
