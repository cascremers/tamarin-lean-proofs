import Distribution.examples.loops.TESLA_Scheme2_lossless.ReplayModel
import Distribution.examples.loops.TESLA_Scheme2_lossless.TeslaLosslessPackets

namespace TESLA_Scheme2_lossless.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem authenticated {ctx : Context} {σ} (f : Fired ctx.ex ctx.finish R[11] σ)
    (owner : X σ "S" = ctx.owner) : Before ctx.ex "Sent" [X σ "S",X σ "msgNp"] ctx.finish := by
  have stored : Buffered ctx ctx.finish (X σ "S") (X σ "kNpp") (X σ "expiryCheckNp")
      (X σ "msgNp") (X σ "mNp") (X σ "macNp") :=
    historyPremise ctx f (Nat.le_refl _) _ (.head _)
  obtain ⟨epoch,s,rooted,kind,j,earlier,checked,r,τ,p,g,mem,packetEq⟩ := stored owner
  obtain ⟨parent,tag⟩ := checkedPacket (ctx := ctx) f
  have upper : level (X σ "kNpp") ≤ level epoch.top := by
    rcases kind with ⟨same,_⟩ | ⟨shorter,_⟩
    · exact Nat.le_of_eq (congrArg level same)
    · exact Nat.le_of_lt shorter
  rw [parent] at rooted upper
  have live : ¬ Before ctx.ex "Expired" [X σ "kNp"] j := by
    rintro ⟨e,lt,expired⟩
    change ctx.ex.trace.actionOccursAt ⟨"Expired",false,[Q (message (X σ "kNp"))]⟩ (tick e) at expired
    change ctx.ex.trace.actionOccursAt ⟨"NotExpiredHere",false,[Q (message (X σ "expiryCheckNp"))]⟩ (tick j) at checked
    rw [messageClass] at checked expired
    let args := R[11].actions[2].args
    have order := ctx.adm.2 deep.restrictions[1] (List.getElem_mem ..) ctx.θ ctx.typed
      (args[0].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[0] (by decide +kernel))
      (args[1].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[1] (by decide +kernel))
      (args[2].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[2] (by decide +kernel))
      (args[3].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[3] (by decide +kernel))
      (tick ctx.finish) (tick j) (tick e)
      ⟨(f.firingAt ctx.valid).action R[11].actions[2] (by decide +kernel),checked,expired⟩
    change tick j < tick e at order
    have reverse := later lt
    grind
  let w : Window ctx := ⟨epoch,X σ "kNp",j,earlier,rooted,Nat.le_trans (Nat.le_succ _) upper,live⟩
  have pub := prefixPremise ctx j (publicFact w) (publicStep w) g (Nat.le_refl _) p mem
  rw [packetEq] at pub
  change Safe w (view (Q (message (X σ "msgNp")))) at pub
  rw [messageClass] at pub
  change Safe w (X σ "msgNp") at pub
  rcases kind with ⟨first,eq⟩ | ⟨lt,eq⟩
  · rw [eq,tag] at pub
    have sent := pub.2 (show X σ "kNp" = w.key from rfl)
    have height : level (X σ "kNp") + 1 = level w.epoch.top := congrArg level (parent.symm.trans first)
    have shape : expected w (X σ "kNp") (X σ "mNp") = X σ "msgNp" := by
      rw [expected,ite_eq_left height,eq,tag]
    rw [← s,shape] at sent
    exact sent
  · rw [eq,tag] at pub
    have sent := pub.2.2 (show X σ "kNp" = w.key from rfl)
    rw [parent] at lt
    have height : level (X σ "kNp") + 1 ≠ level w.epoch.top := Nat.ne_of_lt lt
    have shape : expected w (X σ "kNp") (X σ "mNp") = X σ "msgNp" := by
      rw [expected,ite_eq_right height,eq,tag,parent]
    rw [← s,shape] at sent
    exact sent

end TESLA_Scheme2_lossless.Auth

namespace TESLA_Scheme2_lossless
open Tamarin.Semantics Auth

/-- An accepted packet has an earlier sender event or the sender's signing key was revealed earlier. -/
theorem authentic_proof : authentic := by
  intro tr adm θ ht m _ s _ key _ check _ t claim
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,rfl,matchEvent⟩ := Execution.fired_of_action (T := deep) valid
    (time := t) (f := ⟨"FromSender",false,[Q m,Q s,Q key,Q check]⟩) claim
  change ep ∈ [(R[11],R[11].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := congrArg Fact.args matchEvent
  change [Q (msg σ "msgNp"),Q (msg σ "S"),Q (msg σ "kNp"),Q (msg σ "expiryCheckNp")] =
    [Q m,Q s,Q key,Q check] at eq
  simp only [List.cons.injEq] at eq
  by_cases revealed : ∃ t, ex.trace.actionOccursAt ⟨"RevealLtk",false,[Q s]⟩ t ∧ t < tick i
  · exact .inr revealed
  · have noLeak : ¬ Before ex "RevealLtk" [X σ "S"] i := by
      rintro ⟨j,lt,leak⟩
      change ex.trace.actionOccursAt ⟨"RevealLtk",false,[Q (message (X σ "S"))]⟩ (tick j) at leak
      rw [messageClass,eq.2.1] at leak
      exact revealed ⟨tick j,leak,later lt⟩
    obtain ⟨j,lt,sent⟩ := authenticated (ctx := ⟨ex,valid,adm,θ,ht,X σ "S",i,noLeak⟩) f rfl
    change ex.trace.actionOccursAt ⟨"Sent",false,[Q (message (X σ "S")),Q (message (X σ "msgNp"))]⟩ (tick j) at sent
    rw [messageClass,messageClass,eq.2.1,eq.1] at sent
    exact .inl ⟨tick j,sent,later lt⟩

end TESLA_Scheme2_lossless
