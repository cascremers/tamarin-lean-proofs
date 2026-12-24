import Distribution.examples.loops.TESLA_Scheme2.Theory
import Distribution.examples.loops.TESLA_Scheme2.TeslaBufferedPackets

namespace TESLA_Scheme2.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem authenticated {ctx : Context} {i σ} (f : Fired ctx.ex i R[11] σ) :
    Before ctx.ex "Sent" [.pair (X σ "m") (.mac (X σ "kRef") (X σ "m"))] i := by
  let packet := V.pair (X σ "m") (.mac (X σ "kRef") (X σ "m"))
  have loop : Loop ctx.ex i (X σ "kZero") (payload (X σ "kZero") (X σ "expiryCheck")
      (X σ "S") (X σ "kRef") packet) := historyPremise ctx f _ (.head _)
  obtain ⟨⟨⟨epoch,_,top⟩,j,τ,g,earlier,checkEq,dataEq⟩,r,l⟩ := atClaim loop
  have checkClass := equalClass checkEq
  have received := (g.firingAt ctx.valid).action R[8].actions[0] (.head _)
  change ctx.ex.trace.actionOccursAt ⟨"NotExpiredHere",false,[Q (msg τ "expiryCheck")]⟩ (tick j) at received
  rw [← checkClass] at received
  have live : ¬ Before ctx.ex "Expired" [X σ "kRef"] j := by
    rintro ⟨e,lt,expired⟩
    change ctx.ex.trace.actionOccursAt ⟨"Expired",false,[Q (message (X σ "kRef"))]⟩ (tick e) at expired
    rw [messageClass] at expired
    let args := R[11].actions[0].args
    have order := ctx.adm.2 deep.restrictions[2] (List.getElem_mem ..) ctx.θ ctx.typed
      (args[0].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[0] (by decide +kernel))
      (args[1].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[1] (by decide +kernel))
      (args[2].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[2] (by decide +kernel))
      (args[3].inst σ) (deep.built_term (by intro h; contradiction) f.sorted args[3] (by decide +kernel))
      (tick i) (tick j) (tick e) ⟨(f.firingAt ctx.valid).action R[11].actions[0] (.head _),received,expired⟩
    change tick j < tick e at order
    have reverse := later lt
    grind
  let w : Window ctx := ⟨epoch,X σ "kRef",j,i,earlier,r.trans (congrArg root top),Nat.le_trans l (Nat.le_of_eq (congrArg level top)),live⟩
  have ok := prefixPremise ctx j (publicFact w) (publicStep w) g (Nat.le_refl _) _ (.tail _ (.head _))
  change Safe w (.pair (X τ "m") (X τ "mac")) at ok
  rw [← dataEq] at ok
  exact ok.2 rfl

end TESLA_Scheme2.Auth

namespace TESLA_Scheme2
open Tamarin.Semantics Auth

/-- A packet accepted by the receiver was sent before the authentication claim. -/
theorem authentic_proof : authentic := by
  intro tr adm θ ht m _ s _ key _ check _ t claim
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,rfl,matchEvent⟩ := Execution.fired_of_action (T := deep) valid
    (time := t) (f := ⟨"FromSender",false,[Q m,Q s,Q key,Q check]⟩) claim
  change ep ∈ [(R[11],R[11].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := congrArg (fun x : GFact FV PV E => x.args[0]?.getD (Q (.pub "0".toUTF8))) matchEvent
  change Q (R[11].actions[0].args[0].inst σ) = Q m at eq
  obtain ⟨j,lt,sent⟩ := authenticated (ctx := ⟨ex,valid,adm,θ,ht⟩) f
  refine ⟨tick j,?_,later lt⟩
  change ex.trace.actionOccursAt ⟨"Sent",false,[Q (message (v (R[11].actions[0].args[0].inst σ)))]⟩ (tick j) at sent
  rw [messageClass,eq] at sent
  exact sent

end TESLA_Scheme2
