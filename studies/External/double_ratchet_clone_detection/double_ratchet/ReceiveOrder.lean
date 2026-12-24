import External.double_ratchet_clone_detection.double_ratchet.AuthenticatedReceipt
import External.double_ratchet_clone_detection.double_ratchet.CounterProgress
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace double_ratchet.ReceiveOrder
open Tamarin.Semantics GroundExecution ThreadOrigin CounterOrder AuthenticatedReceipt
private abbrev T := double_ratchet.deep
private abbrev E := T.sig.equations
private abbrev V := Value T.sig
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
variable {tr : Trace FV PV E}

/-- FIFO rules out reversed transmission order. Repeated observations of
one send carry the same counter. Distinct sends use sender monotonicity. -/
theorem ordered (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    (th sender receiver epoch : V) {b b' n n' : Q} {i j : Rat} (ij : i < j)
    (first : tr.actionOccursAt (row "ReceivesMessage" [cls th.term,cls receiver.term,cls sender.term,b,cls epoch.term,n]) i)
    (second : tr.actionOccursAt (row "ReceivesMessage" [cls th.term,cls receiver.term,cls sender.term,b',cls epoch.term,n']) j)
    (cleanS : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls sender.term,cls receiver.term]) l)
    (cleanR : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls receiver.term,cls sender.term]) l) :
    Weak T n n' := by
  obtain ⟨x⟩ := origin adm θ sorted first (fun l h => cleanS l (Std.lt_trans h ij)) (fun l h => cleanR l (Std.lt_trans h ij))
  obtain ⟨y⟩ := origin adm θ sorted second cleanS cleanR
  by_cases same : x.time = y.time
  · have eq := Theory.sameTimeAction adm.1 "ChainStep" (by decide +kernel) rfl rfl (same ▸ x.chain) y.chain
    exact Or.inl (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)).symm
  have threads : cls x.thread.term = cls y.thread.term := by
    apply Classical.byContradiction
    intro different
    have a := Theory.coaction_prefix adm.1 "ChainStep" "Step" 3 (by decide +kernel) x.chain
    have b := Theory.coaction_prefix adm.1 "ChainStep" "Step" 3 (by decide +kernel) y.chain
    obtain ⟨l,h | h,copy⟩ := Association.steps adm θ sorted sender.term receiver.term sender.built receiver.built a b different
    · exact cleanS l (Std.lt_trans h (Std.lt_trans x.earlier ij)) copy
    · exact cleanS l (Std.lt_trans h y.earlier) copy
  have sx : tr.actionOccursAt (row "SendPayload" [cls x.thread.term,cls sender.term,cls receiver.term,cls x.payload.term]) x.time := x.sent
  have cx : tr.actionOccursAt (row "ChainStep" [cls x.thread.term,cls sender.term,cls receiver.term,cls epoch.term,n,x.previousReceive]) x.time := x.chain
  rw [threads] at sx cx
  have before : x.time < y.time := by
    by_cases reversed : y.time < x.time
    · have fifo := adm.2 double_ratchet.messages_are_in_order.deep
        (List.getElem_mem (l := T.restrictions) (n := 3) (by decide)) θ sorted
        y.thread.term y.thread.built th.term th.built sender.term sender.built receiver.term receiver.built
        y.payload.term y.payload.built x.payload.term x.payload.built y.time x.time j i
        ⟨reversed,y.sent,sx,y.received,x.received⟩
      exact False.elim ((Std.not_lt_of_ge (Std.le_of_lt ij)) fifo)
    grind
  exact CounterProgress.orderedSend adm θ sorted y.thread.built sender.built receiver.built before cx y.chain
    (fun l h => cleanS l (Std.lt_trans h y.earlier))

#tamarin_check_axioms ordered
end double_ratchet.ReceiveOrder
