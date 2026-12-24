import External.double_ratchet_clone_detection.double_ratchet.EpochExchange

namespace double_ratchet.EpochSynchronization
open Tamarin.Semantics GroundExecution ThreadOrigin EpochExchange
private abbrev T := double_ratchet.deep
private abbrev E := T.sig.equations
private abbrev V := Value T.sig
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
variable {tr : Trace FV PV E}

/-- The two starts of a chain step's epoch, together with the local interval
in which a different epoch cannot start. -/
structure Context (tr : Trace FV PV E) (th a b epoch : Q) (t : Rat) where
  initialized : Rat
  bound : initialized ≤ t
  peer : Exchange tr th a b epoch initialized
  started : Rat
  start : tr.actionOccursAt (row "StartInitialize" [th,a,b,epoch]) started
  current : ∀ {u e}, started < u → u < t →
    tr.actionOccursAt (row "StartInitialize" [th,a,b,e]) u → epoch = e

theorem context (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {th a b epoch s n t} (step : tr.actionOccursAt (row "ChainStep" [th,a,b,epoch,s,n]) t)
    (clean : ∀ l, l < t → ¬tr.actionOccursAt (row "CloneUser" [a,b]) l) :
    Nonempty (Context tr th a b epoch t) := by
  obtain ⟨i,order,init,afterInit⟩ := (EpochOrigin.latest adm θ sorted step).resolve_right
    (fun ⟨l,lt,copy⟩ => clean l lt copy)
  have bound : i ≤ t := order.elim (fun h => h ▸ Std.le_refl _) Std.le_of_lt
  obtain ⟨j,_,start,afterStart⟩ := (EpochOrigin.startBeforeInit adm init).resolve_right
    (fun ⟨l,lt,copy⟩ => clean l (Std.lt_of_lt_of_le lt bound) copy)
  obtain ⟨peer⟩ := exchange adm.1 init
  refine ⟨⟨i,bound,peer,j,start,?_⟩⟩
  intro u e ju ut begun
  by_cases earlier : u < i
  · exact False.elim (afterStart begun rfl ju earlier)
  by_cases later : i < u
  · exact False.elim (afterInit begun rfl later ut)
  have same : i = u := by grind
  exact EpochOrigin.coinitialized adm (same ▸ init) begun

private theorem sameThread (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    (a b : V) {th th' : Q} {i j bound : Rat} (ib : i ≤ bound) (jb : j ≤ bound)
    (left : tr.actionOccursAt (row "Step" [th,cls a.term,cls b.term]) i)
    (right : tr.actionOccursAt (row "Step" [th',cls a.term,cls b.term]) j)
    (clean : ∀ l, l < bound → ¬tr.actionOccursAt (row "CloneUser" [cls a.term,cls b.term]) l) : th = th' := by
  apply Classical.byContradiction
  intro distinct
  obtain ⟨l,li | lj,clone⟩ := Association.steps adm θ sorted a.term b.term a.built b.built left right distinct
  · exact clean l (Std.lt_of_lt_of_le li ib) clone
  · exact clean l (Std.lt_of_lt_of_le lj jb) clone

/-- FIFO delivery of both application payloads and initialization roots
forces the peer and local chain steps to belong to the same epoch. -/
theorem synchronized (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    (sendThread receiveThread sender receiver sendEpoch receiveEpoch payload : V)
    {i j : Rat} {s n s' n' : Q} (ij : i < j)
    (sc : tr.actionOccursAt (row "ChainStep" [cls sendThread.term,cls sender.term,cls receiver.term,cls sendEpoch.term,s,n]) i)
    (rc : tr.actionOccursAt (row "ChainStep" [cls receiveThread.term,cls receiver.term,cls sender.term,cls receiveEpoch.term,s',n']) j)
    (sent : tr.actionOccursAt (row "SendPayload" [cls sendThread.term,cls sender.term,cls receiver.term,cls payload.term]) i)
    (received : tr.actionOccursAt (row "ReceivePayload" [cls receiveThread.term,cls receiver.term,cls sender.term,cls payload.term]) j)
    (cleanS : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls sender.term,cls receiver.term]) l)
    (cleanR : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls receiver.term,cls sender.term]) l) :
    cls sendEpoch.term = cls receiveEpoch.term := by
  obtain ⟨a⟩ := context adm θ sorted sc (fun l lt => cleanS l (Std.lt_trans lt ij))
  obtain ⟨b⟩ := context adm θ sorted rc cleanR
  have asj := Std.lt_trans (Std.lt_of_lt_of_le a.peer.earlier a.bound) ij
  have bsj := Std.lt_of_lt_of_le b.peer.earlier b.bound
  have aStart := a.peer.start
  have bStart := b.peer.start
  have aThread := sameThread adm θ sorted receiver sender (Std.le_of_lt asj) (Std.le_refl j)
    (Theory.coaction_prefix adm.1 "StartInitialize" "Step" 3 (by decide +kernel) aStart)
    (Theory.coaction_prefix adm.1 "ChainStep" "Step" 3 (by decide +kernel) rc) cleanR
  have bThread := sameThread adm θ sorted sender receiver (Std.le_of_lt bsj) (Std.le_of_lt ij)
    (Theory.coaction_prefix adm.1 "StartInitialize" "Step" 3 (by decide +kernel) bStart)
    (Theory.coaction_prefix adm.1 "ChainStep" "Step" 3 (by decide +kernel) sc) cleanS
  rw [aThread] at aStart
  rw [bThread] at bStart
  apply Classical.byContradiction
  intro different
  have order := adm.2 double_ratchet.no_parallel_initializations.deep
    (List.getElem_mem (l := T.restrictions) (n := 2) (by decide)) θ sorted
    sendThread.term sendThread.built receiveThread.term receiveThread.built
    sender.term sender.built receiver.term receiver.built sendEpoch.term sendEpoch.built receiveEpoch.term receiveEpoch.built
    a.started a.peer.time b.peer.time b.started ⟨a.start,aStart,bStart,b.start,fun h => different (Msg.cls_eq_iff.mpr h)⟩
  rcases order with forward | backward
  · have beginBefore : a.started < b.peer.time := forward.1
    have before : i < b.peer.time := by
      by_cases early : b.peer.time < i
      · exact False.elim (different (a.current beginBefore early bStart))
      have neq : b.peer.time ≠ i := by
        intro same
        exact Theory.exclusive_actions adm.1 "ChainStep" "StartInitialize" rfl rfl (by decide +kernel) sc (same ▸ bStart)
      grind
    have follow := b.peer.sent
    rw [bThread] at follow
    have fifo := adm.2 double_ratchet.messages_are_in_order.deep
      (List.getElem_mem (l := T.restrictions) (n := 3) (by decide)) θ sorted
      sendThread.term sendThread.built receiveThread.term receiveThread.built sender.term sender.built
      receiver.term receiver.built payload.term payload.built b.peer.root.term b.peer.root.built
      i b.peer.time j b.initialized ⟨before,sent,follow,received,b.peer.received⟩
    exact (Std.not_lt_of_ge b.bound) fifo
  · have startBefore : b.started < a.peer.time := backward.2.2.2
    exact different (b.current startBefore asj aStart).symm

#tamarin_check_axioms synchronized

#tamarin_check_axioms context
end double_ratchet.EpochSynchronization
