import External.double_ratchet_clone_detection.double_ratchet.EpochOrigin
import External.double_ratchet_clone_detection.double_ratchet.EpochBudget
import TamarinDyLean.ProtocolProofs.LinearInterval
import TamarinDyLean.ProtocolProofs.CounterOrder

namespace double_ratchet.CounterProgress
open Tamarin.Semantics ThreadOrigin CounterOrder

private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev M := Msg FV PV
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev states : IndexedBudget.Fields := [("UserState",0)]
private abbrev steps : IndexedBudget.Fields := [("ChainStep",0)]
private abbrev field (f : GFact FV PV E) (i : Nat) := f.args[i]?.getD (cls (.pub "0".toUTF8))
private abbrev growing (send : Bool) (x : Q) (f : GFact FV PV E) := Weak T x (field f (if send then 10 else 11))
private abbrev observed (send : Bool) (s n : Q) := if send then s else n
variable {tr : Trace FV PV E}

private theorem increment {x : Q} {m : M} (h : Weak T x (cls m)) :
    Weak T x (cls (.app "union" [m,.pub "0".toUTF8])) :=
  Or.inr (advance (by decide) (by decide +kernel) h ⟨_,.pub _,Msg.cls_binary ..⟩)

private theorem absent {t r σ} (fire : FiringAt T tr t r σ) {f} (seen : tr.actionOccursAt f t)
    (empty : r.actions.all (·.name != f.name) = true) : False := by
  obtain ⟨p,hp,same⟩ := List.mem_map.mp (fire.actionsAt seen)
  exact bne_iff_ne.mp (List.all_eq_true.mp empty p hp) (congrArg Fact.name same)

/-- An initialization for the observed epoch precedes both observations.
The full intervening interval is free of resets of the same thread. -/
theorem interval (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {th a b e : M} (ht : th.Built T.sig) (ha : a.Built T.sig) (hb : b.Built T.sig)
    {i j : Rat} {s n s' n' : Q} (ij : i < j)
    (first : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s,n]) i)
    (second : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s',n']) j)
    (clean : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls a,cls b]) l) :
    EpochOrigin.Gap tr (cls th) i j ∧
    (¬tr.actionOccursAt (row "Initialized" [cls th,cls a,cls b,cls e]) j) ∧
    (∀ {f}, f.name = "DetectClone" → IndexedBudget.field EpochOrigin.monitored f = some (cls th) →
      ¬tr.actionOccursAt f i) := by
  obtain ⟨p,pi,old⟩ := (EpochOrigin.chain adm θ sorted first).resolve_right
    (fun ⟨l,lt,copy⟩ => clean l (Std.lt_trans lt ij) copy)
  obtain ⟨q,qj,new,gap⟩ := (EpochOrigin.latest adm θ sorted second).resolve_right
    (fun ⟨l,lt,copy⟩ => clean l lt copy)
  obtain rfl := EpochBudget.unique adm θ sorted th a b e ht ha hb old new
  have bound : p ≤ i := pi.elim (fun h => h ▸ Std.le_refl _) Std.le_of_lt
  refine ⟨fun act sel lt last => gap act sel (Std.lt_of_le_of_lt bound lt) last,?_,?_⟩
  · intro atEnd
    have same := EpochBudget.unique adm θ sorted th a b e ht ha hb old atEnd
    grind
  · intro f named sel detected
    rcases pi with rfl | lt
    · exact Theory.exclusive_actions adm.1 "Initialized" "DetectClone" rfl named (by decide +kernel) old detected
    · exact gap detected sel lt ij

private theorem base {th a b e s n : Q} {i} (send : Bool)
    (first : tr.actionOccursAt (row "ChainStep" [th,a,b,e,s,n]) i)
    (live : ∀ {f}, f.name = "DetectClone" → IndexedBudget.field EpochOrigin.monitored f = some th →
      ¬tr.actionOccursAt f i) (ep) (he : ep ∈ T.producers "UserState") {σ}
    (fire : FiringAt T tr i ep.1 σ) (marked : IndexedBudget.field states (ep.2.inst E σ) = some th) :
    growing send (observed send s n) (ep.2.inst E σ) := by
  change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (absent fire first (by dsimp only [row]; decide +kernel))
  · exact False.elim (absent fire first (by dsimp only [row]; decide +kernel))
  · exact False.elim (absent fire first (by dsimp only [row]; decide +kernel))
  · have eq := fire.identify_action "ChainStep" rfl R[5].actions[1] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact Or.inl same
  · have eq := fire.identify_action "ChainStep" rfl R[6].actions[4] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact increment (Or.inl same)
  · have eq := fire.identify_action "ChainStep" rfl R[8].actions[4] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact Or.inl same
  · have eq := fire.identify_action "ChainStep" rfl R[10].actions[2] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact increment (Or.inl same)
  · have eq := fire.identify_action "ChainStep" rfl R[12].actions[2] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact Or.inl same
  · have eq := fire.identify_action "ChainStep" rfl R[14].actions[2] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact Or.inl same
  · have eq := fire.identify_action "ChainStep" rfl R[15].actions[3] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact Or.inl same
  · have eq := fire.identify_action "ChainStep" rfl R[16].actions[1] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact Or.inl same
  · have eq := fire.identify_action "ChainStep" rfl R[17].actions[1] (by decide +kernel) first
    cases send with
    | false =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
      exact Or.inl same
    | true =>
      have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
      exact Or.inl same
  · exact False.elim (live (f := R[18].actions[4].inst E σ) rfl marked (fire.action R[18].actions[4] (List.getElem_mem ..)))
  · exact False.elim (live (f := R[19].actions[4].inst E σ) rfl marked (fire.action R[19].actions[4] (List.getElem_mem ..)))
  · exact False.elim (absent fire first (by dsimp only [row]; decide +kernel))
  · exact False.elim (absent fire first (by dsimp only [row]; decide +kernel))

private theorem middle {th : Q} {i j} (gap : EpochOrigin.Gap tr th i j) (send : Bool) (x : Q)
    (ep) (he : ep ∈ T.producers "UserState") {u σ}
    (fire : FiringAt T tr u ep.1 σ) (iu : i < u) (uj : u < j)
    (marked : IndexedBudget.field states (ep.2.inst E σ) = some th)
    (ih : ∀ p ∈ ep.1.premises, p.name = "UserState" → p.persistent = false →
      IndexedBudget.field states (p.inst E σ) = some th → growing send x (p.inst E σ)) :
    growing send x (ep.2.inst E σ) := by
  change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[16],R[16].conclusions[0]), (R[17],R[17].conclusions[0]), (R[18],R[18].conclusions[0]), (R[19],R[19].conclusions[0]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (gap (fire.action R[2].actions[0] (List.getElem_mem ..)) marked iu uj)
  · exact False.elim (gap (fire.action R[3].actions[1] (List.getElem_mem ..)) marked iu uj)
  · exact False.elim (gap (fire.action R[4].actions[0] (List.getElem_mem ..)) marked iu uj)
  · exact False.elim (gap (fire.action R[5].actions[0] (List.getElem_mem ..)) marked iu uj)
  · have old := ih R[6].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact old
    | true => exact increment old
  · have old := ih R[8].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact old
    | true => exact old
  · have old := ih R[10].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact old
    | true => exact increment old
  · have old := ih R[12].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact old
    | true => exact old
  · have old := ih R[14].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact increment old
    | true => exact old
  · have old := ih R[15].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact old
    | true => exact old
  · have old := ih R[16].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact increment old
    | true => exact old
  · have old := ih R[17].premises[0] (List.getElem_mem ..) rfl rfl marked
    cases send with
    | false => exact old
    | true => exact old
  · exact False.elim (gap (fire.action R[18].actions[4] (List.getElem_mem ..)) marked iu uj)
  · exact False.elim (gap (fire.action R[19].actions[4] (List.getElem_mem ..)) marked iu uj)
  · exact False.elim (gap (fire.action R[20].actions[0] (List.getElem_mem ..)) marked iu uj)
  · exact False.elim (gap (fire.action R[21].actions[0] (List.getElem_mem ..)) marked iu uj)

theorem input {th a b e s n : Q} {i j} (send : Bool) (gap : EpochOrigin.Gap tr th i j)
    (first : tr.actionOccursAt (row "ChainStep" [th,a,b,e,s,n]) i)
    (live : ∀ {f}, f.name = "DetectClone" → IndexedBudget.field EpochOrigin.monitored f = some th →
      ¬tr.actionOccursAt f i)
    {r σ} (fire : FiringAt T tr j r σ) (ij : i < j) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (hn : p.name = "UserState") (lin : p.persistent = false)
    (sel : IndexedBudget.field states (p.inst E σ) = some th) :
    growing send (observed send s n) (p.inst E σ) :=
  fire.linearInterval states steps th "UserState" _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    first rfl (base send first live) (middle gap send _) ij (Std.le_refl _) p hp hn lin sel

/-- The state counter bounds the value reported by either kind of ordinary
chain step. A detection may report its incoming receive counter instead. -/
private theorem ordered (send : Bool) (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {th a b e : M} (ht : th.Built T.sig) (ha : a.Built T.sig) (hb : b.Built T.sig)
    {i j : Rat} {s n s' n' : Q} (ij : i < j)
    (first : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s,n]) i)
    (second : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s',n']) j)
    (clean : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls a,cls b]) l)
    (ordinary : send = false → ∀ {f : GFact FV PV E}, f.name = "DetectClone" → ¬tr.actionOccursAt f j) :
    Weak T (observed send s n) (observed send s' n') := by
  obtain ⟨gap,noInit,live⟩ := interval adm θ sorted ht ha hb ij first second clean
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 second
  have thread := congrArg (fun f : GFact FV PV E => f.args[0]?) eq
  have sent := congrArg (fun f : GFact FV PV E => f.args[4]?) eq
  have received := congrArg (fun f : GFact FV PV E => f.args[5]?) eq
  have identities :=  congrArg (fun f : GFact FV PV E => f.args.take 4) eq
  change ep ∈ [(R[5],R[5].actions[1]), (R[6],R[6].actions[4]), (R[8],R[8].actions[4]), (R[10],R[10].actions[2]), (R[12],R[12].actions[2]), (R[14],R[14].actions[2]), (R[15],R[15].actions[3]), (R[16],R[16].actions[1]), (R[17],R[17].actions[1]), (R[18],R[18].actions[1]), (R[19],R[19].actions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply False.elim ∘ noInit
    exact (congrArg (row "Initialized") identities) ▸ fire.action R[5].actions[0] (List.getElem_mem ..)
  · have old := input send gap first live fire ij R[6].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[8].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[10].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[12].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[14].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ increment old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[15].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[16].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ increment old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[17].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact (Option.some.inj received) ▸ old
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[18].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact False.elim (ordinary rfl (f := R[18].actions[4].inst E σ) rfl (fire.action R[18].actions[4] (List.getElem_mem ..)))
    | true => exact (Option.some.inj sent) ▸ old
  · have old := input send gap first live fire ij R[19].premises[0] (List.getElem_mem ..) rfl rfl thread
    cases send with
    | false => exact False.elim (ordinary rfl (f := R[19].actions[4].inst E σ) rfl (fire.action R[19].actions[4] (List.getElem_mem ..)))
    | true => exact (Option.some.inj sent) ▸ old

theorem orderedSend (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {th a b e : M} (ht : th.Built T.sig) (ha : a.Built T.sig) (hb : b.Built T.sig)
    {i j : Rat} {s n s' n' : Q} (ij : i < j)
    (first : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s,n]) i)
    (second : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s',n']) j)
    (clean : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls a,cls b]) l) : Weak T s s' :=
  ordered true adm θ sorted ht ha hb ij first second clean (by intro h; contradiction)

theorem orderedReceive (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {th a b e : M} (ht : th.Built T.sig) (ha : a.Built T.sig) (hb : b.Built T.sig)
    {i j : Rat} {s n s' n' : Q} (ij : i < j)
    (first : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s,n]) i)
    (second : tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e,s',n']) j)
    (clean : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls a,cls b]) l)
    (ordinary : ∀ {f : GFact FV PV E}, f.name = "DetectClone" → ¬tr.actionOccursAt f j) :
    Weak T n n' :=
  ordered false adm θ sorted ht ha hb ij first second clean (fun _ => @ordinary)

end double_ratchet.CounterProgress
