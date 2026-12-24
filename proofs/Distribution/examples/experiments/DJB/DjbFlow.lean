import Distribution.examples.experiments.DJB.DjbProtection

namespace DJB.Protection
open Tamarin.Semantics DHObservation
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Released (ex : Exe) (x : C) := ∃ i, ex.trace.actionOccursAt (row "SesskRev" [x]) (tick i)
abbrev Policy.holds (p : Policy) (ex : Exe) (f : GFact FV PV E) : Prop :=
  match f.name with
  | "In" | "K" | "Out" => p.Safe (field 0 f)
  | "SessionKey" => Released ex (field 0 f) → p.Safe (field 3 f)
  | _ => True

abbrev outer (σ : GS) := tup (share (F σ "ltkI")) (enc (share (F σ "ekI")) (hash (pow (V σ "pkR") (F σ "ltkI"))))
abbrev answer (σ : GS) := tup (share (F σ "ekR")) (F σ "cookie")
abbrev finalPayload (σ : GS) := tup (V σ "pkI") (enc (V σ "X") (hash (pow (V σ "pkI") (F σ "ltkR"))))
abbrev ikey (σ : GS) := hash (pow (V σ "Y") (F σ "ekI"))
abbrev rawKey (σ : GS) := pow (V σ "X") (F σ "ekR")

structure Checks (ex : Exe) (p : Policy) (cut : Nat) : Prop where
  ok : Valid ex
  zero : p.allow (Q (lit "0"))
  share : ∀ {i σ}, Fire ex i R[2] σ → p.allow (Q (Protection.share (F σ "ekI")))
  reply : ∀ {i σ}, Fire ex i R[3] σ → p.allow (Q (answer σ)) ∧ p.Safe (Q (F σ "cookie"))
  init : ∀ {i σ}, i < cut → Fire ex i R[2] σ → p.Safe (Q (V σ "Y")) →
    (Public (view p.sel (Q (ikey σ))) ∨ p.allow (Q (outer σ))) ∧ (Released ex (Q (F σ "ekI")) → p.Safe (Q (ikey σ)))
  resp : ∀ {i σ}, i < cut → Fire ex i R[4] σ → p.Safe (Q (V σ "X")) →
    (Public (view p.sel (Q (hash (rawKey σ)))) ∨ p.allow (Q (finalPayload σ))) →
    Released ex (Q (F σ "ekR")) → p.Safe (Q (rawKey σ))
  long : ∀ {i σ}, i < cut → Fire ex i R[5] σ → p.Safe (Q (V σ "k"))
  fresh : ∀ {i σ}, Fire ex i R[9] σ → p.Safe (Q (F σ "x"))

namespace Checks
variable {ex : Exe} {p : Policy} {cut : Nat}
theorem preserve (h : Checks ex p cut) {i r σ} (before : i < cut) (fire : Fire ex i r σ)
    (mem : r ∈ R ++ [freshRule]) (ih : ∀ f ∈ r.premises, p.holds ex (f.inst E σ)) :
    ∀ q ∈ r.conclusions ++ r.actions, p.holds ex (q.inst E σ) := by
  intro q hq
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], freshRule] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change q ∈ [R[0].conclusions[0], R[0].conclusions[1], R[0].conclusions[2]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> try exact True.intro
    exact p.shareSafe fire.sorted "ltk"
  · change q ∈ [R[1].conclusions[0], R[1].conclusions[1]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> try exact True.intro
    exact (p.pairSafe _ _).mpr ⟨p.pubSafe fire.sorted "I",(p.pairSafe _ _).mpr ⟨p.pubSafe fire.sorted "R",
      (p.pairSafe _ _).mpr ⟨p.shareSafe fire.sorted "ekI",(p.encSafe _ _).mpr ⟨p.name _,.inr h.zero⟩⟩⟩⟩
  · change q ∈ [R[2].conclusions[0], R[2].conclusions[1], R[2].actions[0]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> try exact True.intro
    all_goals
      have input : p.Safe (Q (tup (P σ "R") (tup (P σ "I") (enc (tup (V σ "Y") (V σ "cookie")) (hash (pow (V σ "pkR") (F σ "ekI"))))))) :=
        ih R[2].premises[1] (.tail _ (.head _))
      simp only [p.pairSafe,p.encSafe] at input
      have key := h.init before fire input.2.2.1.1
    · exact key.2
    · exact (p.pairSafe _ _).mpr ⟨p.pubSafe fire.sorted "I",(p.pairSafe _ _).mpr ⟨p.pubSafe fire.sorted "R",
        (p.pairSafe _ _).mpr ⟨p.shareSafe fire.sorted "ekI",(p.pairSafe _ _).mpr ⟨input.2.2.1.2,
        (p.encSafe _ _).mpr ⟨(p.pairSafe _ _).mpr ⟨p.shareSafe fire.sorted "ltkI",
          (p.encSafe _ _).mpr ⟨p.shareSafe fire.sorted "ekI",.inr (h.share fire)⟩⟩,key.1⟩⟩⟩⟩⟩
  · change q ∈ [R[3].conclusions[0], R[3].conclusions[1]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> try exact True.intro
    exact (p.pairSafe _ _).mpr ⟨p.pubSafe fire.sorted "R",(p.pairSafe _ _).mpr ⟨p.pubSafe fire.sorted "I",
      (p.encSafe _ _).mpr ⟨(p.pairSafe _ _).mpr ⟨p.shareSafe fire.sorted "ekR",(h.reply fire).2⟩,.inr (h.reply fire).1⟩⟩⟩
  · change q ∈ [R[4].conclusions[0], R[4].actions[0]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> try exact True.intro
    have input : p.Safe (Q (tup (P σ "I") (tup (P σ "R") (tup (V σ "X") (tup (F σ "cookie")
        (enc (finalPayload σ) (hash (rawKey σ)))))))) := ih R[4].premises[1] (.tail _ (.head _))
    simp only [p.pairSafe,p.encSafe] at input
    exact h.resp before fire input.2.2.1 input.2.2.2.2.2
  · change q ∈ [R[5].conclusions[0], R[5].actions[0]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> try exact True.intro
    exact h.long before fire
  · change q ∈ [R[6].conclusions[0], R[6].actions[0]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> try exact True.intro
    exact (show Released ex (Q (F σ "tid")) → p.Safe (Q (V σ "k")) from ih R[6].premises[0] (.head _)) ⟨i,(fire.firingAt h.ok).action _ (.head _)⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact ih R[7].premises[0] (.head _)
  · change q ∈ [R[8].conclusions[0], R[8].actions[0]] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> try exact True.intro
    all_goals exact ih R[8].premises[0] (.head _)
  · obtain rfl := List.mem_singleton.mp hq
    exact h.fresh fire
  · obtain rfl := List.mem_singleton.mp hq
    exact p.pubSafe fire.sorted "x"
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[11].premises[0] (.head _)
    have y : p.Safe (Q (V σ "x2")) := ih R[11].premises[1] (.tail _ (.head _))
    exact (p.pairSafe _ _).mpr ⟨x,y⟩
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[12].premises[0] (.head _)
    exact (p.unary x).1
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[13].premises[0] (.head _)
    exact (p.unary x).2.1
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[14].premises[0] (.head _)
    have y : p.Safe (Q (V σ "x2")) := ih R[14].premises[1] (.tail _ (.head _))
    exact (p.binary x y).1
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[15].premises[0] (.head _)
    have y : p.Safe (Q (V σ "x2")) := ih R[15].premises[1] (.tail _ (.head _))
    exact (p.binary x y).2.1
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[16].premises[0] (.head _)
    exact (p.unary x).2.2
  · obtain rfl := List.mem_singleton.mp hq
    exact (show p.Safe (Q (.app "one" [])) from ⟨zeroPublic,rfl⟩)
  · obtain rfl := List.mem_singleton.mp hq
    exact (show p.Safe (Q (.app "DH_neutral" [])) from ⟨zeroPublic,rfl⟩)
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[19].premises[0] (.head _)
    exact p.hashSafe x
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[20].premises[0] (.head _)
    have y : p.Safe (Q (V σ "x2")) := ih R[20].premises[1] (.tail _ (.head _))
    exact (p.encSafe _ _).mpr ⟨x,.inl y.1⟩
  · obtain rfl := List.mem_singleton.mp hq
    have x : p.Safe (Q (V σ "x1")) := ih R[21].premises[0] (.head _)
    have y : p.Safe (Q (V σ "x2")) := ih R[21].premises[1] (.tail _ (.head _))
    exact (p.binary x y).2.2
  · obtain rfl := List.mem_singleton.mp hq
    exact True.intro

theorem earlier (h : Checks ex p cut) {i r σ} (fire : Fire ex i r σ) (bound : i ≤ cut)
    (q : Fact TheoryTerm) (hq : q ∈ r.premises) : p.holds ex (q.inst E σ) := by
  induction i using Nat.strongRecOn generalizing r σ q with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,same⟩ := fire.origin h.ok q hq
    obtain ⟨rr,hr,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    rw [← same]
    exact h.preserve (by omega) made hr (fun f mem => ih j lt made (by omega) f mem)
      _ (List.mem_append_left _ (List.mem_filter.mp hf).1)

end Checks
end
end DJB.Protection
