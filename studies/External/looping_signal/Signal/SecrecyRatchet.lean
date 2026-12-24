import External.looping_signal.Signal.SecrecyHistory

namespace SignalSecrecy
open Tamarin.Semantics DHObservation SealedExposure
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev TheyMatch {s} (h : History s) (σ : GS) := cls (P σ "A") = h.a ∧ cls (P σ "B") = h.b
abbrev StampedSend {s} (h : History s) (σ : GS) (name : String) :=
  Stamped h.tags (F σ name) False (cls (F σ name) = cls (F σ "m") ∧ TheyMatch h σ)

private theorem sendStamp {s i r σ} (h : History s) (fire : h.fire i r σ) (name : String)
    (fr : row "Fr" [cls (F σ name)] ∈ (r.inst E σ).premises) (keys : owners (r.inst E σ) = [])
    (msgs : sends (r.inst E σ) = [[cls (F σ "m"),cls (P σ "A"),cls (P σ "B")]]) :
    StampedSend h σ name := by
  have t := h.stamp fire name fr
  simp only [keys,msgs,List.not_mem_nil,false_and,exists_false,List.mem_singleton,
    List.cons.injEq,and_true] at t
  simpa only [TheyMatch,eq_comm (a := h.a),eq_comm (a := h.b)] using t

private theorem packet {s σ} (h : History s) (stamp : StampedSend h σ "m") (ck : Ground)
    (secret : TheyMatch h σ → Secret (view h.tags (cls ck))) :
    Safe (view h.tags (cls (.app "senc" [F σ "m",kdf (pairTerm (literal "mk") ck)]))) ∧
    (cls (P σ "A") = h.a → cls (P σ "B") = h.b → visible (view h.tags (cls (F σ "m"))).2 [] = true) := by
  refine ⟨sealedSafe (stamp.public id) ?_,fun ha hb => stamp.visible ⟨rfl,ha,hb⟩⟩
  by_cases matchPair : TheyMatch h σ
  · exact .inl (deriveSecond _ _ (secret matchPair))
  · exact .inr (stamp.clear fun l => matchPair l.2)

private theorem ephemeralKey {s σ} (h : History s) (stamp : StampedSend h σ "x") :
    (cls (P σ "A") ≠ h.a ∨ cls (P σ "B") ≠ h.b) → Safe (view h.tags (cls (F σ "x"))) := by
  intro diff
  refine ⟨stamp.public id,stamp.clear ?_⟩
  intro matched
  exact diff.elim (fun l => l matched.2.1) (fun r => r matched.2.2)

abbrev taggedKey (tag : String) (key : Ground) := kdf (pairTerm (literal tag) key)
abbrev firstSource (peerKey ownKey x y : Ground) :=
  kdf (pairTerm (powerTerm peerKey ownKey) (pairTerm x y))

private theorem firstMarked {tags peer own} (hp : PublicShare (view tags (cls peer)))
    (ho : Scalar (view tags (cls own))) (x y : Ground) :
    Secret (view tags (cls (firstSource peer own x y))) := deriveFirst _ _ (hp _ ho)

private abbrev sendingRoot (σ : GS) := firstSource (V σ "prepk") (F σ "ltk")
    (powerTerm (V σ "ltpk") (F σ "x")) (powerTerm (V σ "prepk") (F σ "x"))
private abbrev receivingRoot (σ : GS) := firstSource (V σ "ltpk") (F σ "prek")
    (powerTerm (V σ "pc") (F σ "ltk")) (powerTerm (V σ "pc") (F σ "prek"))

theorem senderPreserves {s} (h : History s) : Preserves h (sender s) := by
  intro i σ fire pre
  have xs := sendStamp h fire "x" (by cases s <;> exact .tail _ (.head _)) (by cases s <;> rfl) (by cases s <;> rfl)
  have ms := sendStamp h fire "m" (by cases s <;> exact .tail _ (.tail _ (.head _))) (by cases s <;> rfl) (by cases s <;> rfl)
  have source (e : TheyMatch h σ) : Secret (view h.tags (cls (sendingRoot σ))) := by
    apply firstMarked
    · cases s <;> exact (pre.2.2.2.2.1 (Or.inr e.2)).2
    · cases s <;> exact (pre.2.2.2.1.1 (Or.inl e.1)).1
  have session (a : cls (P σ "A") = h.a) (b : cls (P σ "B") = h.b) :=
    And.intro (deriveSecond (literal "rk") _ (source ⟨a,b⟩)) (deriveSecond (literal "ck") _ (source ⟨a,b⟩))
  obtain ⟨cipher,text⟩ := packet h ms (taggedKey "ck" (sendingRoot σ)) (fun e => (session e.1 e.2).2)
  have wire := safePair xs.share cipher
  cases s
  · exact ⟨session,wire,trivial,trivial,trivial,text,trivial⟩
  · exact ⟨ephemeralKey h xs,session,wire,trivial,trivial,trivial,text,trivial,trivial⟩

theorem receiverPreserves {s} (h : History s) : Preserves h (receiver s) := by
  intro i σ fire pre
  have session (a : cls (P σ "A") = h.a) (b : cls (P σ "B") = h.b) :
      Secret (view h.tags (cls (taggedKey "rk" (receivingRoot σ)))) ∧
      Secret (view h.tags (cls (taggedKey "ck" (receivingRoot σ)))) := by
    have root : Secret (view h.tags (cls (receivingRoot σ))) := by
      apply firstMarked
      · cases s <;> exact (pre.2.2.1 (Or.inr b)).1
      · cases s <;> exact (pre.2.1.1 (Or.inl a)).2
    exact ⟨deriveSecond _ _ root,deriveSecond _ _ root⟩
  cases s
  · exact ⟨session,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · exact ⟨session,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

theorem sendPreserves {s} (h : History s) : Preserves h sendRule := by
  intro i σ fire pre
  have ms := sendStamp h fire "m" (.head _) rfl rfl
  have chain (e : TheyMatch h σ) : Secret (view h.tags (cls (taggedKey "ck" (V σ "ck")))) :=
    deriveSecond _ _ (pre.2.1 e.1 e.2).2
  obtain ⟨cipher,text⟩ := packet h ms _ chain
  exact ⟨fun a b => ⟨(pre.2.1 a b).1,chain ⟨a,b⟩⟩,cipher,text,trivial,trivial,trivial⟩

theorem receivePreserves {s} (h : History s) : Preserves h (receiveRule s) := by
  intro i σ _ pre
  have session (a : cls (P σ "A") = h.a) (b : cls (P σ "B") = h.b) :
      Secret (view h.tags (cls (V σ "rk"))) ∧ Secret (view h.tags (cls (taggedKey "ck" (V σ "ck")))) := by
    cases s <;> exact ⟨(pre.2.1 a b).1,deriveSecond _ _ (pre.2.1 a b).2⟩
  cases s
  · exact ⟨session,trivial,trivial,trivial,trivial⟩
  · exact ⟨session,trivial,trivial,trivial,trivial,trivial⟩

private abbrev nextSource (σ : GS) (tag : String) :=
  kdf (pairTerm (literal tag) (pairTerm (V σ "old_rk") (powerTerm (V σ "pc") (F σ "x"))))

private theorem rotate {tags σ} (key : Secret (view tags (cls (V σ "old_rk")))) :
    Secret (view tags (cls (nextSource σ "rk"))) ∧ Secret (view tags (cls (nextSource σ "ck"))) :=
  ⟨deriveMiddle _ _ _ key,deriveMiddle _ _ _ key⟩

theorem outerSenderPreserves {s} (h : History s) : Preserves h (outerSend s) := by
  intro i σ fire pre
  have xs := sendStamp h fire "x" (by cases s <;> exact .head _) (by cases s <;> rfl) (by cases s <;> rfl)
  have ms := sendStamp h fire "m" (by cases s <;> exact .tail _ (.head _)) (by cases s <;> rfl) (by cases s <;> rfl)
  have session (a : cls (P σ "A") = h.a) (b : cls (P σ "B") = h.b) :
      Secret (view h.tags (cls (nextSource σ "rk"))) ∧ Secret (view h.tags (cls (nextSource σ "ck"))) := by
    cases s <;> exact rotate (pre.2.2.1 a b).1
  obtain ⟨cipher,text⟩ := packet h ms _ (fun e => (session e.1 e.2).2)
  have wire := safePair xs.share cipher
  cases s
  · exact ⟨session,wire,trivial,trivial,text,trivial⟩
  · exact ⟨ephemeralKey h xs,session,wire,trivial,trivial,text,trivial,trivial⟩

theorem outerReceiverPreserves {s} (h : History s) : Preserves h (outerReceive s) := by
  intro i σ _ pre
  have session (a : cls (P σ "A") = h.a) (b : cls (P σ "B") = h.b) :
      Secret (view h.tags (cls (nextSource σ "rk"))) ∧ Secret (view h.tags (cls (nextSource σ "ck"))) := by
    cases s <;> exact rotate (pre.2.1 a b).1
  cases s
  · exact ⟨session,trivial,trivial,trivial,trivial,trivial⟩
  · exact ⟨session,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩

end SignalSecrecy
