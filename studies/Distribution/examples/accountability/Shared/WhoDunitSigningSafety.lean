import Distribution.examples.accountability.Shared.WhoDunitStateHistory

namespace WhoDunit.Blame
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Investigation (ctx : Context) where
  sid : V
  sender : V
  auditor : V
  session : Session ctx.ex sid sender auditor
  honest : ¬ Corrupted ctx.ex sender

/-- Under the blamed sender's key, a signature for the judge's session can
authenticate only the one value read by that session's sender role. -/
def Safe {ctx} (w : Investigation ctx) : V → Prop
  | .privateKey p => p ≠ w.sender
  | .pair a b => Safe w a ∧ Safe w b
  | .signed m k => Safe w m ∧ ∀ value, k = .privateKey w.sender → m = .pair w.sid value → Choice ctx.ex w.sid value
  | _ => True

theorem senderSigns {ctx} (w : Investigation ctx) {sid value signer} (a : Safe w sid) (b : Safe w value)
    (chosen : Choice ctx.ex sid value) : Safe w (.signed (.pair sid value) (.privateKey signer)) := by
  refine ⟨⟨a,b⟩,?_⟩
  rintro v _ eq
  obtain ⟨rfl,rfl⟩ := V.pair.inj eq
  exact chosen

theorem auditorSigns {ctx} (w : Investigation ctx) {sid value x y} (a : Safe w sid) (b : Safe w value)
    (session : Session ctx.ex sid x y) : Safe w (.signed (.pair sid value) (.privateKey y)) := by
  refine ⟨⟨a,b⟩,?_⟩
  rintro v sig eq
  obtain ⟨rfl,rfl⟩ := V.pair.inj eq
  have names := selectedNames ctx.valid session.1 w.session.1
  exact (session.2 (names.1.trans (V.privateKey.inj sig).symm)).elim

theorem publicSignature {ctx} {w : Investigation ctx} {m k} (a : Safe w m) (b : Safe w k) : Safe w (.signed m k) := by
  refine ⟨a,?_⟩
  rintro _ rfl _
  exact (b rfl).elim

theorem leftSafe {ctx} {w : Investigation ctx} {a} (h : Safe w a) : Safe w (observe "fst" [a]) := by
  cases a <;> first | exact h.1 | exact True.intro

theorem rightSafe {ctx} {w : Investigation ctx} {a} (h : Safe w a) : Safe w (observe "snd" [a]) := by
  cases a <;> first | exact h.2 | exact True.intro

theorem extractSafe {ctx} {w : Investigation ctx} {a} (h : Safe w a) : Safe w (observe "extract" [a]) := by
  cases a <;> try exact True.intro
  case signed m k => cases k <;> first | exact h.1 | exact True.intro

theorem checkSafe {ctx} (w : Investigation ctx) (s m k : V) : Safe w (check s m k) := by
  classical
  unfold check
  split <;> exact True.intro

abbrev Good {ctx} (w : Investigation ctx) (f : GFact FV PV E) := ∀ z ∈ f.args, Safe w (view z)

private def pairParts (recur : TheoryTerm → List TheoryTerm) : TheoryTerm → List TheoryTerm
  | .app "pair" [a,b] => recur a ++ recur b
  | _ => []

/-- Pair projections available from a premise, including the premise itself. -/
def parts : Nat → TheoryTerm → List TheoryTerm
  | 0,t => [t]
  | n+1,t => t :: pairParts (parts n) t

private theorem partSafe {ctx} {w : Investigation ctx} (σ : GS) (n : Nat) (t : TheoryTerm)
    (h : Safe w (v (t.inst σ))) : ∀ s ∈ parts n t, Safe w (v (s.inst σ)) := by
  induction n generalizing t with
  | zero => intro s mem; obtain rfl := List.mem_singleton.mp mem; exact h
  | succ n ih =>
    intro s mem
    rw [parts,List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact h
    · unfold pairParts at mem
      split at mem
      · rename_i a b
        rcases List.mem_append.mp mem with left | right
        · exact ih a h.1 _ left
        · exact ih b h.2 _ right
      · exact (List.not_mem_nil mem).elim

def available (r : Tamarin.Semantics.Rule) := r.premises.flatMap fun p => p.args.flatMap (parts 6)

theorem availableSafe {ctx} {w : Investigation ctx} {r : Tamarin.Semantics.Rule} {σ : GS}
    (pre : ∀ p ∈ r.premises, Good w (p.inst E σ)) (t : TheoryTerm) (mem : t ∈ available r) :
    Safe w (v (t.inst σ)) := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,hx,ht⟩ := List.mem_flatMap.mp h
  exact partSafe σ 6 x (pre p hp _ (List.mem_map_of_mem hx)) t ht

private def constructible (recur : TheoryTerm → Bool) : TheoryTerm → Bool
  | .fresh impossible => nomatch impossible
  | .pub _ => true
  | .var v => v.sort == .pub || v.sort == .fresh
  | .app "pair" [a,b] | .app "sig" [a,b] => recur a && recur b
  | .app "fst" [a] | .app "snd" [a] | .app "extract" [a] => recur a
  | .app "pk" [_] | .app "verify_u" [_,_,_] | .app "true" [] => true
  | _ => false

/-- Public constructions and projections preserve the signature invariant. The
protocol rules supply the few additional terms made with a private signing key. -/
def derivable (src : List TheoryTerm) : Nat → TheoryTerm → Bool
  | 0,t => src.contains t
  | n+1,t => src.contains t || constructible (derivable src n) t

theorem deriveSafe {ctx} (w : Investigation ctx) (src : List TheoryTerm) (σ : GS) (sorted : σ.RespectsSorts deep.sig)
    (base : ∀ t ∈ src, Safe w (v (t.inst σ))) (n : Nat) (t : TheoryTerm) (h : derivable src n t = true) :
    Safe w (v (t.inst σ)) := by
  induction n generalizing t with
  | zero => exact base t (List.contains_iff_mem.mp h)
  | succ n ih =>
    rw [derivable,Bool.or_eq_true] at h
    rcases h with mem | h
    · exact base t (List.contains_iff_mem.mp mem)
    · unfold constructible at h
      split at h
      all_goals first | contradiction | exact True.intro | skip
      · rename_i var
        rcases var with ⟨nm,sort⟩
        rcases Bool.or_eq_true_iff.mp h with pub | fresh
        · have e : sort = .pub := beq_iff_eq.mp pub
          subst sort
          obtain ⟨name,eq⟩ := sorted ⟨nm,.pub⟩
          change Safe w (v (σ ⟨nm,.pub⟩)); rw [eq]; exact True.intro
        · have e : sort = .fresh := beq_iff_eq.mp fresh
          subst sort
          obtain ⟨name,eq⟩ := sorted ⟨nm,.fresh⟩
          change Safe w (v (σ ⟨nm,.fresh⟩)); rw [eq]; exact True.intro
      · exact ⟨ih _ (Bool.and_eq_true_iff.mp h).1,ih _ (Bool.and_eq_true_iff.mp h).2⟩
      · exact publicSignature (ih _ (Bool.and_eq_true_iff.mp h).1) (ih _ (Bool.and_eq_true_iff.mp h).2)
      · exact leftSafe (ih _ h)
      · exact rightSafe (ih _ h)
      · exact extractSafe (ih _ h)
      · exact checkSafe w _ _ _

end WhoDunit.Blame
