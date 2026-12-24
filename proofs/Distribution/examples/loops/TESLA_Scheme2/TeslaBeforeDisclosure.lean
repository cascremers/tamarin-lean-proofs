import Distribution.examples.loops.Shared.TeslaChainHistory

namespace TESLA_Scheme2.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- At the time this receiver buffered the packet, the TESLA synchronization
restriction excludes any previous disclosure of its verification key. -/
structure Window (ctx : Context) where
  epoch : Epoch ctx.ex
  key : V
  received : Nat
  finish : Nat
  before : received < finish
  rooted : root key = root epoch.top
  height : level key ≤ level epoch.top
  live : ¬ Before ctx.ex "Expired" [key] received

def Hidden {ctx} (w : Window ctx) (k : V) := root k = root w.key ∧ level k ≤ level w.key

def Safe {ctx} (w : Window ctx) : V → Prop
  | .nonce n => ¬ Hidden w (.nonce n)
  | .link k => ¬ Hidden w (.link k)
  | .pair a b => Safe w a ∧ Safe w b
  | .mac k m => k = w.key → Before ctx.ex "Sent" [.pair m (.mac k m)] w.finish
  | _ => True

theorem rootAtom {ctx} (w : Window ctx) : ∃ n, root w.key = .nonce n := by
  obtain ⟨i,σ,f,h⟩ := w.epoch.allocated
  obtain ⟨n,fresh⟩ := freshIsAtom f "seed"
  exact ⟨n,w.rooted.trans (w.epoch.rooted.trans (h.trans fresh))⟩

theorem excludesHidden {ctx} {w : Window ctx} {a : V} (ok : Safe w a) : ¬ Hidden w a := by
  intro h
  obtain ⟨n,atom⟩ := rootAtom w
  have eq := h.1.trans atom
  cases a <;> first | exact ok h | cases eq

theorem safeChain {ctx} {w : Window ctx} {a seed : V} (r : root a = seed)
    (allocated : Seed ctx.ex seed) (no : ¬ Hidden w a) : Safe w a := by
  obtain ⟨i,σ,f,e⟩ := allocated
  obtain ⟨n,atom⟩ := freshIsAtom f "seed"
  have eq := r.trans (e.trans atom)
  cases a <;> first | exact no | exact True.intro | cases eq

theorem freshSafe {ctx} (w : Window ctx) {i r σ} (f : Fired ctx.ex i r σ) (m : M)
    (fr : ⟨"Fr",false,[Q m]⟩ ∈ (r.inst E σ).premises) (atom : ∃ n, v m = .nonce n)
    (tag : (r.inst E σ).conclusions.head?.map Fact.name ≠ some "Gen") : Safe w (v m) := by
  obtain ⟨n,h⟩ := atom
  rw [h]
  intro hidden
  have same := hidden.1.trans (w.rooted.trans w.epoch.rooted)
  exact otherAllocation ctx.valid _ w.epoch.allocated f m fr tag (h.trans same)

theorem topSafe {ctx} (w : Window ctx) (e : Epoch ctx.ex) (before : e.index < w.received) : Safe w e.top := by
  apply safeChain e.rooted e.allocated
  intro h
  have top := Epoch.sameTop ctx.valid e w.epoch (h.1.trans w.rooted)
  have height := w.height
  rw [← top] at height
  have same := sameKey h.1 (Nat.le_antisymm h.2 height)
  exact w.live ⟨e.index,before,same ▸ e.expired ctx.valid⟩

theorem disclosedSafe {ctx} (w : Window ctx) {i current} (sender : Sender ctx.ex i current)
    (before : i < w.received) (expiry : event ctx.ex "Expired" [current] (tick i)) : Safe w current := by
  obtain ⟨e,_,rooted,_,history⟩ := sender
  apply safeChain (rooted.trans e.rooted) e.allocated
  intro h
  have sameTop := Epoch.sameTop ctx.valid e w.epoch (rooted.symm.trans (h.1.trans w.rooted))
  by_cases same : level current = level w.key
  · have eq := sameKey h.1 same
    exact w.live ⟨i,before,eq ▸ expiry⟩
  · have upper := w.height
    rw [← sameTop] at upper
    have old := history w.key h.1.symm (by have := h.2; omega) upper
    exact w.live (old.later (by omega))

theorem safeLink {ctx} {w : Window ctx} {a : V} (ok : Safe w a) : Safe w (.link a) := by
  intro h
  exact excludesHidden ok ⟨h.1,Nat.le_trans (Nat.le_succ _) h.2⟩

theorem publicMac {ctx} {w : Window ctx} {k : V} (ok : Safe w k) (m : V) : Safe w (.mac k m) := by
  intro e
  exact (excludesHidden ok ⟨congrArg root e,Nat.le_of_eq (congrArg level e)⟩).elim

theorem publicSafe {ctx} (w : Window ctx) {ex i r σ} (f : Fired ex i r σ) (x : String) : Safe w (P σ x) := by
  obtain ⟨n,h⟩ := f.sorted ⟨x,.pub⟩
  unfold P pub
  rw [h]
  exact True.intro

theorem safeProjections {ctx} {w : Window ctx} {a : V} (ok : Safe w a) :
    Safe w (observe "fst" [a]) ∧ Safe w (observe "snd" [a]) := by
  cases a <;> first | exact ok | exact ⟨True.intro,True.intro⟩

theorem safeVerify {ctx} (w : Window ctx) (s m k : V) : Safe w (check s m k) := by
  classical
  unfold check
  split <;> exact True.intro

end TESLA_Scheme2.Auth
