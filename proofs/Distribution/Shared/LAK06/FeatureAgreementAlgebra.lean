import Distribution.examples.csf18_xor.LAK06.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace LAK06.TagAgreement
#tamarin_proof_traces
#tamarin_disjointness

abbrev sum (a b : Bytes) := mkXor [a,b]
abbrev digest (k r v : Bytes) := node "h" [sum (sum r v) k]
abbrev replyBody (k r v : Bytes) := sum (sum (digest k r v) k) r
abbrev bit (x b : Bytes) := (xorArgs b).count x % 2

def Born (x : Bytes) := isFresh x = true

private theorem atomView {x : Bytes} (f : Born x) : x.view? AppF = none :=
  view_none_of_fresh bytes_disjoint f

theorem freshGood {x : Bytes} (f : Born x) : XGood x := .atom _ (atomView f)
theorem xorGood {a b : Bytes} (ha : XGood a) (hb : XGood b) : XGood (sum a b) := by
  apply mkXor_good
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl) <;> assumption

theorem digestGood {k r v : Bytes} (hk : XGood k) (hr : XGood r) (hv : XGood v) : XGood (digest k r v) := by
  apply XGood.app _ _ (by decide) (by decide)
  simpa only [List.mem_singleton,forall_eq] using xorGood (xorGood hr hv) hk

theorem hash_ne_fresh {a b : Bytes} (hb : Born b) : node "h" [a] ≠ b := by
  intro eq
  have hv := atomView hb
  rw [←eq] at hv
  simp [node,BytesView.view?_pack] at hv

private theorem freshBit {a : Bytes} (f : Born a) (x : Bytes) :
    bit x a = if a = x then 1 else 0 := by
  unfold bit
  rw [count_atom (atomView f)]
  split <;> rfl

private theorem digestBit (k r v x : Bytes) :
    bit x (digest k r v) = if digest k r v = x then 1 else 0 := by
  unfold bit
  rw [count_xatom (show XAtom (digest k r v) from xorArgs_node (by decide) (by decide))]
  split <;> rfl

private theorem xorBit {a b : Bytes} (ga : XGood a) (gb : XGood b) (x : Bytes) :
    bit x (sum a b) = (bit x a + bit x b) % 2 := by
  unfold bit
  rw [count_xor2 ga gb]
  omega

/-- Only XOR components and hash arguments matter for the two LAK06 messages. -/
inductive Inside (x : Bytes) : Bytes → Prop
  | self : Inside x x
  | component {a b} : a ∈ xorArgs b → Inside x a → Inside x b
  | hashed {a} : Inside x a → Inside x (node "h" [a])

def Older (x : Bytes) (n : Nat) := ∀ t, Inside (freshAt t) x → t < n

private theorem member {a x : Bytes} (h : bit x a = 1) : x ∈ xorArgs a :=
  List.count_pos_iff.mp (by unfold bit at h; omega)

private theorem absent {a x : Bytes} (h : x ∉ xorArgs a) : bit x a = 0 := by
  simp [bit,List.count_eq_zero.mpr h]

structure Session (k r : Bytes) (n : Nat) : Prop where
  key : Born k
  challenge : XGood r
  keyBefore : Older k n
  inputBefore : Older r n

private theorem nonceFresh (n : Nat) : Born (freshAt n) := by
  simp [Born,isFresh,freshAt,BytesView.view?_pack]

private theorem absentBefore {a : Bytes} {n t : Nat} (h : Older a n) (le : n ≤ t) :
    bit (freshAt t) a = 0 :=
  absent (fun mem => (Nat.not_lt_of_ge le) (h t (.component mem .self)))

private theorem keyNeNonce {k r : Bytes} {n : Nat} (s : Session k r n) : k ≠ freshAt n := by
  intro eq
  have := s.keyBefore n (eq ▸ Inside.self)
  omega

private theorem inDigest {k r : Bytes} {n : Nat} (s : Session k r n) :
    Inside (freshAt n) (digest k r (freshAt n)) := by
  apply Inside.hashed
  apply Inside.component _ Inside.self
  apply member
  rw [xorBit (xorGood s.challenge (freshGood (nonceFresh n))) (freshGood s.key),
    xorBit s.challenge (freshGood (nonceFresh n)),absentBefore s.inputBefore (Nat.le_refl _),
    freshBit (nonceFresh n),freshBit s.key]
  simp [keyNeNonce s]

private theorem digestAbsent {k r : Bytes} {n : Nat} (s : Session k r n) :
    bit (digest k r (freshAt n)) r = 0 := by
  apply absent
  intro mem
  exact Nat.lt_irrefl n (s.inputBefore n (.component mem (inDigest s)))

private theorem replyDigest {k r : Bytes} {n : Nat} (s : Session k r n) :
    bit (digest k r (freshAt n)) (replyBody k r (freshAt n)) = 1 := by
  let g := digestGood (freshGood s.key) s.challenge (freshGood (nonceFresh n))
  rw [xorBit (xorGood g (freshGood s.key)) s.challenge, xorBit g (freshGood s.key),
    digestBit,freshBit s.key,digestAbsent s]
  simp [(hash_ne_fresh s.key).symm]

/-- A tag's challenge precedes its fresh nonce. Reflection of a tag message
would put each tag's nonce inside the other tag's earlier challenge. -/
theorem differentTag {k r k' r' : Bytes} {n m : Nat} (s : Session k r n) (t : Session k' r' m) :
    replyBody k r (freshAt n) ≠ sum (sum r' (freshAt m)) k' := by
  intro eq
  let d := digest k r (freshAt n)
  have bd := replyDigest s
  rw [eq,xorBit (xorGood t.challenge (freshGood (nonceFresh m))) (freshGood t.key),
    xorBit t.challenge (freshGood (nonceFresh m)), freshBit t.key,freshBit (nonceFresh m)] at bd
  simp [(hash_ne_fresh t.key).symm,(hash_ne_fresh (nonceFresh m)).symm] at bd
  have present : d ∈ xorArgs r' := List.count_pos_iff.mp (by change 0 < (xorArgs r').count (digest k r (freshAt n)); omega)
  have earlier := t.inputBefore n (.component present (inDigest s))
  have bn := congrArg (bit (freshAt m)) eq
  have kdiff : k ≠ freshAt m := by
    intro same
    have := s.keyBefore m (same ▸ Inside.self)
    omega
  have g := digestGood (freshGood s.key) s.challenge (freshGood (nonceFresh n))
  rw [xorBit (xorGood g (freshGood s.key)) s.challenge,xorBit g (freshGood s.key),
    digestBit,freshBit s.key,absentBefore s.inputBefore (Nat.le_of_lt earlier),
    xorBit (xorGood t.challenge (freshGood (nonceFresh m))) (freshGood t.key),
    xorBit t.challenge (freshGood (nonceFresh m)),freshBit t.key,freshBit (nonceFresh m),
    absentBefore t.inputBefore (Nat.le_refl _)] at bn
  simp [hash_ne_fresh (nonceFresh m),kdiff,keyNeNonce t] at bn

/-- Agreement follows by projecting the inner hash and then cancelling equal XOR
components. A secret tag key cannot be a public challenge component. -/
theorem matchReader {k r k' r' v' : Bytes} {n : Nat} (s : Session k r n)
    (key' : Born k') (nonce' : Born r') (value' : XGood v')
    (hidden : k ∉ xorArgs r) (diff : k ≠ r')
    (eq : replyBody k r (freshAt n) = replyBody k' r' v') :
    k = k' ∧ r = r' ∧ freshAt n = v' := by
  let d := digest k r (freshAt n)
  let d' := digest k' r' v'
  have kg := freshGood s.key
  have ng := freshGood (nonceFresh n)
  have rg := freshGood nonce'
  have kg' := freshGood key'
  have g := digestGood kg s.challenge ng
  have g' := digestGood kg' rg value'
  have bd := replyDigest s
  rw [eq, xorBit (xorGood g' kg') rg, xorBit g' kg', digestBit, freshBit key', freshBit nonce'] at bd
  have same : d = d' := by
    apply Classical.byContradiction
    intro ne
    simp [d,d',(hash_ne_fresh key').symm,(hash_ne_fresh nonce').symm,Ne.symm ne] at bd
  have dsame : digest k r (freshAt n) = digest k' r' v' := same
  have kk : k = k' := by
    apply Classical.byContradiction
    intro ne
    have e := congrArg (bit k) eq
    rw [xorBit (xorGood g kg) s.challenge, xorBit g kg, digestBit, freshBit s.key, absent hidden,
      xorBit (xorGood g' kg') rg, xorBit g' kg', digestBit, freshBit key',freshBit nonce'] at e
    simp [hash_ne_fresh s.key,Ne.symm ne,Ne.symm diff] at e
  subst k'
  have rr : r = r' := by
    apply s.challenge.eq_of_parity rg
    intro x
    have e := congrArg (bit x) eq
    rw [xorBit (xorGood g kg) s.challenge,xorBit (xorGood g' kg) rg,dsame] at e
    change bit x r = bit x r'
    unfold bit at *
    omega
  subst r'
  have parts : sum (sum r (freshAt n)) k = sum (sum r v') k := by
    simpa only [digest,node_eq_node,List.cons.injEq,and_true,true_and] using dsame
  refine ⟨rfl,rfl,ng.eq_of_parity value' ?_⟩
  intro x
  have e := congrArg (bit x) parts
  rw [xorBit (xorGood s.challenge ng) kg,xorBit (xorGood s.challenge value') kg,
    xorBit s.challenge ng,xorBit s.challenge value'] at e
  change bit x (freshAt n) = bit x v'
  unfold bit at *
  omega

theorem privateBody {k r : Bytes} {n : Nat} (s : Session k r n) (hidden : k ∉ xorArgs r) :
    bit k (replyBody k r (freshAt n)) = 1 := by
  have kg := freshGood s.key
  have dg := digestGood kg s.challenge (freshGood (nonceFresh n))
  rw [xorBit (xorGood dg kg) s.challenge,xorBit dg kg,digestBit,freshBit s.key,absent hidden]
  simp [hash_ne_fresh s.key]

end LAK06.TagAgreement
