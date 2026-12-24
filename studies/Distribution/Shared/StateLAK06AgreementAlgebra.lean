import Distribution.examples.jcs19_xor.LAK06_state.Theory
import Distribution.Shared.StateLAK06Commands
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace LAK06_state.TagAgreement
#tamarin_proof_traces
#tamarin_disjointness
run_cmd StateLAK06Commands.reuse .algebra "abbrev sum " "structure Session"

def Hashed (k : Bytes) := ∃ x, k = node "h" [x]

theorem hashAtom {k : Bytes} (hk : Hashed k) : XAtom k := by
  obtain ⟨x,rfl⟩ := hk
  exact xorArgs_node (by decide) (by decide)

theorem hashedBit {k : Bytes} (hk : Hashed k) (v : Bytes) :
    bit v k = if k = v then 1 else 0 := by
  unfold bit
  rw [count_xatom (hashAtom hk)]
  split <;> rfl

theorem hashNotFresh {k x : Bytes} (hk : Hashed k) (fx : Born x) : k ≠ x := by
  obtain ⟨_,rfl⟩ := hk
  exact hash_ne_fresh fx

structure Session (k r : Bytes) (n : Nat) : Prop where
  key : Hashed k
  keyGood : XGood k
  challenge : XGood r
  keyBefore : Older k n
  inputBefore : Older r n

run_cmd StateLAK06Commands.reuse .algebra "private theorem nonceFresh" "private theorem keyNeNonce"

private theorem nonceBit {k r : Bytes} {n : Nat} (s : Session k r n) :
    bit (freshAt n) (sum (sum r (freshAt n)) k) = 1 := by
  have g := freshGood (nonceFresh n)
  rw [xorBit (xorGood s.challenge g) s.keyGood,xorBit s.challenge g,
    absentBefore s.inputBefore (Nat.le_refl _),freshBit (nonceFresh n),hashedBit s.key]
  simp [hashNotFresh s.key (nonceFresh n)]

private theorem inDigest {k r : Bytes} {n : Nat} (s : Session k r n) :
    Inside (freshAt n) (digest k r (freshAt n)) :=
  .hashed (.component (member (nonceBit s)) .self)

private theorem keyNeDigest {k r : Bytes} {n : Nat} (s : Session k r n) : k ≠ digest k r (freshAt n) := by
  intro eq
  exact Nat.lt_irrefl n (s.keyBefore n (eq.symm ▸ inDigest s))

run_cmd StateLAK06Commands.reuse .algebra "private theorem digestAbsent" "private theorem replyDigest"

private theorem replyDigest {k r : Bytes} {n : Nat} (s : Session k r n) :
    bit (digest k r (freshAt n)) (replyBody k r (freshAt n)) = 1 := by
  let g := digestGood s.keyGood s.challenge (freshGood (nonceFresh n))
  rw [xorBit (xorGood g s.keyGood) s.challenge,xorBit g s.keyGood,digestBit,hashedBit s.key,digestAbsent s]
  simp [keyNeDigest s]

theorem differentTag {k r k' r' : Bytes} {n m : Nat} (s : Session k r n) (t : Session k' r' m) :
    replyBody k r (freshAt n) ≠ sum (sum r' (freshAt m)) k' := by
  intro eq
  let d := digest k r (freshAt n)
  have bd := replyDigest s
  rw [eq,xorBit (xorGood t.challenge (freshGood (nonceFresh m))) t.keyGood,
    xorBit t.challenge (freshGood (nonceFresh m)),hashedBit t.key,freshBit (nonceFresh m)] at bd
  have earlier : n < m := by
    by_cases keyEq : k' = d
    · exact t.keyBefore n (keyEq.symm ▸ inDigest s)
    · simp [show k' ≠ digest k r (freshAt n) from keyEq,(hash_ne_fresh (nonceFresh m)).symm] at bd
      exact t.inputBefore n (.component (member bd) (inDigest s))
  have bn := congrArg (bit (freshAt m)) eq
  have g := digestGood s.keyGood s.challenge (freshGood (nonceFresh n))
  rw [xorBit (xorGood g s.keyGood) s.challenge,xorBit g s.keyGood,digestBit,hashedBit s.key,
    absentBefore s.inputBefore (Nat.le_of_lt earlier),
    xorBit (xorGood t.challenge (freshGood (nonceFresh m))) t.keyGood,
    xorBit t.challenge (freshGood (nonceFresh m)),hashedBit t.key,freshBit (nonceFresh m),
    absentBefore t.inputBefore (Nat.le_refl _)] at bn
  simp [hash_ne_fresh (nonceFresh m),hashNotFresh s.key (nonceFresh m),hashNotFresh t.key (nonceFresh m)] at bn

theorem matchReader {k r k' r' v' : Bytes} {n : Nat} (s : Session k r n)
    (key' : Hashed k') (kg' : XGood k') (nonce' : Born r') (value' : XGood v')
    (hidden : k ∉ xorArgs r) (diff : k' ≠ digest k r (freshAt n))
    (eq : replyBody k r (freshAt n) = replyBody k' r' v') :
    k = k' ∧ r = r' ∧ freshAt n = v' := by
  have ng := freshGood (nonceFresh n)
  have rg := freshGood nonce'
  have g := digestGood s.keyGood s.challenge ng
  have g' := digestGood kg' rg value'
  have bd := replyDigest s
  rw [eq,xorBit (xorGood g' kg') rg,xorBit g' kg',digestBit,hashedBit key',freshBit nonce'] at bd
  have same : digest k r (freshAt n) = digest k' r' v' := by
    apply Classical.byContradiction
    intro ne
    simp [diff,(hash_ne_fresh nonce').symm,Ne.symm ne] at bd
  have kk : k = k' := by
    apply Classical.byContradiction
    intro ne
    have e := congrArg (bit k) eq
    rw [xorBit (xorGood g s.keyGood) s.challenge,xorBit g s.keyGood,hashedBit s.key,absent hidden,
      xorBit (xorGood g' kg') rg,xorBit g' kg',same,hashedBit key',freshBit nonce'] at e
    simp [Ne.symm ne,(hashNotFresh s.key nonce').symm] at e
    unfold bit at *
    omega
  subst k'
  have rr : r = r' := by
    apply s.challenge.eq_of_parity rg
    intro x
    have e := congrArg (bit x) eq
    rw [xorBit (xorGood g s.keyGood) s.challenge,xorBit (xorGood g' kg') rg,same] at e
    change bit x r = bit x r'
    unfold bit at *
    omega
  subst r'
  have parts : sum (sum r (freshAt n)) k = sum (sum r v') k := by
    simpa only [digest,node_eq_node,List.cons.injEq,and_true,true_and] using same
  refine ⟨rfl,rfl,ng.eq_of_parity value' ?_⟩
  intro x
  have e := congrArg (bit x) parts
  rw [xorBit (xorGood s.challenge ng) s.keyGood,xorBit (xorGood s.challenge value') s.keyGood,
    xorBit s.challenge ng,xorBit s.challenge value'] at e
  change bit x (freshAt n) = bit x v'
  unfold bit at *
  omega

theorem privateBody {k r : Bytes} {n : Nat} (s : Session k r n) (hidden : k ∉ xorArgs r) :
    bit k (replyBody k r (freshAt n)) = 1 := by
  have dg := digestGood s.keyGood s.challenge (freshGood (nonceFresh n))
  rw [xorBit (xorGood dg s.keyGood) s.challenge,xorBit dg s.keyGood,digestBit,hashedBit s.key,absent hidden]
  simp [(keyNeDigest s).symm]

private theorem twoAtoms {x a b : Bytes} (p : bit a x = 1) (q : bit b x = 1) (ne : a ≠ b) : ¬ XAtom x := by
  intro single
  have l := member p
  have r := member q
  rw [single,List.mem_singleton] at l r
  exact ne (l.trans r.symm)

theorem tagBodySum {k r : Bytes} {n : Nat} (s : Session k r n) (hidden : k ∉ xorArgs r) :
    ¬ XAtom (sum (sum r (freshAt n)) k) := by
  apply twoAtoms (nonceBit s) (b := k) _ (hashNotFresh s.key (nonceFresh n)).symm
  have ng := freshGood (nonceFresh n)
  rw [xorBit (xorGood s.challenge ng) s.keyGood,xorBit s.challenge ng,hashedBit s.key,freshBit (nonceFresh n),absent hidden]
  simp [(hashNotFresh s.key (nonceFresh n)).symm]

theorem readerBodySum {k r v : Bytes} (key : Hashed k) (kg : XGood k) (fr : Born r) (vg : XGood v)
    (ne : digest k r v ≠ k) : ¬ XAtom (replyBody k r v) := by
  have rg := freshGood fr
  have dg := digestGood kg rg vg
  apply twoAtoms (a := digest k r v) (b := k) _ _ ne
  all_goals rw [xorBit (xorGood dg kg) rg,xorBit dg kg,digestBit,hashedBit key,freshBit fr]
  all_goals simp [ne,Ne.symm ne,(hash_ne_fresh fr).symm,(hashNotFresh key fr).symm]

end LAK06_state.TagAgreement
