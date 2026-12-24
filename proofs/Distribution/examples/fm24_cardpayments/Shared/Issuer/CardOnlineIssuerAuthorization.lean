import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardOnlineIssuerTerms

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.IssuerSafety
open Tamarin.Semantics
noncomputable section

abbrev tuple (a b : M) : M := .app "pair" [a,b]
abbrev txn (p a c x n m d i : M) := tuple p (tuple a (tuple c (tuple x (tuple n (tuple m (tuple d i))))))
abbrev code (mk atc x aip iad : M) : M := .app "MAC" [.app "f" [mk,atc],tuple x (tuple aip (tuple atc iad))]

abbrev copyAip (σ : GS) (s : String) := tuple (V σ s) (lit "CopyIAD")
abbrev copyIad (σ : GS) := tuple (V σ "IAD") (V σ "IAD_MAC")
abbrev tx (σ : GS) (aip ac iad : M) := txn (F σ "PAN") aip (V σ "CVM") (V σ "X") (V σ "ATC") ac iad (V σ "AID")
abbrev correct (σ : GS) (aip iad : M) := code (F σ "MK") (V σ "ATC") (V σ "X") aip iad

theorem txnClass (p a c x n m d i : M) :
    cls (txn p a c x n m d i) = transaction (cls p) (cls a) (cls c) (cls x) (cls n) (cls m) (cls d) (cls i) := by
  simp only [txn,tuple,binClass,transaction,pair]
theorem codeClass (mk atc x aip iad : M) :
    cls (code mk atc x aip iad) = mac (cls mk) (cls atc) (cls x) (cls aip) (cls iad) := by
  simp only [code,tuple,binClass,mac,pair]

theorem copyApproved {ex : Exe} {p m} (binding : Binding ex p m) (a c x n d h i : C) :
    Approved ex (transaction p (pair a copyTag) c x n (mac m n x (pair a copyTag) h) (pair d h) i) := by
  refine ⟨m,?_,?_⟩
  · simpa only [transaction,firstPair] using binding
  · rw [expectedCopy]
    simp only [txAc,transaction,restPair,firstPair]

theorem plainApproved {ex : Exe} {p m} (binding : Binding ex p m) (a c x n d i : C) (plain : rest a ≠ copyTag) :
    Approved ex (transaction p a c x n (mac m n x a noIad) d i) := by
  refine ⟨m,?_,?_⟩
  · simpa only [transaction,firstPair] using binding
  · rw [expectedPlain _ _ _ _ _ _ _ _ _ plain]
    simp only [txAc,transaction,restPair,firstPair]

theorem copyRejected {ex : Exe} (valid : Valid ex) {p m} (binding : Binding ex p m)
    (a c x n ac d h i : C) (bad : mac m n x (pair a copyTag) h ≠ ac) :
    ¬ Approved ex (transaction p (pair a copyTag) c x n ac (pair d h) i) := by
  rintro ⟨m',hb,correct⟩
  simp only [transaction,firstPair] at hb
  obtain rfl := bindingUnique valid binding hb
  rw [expectedCopy] at correct
  exact bad (by simpa only [txAc,transaction,restPair,firstPair] using correct.symm)

theorem plainRejected {ex : Exe} (valid : Valid ex) {p m} (binding : Binding ex p m)
    (a c x n ac d i : C) (plain : rest a ≠ copyTag) (bad : mac m n x a noIad ≠ ac) :
    ¬ Approved ex (transaction p a c x n ac d i) := by
  rintro ⟨m',hb,correct⟩
  simp only [transaction,firstPair] at hb
  obtain rfl := bindingUnique valid binding hb
  rw [expectedPlain _ _ _ _ _ _ _ _ _ plain] at correct
  exact bad (by simpa only [txAc,transaction,restPair,firstPair] using correct.symm)

/-- Both ends of the authenticated issuer channel retain the transaction
bound to its freshly allocated identifier. -/
def Channel (ex : Exe) (id tx : C) := ∃ (i : Nat) (hi : i < ex.seq.length),
  ⟨"Fr",false,[id]⟩ ∈ ex.seq[i].1.premises ∧ (ex.seq[i].1.conclusions[0]? >>= (·.args[8]?)) = some tx

theorem sameChannel {ex : Exe} (valid : Valid ex) {ch x y : C} (a : Channel ex ch x) (b : Channel ex ch y) : x = y := by
  obtain ⟨i,hi,ai,xi⟩ := a
  obtain ⟨j,hj,bj,yj⟩ := b
  obtain rfl := freshUnique valid ch hi hj ai bj
  exact Option.some.inj (xi.symm.trans yj)

def Packet (ex : Exe) (header payload : C) :=
  (∃ i t pin, header = pair i one ∧ payload = pair t pin ∧ Channel ex i t) ∨
  (∃ i t, header = pair i two ∧ Channel ex i t ∧ Approved ex t)

theorem request {ex : Exe} {i t pin : C} (ok : Packet ex (pair i one) (pair t pin)) : Channel ex i t := by
  rcases ok with ⟨_,_,_,head,data,binding⟩ | ⟨_,_,head,_⟩
  · exact (pairEq head).1 ▸ (pairEq data).1 ▸ binding
  · exact (oneNeTwo (pairEq head).2).elim

theorem response {ex : Exe} (valid : Valid ex) {i t m : C} (ch : Channel ex i t) (ok : Packet ex (pair i two) m) :
    Approved ex t := by
  rcases ok with ⟨_,_,_,head,_⟩ | ⟨_,_,head,origin,approved⟩
  · exact (oneNeTwo (pairEq head).2.symm).elim
  · obtain rfl := (pairEq head).1
    exact (sameChannel valid origin ch) ▸ approved

end
end C8_LocalAuth_CopyIAD_NoCVM_Low.IssuerSafety
