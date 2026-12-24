import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

/-- Recover both registered voters and their votes from the auditor's verification.
Each eligibility formula chooses an ordering of the votes, ballots and public keys. -/
macro "prove_functional_eligibility " rs:ident ok:ident inv:ident inj:ident comm:ident : tactic =>
  `(tactic| (
    intro tr h _ _ A a votes spkDSG sk xa ra xb rb ⟨⟨hspk, hv⟩, hver⟩
    obtain ⟨trP, traceEq, hinv⟩ := reachable_invariantF $rs $ok tr h
    subst tr
    obtain ⟨ri, hri, -, hel⟩ := $inv hinv hver
    obtain ⟨hV, ka, kb, Ha, Hb, hne, hva, hvb, hnka, hnkb, ⟨s1, hs1⟩, ⟨s2, hs2⟩, hU, ⟨jt, hjt⟩, ⟨jp, hjp⟩⟩ :=
      hel _ _ _ _ _ _ rfl
    obtain ⟨ri1, hri1, hm1⟩ := hv
    obtain ⟨ri2, hri2, hm2⟩ := hspk
    have firstEq := eventLoggedAt_unique hri hri1
    cases firstEq
    have secondEq := eventLoggedAt_unique hri hri2
    cases secondEq
    have hvotes := hV _ hm1
    have hspk' := hU _ hm2
    obtain ⟨u1, r1, q1, D1, j1, he1, hn1, hj1⟩ := hva
    obtain ⟨u2, r2, q2, D2, j2, he2, hn2, hj2⟩ := hvb
    have hu1 := ($inj he1).1
    have hu2 := ($inj he2).1
    subst hvotes hspk'
    rw [Trace.erase_prefix] at hjt hjp hs1 hs2 hj1 hj2
    refine ⟨jt, jp, pub "BB", u1, hn1, u2, hn2, Ha, Hb, D1, D2, _, hnka, _, hnkb,
      j1, j2, s1, s2, ?_⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨(actionAt_prefix hjt).2, (actionAt_prefix hjp).2⟩, ?_⟩, (actionAt_prefix hj1).2⟩,
      (actionAt_prefix hj2).2⟩, hne⟩, rfl⟩, (actionAt_prefix hs1).2⟩, (actionAt_prefix hs2).2⟩
    rw [← hu1, ← hu2]
    all_goals first | rfl | exact $comm _ _
  ))
