import Distribution.examples.jcs18.trace_existence.Theory
import Distribution.examples.jcs18.trace_existence.Dnp3MixedAsdu

open DY Tamarin
open Tamarin.Notation

namespace DNP3AsymmTraceExists

theorem asdu_agreement_implies_mode_agreement_proof : asdu_agreement_implies_mode_agreement := by
  intro tr h _ hres ⟨⟨noAK,noOP⟩,_⟩ linkid ar mode dir linkid2 mode2 dir2 i j ⟨⟨⟨hcond, hA⟩, hS⟩, hji⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, cdsk, mdsk, uk, meth, keys, hmem, k, ⟨jk, hjk⟩, hkI, hdir, hcase⟩ := act_inv hinv hA
  have hU := hcond cdsk mdsk uk meth keys ⟨ri, hri, hmem⟩
  rw [Trace.erase_prefix] at hjk
  have huk := hU.1.1
  have he := prefix_erase_le trP i
  rcases hcase with hbad | ⟨hkl, c, u, m, l0, a, o, rfl, hpa, hku, hlm, l', u', a', o'', ⟨js, hjs⟩, hlm', -⟩
  · exact (sessionUncompromised noAK noOP huk hU.1.2 hU.2 hbad).elim
  -- the sent reply's MAC
  obtain ⟨-, -, -, c2, u2, m2, k2, har, hk2I, hsh2, hkey2⟩ := act_inv hinv hS
  have ht := tuple_inj sig_known rfl (by simp) har
  simp only [List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl, hmac⟩ := ht
  obtain ⟨rfl, rfl⟩ := hmac_inj hmac
  -- the session key is not publishable before `i`
  have hnp : ¬ k.Publishable (trP.prefix j) := by
    intro hkp
    have hc := corrupt_of_canFlow hkp.2
    rw [Bytes.label.mono _ _ _ (Trace.prefix.mono_index trP j i (by omega))
      (Bytes.wellFormed_of_invariant _ _ hkp.1)] at hc
    have hej := Trace.erase.mono _ _ (Trace.prefix.mono_index trP j i (by omega))
    have hbad : keyBad dir meth keys uk cdsk mdsk (trP.prefix i).erase := by
      rcases hdir with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
      · rw [hkl.1 hd] at hc
        rcases hc with ⟨r, hr⟩ | hu
        · exact .inr (.inl ⟨hd, r, actionAt_later hej hr⟩)
        · exact .inl ((ukLab uk meth keys).isCorrupt_mono _ _ hej hu)
      · rw [hkl.2 hd] at hc
        rcases hc with ⟨r, hr⟩ | hu
        · exact .inr (.inr ⟨hd, r, actionAt_later hej hr⟩)
        · exact .inl ((ukLab uk meth keys).isCorrupt_mono _ _ hej hu)
    exact sessionUncompromised noAK noOP huk hU.1.2 hU.2 hbad
  rcases hkey2 with hkp | ⟨l2, hu2, hlm2⟩
  · exact (hnp hkp).elim
  -- the direction and the link
  rw [Bytes.usage.mono _ _ _ (Trace.prefix.mono_index trP j i (by omega))
    (Bytes.wellFormed_of_invariant _ _ hk2I), hku] at hu2
  obtain ⟨rfl, rfl⟩ := skUsage_inj hu2
  have hej := prefix_erase_le trP j
  obtain ⟨a1, u1, o1, o1', p1, p2, ho1⟩ := hlm
  obtain ⟨a3, u3, o3, o3', r1, r2, ho3⟩ := hlm2
  obtain rfl := link_eq hres (pairing_later he p1) (pairing_later he p2) ho1
  obtain rfl := link_eq hres (pairing_later hej r1) (pairing_later hej r2) ho3
  -- the mode
  have hshA : shapeOk mode c m := by
    rw [Trace.erase_prefix] at hjs
    obtain ⟨-, -, -, c3, u3', m3, k3, har3, -, hsh3, -⟩ := act_inv hinv (actionAt_prefix hjs).2
    have ht := tuple_inj sig_known rfl (by simp) har3
    simp only [List.cons.injEq, and_true] at ht
    obtain ⟨rfl, -, hmac3⟩ := ht
    obtain ⟨rfl, -⟩ := hmac_inj hmac3
    exact hsh3
  exact ⟨⟨shape_unique hshA hsh2, rfl⟩, rfl⟩

end DNP3AsymmTraceExists
