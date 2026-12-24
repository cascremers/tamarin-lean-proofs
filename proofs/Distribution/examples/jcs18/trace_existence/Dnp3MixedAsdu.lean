import Distribution.examples.jcs18.trace_existence.Theory
import Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsDYProofs

open DY Tamarin
open Tamarin.Notation

namespace DNP3AsymmTraceExists

theorem shape_unique {mode mode' c m : Bytes} (h1 : shapeOk mode c m) (h2 : shapeOk mode' c m) : mode = mode' := by
  rcases h1 with ⟨rfl, ac, asdu, rfl, hp⟩ | ⟨rfl, ch, asdu, rfl, hp⟩ <;>
    rcases h2 with ⟨rfl, ac', asdu', hm, hp'⟩ | ⟨rfl, ch', asdu', hm, hp'⟩
  · rfl
  · exact (normal_not_agg hp hm).elim
  · exact (agg_not_normal hp' hm).elim
  · rfl

theorem sessionUncompromised {trP : ProofTrace} {i : Nat} {dir meth keys uk cdsk mdsk : Bytes}
    (noAK : ¬∃ ak r, ActionAt trP.erase r (LAction.user (Action.AuthorityKeyReveal ak)))
    (noOP : ¬∃ op r, ActionAt trP.erase r (LAction.user (Action.OutstationPrivateKeyReveal op)))
    (noUK : ¬∃ r, ActionAt trP.erase r (LAction.user (Action.UpdateKeyReveal uk)) ∧ r < i)
    (control : dir = pub "control" → ¬∃ r, ActionAt trP.erase r (LAction.user (Action.CDSKReveal cdsk)) ∧ r < i)
    (monitor : dir = pub "monitor" → ¬∃ r, ActionAt trP.erase r (LAction.user (Action.MDSKReveal mdsk)) ∧ r < i) :
    ¬ keyBad dir meth keys uk cdsk mdsk (trP.prefix i).erase := by
  rintro (corrupt | ⟨hd,r,hr⟩ | ⟨hd,r,hr⟩)
  · exact uk_not_corrupt (Nat.le_refl i) noUK (fun _ ⟨r,h,_⟩ => noAK ⟨keys,r,h⟩)
      (fun _ ⟨r,h,_⟩ => noOP ⟨keys,r,h⟩) corrupt
  · exact control hd ⟨r,before_of_prefix (Nat.le_refl i) hr⟩
  · exact monitor hd ⟨r,before_of_prefix (Nat.le_refl i) hr⟩

end DNP3AsymmTraceExists
