import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.Theory
import Distribution.examples.sp14.GDH.Variants.executable2_executable3_executable4_executable5_secure.GDHOrigin

namespace GDH_executable2_executable3_executable4_executable5_secure
open Tamarin.Semantics Run Algebra Invariant

set_option maxHeartbeats 1500000

theorem ExpKeyFor_one_proof : ExpKeyFor_one := by
  intro tr adm θ _ v i _ r _ g _ seen
  obtain ⟨n,x,hr,s,c,firstIndex⟩ :=
    key_event (g := cls g) (r := cls r) (j := cls i) (e := one) adm seen
  have weight := c.weight
  rw [degree_times, s.degree_eq, show degree one = 0 from rfl] at weight
  have hn : n = 1 := by omega
  subst n
  exact ⟨Msg.cls_eq_iff.mp (firstIndex rfl), Msg.cls_eq_iff.mp (hr.trans (next_cls first.term).symm)⟩

theorem Relate_KeyFor_RoundKey_proof : Relate_KeyFor_RoundKey := by
  intro tr adm θ _ t u g _ r _ j _ ej _ e _ seen
  obtain ⟨n,x,hr,s,c,_⟩ :=
    key_event (g := cls g) (r := cls r) (j := cls j) (e := cls ej) adm seen.1
  obtain ⟨m,hr',d⟩ := round_event (g := cls g) (r := cls r) (e := cls e) adm seen.2
  obtain rfl := round_inj (hr.symm.trans hr')
  obtain ⟨v,a,built,event,rfl⟩ := s.event
  exact Or.inl ⟨v,a,built,event,Msg.cls_eq_iff.mp ((times_cls ej a).trans (c.unique adm d))⟩

theorem roundkey_keyfor_different_proof : roundkey_keyfor_different := by
  intro tr adm θ _
  rintro ⟨t,u,g,_,r,_,i,_,y,_,keyEvent,roundEvent⟩
  obtain ⟨n,x,hr,s,c,_⟩ :=
    key_event (g := cls g) (r := cls r) (j := cls i) (e := cls y) adm keyEvent
  obtain ⟨m,hr',d⟩ := round_event (g := cls g) (r := cls r) (e := cls y) adm roundEvent
  obtain rfl := round_inj (hr.symm.trans hr')
  have weight := c.weight
  rw [degree_times, s.degree_eq, d.weight] at weight
  omega

#tamarin_check_axioms ExpKeyFor_one_proof
#tamarin_check_axioms Relate_KeyFor_RoundKey_proof
#tamarin_check_axioms roundkey_keyfor_different_proof

end GDH_executable2_executable3_executable4_executable5_secure
