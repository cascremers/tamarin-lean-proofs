import CorpusLarge.Model5gProseCpAkaFix2.Theory
import TamarinDyLean.Replay.Kernel

theorem CP_5G_Prose_authentication_protocol.dummy.proof : CP_5G_Prose_authentication_protocol.dummy := by
  intro _ _ _ _ h
  exact h

#tamarin_check_axioms CP_5G_Prose_authentication_protocol.dummy.proof
