import CorpusLarge.Model5gProseUpAkaFix.Theory
import TamarinDyLean.Replay.Kernel

theorem UP_5G_Prose_authentication_protocol.dummy.proof : UP_5G_Prose_authentication_protocol.dummy := by
  intro _ _ _ _ h
  exact h

#tamarin_check_axioms UP_5G_Prose_authentication_protocol.dummy.proof
