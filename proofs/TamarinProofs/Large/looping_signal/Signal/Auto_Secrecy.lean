import TamarinSemanticsHolds.CorpusLarge.LoopingSignal.Secrecy

theorem TamarinProofs.Large.looping_signal.Signal.Auto_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Signal.deep _root_.Signal.Auto_Secrecy.deep :=
  _root_.Signal.Auto_Secrecy.holds
