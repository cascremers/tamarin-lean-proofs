import TamarinSemanticsHolds.TamarinReplay.manual.code.ChannelExample.nonce_secret_receiver

theorem TamarinProofs.Distribution.manual.code.ChannelExample.nonce_secret_receiver.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample.deep _root_.ChannelExample.nonce_secret_receiver.deep :=
  _root_.ChannelExample.nonce_secret_receiver.fails
