import TamarinSemanticsHolds.TamarinReplay.corpus_large.ikev2_rfc8784_psk.IKEv2_PSK_main.RekeyChild_weak_agreement_I

theorem TamarinProofs.Large.ikev2_rfc8784_psk.IKEv2_PSK_main.RekeyChild_weak_agreement_I.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.IKEv2PSK_main.deep _root_.IKEv2PSK_main.RekeyChild_weak_agreement_I.deep :=
  _root_.IKEv2PSK_main.RekeyChild_weak_agreement_I.fails
