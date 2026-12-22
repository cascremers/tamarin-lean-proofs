import TamarinSemanticsHolds.TamarinReplay.corpus_large.mpinspector_gcp.gcptamarin.weakagreement_dev_serv_CONNACK

theorem TamarinProofs.Large.mpinspector_gcp.gcptamarin.weakagreement_dev_serv_CONNACK.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GCPIOT.deep _root_.GCPIOT.weakagreement_dev_serv_CONNACK.deep :=
  _root_.GCPIOT.weakagreement_dev_serv_CONNACK.fails
