import TamarinSemanticsHolds.TamarinTestsTrace.ManualVariantInvalidMemberProofs

theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_invalid_member.secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantInvalidMember.deep _root_.ManualVariantInvalidMember.secrecy.deep :=
  _root_.ManualVariantInvalidMember.secrecy.fails
