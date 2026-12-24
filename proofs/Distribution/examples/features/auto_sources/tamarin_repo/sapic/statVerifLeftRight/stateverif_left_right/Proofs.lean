import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right.ReplayModel
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceFinal

namespace StatVerif_Security_Device

theorem secrecy_proof : secrecy := Device.exclusive_secret

#tamarin_check_axioms secrecy_proof

end StatVerif_Security_Device
