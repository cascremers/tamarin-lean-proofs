# Finding a Bluetooth pairing

Choose [Bluetooth Low Energy (BLE)](models/ble/Variants/) or [Basic Rate/Enhanced Data Rate (BR/EDR)](models/bredr/Variants/). Each directory under `Variants/` joins two codes, **initiator first, responder second**. Split the name at the second `Leg` or `Sec`.

| Pairing family | BLE | BR/EDR |
| --- | --- | --- |
| Legacy (`Leg`) | `LegJW`, `LegPEi`, `LegPEo`, `LegPEio`, `LegOOB` | `LegPINi`, `LegPINo`, `LegPINio` |
| Secure (`Sec`) | `SecJW`, `SecNC`, `SecPEi`, `SecPEo`, `SecPEio`, `SecOOBi`, `SecOOBo`, `SecOOBio` | Same as BLE |
| Ordered pairs | 13 × 13 = 169 | 11 × 11 = 121 |

`JW` means Just Works, `NC` numeric comparison, `PE` passkey entry, `PIN` PIN pairing and `OOB` out of band. Where present, the suffix describes the device’s input (`i`), output (`o`) or both (`io`).

- [BLE `LegJWSecNC`](models/ble/Variants/LegJWSecNC/) pairs a legacy Just Works initiator with a secure numeric comparison responder.
- [BR/EDR `LegPINiSecJW`](models/bredr/Variants/LegPINiSecJW/) pairs a legacy PIN input initiator with a secure Just Works responder.

Every variant has a `Theorems/` directory for published results. For the model, open `Theory.lean` where present. The other 18 variants use `ReplayModel.lean`, as in [BLE `SecJWSecJW`](models/ble/Variants/SecJWSecJW/ReplayModel.lean). Look up the variant’s `name` in the [case descriptor](../../../../corpus/distribution/examples/esorics23-bluetooth.toml) for the full flag list. The [upstream guide](../../../../corpus/distribution/examples/esorics23-bluetooth/README.md) describes the model configurations.
