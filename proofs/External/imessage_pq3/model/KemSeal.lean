import External.imessage_pq3.model.EncryptedViews

namespace iMessagePQ3.KemSeal

abbrev StreamValue := EncryptedViews.StreamValue
abbrev publicKey := EncryptedViews.publicKey
noncomputable abbrev algebra := EncryptedViews.algebra .encapsulation
abbrev payload := EncryptedViews.payload .encapsulation
abbrev respects := EncryptedViews.respects .encapsulation
abbrev operations := EncryptedViews.operations .encapsulation
noncomputable abbrev inspect := EncryptedViews.inspect .encapsulation
noncomputable abbrev observer := EncryptedViews.observer .encapsulation
abbrev natural := EncryptedViews.natural .encapsulation
abbrev sealedPayload := EncryptedViews.sealedPayload .encapsulation
abbrev cleanPayload := EncryptedViews.cleanPayload .encapsulation
abbrev opened := EncryptedViews.opened .encapsulation
abbrev defaultClean := EncryptedViews.defaultClean .encapsulation

end iMessagePQ3.KemSeal
