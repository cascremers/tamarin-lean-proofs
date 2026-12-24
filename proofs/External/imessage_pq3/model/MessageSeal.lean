import External.imessage_pq3.model.EncryptedViews

namespace iMessagePQ3.MessageSeal

abbrev StreamValue := EncryptedViews.StreamValue
noncomputable abbrev algebra := EncryptedViews.algebra .message
abbrev payload := EncryptedViews.payload .message
abbrev respects := EncryptedViews.respects .message
abbrev operations := EncryptedViews.operations .message
noncomputable abbrev inspect := EncryptedViews.inspect .message
noncomputable abbrev observer := EncryptedViews.observer .message
abbrev natural := EncryptedViews.natural .message
abbrev sealedPayload := EncryptedViews.sealedPayload .message
abbrev cleanPayload := EncryptedViews.cleanPayload .message
abbrev opened := EncryptedViews.opened .message
abbrev defaultClean := EncryptedViews.defaultClean .message

end iMessagePQ3.MessageSeal
