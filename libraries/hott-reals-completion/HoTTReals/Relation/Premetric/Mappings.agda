module HoTTReals.Relation.Premetric.Mappings where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Mappings

private
  variable
    ℓM ℓM' : Level

module _ {M : PremetricSpace ℓM ℓM'} where

  open PremetricStr (snd M)

  constⁿ : ⟨ M ⟩ → NE[ M , M ]
  fst (constⁿ m) = const m
  IsNonExpansive.pres≈ (snd (constⁿ m)) = λ _ _ → const ∘ isRefl≈ m

  constᶜ : ⟨ M ⟩ → C[ M , M ]
  fst (constᶜ m) = const m
  snd (constᶜ m) = isNonExpansive→isContinuous _ _ _ (constⁿ m .snd)

  constᵘᶜ : ⟨ M ⟩ → UC[ M , M ]
  fst (constᵘᶜ m) = const m
  snd (constᵘᶜ m) = isNonExpansive→isUContinuous _ _ _ (constⁿ m .snd)

  constᴸ : ⟨ M ⟩ → L[ M , M ]
  fst (constᴸ m) = const m
  snd (constᴸ m) = isNonExpansive→isLipschitz _ _ _ (constⁿ m .snd)
