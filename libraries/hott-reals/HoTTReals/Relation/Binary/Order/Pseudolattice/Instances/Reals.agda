module HoTTReals.Relation.Binary.Order.Pseudolattice.Instances.Reals where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function

open import Cubical.Algebra.ArchimedeanField
open import Cubical.Algebra.ArchimedeanField.Instances.Rationals

open import Cubical.Relation.Binary.Order.Pseudolattice
open import HoTTReals.Relation.Binary.Order.Poset.Instances.Reals

import Cubical.Relation.Premetric.Instances.ArchimedeanField as ❒

private
  variable
    ℓ ℓ' : Level

module PseudolatticeℭArchimedeanField (ℓ') (A : ArchimedeanField ℓ (ℓ-max ℓ ℓ')) where
  private
    module A where
      open ❒.AFSpace A renaming (ArchimedeanField→PremetricSpace to PrSpace) public
      open import HoTTReals.Relation.Premetric.Completion.Properties ℓ' PrSpace
        renaming (ℭPremetricSpace to ℭPrSpace) public

  open PosetℭArchimedeanField ℓ' A

  opaque
    ⊓≡L→≤ : ∀ a b → (a ⊓ℭ b ≡ a) → (a ≤ℭ b)
    ⊓≡L→≤ a b a⊓b≡a =
      a ⊔ℭ b        ≡⟨ sym $ cong (_⊔ℭ b) a⊓b≡a ⟩
      (a ⊓ℭ b) ⊔ℭ b ≡⟨ cong (_⊔ℭ b) (⊓ℭComm a b) ⟩
      (b ⊓ℭ a) ⊔ℭ b ≡⟨ ⊔ℭComm (b ⊓ℭ a) b ⟩
      b ⊔ℭ (b ⊓ℭ a) ≡⟨ ⊔ℭAbsorb⊓ℭ b a ⟩
      b              ∎

    ≤→⊓≡L : ∀ a b → (a ≤ℭ b) → (a ⊓ℭ b ≡ a)
    ≤→⊓≡L a b a⊔b≡b =
      a ⊓ℭ b        ≡⟨ sym $ cong (a ⊓ℭ_) a⊔b≡b ⟩
      a ⊓ℭ (a ⊔ℭ b) ≡⟨ ⊓ℭAbsorb⊔ℭ a b ⟩
      a              ∎

    ⊓≡L≃≤ : ∀ a b → (a ⊓ℭ b ≡ a) ≃ (a ≤ℭ b)
    ⊓≡L≃≤ a b = propBiimpl→Equiv (A.isSetℭ _ _) (A.isSetℭ _ _) (⊓≡L→≤ a b) (≤→⊓≡L a b)

    ⊓ℭ≤L : ∀ a b → (a ⊓ℭ b) ≤ℭ a
    ⊓ℭ≤L a b = ⊔ℭComm (a ⊓ℭ b) a ∙ ⊔ℭAbsorb⊓ℭ a b

    ⊓ℭ≤R : ∀ a b → (a ⊓ℭ b) ≤ℭ b
    ⊓ℭ≤R a b = cong (_⊔ℭ b) (⊓ℭComm a b) ∙ ⊓ℭ≤L b a

    ⊓ℭGLB : ∀ a b x → x ≤ℭ a → x ≤ℭ b → x ≤ℭ (a ⊓ℭ b)
    ⊓ℭGLB a b x x≤a x≤b = ⊓≡L→≤ x (a ⊓ℭ b) $
      x ⊓ℭ (a ⊓ℭ b) ≡⟨ ⊓ℭAssoc x a b ⟩
      (x ⊓ℭ a) ⊓ℭ b ≡⟨ cong (_⊓ℭ b) (≤→⊓≡L x a x≤a) ⟩
      x ⊓ℭ b        ≡⟨ ≤→⊓≡L x b x≤b ⟩
      x              ∎

    L≤⊔ℭ : ∀ a b → a ≤ℭ (a ⊔ℭ b)
    L≤⊔ℭ a b = ⊔ℭAssoc a a b ∙ cong (_⊔ℭ b) (⊔ℭIdem a)

    R≤⊔ℭ : ∀ a b → b ≤ℭ (a ⊔ℭ b)
    R≤⊔ℭ a b = cong (b ⊔ℭ_) (⊔ℭComm a b) ∙∙ L≤⊔ℭ b a ∙∙ ⊔ℭComm b a

    ⊔ℭLUB : ∀ a b x → a ≤ℭ x → b ≤ℭ x → (a ⊔ℭ b) ≤ℭ x
    ⊔ℭLUB a b x a⊔x≡x b⊔x≡x =
      (a ⊔ℭ b) ⊔ℭ x ≡⟨ sym $ ⊔ℭAssoc a b x ⟩
      a ⊔ℭ (b ⊔ℭ x) ≡⟨ cong (a ⊔ℭ_) b⊔x≡x ⟩
      a ⊔ℭ x        ≡⟨ a⊔x≡x ⟩
      x              ∎

  open PseudolatticeStr
  open IsPseudolattice
  ℭ≤Pseudolattice : Pseudolattice (ℓ-max ℓ ℓ') (ℓ-max ℓ ℓ')
  ℭ≤Pseudolattice = makePseudolatticeFromPoset ℭ≤Poset _⊓ℭ_ _⊔ℭ_
    (λ {a} {b} → ⊓ℭ≤L a b) (λ {a} {b} → ⊓ℭ≤R a b) (λ {a} {b} {x} → ⊓ℭGLB a b x)
    (λ {a} {b} → L≤⊔ℭ a b) (λ {a} {b} → R≤⊔ℭ a b) (λ {a} {b} {x} → ⊔ℭLUB a b x)

module Pseudolatticeℝ where
  open PseudolatticeℭArchimedeanField ℓ-zero ℚArchimedeanField renaming (
    ℭ≤Pseudolattice to ℝ≤Pseudolattice) public
