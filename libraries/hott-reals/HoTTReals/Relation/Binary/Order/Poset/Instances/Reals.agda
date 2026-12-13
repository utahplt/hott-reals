module HoTTReals.Relation.Binary.Order.Poset.Instances.Reals where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.ArchimedeanField
open import Cubical.Algebra.ArchimedeanField.Instances.Rationals

import Cubical.Relation.Binary.Order.Pseudolattice as ❒
open import HoTTReals.Relation.Binary.Order.Pseudolattice.Properties
open import Cubical.Relation.Binary.Order.Poset

open import Cubical.Relation.Premetric.Mappings
open import HoTTReals.Relation.Premetric.Mappings
open import Cubical.Relation.Premetric.Instances.Function
open import HoTTReals.Relation.Premetric.Instances.Function
import Cubical.Relation.Premetric.Instances.ArchimedeanField as ❒
open import HoTTReals.Relation.Premetric.Instances.ArchimedeanField
open import HoTTReals.Relation.Premetric.Completion.LiftMappings

private
  variable
    ℓ ℓ' : Level

module PosetℭArchimedeanField (ℓ' : Level) (A : ArchimedeanField ℓ (ℓ-max ℓ ℓ')) where
  private
    module A where
      open ❒.AFSpace A renaming (ArchimedeanField→PremetricSpace to PrSpace) public
      open AFSpaceProperties A public
      open import HoTTReals.Relation.Premetric.Completion.Base PrSpace public
      open import HoTTReals.Relation.Premetric.Completion.Properties ℓ' PrSpace
        renaming (ℭPremetricSpace to ℭPrSpace) public

  open ArchimedeanFieldStr (snd A)
  open ArchimedeanFieldTheory A
  open ❒.PseudolatticeTheory (ArchimedeanField→PseudoLattice A) using () renaming (
    ∨Assoc to ⊔Assoc ; ∧Assoc to ⊓Assoc)
  open PseudolatticeTheory (ArchimedeanField→PseudoLattice A)
  open Mappingsℭ≡ {ℓ} {ℓ'} A.PrSpace A.ℭPrSpace
  open ∘Properties {ℓ} {ℓ-max ℓ ℓ'} A.PrSpace
  open nAry.nAryLiftⁿ {ℓ} {ℓ'} A.PrSpace A.ℭPrSpace A.isCompleteℭ

  infixl 7 _⊓ℭ_
  infixl 6 _⊔ℭ_

  ⊔ⁿ : 2 AryNE[ A.ℭPrSpace , A.ℭPrSpace ]
  ⊔ⁿ = 2 AryLiftNE ((A.ιⁿ ⁿ∘ⁿ-) ∘NE A.⊔ⁿ)

  [_]⊔ⁿ : A.ℭ → NE[ A.ℭPrSpace , A.ℭPrSpace ]
  [ x ]⊔ⁿ = ⊔ⁿ [ x ,-]ⁿ

  ⊔ⁿ[_] : A.ℭ → NE[ A.ℭPrSpace , A.ℭPrSpace ]
  ⊔ⁿ[ x ] = ⊔ⁿ [-, x ]ⁿ

  ⊓ⁿ : 2 AryNE[ A.ℭPrSpace , A.ℭPrSpace ]
  ⊓ⁿ = 2 AryLiftNE ((A.ιⁿ ⁿ∘ⁿ-) ∘NE A.⊓ⁿ)

  [_]⊓ⁿ : A.ℭ → NE[ A.ℭPrSpace , A.ℭPrSpace ]
  [ x ]⊓ⁿ = ⊓ⁿ [ x ,-]ⁿ

  ⊓ⁿ[_] : A.ℭ → NE[ A.ℭPrSpace , A.ℭPrSpace ]
  ⊓ⁿ[ x ] = ⊓ⁿ [-, x ]ⁿ

  _⊔ℭ_ : A.ℭ → A.ℭ → A.ℭ
  _⊔ℭ_ = ⊔ⁿ $NE₂

  _⊓ℭ_ : A.ℭ → A.ℭ → A.ℭ
  _⊓ℭ_ = ⊓ⁿ $NE₂

  _≤ℭ_ : A.ℭ → A.ℭ → Type (ℓ-max ℓ ℓ')
  x ≤ℭ y = (x ⊔ℭ y) ≡ y

  -- this would take too much time to typecheck!
  -- record _≤ℭ_ (x y : A.ℭ) : Type (ℓ-max ℓ ℓ') where
  --   constructor inj
  --   field
  --     prf : (x ⊔ℭ y) ≡ y

  opaque
    ⊔ℭIdem : ∀ x → x ⊔ℭ x ≡ x
    ⊔ℭIdem = Lℭ≡ (∘diagNEᴸ ⊔ⁿ) idᴸ $ cong A.ι ∘ λ _ → ⊔Idem

    ⊓ℭIdem : ∀ x → x ⊓ℭ x ≡ x
    ⊓ℭIdem = Lℭ≡ (∘diagNEᴸ ⊓ⁿ) idᴸ $ cong A.ι ∘ λ _ → ⊓Idem

    ⊔ℭAssoc : ∀ x y z → x ⊔ℭ (y ⊔ℭ z) ≡ (x ⊔ℭ y) ⊔ℭ z
    ⊔ℭAssoc x y z =
      flip (NEℭ≡ ⊔ⁿ[ y ⊔ℭ z ] (⊔ⁿ[ z ] ∘NE ⊔ⁿ[ y ])) x $ λ p →
      flip (NEℭ≡ ([ A.ι p ]⊔ⁿ ∘NE ⊔ⁿ[ z ]) (⊔ⁿ[ z ] ∘NE [ A.ι p ]⊔ⁿ)) y $ λ q →
      flip (NEℭ≡ ([ A.ι p ]⊔ⁿ ∘NE [ A.ι q ]⊔ⁿ) [ A.ι p ⊔ℭ A.ι q ]⊔ⁿ) z $ λ r →
      cong A.ι ⊔Assoc

    ⊓ℭAssoc : ∀ x y z → x ⊓ℭ (y ⊓ℭ z) ≡ (x ⊓ℭ y) ⊓ℭ z
    ⊓ℭAssoc x y z =
      flip (NEℭ≡ ⊓ⁿ[ y ⊓ℭ z ] (⊓ⁿ[ z ] ∘NE ⊓ⁿ[ y ])) x $ λ p →
      flip (NEℭ≡ ([ A.ι p ]⊓ⁿ ∘NE ⊓ⁿ[ z ]) (⊓ⁿ[ z ] ∘NE [ A.ι p ]⊓ⁿ)) y $ λ q →
      flip (NEℭ≡ ([ A.ι p ]⊓ⁿ ∘NE [ A.ι q ]⊓ⁿ) [ A.ι p ⊓ℭ A.ι q ]⊓ⁿ) z $ λ r →
      cong A.ι ⊓Assoc

    ⊔ℭComm : ∀ x y → x ⊔ℭ y ≡ y ⊔ℭ x
    ⊔ℭComm x y =
      flip (NEℭ≡ ⊔ⁿ[ y ] [ y ]⊔ⁿ) x $ λ p →
      flip (NEℭ≡ [ A.ι p ]⊔ⁿ ⊔ⁿ[ A.ι p ]) y $ λ q →
      cong A.ι ⊔Comm

    ⊓ℭComm : ∀ x y → x ⊓ℭ y ≡ y ⊓ℭ x
    ⊓ℭComm x y =
      flip (NEℭ≡ ⊓ⁿ[ y ] [ y ]⊓ⁿ) x $ λ p →
      flip (NEℭ≡ [ A.ι p ]⊓ⁿ ⊓ⁿ[ A.ι p ]) y $ λ q →
      cong A.ι ⊓Comm

    ⊔ℭAbsorb⊓ℭ : ∀ x y → x ⊔ℭ (x ⊓ℭ y) ≡ x
    ⊔ℭAbsorb⊓ℭ x y =
      flip (Lℭ≡ (∘diagNEᴸ ((flipNE ⊔ⁿ) ∘NE ⊓ⁿ[ y ])) idᴸ) x $ λ p →
      flip (NEℭ≡ ([ A.ι p ]⊔ⁿ ∘NE [ A.ι p ]⊓ⁿ) (constⁿ (A.ι p))) y $ λ q →
      cong A.ι (fst (absorb p q))

    ⊓ℭAbsorb⊔ℭ : ∀ x y → x ⊓ℭ (x ⊔ℭ y) ≡ x
    ⊓ℭAbsorb⊔ℭ x y =
      flip (Lℭ≡ (∘diagNEᴸ ((flipNE ⊓ⁿ) ∘NE ⊔ⁿ[ y ])) idᴸ) x $ λ p →
      flip (NEℭ≡ ([ A.ι p ]⊓ⁿ ∘NE [ A.ι p ]⊔ⁿ) (constⁿ (A.ι p))) y $ λ q →
      cong A.ι (snd (absorb p q))

    isRefl≤ℭ : ∀ x → x ≤ℭ x
    isRefl≤ℭ = ⊔ℭIdem

    isAntisym≤ℭ : ∀ x y → x ≤ℭ y → y ≤ℭ x → x ≡ y
    isAntisym≤ℭ x y x⊔y≡y y⊔x≡x = sym y⊔x≡x ∙∙ ⊔ℭComm y x ∙∙ x⊔y≡y

    isTrans≤ℭ : ∀ x y z → x ≤ℭ y → y ≤ℭ z → x ≤ℭ z
    isTrans≤ℭ x y z x⊔y≡y y⊔z≡z =
      x ⊔ℭ z        ≡⟨ sym $ cong (x ⊔ℭ_) y⊔z≡z ⟩
      x ⊔ℭ (y ⊔ℭ z) ≡⟨ ⊔ℭAssoc x y z ⟩
      (x ⊔ℭ y) ⊔ℭ z ≡⟨ cong (_⊔ℭ z) x⊔y≡y ⟩
      y ⊔ℭ z         ≡⟨ y⊔z≡z ⟩
      z              ∎

  open PosetStr
  open IsPoset
  ℭ≤Poset : Poset (ℓ-max ℓ ℓ') (ℓ-max ℓ ℓ')
  fst ℭ≤Poset = A.ℭ
  _≤_ (snd ℭ≤Poset) = _≤ℭ_
  isPoset (snd ℭ≤Poset) = isPosetℭ≤ where opaque
    isPosetℭ≤ : IsPoset _≤ℭ_
    isPosetℭ≤ .is-set         = A.isSetℭ
    isPosetℭ≤ .is-prop-valued = λ _ _ → A.isSetℭ _ _
    isPosetℭ≤ .is-refl        = isRefl≤ℭ
    isPosetℭ≤ .is-trans       = isTrans≤ℭ
    isPosetℭ≤ .is-antisym     = isAntisym≤ℭ

module Posetℝ where
  open PosetℭArchimedeanField ℓ-zero ℚArchimedeanField renaming (
    _⊔ℭ_ to _⊔_ ; _⊓ℭ_ to _⊓_ ; _≤ℭ_ to _≤_ ; ℭ≤Poset to ℝ≤Poset) public
