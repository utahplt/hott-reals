module HoTTReals.Algebra.Group.Instances.Reals where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.ArchimedeanField
open import Cubical.Algebra.ArchimedeanField.Instances.Rationals
open import Cubical.Algebra.Group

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

module GroupℭArchimedeanField (ℓ' : Level) (A : ArchimedeanField ℓ (ℓ-max ℓ ℓ')) where
  private
    module A where
      open ❒.AFSpace A renaming (ArchimedeanField→PremetricSpace to PrSpace) public
      open AFSpaceProperties A public
      open import HoTTReals.Relation.Premetric.Completion.Base PrSpace public
      open import HoTTReals.Relation.Premetric.Completion.Properties ℓ' PrSpace
        renaming (ℭPremetricSpace to ℭPrSpace) public

  open ArchimedeanFieldStr (snd A)
  open Mappingsℭ≡ {ℓ} {ℓ'} A.PrSpace A.ℭPrSpace
  open ∘Properties {ℓ} {ℓ-max ℓ ℓ'} A.PrSpace
  open nAry.nAryLiftⁿ {ℓ} {ℓ'} A.PrSpace A.ℭPrSpace A.isCompleteℭ

  -ⁿ : NE[ A.ℭPrSpace , A.ℭPrSpace ]
  -ⁿ = 1 AryLiftNE (A.ιⁿ ∘NE A.-ⁿ)

  +ⁿ : 2 AryNE[ A.ℭPrSpace , A.ℭPrSpace ]
  +ⁿ = 2 AryLiftNE ((A.ιⁿ ⁿ∘ⁿ-) ∘NE A.+ⁿ)

  [_]+ⁿ : A.ℭ → NE[ A.ℭPrSpace , A.ℭPrSpace ]
  [ x ]+ⁿ = +ⁿ [ x ,-]ⁿ

  +ⁿ[_] : A.ℭ → NE[ A.ℭPrSpace , A.ℭPrSpace ]
  +ⁿ[ x ] = +ⁿ [-, x ]ⁿ

  infixl 6 _+ℭ_
  _+ℭ_ : A.ℭ → A.ℭ → A.ℭ
  _+ℭ_ = +ⁿ $NE₂

  infix 8 -ℭ_
  -ℭ_ : A.ℭ → A.ℭ
  -ℭ_ = fst -ⁿ

  opaque
    +ℭAssoc : ∀ x y z → x +ℭ (y +ℭ z) ≡ x +ℭ y +ℭ z
    +ℭAssoc x y z =
      flip (NEℭ≡ +ⁿ[ y +ℭ z ] (+ⁿ[ z ] ∘NE +ⁿ[ y ])) x $ λ p →
      flip (NEℭ≡ ([ A.ι p ]+ⁿ ∘NE +ⁿ[ z ]) (+ⁿ[ z ] ∘NE [ A.ι p ]+ⁿ)) y $ λ q →
      flip (NEℭ≡ ([ A.ι p ]+ⁿ ∘NE [ A.ι q ]+ⁿ) ([ A.ι p +ℭ A.ι q ]+ⁿ)) z $ λ r →
        cong A.ι (+Assoc p q r)

    +ℭIdR : ∀ x → x +ℭ A.ι 0f ≡ x
    +ℭIdR = NEℭ≡ +ⁿ[ A.ι 0f ] idⁿ $ cong A.ι ∘ +IdR

    +ℭIdL : ∀ x → A.ι 0f +ℭ x ≡ x
    +ℭIdL = NEℭ≡ [ A.ι 0f ]+ⁿ idⁿ $ cong A.ι ∘ +IdL

    +ℭInvL : ∀ x → -ℭ x +ℭ x ≡ A.ι 0f
    +ℭInvL = lipschitz≡ (∘diagNEᴸ (+ⁿ ∘NE -ⁿ)) (constᴸ _) $ cong A.ι ∘ +InvL

    +ℭInvR : ∀ x → x +ℭ -ℭ x ≡ A.ι 0f
    +ℭInvR = lipschitz≡ (∘diagNEᴸ ((flipNE +ⁿ) ∘NE -ⁿ)) (constᴸ _) $ cong A.ι ∘ +InvR

  open GroupStr
  open IsGroup
  ℭGroup : Group (ℓ-max ℓ ℓ')
  fst ℭGroup = A.ℭ
  snd ℭGroup .1g      = A.ι 0f
  snd ℭGroup ._·_     = _+ℭ_
  snd ℭGroup .inv     = -ℭ_
  snd ℭGroup .isGroup = makeIsGroup A.isSetℭ +ℭAssoc +ℭIdR +ℭIdL +ℭInvR +ℭInvL

module Groupℝ where
  open GroupℭArchimedeanField ℓ-zero ℚArchimedeanField renaming (
    _+ℭ_ to _+_ ; -ℭ_ to -_ ; ℭGroup to ℝGroup) public
