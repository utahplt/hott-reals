module HoTTReals.Algebra.AbGroup.Instances.Reals where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.ArchimedeanField
open import Cubical.Algebra.ArchimedeanField.Instances.Rationals
open import Cubical.Algebra.Group

open import Cubical.Relation.Premetric.Instances.Function
import Cubical.Relation.Premetric.Instances.ArchimedeanField as ❒
open import HoTTReals.Relation.Premetric.Completion.LiftMappings
open import HoTTReals.Algebra.Group.Instances.Reals

private
  variable
    ℓ ℓ' : Level

module AbGroupℭArchimedeanField (ℓ' : Level) (A : ArchimedeanField ℓ (ℓ-max ℓ ℓ')) where
  private
    module A where
      open ❒.AFSpace A renaming (ArchimedeanField→PremetricSpace to PrSpace) public
      open import HoTTReals.Relation.Premetric.Completion.Base PrSpace public
      open import HoTTReals.Relation.Premetric.Completion.Properties ℓ' PrSpace
        renaming (ℭPremetricSpace to ℭPrSpace) public

  open ArchimedeanFieldStr (snd A)
  open Mappingsℭ≡ {ℓ} {ℓ'} A.PrSpace A.ℭPrSpace
  open GroupℭArchimedeanField ℓ' A

  opaque
    +ℭComm : ∀ x y → x +ℭ y ≡ y +ℭ x
    +ℭComm x y = flip (NEℭ≡ +ⁿ[ y ] [ y ]+ⁿ) x λ p
               → flip (NEℭ≡ [ A.ι p ]+ⁿ +ⁿ[ A.ι p ]) y
                 (cong A.ι ∘ +Comm p)

  open GroupStr
  open IsAbGroup
  ℭAbGroup : AbGroup (ℓ-max ℓ ℓ')
  fst ℭAbGroup = A.ℭ
  AbGroupStr.0g  (snd ℭAbGroup) = A.ι 0f
  AbGroupStr._+_ (snd ℭAbGroup) = _+ℭ_
  AbGroupStr.-_  (snd ℭAbGroup) = -ℭ_
  AbGroupStr.isAbGroup (snd ℭAbGroup) .isGroup = GroupStr.isGroup (snd ℭGroup)
  AbGroupStr.isAbGroup (snd ℭAbGroup) .+Comm   = +ℭComm

module AbGroupℝ where
  open AbGroupℭArchimedeanField ℓ-zero ℚArchimedeanField renaming (
    ℭAbGroup to ℝAbGroup) public
