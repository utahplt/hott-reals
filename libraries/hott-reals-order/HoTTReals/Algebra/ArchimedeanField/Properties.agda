module HoTTReals.Algebra.ArchimedeanField.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.ArchimedeanField.Base
open import HoTTReals.Algebra.OrderedAbGroup.Base
open import Cubical.Algebra.OrderedCommRing
open import HoTTReals.Algebra.OrderedCommRing.Properties

private
  variable
    ℓ ℓ' : Level

ArchimedeanField→OrderedAbGroup : ArchimedeanField ℓ ℓ' → OrderedAbGroup ℓ ℓ'
ArchimedeanField→OrderedAbGroup =
  OrderedCommRing→OrderedAbGroup ∘ ArchimedeanField→OrderedCommRing
