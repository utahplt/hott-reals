module HoTTReals.Algebra.ArchimedeanField.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.ArchimedeanField.Base
import Cubical.Algebra.ArchimedeanField.Properties as ❒
open import HoTTReals.Algebra.OrderedCommRing.Properties

open import Cubical.Data.Rationals.Positive
open import Cubical.Data.Sigma

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Monad

private
  variable
    ℓ ℓ' : Level

module ArchimedeanFieldTheory (A : ArchimedeanField ℓ ℓ') where
  open ArchimedeanFieldStr (snd A)
  open ❒.ArchimedeanFieldTheory A
  open OrderedCommRingTheory (ArchimedeanField→OrderedCommRing A) public

  0≤→∃ℚ₊> : ∀ x → 0f ≤ x → ∃[ q ∈ ℚ₊ ] (x < ι₊ q)
  0≤→∃ℚ₊> x 0≤x = do
    (q , x<ιq , _) ← (isArchimedeanWithι x (x + 1f) (<SumLeftPos x 1f 0<1))
    return ((q , 0<ι→0< q (≤-<-trans _ _ _ 0≤x x<ιq)) , x<ιq)
