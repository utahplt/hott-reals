{-# OPTIONS -WnoUnsupportedIndexedMatch #-}
module HoTTReals.Relation.Premetric.Instances.ArchimedeanField where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.SIP
open import Cubical.Foundations.Transport

open import Cubical.Algebra.ArchimedeanField.Base
import Cubical.Algebra.ArchimedeanField.Properties as ❒
open import HoTTReals.Algebra.ArchimedeanField.Properties

open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Rationals.Positive
open import Cubical.Data.Sigma
open import Cubical.Data.Vec
open import Cubical.Data.Vec.NAry

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Monad

open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Mappings
open import Cubical.Relation.Premetric.Instances.Function
open import HoTTReals.Relation.Premetric.Instances.Function
import Cubical.Relation.Premetric.Instances.ArchimedeanField as ❒

open import Cubical.Tactics.CommRingSolver

private
  variable
    ℓA ℓA' : Level

module AFSpaceProperties (A : ArchimedeanField ℓA ℓA') where
  private ACR = ArchimedeanField→CommRing A

  open ArchimedeanFieldStr (snd A)
  open ❒.ArchimedeanFieldTheory A
  open ArchimedeanFieldTheory A
  open ❒.ArchimedeanFieldReasoning A
  open ❒.AFSpace A renaming (ArchimedeanField→PremetricSpace to APrSpace)
  -- open ❒.AFSpaceProperties A

  open PremetricStr (snd APrSpace)
  open IsIsometry
  open IsNonExpansive
  open IsLipschitzWith
  open MakeNAryNE

  open IsIsometry

  -- addition

  [_]+ᴵ : ⟨ A ⟩ → Isometry[ APrSpace , APrSpace ]
  fst [ z ]+ᴵ         = z +_
  pres≈ (snd [ z ]+ᴵ) = λ _ ε _ → substEquiv (_< ι₊ ε) $ cong abs $ solve! ACR

  +ᴵ[_] : ⟨ A ⟩ → Isometry[ APrSpace , APrSpace ]
  fst +ᴵ[ z ]         = _+ z
  pres≈ (snd +ᴵ[ z ]) = λ _ ε _ → substEquiv (_< ι₊ ε) $ cong abs $ solve! ACR

  [_]+ⁿ : ⟨ A ⟩ → NE[ APrSpace , APrSpace ]
  [_]+ⁿ = Isometry→NE ∘ [_]+ᴵ

  +ⁿ[_] : ⟨ A ⟩ → NE[ APrSpace , APrSpace ]
  +ⁿ[_] = Isometry→NE ∘ +ᴵ[_]

  -ⁿ : NE[ APrSpace , APrSpace ]
  fst -ⁿ = -_
  snd -ⁿ .pres≈ _ _ ε = subst (_< ι₊ ε) $ abs-Comm _ _ ∙_ $ cong abs $ solve! ACR

  +ⁿ : 2 AryNE[ APrSpace , APrSpace ]
  +ⁿ = MakeNAryNE.go +BinaryNE where
    +BinaryNE : MakeNAryNE 2 APrSpace APrSpace
    +BinaryNE .fun = _+_
    +BinaryNE .ne≈ .fst  x       = snd [ x ]+ⁿ
    +BinaryNE .ne≈ .snd (x ∷ []) = snd +ⁿ[ x ]

  -- max, min

  [_]⊓ⁿ : ⟨ A ⟩ → NE[ APrSpace , APrSpace ]
  fst [ x ]⊓ⁿ = x ⊓_
  snd [ x ]⊓ⁿ .pres≈ _ _ _ = ≤-<-trans _ _ _ $ ∣Δ⊓L∣≤∣Δ∣ x _ _

  ⊓ⁿ[_] : ⟨ A ⟩ → NE[ APrSpace , APrSpace ]
  fst ⊓ⁿ[ x ] = _⊓ x
  snd ⊓ⁿ[ x ] .pres≈ _ _ _ = ≤-<-trans _ _ _ $ ∣Δ⊓R∣≤∣Δ∣ _ _ x

  [_]⊔ⁿ : ⟨ A ⟩ → NE[ APrSpace , APrSpace ]
  fst [ x ]⊔ⁿ = x ⊔_
  snd [ x ]⊔ⁿ .pres≈ _ _ _ = ≤-<-trans _ _ _ $ ∣Δ⊔L∣≤∣Δ∣ x _ _

  ⊔ⁿ[_] : ⟨ A ⟩ → NE[ APrSpace , APrSpace ]
  fst ⊔ⁿ[ x ] = _⊔ x
  snd ⊔ⁿ[ x ] .pres≈ _ _ _ = ≤-<-trans _ _ _ $ ∣Δ⊔R∣≤∣Δ∣ _ _ x

  ⊓ⁿ : 2 AryNE[ APrSpace , APrSpace ]
  ⊓ⁿ = MakeNAryNE.go ⊓BinaryNE where
    ⊓BinaryNE : MakeNAryNE 2 APrSpace APrSpace
    ⊓BinaryNE .fun = _⊓_
    ⊓BinaryNE .ne≈ .fst  x       = snd [ x ]⊓ⁿ
    ⊓BinaryNE .ne≈ .snd (x ∷ []) = snd ⊓ⁿ[ x ]

  ⊔ⁿ : 2 AryNE[ APrSpace , APrSpace ]
  ⊔ⁿ = MakeNAryNE.go ⊔BinaryNE where
    ⊔BinaryNE : MakeNAryNE 2 APrSpace APrSpace
    ⊔BinaryNE .fun = _⊔_
    ⊔BinaryNE .ne≈ .fst  x       = snd [ x ]⊔ⁿ
    ⊔BinaryNE .ne≈ .snd (x ∷ []) = snd ⊔ⁿ[ x ]

  -- multiplication

  bounded→isLipschitz[_]· : (x : ⟨ A ⟩) → (L : ℚ₊) → abs x ≤ ι₊ L
                          → IsLipschitzWith (snd APrSpace) (x ·_) (snd APrSpace) L
  bounded→isLipschitz[ x ]· L ∣x∣≤L .pres≈ y z ε ∣x-y∣<ε = begin<
    abs (x · y - x · z) ≡→≤⟨ cong abs (solve! ACR) ∙ abs· x (y - z) ⟩
    abs x · abs (y - z)   ≤⟨ ∣x∣≤L ≤·[ abs (y - z) , 0≤abs _ ] ⟩
    ι₊ L · abs (y - z)    <⟨ ι[ L ]·< ∣x-y∣<ε ⟩
    ι₊ L · ι₊ ε         ≡→≤⟨ sym $ ιpres· ⟨ L ⟩₊ ⟨ ε ⟩₊ ⟩
    ι₊ (L ·₊ ε)           ◾

  bounded→isLipschitz·[_] : (x : ⟨ A ⟩) → (L : ℚ₊) → abs x ≤ ι₊ L
                          → IsLipschitzWith (snd APrSpace) (_· x) (snd APrSpace) L
  bounded→isLipschitz·[ x ] L ∣x∣≤L .pres≈ y z ε =
      subst2 (_≈[ L ·₊ ε ]_) (·Comm x y) (·Comm x z)
    ∘ pres≈ (bounded→isLipschitz[ x ]· L ∣x∣≤L) y z ε

  [_]·ᴸ : ⟨ A ⟩ → L[ APrSpace , APrSpace ]
  fst [ x ]·ᴸ = x ·_
  snd [ x ]·ᴸ =
    PT.map (map-snd $ bounded→isLipschitz[ x ]· _ ∘ <-≤-weaken _ _) (0≤→∃ℚ₊> _ (0≤abs x))

  ·ᴸ[_] : ⟨ A ⟩ → L[ APrSpace , APrSpace ]
  fst ·ᴸ[ x ] = _· x
  snd ·ᴸ[ x ] =
    PT.map (map-snd (bounded→isLipschitz·[ x ] _ ∘ <-≤-weaken _ _)) (0≤→∃ℚ₊> _ (0≤abs x))
