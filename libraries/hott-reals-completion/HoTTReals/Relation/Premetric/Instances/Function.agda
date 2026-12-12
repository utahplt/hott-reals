{-# OPTIONS -WnoUnsupportedIndexedMatch #-}
module HoTTReals.Relation.Premetric.Instances.Function where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Instances.Function
open import Cubical.Relation.Premetric.Mappings

open import Cubical.Data.Nat
import Cubical.Data.Rationals as ℚ
open import Cubical.Data.Rationals.Positive
open import Cubical.Data.Sigma
open import Cubical.Data.Vec
open import Cubical.Data.Vec.NAry

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Monad

open PremetricStr
open PremetricTheory

-- nAry function space

private
  variable
    ℓM ℓM' ℓN ℓN' : Level

  ℓnAry : Level → Level → Level → Level → ℕ → Level
  ℓnAry ℓM ℓM' ℓN ℓN' n = nAryLevel (ℓ-max (ℓ-max ℓM ℓM') (nAryLevel ℓM ℓN' n)) ℓN n

_Ary_→PrSp_ : (n : ℕ) → Type ℓM → PremetricSpace ℓN ℓN'
            → PremetricSpace (nAryLevel ℓM ℓN n) (nAryLevel ℓM ℓN' n)
zero  Ary _ →PrSp N = N
suc n Ary M →PrSp N = M →PrSp (n Ary M →PrSp N)

_AryIsometry[_,_]PrSpace : (n : ℕ) → PremetricSpace ℓM ℓM' → PremetricSpace ℓN ℓN'
                         → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
zero  AryIsometry[ _ , N ]PrSpace = N
suc n AryIsometry[ M , N ]PrSpace = Isometry[ M , n AryIsometry[ M , N ]PrSpace ]PrSpace

_AryNE[_,_]PrSpace : (n : ℕ) → PremetricSpace ℓM ℓM' → PremetricSpace ℓN ℓN'
                   → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
_AryNE[_,_]PrSpace zero    M N = N
_AryNE[_,_]PrSpace (suc n) M N = NE[ M , n AryNE[ M , N ]PrSpace ]PrSpace

_AryL[_,_]PrSpace : (n : ℕ) → PremetricSpace ℓM ℓM' → PremetricSpace ℓN ℓN'
                  → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
_AryL[_,_]PrSpace zero    M N = N
_AryL[_,_]PrSpace (suc n) M N = L[ M , n AryL[ M , N ]PrSpace ]PrSpace

_AryUC[_,_]PrSpace : (n : ℕ) → PremetricSpace ℓM ℓM' → PremetricSpace ℓN ℓN'
                   → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
_AryUC[_,_]PrSpace zero    M N = N
_AryUC[_,_]PrSpace (suc n) M N = UC[ M , n AryUC[ M , N ]PrSpace ]PrSpace

_AryC[_,_]PrSpace : (n : ℕ) → PremetricSpace ℓM ℓM' → PremetricSpace ℓN ℓN'
                  → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
_AryC[_,_]PrSpace zero    M N = N
_AryC[_,_]PrSpace (suc n) M N = C[ M , n AryC[ M , N ]PrSpace ]PrSpace

module _ (n : ℕ) (M : PremetricSpace ℓM ℓM') (N : PremetricSpace ℓN ℓN') where

  _AryIsometry[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  _AryIsometry[_,_] = ⟨ n AryIsometry[ M , N ]PrSpace ⟩

  _AryNE[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  _AryNE[_,_] = ⟨ n AryNE[ M , N ]PrSpace ⟩

  _AryL[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  _AryL[_,_] = ⟨ n AryL[ M , N ]PrSpace ⟩

  _AryUC[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  _AryUC[_,_] = ⟨ n AryUC[ M , N ]PrSpace ⟩

  _AryC[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  _AryC[_,_] = ⟨ n AryC[ M , N ]PrSpace ⟩


isCompleteNAryNE : (n : ℕ) → (M : PremetricSpace ℓM ℓM') → (N : PremetricSpace ℓN ℓN')
                 → isComplete N → isComplete (n AryNE[ M , N ]PrSpace)
isCompleteNAryNE zero    _ N N-com = N-com
isCompleteNAryNE (suc n) M N N-com = isCompleteNE M _ (isCompleteNAryNE n M N N-com)

module _ (M : PremetricSpace ℓM ℓM') (N : PremetricSpace ℓN ℓN') where

  private module M = PremetricStr (snd M)
  private
    module nAryNE (n : ℕ) where
      open PremetricStr (snd (n AryNE[ M , N ]PrSpace)) public
        renaming (_≈[_]_ to _[_≈[_]_])
    open nAryNE using (_[_≈[_]_])

  open IsNonExpansive

  isNAryNE : (n : ℕ) → nAryOp n ⟨ M ⟩ ⟨ N ⟩ → Type (ℓ-max (ℓ-max ℓM ℓM') ℓN')
  isNAryNE zero            f = Unit*
  isNAryNE (suc zero)      f = IsNonExpansive (snd M) f (snd N)
  isNAryNE (suc n@(suc _)) f =
      (∀ x → isNAryNE n (f x))
    × (∀ (xs : Vec ⟨ M ⟩ n) → IsNonExpansive (snd M) (f $ⁿ_ ∘ (_∷ xs)) (snd N))

  private
    makeNAryNE₊₁ : ∀ n → (f : nAryOp (suc n) ⟨ M ⟩ ⟨ N ⟩)
                 → isNAryNE (suc n) f → suc n AryNE[ M , N ]
    makeNAryNEⁿ  : ∀ n → (f : nAryOp (suc (suc n)) ⟨ M ⟩ ⟨ N ⟩)
                 → (fNE : isNAryNE (suc (suc n)) f)
                 → ∀ x y ε → x M.≈[ ε ] y
                 → suc n [      makeNAryNE₊₁ n (f x) (fst fNE x)
                         ≈[ ε ] makeNAryNE₊₁ n (f y) (fst fNE y) ]

    makeNAryNE₊₁  zero    f fNE = f , fNE
    fst (makeNAryNE₊₁  (suc n) f fNE) x = makeNAryNE₊₁ n (f x) (fst fNE x)
    snd (makeNAryNE₊₁  (suc n) f fNE) .pres≈ = makeNAryNEⁿ n f fNE

    makeNAryNEⁿ zero    f fNE = λ x y ε → _∘ M.isRounded≈ x y ε $
      PT.map $ map-snd $ map-snd λ x≈y z → snd fNE (z ∷ []) .pres≈ x y _ x≈y
    makeNAryNEⁿ (suc n) f fNE = λ x y ε → _∘ M.isRounded≈ x y ε $
      PT.map $ map-snd $ map-snd λ x≈y z →
        makeNAryNEⁿ n (flip f z) ((λ a → fst (fst fNE a) z) , snd fNE ∘ (z ∷_)) x y _ x≈y

  makeNAryNE : ∀ n → (f : nAryOp n ⟨ M ⟩ ⟨ N ⟩) → isNAryNE n f → n AryNE[ M , N ]
  makeNAryNE zero    f fNE = f
  makeNAryNE (suc n) f fNE = makeNAryNE₊₁ n f fNE

module _ (n : ℕ) (M : PremetricSpace ℓM ℓM') (N : PremetricSpace ℓN ℓN') where

  record MakeNAryNE : Type (ℓ-max (nAryLevel ℓM ℓN n) (ℓ-max (ℓ-max ℓM ℓM') ℓN')) where
    no-eta-equality
    field
      fun : nAryOp n ⟨ M ⟩ ⟨ N ⟩
      ne≈ : isNAryNE M N n fun

    go : n AryNE[ M , N ]
    go = makeNAryNE M N n fun ne≈

module _ {M : PremetricSpace ℓM ℓM'} {N : PremetricSpace ℓN ℓN'} where
  open IsNonExpansive
  open IsLipschitzWith
  open MakeNAryNE
  open FunctionSpace ⟨ M ⟩ N renaming (≈→→pointwise to ptw≈)
  open PremetricReasoning N

  _$NE₂ : NE[ M , NE[ M , N ]PrSpace ] → ⟨ M ⟩ → ⟨ M ⟩ → ⟨ N ⟩
  f $NE₂ = fst ∘ fst f

  flipNE : NE[ M , NE[ M , N ]PrSpace ] → NE[ M , NE[ M , N ]PrSpace ]
  flipNE f = MakeNAryNE.go flipBinaryNE where
    flipBinaryNE : MakeNAryNE 2 M N
    flipBinaryNE .fun = flip (fst ∘ fst f)
    flipBinaryNE .ne≈ .fst x .pres≈ a b ε = flip (ptw≈ _ _ _) x ∘ pres≈ (snd f) a b ε
    flipBinaryNE .ne≈ .snd (x ∷ [])       = snd (fst f x)

  _[_,-]ⁿ : NE[ M , NE[ M , N ]PrSpace ] → ⟨ M ⟩ → NE[ M , N ]
  _[_,-]ⁿ = fst

  _[-,_]ⁿ : NE[ M , NE[ M , N ]PrSpace ] → ⟨ M ⟩ → NE[ M , N ]
  _[-,_]ⁿ = fst ∘ flipNE

  is2Lipschitz∘diagNE : (f : 2 AryNE[ M , N ])
                      → IsLipschitzWith (snd M) (∘diag (f $NE₂)) (snd N) 2
  is2Lipschitz∘diagNE f .pres≈ x y ε x≈[ε]y =
    begin≈[ 2 ·₊ ε ]⟨ sym $ ℚ.·DistR+ 1 1 ⟨ ε ⟩₊ ∙ cong (∘diag ℚ._+_) (ℚ.·IdL ⟨ ε ⟩₊) ⟩
    (f $NE₂) x x ≈[ ε ]⟨ pres≈ (snd (f [ x ,-]ⁿ)) x y ε x≈[ε]y ⟩
    (f $NE₂) x y ≈[ ε ]⟨ pres≈ (snd (f [-, y ]ⁿ)) x y ε x≈[ε]y ⟩
    (f $NE₂) y y ≈∎

  ∘diagNEᴸ : NE[ M , NE[ M , N ]PrSpace ] → L[ M , N ]
  fst (∘diagNEᴸ f) = ∘diag (f $NE₂)
  snd (∘diagNEᴸ f) = ∣ 2 , is2Lipschitz∘diagNE f ∣₁
