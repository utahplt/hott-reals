module HoTTReals.Relation.Premetric.Instances.Function where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Instances.Function
open import Cubical.Relation.Premetric.Mappings

open import Cubical.Data.Nat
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
      (∀ (xs : Vec ⟨ M ⟩ n) → IsNonExpansive (snd M) (f $ⁿ_ ∘ (_∷ xs)) (snd N))
    × (∀ x → isNAryNE n (f x))

  private
    makeNAryNE₊₁ : ∀ n → (f : nAryOp (suc n) ⟨ M ⟩ ⟨ N ⟩)
                 → isNAryNE (suc n) f → suc n AryNE[ M , N ]
    makeNAryNEⁿ  : ∀ n → (f : nAryOp (suc (suc n)) ⟨ M ⟩ ⟨ N ⟩)
                 → (fNE : isNAryNE (suc (suc n)) f)
                 → ∀ x y ε → x M.≈[ ε ] y
                 → suc n [      makeNAryNE₊₁ n (f x) (snd fNE x)
                         ≈[ ε ] makeNAryNE₊₁ n (f y) (snd fNE y) ]

    makeNAryNE₊₁  zero    f fNE = f , fNE
    fst (makeNAryNE₊₁  (suc n) f fNE) x = makeNAryNE₊₁ n (f x) (snd fNE x)
    snd (makeNAryNE₊₁  (suc n) f fNE) .pres≈ = makeNAryNEⁿ n f fNE

    makeNAryNEⁿ zero    f fNE = λ x y ε → _∘ M.isRounded≈ x y ε $
      PT.map $ map-snd $ map-snd λ x≈y z → fst fNE (z ∷ []) .pres≈ x y _ x≈y
    makeNAryNEⁿ (suc n) f fNE = λ x y ε → _∘ M.isRounded≈ x y ε $
      PT.map $ map-snd $ map-snd λ x≈y z →
        makeNAryNEⁿ n (flip f z) (fst fNE ∘ (z ∷_) , λ a → snd (snd fNE a) z) x y _ x≈y

  makeNAryNE : ∀ n → (f : nAryOp n ⟨ M ⟩ ⟨ N ⟩) → isNAryNE n f → n AryNE[ M , N ]
  makeNAryNE zero    f fNE = f
  makeNAryNE (suc n) f fNE = makeNAryNE₊₁ n f fNE

module _ (n : ℕ) (M : PremetricSpace ℓM ℓM') (N : PremetricSpace ℓN ℓN') where

  record MakeNAryNE : Type (ℓ-max (nAryLevel ℓM ℓN n) (ℓ-max (ℓ-max ℓM ℓM') ℓN')) where
    no-eta-equality
    field
      fun   : nAryOp n ⟨ M ⟩ ⟨ N ⟩
      pres≈ : isNAryNE M N n fun

    go : n AryNE[ M , N ]
    go = makeNAryNE M N n fun pres≈
