module HoTTReals.Relation.Binary.Order.Pseudolattice.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import Cubical.Data.Sigma

open import Cubical.Relation.Binary.Order.Pseudolattice.Base
import Cubical.Relation.Binary.Order.Pseudolattice.Properties as ❒

private
  variable
    ℓ ℓ' : Level

module PseudolatticeTheory (L≤ : Pseudolattice ℓ ℓ') where
  open ❒.MeetProperties L≤
  open ❒.JoinProperties L≤

  open PseudolatticeStr (snd L≤)

  absorb : (x y : ⟨ L≤ ⟩) → (x ∨l (x ∧l y) ≡ x) × (x ∧l (x ∨l y) ≡ x)
  fst (absorb x y) = isJoin→≡∨ x (idfun _) (is-trans _ _ _ ∧≤L)        λ x≤z x∧y≤z → x≤z
  snd (absorb x y) = isMeet→≡∧ x (idfun _) (flip (is-trans _ _ _) L≤∨) λ z≤x z≤x∨y → z≤x
