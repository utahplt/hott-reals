module HoTTReals.Relation.Binary.Order.Pseudolattice.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Transport

open import Cubical.Data.Sigma

open import Cubical.Relation.Binary.Order.Pseudolattice.Base
open import Cubical.Relation.Binary.Order.Pseudolattice.Properties
  using (DualPseudolattice)
import Cubical.Relation.Binary.Order.Pseudolattice.Properties
  as PseudolatticeProperties

private
  variable
    ℓ ℓ' ℓ'' ℓ''' : Level

module MeetProperties (L≤ : Pseudolattice ℓ ℓ') where
  private
    L = L≤ .fst
    open PseudolatticeStr (L≤ .snd)
    open PseudolatticeProperties.MeetProperties L≤

  ∧Mono : {a b c d : L} → a ≤ b → c ≤ d → a ∧l c ≤ b ∧l d
  ∧Mono a≤b c≤d = ∧GLB (is-trans _ _ _ ∧≤L a≤b) (is-trans _ _ _ ∧≤R c≤d)

  ∧MonoR : {a b c : L} → a ≤ b → a ∧l c ≤ b ∧l c
  ∧MonoR a≤b = ∧Mono a≤b $ is-refl _

  ∧MonoL : {a b c : L} → a ≤ b → c ∧l a ≤ c ∧l b
  ∧MonoL a≤b = ∧Mono (is-refl _) a≤b

module JoinProperties (L≤ : Pseudolattice ℓ ℓ') where
  open MeetProperties (DualPseudolattice L≤) public renaming (
      ∧Mono to ∨Mono ; ∧MonoR to ∨MonoR ; ∧MonoL to ∨MonoL)

module PseudolatticeTheory (L≤ : Pseudolattice ℓ ℓ') where
  open MeetProperties L≤ public
  open JoinProperties L≤ public

module _
  {L≤ : Pseudolattice ℓ ℓ'} {M≤ : Pseudolattice ℓ'' ℓ'''}
  (e : PseudolatticeEquiv L≤ M≤)
  where
  private
    module L = PseudolatticeStr (L≤ .snd)
    module M = PseudolatticeStr (M≤ .snd)
    module ML = PseudolatticeProperties.MeetProperties L≤
    module MM = PseudolatticeProperties.MeetProperties M≤

  ≤equivFun≃invEq≤ :
    {m : ⟨ M≤ ⟩} {x : ⟨ L≤ ⟩} →
    m M.≤ equivFun (e .fst) x ≃ invEq (e .fst) m L.≤ x
  ≤equivFun≃invEq≤ {m} {x} =
    compEquiv
      ( substEquiv (M._≤ equivFun (e .fst) x) (sym $ secEq (e .fst) m))
      ( invEquiv $ IsPseudolatticeEquiv.pres≤ (e .snd) (invEq (e .fst) m) x)

  pres∧ :
    (a b : ⟨ L≤ ⟩) →
    equivFun (e .fst) (a L.∧l b) ≡
    equivFun (e .fst) a M.∧l equivFun (e .fst) b
  pres∧ a b = sym $
    MM.isMeet→≡∧
      ( equivFun (e .fst) $ a L.∧l b)
      ( λ m≤f[a∧b] → equivFun isMeetImage m≤f[a∧b] .fst)
      ( λ m≤f[a∧b] → equivFun isMeetImage m≤f[a∧b] .snd)
      ( λ m≤fa m≤fb → invEq isMeetImage (m≤fa , m≤fb))
    where
    isMeetImage :
      {m : ⟨ M≤ ⟩} →
      m M.≤ equivFun (e .fst) (a L.∧l b) ≃
      (m M.≤ equivFun (e .fst) a) × (m M.≤ equivFun (e .fst) b)
    isMeetImage {m} =
      m M.≤ equivFun (e .fst) (a L.∧l b)
        ≃⟨ ≤equivFun≃invEq≤ ⟩
      invEq (e .fst) m L.≤ a L.∧l b
        ≃⟨ ML.isMeet∧ ⟩
      (invEq (e .fst) m L.≤ a) × (invEq (e .fst) m L.≤ b)
        ≃⟨ ≃-× (invEquiv ≤equivFun≃invEq≤) (invEquiv ≤equivFun≃invEq≤) ⟩
      (m M.≤ equivFun (e .fst) a) × (m M.≤ equivFun (e .fst) b) ■

DualPseudolatticeEquiv :
  {L≤ : Pseudolattice ℓ ℓ'} {M≤ : Pseudolattice ℓ'' ℓ'''} →
  PseudolatticeEquiv L≤ M≤ →
  PseudolatticeEquiv (DualPseudolattice L≤) (DualPseudolattice M≤)
DualPseudolatticeEquiv e =
  e .fst ,
  ispseudolatticeequiv (flip $ IsPseudolatticeEquiv.pres≤ $ e .snd)

module _
  {L≤ : Pseudolattice ℓ ℓ'} {M≤ : Pseudolattice ℓ'' ℓ'''}
  (e : PseudolatticeEquiv L≤ M≤)
  where
  private
    module L = PseudolatticeStr (L≤ .snd)
    module M = PseudolatticeStr (M≤ .snd)

  pres∨ :
    (a b : ⟨ L≤ ⟩) →
    equivFun (e .fst) (a L.∨l b) ≡
    equivFun (e .fst) a M.∨l equivFun (e .fst) b
  pres∨ = pres∧ $ DualPseudolatticeEquiv e
