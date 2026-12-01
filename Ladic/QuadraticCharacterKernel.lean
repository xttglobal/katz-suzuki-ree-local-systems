/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompactifiedCharacterSummand
public import Ladic.QuadraticKummerCharacter

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry
universe u v w w'
namespace Ladic
variable {X : Scheme.{u}} {K : Type u} [Field K] [CharZero K]
  [TopologicalSpace K] [IsTopologicalRing K]

theorem splitCoefficientScalar_neg_one (M : SheafOfModules.{u} (coefficientRing X K)) :
    coefficientScalar M (-1 : K) = -(𝟙 M) := by
  have h := SplitInvariant.coefficientScalar_add M (-1 : K) 1
  rw [neg_add_cancel, SplitInvariant.coefficientScalar_zero, coefficientScalar_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

variable {U : X.ProEt} (a : ℤˣ →* Aut U)
  {C : Type w} [Category.{w'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v}}
  (T : SheafOfModules.{u} (coefficientRing X K) ⥤ SheafOfModules.{v} R) [T.Additive]

def additiveQuadraticReflection :
    T.obj (coveringModule (coefficientRing X K) U) ⟶
      T.obj (coveringModule (coefficientRing X K) U) :=
  T.map (coveringGroupAction (coefficientRing X K) U a (-1)).hom

theorem additiveQuadratic_twist_neg_one :
    T.map (characterCoveringAction a (quadraticSignCharacter K) (-1)).hom =
      -additiveQuadraticReflection a T := by
  change T.map ((coveringGroupAction (coefficientRing X K) U a (-1)).hom ≫
    coefficientScalar _ (quadraticSignCharacter K (-1) : K)) = _
  rw [quadraticSignCharacter_neg_one, splitCoefficientScalar_neg_one, T.map_comp,
    T.map_neg, T.map_id, Preadditive.comp_neg, Category.comp_id]
  rfl

theorem additiveQuadratic_fixed_iff {N : SheafOfModules.{v} R}
    (t : N ⟶ T.obj (coveringModule (coefficientRing X K) U)) :
    (∀ g : ℤˣ, t ≫ T.map (characterCoveringAction a (quadraticSignCharacter K) g).hom = t) ↔
      t ≫ additiveQuadraticReflection a T = -t := by
  constructor
  · intro h
    have hn := h (-1)
    rw [additiveQuadratic_twist_neg_one, Preadditive.comp_neg] at hn
    exact neg_eq_iff_eq_neg.mp hn
  · intro h g
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [map_one]
      change t ≫ T.map (𝟙 _) = t
      rw [T.map_id, Category.comp_id]
    · rw [additiveQuadratic_twist_neg_one, Preadditive.comp_neg, h, neg_neg]

/-- The character summand is precisely the kernel of reflection plus identity
after applying the additive functor. This includes higher cohomology. -/
def additiveQuadraticSummandKernelIso :
    additiveCharacterSummand a (quadraticSignCharacter K) T ≅
      kernel (additiveQuadraticReflection a T + 𝟙 _) := by
  let ι := additiveCharacterSummandι a (quadraticSignCharacter K) T
  have hι : ι ≫ additiveQuadraticReflection a T = -ι := by
    apply (additiveQuadratic_fixed_iff a T ι).mp
    intro g
    exact invariantSheafι_fixed
      (additiveTransportAction (characterCoveringAction a (quadraticSignCharacter K)) T) g
  let f := kernel.lift (additiveQuadraticReflection a T + 𝟙 _) ι (by
    rw [Preadditive.comp_add, Category.comp_id, hι, neg_add_cancel])
  let k := kernel.ι (additiveQuadraticReflection a T + 𝟙 _)
  have hk : k ≫ additiveQuadraticReflection a T = -k := by
    apply eq_neg_of_add_eq_zero_left
    have hh := kernel.condition (additiveQuadraticReflection a T + 𝟙 _)
    rw [Preadditive.comp_add, Category.comp_id] at hh
    exact hh
  let g := invariantSheafLift
    (additiveTransportAction (characterCoveringAction a (quadraticSignCharacter K)) T)
    k (fun d => (additiveQuadratic_fixed_iff a T k).mpr hk d)
  refine ⟨f, g, ?_, ?_⟩
  · apply invariantSheaf_hom_ext
      (additiveTransportAction (characterCoveringAction a (quadraticSignCharacter K)) T)
    change (f ≫ g) ≫ ι = 𝟙 _ ≫ ι
    rw [Category.assoc]
    change f ≫ (g ≫ invariantSheafι _) = _
    rw [invariantSheafLift_ι, Category.id_comp]
    exact kernel.lift_ι _ _ _
  · apply (cancel_mono k).mp
    change (g ≫ f) ≫ k = 𝟙 _ ≫ k
    rw [Category.assoc]
    change g ≫ (f ≫ kernel.ι _) = _
    rw [kernel.lift_ι, Category.id_comp]
    exact invariantSheafLift_ι _ _ _

def quadraticCharacterAdditiveKernelIso :
    T.obj (characterSheaf a (quadraticSignCharacter K)) ≅
      kernel (additiveQuadraticReflection a T + 𝟙 _) :=
  characterSheafAdditiveIso a (quadraticSignCharacter K) T ≪≫
    additiveQuadraticSummandKernelIso a T

end Ladic
