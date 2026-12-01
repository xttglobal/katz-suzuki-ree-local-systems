/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteInvariantSplitting

@[expose] public noncomputable section

/-! Finite averaging commutes with every additive functor. In particular,
no exactness or finite-limit preservation is needed for a cohomology functor.
This is the standard split-idempotent argument in characteristic zero. -/

open CategoryTheory Limits AlgebraicGeometry
universe u v w w' z
namespace Ladic
open SplitInvariant
variable {X : Scheme.{u}} {K : Type u} [Field K] [CharZero K]
  [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type z} [Group G] [Fintype G]
  {M : SheafOfModules.{u} (coefficientRing X K)} (ρ : G →* Aut M)
  {D : Type w} [Category.{v} D] [Preadditive D]
  (F : SheafOfModules.{u} (coefficientRing X K) ⥤ D) [F.Additive]

/-- A fixed morphism is unchanged by the transported averaging operator. -/
theorem additiveInvariantAverage_fixed {N : D} (t : N ⟶ F.obj M)
    (ht : ∀ g, t ≫ F.map (ρ g).hom = t) :
    t ≫ F.map (invariantAverage ρ) = t := by
  have hc : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [invariantAverage, F.map_comp, ← Category.assoc, F.map_sum, Preadditive.comp_sum]
  simp only [ht, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card G • t = t ≫ F.map (coefficientScalar M (Fintype.card G : K)) by
    rw [coefficientScalar_natCast, F.map_nsmul, F.map_id,
      Preadditive.comp_nsmul, Category.comp_id]]
  rw [Category.assoc, ← F.map_comp, ← coefficientScalar_mul, mul_inv_cancel₀ hc,
    coefficientScalar_one, F.map_id, Category.comp_id]

/-- Explicit factorization through the transported invariant object. -/
def additiveInvariantLift {N : D} (t : N ⟶ F.obj M)
    (_ht : ∀ g, t ≫ F.map (ρ g).hom = t) : N ⟶ F.obj (invariantSheaf ρ) :=
  t ≫ F.map (invariantSheafRetraction ρ)

@[reassoc (attr := simp)]
theorem additiveInvariantLift_ι {N : D} (t : N ⟶ F.obj M)
    (ht : ∀ g, t ≫ F.map (ρ g).hom = t) :
    additiveInvariantLift ρ F t ht ≫ F.map (invariantSheafι ρ) = t := by
  rw [additiveInvariantLift, Category.assoc, ← F.map_comp, invariantSheafRetraction_ι]
  exact additiveInvariantAverage_fixed ρ F t ht

/-- The transported object has the universal property of invariants. -/
def additiveInvariantHomEquiv (N : D) :
    (N ⟶ F.obj (invariantSheaf ρ)) ≃
      {t : N ⟶ F.obj M // ∀ g, t ≫ F.map (ρ g).hom = t} where
  toFun f := ⟨f ≫ F.map (invariantSheafι ρ), fun g => by
    rw [Category.assoc, ← F.map_comp, invariantSheafι_fixed]⟩
  invFun t := additiveInvariantLift ρ F t.val t.property
  left_inv f := by
    change (f ≫ F.map (invariantSheafι ρ)) ≫ F.map (invariantSheafRetraction ρ) = f
    rw [Category.assoc, ← F.map_comp, invariantSheafι_retraction, F.map_id, Category.comp_id]
  right_inv t := Subtype.ext (additiveInvariantLift_ι ρ F t.val t.property)

def additiveTransportAction : G →* Aut (F.obj M) :=
  (Functor.mapAut M F).comp ρ

section SheafTarget
variable {C : Type w} [Category.{w'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v}}
  (T : SheafOfModules.{u} (coefficientRing X K) ⥤ SheafOfModules.{v} R) [T.Additive]

def invariantSheafAdditiveComparison :
    T.obj (invariantSheaf ρ) ⟶ invariantSheaf (additiveTransportAction ρ T) :=
  invariantSheafLift _ (T.map (invariantSheafι ρ)) (fun g => by
    change T.map (invariantSheafι ρ) ≫ T.map (ρ g).hom = _
    rw [← T.map_comp, invariantSheafι_fixed])

@[reassoc (attr := simp)]
theorem invariantSheafAdditiveComparison_ι :
    invariantSheafAdditiveComparison ρ T ≫ invariantSheafι (additiveTransportAction ρ T) =
      T.map (invariantSheafι ρ) := invariantSheafLift_ι _ _ _

/-- Finite invariant coefficient sheaves commute with any additive functor
to a sheaf-of-modules category, including every specified higher direct image. -/
def invariantSheafAdditiveIso :
    T.obj (invariantSheaf ρ) ≅ invariantSheaf (additiveTransportAction ρ T) where
  hom := invariantSheafAdditiveComparison ρ T
  inv := invariantSheafι (additiveTransportAction ρ T) ≫ T.map (invariantSheafRetraction ρ)
  hom_inv_id := by
    rw [← Category.assoc, invariantSheafAdditiveComparison_ι, ← T.map_comp,
      invariantSheafι_retraction, T.map_id]
  inv_hom_id := by
    apply invariantSheaf_hom_ext (additiveTransportAction ρ T)
    rw [Category.assoc, invariantSheafAdditiveComparison_ι,
      Category.assoc, ← T.map_comp, invariantSheafRetraction_ι, Category.id_comp]
    apply additiveInvariantAverage_fixed ρ T
    intro g
    exact invariantSheafι_fixed (additiveTransportAction ρ T) g

end SheafTarget

end Ladic
