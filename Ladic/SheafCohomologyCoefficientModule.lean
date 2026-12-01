/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveFunctorScalarModule
public import Ladic.SheafCohomologyRepresentableSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris

/-! Scalar structures on Ext-defined local sheaf cohomology, from
coefficient endomorphisms. Restriction and the Mayer–Vietoris boundary
are linear by associativity of Yoneda products. -/

@[expose] public noncomputable section
universe w v u t
namespace Ladic
open CategoryTheory CategoryTheory.Abelian Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  {R : Type t} [Semiring R] (F : Sheaf J AddCommGrpCat.{v})
  (ρ : R →+* End F)

abbrev sheafCohomologyCoefficientModule (n : ℕ) (U : C) : Module R (F.H' n U) :=
  additiveFunctorScalarModule (extFunctorObj (freeAbelianRepresentableSheaf J U) n) F ρ

theorem sheafCohomologyCoefficient_smul (n : ℕ) (U : C) (r : R) (x : F.H' n U) :
    letI := sheafCohomologyCoefficientModule F ρ n U
    r • x = x.comp (Ext.mk₀ (ρ r)) (add_zero n) := rfl

theorem sheafCohomologyCoefficient_restrict_smul (n : ℕ) {U V : C}
    (i : U ⟶ V) (r : R) (x : F.H' n V) :
    letI := sheafCohomologyCoefficientModule F ρ n U
    letI := sheafCohomologyCoefficientModule F ρ n V
    (F.cohomologyPresheaf n).map i.op (r • x) =
      r • (F.cohomologyPresheaf n).map i.op x := by
  dsimp only
  exact (Ext.comp_assoc_of_third_deg_zero
    (Ext.mk₀ ((freeAbelianRepresentableFunctor J).map i)) x (Ext.mk₀ (ρ r))
    (zero_add n)).symm

def sheafCohomologyCoefficientRestriction (n : ℕ) {U V : C} (i : U ⟶ V) :
    letI := sheafCohomologyCoefficientModule F ρ n U
    letI := sheafCohomologyCoefficientModule F ρ n V
    F.H' n V →ₗ[R] F.H' n U :=
  letI := sheafCohomologyCoefficientModule F ρ n U
  letI := sheafCohomologyCoefficientModule F ρ n V
  { (F.cohomologyPresheaf n).map i.op |>.hom with
    map_smul' r x := sheafCohomologyCoefficient_restrict_smul F ρ n i r x }

theorem sheafCohomologyRepresentableZeroEquiv_smul (U : C) (r : R) (x : F.H' 0 U) :
    letI := sheafCohomologyCoefficientModule F ρ 0 U
    sheafCohomologyRepresentableZeroEquiv J F U (r • x) =
      (ρ r).hom.app (op U) (sheafCohomologyRepresentableZeroEquiv J F U x) := by
  dsimp only
  obtain ⟨a, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  change freeAbelianRepresentableSheaf J U ⟶ F at a
  change sheafCohomologyRepresentableZeroEquiv J F U
      ((Ext.mk₀ a).comp (Ext.mk₀ (ρ r)) (add_zero 0)) =
    (ρ r).hom.app (op U) (sheafCohomologyRepresentableZeroEquiv J F U (Ext.mk₀ a))
  rw [Ext.mk₀_comp_mk₀, sheafCohomologyRepresentableZeroEquiv_mk₀,
    sheafCohomologyRepresentableZeroEquiv_mk₀]
  exact freeAbelianRepresentableHomAddEquiv_naturality J U (ρ r) a

variable [HasWeakSheafify J (Type v)] (S : J.MayerVietorisSquare)

theorem mayerVietoris_boundary_smul (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (r : R) (x : F.H' n₀ S.X₁) :
    letI := sheafCohomologyCoefficientModule F ρ n₀ S.X₁
    letI := sheafCohomologyCoefficientModule F ρ n₁ S.X₄
    S.δ F n₀ n₁ h (r • x) = r • S.δ F n₀ n₁ h x := by
  dsimp only
  exact (Ext.comp_assoc_of_third_deg_zero S.shortComplex_shortExact.extClass x
    (Ext.mk₀ (ρ r)) (by omega)).symm

def mayerVietorisBoundaryLinearMap (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    letI := sheafCohomologyCoefficientModule F ρ n₀ S.X₁
    letI := sheafCohomologyCoefficientModule F ρ n₁ S.X₄
    F.H' n₀ S.X₁ →ₗ[R] F.H' n₁ S.X₄ :=
  letI := sheafCohomologyCoefficientModule F ρ n₀ S.X₁
  letI := sheafCohomologyCoefficientModule F ρ n₁ S.X₄
  { (S.δ F n₀ n₁ h).hom with
    map_smul' r x := mayerVietoris_boundary_smul F ρ S n₀ n₁ h r x }

end Ladic
