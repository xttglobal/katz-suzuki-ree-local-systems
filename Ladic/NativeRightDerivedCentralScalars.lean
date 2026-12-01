/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeComplexHomologyScalars
import Mathlib.CategoryTheory.Abelian.RightDerived

/-! A central scalar endomorphism of the coefficient category acts on
derived global sections by the target scalar. The proof computes the map
on an injective resolution, without transporting the target module
structure through a cohomology equivalence. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : Type w} [Semiring R]
  {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type*} [Category* D] [Abelian D] [CategoryTheory.Linear R D]

theorem nativeRightDerivedCentralScalar (F : C ⥤ D) [F.Additive]
    (τ : 𝟭 C ⟶ 𝟭 C) (a : R)
    (hτ : ∀ Y : C, F.map (τ.app Y) = a • 𝟙 (F.obj Y))
    (X : C) (n : ℕ) :
    (F.rightDerived n).map (τ.app X) = a • 𝟙 ((F.rightDerived n).obj X) := by
  let t : X ⟶ X := τ.app X
  let I := injectiveResolution X
  let φ : I.cocomplex ⟶ I.cocomplex :=
    { f := fun i => τ.app (I.cocomplex.X i)
      comm' := fun i j _ => (τ.naturality (I.cocomplex.d i j)).symm }
  have hc : I.ι.f 0 ≫ φ.f 0 = t ≫ I.ι.f 0 := τ.naturality (I.ι.f 0)
  let J := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let E : (F.rightDerived n).obj X ≅ J.homology n := I.isoRightDerivedObj F n
  have hφ : (F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ =
      a • 𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) := by
    ext i
    exact hτ (I.cocomplex.X i)
  have hh : (F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).map φ =
        a • 𝟙 (J.homology n) := by
    change HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n = a • 𝟙 (J.homology n)
    rw [hφ, nativeComplexHomology_map_smul, HomologicalComplex.homologyMap_id]
  have he : (F.rightDerived n).map t ≫ E.hom = E.hom ≫ (a • 𝟙 (J.homology n)) :=
    (InjectiveResolution.isoRightDerivedObj_hom_naturality t I I φ hc F n).trans
      (congrArg (fun h => E.hom ≫ h) hh)
  change (F.rightDerived n).map t = a • 𝟙 ((F.rightDerived n).obj X)
  apply (cancel_mono E.hom).mp
  calc
    _ = E.hom ≫ (a • 𝟙 (J.homology n)) := he
    _ = a • E.hom := by rw [CategoryTheory.Linear.comp_smul, Category.comp_id]
    _ = (a • 𝟙 ((F.rightDerived n).obj X)) ≫ E.hom := by
      rw [CategoryTheory.Linear.smul_comp, Category.id_comp]

end Ladic
