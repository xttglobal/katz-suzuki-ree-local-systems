/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! A functor that intertwines two natural endomorphisms of the identity
also intertwines them on its right-derived functors. -/
noncomputable section
namespace Katz.DerivedCenter
open CategoryTheory
universe u v w t
set_option autoImplicit false

theorem onHomology {D : Type w} [Category.{t} D] [Abelian D]
    (σ : 𝟭 D ⟶ 𝟭 D) {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex D c) (φ : K ⟶ K)
    (h : ∀ i, φ.f i = σ.app (K.X i)) (i : ι) :
    HomologicalComplex.homologyMap φ i = σ.app (K.homology i) := by
  have hcycles : HomologicalComplex.cyclesMap φ i = σ.app (K.cycles i) := by
    apply (cancel_mono (K.iCycles i)).mp
    rw [HomologicalComplex.cyclesMap_i, h]
    exact σ.naturality (K.iCycles i)
  apply (cancel_epi (K.homologyπ i)).mp
  rw [HomologicalComplex.homologyπ_naturality, hcycles]
  exact (σ.naturality (K.homologyπ i)).symm

theorem onRightDerived {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
    {D : Type w} [Category.{t} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (τ : 𝟭 C ⟶ 𝟭 C) (σ : 𝟭 D ⟶ 𝟭 D) (h : ∀ M, F.map (τ.app M) = σ.app (F.obj M))
    (X : C) (n : ℕ) : (F.rightDerived n).map (τ.app X) = σ.app ((F.rightDerived n).obj X) := by
  let I := injectiveResolution X
  let φ : I.cocomplex ⟶ I.cocomplex :=
    { f := fun i => τ.app (I.cocomplex.X i)
      comm' := fun i j _ => (τ.naturality (I.cocomplex.d i j)).symm }
  have hc : I.ι.f 0 ≫ φ.f 0 = τ.app X ≫ I.ι.f 0 := τ.naturality (I.ι.f 0)
  let J := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e := I.isoRightDerivedObj F n
  have hh : HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) n =
      σ.app (J.homology n) := onHomology σ J _ (fun i => h _) n
  apply (cancel_mono e.hom).mp
  exact (InjectiveResolution.isoRightDerivedObj_hom_naturality (τ.app X) I I φ hc F n).trans
    ((congrArg (fun g => e.hom ≫ g) hh).trans (σ.naturality e.hom))

end Katz.DerivedCenter
