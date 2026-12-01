/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Category.Ring.Limits

@[expose] public section

/-! # Integral lisse sheaves on the pro-étale site

The coefficient ring has sections `C(U, Z_l)` and forgets to Mathlib's
`Scheme.ellAdicSheaf`. Lisse means local finite freeness on the pro-étale site,
with an explicit finite rank. The constant line is constructed; its cohomology
agrees with Mathlib's ell-adic cohomology.

This is the coefficient/local-triviality foundation. In particular this module
discharges none of the eleven `ReeData` fields by itself.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w w'
namespace Ladic

/-- The forgetful functor reflects even large limits: a limiting cone makes its
section type small. This avoids a spurious site-size restriction. -/
private theorem ringForgetReflects (J : Type w) [Category.{w'} J] :
    Limits.ReflectsLimitsOfShape J (forget RingCat.{v}) where
  reflectsLimit {F} := {
    reflects := fun {c} t => by
      letI : Small.{v} (F ⋙ forget RingCat.{v}).sections :=
        small_of_injective (Limits.Types.isLimitEquivSections t).symm.injective
      letI : Limits.PreservesLimit F (forget RingCat.{v}) :=
        Limits.preservesLimit_of_preserves_limit_cone (RingCat.limitConeIsLimit F)
          (Limits.Types.Small.limitConeIsLimit _)
      letI := Limits.reflectsLimit_of_reflectsIsomorphisms F (forget RingCat.{v})
      exact Limits.ReflectsLimit.reflects t }

private noncomputable instance :
    Limits.ReflectsLimitsOfSize.{w', w} (forget RingCat.{v}) where
  reflectsLimitsOfShape := ringForgetReflects _

/-- Continuous ring-valued functions, with restriction along scheme maps. -/
def continuousRingPresheaf (R : Type v) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] : Scheme.{u}ᵒᵖ ⥤ RingCat.{max u v} where
  obj U := RingCat.of C(U.unop, R)
  map f := RingCat.ofHom {
    toFun := fun g => g.comp f.unop.base.hom
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

lemma continuousRingPresheaf_isSheaf (R : Type v) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    Presheaf.IsSheaf Scheme.fpqcTopology.{u} (continuousRingPresheaf R) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget RingCat.{max u v})
  exact isSheaf_fpqcTopology_continuousMapPresheaf R

/-- The pro-étale sheaf of continuous functions with values in a topological ring. -/
noncomputable def coefficientRing (X : Scheme.{u}) (R : Type v) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : Sheaf (Scheme.ProEt.topology X) RingCat.{max u v} :=
  ((Scheme.ProEt.forget X ⋙ Over.forget _).sheafPushforwardContinuous _ _
    proetaleTopology).obj
    ⟨continuousRingPresheaf R, .of_le proetaleTopology_le_fpqcTopology
      (continuousRingPresheaf_isSheaf R)⟩

/-- Integral ell-adic coefficients with their multiplication. -/
noncomputable abbrev integralCoefficients (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :=
  coefficientRing X (ℤ_[ℓ])

/-- Forgetting multiplication gives exactly mathlib's ell-adic coefficient sheaf. -/
noncomputable def integralCoefficientsForgetIso (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    (sheafCompose _ (forget₂ RingCat AddCommGrpCat)).obj (integralCoefficients X ℓ) ≅
      X.ellAdicSheaf ℓ := Iso.refl _

open Limits

/-- A finite free coefficient sheaf, using a finite product of the rank-one module.
No sheafification or smallness assumption on the pro-étale site is required. -/
noncomputable abbrev finiteFree {C : Type w} [Category.{w'} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v}) (r : ℕ) :
    SheafOfModules.{v} R := ∏ᶜ fun _ : Fin r => SheafOfModules.unit R

/-- A sheaf of modules on the pro-étale site is lisse of rank `r` when it is
locally isomorphic to the finite free coefficient sheaf of that rank. This is
not an untopologized representation of an unspecified abstract group. -/
def IsLisseOfRank {X : Scheme.{u}} {R : Sheaf (ProEt.topology X) RingCat.{v}}
    (M : SheafOfModules.{v} R) (r : ℕ) : Prop :=
  ∃ (I : Type (u + 1)) (U : I → X.ProEt), (ProEt.topology X).CoversTop U ∧
    ∀ i, Nonempty (M.over (U i) ≅ finiteFree (R.over (U i)) r)

/-- Local triviality is invariant under a sheaf isomorphism. -/
theorem isLisseOfRank_of_iso {X : Scheme.{u}}
    {R : Sheaf (ProEt.topology X) RingCat.{v}} {M N : SheafOfModules.{v} R}
    (e : M ≅ N) {r : ℕ} (h : IsLisseOfRank M r) : IsLisseOfRank N r := by
  obtain ⟨I, U, hc, ht⟩ := h
  refine ⟨I, U, hc, fun i => ?_⟩
  obtain ⟨t⟩ := ht i
  exact ⟨((SheafOfModules.overFunctor R (U i)).mapIso e).symm ≪≫ t⟩

/-- A one-fold product is the coefficient module itself. -/
noncomputable def finiteFreeOneIso {C : Type w} [Category.{w'} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v}) :
    finiteFree R 1 ≅ SheafOfModules.unit R where
  hom := Pi.π _ 0
  inv := Pi.lift fun _ => 𝟙 _
  hom_inv_id := by
    apply Pi.hom_ext
    intro j
    have : j = 0 := Subsingleton.elim _ _
    subst j
    simp [Pi.lift_π]
  inv_hom_id := by simp [Pi.lift_π]

/-- The integral coefficient sheaf gives a lisse sheaf of rank one. -/
theorem integral_unit_isLisse (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    IsLisseOfRank (SheafOfModules.unit (integralCoefficients X ℓ)) 1 := by
  refine ⟨X.ProEt, id, ?_, fun U => ?_⟩
  · intro U
    apply GrothendieckTopology.covering_of_eq_top
    simp
  · exact ⟨(finiteFreeOneIso _).symm⟩

/-- Integral lisse sheaves on a specified scheme, with fixed finite rank. -/
structure LisseIntegralSheaf (X : Scheme.{u}) (ℓ r : ℕ) [Fact ℓ.Prime] where
  moduleSheaf : SheafOfModules.{u} (integralCoefficients X ℓ)
  lisse : IsLisseOfRank moduleSheaf r

/-- The constant rank-one integral local system. -/
noncomputable def trivialIntegralLine (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    LisseIntegralSheaf X ℓ 1 :=
  ⟨SheafOfModules.unit (integralCoefficients X ℓ), integral_unit_isLisse X ℓ⟩

/-- Pro-étale cohomology with coefficients in the constructed lisse sheaf.
As in mathlib, the universe lift is required for the large pro-étale site. -/
def LisseIntegralSheaf.Cohomology {X : Scheme.{u}} {ℓ r : ℕ} [Fact ℓ.Prime]
    (F : LisseIntegralSheaf X ℓ r) (i : ℕ) : Type (u + 1) :=
  ((sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj
    ((SheafOfModules.toSheaf _).obj F.moduleSheaf)).H i

noncomputable instance {X : Scheme.{u}} {ℓ r : ℕ} [Fact ℓ.Prime]
    (F : LisseIntegralSheaf X ℓ r) (i : ℕ) : AddCommGroup (F.Cohomology i) :=
  inferInstanceAs <| AddCommGroup <|
    ((sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).obj
      ((SheafOfModules.toSheaf _).obj F.moduleSheaf)).H i

/-- The constant integral line recovers the Mathlib ell-adic cohomology, not a
second named invariant. -/
noncomputable def trivialIntegralLineCohomologyEquiv
    (X : Scheme.{u}) (ℓ i : ℕ) [Fact ℓ.Prime] :
    (trivialIntegralLine X ℓ).Cohomology i ≃+ X.EllAdicCohomology ℓ i :=
  AddEquiv.refl _

end Ladic
