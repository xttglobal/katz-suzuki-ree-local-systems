/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveGlobalFunctionsAlgebra
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public noncomputable section

/-! Global regular functions on the two-chart curve are constants. The
structural map supplies the constants; the scheme pushout and the
previously proved intersection of chart rings prove surjectivity. This is
the classical constants calculation, with no cohomology comparison or
properness assertion used as a hypothesis. -/

namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K : Type} [Field K] [CharP K 3]

/-- Constants in the global-section ring, via the structural map. -/
def gluedCurve_globalConstant (n : ℕ) (s : K) (hs : s ≠ 0) :
    K →+* Γ(gluedCurve n s hs, ⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ (gluedStructure n s hs).appTop).hom

private theorem gluedCurve_globalSection_ext (n : ℕ) (s : K) (hs : s ≠ 0)
    {z w : Γ(gluedCurve n s hs, ⊤)}
    (ha : (affineInclusion n s hs).appTop z = (affineInclusion n s hs).appTop w)
    (hb : (infinityInclusion n s hs).appTop z =
      (infinityInclusion n s hs).appTop w) : z = w := by
  have h := (Scheme.Γ ⋙ forget CommRingCat).map_isPullback
    (IsPushout.of_hasPushout (toAffine n s) (toInfinity n s hs)).op
  exact Types.ext_of_isPullback h hb ha

private theorem chart_globalSections_compatible (n : ℕ) (s : K) (hs : s ≠ 0)
    (z : Γ(gluedCurve n s hs, ⊤)) :
    affineOverlapMap n s
        ((Scheme.ΓSpecIso (.of (QuadraticLocalCurveAlgebra n s))).hom
          ((affineInclusion n s hs).appTop z)) =
      infinityOverlapMap n s hs
        ((Scheme.ΓSpecIso (.of (CoordinateAlgebra n s))).hom
          ((infinityInclusion n s hs).appTop z)) := by
  have h := congrArg
    (fun f : overlap n s ⟶ gluedCurve n s hs =>
      f.appTop ≫ (Scheme.ΓSpecIso (.of (OverlapAlgebra n s))).hom)
    (chartInclusions_agree n s hs)
  simp only [Scheme.Hom.comp_appTop, Category.assoc, toAffine, toInfinity] at h
  have ha := congrArg
    (fun f : Γ(Spec (.of (QuadraticLocalCurveAlgebra n s)), ⊤) ⟶
        CommRingCat.of (OverlapAlgebra n s) =>
      f ((affineInclusion n s hs).appTop z))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (affineOverlapMap n s)))
  have hb := congrArg
    (fun f : Γ(Spec (.of (CoordinateAlgebra n s)), ⊤) ⟶
        CommRingCat.of (OverlapAlgebra n s) =>
      f ((infinityInclusion n s hs).appTop z))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (infinityOverlapMap n s hs)))
  exact ha.symm.trans ((congrArg (fun f => f z) h).trans hb)

private theorem constant_affine_restriction (n : ℕ) (s : K) (hs : s ≠ 0) (c : K) :
    (Scheme.ΓSpecIso (.of (QuadraticLocalCurveAlgebra n s))).hom
        ((affineInclusion n s hs).appTop (gluedCurve_globalConstant n s hs c)) =
      algebraMap K (QuadraticLocalCurveAlgebra n s) c := by
  change (((Scheme.ΓSpecIso (.of K)).inv ≫ (gluedStructure n s hs).appTop ≫
    (affineInclusion n s hs).appTop ≫
    (Scheme.ΓSpecIso (.of (QuadraticLocalCurveAlgebra n s))).hom) c) = _
  rw [← Scheme.Hom.comp_appTop_assoc, affineInclusion_structure]
  change (((Scheme.ΓSpecIso (.of K)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap K[X]
      (QuadraticLocalCurveAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))).appTop ≫
    (Scheme.ΓSpecIso (.of (QuadraticLocalCurveAlgebra n s))).hom) c) = _
  simp only [Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, CommRingCat.comp_apply, CommRingCat.ofHom_apply]
  exact (IsScalarTower.algebraMap_apply K K[X]
    (QuadraticLocalCurveAlgebra n s) c).symm

private theorem constant_infinity_restriction (n : ℕ) (s : K) (hs : s ≠ 0) (c : K) :
    (Scheme.ΓSpecIso (.of (CoordinateAlgebra n s))).hom
        ((infinityInclusion n s hs).appTop (gluedCurve_globalConstant n s hs c)) =
      algebraMap K (CoordinateAlgebra n s) c := by
  change (((Scheme.ΓSpecIso (.of K)).inv ≫ (gluedStructure n s hs).appTop ≫
    (infinityInclusion n s hs).appTop ≫
    (Scheme.ΓSpecIso (.of (CoordinateAlgebra n s))).hom) c) = _
  rw [← Scheme.Hom.comp_appTop_assoc, infinityInclusion_structure]
  change (((Scheme.ΓSpecIso (.of K)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))).appTop ≫
    (Scheme.ΓSpecIso (.of (CoordinateAlgebra n s))).hom) c) = _
  simp only [Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, CommRingCat.comp_apply, CommRingCat.ofHom_apply]
  exact (IsScalarTower.algebraMap_apply K K[X] (CoordinateAlgebra n s) c).symm

/-- Every global regular function is the image of a scalar. -/
theorem gluedCurve_globalConstant_surjective (n : ℕ) (s : K) (hs : s ≠ 0) :
    Function.Surjective (gluedCurve_globalConstant n s hs) := by
  intro z
  obtain ⟨c, ha, hb⟩ := compatible_chart_sections_constant n s hs _ _
    (chart_globalSections_compatible n s hs z)
  refine ⟨c, gluedCurve_globalSection_ext n s hs ?_ ?_⟩
  · apply (Scheme.ΓSpecIso (.of (QuadraticLocalCurveAlgebra n s))).commRingCatIsoToRingEquiv.injective
    exact (constant_affine_restriction n s hs c).trans ha
  · apply (Scheme.ΓSpecIso (.of (CoordinateAlgebra n s))).commRingCatIsoToRingEquiv.injective
    exact (constant_infinity_restriction n s hs c).trans hb

theorem gluedCurve_globalConstant_injective (n : ℕ) (s : K) (hs : s ≠ 0) :
    Function.Injective (gluedCurve_globalConstant n s hs) := by
  intro c d h
  apply (algebraMap K (QuadraticLocalCurveAlgebra n s)).injective
  have he := congrArg (fun z =>
    (Scheme.ΓSpecIso (.of (QuadraticLocalCurveAlgebra n s))).hom
      ((affineInclusion n s hs).appTop z)) h
  exact (constant_affine_restriction n s hs c).symm.trans
    (he.trans (constant_affine_restriction n s hs d))

/-- The structural homomorphism is a ring equivalence onto Γ(C,O_C). -/
def gluedCurve_globalConstantsEquiv (n : ℕ) (s : K) (hs : s ≠ 0) :
    K ≃+* Γ(gluedCurve n s hs, ⊤) :=
  RingEquiv.ofBijective (gluedCurve_globalConstant n s hs)
    ⟨gluedCurve_globalConstant_injective n s hs,
      gluedCurve_globalConstant_surjective n s hs⟩

/-- Over an algebraically closed field, every global unit has an mth root. -/
theorem gluedCurve_globalUnits_exists_pow (n : ℕ) (s : K) (hs : s ≠ 0)
    [IsAlgClosed K] (m : ℕ) (hm : 0 < m)
    (a : Γ(gluedCurve n s hs, ⊤)ˣ) :
    ∃ b : Γ(gluedCurve n s hs, ⊤)ˣ, b ^ m = a := by
  let e := Units.mapEquiv (gluedCurve_globalConstantsEquiv n s hs).toMulEquiv
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((e.symm a : Kˣ) : K) hm
  have hr0 : r ≠ 0 := by
    intro hz
    have : ((e.symm a : Kˣ) : K) = 0 := by simpa [hz, hm.ne'] using hr.symm
    exact (e.symm a).ne_zero this
  refine ⟨e (Units.mk0 r hr0), ?_⟩
  have hu : (Units.mk0 r hr0) ^ m = e.symm a := by
    apply Units.ext
    simpa using hr
  rw [← map_pow, hu, e.apply_symm_apply]

end Ree.InfinityChart
