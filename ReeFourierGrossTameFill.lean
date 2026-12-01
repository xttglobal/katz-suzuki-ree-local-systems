/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOrbitTameGeometry

/-! Invoke the finite tame power filling theorem on the real Ree torsor
and the orbit-normalized affine line. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private abbrev k (n : ℕ) := LaurentTower.Constants n

def reeOrbitAffineChart {n : ℕ} (hn : 1 ≤ n) : affineParameter (k n) ⟶ gluedBaseScheme n :=
  affineBaseToGlued n ≫ (originalOrbitBranchNormalizedCurve hn).inv

instance reeOrbitAffineChart_open {n : ℕ} (hn : 1 ≤ n) : IsOpenImmersion (reeOrbitAffineChart hn) :=
  inferInstanceAs (IsOpenImmersion (affineBaseToGlued n ≫ (originalOrbitBranchNormalizedCurve hn).inv))

private theorem reeOrbitAffineChart_over {n : ℕ} (hn : 1 ≤ n) :
    reeOrbitAffineChart hn ≫ baseStructure n = Spec.map (CommRingCat.ofHom
      (algebraMap (k n) (Polynomial (k n)))) := by
  let E := originalOrbitBranchNormalizedCurve hn
  have hE : E.inv ≫ baseStructure n = baseStructure n :=
    (congrArg (fun p => E.inv ≫ p) (originalOrbitBranchNormalizedCurve_constants hn).symm).trans
      (E.inv_hom_id_assoc _)
  unfold reeOrbitAffineChart
  rw [Category.assoc, hE, affineBase_structure]
  rfl

private theorem reeOrbitAffineChart_openFactor {n : ℕ} (hn : 1 ≤ n) :
    (originalOrbitBranchGmIso hn).hom ≫ multiplicativeLineInclusion (k n) ≫ reeOrbitAffineChart hn =
      (reeFreeBaseOpen n).ι := by
  unfold reeOrbitAffineChart
  rw [← Category.assoc (multiplicativeLineInclusion (k n)), ← reeStandardGm_factor,
    ← Category.assoc, originalOrbitBranchGmIso_fac hn, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

private theorem reeOrbitAffineChart_tameExp {n : ℕ} (hn : 1 ≤ n)
    (p : Spec (.of (k n)) ⟶ gluedScheme n) :
    reeQuotientCurve n (p (IsLocalRing.closedPoint (k n))) =
      reeOrbitAffineChart hn (affineParameterZero (k n)) →
    ∀ g : ReeMatrixGroup n, p ≫ (matrixCurveAction n g).hom = p → g ^ e n = 1 := by
  intro hp g hg
  let E := originalOrbitBranchNormalizedCurve hn
  have jE : reeOrbitAffineChart hn ≫ E.hom = affineBaseToGlued n := by
    change (affineBaseToGlued n ≫ E.inv) ≫ E.hom = _
    rw [Category.assoc, E.inv_hom_id, Category.comp_id]
  have hz := (congrArg E.hom hp).trans
    ((congrArg (fun f : affineParameter (k n) ⟶ gluedBaseScheme n => f (affineParameterZero (k n))) jE).trans
      (reeOrbitAffine_zero n))
  exact reeOrbitNormalized_tamePower hn p hz ⟨g, hg⟩

private theorem reeOrbitTameDeck_extension (n : ℕ) (g : ReeMatrixGroup n) :
    (((reeFreeFiniteEtaleDeckAction n g).hom.left ≫ (Iso.refl (reeFreeFiniteEtaleObject n).left).hom)
      ≫ (reeFreeSourceOpen n).ι) =
    (((Iso.refl (reeFreeFiniteEtaleObject n).left).hom ≫ (reeFreeSourceOpen n).ι)
      ≫ (matrixCurveAction n g).hom) := by
  change (reeFreeActionHom n g ≫ 𝟙 _) ≫ (reeFreeSourceOpen n).ι =
    (𝟙 _ ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n g).hom
  rw [Category.comp_id, Category.id_comp]
  exact reeFreeActionHom_fac n g

variable {n : ℕ} (hn : 1 ≤ n)
variable (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)

/-- The geometric finite Gross representation on the exact degree-e
Kummer pullback extends to the affine line. The order and tame character
of the single filled branch are proved on the original proper curve. -/
theorem reeOrbitTameFill (std : FiniteTamePowerFilling) :
    ∃ a : FiniteEtaleFundamentalGroup (x ≫ multiplicativeLineInclusion (k n)) →* ReeMatrixGroup n,
      a.comp (finiteEtaleBaseChangeFundamentalGroupMap (multiplicativeLineInclusion (k n)) x) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x hx) := by
  have he : (e n : k n) ≠ 0 := by
    have h := natCast_of_mod_three (k := k n) (e_mod_three n)
    rw [h]
    exact one_ne_zero
  exact std (reeQuotientCurve n) (equationStructure n) (baseStructure n)
    (reeQuotientCurve_over_constants n) (gluedScheme_regular_stalk n)
    (reeOrbitAffineChart hn) (reeOrbitAffineChart_over hn) (reeFreeBaseOpen n)
    (originalOrbitBranchGmIso hn) (reeOrbitAffineChart_openFactor hn)
    (reeFreeFiniteEtaleObject n) (Iso.refl _) (Category.id_comp _)
    (matrixCurveAction n) (reeQuotientCurve_invariant n) (reeFreeFiniteEtaleDeckAction n)
    (reeOrbitTameDeck_extension n)
    (reeFreeGroupPoint n) (reeFreeFiberPoint n (reeFreeGenericPoint n))
    (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n)) (e n) (e_pos n) he
    (fun p _ => reeOrbitAffineChart_tameExp hn p) x hx

end Ree.RationalEquationField
