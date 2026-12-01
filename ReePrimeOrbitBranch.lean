/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrimeOrbitSum
import Ree.OriginalReeOrbitSumTameValue
import Ree.OriginalEquationQFrobeniusTameBranch

/-! Prime-field descent of the tame value in the original orbit-sum coordinate. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev orbitCover (n : ℕ) := reeQuotientCurve n ≫ (originalReeOrbitSumCoordinateCurve n).hom

private theorem primeBase_exists (n : ℕ) :
    ∃ E : gluedBaseScheme n ≅ gluedBaseScheme n,
      baseGenericPoint n ≫ E.hom = Spec.map (CommRingCat.ofHom
        (originalEquationCoefficientBaseAut n (primeConstants n)).toRingHom) ≫ baseGenericPoint n ∧
      E.hom ≫ baseStructure n = baseStructure n ≫ Spec.map (CommRingCat.ofHom (primeConstants n).toRingHom) := by
  let a := primeConstants n
  let b := originalEquationCoefficientBaseAut n a
  apply Ladic.proper_identifiedGenericIso_semilinear_extends (baseStructure n)
    (gluedBaseScheme_stalk_valuationRing n) (baseGenericIso n)
    (Scheme.Spec.mapIso b.toCommRingCatIso.op) (Scheme.Spec.mapIso a.toCommRingCatIso.op)
  change Spec.map (CommRingCat.ofHom b.toRingHom) ≫ (baseGenericPoint n ≫ baseStructure n) =
    (baseGenericPoint n ≫ baseStructure n) ≫ Spec.map (CommRingCat.ofHom a.toRingHom)
  rw [baseGenericPoint_constants]
  change (Spec.map (CommRingCat.ofHom b.toRingHom) : Spec (.of (Base n)) ⟶ Spec (.of (Base n))) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) :
      Spec (.of (Base n)) ⟶ Spec (.of (LaurentTower.Constants n))) =
    (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) :
      Spec (.of (Base n)) ⟶ Spec (.of (LaurentTower.Constants n))) ≫
    Spec.map (CommRingCat.ofHom a.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact originalEquationCoefficientBaseAut_constant n a

def primeOrbitBaseCurve (n : ℕ) := (primeBase_exists n).choose

private theorem primeBase_generic (n : ℕ) : baseGenericPoint n ≫ (primeOrbitBaseCurve n).hom =
    Spec.map (CommRingCat.ofHom (originalEquationCoefficientBaseAut n (primeConstants n)).toRingHom) ≫
      baseGenericPoint n := (primeBase_exists n).choose_spec.1

private theorem primeEmbedding (n : ℕ) (z : Base n) :
    primeEquation n (originalReeOrbitSumFieldEmbedding n z) =
      originalReeOrbitSumFieldEmbedding n (originalEquationCoefficientBaseAut n (primeConstants n) z) := by
  let a := primeConstants n
  let i := originalReeOrbitSumFieldEmbedding n
  let b := originalEquationCoefficientBaseAut n a
  let f := primeEquation n
  have p : (f.toRingHom.comp i.toRingHom).comp (algebraMap (PolynomialBase n) (Base n)) =
      (i.toRingHom.comp b.toRingHom).comp (algebraMap (PolynomialBase n) (Base n)) := by
    apply Polynomial.ringHom_ext
    · intro c
      change f (i (algebraMap _ _ (C c))) = i (b (algebraMap _ _ (C c)))
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, originalEquationCoefficientBaseAut_constant,
        i.commutes, i.commutes]
      exact originalEquationConstantSemilinear_constant n _ _
    · change f (i (algebraMap _ _ X)) = i (b (algebraMap _ _ X))
      rw [RatFunc.algebraMap_X, originalEquationCoefficientBaseAut_X, originalReeOrbitSumFieldEmbedding_X]
      exact primeEquation_orbitSum n
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (PolynomialBase n)) p) z

theorem primeOrbitCover_equivariant (n : ℕ) :
    (primeEquationCurve n).hom ≫ orbitCover n = orbitCover n ≫ (primeOrbitBaseCurve n).hom := by
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (equationGenericIso n).hom).mp
  change equationGenericPoint n ≫ ((primeEquationCurve n).hom ≫ orbitCover n) =
    equationGenericPoint n ≫ (orbitCover n ≫ (primeOrbitBaseCurve n).hom)
  rw [← Category.assoc, originalEquationSemilinearCurve_generic, Category.assoc,
    show equationGenericPoint n ≫ orbitCover n = _ from originalReeOrbitSumCoordinateCurve_generic n,
    ← Category.assoc (equationGenericPoint n) (orbitCover n), originalReeOrbitSumCoordinateCurve_generic,
    Category.assoc, primeBase_generic, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact primeEmbedding n

private theorem primeCurve_matrix (n : ℕ) (g : ReeMatrixGroup n) :
    (primeEquationCurve n).hom ≫ (matrixCurveAction n g).hom =
      (matrixCurveAction n (actualReeMatrixFrobenius n g)).hom ≫ (primeEquationCurve n).hom := by
  apply Ladic.hom_eq_of_iso_generic_eq (equationGenericIso n)
  change equationGenericPoint n ≫ ((primeEquationCurve n).hom ≫ _) =
    equationGenericPoint n ≫ (_ ≫ (primeEquationCurve n).hom)
  rw [← Category.assoc, originalEquationSemilinearCurve_generic, Category.assoc, matrixCurveAction_generic,
    ← Category.assoc (equationGenericPoint n) (matrixCurveAction n _).hom, matrixCurveAction_generic,
    Category.assoc, originalEquationSemilinearCurve_generic, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  have hx := primeEquation_matrix n g⁻¹ x
  rw [map_inv, map_inv, map_inv] at hx
  exact hx

private theorem movesEqualizer {X : Scheme} (s A B : X ⟶ X) (square : s ≫ A = B ≫ s)
    {x : X} (hx : x ∈ Set.range (equalizer.ι B (𝟙 X))) :
    s x ∈ Set.range (equalizer.ι A (𝟙 X)) := by
  obtain ⟨z, rfl⟩ := hx
  let u := equalizer.ι B (𝟙 X)
  let p := u ≫ s
  have hc : u ≫ B = u := by
    exact (equalizer.condition _ _).trans (Category.comp_id _)
  have hp : p ≫ A = p ≫ 𝟙 X := by
    change (u ≫ _) ≫ _ = (u ≫ _) ≫ _
    rw [Category.assoc, square, ← Category.assoc, hc, Category.comp_id]
  exact ⟨(equalizer.lift p hp) z, congrArg (fun f : equalizer B (𝟙 X) ⟶ X => f z) (equalizer.lift_ι p hp)⟩

private theorem primeCurve_fixedLocus (n : ℕ) (g : ReeMatrixGroup n)
    {x : gluedScheme n} (hx : x ∈ reeFixedLocus n (actualReeMatrixFrobenius n g)) :
    (primeEquationCurve n).hom x ∈ reeFixedLocus n g :=
  movesEqualizer _ _ _ (primeCurve_matrix n g) hx

private theorem primeBase_polynomial (n : ℕ) (p : PolynomialBase n) :
    originalEquationCoefficientBaseAut n (primeConstants n) (algebraMap (PolynomialBase n) (Base n) p) =
      algebraMap (PolynomialBase n) (Base n) (p.map (primeConstants n).toRingHom) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := Base n) (L := Base n)
    (Polynomial.mapEquiv (primeConstants n)) p

private theorem primeBase_polySquare (n : ℕ) :
    CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n)) ≫
      CommRingCat.ofHom (originalEquationCoefficientBaseAut n (primeConstants n)).toRingHom =
    CommRingCat.ofHom (mapRingHom (primeConstants n).toRingHom) ≫
      CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n)) := by
  apply CommRingCat.hom_ext
  exact RingHom.ext (primeBase_polynomial n)

private theorem primeBase_affine (n : ℕ) :
    affineBaseToGlued n ≫ (primeOrbitBaseCurve n).hom =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (primeConstants n).toRingHom)) ≫ affineBaseToGlued n := by
  apply affineFractionGenericHom_ext (K := Base n)
  change Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
    (affineBaseToGlued n ≫ _) = Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫ _
  rw [← Category.assoc, ← baseGenericPoint_chart, primeBase_generic, baseGenericPoint_chart,
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact congrArg Spec.map (primeBase_polySquare n)

theorem primeOrbitBase_finitePoint (n : ℕ) (c : LaurentTower.Constants n) :
    (primeOrbitBaseCurve n).hom (baseFinitePoint n ((primeConstants n) c)) = baseFinitePoint n c := by
  let P : Spec (.of (PolynomialBase n)) := ⟨Ladic.polynomialPointIdeal (primeConstants n c), inferInstance⟩
  have h := congrArg (fun f : affineBase n ⟶ gluedBaseScheme n => f P) (primeBase_affine n)
  refine h.trans (congrArg (affineBaseToGlued n) ?_)
  apply PrimeSpectrum.ext
  ext p
  change (p.map (primeConstants n).toRingHom) ∈ Ladic.polynomialPointIdeal (primeConstants n c) ↔
    p ∈ Ladic.polynomialPointIdeal c
  rw [Ladic.polynomialPointIdeal, Ladic.polynomialPointIdeal, ← Polynomial.ker_evalRingHom,
    ← Polynomial.ker_evalRingHom, RingHom.mem_ker, RingHom.mem_ker]
  change (p.map (primeConstants n).toRingHom).eval ((primeConstants n).toRingHom c) = 0 ↔ _
  rw [Polynomial.eval_map_apply]
  exact map_eq_zero _

/-- The positive differential branch locus has two points. The unique finite
one is stable because conjugation permutes the scheme fixed loci. -/
theorem primeOrbitTameValue {n : ℕ} (hn : 1 ≤ n) :
    primeConstants n (originalOrbitTameValue hn) = originalOrbitTameValue hn := by
  let b := originalOrbitTameBranch hn
  let c := originalOrbitTameValue hn
  let E := originalReeOrbitSumCoordinateCurve n
  have profile := originalOrbitTameBranch_profile hn
  have hb : b ∈ reeFullDifferentialBranchLocus n := profile.2 ▸ (by simp [b])
  rw [← reeFixedImageSet_eq_differential_branch] at hb
  obtain ⟨g, x, hx, hxb⟩ := Set.mem_iUnion.mp hb
  let g' := (actualReeMatrixFrobenius n).symm g.val
  have hx' : (primeEquationCurve n).hom x ∈ reeFixedLocus n g' := by
    apply primeCurve_fixedLocus
    simpa [g'] using hx
  let y := reeQuotientCurve n ((primeEquationCurve n).hom x)
  have hy : y ∈ reeFullDifferentialBranchLocus n := by
    rw [← reeFixedImageSet_eq_differential_branch]
    apply Set.mem_iUnion.mpr
    have hne : g' ≠ 1 := by simpa [g'] using g.property
    exact ⟨⟨g',hne⟩, _, hx', rfl⟩
  have h : E.hom y = (primeOrbitBaseCurve n).hom (baseFinitePoint n c) := by
    have h := congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x) (primeOrbitCover_equivariant n)
    change E.hom y = (primeOrbitBaseCurve n).hom (E.hom (reeQuotientCurve n x)) at h
    rwa [hxb, originalOrbitTameValue_spec] at h
  have he : E.hom y = baseFinitePoint n ((primeConstants n).symm c) := by
    rw [h, ← primeOrbitBase_finitePoint n ((primeConstants n).symm c), RingEquiv.apply_symm_apply]
  rw [profile.2] at hy
  rcases hy with hw | ht
  · rw [hw, originalReeOrbitSumCoordinateCurve_wild] at he
    exact False.elim (baseInfinityPoint_not_mem_affine n (he ▸ ⟨_, rfl⟩))
  · change y = b at ht
    rw [ht, originalOrbitTameValue_spec] at he
    have hc := baseFinitePoint_injective n he
    exact (congrArg (primeConstants n) hc).trans ((primeConstants n).apply_symm_apply c)

end Ree.RationalEquationField
