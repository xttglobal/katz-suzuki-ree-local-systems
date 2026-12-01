/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossKummer
import Ladic.CoefficientOpenComposition

/-! The additive Fourier sheaf restricted to the multiplicative
parameter line. The degree-e descent is compatible with the relative
Frobenius used at the signed Ree chart. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private theorem laurentPowers_comm {k : Type} [CommRing k] (a b : ℕ) :
    (laurentPowerRingHom k a).comp (laurentPowerRingHom k b) =
      (laurentPowerRingHom k b).comp (laurentPowerRingHom k a) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, laurentPowerRingHom, LaurentPolynomial.eval₂_C]
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X]
    rw [laurentPowerRingHom_variable, laurentPowerRingHom_variable, map_pow, map_pow,
      laurentPowerRingHom_variable, laurentPowerRingHom_variable,
      ← pow_mul, ← pow_mul, Nat.mul_comm a b]

private theorem signedScale_identity (n : ℕ) :
    unitLaurentScaleMorphism (-(-1 : (LaurentTower.Constants n)ˣ)⁻¹) =
      𝟙 (actualGm n) := by
  let k := LaurentTower.Constants n
  have h : (-(-1 : (LaurentTower.Constants n)ˣ)⁻¹) = 1 := by simp
  have h₁ : unitLaurentScale (1 : kˣ) = RingHom.id (LaurentPolynomial k) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_C, unitLaurentScale, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.comp_apply, RingHom.id_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_X]
      change LaurentPolynomial.eval₂ LaurentPolynomial.C _ (LaurentPolynomial.T (1 : ℕ)) = _
      rw [LaurentPolynomial.eval₂_T_n, pow_one]
      simp [unitLaurentConstant, multiplicativeCoordinate]
  rw [h]
  change Spec.map (CommRingCat.ofHom (unitLaurentScale (1 : kˣ))) = _
  rw [h₁]
  exact Spec.map_id _

/-- Commuting Ree parameter maps, including the selected orbit
normalization. The signed chart coordinate is the branch coordinate in
its `κ = -1` marking. -/
theorem reeMarkedKummer_toSignedFourier {n : ℕ} (hn : 1 ≤ n) :
    reeMarkedKummerToFree hn ≫ reeFreeToSignedFourier hn =
      laurentPowerSchemeMap (LaurentTower.Constants n) (q n) ≫
        fourierDegreeEParameterMap (LaurentTower.Constants n) n := by
  unfold reeMarkedKummerToFree reeFreeToSignedFourier grossToFourierParameter
  simp only [Category.assoc, Iso.inv_hom_id_assoc, signedScale_identity n, Category.id_comp]
  change Spec.map (CommRingCat.ofHom (laurentPowerRingHom _ (e n))) ≫
      Spec.map (CommRingCat.ofHom (laurentPowerRingHom _ (q n))) =
    Spec.map (CommRingCat.ofHom (laurentPowerRingHom _ (q n))) ≫
      Spec.map (CommRingCat.ofHom (laurentPowerRingHom _ (e n)))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    laurentPowers_comm]

/-- The relative q-Frobenius extends to Katz's affine parameter line,
since the parameter is defined over the prime field. -/
def reeAffineFourierFrobenius (n : ℕ) :
    Spec (.of (LaurentTower.Constants n)[X]) ⟶ Spec (.of (LaurentTower.Constants n)[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom Polynomial.C (X ^ q n)))

private theorem affineFourierFrobenius_ringSquare {k : Type} [CommRing k] (m : ℕ) :
    (laurentPowerRingHom k m).comp (Polynomial.toLaurent : k[X] →+* LaurentPolynomial k) =
    (Polynomial.toLaurent : k[X] →+* LaurentPolynomial k).comp
      (Polynomial.eval₂RingHom Polynomial.C (X ^ m)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, Polynomial.toLaurent_C, laurentPowerRingHom,
      LaurentPolynomial.eval₂_C]
    change LaurentPolynomial.C c =
      Polynomial.toLaurent (Polynomial.eval₂ Polynomial.C (X ^ m) (Polynomial.C c))
    rw [Polynomial.eval₂_C, Polynomial.toLaurent_C]
  · simp only [RingHom.comp_apply, Polynomial.toLaurent_X, laurentPowerRingHom_variable]
    change LaurentPolynomial.T 1 ^ m =
      Polynomial.toLaurent (Polynomial.eval₂ Polynomial.C (X ^ m) X)
    rw [Polynomial.eval₂_X, map_pow, Polynomial.toLaurent_X]

theorem reeAffineFourierFrobenius_gm (n : ℕ) :
    laurentPowerSchemeMap (LaurentTower.Constants n) (q n) ≫
      multiplicativeLineInclusion (LaurentTower.Constants n) =
    multiplicativeLineInclusion (LaurentTower.Constants n) ≫ reeAffineFourierFrobenius n := by
  unfold laurentPowerSchemeMap multiplicativeLineInclusion reeAffineFourierFrobenius
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    affineFourierFrobenius_ringSquare]

private def transportPullbackIso
    {E : Type} [NormedField E] {X Y Z : Scheme} {p : X ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : p = f ≫ g)
    {A : SheafOfModules (largeCoefficientRing Z E)}
    {B : SheafOfModules (largeCoefficientRing Y E)}
    (iso : (largeCoefficientPullback E g).obj A ≅ B) :
    (largeCoefficientPullback E p).obj A ≅ (largeCoefficientPullback E f).obj B := by
  subst p
  exact ((largeCoefficientPullbackCompIso E f g).app A).symm ≪≫
    (largeCoefficientPullback E f).mapIso iso

/-- Pullback of the signed descended sheaf to the Kummer line is the
q-power pullback of the restriction of the original additive Fourier
sheaf, via the degree-e descent. -/
def reeMarkedKummer_originalFourierIso {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] :=
  transportPullbackIso (reeMarkedKummer_toSignedFourier hn)
    (globalFourierCohomology_degreeEDescentIso (LaurentTower.Constants n) ℓ n 1).symm

private def compositePullbacksIso
    {E : Type} [NormedField E] {X Y Y' Z : Scheme}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (h : f ≫ g = f' ≫ g')
    (A : SheafOfModules (largeCoefficientRing Z E)) :
    (largeCoefficientPullback E f).obj ((largeCoefficientPullback E g).obj A) ≅
      (largeCoefficientPullback E f').obj ((largeCoefficientPullback E g').obj A) :=
  (largeCoefficientPullbackCompIso E f g).app A ≪≫
    transportPullbackIso h (Iso.refl _)

/-- The same system as the restriction of the affine q-power pullback of
Katz's original Fourier sheaf. Physical rigidity and lissity are unchanged
by this relative Frobenius, by topological invariance. -/
def reeMarkedKummer_affineFourierIso {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] :=
  (reeMarkedKummer_originalFourierIso hn ℓ) ≪≫
    compositePullbacksIso (reeAffineFourierFrobenius_gm n)
      (fourierCoefficientCohomologySheaf (K := LaurentTower.Constants n) ℓ n 1)

end Ree.RationalEquationField
