/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteProjectiveCoordinateClosure
public import Ladic.ProjectiveLineChartInverse

/-! The distinguished chart in finite-dimensional projective space:
D₊(X_none) is affine space with coordinates X_some(i)/X_none. The inverse
is proved on all homogeneous fractions, retaining the coordinate. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
universe u
variable (ι k : Type u) [Finite ι] [CommRing k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev finiteProjectiveDistinguishedChartRing :=
  Away (finiteProjectiveGrading (Option ι) k) (MvPolynomial.X none)

abbrev finiteProjectiveDistinguishedChartLocalization :=
  Localization.Away (MvPolynomial.X none : MvPolynomial (Option ι) k)

def finiteProjectiveChartConstant : k →+* finiteProjectiveDistinguishedChartRing ι k :=
  (fromZeroRingHom (finiteProjectiveGrading (Option ι) k) _).comp
    (finiteProjectiveConstant (Option ι) k)

def finiteProjectiveChartCoordinate (i : ι) : finiteProjectiveDistinguishedChartRing ι k :=
  Away.mk _ (MvPolynomial.isHomogeneous_X k none) 1 (MvPolynomial.X (some i))
    (by simpa using MvPolynomial.isHomogeneous_X k (some i))

def finiteProjectiveChartFromPolynomial :
    MvPolynomial ι k →+* finiteProjectiveDistinguishedChartRing ι k :=
  MvPolynomial.eval₂Hom (finiteProjectiveChartConstant ι k) (finiteProjectiveChartCoordinate ι k)

def finiteProjectiveDehomogenize : MvPolynomial (Option ι) k →+* MvPolynomial ι k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => i.elim 1 MvPolynomial.X)

def finiteProjectiveChartToPolynomial :
    finiteProjectiveDistinguishedChartRing ι k →+* MvPolynomial ι k :=
  (Localization.awayLift (finiteProjectiveDehomogenize ι k) (MvPolynomial.X none)
    (by simp [finiteProjectiveDehomogenize])).comp (algebraMap _ _)

 theorem finiteProjectiveChartToPolynomial_mk (n : ℕ) (p : MvPolynomial (Option ι) k)
    (hp : p ∈ finiteProjectiveGrading (Option ι) k (n • 1)) :
    finiteProjectiveChartToPolynomial ι k
      (Away.mk _ (MvPolynomial.isHomogeneous_X k none) n p hp) =
        finiteProjectiveDehomogenize ι k p := by
  change Localization.awayLift (finiteProjectiveDehomogenize ι k) (MvPolynomial.X none)
    (by simp [finiteProjectiveDehomogenize])
      (Localization.mk p ⟨MvPolynomial.X none ^ n, n, rfl⟩) = _
  simpa using Localization.awayLift_mk (finiteProjectiveDehomogenize ι k)
    (MvPolynomial.X none) p 1 (by simp [finiteProjectiveDehomogenize]) n

@[simp] theorem finiteProjectiveChartToPolynomial_coordinate (i : ι) :
    finiteProjectiveChartToPolynomial ι k (finiteProjectiveChartCoordinate ι k i) =
      MvPolynomial.X i := by
  rw [finiteProjectiveChartCoordinate, finiteProjectiveChartToPolynomial_mk]
  simp [finiteProjectiveDehomogenize]

@[simp] theorem finiteProjectiveChartToPolynomial_constant (a : k) :
    finiteProjectiveChartToPolynomial ι k (finiteProjectiveChartConstant ι k a) =
      MvPolynomial.C a := by
  change finiteProjectiveChartToPolynomial ι k
    (Away.mk _ (MvPolynomial.isHomogeneous_X k none) 0 (MvPolynomial.C a) _) = _
  rw [finiteProjectiveChartToPolynomial_mk]
  simp [finiteProjectiveDehomogenize]

 theorem finiteProjectiveChartToPolynomial_comp_from :
    (finiteProjectiveChartToPolynomial ι k).comp (finiteProjectiveChartFromPolynomial ι k) =
      RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [finiteProjectiveChartFromPolynomial]
  · intro i
    simp [finiteProjectiveChartFromPolynomial]

@[simp] theorem finiteProjectiveChartConstant_val (a : k) :
    (finiteProjectiveChartConstant ι k a).val =
      algebraMap (MvPolynomial (Option ι) k) (finiteProjectiveDistinguishedChartLocalization ι k)
        (MvPolynomial.C a) := by
  change (Localization.mk (MvPolynomial.C a) 1 :
    finiteProjectiveDistinguishedChartLocalization ι k) = _
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_one _ _

 theorem finiteProjectiveChartCoordinate_val (i : ι) :
    (finiteProjectiveChartCoordinate ι k i).val =
      algebraMap (MvPolynomial (Option ι) k) (finiteProjectiveDistinguishedChartLocalization ι k)
          (MvPolynomial.X (some i)) *
        IsLocalization.Away.invSelf (S := finiteProjectiveDistinguishedChartLocalization ι k)
          (MvPolynomial.X none : MvPolynomial (Option ι) k) := by
  change (Localization.mk (MvPolynomial.X (some i)) ⟨MvPolynomial.X none ^ 1, 1, rfl⟩ :
    finiteProjectiveDistinguishedChartLocalization ι k) = _
  rw [localization_mk_power]
  simp

 theorem finiteProjectiveChartFromPolynomial_dehomogenize (p : MvPolynomial (Option ι) k) :
    (finiteProjectiveChartFromPolynomial ι k (finiteProjectiveDehomogenize ι k p)).val =
      MvPolynomial.eval₂
        ((algebraMap (MvPolynomial (Option ι) k)
          (finiteProjectiveDistinguishedChartLocalization ι k)).comp MvPolynomial.C)
        (fun i => IsLocalization.Away.invSelf
            (S := finiteProjectiveDistinguishedChartLocalization ι k)
            (MvPolynomial.X none : MvPolynomial (Option ι) k) *
          algebraMap (MvPolynomial (Option ι) k)
            (finiteProjectiveDistinguishedChartLocalization ι k) (MvPolynomial.X i)) p := by
  let v := algebraMap (finiteProjectiveDistinguishedChartRing ι k)
    (finiteProjectiveDistinguishedChartLocalization ι k)
  have h : (v.comp (finiteProjectiveChartFromPolynomial ι k)).comp
      (finiteProjectiveDehomogenize ι k) = MvPolynomial.eval₂Hom
        ((algebraMap (MvPolynomial (Option ι) k)
          (finiteProjectiveDistinguishedChartLocalization ι k)).comp MvPolynomial.C)
        (fun i => IsLocalization.Away.invSelf
            (S := finiteProjectiveDistinguishedChartLocalization ι k)
            (MvPolynomial.X none : MvPolynomial (Option ι) k) *
          algebraMap (MvPolynomial (Option ι) k)
            (finiteProjectiveDistinguishedChartLocalization ι k) (MvPolynomial.X i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [v, finiteProjectiveDehomogenize, finiteProjectiveChartFromPolynomial]
    · intro i
      cases i with
      | none =>
        simp only [RingHom.comp_apply, finiteProjectiveDehomogenize, MvPolynomial.eval₂Hom_X',
          Option.elim_none, map_one]
        rw [mul_comm]
        exact (IsLocalization.Away.mul_invSelf _).symm
      | some i =>
        simp [v, finiteProjectiveDehomogenize, finiteProjectiveChartFromPolynomial,
          finiteProjectiveChartCoordinate_val, mul_comm]
  exact RingHom.congr_fun h p

 theorem finiteProjectiveChartFromPolynomial_to (z : finiteProjectiveDistinguishedChartRing ι k) :
    finiteProjectiveChartFromPolynomial ι k (finiteProjectiveChartToPolynomial ι k z) = z := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (finiteProjectiveGrading (Option ι) k)
    (MvPolynomial.isHomogeneous_X k none) z
  apply val_injective
  rw [finiteProjectiveChartToPolynomial_mk, finiteProjectiveChartFromPolynomial_dehomogenize,
    homogeneous_eval₂_rescale _ _ _ (show p.IsHomogeneous n by simpa using hp),
    Away.val_mk, localization_mk_power]
  have h : MvPolynomial.eval₂Hom
      ((algebraMap (MvPolynomial (Option ι) k)
        (finiteProjectiveDistinguishedChartLocalization ι k)).comp MvPolynomial.C)
      (fun i => algebraMap (MvPolynomial (Option ι) k)
        (finiteProjectiveDistinguishedChartLocalization ι k) (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Option ι) k) (finiteProjectiveDistinguishedChartLocalization ι k) := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp
  rw [show MvPolynomial.eval₂ _ _ p =
    algebraMap (MvPolynomial (Option ι) k) (finiteProjectiveDistinguishedChartLocalization ι k) p
    from RingHom.congr_fun h p]
  exact mul_comm _ _

def finiteProjectiveDistinguishedChartEquiv :
    MvPolynomial ι k ≃+* finiteProjectiveDistinguishedChartRing ι k :=
  RingEquiv.ofRingHom (finiteProjectiveChartFromPolynomial ι k)
    (finiteProjectiveChartToPolynomial ι k)
    (RingHom.ext (finiteProjectiveChartFromPolynomial_to ι k))
    (finiteProjectiveChartToPolynomial_comp_from ι k)
end Ladic
