/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateRBaseField
public import Ree.CoordinateQSubgroup
public import Ladic.TranscendentalAffineFixed
public import Ree.NormalizationBorelInertia

/-! The R-coordinate field is the fixed field of the Borel subgroup Q.
Its full equation extension has degree q squared. All coordinates, field
actions and scalar towers are the given ones. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateQBase_algebra (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance coordinateQBase_smul (n : ℕ) : SMul (Base n) (embeddedField n) :=
  (coordinateQBase_algebra n).toSMul
local instance coordinateQBase_module (n : ℕ) : Module (Base n) (embeddedField n) := Algebra.toModule

local instance coordinateQBorel_commutes (n : ℕ) :
    SMulCommClass (BorelGroup n) (Base n) (embeddedField n) :=
  (reeNormalizationBorel_fieldGalois n).commutes
local instance coordinateQSub_commutes (n : ℕ) (H : Subgroup (BorelGroup n)) :
    SMulCommClass H (Base n) (embeddedField n) where
  smul_comm g a x := smul_comm (g : BorelGroup n) a x

theorem infinityFiniteConstants_eq_geometricConstants (n : ℕ) (a : ReeField n) :
    (infinityFiniteConstants n a : embeddedField n) =
      algebraMap (LaurentTower.Constants n) (embeddedField n)
        (algebraMap (ReeField n) (LaurentTower.Constants n) a) := by
  change (infinityFiniteConstants n a : embeddedField n) =
    geometricConstants n (algebraMap (ReeField n) (LaurentTower.Constants n) a)
  apply (embeddedField n).val.injective
  change ((infinityFiniteConstants n a : embeddedField n) : LaurentTower.Extension n) =
    (geometricConstants n (algebraMap (ReeField n) (LaurentTower.Constants n) a) :
      LaurentTower.Extension n)
  rw [infinityFiniteConstants_laurent, geometricConstants_coe]
  rfl

theorem coordinateR_borel_inverse_formula (n : ℕ) (g : CoordinateBorelGroup n) :
    (borelGaloisEquiv n g)⁻¹ (coordinates n).R =
      algebraMap (LaurentTower.Constants n) (embeddedField n)
        (algebraMap (ReeField n) (LaurentTower.Constants n) g.right.val) * (coordinates n).R +
      algebraMap (LaurentTower.Constants n) (embeddedField n)
        (algebraMap (ReeField n) (LaurentTower.Constants n) g.left.A) := by
  have he := congrArg (fun x : infinityNormalization n => (x : embeddedField n))
    (infinityBorelAutomorphism_R n g)
  change (borelGaloisEquiv n g)⁻¹ (coordinates n).R =
    (infinityFiniteConstants n g.right.val : embeddedField n) * (coordinates n).R +
      (infinityFiniteConstants n g.left.A : embeddedField n) at he
  simpa only [infinityFiniteConstants_eq_geometricConstants] using he

theorem coordinateR_borel_inverse_fixed_iff (n : ℕ) (g : CoordinateBorelGroup n) :
    (borelGaloisEquiv n g)⁻¹ (coordinates n).R = (coordinates n).R ↔
      g.right = 1 ∧ g.left.A = 0 := by
  constructor
  · intro he
    have hc := Ladic.affine_fixed_transcendental_coefficients (coordinateR_transcendental n)
      (algebraMap (ReeField n) (LaurentTower.Constants n) g.right.val)
      (algebraMap (ReeField n) (LaurentTower.Constants n) g.left.A)
      ((coordinateR_borel_inverse_formula n g).symm.trans he)
    refine ⟨Units.ext ?_, ?_⟩
    · exact (algebraMap (ReeField n) (LaurentTower.Constants n)).injective
        (hc.1.trans (map_one _).symm)
    · exact (algebraMap (ReeField n) (LaurentTower.Constants n)).injective
        (hc.2.trans (map_zero _).symm)
  · rintro ⟨hr, hA⟩
    rw [coordinateR_borel_inverse_formula, hr, hA, Units.val_one, map_one, map_one,
      map_zero, map_zero, one_mul, add_zero]

private theorem algAut_fixed_iff_inverse {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : L) : σ x = x ↔ σ⁻¹ x = x := by
  constructor
  · intro h
    apply σ.injective
    simpa using h.symm
  · intro h
    apply σ.symm.injective
    simpa using h.symm

theorem coordinateR_borel_fixed_iff (n : ℕ) (g : CoordinateBorelGroup n) :
    borelGaloisEquiv n g (coordinates n).R = (coordinates n).R ↔
      g ∈ coordinateQSubgroup n :=
  (algAut_fixed_iff_inverse (borelGaloisEquiv n g) (coordinates n).R).trans
    ((coordinateR_borel_inverse_fixed_iff n g).trans (mem_coordinateQSubgroup n g).symm)

theorem coordinateR_borel_smul_fixed_iff (n : ℕ) (g : BorelGroup n) :
    g • (coordinates n).R = (coordinates n).R ↔ g ∈ coordinateQSubgroup n := by
  have he : g • (coordinates n).R = borelGaloisEquiv n g (coordinates n).R := by
    change matrixFieldAction n (matrixGroupBorel n g) (coordinates n).R = _
    exact congrArg (fun σ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n =>
      σ (coordinates n).R) (matrixFieldAction_borel n g)
  rw [he]
  exact coordinateR_borel_fixed_iff n g

theorem coordinateRBaseField_fixingSubgroup (n : ℕ) :
    fixingSubgroup (BorelGroup n) ((coordinateRBaseField n : IntermediateField
      (Base n) (embeddedField n)) : Set (embeddedField n)) = coordinateQSubgroup n := by
  ext g
  rw [mem_fixingSubgroup_iff]
  change (∀ x ∈ IntermediateField.adjoin (Base n) {(coordinates n).R}, g • x = x) ↔ _
  rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
  simpa only [Set.mem_singleton_iff, forall_eq] using coordinateR_borel_smul_fixed_iff n g

theorem coordinateQ_fixedPoints (n : ℕ) :
    (FixedPoints.intermediateField (coordinateQSubgroup n) :
      IntermediateField (Base n) (embeddedField n)) = coordinateRBaseField n := by
  rw [← coordinateRBaseField_fixingSubgroup n]
  exact IsGaloisGroup.fixedPoints_fixingSubgroup (BorelGroup n) (Base n) (embeddedField n)
    (coordinateRBaseField n)

instance coordinateQ_fieldGalois (n : ℕ) :
    IsGaloisGroup (coordinateQSubgroup n) (coordinateRBaseField n) (embeddedField n) :=
  IsGaloisGroup.of_fixedPoints_eq (BorelGroup n) (Base n) (embeddedField n)
    (coordinateQSubgroup n) (coordinateRBaseField n) (coordinateQ_fixedPoints n)

theorem coordinateRBaseField_full_degree (n : ℕ) :
    Module.finrank (coordinateRBaseField n) (embeddedField n) = q n ^ 2 :=
  (IsGaloisGroup.card_eq_finrank (coordinateQSubgroup n)
    (coordinateRBaseField n) (embeddedField n)).symm.trans (coordinateQSubgroup_card n)

end Ree.RationalEquationField
