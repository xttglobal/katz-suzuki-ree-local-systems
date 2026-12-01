/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalConstantsScheme
public import Ladic.SchemeBinaryGeometry
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

instance gluedScheme_integral (n : ℕ) : IsIntegral (gluedScheme n) := by
  letI : IsIntegral (affineChart n) :=
    inferInstanceAs (IsIntegral (Spec (.of (affineNormalization n))))
  letI : IsIntegral (infinityChart n) :=
    inferInstanceAs (IsIntegral (Spec (.of (infinityNormalization n))))
  apply Ladic.integral_of_binaryCover (affineToGlued n) (infinityToGlued n)
    (gluedScheme_covered n)
  let u : overlapScheme n := Classical.choice
    (inferInstanceAs (Nonempty (Spec (.of (overlapNormalization n)))))
  refine ⟨overlapToAffine n u, overlapToInfinity n u, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  exact congrArg (fun f : overlapScheme n ⟶ gluedScheme n => f u)
    (pushout.condition (f := overlapToAffine n) (g := overlapToInfinity n))

instance gluedBaseScheme_integral (n : ℕ) : IsIntegral (gluedBaseScheme n) := by
  letI : IsIntegral (affineBase n) :=
    inferInstanceAs (IsIntegral (Spec (.of (PolynomialBase n))))
  letI : IsIntegral (infinityBaseScheme n) :=
    inferInstanceAs (IsIntegral (Spec (.of (infinityBase n))))
  apply Ladic.integral_of_binaryCover (affineBaseToGlued n) (infinityBaseToGlued n)
    (gluedBaseScheme_covered n)
  let u : overlapBaseScheme n := Classical.choice
    (inferInstanceAs (Nonempty (Spec (.of (overlapBase n)))))
  refine ⟨overlapBaseToAffine n u, overlapBaseToInfinity n u, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  exact congrArg (fun f : overlapBaseScheme n ⟶ gluedBaseScheme n => f u)
    (pushout.condition (f := overlapBaseToAffine n) (g := overlapBaseToInfinity n))

theorem gluedScheme_regular_stalk (n : ℕ) (x : gluedScheme n) :
    IsRegularLocalRing ((gluedScheme n).presheaf.stalk x) := by
  apply Ladic.regularStalks_of_binaryCover (affineToGlued n) (infinityToGlued n)
    (gluedScheme_covered n)
  · intro y
    exact Ladic.regularLocalRing_spec_stalk (affineNormalization n) y
  · intro y
    exact Ladic.regularLocalRing_spec_stalk (infinityNormalization n) y

theorem gluedBaseScheme_regular_stalk (n : ℕ) (x : gluedBaseScheme n) :
    IsRegularLocalRing ((gluedBaseScheme n).presheaf.stalk x) := by
  apply Ladic.regularStalks_of_binaryCover (affineBaseToGlued n) (infinityBaseToGlued n)
    (gluedBaseScheme_covered n)
  · intro y
    exact Ladic.regularLocalRing_spec_stalk (PolynomialBase n) y
  · intro y
    exact Ladic.regularLocalRing_spec_stalk (infinityBase n) y

instance constantsScheme_locallyNoetherian (n : ℕ) : IsLocallyNoetherian (constantsScheme n) :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of (LaurentTower.Constants n))))

instance gluedScheme_locallyNoetherian (n : ℕ) : IsLocallyNoetherian (gluedScheme n) :=
  LocallyOfFiniteType.isLocallyNoetherian (equationStructure n)

instance gluedBaseScheme_locallyNoetherian (n : ℕ) : IsLocallyNoetherian (gluedBaseScheme n) :=
  LocallyOfFiniteType.isLocallyNoetherian (baseStructure n)

end Ree.RationalEquationField
