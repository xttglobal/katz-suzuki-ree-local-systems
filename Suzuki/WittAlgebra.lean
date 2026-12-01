/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASAlgebraEtale
import Mathlib.RingTheory.AlgebraTower

/-! The length-two AS-Witt algebra is constructed as two monic quadratic
extensions. Its four-element power basis and universal Witt solution are
proved from those presentations.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A]

noncomputable def wittSecondParameter (f : W₂ A) : ASAlgebra (f.coeff 0) :=
  algebraMap A (ASAlgebra (f.coeff 0)) (f.coeff 1) -
    asGenerator (f.coeff 0) ^ 2 - asGenerator (f.coeff 0) ^ 3

abbrev WittAlgebra (f : W₂ A) := ASAlgebra (wittSecondParameter f)

noncomputable def wittGeneratorZero (f : W₂ A) : WittAlgebra f :=
  algebraMap (ASAlgebra (f.coeff 0)) (WittAlgebra f) (asGenerator (f.coeff 0))

noncomputable def wittGeneratorOne (f : W₂ A) : WittAlgebra f :=
  asGenerator (wittSecondParameter f)

noncomputable def wittUniversal (f : W₂ A) : W₂ (WittAlgebra f) :=
  W₂.pair (wittGeneratorZero f) (wittGeneratorOne f)

noncomputable def wittBasis (f : W₂ A) :
    Module.Basis (Fin (asPowerBasis (f.coeff 0)).dim × Fin (asPowerBasis (wittSecondParameter f)).dim)
      A (WittAlgebra f) :=
  (asPowerBasis (f.coeff 0)).basis.smulTower (asPowerBasis (wittSecondParameter f)).basis

theorem wittBasis_apply (f : W₂ A)
    (ij : Fin (asPowerBasis (f.coeff 0)).dim × Fin (asPowerBasis (wittSecondParameter f)).dim) :
    wittBasis f ij = wittGeneratorZero f ^ ij.1.val * wittGeneratorOne f ^ ij.2.val := by
  rw [wittBasis, Module.Basis.smulTower_apply, (asPowerBasis (f.coeff 0)).basis_eq_pow,
    (asPowerBasis (wittSecondParameter f)).basis_eq_pow, Algebra.smul_def, map_pow]
  rfl

instance wittAlgebra_free (f : W₂ A) : Module.Free A (WittAlgebra f) :=
  Module.Free.of_basis (wittBasis f)

instance wittAlgebra_finite (f : W₂ A) : Module.Finite A (WittAlgebra f) :=
  Module.Finite.of_basis (wittBasis f)

theorem wittAlgebra_finrank (f : W₂ A) : Module.finrank A (WittAlgebra f) = 4 := by
  rw [← Module.finrank_mul_finrank A (ASAlgebra (f.coeff 0)) (WittAlgebra f),
    asAlgebra_finrank, asAlgebra_finrank]

theorem wittAlgebra_base_injective (f : W₂ A) : Function.Injective (algebraMap A (WittAlgebra f)) :=
  FaithfulSMul.algebraMap_injective A (WittAlgebra f)

omit [Nontrivial A] in
theorem wittGeneratorZero_equation (f : W₂ A) :
    wittGeneratorZero f ^ 2 + wittGeneratorZero f = algebraMap A (WittAlgebra f) (f.coeff 0) := by
  have hh := congrArg (algebraMap (ASAlgebra (f.coeff 0)) (WittAlgebra f)) (asGenerator_equation (f.coeff 0))
  rw [map_add, map_pow] at hh
  exact hh

omit [Nontrivial A] in
theorem wittGeneratorOne_equation (f : W₂ A) :
    wittGeneratorOne f ^ 2 + wittGeneratorOne f + wittGeneratorZero f ^ 2 + wittGeneratorZero f ^ 3 =
      algebraMap A (WittAlgebra f) (f.coeff 1) := by
  have hp : algebraMap (ASAlgebra (f.coeff 0)) (WittAlgebra f) (wittSecondParameter f) =
      algebraMap A (WittAlgebra f) (f.coeff 1) - wittGeneratorZero f ^ 2 - wittGeneratorZero f ^ 3 := by
    change algebraMap (ASAlgebra (f.coeff 0)) (WittAlgebra f)
      (algebraMap A (ASAlgebra (f.coeff 0)) (f.coeff 1) -
        asGenerator (f.coeff 0) ^ 2 - asGenerator (f.coeff 0) ^ 3) = _
    rw [map_sub, map_sub, map_pow, map_pow]
    rfl
  have hh : wittGeneratorOne f ^ 2 + wittGeneratorOne f =
      algebraMap (ASAlgebra (f.coeff 0)) (WittAlgebra f) (wittSecondParameter f) :=
    asGenerator_equation (wittSecondParameter f)
  rw [hp] at hh
  rw [hh]
  ring

variable [CharP A 2]

theorem wittUniversal_equation (f : W₂ A) :
    W₂.artinSchreier (wittUniversal f) = W₂.map (algebraMap A (WittAlgebra f)) f := by
  rw [wittUniversal, W₂.artinSchreier_pair]
  apply W₂.ext
  · exact wittGeneratorZero_equation f
  · exact wittGeneratorOne_equation f

instance wittAlgebra_etale (f : W₂ A) : Algebra.Etale A (WittAlgebra f) :=
  Algebra.Etale.comp A (ASAlgebra (f.coeff 0)) (WittAlgebra f)

end Suzuki
