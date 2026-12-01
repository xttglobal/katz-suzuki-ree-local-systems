/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalReeFaithful
public import Ree.BruhatDecomposition
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section

/-! The full concrete Ree group, rather than just its Borel subgroup, is the
Galois group of the equation field over its invariant field.

This uses Artin's fixed-field theorem already proved in Mathlib. The action is
the faithful matrix action on `RationalEquationField.embeddedField`. The
resulting surjection is over the generic point of the quotient. It is not yet
a homomorphism from the fundamental group of Gm: that requires proving that
the cover extends étale over Gm with the prescribed branch points.

Published context: Gross, "Rigid local systems on Gm with finite monodromy",
§1, Theorem 1 and its Corollary; Gross attributes the Deligne–Lusztig curve
results to Lusztig, "Coxeter orbits and eigenspaces of Frobenius" (1976).
-/

namespace Ree.RationalEquationField

instance matrixSemiringAction (n : ℕ) :
    MulSemiringAction (ReeMatrixGroup n) (embeddedField n) :=
  MulSemiringAction.compHom (embeddedField n) (matrixFieldAction n)

theorem matrix_smul_eq (n : ℕ) (g : ReeMatrixGroup n) (x : embeddedField n) :
    g • x = matrixFieldAction n g x := rfl

instance matrixFaithfulSMul (n : ℕ) :
    FaithfulSMul (ReeMatrixGroup n) (embeddedField n) where
  eq_of_smul_eq_smul h := by
    apply matrixFieldAction_injective n
    apply AlgEquiv.ext
    exact h

instance matrixConstantsCommute (n : ℕ) :
    SMulCommClass (ReeMatrixGroup n) (LaurentTower.Constants n) (embeddedField n) where
  smul_comm g c x := by
    change matrixFieldAction n g (c • x) = c • matrixFieldAction n g x
    exact map_smul (matrixFieldAction n g) c x

/-- The invariant field of the full concrete Ree action. -/
def reeInvariantField (n : ℕ) :
    IntermediateField (LaurentTower.Constants n) (embeddedField n) :=
  FixedPoints.intermediateField (ReeMatrixGroup n)

theorem mem_reeInvariantField_iff (n : ℕ) (x : embeddedField n) :
    x ∈ reeInvariantField n ↔ ∀ g : ReeMatrixGroup n, matrixFieldAction n g x = x :=
  Iff.rfl

instance reeInvariantField_finite (n : ℕ) :
    FiniteDimensional (reeInvariantField n) (embeddedField n) :=
  inferInstanceAs
    (FiniteDimensional (FixedPoints.subfield (ReeMatrixGroup n) (embeddedField n))
      (embeddedField n))

instance reeInvariantField_galois (n : ℕ) :
    IsGalois (reeInvariantField n) (embeddedField n) :=
  inferInstanceAs
    (IsGalois (FixedPoints.subfield (ReeMatrixGroup n) (embeddedField n)) (embeddedField n))

/-- All automorphisms over the invariant field are exactly the Ree matrix
action. -/
def reeInvariantGaloisEquiv (n : ℕ) :
    ReeMatrixGroup n ≃* (embeddedField n ≃ₐ[reeInvariantField n] embeddedField n) :=
  FixedPoints.toAlgAutMulEquiv (ReeMatrixGroup n) (embeddedField n)

theorem reeInvariantGaloisEquiv_apply (n : ℕ) (g : ReeMatrixGroup n)
    (x : embeddedField n) :
    reeInvariantGaloisEquiv n g x = matrixFieldAction n g x := rfl

theorem reeInvariantField_degree (n : ℕ) :
    Module.finrank (reeInvariantField n) (embeddedField n) = reeOrder n := by
  rw [← IsGalois.card_aut_eq_finrank,
    ← Nat.card_congr (reeInvariantGaloisEquiv n).toEquiv, matrixGroup_card]

/-- A fixed element for the full group is fixed by the Borel, hence belongs
to the previously constructed rational base field. -/
theorem reeInvariantField_mem_base (n : ℕ) (x : reeInvariantField n) :
    ∃ y : Base n, algebraMap (Base n) (embeddedField n) y = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := Base n)
    (E := embeddedField n) x.val).mpr
  intro σ
  obtain ⟨b, rfl⟩ := (borelGaloisEquiv n).surjective σ
  have h := (mem_reeInvariantField_iff n x.val).mp x.property (matrixGroupBorel n b)
  rw [matrixFieldAction_borel] at h
  exact h

/-- The invariant field contains nonconstant functions: otherwise the whole
equation field would be algebraic over its constants, contradicting its
already constructed transcendental uniformizer. -/
theorem reeInvariantField_ne_bot (n : ℕ) : reeInvariantField n ≠ ⊥ := by
  intro he
  haveI : Algebra.IsAlgebraic (LaurentTower.Constants n) (reeInvariantField n) := by
    rw [he]
    exact Algebra.IsAlgebraic.of_injective
      (IntermediateField.botEquiv (LaurentTower.Constants n) (embeddedField n)).toAlgHom
      (IntermediateField.botEquiv (LaurentTower.Constants n) (embeddedField n)).injective
  haveI : Algebra.IsAlgebraic (LaurentTower.Constants n) (embeddedField n) :=
    Algebra.IsAlgebraic.trans (LaurentTower.Constants n) (reeInvariantField n)
      (embeddedField n)
  exact uniformizer_transcendental n (Algebra.IsAlgebraic.isAlgebraic (uniformizer n))

/-- A chosen algebraic closure of the equation field is also an algebraic
closure of the invariant field. This avoids adding an embedding of the
equation field as a hypothesis. -/
abbrev reeGenericClosure (n : ℕ) := AlgebraicClosure (embeddedField n)

instance reeGenericClosureEquationAlgebra (n : ℕ) :
    Algebra (embeddedField n) (reeGenericClosure n) :=
  AlgebraicClosure.instAlgebra (embeddedField n)

instance reeGenericClosureInvariantAlgebra (n : ℕ) :
    Algebra (reeInvariantField n) (reeGenericClosure n) :=
  AlgebraicClosure.instAlgebra (embeddedField n)

instance reeGenericClosureEquationSMul (n : ℕ) :
    SMul (embeddedField n) (reeGenericClosure n) :=
  (reeGenericClosureEquationAlgebra n).toSMul

instance reeGenericClosureInvariantSMul (n : ℕ) :
    SMul (reeInvariantField n) (reeGenericClosure n) :=
  (reeGenericClosureInvariantAlgebra n).toSMul

instance reeGenericClosureTower (n : ℕ) :
    IsScalarTower (reeInvariantField n) (embeddedField n) (reeGenericClosure n) :=
  inferInstanceAs (IsScalarTower (reeInvariantField n) (embeddedField n)
    (AlgebraicClosure (embeddedField n)))

instance reeGenericClosureNormal (n : ℕ) :
    Normal (reeInvariantField n) (reeGenericClosure n) where
  toIsAlgebraic := by
    letI : Algebra.IsAlgebraic (embeddedField n) (reeGenericClosure n) :=
      AlgebraicClosure.isAlgebraic (embeddedField n)
    exact Algebra.IsAlgebraic.trans (reeInvariantField n) (embeddedField n)
      (reeGenericClosure n)
  splits' _ := (AlgebraicClosure.isAlgClosed (embeddedField n)).splits _

/-- The generic Galois quotient onto the concrete Ree group. -/
def reeGenericGaloisQuotient (n : ℕ) :
    (reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n) →*
      ReeMatrixGroup n :=
  (reeInvariantGaloisEquiv n).symm.toMonoidHom.comp
    (AlgEquiv.restrictNormalHom (embeddedField n))

theorem reeGenericGaloisQuotient_surjective (n : ℕ) :
    Function.Surjective (reeGenericGaloisQuotient n) :=
  (reeInvariantGaloisEquiv n).symm.surjective.comp
    (AlgEquiv.restrictNormalHom_surjective (reeGenericClosure n))

/-- Restriction of the generic quotient is the action on each
equation-field element. -/
theorem reeGenericGaloisQuotient_action (n : ℕ)
    (σ : reeGenericClosure n ≃ₐ[reeInvariantField n] reeGenericClosure n)
    (x : embeddedField n) :
    algebraMap (embeddedField n) (reeGenericClosure n)
        (matrixFieldAction n (reeGenericGaloisQuotient n σ) x) =
      σ (algebraMap (embeddedField n) (reeGenericClosure n) x) := by
  have h := congrArg (fun τ : embeddedField n ≃ₐ[reeInvariantField n] embeddedField n => τ x)
    ((reeInvariantGaloisEquiv n).apply_symm_apply
      (AlgEquiv.restrictNormalHom (embeddedField n) σ))
  change matrixFieldAction n (reeGenericGaloisQuotient n σ) x =
    (AlgEquiv.restrictNormalHom (embeddedField n) σ) x at h
  rw [h]
  exact AlgEquiv.restrictNormal_commutes σ (embeddedField n) x

end Ree.RationalEquationField
