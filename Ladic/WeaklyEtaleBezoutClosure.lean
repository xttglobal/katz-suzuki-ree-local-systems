/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FlatEpiIntegralClosure
public import Ladic.FlatDiagonalAlgebraTransfer
public import Ladic.WeaklyEtaleAlgebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Localizations are ring epimorphisms, by uniqueness of algebra maps. -/
theorem localization_isEpi (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] : Algebra.IsEpi R S := by
  apply (Algebra.isEpi_iff_forall_one_tmul_eq R S).mpr
  intro s
  have h : (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S) =
      Algebra.TensorProduct.includeLeft :=
    Subsingleton.elim (h := IsLocalization.algHom_subsingleton M) _ _
  exact AlgHom.congr_fun h s

/-- A weakly étale algebra over a Bézout domain is integrally closed in
every flat injective ring epimorphism. This supplies the 092V argument
for valuation bases without a general weak-dimension formalism. -/
theorem weaklyEtale_bezout_flat_epi_integrallyClosed (V B T : Type u)
    [CommRing V] [IsDomain V] [IsBezout V] [CommRing B] [CommRing T]
    [Algebra V B] [Algebra B T] [Algebra V T] [IsScalarTower V B T]
    [Algebra.WeaklyEtale V B] [Module.Flat B T] [Algebra.IsEpi B T]
    (hinj : Function.Injective (algebraMap B T)) : IsIntegrallyClosedIn B T := by
  apply flat_epi_isIntegrallyClosedIn_of_flat_adjoin B T hinj
  intro x _
  let A : Subalgebra B T := Algebra.adjoin B {x}
  haveI : Module.Flat V T := Module.Flat.trans V B T
  let j : A →ₗ[V] T := A.val.toLinearMap.restrictScalars V
  haveI : Module.IsTorsionFree V A :=
    Function.Injective.moduleIsTorsionFree j Subtype.val_injective j.map_smul
  haveI : Module.Flat V A := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    infer_instance
  exact flat_algebra_of_flat_diagonal V B A (Algebra.WeaklyEtale.flat_lmul' V B)

/-- Stacks 092W for Bézout domains, in particular valuation rings:
B is integrally closed in B tensor the fraction field of the base. -/
theorem weaklyEtale_bezout_fractionTensor_integrallyClosed (V B K : Type u)
    [CommRing V] [IsDomain V] [IsBezout V] [CommRing B] [Field K]
    [Algebra V B] [Algebra V K] [IsFractionRing V K] [Algebra.WeaklyEtale V B] :
    IsIntegrallyClosedIn B (B ⊗[V] K) := by
  let M := Algebra.algebraMapSubmonoid B (nonZeroDivisors V)
  haveI : IsLocalization M (B ⊗[V] K) := inferInstance
  haveI : Module.Flat B (B ⊗[V] K) := IsLocalization.flat _ M
  haveI : Algebra.IsEpi B (B ⊗[V] K) := localization_isEpi B _ M
  apply weaklyEtale_bezout_flat_epi_integrallyClosed V B (B ⊗[V] K)
  exact Algebra.TensorProduct.includeLeft_injective (S := B) (IsFractionRing.injective V K)

end Ladic
