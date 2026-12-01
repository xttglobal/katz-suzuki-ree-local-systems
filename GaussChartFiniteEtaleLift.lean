/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartEtaleLiftFunctor
import GaussChartAdicComplete
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! Finite étale neighborhoods of the special curve have finite étale
lifts on the complete bounded ring and its generic Tate ring. The lift
is already complete before passing to the generic fiber. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Algebra.TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

theorem finiteProjective_complete {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Module.Projective R V] (I : Ideal R) [IsAdicComplete I R] :
    IsAdicComplete I V := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin' R V
  obtain ⟨i,hi⟩ := Module.projective_lifting_property s (LinearMap.id (R := R) (M := V)) hs
  let F := Fin n → R
  let e := AdicCompletion.piEquivOfFintype I (fun _ : Fin n => R)
  have cf : IsAdicComplete I F := by
    apply AdicCompletion.of_bijective_iff.mp
    let p := Equiv.piCongrRight (fun _ : Fin n => (AdicCompletion.ofLinearEquiv I R).toEquiv)
    have h (x : F) : e (AdicCompletion.of I F x) = p x := rfl
    exact ⟨fun x y eq => p.injective ((h x).symm.trans ((congrArg e eq).trans (h y))),
      fun z => by obtain ⟨x,hx⟩ := p.surjective (e z); exact ⟨x,e.injective ((h x).trans hx)⟩⟩
  have b := AdicCompletion.of_bijective_iff.mpr cf
  apply AdicCompletion.of_bijective_iff.mp
  constructor
  · intro x y h
    have eq := b.injective (congrArg (AdicCompletion.map I i) h)
    exact (LinearMap.congr_fun hi x).symm.trans ((congrArg s eq).trans (LinearMap.congr_fun hi y))
  · intro z
    obtain ⟨x,h⟩ := b.surjective (AdicCompletion.map I i z)
    refine ⟨s x,?_⟩
    rw [← AdicCompletion.map_of,h,AdicCompletion.map_comp_apply,hi,AdicCompletion.map_id,LinearMap.id_apply]

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "chart" => canonicalChartModel v c a r A D unit red model
variable (C : Type) [CommRing C] [Algebra D C] [Module.Finite D C] [Algebra.Etale D C]
local notation "sect" => residueSection (v := v) (c := c) (unit := unit) (D := D)

def boundedEtaleLift : CommAlgCat.FiniteEtale B := by
  letI := (sect).toAlgebra
  exact CommAlgCat.FiniteEtale.of B (B ⊗[D] C)

def genericEtaleLift : CommAlgCat.FiniteEtale T := by
  letI := ((chart).generic.comp sect).toAlgebra
  exact CommAlgCat.FiniteEtale.of T (T ⊗[D] C)

def genericEtaleLift_baseChange :
    letI := (sect).toAlgebra
    letI := (chart).generic.toAlgebra
    letI := ((chart).generic.comp sect).toAlgebra
    T ⊗[B] (B ⊗[D] C) ≃ₐ[T] T ⊗[D] C := by
  letI := (sect).toAlgebra
  letI := (chart).generic.toAlgebra
  letI := ((chart).generic.comp sect).toAlgebra
  letI : IsScalarTower D B T := IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.cancelBaseChange D B T T C

variable (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "par" => chartUniformizer v c unit D π small
local notation "lev" => boundedChartLevel v c unit D π small
def ÉtaleLiftBaseChange {D' B' Q : Type} [CommRing D'] [CommRing B'] [CommRing Q]
    (C' : Type) [CommRing C'] [Algebra D' C'] (s : D' →+* B') (g : B' →+* Q) : Type :=
  letI := s.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp s).toAlgebra
  Q ⊗[B'] (B' ⊗[D'] C') ≃ₐ[Q] Q ⊗[D'] C'

private def baseChangeAlong {D' B' Q : Type} [CommRing D'] [CommRing B'] [CommRing Q]
    (C' : Type) [CommRing C'] [Algebra D' C'] (s : D' →+* B') (g : B' →+* Q) :
    ÉtaleLiftBaseChange C' s g := by
  letI := s.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp s).toAlgebra
  letI : IsScalarTower D' B' Q := IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.cancelBaseChange D' B' Q Q C'

def finiteEtaleLift_level (n : ℕ) : ÉtaleLiftBaseChange (Q := boundedChartLevel v c unit D π small n) C sect (Ideal.Quotient.mk ((Ideal.span {par})^n)) :=
  baseChangeAlong C _ _

include nz in
theorem boundedEtaleLift_complete [Module.Free k[X] D] [Module.Finite k[X] D] :
    letI := (sect).toAlgebra
    IsAdicComplete ((Ideal.span {par}).map (algebraMap B (B ⊗[D] C))) (B ⊗[D] C) := by
  letI := (sect).toAlgebra
  letI : IsNoetherianRing D := IsNoetherianRing.of_finite k[X] D
  letI : Module.FinitePresentation D C := Module.finitePresentation_of_finite D C
  letI : Module.Projective D C := Module.Flat.projective_of_finitePresentation
  letI : IsAdicComplete (Ideal.span {par}) B := boundedChart_complete v c unit D π nz small
  apply (IsAdicComplete.map_algebraMap_iff (S := B ⊗[D] C) (Ideal.span {par}) (B ⊗[D] C)).mpr
  apply finiteProjective_complete

end Katz.GaussChartSpecialization
