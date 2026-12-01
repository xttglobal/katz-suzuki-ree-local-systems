/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyRadicial
import SuzukiGrossMonodromyCoefficients
import Mathlib.RingTheory.Nullstellensatz

/-! Identification of the algebraic geometric monodromy group from the
image of the normalized pullback. Matrix entries are taken over the
algebraically closed coefficient field, in the stalk dimension. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Ladic CategoryTheory
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option Elab.async false

section Matrices
variable {E : Type} [Field E] (d : ℕ)
local notation "V" => (Fin d → E)
local notation "U" => (Module.End E V)ˣ
local notation "A" => MvPolynomial (Fin d × Fin d) E

def matrixEntries (g : U) (i : Fin d × Fin d) : E :=
  LinearMap.toMatrix (Pi.basisFun E (Fin d)) (Pi.basisFun E (Fin d)) g.val i.1 i.2

def matrixPoint (g : U) : PrimeSpectrum A :=
  MvPolynomial.pointToPoint (k := E) (matrixEntries d g)

theorem matrixPoint_injective : Function.Injective (matrixPoint (E := E) d) := by
  intro g h e
  apply Units.ext
  apply (LinearMap.toMatrix (Pi.basisFun E (Fin d)) (Pi.basisFun E (Fin d))).injective
  ext i j
  let u := (i, j)
  let p : A := MvPolynomial.X u - MvPolynomial.C (matrixEntries d g u)
  have hp : p ∈ (matrixPoint d g).asIdeal := by
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mpr
    simp [p]
  rw [e] at hp
  have hz := (MvPolynomial.mem_vanishingIdeal_singleton_iff (matrixEntries d h) p).mp hp
  simpa [p, sub_eq_zero, u, matrixEntries] using (sub_eq_zero.mp (show
    matrixEntries d h u - matrixEntries d g u = 0 by simpa [p] using hz)).symm

private theorem matrixPoints_closed (S : Set U) (hs : S.Finite) :
    IsClosed (matrixPoint d '' S) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert x s _ _ ih =>
    have hx : IsClosed ({matrixPoint d x} : Set (PrimeSpectrum A)) := by
      apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      change (MvPolynomial.vanishingIdeal E {matrixEntries d x}).IsMaximal
      infer_instance
    rw [Set.image_insert_eq, ← Set.singleton_union]
    exact hx.union ih

/-- Invertible geometric points in the Zariski closure of the image. The
inclusion of GL into the affine space of matrices gives its usual
induced Zariski topology. -/
def geometricMatrixPoints (H : Subgroup U) : Set U :=
  matrixPoint d ⁻¹' closure (matrixPoint d '' (H : Set U))

theorem finite_geometricMatrixPoints (H : Subgroup U) [Finite H] :
    geometricMatrixPoints d H = (H : Set U) := by
  unfold geometricMatrixPoints
  rw [(matrixPoints_closed d _ (Set.toFinite _)).closure_eq]
  exact Set.preimage_image_eq _ (matrixPoint_injective d)

theorem geometricMatrixPoints_contains (H : Subgroup U) :
    (H : Set U) ⊆ geometricMatrixPoints d H := fun x hx =>
  subset_closure ⟨x, hx, rfl⟩

/-- Conjugacy of the algebraic monodromy groups transfers the finite
matrix group itself. Finiteness of the second closure forces finiteness
of the first abstract image before its closure is removed. -/
theorem finite_image_of_conjugate_closures (H J : Subgroup U) [Finite J]
    (c : U ≃* U) (conjugacy : geometricMatrixPoints d H =
      c ⁻¹' geometricMatrixPoints d J) :
    geometricMatrixPoints d H = (H : Set U) ∧ Nonempty (H ≃* J) := by
  rw [finite_geometricMatrixPoints d J] at conjugacy
  have mem (x : H) : c x.val ∈ J := by
    have h := geometricMatrixPoints_contains d H x.property
    rwa [conjugacy] at h
  let f : H →* J := (c.toMonoidHom.comp H.subtype).codRestrict J mem
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (c.injective (congrArg Subtype.val h))
  letI : Finite H := Finite.of_injective f inj
  have closed := finite_geometricMatrixPoints d H
  rw [closed] at conjugacy
  refine ⟨closed, ⟨MulEquiv.ofBijective f ⟨inj, ?_⟩⟩⟩
  intro y
  have hx : c.symm y.val ∈ H := by
    change c.symm y.val ∈ (H : Set U)
    rw [conjugacy]
    change c (c.symm y.val) ∈ J
    rw [c.apply_symm_apply]
    exact y.property
  exact ⟨⟨c.symm y.val, hx⟩, Subtype.ext (c.apply_symm_apply y.val)⟩

end Matrices

section Pullback
variable {Γ Δ : Type*} [Group Γ] [Group Δ] {T V : Type*} [Field T] [AddCommGroup V] [Module T V]

theorem surjectivePullback_range (p : Γ →* Δ) (onto : Function.Surjective p)
    (r : Representation T Δ V) : (r.comp p).toHomUnits.range = r.toHomUnits.range := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨p x, Units.ext rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := onto x
    exact ⟨y, Units.ext rfl⟩
end Pullback

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra (LaurentSeries GeometricConstants) Ω]
  (n : ℕ) (κ : GeometricConstantsˣ)
variable {T : Type} [Field T] {V : Type*} [AddCommGroup V] [Module T V] [FiniteDimensional T V]
  (r : Representation T (FiniteEtaleFundamentalGroup ((descendedPoint (k := GeometricConstants) (Ω := Ω) grossInverseUnit) ≫ grossToDescendedSchemeMap n κ)) V)
  (rank : Module.finrank T V = D n)

/-- The normalized pullback and the unscaled Katz descent have identical
matrix image. After scalar extension, the finite image already contains
every geometric point of its Zariski closure. -/
theorem descendedGeometricMatrixImage (invariance : FrobeniusFactorEtaleInvariance)
    (finiteImage : Nonempty ((r.comp (grossToDescendedFundamentalGroup (Ω := Ω) n κ)).toHomUnits.range ≃* G n)) :
    let H := (suzukiScalarExtension n r rank).toHomUnits.range
    geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  rw [surjectivePullback_range (grossToDescendedFundamentalGroup (Ω := Ω) n κ) (grossToDescendedFundamentalGroup_surjective n κ invariance)] at finiteImage
  obtain ⟨e⟩ := (suzukiScalarExtension_image n r rank).mp finiteImage
  letI := Finite.of_injective _ e.injective
  exact ⟨finite_geometricMatrixPoints _ _, ⟨e⟩⟩

end Suzuki.GrossMonodromy
