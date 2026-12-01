/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrimeSeventhLocus
import ReeMarkedObstruction
import Ree.MatrixDegreeDExists

/-! The Frobenius deck element of the seventh orbit, and the trace
obstruction for its degree-D representation. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Module DefiningField
set_option autoImplicit false
local instance (n : ℕ) : Fintype (ReeField n) := Fintype.ofFinite _
local instance (n : ℕ) : DecidableEq (ReeField n) := Classical.decEq _

private theorem qCurve_seventh {n : ℕ} {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n) :
    (originalEquationQFrobeniusCurve n).hom x ∈ originalSeventhLocus n := by
  let Q : gluedScheme n → gluedScheme n := (originalEquationQFrobeniusCurve n).hom
  change Q^[7] x = x ∧ Q x ≠ x at hx
  change Q^[7] (Q x) = Q x ∧ Q (Q x) ≠ Q x
  exact ⟨((Function.Commute.self_iterate Q 7) x).symm.trans (congrArg Q hx.1),
    fun h => hx.2 ((originalEquationQFrobeniusCurve n).hom.isOpenEmbedding.injective h)⟩

/-- On a point of exact degree seven, simple transitivity identifies the
q-Frobenius with a unique Ree matrix, of exact order seven. -/
theorem seventhDeckFrobenius {n : ℕ} {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (transitive : ∀ y ∈ originalSeventhLocus n, ∃ g : ReeMatrixGroup n,
      (matrixCurveAction n g).hom x = y)
    (free : ∀ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = x → g = 1) :
    ∃ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = (originalEquationQFrobeniusCurve n).hom x ∧
      g ^ 7 = 1 ∧ g ≠ 1 := by
  obtain ⟨g,hg⟩ := transitive _ (qCurve_seventh hx)
  let Q : gluedScheme n → gluedScheme n := (originalEquationQFrobeniusCurve n).hom
  have step (a : ReeMatrixGroup n) (y : gluedScheme n) :
      Q ((matrixCurveAction n a).hom y) = (matrixCurveAction n a).hom (Q y) :=
    (congrArg (fun f : gluedScheme n ⟶ gluedScheme n => f y)
      (originalEquationQFrobeniusCurve_commutes n a)).symm
  have power (k : ℕ) : (matrixCurveAction n (g^k)).hom x = Q^[k] x := by
    induction k with
    | zero => rw [pow_zero, map_one]; rfl
    | succ k ih =>
      rw [pow_succ, matrixCurveAction_mul_apply, hg, Function.iterate_succ_apply', ← ih, step]
  refine ⟨g,hg,free _ ((power 7).trans hx.1), ?_⟩
  rintro rfl
  rw [map_one] at hg
  exact hx.2 hg.symm

/-- The normalized Fourier trace at one excludes the positive sign. The
comparison is on the chosen seventh-orbit Frobenius of the degree-D
matrix representation; its seventh-power identity is deduced. -/
theorem negativeBranchValue_of_markedTrace {n : ℕ} (hn : 1 ≤ n)
    {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (transitive : ∀ y ∈ originalSeventhLocus n, ∃ g : ReeMatrixGroup n,
      (matrixCurveAction n g).hom x = y)
    (free : ∀ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = x → g = 1)
    (c : LaurentTower.Constants n) (atMark : orbitCover n x = baseFinitePoint n c)
    (distinct : c ≠ originalOrbitTameValue hn) (t : ReeField n)
    (parameter : algebraMap (ReeField n) (LaurentTower.Constants n) t = c - originalOrbitTameValue hn)
    (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0)
    (traceAtMark : ∀ g : ReeMatrixGroup n,
      (matrixCurveAction n g).hom x = (originalEquationQFrobeniusCurve n).hom x →
      ∃ u : ℂ, ‖u‖ = 1 ∧ normalizedTrace n φ t =
        u * LinearMap.trace ℂ _ (matrixRepresentation (matrixDegreeDRep (E := ℂ) n) g)) :
    c - originalOrbitTameValue hn = -1 := by
  have imageEq := seventhImage_of_orbit hx transitive
  rw [atMark] at imageEq
  apply (primeBranchValue_sign hn c imageEq distinct).resolve_left
  intro hpos
  have h1 : t = 1 := (algebraMap (ReeField n) (LaurentTower.Constants n)).injective
    ((parameter.trans hpos).trans (map_one _).symm)
  obtain ⟨g, hg, h7, _⟩ := seventhDeckFrobenius hx transitive free
  obtain ⟨u,hu,he⟩ := traceAtMark g hg
  rw [h1] at he
  let ρ := matrixRepresentation (matrixDegreeDRep (E := ℂ) n)
  have order : (ρ g)^7 = 1 := by rw [← map_pow, h7, map_one]
  exact GrossMarkedPoint.unscaled_marked_obstruction n φ hp (V := Fin (D n) → ℂ)
    (by simp) (ρ g) order u hu he

end Ree.RationalEquationField
