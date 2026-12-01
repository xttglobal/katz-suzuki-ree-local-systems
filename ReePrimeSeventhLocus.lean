/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrimeOrbitBranch

/-! On the original proper equation curve the degree-seven locus is stable
under prime coefficient Frobenius. Its image in the branch-zero chart has
prime-field coordinate whenever it consists of a single nonzero finite value. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry CoordinateChange
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The orbit theorem on the original curve implies a singleton image under
the quotient. Only transitivity from the given point is needed. -/
theorem seventhImage_of_orbit {n : ℕ} {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (transitive : ∀ y ∈ originalSeventhLocus n, ∃ g : ReeMatrixGroup n,
      (matrixCurveAction n g).hom x = y) :
    orbitCover n '' originalSeventhLocus n = {orbitCover n x} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, rfl⟩ := transitive y hy
    have h := congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
      (reeQuotientCurve_invariant n g)
    exact congrArg (originalReeOrbitSumCoordinateCurve n).hom h
  · rintro rfl
    exact ⟨x,hx,rfl⟩

/-- The branch-zero value of a singleton image of the seventh locus. The
geometric input is the image formulation of the single-orbit assertion. -/
theorem primeBranchValue_of_seventhImage {n : ℕ} (hn : 1 ≤ n)
    (c : LaurentTower.Constants n)
    (image_eq : orbitCover n '' originalSeventhLocus n = {baseFinitePoint n c}) :
    (c - originalOrbitTameValue hn)^3 = c - originalOrbitTameValue hn := by
  have hc : baseFinitePoint n c ∈ orbitCover n '' originalSeventhLocus n := image_eq ▸ (by simp)
  obtain ⟨x, hx, hxc⟩ := hc
  have mem := (primeEquationCurve_seventh n x).mpr hx
  have hm : orbitCover n ((primeEquationCurve n).hom x) ∈ orbitCover n '' originalSeventhLocus n :=
    ⟨_,mem,rfl⟩
  rw [image_eq] at hm
  have he := congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x) (primeOrbitCover_equivariant n)
  change orbitCover n ((primeEquationCurve n).hom x) = (primeOrbitBaseCurve n).hom (orbitCover n x) at he
  change orbitCover n ((primeEquationCurve n).hom x) = baseFinitePoint n c at hm
  rw [hxc] at he
  have hp : baseFinitePoint n c = baseFinitePoint n (primeConstants n c) :=
    (primeOrbitBaseCurve n).hom.isOpenEmbedding.injective (he.symm.trans (hm.trans (primeOrbitBase_finitePoint n c).symm))
  change primeConstants n (c - originalOrbitTameValue hn) = _
  rw [map_sub, ← baseFinitePoint_injective n hp, primeOrbitTameValue hn]

theorem primeBranchValue_sign {n : ℕ} (hn : 1 ≤ n) (c : LaurentTower.Constants n)
    (image_eq : orbitCover n '' originalSeventhLocus n = {baseFinitePoint n c})
    (distinct : c ≠ originalOrbitTameValue hn) :
    c - originalOrbitTameValue hn = 1 ∨ c - originalOrbitTameValue hn = -1 := by
  let z := c - originalOrbitTameValue hn
  have hz : z^3 = z := primeBranchValue_of_seventhImage hn c image_eq
  have h : z * ((z-1)*(z+1)) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr distinct)) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by change z = -1; linear_combination h)

end Ree.RationalEquationField
