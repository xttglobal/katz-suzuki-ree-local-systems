/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymInfinityChart
import ReePrymWeilSlopes

/-! Rational points as morphisms over Spec K, and the unique infinite
place in the function field of each Artin–Schreier equation. -/
noncomputable section
namespace Ree.DefiningField
open Ladic Polynomial AlgebraicGeometry CategoryTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {K : Type} [Field K]

def affineSchemePoints (A : Type) [CommRing A] [Algebra K A] :=
  {p : Spec (.of K) ⟶ Spec (.of A) //
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = 𝟙 _}

def affinePointsOver (E A : Type) [Field E] [Algebra K E] [CommRing A] [Algebra K A] :=
  {p : Spec (.of E) ⟶ Spec (.of A) //
    p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = Spec.map (CommRingCat.ofHom (algebraMap K E))}

def extensionAlgebraPointsAsScheme (E A : Type) [Field E] [Algebra K E] [CommRing A] [Algebra K A] :
    (A →ₐ[K] E) ≃ affinePointsOver (K := K) E A where
  toFun g := ⟨Spec.map (CommRingCat.ofHom g.toRingHom), by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext g.comp_algebraMap⟩
  invFun p := { (Spec.preimage p.val).hom with
    commutes' := fun x => by
      have h := congrArg Spec.preimage p.property
      simp only [Spec.preimage_comp,Spec.preimage_map] at h
      exact congrArg (fun u : CommRingCat.of K ⟶ CommRingCat.of E => u x) h }
  left_inv g := by
    apply AlgHom.coe_ringHom_injective
    change (Spec.preimage (Spec.map (CommRingCat.ofHom g.toRingHom))).hom = g.toRingHom
    rw [Spec.preimage_map]
    rfl
  right_inv p := Subtype.ext (Spec.map_preimage p.val)

def algebraPointsAsScheme (A : Type) [CommRing A] [Algebra K A] :
    (A →ₐ[K] K) ≃ affineSchemePoints (K := K) A := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := Spec.map_id _
  simpa only [affinePointsOver,affineSchemePoints,h] using extensionAlgebraPointsAsScheme (K := K) K A

def prymAffineSchemePoints (f : K[X]) :
    ASPoints (fun x => f.eval x) ≃ affineSchemePoints (K := K) (PrimeASAlgebra 3 f) :=
  (asPointsEquiv f).trans (algebraPointsAsScheme _)

/-- The valuation equation is derived from the function-field
coordinates, without supplying a pointwise Artin–Schreier equation. -/
theorem actualAS_infinite_places [CharP K 3] (f : K[X])
    (d : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) {F : Type*} [Field F] [Algebra K F]
    (ιA : PrimeASAlgebra 3 f →ₐ[K] F) {I : Type*} [Fintype I]
    (w : I → Valuation F (WithZero (Multiplicative ℤ))) [∀ i, (w i).IsTrivialOn K]
    (e res : I → ℕ) (epos : ∀ i, 0 < e i) (dpos : ∀ i, 0 < res i)
    (pole : ∀ i, w i (ιA (algebraMap K[X] (PrimeASAlgebra 3 f) X)) = WithZero.exp (e i : ℤ))
    (fundamental : ∑ i, e i * res i = 3) :
    ∃ i : I, (∀ j, j = i) ∧ e i = 3 ∧ res i = 1 := by
  let x := ιA (algebraMap K[X] (PrimeASAlgebra 3 f) X)
  let y := ιA (primeASGenerator 3 f)
  have evalMap : ιA.comp (AdjoinRoot.ofAlgHom (S := K) (primeASPolynomial 3 f)) = aeval x :=
    Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  have h : y^3-y = aeval x f := by
    change (ιA (primeASGenerator 3 f))^3 - ιA (primeASGenerator 3 f) = _
    rw [← map_pow, ← map_sub, primeASGenerator_equation]
    exact DFunLike.congr_fun evalMap f
  exact onePole_unique_degreeOne e res epos dpos (fun i =>
    onePole_ramification f d prime x y h (w i) (e i) (epos i) (pole i)) fundamental

end Ree.DefiningField
