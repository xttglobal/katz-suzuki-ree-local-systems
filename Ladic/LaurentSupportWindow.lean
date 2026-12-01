/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Int.Interval

/-! Finite windows and one-sided exponent bounds for Laurent coordinates. -/
@[expose] public noncomputable section
namespace Ladic
open LaurentPolynomial
variable (K : Type*) [Field K]

def laurentAbove (d : ℤ) : Submodule K (LaurentPolynomial K) :=
  AddMonoidAlgebra.supported K K (Set.Iic d)

def laurentBelow (d : ℤ) : Submodule K (LaurentPolynomial K) :=
  AddMonoidAlgebra.supported K K (Set.Ici d)

def laurentWindow (lo hi : ℤ) : Submodule K (LaurentPolynomial K) :=
  AddMonoidAlgebra.supported K K (Set.Icc lo hi)

instance laurentWindow_finite (lo hi : ℤ) : Module.Finite K (laurentWindow K lo hi) := by
  apply Module.Finite.of_fg
  rw [laurentWindow, AddMonoidAlgebra.supported_eq_span_single]
  exact Submodule.fg_span ((Set.finite_Icc lo hi).image (fun i => AddMonoidAlgebra.single i (1 : K)))

theorem laurentWindow_of_bounds {lo hi : ℤ} {x : LaurentPolynomial K}
    (hl : x ∈ laurentBelow K lo) (hh : x ∈ laurentAbove K hi) :
    x ∈ laurentWindow K lo hi := by
  intro z hz
  exact ⟨hl hz, hh hz⟩

theorem toLaurent_mem_below (p : Polynomial K) : p.toLaurent ∈ laurentBelow K 0 := by
  intro z hz
  change z ∈ p.toLaurent.coeff.support at hz
  rw [support_coeff_toLaurent] at hz
  obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hz
  exact Int.natCast_nonneg m

theorem laurentAbove_T_neg {d : ℤ} {x : LaurentPolynomial K}
    (hx : x ∈ laurentAbove K d) (m : ℕ) : T (-(m : ℤ)) * x ∈ laurentAbove K d := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset x (1 : K) (-(m : ℤ)) hz)
  have h := hx ha
  change a ≤ d at h
  change -(m : ℤ) + a ≤ d
  have hm := Int.natCast_nonneg m
  omega

theorem laurent_coordinates_finite {I V : Type*} [Finite I] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (f : V →ₗ[K] (I → LaurentPolynomial K))
    (hf : Function.Injective f) (lo hi : ℤ)
    (hbound : ∀ x : S, ∀ i, f x i ∈ laurentWindow K lo hi) : Module.Finite K S := by
  let g : S →ₗ[K] (I → laurentWindow K lo hi) :=
    { toFun := fun x i => ⟨f x i, hbound x i⟩
      map_add' := fun x y => by funext i; apply Subtype.ext; exact congrFun (f.map_add x y) i
      map_smul' := fun a x => by funext i; apply Subtype.ext; exact congrFun (f.map_smul a x) i }
  apply Module.Finite.of_injective g
  intro x y h
  apply Subtype.ext
  apply hf
  funext i
  exact congrArg Subtype.val (congrFun h i)

end Ladic
