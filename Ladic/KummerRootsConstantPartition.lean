/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootsRepresentableAlgebra
public import Ladic.SplitAlgebraSectionPartition
public import Mathlib.RingTheory.Etale.Field

@[expose] public noncomputable section
open scoped BigOperators
universe u
namespace Ladic

/-- Every nth root of unity over an arbitrary algebra over a separably
closed field is, on a finite idempotent partition, a root from the field.
The finite partition is constructed from the finite etale Kummer algebra.
In particular this does not assert that every global root over a
disconnected algebra is one constant. -/
theorem rootsOfUnity_exists_constant_idempotent_partition
    (K : Type u) [Field K] [IsSepClosed K]
    (S : Type*) [CommRing S] [Algebra K S]
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : K))
    (x : rootsOfUnity n S) :
    ∃ (I : Type u) (_ : Fintype I) (d : I → S) (ζ : I → rootsOfUnity n K),
      (∑ i, d i) = 1 ∧ (∀ i, d i * d i = d i) ∧
        (∀ i, d i * (x.val : S) = d i * algebraMap K S (ζ i).val) := by
  classical
  let A := KummerRootAlgebra n (1 : Kˣ)
  letI : Algebra.Etale K A := kummerRootAlgebra_etale n hn (1 : Kˣ) hnUnit
  letI : Module.Finite K A := kummerRootAlgebra_finite n hn (1 : Kˣ)
  letI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  let e : A ≃ₐ[K] (PrimeSpectrum A → K) :=
    Algebra.FormallyEtale.equivPiOfIsSepClosed K A
  let f : A →ₐ[K] S := (kummerRootHomEquivRootsOfUnity n hn).symm x
  let t : A := kummerRootGenerator n (1 : Kˣ)
  let ζ : PrimeSpectrum A → rootsOfUnity n K := fun i =>
    kummerRootHomEquivRootsOfUnity n hn ((Pi.evalAlgHom K (fun _ : PrimeSpectrum A => K) i).comp
      e.toAlgHom)
  have hf : f t = (x.val : S) := by
    exact congrArg (fun z : rootsOfUnity n S => (z.val : S))
      ((kummerRootHomEquivRootsOfUnity (R := K) (S := S) n hn).apply_symm_apply x)
  obtain ⟨d, hd, hidem, hsection⟩ := splitAlgebraSection_idempotent_partition e f t
  refine ⟨PrimeSpectrum A, inferInstance, d, ζ, hd, hidem, ?_⟩
  intro i
  change d i * (x.val : S) = d i * algebraMap K S (e t i)
  rw [← hf]
  exact hsection i

end Ladic
