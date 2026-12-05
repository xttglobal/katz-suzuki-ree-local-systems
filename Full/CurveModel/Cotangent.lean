/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Free

/-! The cotangent space of a formally smooth local algebra with formally smooth
residue field embeds in the fibre of the Kähler differentials (Stacks 031I via
`Algebra.FormallySmooth.iff_split_injection`). -/
noncomputable section
namespace Full.CurveModel
open IsLocalRing TensorProduct KaehlerDifferential
universe u

theorem finrank_cotangentSpace_le {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [Algebra.FormallySmooth R A] [Algebra.FormallySmooth R (ResidueField A)]
    [Module.Free A Ω[A⁄R]] [Module.Finite A Ω[A⁄R]] :
    Module.finrank (ResidueField A) (CotangentSpace A) ≤ Module.finrank A Ω[A⁄R] := by
  let κ := ResidueField A
  have hsurj : Function.Surjective (algebraMap A κ) := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := R) (P := A) (A := κ)
    hsurj).mp inferInstance
  have hinj : Function.Injective (kerCotangentToTensor R A κ) :=
    Function.LeftInverse.injective (g := l) (fun x => by
      simpa using congrArg (fun m => m x) hl)
  have hI : maximalIdeal A = RingHom.ker (algebraMap A κ) := (Ideal.mk_ker).symm
  let g : CotangentSpace A →ₗ[A] κ ⊗[A] Ω[A⁄R] :=
    kerCotangentToTensor R A κ ∘ₗ (Ideal.Cotangent.equivOfEq _ _ hI).toLinearMap
  have hg : Function.Injective g := hinj.comp (Ideal.Cotangent.equivOfEq _ _ hI).injective
  let g' : CotangentSpace A →ₗ[κ] κ ⊗[A] Ω[A⁄R] := LinearMap.extendScalarsOfSurjective hsurj g
  have hg' : Function.Injective g' := hg
  calc Module.finrank κ (CotangentSpace A) ≤ Module.finrank κ (κ ⊗[A] Ω[A⁄R]) :=
        LinearMap.finrank_le_finrank_of_injective hg'
    _ = Module.finrank A Ω[A⁄R] := Module.finrank_baseChange

end Full.CurveModel
