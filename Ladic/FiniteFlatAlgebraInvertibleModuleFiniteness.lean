/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.DFinsupp

/-! Restricting an arbitrary invertible module along a finite projective
algebra gives a finite projective coefficient module. In particular this
applies to an arbitrary line restricted to a finite-flat divisor; no
trivialization or free-line hypothesis is required. -/
noncomputable section
namespace Ladic
variable {B Q M : Type*} [CommRing B] [CommRing Q] [Algebra B Q]
  [AddCommGroup M] [Module Q M] [Module B M] [IsScalarTower B Q M]
  [Module.Finite B Q] [Module.Projective B Q] [Module.Invertible Q M]

include Q

theorem finiteFlatAlgebraInvertibleModule_finite : Module.Finite B M :=
  Module.Finite.trans Q M

theorem finiteFlatAlgebraInvertibleModule_projective : Module.Projective B M := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective Q M
  letI : Module.Projective B (Fin n → Q) :=
    Module.Projective.of_equiv'
      (DFinsupp.linearEquivFunOnFintype : (Π₀ _ : Fin n, Q) ≃ₗ[B] (Fin n → Q))
  apply Module.Projective.of_split (g.restrictScalars B) (f.restrictScalars B)
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun hfg x

theorem finiteFlatAlgebraInvertibleModule_finitePresentation : Module.FinitePresentation B M := by
  letI : Module.Finite B M := finiteFlatAlgebraInvertibleModule_finite (B := B) (Q := Q) (M := M)
  letI : Module.Projective B M := finiteFlatAlgebraInvertibleModule_projective (B := B) (Q := Q) (M := M)
  exact Module.finitePresentation_of_projective B M
end Ladic
