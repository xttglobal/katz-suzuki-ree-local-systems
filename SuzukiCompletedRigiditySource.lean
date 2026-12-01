/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossValuedClosure
import SuzukiBorelQuotient
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The absolute Galois group of the Laurent field acts through the
valuation-preserving automorphisms of its completed algebraic closure.
The algebraic core and the complete field are distinct objects here. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
abbrev closureAlgebraicCore := algebraicClosure F C.Ω
instance closureCore_isAlgClosed : IsAlgClosed (closureAlgebraicCore n C) :=
  IsAlgClosure.isAlgClosed F

/-- Every automorphism of the algebraic closure of the Laurent field
extends isometrically to the given complete geometric field. -/
theorem closureAlgebraicCore_lift (std : CompleteValuationTheory)
    (extend : ChartInertia.IsometricAutomorphismExtension)
    (s : closureAlgebraicCore n C ≃ₐ[F] closureAlgebraicCore n C) :
    ∃ t : ChartInertia.preserving (B := F) C.value,
      ∀ a : closureAlgebraicCore n C, t.val (a : C.Ω) = (s a : C.Ω) := by
  let A := closureAlgebraicCore n C
  let i : A →+* C.Ω := algebraMap A C.Ω
  letI : HenselianLocalRing (grossBaseValue n).valuationSubring :=
    std.laurentHenselian GeometricConstants F (RingEquiv.refl _) (grossBaseValue n)
      (grossBaseValue_equiv n)
  have eqv : C.value.comap (i.comp s.toRingHom) = C.value.comap i := by
    apply std.unique F A (grossBaseValue n)
    · intro x
      change C.value (i (s (algebraMap F A x))) = _
      rw [s.commutes]
      exact C.restrictValue x
    · exact C.restrictValue
  have dense : Dense {x : WithAbs (valuationRealAbsoluteValue C.value) | IsAlgebraic A x.ofAbs} := by
    apply C.dense.mono
    intro x hx
    exact IsAlgebraic.tower_top A hx
  obtain ⟨t,ht,hts⟩ := extend C.value dense s.toRingEquiv
    (fun a => congrArg (fun v : Valuation A NNReal => v a) eqv)
  let u : C.Ω ≃ₐ[F] C.Ω :=
    { t with
      commutes' := fun x => (hts (algebraMap F A x)).trans (congrArg i (s.commutes x)) }
  exact ⟨⟨u, ht⟩,hts⟩

end Suzuki.GrossMonodromy
