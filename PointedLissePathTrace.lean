/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PointedLissePullback
import Mathlib.LinearAlgebra.Trace

/-! Traces of geometric-point automorphisms are independent of the path
chosen to a base point. The comparison applies to the given sheaf and
its two stalk realizations. -/
noncomputable section
namespace Katz
open CategoryTheory AlgebraicGeometry Ladic
open scoped Padic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private theorem pullbackWithPath_trans {X Y : Scheme} {Ω Ω' Ω'' : Type}
    [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω'] [Field Ω''] [IsAlgClosed Ω'']
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y) (z : Spec (.of Ω'') ⟶ Y)
    (r : finiteEtaleGeometricFiber (x ≫ f) ≅ finiteEtaleGeometricFiber y)
    (s : finiteEtaleGeometricFiber y ≅ finiteEtaleGeometricFiber z) :
    pullbackWithPath f x z (r ≪≫ s) =
      (Aut.autMulEquivOfIso s).toMonoidHom.comp (pullbackWithPath f x y r) := by
  apply MonoidHom.ext
  intro g
  apply Iso.ext
  simp [pullbackWithPath, Aut.autMulEquivOfIso, Category.assoc]

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] (std : PointedLisseFunctoriality ℓ E)
    {R Ω Ω' : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    (x : Spec (.of Ω) ⟶ Spec (.of R)) (y : Spec (.of Ω') ⟶ Spec (.of R))
    (r : finiteEtaleGeometricFiber x ≅ finiteEtaleGeometricFiber y)
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E)) (d : ℕ)
    (ell : IsUnit (ℓ : R)) (lisse : IsLisseOfRank A d)

theorem PointedLisseFunctoriality.alongPath :
    Nonempty (Representation.Equiv
      ((std.realization y A d ell lisse).action.comp (Aut.autMulEquivOfIso r).toMonoidHom)
      (std.realization x A d ell lisse).action) := by
  let X := Spec (.of R)
  let i := eqToIso (congrArg finiteEtaleGeometricFiber (Category.comp_id x))
  have h := std.twoPullbacks (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) x x x y x
    i i (i ≪≫ r) i A A d ell ell lisse lisse (Iso.refl _)
  rw [pullbackWithPath_trans] at h
  have e : pullbackWithPath (𝟙 X) x x i = MonoidHom.id _ := pullbackWithPath_identity x
  simpa only [e, MonoidHom.comp_id] using h

theorem PointedLisseFunctoriality.pathTrace (g : FiniteEtaleFundamentalGroup x) :
    LinearMap.trace E _ ((std.realization y A d ell lisse).action (Aut.autMulEquivOfIso r g)) =
      LinearMap.trace E _ ((std.realization x A d ell lisse).action g) := by
  obtain ⟨e⟩ := std.alongPath x y r A d ell lisse
  have h := e.conj_apply_self g
  exact (LinearMap.trace_conj' _ e.toLinearEquiv).symm.trans (congrArg (LinearMap.trace E _) h)

end Katz
