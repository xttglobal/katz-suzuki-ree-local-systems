/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyLisse
import SuzukiSummandDimension

/-! Lisse monodromy on the named Fourier stalk and its named
point endomorphism. The comparison is performed before the geometric
point is specialized to the Gross and chart field presentations. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial
set_option autoImplicit false

variable {k Ω : Type} [Field k] [CharP k 2] [Field Ω] [IsAlgClosed Ω]
  (f : W₂ k[X][X]) (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme}
  (j : X ⟶ Spec (.of k[X])) (x : Spec (.of Ω) ⟶ X)
  (y : Spec (.of Ω) ⟶ Spec (.of k[X])) (hy : x ≫ j = y)

structure FourierStalkAction where
  action : Representation (fourthCoefficientField ℓ) (FiniteEtaleFundamentalGroup x)
    (CoverInclusion.geomV f ℓ y)
  atPoint (g : FiniteEtaleFundamentalGroup x) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (hs : s.hom ≫ x = x) (hg : g = finiteEtaleFiberPrecompose x s hs)
    (t : Spec (.of Ω) ⟶ Spec (.of Ω)) (ht : t ≫ y = y) (he : s.hom = t) :
    action g = CoverInclusion.geometricEnd f ℓ y t ht

def LisseStalkMonodromy.asFourierAction
    (L : LisseStalkMonodromy (E := fourthCoefficientField ℓ) j x y hy (CoverInclusion.V f ℓ)) :
    FourierStalkAction f ℓ x y where
  action := L.action
  atPoint := L.geometricPoint

theorem LisseStalkMonodromy.fourierAtPoint
    (L : LisseStalkMonodromy (E := fourthCoefficientField ℓ) j x y hy (CoverInclusion.V f ℓ))
    (g : FiniteEtaleFundamentalGroup x) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (hs : s.hom ≫ x = x) (hg : g = finiteEtaleFiberPrecompose x s hs)
    (t : Spec (.of Ω) ⟶ Spec (.of Ω)) (ht : t ≫ y = y) (he : s.hom = t) :
    L.action g = CoverInclusion.geometricEnd f ℓ y t ht :=
  (L.asFourierAction f ℓ j x y hy).atPoint g s hs hg t ht he

/-- Compare a whole inertia representation in one application. Only the
point and fibre-precomposition identities need to be checked after
specializing the scheme and the sheaf. -/
theorem LisseStalkMonodromy.fourierRestriction
    (L : LisseStalkMonodromy (E := fourthCoefficientField ℓ) j x y hy (CoverInclusion.V f ℓ))
    {I : Type*} [Group I] (i : I →* FiniteEtaleFundamentalGroup x)
    (R : Representation (fourthCoefficientField ℓ) I (CoverInclusion.geomV f ℓ y))
    (s : I → (Spec (.of Ω) ≅ Spec (.of Ω)))
    (hs : ∀ a, (s a).hom ≫ x = x)
    (hg : ∀ a, i a = finiteEtaleFiberPrecompose x (s a) (hs a))
    (t : I → (Spec (.of Ω) ⟶ Spec (.of Ω))) (ht : ∀ a, t a ≫ y = y)
    (he : ∀ a, (s a).hom = t a) (localAction : ∀ a, R a = CoverInclusion.geometricEnd f ℓ y (t a) (ht a)) :
    L.action.comp i = R := by
  apply MonoidHom.ext
  intro a
  exact (L.fourierAtPoint f ℓ j x y hy (i a) (s a) (hs a) (hg a) (t a) (ht a) (he a)).trans
    (localAction a).symm

end Suzuki.GrossMonodromy
