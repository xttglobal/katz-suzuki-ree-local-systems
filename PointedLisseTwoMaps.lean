/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PointedLissePullback

/-! Two composed pullbacks with one chosen path and the other three
geometric points given by composition. -/
noncomputable section
namespace Katz
open CategoryTheory AlgebraicGeometry Ladic
open scoped Padic
set_option backward.isDefEq.respectTransparency false
theorem PointedLisseFunctoriality.twoPullbacksWithPath {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (std : PointedLisseFunctoriality ℓ E) {Q R S Ω : Type}
    [CommRing Q] [IsDomain Q] [IsIntegrallyClosed Q] [IsNoetherianRing Q]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsNoetherianRing S]
    [Field Ω] [IsAlgClosed Ω] {Y Y' : Scheme}
    (p : Spec (.of Q) ⟶ Y) (f : Y ⟶ Spec (.of R))
    (j : Spec (.of Q) ⟶ Y') (g : Y' ⟶ Spec (.of S))
    (x : Spec (.of Ω) ⟶ Spec (.of Q)) (ξ : Spec (.of Ω) ⟶ Y)
    (ip : finiteEtaleGeometricFiber (x ≫ p) ≅ finiteEtaleGeometricFiber ξ)
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E))
    (B : SheafOfModules (largeCoefficientRing (Spec (.of S)) E))
    (d : ℕ) (u : IsUnit (ℓ : R)) (v : IsUnit (ℓ : S))
    (lA : IsLisseOfRank A d) (lB : IsLisseOfRank B d)
    (iso : (largeCoefficientPullback E (p ≫ f)).obj A ≅ (largeCoefficientPullback E (j ≫ g)).obj B) :
    Nonempty (Representation.Equiv
      ((std.realization (ξ ≫ f) A d u lA).action.comp ((finiteEtaleBaseChangeFundamentalGroupMap f ξ).comp
        (pullbackWithPath p x ξ ip)))
      (((std.realization ((x ≫ j) ≫ g) B d v lB).action.comp
        (finiteEtaleBaseChangeFundamentalGroupMap g (x ≫ j))).comp (finiteEtaleBaseChangeFundamentalGroupMap j x))) := by
  have h := std.twoPullbacks p f j g x ξ (x ≫ j) (ξ ≫ f) ((x ≫ j) ≫ g)
    ip (Iso.refl _) (Iso.refl _) (Iso.refl _) A B d u v lA lB iso
  rw [pullbackWithPath_refl f ξ, pullbackWithPath_refl g (x ≫ j), pullbackWithPath_refl j x] at h
  exact h

end Katz
