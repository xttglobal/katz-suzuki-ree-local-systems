/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiNuPoints
import Full.ComponentModel.SuzukiNuProps

/-! # Suzuki (ν): `ν₀` is a finite universal homeomorphism

Instances for `ν₀` (`Surjective` is the instance `nu0_surjective` of `SuzukiNuPoints`):
* `nu0_isFinite`, `nu0_isIntegralHom` (proper and injective, `SuzukiNuProps`);
* `nu0_universallyInjective'` (`SuzukiNuPoints.nu0_universallyInjective`);
* `nu0_universalHomeomorphism` (Stacks 04DF: integral, universally injective, surjective).
-/
noncomputable section
namespace Suzuki.ComponentModel.Nu
open Suzuki Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits
  AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [CharP K 2] (n : ℕ) {a : K} (ha : a ≠ 0)
  (F₀ : K[X]) (hF₀ : F₀ = C a * X)
  (G : asAffineRing K 2 F₀) (hG : G = wittCoverG F₀ (quadraticSecond n (C a * X)))
  (m : ℕ) (hm : 1 ≤ m) (hFd : F₀.natDegree ≤ 2 * m) (M : ℕ) (hM : h n + 1 ≤ 2 * M)
  (G' : asInfinityRing K 2 m F₀)
  (hGc : asInfinityOverlap hFd G' =
    asInfinityOverlap hFd (asInfinityCoordinate K 2 m F₀) ^ (2 * M) * asAffineOverlap G)

instance nu0_isFinite : IsFinite (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) :=
  nu0_isFinite_of_injective n ha F₀ hF₀ G hG m hm hFd M hM G' hGc
    (nu0_injective n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)

instance nu0_isIntegralHom : IsIntegralHom (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) :=
  nu0_isIntegralHom_of_injective n ha F₀ hF₀ G hG m hm hFd M hM G' hGc
    (nu0_injective n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)

instance nu0_universallyInjective' :
    UniversallyInjective (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) :=
  nu0_universallyInjective n ha F₀ hF₀ G hG m hm hFd M hM G' hGc

/-- **`ν₀` is a finite universal homeomorphism.** -/
theorem nu0_universalHomeomorphism :
    IsFinite (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) ∧
      IsIntegralHom (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) ∧
      UniversallyInjective (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) ∧
      Surjective (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Suzuki.ComponentModel.Nu

#print axioms Suzuki.ComponentModel.Nu.nu0_isFinite
#print axioms Suzuki.ComponentModel.Nu.nu0_isIntegralHom
#print axioms Suzuki.ComponentModel.Nu.nu0_universallyInjective'
#print axioms Suzuki.ComponentModel.Nu.nu0_surjective
#print axioms Suzuki.ComponentModel.Nu.nu0_universalHomeomorphism
