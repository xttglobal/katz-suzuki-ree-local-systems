/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASClosedFibre

/-! # The closed fibre over a field identified with the residue field

Let `O` be local with residue field `κ`, let `e : κ ≃+* k` be a ring isomorphism onto a
field `k`, and let `F₂ : k[X]` be the reduction of `F` read through `e`
(`hF₂ : F.map (residueMap e) = F₂`). Then

  `residueIdentifyIso e p m F hF F₂ hF₂ h₂ : asModel k p m F₂ h₂ ≅ closedFibre (asStructure O p m F hF)`

with `…_inclusion`, `…_structure`, `…_affineChart`, `…_infinityChart`. The chart maps are
`Spec` of `asAffineBaseChangeTo`, `asInfinityBaseChangeTo` (`Z ↦ Z`, `W ↦ W`, coefficients
through `residueMap e = e ∘ residue`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false

section Generic
variable {O : Type} [CommRing O] [IsLocalRing O] {k : Type} [Field k]
  (e : IsLocalRing.ResidueField O ≃+* k)

/-- `O → κ ≃ k`. -/
def residueMap : O →+* k := (e : IsLocalRing.ResidueField O →+* k).comp (IsLocalRing.residue O)

variable (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X]) (hF : F.natDegree ≤ p * m) (F₂ : k[X])
  (hF₂ : F.map (residueMap e) = F₂) (h₂ : F₂.natDegree ≤ p * m)

/-- The affine chart ring map `O[Z][W]/(W^p − W − F) → k[Z][W]/(W^p − W − F₂)`. -/
def asAffineBaseChangeTo : asAffineRing O p F →+* asAffineRing k p F₂ :=
  rootMap (mapRingHom (residueMap e)) _ _ (by rw [primeASPolynomial_map, coe_mapRingHom, hF₂])

/-- The infinity chart ring map. -/
def asInfinityBaseChangeTo : asInfinityRing O p m F →+* asInfinityRing k p m F₂ :=
  rootMap (mapRingHom (residueMap e)) _ _ (by rw [asInfinityPolynomial_map, hF₂])

include hF₂ in
/-- The morphism `asModel k p m F₂ ⟶ asModel O p m F`. -/
def residueIdentifyMap : asModel k p m F₂ h₂ ⟶ asModel O p m F hF := by
  subst hF₂
  exact asBaseChangeMap (residueMap e) p m F hF h₂

theorem asAffineChart_residueIdentifyMap :
    asAffineChart k p m F₂ h₂ ≫ residueIdentifyMap e p m F hF F₂ hF₂ h₂ =
      Spec.map (CommRingCat.ofHom (asAffineBaseChangeTo e p F F₂ hF₂)) ≫ asAffineChart O p m F hF := by
  subst hF₂
  exact asAffineChart_baseChangeMap (residueMap e) p m F hF h₂

theorem asInfinityChart_residueIdentifyMap :
    asInfinityChart k p m F₂ h₂ ≫ residueIdentifyMap e p m F hF F₂ hF₂ h₂ =
      Spec.map (CommRingCat.ofHom (asInfinityBaseChangeTo e p m F F₂ hF₂)) ≫
        asInfinityChart O p m F hF := by
  subst hF₂
  exact asInfinityChart_baseChangeMap (residueMap e) p m F hF h₂

/-- The closed-fibre square, with the base `Spec k ≅ Spec κ`, is cartesian. -/
theorem residueIdentify_isPullback :
    IsPullback (residueIdentifyMap e p m F hF F₂ hF₂ h₂)
      (asStructure k p m F₂ h₂ ≫
        Spec.map (CommRingCat.ofHom (e : IsLocalRing.ResidueField O →+* k)))
      (asStructure O p m F hF) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) := by
  subst hF₂
  refine (asBaseChange_isPullback (residueMap e) p m F hF h₂).of_iso (Iso.refl _) (Iso.refl _)
    (Scheme.Spec.mapIso e.toCommRingCatIso.op) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
    rfl
  · simp
  · simp
  · simp only [Iso.refl_hom, Category.comp_id]
    change _ = Spec.map (CommRingCat.ofHom (e : IsLocalRing.ResidueField O →+* k)) ≫ _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl

/-- **`asModel k p m F₂ ≅ closedFibre (asStructure O p m F hF)`.** -/
def residueIdentifyIso :
    asModel k p m F₂ h₂ ≅ Ree.ChartImage.closedFibre (asStructure O p m F hF) :=
  (residueIdentify_isPullback e p m F hF F₂ hF₂ h₂).isoPullback

theorem residueIdentifyIso_inclusion :
    (residueIdentifyIso e p m F hF F₂ hF₂ h₂).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure O p m F hF) =
      residueIdentifyMap e p m F hF F₂ hF₂ h₂ :=
  IsPullback.isoPullback_hom_fst _

theorem residueIdentifyIso_structure :
    (residueIdentifyIso e p m F hF F₂ hF₂ h₂).hom ≫
        pullback.snd (asStructure O p m F hF) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) =
      asStructure k p m F₂ h₂ ≫
        Spec.map (CommRingCat.ofHom (e : IsLocalRing.ResidueField O →+* k)) :=
  IsPullback.isoPullback_hom_snd _

theorem residueIdentifyIso_affineChart :
    asAffineChart k p m F₂ h₂ ≫ (residueIdentifyIso e p m F hF F₂ hF₂ h₂).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure O p m F hF) =
      Spec.map (CommRingCat.ofHom (asAffineBaseChangeTo e p F F₂ hF₂)) ≫ asAffineChart O p m F hF := by
  rw [residueIdentifyIso_inclusion, asAffineChart_residueIdentifyMap]

theorem residueIdentifyIso_infinityChart :
    asInfinityChart k p m F₂ h₂ ≫ (residueIdentifyIso e p m F hF F₂ hF₂ h₂).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure O p m F hF) =
      Spec.map (CommRingCat.ofHom (asInfinityBaseChangeTo e p m F F₂ hF₂)) ≫
        asInfinityChart O p m F hF := by
  rw [residueIdentifyIso_inclusion, asInfinityChart_residueIdentifyMap]

/-- Reduction to `X²`: if `F̄ = X²` then `F.map (residueMap e) = X²`. -/
theorem residueMap_square (hred : F.map (IsLocalRing.residue O) = X ^ 2) :
    F.map (residueMap e) = X ^ 2 := by
  rw [residueMap, ← Polynomial.map_map, hred]
  simp

end Generic

end Katz.ComponentModel
