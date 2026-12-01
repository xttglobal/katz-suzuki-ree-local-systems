/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryExhaustion

/-! The full-chart comparison restricts to the Fourier character using
the very same two deck arrows. -/

noncomputable section
namespace Ree.LaurentTower

open AlgebraicGeometry CategoryTheory Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (n : ℕ) (s : L) (hs : s ≠ 0)
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable (ψ : E)
variable (quadratic cubic : CompactPairAut (reeResidueOpen n k))

def reeResidueCharacter : Submodule E (CompactHOne E (reeResidueOpen n k)) :=
  LinearMap.ker (compactHOneAction E quadratic + LinearMap.id) ⊓
    LinearMap.ker (compactHOneAction E cubic - ψ • LinearMap.id)

/-- Restrict the full comparison, keeping its underlying map and the
original two deck maps. -/
theorem originalReeCharacterSpecialization
    (e : CompactHOne E (reeResidueOpen n k) ≃ₗ[E] OriginalGeometryCompactHOne n s hs E)
    (hq : SmoothChartHOneNatural E e.toLinearMap quadratic
      (originalGeometryFibreQuadraticDeck n s hs))
    (hc : SmoothChartHOneNatural E e.toLinearMap cubic (originalGeometryFibreCubicDeck n s hs 1)) :
    ∃ f : reeResidueCharacter n E ψ quadratic cubic ≃ₗ[E] originalGeometryCharacter n s hs E ψ,
      ∀ x, (f x).val = e x.val := by
  have membership (x : CompactHOne E (reeResidueOpen n k)) :
      x ∈ reeResidueCharacter n E ψ quadratic cubic ↔ e x ∈ originalGeometryCharacter n s hs E ψ := by
    change e.toLinearMap.comp (compactHOneAction E quadratic) =
      (compactHOneAction E (originalGeometryFibreQuadraticDeck n s hs)).comp e.toLinearMap at hq
    change e.toLinearMap.comp (compactHOneAction E cubic) =
      (compactHOneAction E (originalGeometryFibreCubicDeck n s hs 1)).comp e.toLinearMap at hc
    have q : e (compactHOneAction E quadratic x) =
        compactHOneAction E (originalGeometryFibreQuadraticDeck n s hs) (e x) :=
      DFunLike.congr_fun hq x
    have c : e (compactHOneAction E cubic x) =
        compactHOneAction E (originalGeometryFibreCubicDeck n s hs 1) (e x) :=
      DFunLike.congr_fun hc x
    simp only [reeResidueCharacter, originalGeometryCharacter, Submodule.mem_inf,
      LinearMap.mem_ker, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, ← q, ← c, ← map_add, ← map_smul, ← map_sub]
    constructor
    · rintro ⟨hq, hc⟩
      exact ⟨(congrArg e hq).trans e.map_zero, (congrArg e hc).trans e.map_zero⟩
    · rintro ⟨hq, hc⟩
      exact ⟨e.injective (hq.trans e.map_zero.symm), e.injective (hc.trans e.map_zero.symm)⟩
  let f : reeResidueCharacter n E ψ quadratic cubic →ₗ[E] originalGeometryCharacter n s hs E ψ :=
    (e.toLinearMap.comp (reeResidueCharacter n E ψ quadratic cubic).subtype).codRestrict
      (originalGeometryCharacter n s hs E ψ) (fun x => (membership x.val).mp x.property)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply e.injective
      exact congrArg Subtype.val hxy
    · intro y
      let x := e.symm y.val
      have hx : e x = y.val := e.apply_symm_apply y.val
      use ⟨x, (membership x).mpr (hx.symm ▸ y.property)⟩
      exact Subtype.ext hx
  exact ⟨LinearEquiv.ofBijective f hf, fun _ => rfl⟩

end Ree.LaurentTower
