/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossEndpoint
import Mathlib.LinearAlgebra.Pi

/-! Descent of the coordinate action of the selected Gaussian characters.
The origin line has the quadratic action. The critical coordinates only
depend on critical coordinates. Trivial action when the Borel quotient is
one descends the critical representation to that quotient. -/

noncomputable section
namespace Ree.RationalEquationField
open Representation Module
set_option autoImplicit false
set_option maxHeartbeats 300000

section Product

variable {T I B V W : Type*} [Field T] [Group I] [Group B]
variable [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W]
variable (ρ : Representation T I V) (β : I →* B) (onto : Function.Surjective β)
variable (o : Representation T B T) (e : V ≃ₗ[T] T × W)
variable (origin : ∀ g x, (e (ρ g x)).1 = o (β g) (e x).1)

private def criticalInclusion : W →ₗ[T] V :=
  e.symm.toLinearMap ∘ₗ LinearMap.inr T T W

private def criticalProjection : V →ₗ[T] W :=
  LinearMap.snd T T W ∘ₗ e.toLinearMap

include origin in
private theorem criticalInclusion_projection (g : I) (x : W) :
    criticalInclusion e (criticalProjection e (ρ g (criticalInclusion e x))) =
      ρ g (criticalInclusion e x) := by
  apply e.injective
  change e (e.symm (0, (e (ρ g (e.symm (0, x)))).2)) = e (ρ g (e.symm (0, x)))
  rw [e.apply_symm_apply]
  apply Prod.ext
  · change 0 = (e (ρ g (e.symm (0, x)))).1
    rw [origin, e.apply_symm_apply]
    exact (map_zero _).symm
  · rfl

private def criticalInertia : Representation T I W where
  toFun g := criticalProjection e ∘ₗ ρ g ∘ₗ criticalInclusion e
  map_one' := by
    ext x
    simp only [LinearMap.comp_apply, map_one, Module.End.one_apply]
    change (e (e.symm (0, x))).2 = x
    rw [e.apply_symm_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, map_mul, Module.End.mul_apply]
    rw [criticalInclusion_projection ρ β o e origin h x]

private theorem criticalInertia_apply (g : I) (x : W) :
    criticalInertia ρ β o e origin g x = (e (ρ g (e.symm (0, x)))).2 := rfl

variable (kernel : ∀ g, β g = 1 → ∀ x : W, (e (ρ g (e.symm (0, x)))).2 = x)

include kernel in
private theorem criticalInertia_ker :
    β.ker ≤ (criticalInertia ρ β o e origin).asGroupHom.ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  apply LinearMap.ext
  intro x
  exact kernel g (MonoidHom.mem_ker.mp hg) x

private def criticalDescent : Representation T B W :=
  (Units.coeHom (Module.End T W)).comp <|
    β.liftOfSurjective onto
      ⟨(criticalInertia ρ β o e origin).asGroupHom, criticalInertia_ker ρ β o e origin kernel⟩

private theorem criticalDescent_apply (g : I) (x : W) :
    criticalDescent ρ β onto o e origin kernel (β g) x = (e (ρ g (e.symm (0, x)))).2 := by
  unfold criticalDescent
  simp only [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]
  rfl

include onto origin kernel in
/-- A block-diagonal coordinate action descends, retaining its exact
linear isomorphism and exact formula on the critical block. -/
theorem existsCriticalDescent
    (depends : ∀ g x, (e (ρ g x)).2 = (e (ρ g (e.symm (0, (e x).2)))).2) :
    ∃ w : Representation T B W,
      Nonempty (Representation.Equiv ρ ((o.prod w).comp β)) ∧
      ∀ g x, w (β g) x = (e (ρ g (e.symm (0, x)))).2 := by
  let w := criticalDescent ρ β onto o e origin kernel
  have hw := criticalDescent_apply ρ β onto o e origin kernel
  refine ⟨w, ⟨Representation.Equiv.mk e (fun g => LinearMap.ext (fun x => ?_))⟩, hw⟩
  change e (ρ g x) = (o (β g) (e x).1, w (β g) (e x).2)
  exact Prod.ext (origin g x) ((depends g x).trans (hw g (e x).2).symm)

end Product

section ReeCoordinates

variable {T : Type} {V U L : Type*} [Field T] [AddCommGroup V] [Module T V]
variable [AddCommGroup U] [Module T U] [FiniteDimensional T U] [Fintype L]
variable {n : ℕ}
local instance : Fintype (ReeField n) := Fintype.ofFinite _

variable (ρ : Representation T (ReeLaurentAbsoluteGaloisGroup n) V)
variable (e : V ≃ₗ[T] (Option L → U)) (originBasis : U ≃ₗ[T] T)

private def splitOriginCritical : V ≃ₗ[T] T × (L → U) :=
  e.trans ((LinearEquiv.piOptionEquivProd T).trans
    (originBasis.prodCongr (LinearEquiv.refl T (L → U))))

/-- Assemble the local quadratic line and the critical representation on
the Laurent Borel quotient. The hypotheses are pointwise coordinate
formulas for the same action and the same chart comparison. -/
theorem reeLaurentChartDescent
    (hL : Fintype.card L = q n * (q n - 1))
    (origin : ∀ g x, originBasis (e (ρ g x) none) =
      borelQuadraticLine (E := T) n (reeLaurentInertiaQuotient n g) (originBasis (e x none)))
    (depends : ∀ g x y, (∀ i : L, e x (some i) = e y (some i)) →
      ∀ i : L, e (ρ g x) (some i) = e (ρ g y) (some i))
    (kernel : ∀ g, reeLaurentInertiaQuotient n g = 1 → ∀ (x : V) (i : L),
      e (ρ g x) (some i) = e x (some i))
    (center : ∃ (c : ReeField n) (g : ReeLaurentAbsoluteGaloisGroup n) (x : V) (i : L), reeLaurentInertiaQuotient n g = borelWild n (ThreeGroup.central c) ∧
      e (ρ g x) (some i) ≠ e x (some i)) :
    ∃ w : Representation T (BorelGroup n) (L → U),
      finrank T (L → U) = q n * (q n - 1) ∧
      (∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v) ∧
      Nonempty (Representation.Equiv ρ
        (((borelQuadraticLine (E := T) n).prod w).comp (reeLaurentInertiaQuotient n))) := by
  let f := splitOriginCritical e originBasis
  have h₁ (x : V) : (f x).1 = originBasis (e x none) := rfl
  have h₂ (x : V) (i : L) : (f x).2 i = e x (some i) := rfl
  have ho (g : ReeLaurentAbsoluteGaloisGroup n) (x : V) :
      (f (ρ g x)).1 =
        borelQuadraticLine (E := T) n (reeLaurentInertiaQuotient n g) (f x).1 :=
    origin g x
  have hk (g : ReeLaurentAbsoluteGaloisGroup n) (hg : reeLaurentInertiaQuotient n g = 1)
      (v : L → U) : (f (ρ g (f.symm (0, v)))).2 = v := by
    ext i
    rw [h₂, kernel g hg, ← h₂, f.apply_symm_apply]
  have hd (g : ReeLaurentAbsoluteGaloisGroup n) (x : V) :
      (f (ρ g x)).2 = (f (ρ g (f.symm (0, (f x).2)))).2 := by
    ext i
    rw [h₂, h₂]
    apply depends g
    intro j
    rw [← h₂, ← h₂, f.apply_symm_apply]
  obtain ⟨w, equiv, hw⟩ := existsCriticalDescent ρ (reeLaurentInertiaQuotient n)
    (reeLaurentInertiaQuotient_surjective n) (borelQuadraticLine (E := T) n)
    f ho hk hd
  have hU : finrank T U = 1 := (LinearEquiv.finrank_eq originBasis).trans (finrank_self T)
  refine ⟨w, ?_, ?_, equiv⟩
  · simp [Module.finrank_pi_fintype, hU, hL]
  · obtain ⟨c, g, x, i, hg, hnz⟩ := center
    refine ⟨c, (f x).2, ?_⟩
    intro hh
    have hwx := hw g (f x).2
    rw [hg, hh, ← hd g x] at hwx
    apply hnz
    exact ((h₂ (ρ g x) i).symm.trans (congrFun hwx.symm i)).trans (h₂ x i)

end ReeCoordinates
end Ree.RationalEquationField
