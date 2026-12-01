/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProperFiniteSpecialization
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Category.Preorder

/-! At each torsion level, extension by zero gives a lift to a proper
curve. Finiteness of proper cohomology makes those lifts compatible
after a choice of branch. Thus finite-level image containment suffices
for the ordinary rational restriction argument, even in the absence of
a natural choice of compactly supported lift. -/
noncomputable section
namespace Katz.FiniteCoefficients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
universe u
theorem finiteTowerCompatibleChoice {A : ℕ → Type u} [∀ r, Finite (A r)] [∀ r, Nonempty (A r)]
    (next : ∀ r, A (r+1) → A r) :
    ∃ a : (r : ℕ) → A r, ∀ r, next r (a (r+1)) = a r := by
  let F : ℕᵒᵖ ⥤ Type u := Functor.ofOpSequence (X := A) (fun r => ↾(next r))
  letI (r : ℕᵒᵖ) : Finite (F.obj r) := inferInstanceAs (Finite (A r.unop))
  letI (r : ℕᵒᵖ) : Nonempty (F.obj r) := inferInstanceAs (Nonempty (A r.unop))
  obtain ⟨a,ha⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun r => a (op r),fun r => ?_⟩
  have h := ha ((homOfLE (Nat.le_succ r)).op)
  change (Functor.ofOpSequence (X := A) (fun n => ↾(next n))).map _ _ = _ at h
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

variable (ℓ : ℕ) [Fact ℓ.Prime] {P Q : Scheme.{0}} (T : ℕ → Type u)
  [∀ r, AddCommGroup (T r)] [∀ r, Module (ZMod (ℓ^r)) (T r)]
local instance levelPadicModule (r : ℕ) : Module ℤ_[ℓ] (T r) := Module.compHom _ (PadicInt.toZModPow r)

def ordinaryChartIntegral (f : ∀ r, ellAdicFiniteHOne P ℓ r →+ T r) :
    P.EllAdicCohomology ℓ 1 →ₗ[ℤ_[ℓ]] ((r : ℕ) → T r) where
  toFun x r := f r (ellAdicHOneReduction P ℓ r x)
  map_add' x y := funext fun r => by simp only [map_add,Pi.add_apply]
  map_smul' a x := funext fun r => by
    change f r (ellAdicHOneReduction P ℓ r (a • x)) = (PadicInt.toZModPow r a) • _
    rw [ellAdicHOneReduction_smul]
    exact ZMod.map_smul (f r) _ _

def ordinaryChartRational (f : ∀ r, ellAdicFiniteHOne P ℓ r →+ T r) :=
  (ordinaryChartIntegral ℓ T f).baseChange ℚ_[ℓ]

theorem ordinaryChartRational_injective (f : ∀ r, ellAdicFiniteHOne P ℓ r →+ T r)
    (h : ∀ r, Function.Injective (f r)) : Function.Injective (ordinaryChartRational ℓ T f) := by
  letI : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat _ (nonZeroDivisors ℤ_[ℓ])
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ])
  intro x y e
  apply (ellAdicHOneFiniteLimitEquiv P ℓ).injective
  exact Subtype.ext (funext fun r => by
    simpa only [ellAdicHOneFiniteLimitEquiv_coordinate] using h r (congrFun e r))

theorem ordinaryChartRational_image [∀ r, Finite (ellAdicFiniteHOne Q ℓ r)]
    (f : ∀ r, ellAdicFiniteHOne P ℓ r →+ T r) (g : ∀ r, ellAdicFiniteHOne Q ℓ r →+ T r)
    (next : ∀ r, T (r+1) → T r)
    (nf : ∀ r x, next r (f (r+1) x) = f r (ellAdicFiniteHOneTransition P ℓ r x))
    (ng : ∀ r y, next r (g (r+1) y) = g r (ellAdicFiniteHOneTransition Q ℓ r y))
    (im : ∀ r x, ∃ y, g r y = f r x) :
    LinearMap.range (ordinaryChartRational ℓ T f) ≤ LinearMap.range (ordinaryChartRational ℓ T g) := by
  have lifts (x : P.EllAdicCohomology ℓ 1) :
      ∃ y : Q.EllAdicCohomology ℓ 1, ordinaryChartIntegral ℓ T g y = ordinaryChartIntegral ℓ T f x := by
    let ξ := ellAdicHOneFiniteLimitEquiv P ℓ x
    let B := fun r => {y : ellAdicFiniteHOne Q ℓ r // g r y = f r (ξ.val r)}
    letI (r : ℕ) : Finite (B r) := Subtype.finite
    letI (r : ℕ) : Nonempty (B r) := by obtain ⟨y,h⟩ := im r (ξ.val r); exact ⟨⟨y,h⟩⟩
    let step (r : ℕ) (y : B (r+1)) : B r := ⟨ellAdicFiniteHOneTransition Q ℓ r y.val,by
      rw [← ng,y.property,nf,ξ.property]⟩
    obtain ⟨a,ha⟩ := finiteTowerCompatibleChoice step
    let z : ellAdicFiniteHOneLimit Q ℓ := ⟨fun r => (a r).val,fun r => congrArg Subtype.val (ha r)⟩
    let y := (ellAdicHOneFiniteLimitEquiv Q ℓ).symm z
    refine ⟨y,funext fun r => ?_⟩
    change g r (ellAdicHOneReduction Q ℓ r y) = f r (ellAdicHOneReduction P ℓ r x)
    rw [← ellAdicHOneFiniteLimitEquiv_coordinate,← ellAdicHOneFiniteLimitEquiv_coordinate]
    change g r (((ellAdicHOneFiniteLimitEquiv Q ℓ) ((ellAdicHOneFiniteLimitEquiv Q ℓ).symm z)).val r) = _
    rw [AddEquiv.apply_symm_apply]
    exact (a r).property
  rintro _ ⟨z,rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (LinearMap.range (ordinaryChartRational ℓ T g)).zero_mem
  | tmul a x =>
    obtain ⟨y,hy⟩ := lifts x
    exact ⟨a ⊗ₜ[ℤ_[ℓ]] y,by simp only [ordinaryChartRational,LinearMap.baseChange_tmul,hy]⟩
  | add z z' hz hz' =>
    rw [map_add]
    exact Submodule.add_mem _ hz hz'

end Katz.FiniteCoefficients
