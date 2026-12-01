/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossChartDescent
import ReeGeometrySelectedInterface
import ReeGaussianCharacterCoordinates
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Recover the local Borel representation from the scalar transitions
on the chosen Gaussian lines. A nontrivial cubic translation is detected
by the vector with the same nonzero value on every critical component. -/
noncomputable section
namespace Ree.RationalEquationField
open Module LaurentTower GaussianCharacter
open scoped Classical
set_option autoImplicit false

private theorem signedCubic_nontrivial {T : Type} [Field T] [CharZero T] {z : T}
    (hz : IsPrimitiveRoot z 3) {d : ZMod 3} (hd : d ≠ 0) (s : Bool) :
    z ^ d.val * (if s then (-1 : T) else 1) ≠ 1 := by
  have hval := ZMod.val_lt d
  have hne : d.val ≠ 0 := fun h => hd ((ZMod.val_eq_zero d).mp h)
  have neq : z ^ d.val ≠ 1 := fun h => by
    have := (hz.pow_eq_one_iff_dvd d.val).mp h
    omega
  cases s
  · simpa using neq
  · simp only [ite_true, mul_neg, mul_one]
    intro h
    have he : z ^ d.val = -1 := by rw [← h, neg_neg]
    have hp : (z ^ d.val) ^ 3 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    rw [he] at hp
    norm_num at hp

variable {T : Type} {V U : Type*} [Field T] [CharZero T] [AddCommGroup V] [Module T V]
  [AddCommGroup U] [Module T U] [FiniteDimensional T U]
  {n : ℕ}
local instance : Fintype (ReeField n) := Fintype.ofFinite _
local notation "J" => ReeCriticalLabel n
local notation "β" => reeLaurentInertiaQuotient n
local notation "Γ" => ReeLaurentAbsoluteGaloisGroup n

theorem signedScalarChartDescent
    (ρ : Representation T Γ V) (e : V ≃ₗ[T] (Option J → U)) (basis : U ≃ₗ[T] T)
    (z : T) (hz : IsPrimitiveRoot z 3) (d : Γ → ReeTransitionData n)
    (origin : ∀ g x, e (ρ g x) none = reflect (d g).originSign (e x none))
    (sign : ∀ g, (if (d g).originSign then (-1 : T) else 1) =
      (quadraticChar (ReeField n) (β g).right.val : T))
    (critical : ∀ g x i, e (ρ g x) (some i) = z ^ ((d g).cubicShift i).val •
      reflect (((d g).transverseSign i).xor ((d g).sheetSign i)) (e x (some ((d g).criticalPerm i))))
    (kernel : ∀ g, β g = 1 → ∀ i, (d g).criticalPerm i = i ∧
      (d g).transverseSign i = (d g).sheetSign i ∧ (d g).cubicShift i = 0)
    (center : ∃ (c : ReeField n) (g : Γ) (i : J), β g = borelWild n (ThreeGroup.central c) ∧
      (d g).cubicShift i ≠ 0) :
    ∃ w : Representation T (BorelGroup n) (J → U), finrank T (J → U) = q n * (q n - 1) ∧
      (∃ c v, w (borelWild n (ThreeGroup.central c)) v ≠ v) ∧
      Nonempty (Representation.Equiv ρ (((borelQuadraticLine (E := T) n).prod w).comp β)) := by
  classical
  have cardJ : Fintype.card J = q n * (q n - 1) := by
    simp only [ReeCriticalLabel, Fintype.card_prod, Fintype.card_units, finiteConstants_card, Nat.mul_comm]
  apply reeLaurentChartDescent ρ e basis cardJ
  · intro g x
    rw [origin, borelQuadraticLine_apply, ← sign]
    cases (d g).originSign <;> simp [reflect]
  · intro g x y h i
    rw [critical, critical, h]
  · intro g h x i
    obtain ⟨hi, hs, ht⟩ := kernel g h i
    rw [critical, hi, hs, ht]
    cases (d g).sheetSign i <;> simp [reflect]
  · obtain ⟨c, g, i, hg, hd⟩ := center
    let x := e.symm (fun _ => basis.symm 1)
    refine ⟨c, g, x, i, hg, ?_⟩
    have hx (l : Option J) : e x l = basis.symm 1 := congrFun (e.apply_symm_apply _) l
    intro fixed
    rw [critical, hx, hx] at fixed
    let b := ((d g).transverseSign i).xor ((d g).sheetSign i)
    have sf := congrArg basis fixed
    apply signedCubic_nontrivial hz hd b
    change basis (z ^ ((d g).cubicShift i).val • reflect b (basis.symm 1)) = basis (basis.symm 1) at sf
    cases hb : b <;> simpa [reflect, hb] using sf

end Ree.RationalEquationField
