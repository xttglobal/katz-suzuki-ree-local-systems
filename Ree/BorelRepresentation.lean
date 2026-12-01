/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.WildCharacter
public import Ladic.SemidirectRepresentation

@[expose] public noncomputable section

/-! # The explicit degree-q(q-1) Ree Borel representation

Translate the tame coordinate and use its twist of the already constructed
wild representation. The central weight permutes the nonzero characters
bijectively. Q separates all coordinates and the Borel group acts transitively
on them, giving irreducibility without a character table or Clifford-theory
hypothesis. This remains a representation of the concrete Borel group, not
of the full Ree group or of geometric inertia.
-/

namespace Ree

open Representation ThreeGroup Module
open scoped Classical

variable (n : ℕ) {E : Type} [Field E] (ψ : AddChar (ReeField n) E)

noncomputable def borelRepresentation :
    Representation E (BorelGroup n) ((ReeField n)ˣ × ReeField n → E) :=
  Ladic.semidirectRepresentation (tameAction n) (wildRepresentation n ψ 1)

@[simp] theorem borelRepresentation_apply (g : BorelGroup n)
    (f : (ReeField n)ˣ × ReeField n → E) (u : (ReeField n)ˣ) (x : ReeField n) :
    borelRepresentation n ψ g f (u,x) =
      ψ (wildPhase n (scale (u : ReeField n) g.left) x) *
        f (u * g.right, x + (u : ReeField n) * g.left.A) := by
  change ψ (1 * wildPhase n ((tameAction n) u g.left) x) *
    f (u*g.right, x + ((tameAction n) u g.left).A) = _
  simp [tameAction, scaleAction, scaleAut]

@[simp] theorem borelRepresentation_tame (t u : (ReeField n)ˣ) (x : ReeField n)
    (f : (ReeField n)ˣ × ReeField n → E) :
    borelRepresentation n ψ (borelTame n t) f (u,x) = f (u*t,x) := by
  exact Ladic.semidirectRepresentation_inr (tameAction n) (wildRepresentation n ψ 1) t u x f

theorem borelRepresentation_central (c : ReeField n) (u : (ReeField n)ˣ)
    (x : ReeField n) (f : (ReeField n)ˣ × ReeField n → E) :
    borelRepresentation n ψ (borelWild n (central c)) f (u,x) =
      ψ ((u : ReeField n) ^ (2*h n+1) * c) * f (u,x) := by
  simp [borelWild, wildPhase]

noncomputable def borelWeight (bc : ReeField n × ReeField n)
    (z : (ReeField n)ˣ × ReeField n) : E :=
  ψ ((z.1 : ReeField n) ^ (2*h n+1) * bc.2 +
    2 * z.2 ^ h n * (z.1 : ReeField n) ^ (h n+1) * bc.1)

theorem borelRepresentation_diagonal (bc : ReeField n × ReeField n)
    (z : (ReeField n)ˣ × ReeField n) (f : (ReeField n)ˣ × ReeField n → E) :
    borelRepresentation n ψ (borelWild n ⟨0,bc.1,bc.2⟩) f z =
      borelWeight n ψ bc z * f z := by
  rcases z with ⟨u,x⟩
  simp [borelWild, wildPhase, borelWeight, mul_assoc]

theorem borelWeight_separates (hψ : ψ.IsPrimitive)
    (z z' : (ReeField n)ˣ × ReeField n) (hne : z ≠ z') :
    ∃ bc, borelWeight n ψ bc z ≠ borelWeight n ψ bc z' := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  rcases z with ⟨u,x⟩
  rcases z' with ⟨v,y⟩
  by_cases huv : u = v
  · subst v
    have hxy : x ≠ y := fun h => hne (by simp [h])
    obtain ⟨b,hb⟩ := wildWeight_separates n ψ ((u : ReeField n) ^ (h n+1)) hψ
      (pow_ne_zero _ u.ne_zero) x y hxy
    exact ⟨(b,0), by simpa [borelWeight, mul_assoc, mul_left_comm, mul_comm] using hb⟩
  · have hp : (u : ReeField n) ^ (2*h n+1) ≠ (v : ReeField n) ^ (2*h n+1) := by
      intro heq
      apply huv
      apply (centralWeight_bijective n).injective
      exact Units.ext heq
    have hchar := (AddChar.to_mulShift_inj_of_isPrimitive hψ).ne hp
    obtain ⟨c,hc⟩ := DFunLike.ne_iff.mp hchar
    exact ⟨(0,c), by simpa [borelWeight] using hc⟩

theorem borelRepresentation_transitive
    (z z' : (ReeField n)ˣ × ReeField n) :
    ∃ g c, c ≠ 0 ∧ ∀ f, borelRepresentation n ψ g f z = c * f z' := by
  rcases z with ⟨u,x⟩
  rcases z' with ⟨v,y⟩
  let g : BorelGroup n := ⟨⟨(y-x)/(u : ReeField n),0,0⟩,u⁻¹*v⟩
  refine ⟨g,ψ (wildPhase n (scale (u : ReeField n) g.left) x),
    (ψ.val_isUnit _).ne_zero, ?_⟩
  intro f
  have hu : u*g.right = v := by simp [g]
  have hx : x + (u : ReeField n)*g.left.A = y := by
    dsimp [g]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ u.ne_zero]
    abel
  rw [borelRepresentation_apply, hu, hx]

theorem borelRepresentation_isIrreducible [CharZero E] (hψ : ψ.IsPrimitive) :
    (borelRepresentation n ψ).IsIrreducible := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  exact Ladic.monomial_isIrreducible (borelRepresentation n ψ)
    (fun bc : ReeField n × ReeField n => borelWild n ⟨0,bc.1,bc.2⟩)
    (borelWeight n ψ) (fun bc f z => borelRepresentation_diagonal n ψ bc z f)
    (borelWeight_separates n ψ hψ) (borelRepresentation_transitive n ψ)

/-- Nontriviality is witnessed by a central translation and vector. -/
theorem borelRepresentation_central_nontrivial (hψ : ψ.IsPrimitive) :
    ∃ c f, borelRepresentation n ψ (borelWild n (central c)) f ≠ f := by
  obtain ⟨c,hc⟩ := DFunLike.ne_iff.mp (hψ (a := 1) one_ne_zero)
  refine ⟨c, fun _ => 1, fun heq => hc ?_⟩
  have hv := congrFun heq ((1 : (ReeField n)ˣ), (0 : ReeField n))
  rw [borelRepresentation_central] at hv
  simpa using hv

/-- The dimension is q(q-1). -/
theorem borelRepresentation_finrank :
    finrank E ((ReeField n)ˣ × ReeField n → E) = q n * (q n-1) := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_units,
    Fintype.card_eq_nat_card, reeField_card, mul_comm]

noncomputable def canonicalBorelRepresentation (n : ℕ) (E : Type) [Field E] [CharZero E] :
    Representation (ReeWildCoefficient n E) (BorelGroup n)
      ((ReeField n)ˣ × ReeField n → ReeWildCoefficient n E) :=
  borelRepresentation n (reePrimitiveCharacter n E).char

theorem canonicalBorelRepresentation_irreducible (n : ℕ) (E : Type) [Field E] [CharZero E] :
    (canonicalBorelRepresentation n E).IsIrreducible :=
  borelRepresentation_isIrreducible n (reePrimitiveCharacter n E).char
    (reePrimitiveCharacter n E).prim

end Ree
