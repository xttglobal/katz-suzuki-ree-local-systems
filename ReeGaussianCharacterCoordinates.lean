/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! In the disjoint union there is an origin component and one pair of
Gaussian components for each critical label. The quadratic deck map is
reflection on the origin and exchange on each pair. The chosen cubic
eigenspace is the same on every component. -/

noncomputable section
namespace Ree.GaussianCharacter
open Module
variable {E J V H : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup H] [Module E H]

abbrev Label (J : Type*) := Option (J × Bool)

def flip (x : Label J → V) : Label J → V
  | none => -x none
  | some (i,b) => x (some (i,!b))

def joint (quadratic cubic : H →ₗ[E] H) (ψ : E) : Submodule E H :=
  LinearMap.ker (quadratic + LinearMap.id) ⊓ LinearMap.ker (cubic - ψ • LinearMap.id)

variable (coords : H ≃ₗ[E] (Label J → V)) (quadratic cubic : H →ₗ[E] H)
  (c : V →ₗ[E] V) (ψ : E)
  (hq : ∀ x, coords (quadratic x) = flip (coords x))
  (hc : ∀ x i, coords (cubic x) i = c (coords x i))

include hq hc in
private theorem selected_iff (x : H) :
    x ∈ joint quadratic cubic ψ ↔
      (∀ i, coords x (some (i,true)) = -coords x (some (i,false))) ∧
        ∀ i, c (coords x i) = ψ • coords x i := by
  have q : quadratic x + x = 0 ↔
      ∀ i, coords x (some (i,true)) = -coords x (some (i,false)) := by
    rw [add_eq_zero_iff_eq_neg, ← coords.injective.eq_iff, hq, map_neg]
    constructor
    · exact fun h i => congrFun h (some (i,false))
    · intro h
      funext i
      rcases i with _ | ⟨i,b⟩
      · rfl
      · cases b
        · exact h i
        · change coords x (some (i,false)) = -coords x (some (i,true))
          simpa using (congrArg Neg.neg (h i)).symm
  have k : cubic x - ψ • x = 0 ↔ ∀ i, c (coords x i) = ψ • coords x i := by
    rw [sub_eq_zero, ← coords.injective.eq_iff, map_smul, funext_iff]
    simp only [hc, Pi.smul_apply]
  exact and_congr q k

private def inflate (x : Option J → Module.End.eigenspace c ψ) : Label J → V
  | none => x none
  | some (i,false) => x (some i)
  | some (i,true) => -(x (some i) : V)

include hq hc in
/-- Restrict to the origin and the first sheet of each pair. The second
sheet is recovered by negation. -/
def coordinates : joint quadratic cubic ψ ≃ₗ[E] (Option J → Module.End.eigenspace c ψ) where
  toFun x i := ⟨coords x.val (i.map (fun j => (j,false))),
    Module.End.mem_eigenspace_iff.mpr (((selected_iff coords quadratic cubic c ψ hq hc x.val).1 x.property).2 _)⟩
  invFun y := ⟨coords.symm (inflate c ψ y), by
    apply (selected_iff coords quadratic cubic c ψ hq hc _).2
    rw [LinearEquiv.apply_symm_apply]
    refine ⟨fun _ => rfl, ?_⟩
    rintro (_ | ⟨i,b⟩)
    · exact Module.End.mem_eigenspace_iff.mp (y none).property
    · cases b
      · exact Module.End.mem_eigenspace_iff.mp (y (some i)).property
      · exact (c.map_neg _).trans ((congrArg Neg.neg
          (Module.End.mem_eigenspace_iff.mp (y (some i)).property)).trans (smul_neg _ _).symm)⟩
  left_inv x := by
    apply Subtype.ext
    apply coords.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rcases j with _ | ⟨i,b⟩
    · rfl
    · cases b
      · rfl
      · exact (((selected_iff coords quadratic cubic c ψ hq hc x.val).1 x.property).1 i).symm
  right_inv y := by
    funext j
    apply Subtype.ext
    simp only [LinearEquiv.apply_symm_apply]
    cases j <;> rfl
  map_add' x y := by
    funext j
    apply Subtype.ext
    exact congrFun (coords.map_add x.val y.val) _
  map_smul' a x := by
    funext j
    apply Subtype.ext
    exact congrFun (coords.map_smul a x.val) _

theorem coordinates_apply (x : joint quadratic cubic ψ) (i : Option J) :
    (coordinates coords quadratic cubic c ψ hq hc x i : V) =
      coords x.val (i.map (fun j => (j,false))) := rfl

def reflect (s : Bool) (v : V) : V := if s then -v else v

include hq hc in
theorem cubic_on_selected (x : joint quadratic cubic ψ) (i : Label J) :
    c (coords x.val i) = ψ • coords x.val i :=
  ((selected_iff coords quadratic cubic c ψ hq hc x.val).1 x.property).2 i

/-- On the selected space a transverse reflection and a sheet exchange
each contribute one sign. A simultaneous reflection and exchange cancel. -/
theorem critical_action (x y : joint quadratic cubic ψ) (i j : J)
    (transverse sheet : Bool) (a : E)
    (action : coords y.val (some (i,false)) =
      a • reflect transverse (coords x.val (some (j,sheet)))) :
    (coordinates coords quadratic cubic c ψ hq hc y (some i) : V) =
      a • reflect (transverse.xor sheet)
        (coordinates coords quadratic cubic c ψ hq hc x (some j) : V) := by
  have negSheet := ((selected_iff coords quadratic cubic c ψ hq hc x.val).1 x.property).1 j
  change coords y.val (some (i,false)) = a • reflect _ (coords x.val (some (j,false)))
  rw [action]
  cases transverse <;> cases sheet <;> simp [reflect, negSheet]

include coords hq hc in
/-- The original rank counts the origin and each critical pair once.
This determines the dimension of the single-sheet cubic eigenspace. -/
theorem gaussianLine_rank [Fintype J] [FiniteDimensional E V]
    (rank : finrank E (joint quadratic cubic ψ) = Fintype.card (Option J)) :
    finrank E (Module.End.eigenspace c ψ) = 1 := by
  have h := (coordinates coords quadratic cubic c ψ hq hc).finrank_eq
  rw [rank, Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h
  have pos := Fintype.card_pos (α := Option J)
  exact Nat.eq_of_mul_eq_mul_left pos ((Nat.mul_one _).trans h).symm

end Ree.GaussianCharacter
