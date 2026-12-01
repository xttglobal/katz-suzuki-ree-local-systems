/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyInvariantSpace
import ReeCohomologyRelativeScalars
import Ladic.CyclicCharacterKernel

/-! Character selection for the Fourier covering group ℤˣ × ℤ/3ℤ. The
two explicit deck transformations generate the group, so split averaging
identifies its character summand with the intersection of two kernels. -/
noncomputable section
namespace Katz.CoverCharacter
open CategoryTheory AlgebraicGeometry Ladic Ree Ree.FourierGrossStalk
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem generators (g : OriginalFourierCoverGroup) :
    ∃ i j : ℕ, sign ^ i * cubic ^ j = g := by
  obtain ⟨u, v⟩ := g
  obtain ⟨j, hj⟩ := zmod_multiplicative_generator 3 v
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, j, by simpa [sign, cubic, Prod.ext_iff] using hj⟩
  · exact ⟨1, j, by simpa [sign, cubic, Prod.ext_iff] using hj⟩

private theorem fixed_generators {E : Type} [Field E] {V : ModuleCat.{1} E}
    (ρ : OriginalFourierCoverGroup →* Aut V) (x : V)
    (h₁ : (ρ sign).hom x = x) (h₂ : (ρ cubic).hom x = x) :
    ∀ g, (ρ g).hom x = x := by
  let H : Submonoid OriginalFourierCoverGroup := {
    carrier := {g | (ρ g).hom x = x}
    one_mem' := by rw [Set.mem_setOf_eq, map_one]; rfl
    mul_mem' := by
      intro a b ha hb
      change (ρ (a * b)).hom x = x
      rw [map_mul]
      change (ρ a).hom ((ρ b).hom x) = x
      rw [show (ρ b).hom x = x from hb]
      exact ha }
  intro g
  obtain ⟨i, j, rfl⟩ := generators g
  exact H.mul_mem (H.pow_mem h₁ _) (H.pow_mem h₂ _)

variable {E : Type} [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalRing E]
  {X Xplus S B : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j]
  (p : Xplus ⟶ S) (c : ProetaleCompactification p) (b : B ⟶ S)
  {U : X.ProEt} (deck : OriginalFourierCoverGroup →* Aut U) (χ : OriginalFourierCoverGroup →* Eˣ)
local notation "F" => coverFibreFunctor E j p c b 1
local notation "M" => coveringModule (coefficientRing X E) U
local notation "ρ" => characterCoveringAction deck χ
local notation "D" => coveringGroupAction (coefficientRing X E) U deck

private theorem fixed_iff (g : OriginalFourierCoverGroup) (x : (F).obj M) :
    (F).map (ρ g).hom x = x ↔ (F).map (D g).hom x = (↑(χ g)⁻¹ : E) • x := by
  have hw : (F).map (ρ g).hom x = (χ g : E) • (F).map (D g).hom x := by
    change (F).map ((D g).hom ≫ coefficientScalar M (χ g : E)) x = _
    rw [(F).map_comp, coverFibreFunctor_scalar]
    rfl
  rw [hw]
  constructor
  · intro h
    have ih := congrArg (fun y : (F).obj M => (↑(χ g)⁻¹ : E) • y) h
    simpa only [smul_smul, Units.inv_mul, one_smul] using ih
  · intro h
    rw [h, smul_smul, Units.mul_inv, one_smul]

variable {W P : Scheme} (j₀ : W ⟶ P) [IsOpenImmersion j₀] (r t : CompactPairAut j₀)

private theorem eigenMembers
    (e : ↑((coverFibreFunctor E j p c b 1).obj (coveringModule (coefficientRing X E) U)) ≃ₗ[E] CompactHOne E j₀)
    (hs : (χ sign : E) = -1)
    (hr : ∀ x, e ((F).map (D sign).hom x) = compactHOneAction E r (e x))
    (ht : ∀ x, e ((F).map (D cubic).hom x) = compactHOneAction E t (e x)) (x : (F).obj M) :
    x ∈ transportedFixedSubmodule ρ F ↔ e x ∈ pairCharacter E j₀ r t (↑(χ cubic)⁻¹ : E) := by
  have hi : (↑(χ sign)⁻¹ : E) = -1 := by rw [Units.val_inv_eq_inv_val, hs, inv_neg, inv_one]
  change (∀ g, (F).map (ρ g).hom x = x) ↔
    compactHOneAction E r (e x) + e x = 0 ∧
      compactHOneAction E t (e x) - (↑(χ cubic)⁻¹ : E) • e x = 0
  rw [← hr x, ← ht x, sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    have h₁ := (fixed_iff j p c b deck χ sign x).mp (h sign)
    have h₂ := (fixed_iff j p c b deck χ cubic x).mp (h cubic)
    rw [hi, neg_one_smul] at h₁
    rw [h₁, h₂, map_neg, map_smul]
    exact ⟨rfl, rfl⟩
  · intro h
    apply fixed_generators (additiveTransportAction ρ F) x
    · apply (fixed_iff j p c b deck χ sign x).mpr
      exact e.injective (by simpa only [hi, neg_one_smul, map_neg] using h.1)
    · apply (fixed_iff j p c b deck χ cubic x).mpr
      exact e.injective (by simpa only [map_smul] using h.2)

/-- Pulling back a character summand through a deck-equivariant comparison. -/
def selectedEquiv
    (e : ↑((coverFibreFunctor E j p c b 1).obj (coveringModule (coefficientRing X E) U)) ≃ₗ[E] CompactHOne E j₀)
    (hs : (χ sign : E) = -1)
    (hr : ∀ x, e ((F).map (D sign).hom x) = compactHOneAction E r (e x))
    (ht : ∀ x, e ((F).map (D cubic).hom x) = compactHOneAction E t (e x)) :
    (F).obj (characterSheaf deck χ) ≃ₗ[E] pairCharacter E j₀ r t (↑(χ cubic)⁻¹ : E) := by
  let h := eigenMembers j p c b deck χ j₀ r t e hs hr ht
  exact (transportedInvariantEquiv ρ F).trans {
    toFun x := ⟨e x.val, (h x.val).mp x.property⟩
    invFun y := ⟨e.symm y.val, (h _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
    left_inv x := Subtype.ext (e.symm_apply_apply _)
    right_inv y := Subtype.ext (e.apply_symm_apply _)
    map_add' x y := Subtype.ext (e.map_add _ _)
    map_smul' a x := Subtype.ext (e.map_smul a _) }

theorem selectedEquiv_apply
    (e : ↑((coverFibreFunctor E j p c b 1).obj (coveringModule (coefficientRing X E) U)) ≃ₗ[E] CompactHOne E j₀)
    (hs : (χ sign : E) = -1)
    (hr : ∀ x, e ((F).map (D sign).hom x) = compactHOneAction E r (e x))
    (ht : ∀ x, e ((F).map (D cubic).hom x) = compactHOneAction E t (e x))
    (x : (F).obj (characterSheaf deck χ)) :
    (selectedEquiv j p c b deck χ j₀ r t e hs hr ht x : CompactHOne E j₀) =
      e ((F).map (characterSheafι deck χ) x) := rfl

end Katz.CoverCharacter
