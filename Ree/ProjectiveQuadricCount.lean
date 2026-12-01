/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCap
public import Ree.QuadricCount
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

@[expose] public noncomputable section

/-! # The number of singular projective points in the concrete seven-space -/

namespace Ree

open scoped Classical

def QuadricProjective (F : Type*) [Field F] :=
  {p : Projectivization F (Fin 7 → F) // reeQuadric p.rep = 0}

def QuadricNonzeroVectors (F : Type*) [Field F] :=
  {x : Fin 7 → F // reeQuadric x = 0 ∧ x ≠ 0}

instance (F : Type*) [Field F] [Finite F] : Finite (QuadricProjective F) := by
  unfold QuadricProjective
  infer_instance
instance (F : Type*) [Field F] [Finite F] : Finite (QuadricNonzeroVectors F) := by
  unfold QuadricNonzeroVectors
  infer_instance

variable (F : Type*) [Field F]

noncomputable def quadricRepScaled (p : QuadricProjective F × Fˣ) : QuadricNonzeroVectors F :=
  ⟨(p.2 : F) • p.1.1.rep,
    by rw [reeQuadric_smul, p.1.property, mul_zero],
    smul_ne_zero p.2.ne_zero p.1.1.rep_nonzero⟩

theorem quadricRepScaled_point (p : QuadricProjective F × Fˣ) :
    Projectivization.mk F (quadricRepScaled F p).1 (quadricRepScaled F p).property.2 = p.1.1 := by
  rw [← Projectivization.mk_rep p.1.1]
  apply (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr
  exact ⟨p.2,rfl⟩

theorem quadricRepScaled_injective : Function.Injective (quadricRepScaled F) := by
  rintro ⟨p,a⟩ ⟨r,b⟩ hh
  have he := congrArg (fun x : QuadricNonzeroVectors F =>
    Projectivization.mk F x.1 x.property.2) hh
  have hp : p = r := Subtype.ext (by simpa only [quadricRepScaled_point] using he)
  subst r
  have hv := congrArg Subtype.val hh
  have hab : a = b := Units.ext (smul_left_injective F p.1.rep_nonzero hv)
  exact Prod.ext rfl hab

theorem quadricRepScaled_surjective : Function.Surjective (quadricRepScaled F) := by
  intro v
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep F v.1 v.property.2
  have hp : reeQuadric (Projectivization.mk F v.1 v.property.2).rep = 0 := by
    rw [← ha]
    change reeQuadric ((a : F) • v.1) = 0
    rw [reeQuadric_smul, v.property.1, mul_zero]
  refine ⟨(⟨Projectivization.mk F v.1 v.property.2,hp⟩,a⁻¹),Subtype.ext ?_⟩
  change ((a⁻¹ : Fˣ) : F) • (Projectivization.mk F v.1 v.property.2).rep = v.1
  rw [← ha]
  change (a⁻¹ : Fˣ) • (a • v.1) = v.1
  simp

noncomputable def quadricProjectiveUnitsEquiv :
    QuadricProjective F × Fˣ ≃ QuadricNonzeroVectors F :=
  Equiv.ofBijective (quadricRepScaled F)
    ⟨quadricRepScaled_injective F,quadricRepScaled_surjective F⟩

theorem quadricNonzeroVectors_card [Finite F] :
    Nat.card (QuadricNonzeroVectors F) = Nat.card (QuadricProjective F)*(Nat.card F-1) := by
  letI := Fintype.ofFinite F
  rw [← Nat.card_congr (quadricProjectiveUnitsEquiv F), Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]

theorem reeQuadric_nonzero_card (n : ℕ) :
    Nat.card (QuadricNonzeroVectors (ReeField n)) = q n^6-1 := by
  letI := Fintype.ofFinite (ReeField n)
  let Z := {x : Fin 7 → ReeField n // reeQuadric x = 0}
  let z : Z := ⟨0,by simp [reeQuadric]⟩
  let e : {v : Z // v ≠ z} ≃ QuadricNonzeroVectors (ReeField n) :=
    { toFun := fun v => ⟨v.1.1,v.1.property,fun h => v.property (Subtype.ext h)⟩
      invFun := fun v => ⟨⟨v.1,v.property.1⟩,fun h => v.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun v : Z => v = z), Fintype.card_subtype_eq]
  exact congrArg (·-1) (reeQuadric_zero_card n)

theorem reeQuadric_projective_card (n : ℕ) :
    Nat.card (QuadricProjective (ReeField n)) = (q n^3+1)*(q n^2+q n+1) := by
  have hh := quadricNonzeroVectors_card (ReeField n)
  rw [reeQuadric_nonzero_card, reeField_card] at hh
  have hq := q_gt_one n
  have hpow : 1 ≤ q n^6 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (q_pos n).ne')
  have hi : ((q n : ℤ)^6-1) =
      (Nat.card (QuadricProjective (ReeField n)) : ℤ)*((q n : ℤ)-1) := by
    have hc := congrArg (fun a : ℕ => (a : ℤ)) hh
    simpa only [Nat.cast_sub hpow, Nat.cast_sub (show 1 ≤ q n by omega),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using hc
  have hn : (q n : ℤ)-1 ≠ 0 := by omega
  apply Nat.cast_injective (R := ℤ)
  push_cast
  apply mul_right_cancel₀ hn
  rw [← hi]
  ring

noncomputable def reeCapInQuadric (n : ℕ) : reeCap n ↪ QuadricProjective (ReeField n) where
  toFun p := ⟨p.1,reeCap_singular n p⟩
  inj' := by
    intro p r h
    exact Subtype.ext (congrArg (fun x : QuadricProjective (ReeField n) => x.1) h)

end Ree
