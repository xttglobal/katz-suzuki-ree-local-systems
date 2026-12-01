/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Group

/-! The stabilizer of gH in a subgroup K is conjugate to the
preimage of K in H. Keep the right subgroup in its original group. -/

@[expose] public noncomputable section
namespace Ladic
variable {G H : Type*} [Group G] [Group H]

def cosetConjugateComap (j : H →* G) (K : Subgroup G) (g : G) : Subgroup H :=
  K.comap ((MulAut.conj g).toMonoidHom.comp j)

def cosetConjugateStabilizerHom (j : H →* G) (K : Subgroup G) (g : G) :
    cosetConjugateComap j K g →* MulAction.stabilizer K (g : G ⧸ j.range) where
  toFun h := ⟨⟨g * j h * g⁻¹, h.property⟩, by
    change (((g * j h * g⁻¹) * g : G) : G ⧸ j.range) = (g : G ⧸ j.range)
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    have he : g⁻¹ * ((g * j h * g⁻¹) * g) = j h := by group
    rw [he]
    exact ⟨h, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    change g * j 1 * g⁻¹ = 1
    simp
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    change g * j (a.val * b.val) * g⁻¹ =
      (g * j a.val * g⁻¹) * (g * j b.val * g⁻¹)
    rw [j.map_mul]
    group

theorem cosetConjugateStabilizerHom_bijective (j : H →* G)
    (hj : Function.Injective j) (K : Subgroup G) (g : G) :
    Function.Bijective (cosetConjugateStabilizerHom j K g) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    apply hj
    have he := congrArg (fun z : MulAction.stabilizer K (g : G ⧸ j.range) =>
      g⁻¹ * z.val.val * g) hab
    change g⁻¹ * (g * j a.val * g⁻¹) * g =
      g⁻¹ * (g * j b.val * g⁻¹) * g at he
    have ha : g⁻¹ * (g * j a.val * g⁻¹) * g = j a.val := by group
    have hb : g⁻¹ * (g * j b.val * g⁻¹) * g = j b.val := by group
    exact ha.symm.trans (he.trans hb)
  · intro k
    have hm : g⁻¹ * (k.val.val * g) ∈ j.range := QuotientGroup.eq.mp k.property.symm
    obtain ⟨h, hh⟩ := hm
    have he : g * j h * g⁻¹ = k.val.val := by
      rw [hh]
      group
    have hk : h ∈ cosetConjugateComap j K g :=
      show g * j h * g⁻¹ ∈ K from he.symm ▸ k.val.property
    refine ⟨⟨h, hk⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact he

def cosetConjugateStabilizerEquiv (j : H →* G)
    (hj : Function.Injective j) (K : Subgroup G) (g : G) :
    cosetConjugateComap j K g ≃* MulAction.stabilizer K (g : G ⧸ j.range) :=
  MulEquiv.ofBijective (cosetConjugateStabilizerHom j K g)
    (cosetConjugateStabilizerHom_bijective j hj K g)

theorem cosetOrbit_card_mul_comap (j : H →* G)
    (hj : Function.Injective j) [Finite G] (K : Subgroup G) (g : G) :
    Nat.card (MulAction.orbit K (g : G ⧸ j.range)) *
      Nat.card (cosetConjugateComap j K g) = Nat.card K := by
  rw [Nat.card_congr (cosetConjugateStabilizerEquiv j hj K g).toEquiv,
    ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup K (g : G ⧸ j.range))

theorem stabilizer_inverse_smul_comap {X : Type*} [MulAction G X] (x : X) (g : G) :
    MulAction.stabilizer G (g⁻¹ • x) =
      (MulAction.stabilizer G x).comap (MulAut.conj g).toMonoidHom := by
  ext h
  change h • (g⁻¹ • x) = g⁻¹ • x ↔ (g * h * g⁻¹) • x = x
  constructor
  · intro hh
    rw [mul_smul, mul_smul, hh, smul_inv_smul]
  · intro hh
    apply (smul_left_cancel_iff g).mp
    simpa only [mul_smul, smul_inv_smul] using hh

end Ladic
