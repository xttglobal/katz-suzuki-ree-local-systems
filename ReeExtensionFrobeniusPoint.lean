/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzDefiningFieldArithmetic

/-! A geometric point with parameter defined over the degree-m extension
has a geometric Frobenius in its stabilizer. Its degree is m, and taking
extensions raises this same element to the extension degree. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
open Ree.DefiningField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 950000
section Stabilizer
variable {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {X : Scheme}
  (x : Spec (.of Ω) ⟶ X)
local notation "Gal" => Ω ≃ₐ[k] Ω

def geometricPointStabilizer : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {σ | (krullFieldSpecIso σ).hom ≫ x = x}
  one_mem' := by change Spec.map (𝟙 (.of Ω)) ≫ x = _; rw [Spec.map_id,Category.id_comp]
  mul_mem' {σ τ} hσ hτ := by
    change Spec.map (CommRingCat.ofHom (σ*τ).toRingHom) ≫ x = x
    change (krullFieldSpecIso σ).hom ≫ x = x at hσ
    change (krullFieldSpecIso τ).hom ≫ x = x at hτ
    have h : (krullFieldSpecIso (σ*τ)).hom = (krullFieldSpecIso σ).hom ≫ (krullFieldSpecIso τ).hom := by
      change Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp]; rfl
    rw [show Spec.map (CommRingCat.ofHom (σ*τ).toRingHom) = _ from h,Category.assoc,hτ,hσ]
  inv_mem' {σ} h := ((krullFieldSpecIso σ).inv_comp_eq).mpr h.symm

def geometricPointStabilizerAction : geometricPointStabilizer (k := k) x →* FiniteEtaleFundamentalGroup x where
  toFun σ := finiteEtaleFiberPrecompose x (krullFieldSpecIso σ.val) σ.property
  map_one' := by
    apply Iso.ext; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
    change Spec.map (𝟙 (.of Ω)) ≫ z.val = z.val
    rw [Spec.map_id,Category.id_comp]
  map_mul' σ τ := by
    apply Iso.ext; apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro z; apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (σ.val*τ.val).toRingHom) ≫ z.val =
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ (Spec.map (CommRingCat.ofHom τ.val.toRingHom) ≫ z.val)
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

end Stabilizer
variable {n : ℕ} (hn : 1 ≤ n)
local notation "k" => FieldOf n
local notation "Ω" => LaurentTower.Constants n
local notation "F" => definingKrullFrobenius n
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
local notation "base" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
local notation "d" => reeAffineStructureMap n
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn)
local instance (m : ℕ) : Fintype (FieldOf m) := Fintype.ofFinite _
local instance (m : ℕ) : DecidableEq (FieldOf m) := Classical.decEq _

def geometricFourierParameter (b : Ω) : Spec (.of Ω) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap k Ω) b))

theorem geometricFourierParameter_over (b : Ω) : geometricFourierParameter b ≫ d = base := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext s
  exact eval₂_C ..

theorem definingFrobenius_power (m : ℕ) (b : Ω) : ((F^m) b) = b^((q n)^m) := by
  have eq : F = FiniteField.frobeniusAlgEquivOfAlgebraic k Ω := by
    ext z; change z^(q n) = z^Fintype.card k
    rw [← Nat.card_eq_fintype_card,reeField_card]
  rw [eq,show q n = Fintype.card k from (reeField_card n).symm.trans (Nat.card_eq_fintype_card (α := k))]
  exact congrFun ((AlgEquiv.coe_pow _ _).trans (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate k Ω m)) b

theorem geometricFourierParameter_fixed (m : ℕ) (b : Ω) (rational : b^(q n^m) = b) :
    F^m ∈ geometricPointStabilizer («k» := k) (geometricFourierParameter b) := by
  change Spec.map (CommRingCat.ofHom (F^m).toRingHom) ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro z
    change (F^m) (eval₂ (algebraMap k Ω) b (C z)) = eval₂ _ b (C z)
    rw [eval₂_C,AlgEquiv.commutes]
  · change (F^m) (eval₂ (algebraMap k Ω) b X) = eval₂ _ b X
    rw [eval₂_X,definingFrobenius_power,rational]

def closedParameterFrobenius (m : ℕ) (b : Ω) (rational : b^(q n^m) = b)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter b) ≅ finiteEtaleGeometricFiber y) :=
  Aut.autMulEquivOfIso r (geometricPointStabilizerAction (geometricFourierParameter b)
    ⟨(F^m)⁻¹,(geometricPointStabilizer _).inv_mem (geometricFourierParameter_fixed m b rational)⟩)

end Ree.RationalEquationField
