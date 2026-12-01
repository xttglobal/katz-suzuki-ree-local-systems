/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilNormKernel
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! Passing between a group and a subgroup of finite index does not
change its rational Tate module. This accounts for the finite group
of components of a norm kernel. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Ladic Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (ℓ : ℕ) [Fact ℓ.Prime] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable (f : A →+ B) (inj : Function.Injective f)

private def finiteIndexTransfer : B →+ A :=
  (AddMonoidHom.ofInjective inj).symm.toAddMonoidHom.comp <|
    (f.range.index • AddMonoidHom.id B).codRestrict f.range fun b => f.range.nsmul_index_mem b

private theorem finiteIndexTransfer_image (b : B) :
    f (finiteIndexTransfer f inj b) = f.range.index • b := by
  exact AddMonoidHom.apply_ofInjective_symm inj _

include inj in
theorem rationalTateHom_finiteIndex_bijective [Finite (B ⧸ f.range)] : Function.Bijective (rationalTateHom ℓ f) := by
  let N := finiteIndexTransfer f inj
  let d := f.range.index
  have h : ∀ b : B, f (N b) = d • b := finiteIndexTransfer_image f inj
  have dpos : 0 < d := by
    change 0 < f.range.index
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_pos
  have nf : N.comp f = d • AddMonoidHom.id A := by
    ext a
    apply inj
    change f (N (f a)) = f (d • a)
    rw [h,map_nsmul]
  have fn_ : f.comp N = d • AddMonoidHom.id B := AddMonoidHom.ext h
  let F := rationalTateHom ℓ f
  let G := rationalTateHom ℓ N
  have gf : G.comp F = (d : TateField ℓ) • LinearMap.id :=
    (rationalTateHom_comp ℓ _ _).symm.trans ((congrArg (rationalTateHom ℓ) nf).trans (rationalTateHom_nsmul_id ℓ d))
  have fg : F.comp G = (d : TateField ℓ) • LinearMap.id :=
    (rationalTateHom_comp ℓ _ _).symm.trans ((congrArg (rationalTateHom ℓ) fn_).trans (rationalTateHom_nsmul_id ℓ d))
  let g := (d : TateField ℓ)⁻¹ • G
  have dn : (d : TateField ℓ) ≠ 0 := Nat.cast_ne_zero.mpr dpos.ne'
  have l : g.comp F = LinearMap.id := by
    change (_ • G).comp F = _
    rw [LinearMap.smul_comp,gf,smul_smul,inv_mul_cancel₀ dn,one_smul]
  have r : F.comp g = LinearMap.id := by
    change F.comp (_ • G) = _
    rw [LinearMap.comp_smul,fg,smul_smul,inv_mul_cancel₀ dn,one_smul]
  have left : Function.LeftInverse g F := fun x => LinearMap.congr_fun l x
  have right : Function.RightInverse g F := fun x => LinearMap.congr_fun r x
  exact ⟨left.injective,right.surjective⟩

end Ree.DefiningField.PrymModel
