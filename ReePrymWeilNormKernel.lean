/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilNorm
import Mathlib.Tactic

/-! For a finite-degree norm the Tate module of the integral norm kernel
maps isomorphically to the quotient by pullback. The complementary map
on line bundles is L ↦ L^d ⊗ pullback(norm L)⁻¹. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Ladic Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (ℓ : ℕ) [Fact ℓ.Prime]
abbrev groupRationalTate (A : Type*) [AddCommGroup A] := TateField ℓ ⊗[ℤ_[ℓ]] additiveTorsionTate A ℓ

section Functor
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem rationalTateHom_zero : rationalTateHom ℓ (0 : A →+ B) = 0 := by
  have eq : additiveTorsionTateLinearMap (0 : A →+ B) ℓ = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext a
    apply Subtype.ext
    rfl
  simp only [rationalTateHom,eq,LinearMap.baseChange_zero]

theorem rationalTateHom_sub (f g : A →+ B) :
    rationalTateHom ℓ (f-g) = rationalTateHom ℓ f - rationalTateHom ℓ g := by
  have eq : additiveTorsionTateLinearMap (f-g) ℓ = additiveTorsionTateLinearMap f ℓ - additiveTorsionTateLinearMap g ℓ := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext a
    apply Subtype.ext
    rfl
  unfold rationalTateHom
  rw [eq]
  exact map_sub (LinearMap.baseChangeHom ℤ_[ℓ] (TateField ℓ) _ _) _ _

end Functor
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable (i : A →+ B) (N : B →+ A) (d : ℕ) (positive : 0 < d)
    (ni : N.comp i = d • AddMonoidHom.id A)

def normComplement : B →+ N.ker := by
  let h := d • AddMonoidHom.id B - i.comp N
  apply h.codRestrict N.ker
  intro b
  change N (d • b - i (N b)) = 0
  rw [map_sub,map_nsmul,show N (i (N b)) = d • N b from DFunLike.congr_fun ni _,sub_self]

theorem normComplement_comp_inclusion :
    (normComplement i N d ni).comp N.ker.subtype = d • AddMonoidHom.id N.ker := by
  ext b
  change d • (b : B) - i (N b) = d • (b : B)
  rw [show N b = 0 from b.property,map_zero,sub_zero]

theorem normComplement_comp_pullback : (normComplement i N d ni).comp i = 0 := by
  ext a
  change d • i a - i (N (i a)) = 0
  rw [show N (i a) = d • a from DFunLike.congr_fun ni a,map_nsmul,sub_self]

theorem inclusion_comp_normComplement :
    N.ker.subtype.comp (normComplement i N d ni) = d • AddMonoidHom.id B - i.comp N := rfl

/-- The map is induced by inclusion of the integral norm kernel,
followed by passage to the quotient modulo pulled-back classes. -/
def normKernelToQuotient : groupRationalTate ℓ N.ker →ₗ[TateField ℓ]
    (groupRationalTate ℓ B ⧸ LinearMap.range (rationalTateHom ℓ i)) :=
  (rationalTateHom ℓ i).range.mkQ.comp (rationalTateHom ℓ N.ker.subtype)

include positive ni in
theorem normKernelToQuotient_bijective : Function.Bijective (normKernelToQuotient ℓ i N) := by
  let I := rationalTateHom ℓ i
  let J := rationalTateHom ℓ N.ker.subtype
  let P := rationalTateHom ℓ (normComplement i N d ni)
  let nmap := rationalTateHom ℓ N
  have pj : P.comp J = (d : TateField ℓ) • LinearMap.id :=
    (rationalTateHom_comp ℓ _ _).symm.trans ((congrArg (rationalTateHom ℓ)
      (normComplement_comp_inclusion i N d ni)).trans (rationalTateHom_nsmul_id ℓ d))
  have pi : P.comp I = 0 := (rationalTateHom_comp ℓ _ _).symm.trans ((congrArg (rationalTateHom ℓ)
      (normComplement_comp_pullback i N d ni)).trans (rationalTateHom_zero ℓ))
  have jp : J.comp P = (d : TateField ℓ) • LinearMap.id - I.comp nmap := by
    change (rationalTateHom ℓ _).comp (rationalTateHom ℓ _) = _
    rw [← rationalTateHom_comp,inclusion_comp_normComplement,rationalTateHom_sub,rationalTateHom_nsmul_id,rationalTateHom_comp]
  have dn : (d : TateField ℓ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change I.range.mkQ (J z) = 0 at hz
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero I.range).mp hz
    have applyP := congrArg P ha
    change (P.comp I) a = (P.comp J) z at applyP
    rw [pi,pj] at applyP
    have hz' : (d : TateField ℓ) • z = 0 := applyP.symm
    have hz'' := congrArg (fun x => (d : TateField ℓ)⁻¹ • x) hz'
    simpa only [smul_smul,inv_mul_cancel₀ dn,one_smul,smul_zero] using hz''
  · intro z
    obtain ⟨b,rfl⟩ := I.range.mkQ_surjective z
    refine ⟨(d : TateField ℓ)⁻¹ • P b,?_⟩
    change I.range.mkQ (J ((d : TateField ℓ)⁻¹ • P b)) = I.range.mkQ b
    rw [map_smul,map_smul,show J (P b) = (d : TateField ℓ) • b-I (nmap b) from LinearMap.congr_fun jp b,
      map_sub,map_smul,show I.range.mkQ (I (nmap b)) = 0 from (Submodule.Quotient.mk_eq_zero I.range).mpr ⟨_,rfl⟩,
      sub_zero,smul_smul,inv_mul_cancel₀ dn,one_smul]

def normKernelQuotientEquiv : groupRationalTate ℓ N.ker ≃ₗ[TateField ℓ]
    (groupRationalTate ℓ B ⧸ LinearMap.range (rationalTateHom ℓ i)) :=
  LinearEquiv.ofBijective _ (normKernelToQuotient_bijective ℓ i N d positive ni)

end Ree.DefiningField.PrymModel
