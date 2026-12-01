/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-! Laurent expansions grouped by exponents modulo m. In a power
coordinate z ↦ w^m the full field k((w)) is generated over k((z)) by
w. This identifies the full local field of the Kummer cover at infinity. -/
noncomputable section
namespace Ree.RigidityLaurent
open HahnSeries
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k]
abbrev parameter : LaurentSeries k := HahnSeries.single 1 1

private def scale (m : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (m : ℤ)
private theorem scale_le (m : ℕ) (hm : 0<m) (a b : ℤ) : scale m a≤scale m b ↔ a≤b :=
  mul_le_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℤ)<m)
private theorem scale_inj (m : ℕ) (hm : 0<m) : Function.Injective (scale m) := fun _ _ h =>
  le_antisymm ((scale_le m hm _ _).mp h.le) ((scale_le m hm _ _).mp h.ge)

private def emb (m : ℕ) (hm : 0<m) : ℤ ↪o ℤ := ⟨⟨scale m,scale_inj m hm⟩,scale_le m hm _ _⟩

def powerChart (m : ℕ) (hm : 0<m) : LaurentSeries k →ₐ[k] LaurentSeries k :=
  { HahnSeries.embDomainRingHom (R := k) (scale m) (scale_inj m hm) (scale_le m hm) with
    commutes' := fun c => by
      rw [LaurentSeries.algebraMap_apply]
      exact HahnSeries.embDomainRingHom_C }

theorem powerChart_parameter (m : ℕ) (hm : 0<m) :
    powerChart k m hm (parameter k)=(parameter k)^m := by
  change HahnSeries.embDomain (emb m hm) (HahnSeries.single (1 : ℤ) (1 : k))=_
  rw [HahnSeries.embDomain_single,parameter,HahnSeries.single_pow]
  congr 1
  simp

private theorem on_coeff (m : ℕ) (hm : 0<m) (x : LaurentSeries k) (j : ℤ) :
    (powerChart k m hm x).coeff (m*j)=x.coeff j := by
  exact HahnSeries.embDomain_coeff (f := emb m hm) (a := j) (x := x)

private theorem off_coeff (m : ℕ) (hm : 0<m) (x : LaurentSeries k) (j : ℤ) (hj : ¬(m : ℤ)∣j) :
    (powerChart k m hm x).coeff j=0 := by
  apply HahnSeries.embDomain_notin_range (f := emb m hm) (x := x)
  rintro ⟨a,ha⟩
  exact hj ⟨a,ha.symm⟩

private def part (m : ℕ) (hm : 0<m) (x : LaurentSeries k) (r : ℤ) : LaurentSeries k where
  coeff a := x.coeff (m*a+r)
  isPWO_support' := by
    apply (x.isPWO_support.image_of_monotone (f := fun j : ℤ => (j-r)/(m : ℤ))
      (fun a b h => Int.ediv_le_ediv (by exact_mod_cast hm) (sub_le_sub_right h _))).mono
    intro j hj
    refine ⟨m*j+r,hj,?_⟩
    change (m*j+r-r)/(m : ℤ)=j
    rw [add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by exact_mod_cast Nat.ne_of_gt hm)]

theorem powerChart_expansion (m : ℕ) (hm : 0<m) (x : LaurentSeries k) :
    ∃ y : Fin m → LaurentSeries k, x=∑ r : Fin m,(parameter k)^r.val*powerChart k m hm (y r) := by
  classical
  use fun r => part k m hm x r.val
  ext j
  let r : Fin m := ⟨(j%(m : ℤ)).toNat,by
    have h0 := Int.emod_nonneg j (by exact_mod_cast Nat.ne_of_gt hm : (m : ℤ)≠0)
    have h1 := Int.emod_lt_of_pos j (by exact_mod_cast hm : (0 : ℤ)<m)
    omega⟩
  have hr : (r.val : ℤ)=j%m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt hm))
  have hsplit : (m : ℤ)*(j/m)+r.val=j := by rw [hr,add_comm]; exact Int.emod_add_mul_ediv _ _
  rw [HahnSeries.coeff_sum,Finset.sum_eq_single r]
  · simp only [parameter,HahnSeries.single_pow,one_pow,HahnSeries.coeff_single_mul,one_mul,nsmul_eq_mul,mul_one]
    rw [show j-(r.val : ℤ)=m*(j/m) by omega,on_coeff]
    change x.coeff j=x.coeff (m*(j/m)+r.val)
    rw [hsplit]
  · intro b _ hbr
    simp only [parameter,HahnSeries.single_pow,one_pow,HahnSeries.coeff_single_mul,one_mul,nsmul_eq_mul,mul_one]
    apply off_coeff
    rintro ⟨d,hd⟩
    apply hbr
    apply Fin.ext
    have eq : j=(b.val : ℤ)+d*m := by rw [mul_comm] at hd; omega
    have hmod := congrArg (fun v : ℤ => v % m) eq
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.isLt)] at hmod
    exact_mod_cast hmod.symm.trans hr.symm
  · simp

/-- Any subfield containing the expanded Laurent field and the
uniformizer is the whole local field. -/
theorem powerChart_generates (m : ℕ) (hm : 0<m) (F : Subfield (LaurentSeries k))
    (himage : ∀ y,powerChart k m hm y∈F) (hparam : parameter k∈F) : F=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := powerChart_expansion k m hm x
  rw [hy]
  exact F.sum_mem (fun r _ => F.mul_mem (F.pow_mem hparam _) (himage _))

end Ree.RigidityLaurent
