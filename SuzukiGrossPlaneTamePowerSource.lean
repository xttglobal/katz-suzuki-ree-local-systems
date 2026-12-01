/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTameBaseSource
import Suzuki.LaurentScalingCoefficients
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! A Laurent power extension of prime-to-characteristic degree m.
Every intermediate algebra containing a series with nonzero linear
coefficient is the entire extension, by the m distinct embeddings
detected on that coefficient. -/
noncomputable section
namespace Suzuki.GrossPlane
open Ree.RigidityLaurent IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable (k : Type) [Field k] (m : ℕ) (hm : 0 < m)
local notation "F" => LaurentSeries k

def PowerExtension (d : ℕ) (_ : 0 < d) := LaurentSeries k
local notation "L" => PowerExtension k m hm
instance : Field L := inferInstanceAs (Field F)
def powerRaw : L ≃+* F := RingEquiv.refl F
include hm in
abbrev powerBaseAlgebra : Algebra F L := ((powerRaw k m hm).symm.toRingHom.comp (powerChart k m hm).toRingHom).toAlgebra

section
local instance : Algebra F L := powerBaseAlgebra k m hm

def powerVector (i : Fin m) : L := (powerRaw k m hm).symm ((parameter k) ^ i.val)

private theorem power_span : Submodule.span F (Set.range (powerVector k m hm)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := powerChart_expansion k m hm (powerRaw k m hm x)
  have hx : x = ∑ j : Fin m, (y j) • powerVector k m hm j := by
    apply (powerRaw k m hm).injective
    rw [map_sum]
    exact hy.trans (Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  rw [hx]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

instance power_finite : FiniteDimensional F L := ⟨(power_span k m hm) ▸ Submodule.fg_span (Set.finite_range _)⟩

theorem power_rank_le : Module.finrank F L ≤ m := by simpa using finrank_le_of_span_eq_top (power_span k m hm)

private theorem base_scale (a : rootsOfUnity m k) (x : F) :
    laurentScaling k a.val (powerChart k m hm x) = powerChart k m hm x := by
  ext j
  rw [laurentScaling_coeff]
  by_cases h : (m:ℤ) ∣ j
  · obtain ⟨b,rfl⟩ := h
    rw [zpow_mul,zpow_natCast,show ((a.val : k)^m) = 1 from
      congrArg Units.val ((mem_rootsOfUnity _ _).mp a.property),one_zpow,one_mul]
  · have hzero : (powerChart k m hm x).coeff j = 0 := by
      apply HahnSeries.embDomain_notin_range
      rintro ⟨y,hy⟩
      exact h ⟨y,hy.symm⟩
    rw [hzero,mul_zero]

def powerScaling (a : rootsOfUnity m k) : L ≃ₐ[F] L where
  __ := (powerRaw k m hm).trans ((laurentScaling k a.val).toRingEquiv.trans (powerRaw k m hm).symm)
  commutes' x := congrArg (powerRaw k m hm).symm (base_scale k m hm a x)

theorem coeff_one_scaling (a : rootsOfUnity m k) (x : L) :
    (powerRaw k m hm (powerScaling k m hm a x)).coeff 1 = (a.val:k) * (powerRaw k m hm x).coeff 1 := by
  change (laurentScaling k a.val (powerRaw k m hm x)).coeff 1 = _
  rw [laurentScaling_coeff,zpow_one]

variable [IsAlgClosed k] [NeZero (m:k)]

theorem generates_of_linear_coeff (D : IntermediateField F L) (x : D)
    (hx : (powerRaw k m hm (x:L)).coeff 1 ≠ 0) : D = ⊤ := by
  letI : NeZero m := ⟨hm.ne'⟩
  let f (a : rootsOfUnity m k) : D →ₐ[F] L := (powerScaling k m hm a).toAlgHom.comp D.val
  have inj : Function.Injective f := by
    intro a b h
    have eqn := congrArg (fun z : L => (powerRaw k m hm z).coeff 1) (DFunLike.congr_fun h x)
    change (powerRaw k m hm (powerScaling k m hm a (x:L))).coeff 1 = (powerRaw k m hm (powerScaling k m hm b (x:L))).coeff 1 at eqn
    rw [coeff_one_scaling,coeff_one_scaling] at eqn
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hx eqn))
  have low := (Nat.card_le_card_of_injective f inj).trans (card_algHom_le_finrank F D L)
  rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity k m] at low
  have full : D.toSubalgebra.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      ((power_rank_le k m hm).trans low))
  apply top_unique
  intro y _
  show y ∈ D.toSubalgebra.toSubmodule
  rw [full]
  trivial

omit [IsAlgClosed k] [NeZero (m:k)] in
theorem powerScaling_injective : Function.Injective (powerScaling k m hm) := by
    intro a b h
    have eqn := congrArg (fun e : L ≃ₐ[F] L => (powerRaw k m hm (e ((powerRaw k m hm).symm (parameter k)))).coeff 1) h
    simp only [coeff_one_scaling,RingEquiv.apply_symm_apply,parameter,HahnSeries.coeff_single_same,mul_one] at eqn
    exact Subtype.ext (Units.ext eqn)

theorem power_aut_lower : m ≤ Nat.card (L ≃ₐ[F] L) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have low := Nat.card_le_card_of_injective _ (powerScaling_injective k m hm)
  rwa [HasEnoughRootsOfUnity.natCard_rootsOfUnity k m] at low

theorem power_degree : Module.finrank F L = m := by
  exact le_antisymm (power_rank_le k m hm) ((power_aut_lower k m hm).trans (by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le))

instance powerGalois : IsGalois F L := IsGalois.of_card_aut_eq_finrank F L
  (le_antisymm (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
    ((power_rank_le k m hm).trans (power_aut_lower k m hm)))

end
end Suzuki.GrossPlane
