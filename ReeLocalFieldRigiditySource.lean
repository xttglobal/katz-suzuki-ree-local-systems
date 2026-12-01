/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeLaurentPowerRigiditySource
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! An embedding of the completed field in the reciprocal quotient
coordinate extends to the Laurent parameter upstairs. The algebraic
closure of the residue field makes the possible roots differ by a
constant, so every choice has the same full inertia. -/
noncomputable section
namespace Ree.RigidityLaurent
open Polynomial IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 5000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

private theorem chart_algebraic (m : ℕ) (hm : 0<m) :
    Algebra.IsAlgebraic (powerChart k m hm).fieldRange (LaurentSeries k) := by
  let p := powerChart k m hm
  let A := algebraicClosure p.fieldRange (LaurentSeries k)
  have full : A.toSubfield=⊤ := by
    apply powerChart_generates k m hm
    · intro y
      exact A.algebraMap_mem (p.equivFieldRange y)
    · apply mem_algebraicClosure_iff'.mpr
      refine ⟨X^m-C (p.equivFieldRange (parameter k)),monic_X_pow_sub_C _ hm.ne',?_⟩
      change aeval (parameter k) (X^m-C (p.equivFieldRange (parameter k)))=0
      simp only [map_sub,map_pow,aeval_X,aeval_C]
      exact sub_eq_zero.mpr (powerChart_parameter k m hm).symm
  constructor
  intro x
  apply mem_algebraicClosure_iff.mp
  change x∈A.toSubfield
  rw [full]
  trivial

private theorem extend_subfield [IsAlgClosed L] {F : Type} [Field F] [Algebra k F]
    (S : IntermediateField k F) [Algebra.IsAlgebraic S F] (t : S →ₐ[k] L) :
    ∃ j : F →ₐ[k] L, ∀ s : S,j s=t s := by
  letI : Algebra S L := t.toRingHom.toAlgebra
  letI : IsScalarTower k S L := IsScalarTower.of_algebraMap_eq (fun a => (t.commutes a).symm)
  let f := IsAlgClosed.lift (R := S) (S := F) (M := L)
  exact ⟨f.restrictScalars k,fun s => f.commutes s⟩

private theorem extend_embedding [IsAlgClosed L] {F E : Type} [Field F] [Field E] [Algebra k F] [Algebra k E]
    (p : F →ₐ[k] E) (ha : Algebra.IsAlgebraic p.fieldRange E) (b : F →ₐ[k] L) :
    ∃ j : E →ₐ[k] L, ∀ y,j (p y)=b y := by
  letI := ha
  obtain ⟨j,hj⟩ := extend_subfield p.fieldRange (b.comp p.equivFieldRange.symm.toAlgHom)
  refine ⟨j,fun y => ?_⟩
  have h := hj (p.equivFieldRange y)
  change j (p y)=b (p.equivFieldRange.symm (p.equivFieldRange y)) at h
  rw [p.equivFieldRange.symm_apply_apply] at h
  exact h

/-- No root is specified in the extension. Root-of-unity ambiguity is
handled over the algebraically closed residue field below. -/
theorem extend_powerChart [IsAlgClosed L] (m : ℕ) (hm : 0<m) (b : LaurentSeries k →ₐ[k] L) :
    ∃ j : LaurentSeries k →ₐ[k] L, ∀ y,j (powerChart k m hm y)=b y := by
  exact extend_embedding (powerChart k m hm) (chart_algebraic m hm) b

private theorem root_in_constants [IsAlgClosed k] (m : ℕ) (hm : 0<m) {a : L} (ha : a^m=1) :
    ∃ c : k,algebraMap k L c=a := by
  have hi : IsIntegral k a := by
    refine ⟨X^m-C 1,monic_X_pow_sub_C _ hm.ne',?_⟩
    simp [ha]
  let S := IntermediateField.adjoin k {a}
  letI : Algebra.IsAlgebraic k S := isAlgebraic_adjoin_simple hi
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic S
  exact IntermediateField.mem_bot.mp (hb ▸ (IntermediateField.subset_adjoin k {a} (Set.mem_singleton a)))

theorem parameter_ne_zero : parameter k≠0 := HahnSeries.single_ne_zero one_ne_zero

/-- In the Laurent embedding chosen above, any specific m-th root of
the lower uniformizer is a constant multiple of the upper uniformizer. -/
theorem root_eq_constant_parameter [IsAlgClosed k] [IsAlgClosed L] (m : ℕ) (hm : 0<m)
    (b : LaurentSeries k →ₐ[k] L) {a : L} (ha : a^m=b (parameter k)) :
    ∃ (j : LaurentSeries k →ₐ[k] L) (c : kˣ),
      (∀ y,j (powerChart k m hm y)=b y) ∧ a=algebraMap k L (c : k)*j (parameter k) := by
  obtain ⟨j,hj⟩ := extend_powerChart m hm b
  have nz : j (parameter k)≠0 := (map_ne_zero j).mpr parameter_ne_zero
  have hpow : (j (parameter k))^m=b (parameter k) := by rw [←map_pow,←powerChart_parameter k m hm,hj]
  have hr : (a/j (parameter k))^m=1 := by rw [div_pow,ha,←hpow,div_self (pow_ne_zero _ nz)]
  obtain ⟨c,hc⟩ := root_in_constants (k := k) m hm hr
  have ca : a≠0 := by
    intro h
    rw [h,zero_div,zero_pow hm.ne'] at hr
    exact zero_ne_one hr
  have cn : c≠0 := by
    intro h
    rw [h,map_zero] at hc
    exact div_ne_zero ca nz hc.symm
  exact ⟨j,Units.mk0 c cn,hj,(eq_div_iff nz).mp hc |>.symm⟩

end Ree.RigidityLaurent
