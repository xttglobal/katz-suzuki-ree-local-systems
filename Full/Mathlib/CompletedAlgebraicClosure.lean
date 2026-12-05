/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Mathlib.CompletionAlgClosed
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The completed algebraic closure of a rank-one valued field (any characteristic)

Let `K` be a field (in `Type`) with a nontrivial valuation `w : Valuation K ℝ≥0`. We build

* `Comp w`  : the completion of `K` for `|x| = w x`;
* `AlgCl w` : an algebraic closure of `Comp w`, normed by the spectral norm;
* `Ω w`     : the completion of `AlgCl w`,

and prove:

* `Ω w` is algebraically closed (`isAlgClosed`), by the characteristic-free
  `CompletionAlgClosed.isAlgClosed_of_denseRange`;
* `value w : Valuation (Ω w) ℝ≥0` (the norm) restricts to `w` along `toΩ w : K →+* Ω w`
  (`value_toΩ`) and is nontrivial;
* the elements of `Ω w` algebraic over `K` are dense (`dense_isAlgebraic`), via continuity of
  roots: a root of a monic polynomial over `Comp w` is close to a root of a nearby polynomial
  over `K`;
* the transfer lemmas `completeSpace_withAbs` and `dense_withAbs` to the `WithAbs` presentation used
  by the version-1 library.
-/

noncomputable section

open Polynomial
open scoped NNReal

namespace CompletedAlgClosure

/-! ### Transfer to `WithAbs` -/

section Transfer

variable {E : Type*} [NormedField E] (a : AbsoluteValue E ℝ) (ha : ∀ x, a x = ‖x‖)
include ha

theorem isometry_withAbs_equiv : Isometry (WithAbs.equiv a) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => (ha x.ofAbs).symm)

theorem isometry_withAbs_equiv_symm : Isometry (WithAbs.equiv a).symm :=
  AddMonoidHomClass.isometry_of_norm _ (fun y => ha y)

theorem completeSpace_withAbs [CompleteSpace E] : CompleteSpace (WithAbs a) :=
  (completeSpace_congr (e := (WithAbs.equiv a).toEquiv)
    (isometry_withAbs_equiv a ha).isUniformEmbedding).2 ‹_›

theorem dense_withAbs {P : E → Prop} (hP : Dense {y : E | P y}) :
    Dense {x : WithAbs a | P x.ofAbs} := by
  have h := ((WithAbs.equiv a).symm.surjective.denseRange).dense_image
    (isometry_withAbs_equiv_symm a ha).continuous hP
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨x.ofAbs, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

end Transfer

variable {K : Type} [Field K] (w : Valuation K ℝ≥0)

/-- The real absolute value `x ↦ w x` (a copy of `Ladic.valuationRealAbsoluteValue`). -/
def absVal : AbsoluteValue K ℝ where
  toFun x := (w x : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by rw [NNReal.coe_eq_zero]; exact Valuation.zero_iff w
  add_le' x y := by
    have h : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y : ℝ) := by exact_mod_cast w.map_add x y
    exact h.trans (max_le (le_add_of_nonneg_right (NNReal.coe_nonneg _))
      (le_add_of_nonneg_left (NNReal.coe_nonneg _)))

/-- `K` normed by `w`. -/
abbrev Base := WithAbs (absVal w)

/-- The completion of `K` for `w`. -/
abbrev Comp := UniformSpace.Completion (Base w)

instance : IsUltrametricDist (Base w) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun x y => by
    change (w (x.ofAbs + y.ofAbs) : ℝ) ≤ max (w x.ofAbs : ℝ) (w y.ofAbs : ℝ)
    exact_mod_cast w.map_add _ _)

instance : IsUltrametricDist (Comp w) := IsUltrametricDist.of_normedAlgebra (Base w)

/-- `K → Comp w`. -/
def toComp : K →+* Comp w :=
  (UniformSpace.Completion.coeRingHom : Base w →+* Comp w).comp
    (WithAbs.equiv (absVal w)).symm.toRingHom

theorem norm_toComp (x : K) : ‖toComp w x‖ = w x := by
  change ‖((WithAbs.toAbs (absVal w) x : Base w) : Comp w)‖ = w x
  rw [UniformSpace.Completion.norm_coe]
  rfl

theorem denseRange_toComp : DenseRange (toComp w) :=
  UniformSpace.Completion.denseRange_coe.comp
    (WithAbs.equiv (absVal w)).symm.surjective.denseRange (UniformSpace.Completion.continuous_coe _)

variable [hw : w.IsNontrivial]

instance : NontriviallyNormedField (Comp w) :=
  NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨x, hx0, hx1⟩ := hw.exists_val_nontrivial
    refine ⟨toComp w x, ?_, ?_⟩
    · intro h
      exact hx0 (by rw [(map_eq_zero (toComp w)).mp h, map_zero])
    · rw [norm_toComp]
      intro h
      exact hx1 (by exact_mod_cast h))

/-- An algebraic closure of the completion. -/
abbrev AlgCl := AlgebraicClosure (Comp w)

instance : NormedField (AlgCl w) := spectralNorm.normedField (Comp w) (AlgCl w)

instance : NormedAlgebra (Comp w) (AlgCl w) := spectralNorm.normedAlgebra _ _

instance : IsUltrametricDist (AlgCl w) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := Comp w) (L := AlgCl w))

theorem norm_algCl_algebraMap (x : Comp w) : ‖algebraMap (Comp w) (AlgCl w) x‖ = ‖x‖ :=
  spectralNorm_extends x

/-- The completed algebraic closure. -/
abbrev Ω := UniformSpace.Completion (AlgCl w)

instance : IsUltrametricDist (Ω w) := IsUltrametricDist.of_normedAlgebra (AlgCl w)

/-- `K → AlgCl w`. -/
def toAlgCl : K →+* AlgCl w := (algebraMap (Comp w) (AlgCl w)).comp (toComp w)

/-- `K → Ω w`. -/
def toΩ : K →+* Ω w :=
  (UniformSpace.Completion.coeRingHom : AlgCl w →+* Ω w).comp (toAlgCl w)

theorem norm_toΩ (x : K) : ‖toΩ w x‖ = w x := by
  change ‖((toAlgCl w x : AlgCl w) : Ω w)‖ = w x
  rw [UniformSpace.Completion.norm_coe]
  change ‖algebraMap (Comp w) (AlgCl w) (toComp w x)‖ = w x
  rw [norm_algCl_algebraMap, norm_toComp]

/-- **`Ω w` is algebraically closed**, in every characteristic. -/
instance isAlgClosed : IsAlgClosed (Ω w) :=
  CompletionAlgClosed.isAlgClosed_of_denseRange (K := AlgCl w)
    (UniformSpace.Completion.denseRange_coe)

/-- The valuation of `Ω w` given by its norm. -/
def value : Valuation (Ω w) ℝ≥0 := NormedField.valuation

theorem value_apply (y : Ω w) : (value w y : ℝ) = ‖y‖ := rfl

theorem value_toΩ (x : K) : value w (toΩ w x) = w x := by
  apply NNReal.eq
  rw [value_apply, norm_toΩ]

instance value_isNontrivial : (value w).IsNontrivial := by
  obtain ⟨x, hx0, hx1⟩ := hw.exists_val_nontrivial
  exact ⟨⟨toΩ w x, by rw [value_toΩ]; exact hx0, by rw [value_toΩ]; exact hx1⟩⟩

/-- Continuity of roots: every element of `AlgCl w` is approximated by roots of monic polynomials
over `K`. -/
theorem exists_root_near (α : AlgCl w) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : AlgCl w, (∃ g : K[X], g.Monic ∧ g.eval₂ (toAlgCl w) β = 0) ∧ ‖α - β‖ < ε := by
  letI : Algebra K (Comp w) := (toComp w).toAlgebra
  have hint : IsIntegral (Comp w) α := Algebra.IsIntegral.isIntegral α
  set f := minpoly (Comp w) α with hf
  have hfm : f.Monic := minpoly.monic hint
  have hd : 0 < f.natDegree := minpoly.natDegree_pos hint
  set d := f.natDegree with hd_def
  set R := max ‖α‖ 1 with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε' : ℝ := (ε / R) ^ d / (d + 1) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨g, hgm, hgdeg, hgc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (denseRange_toComp w)
      hfm hε'pos
  have hsplit : ((g.map (algebraMap K (Comp w))).map (algebraMap (Comp w) (AlgCl w))).Splits := by
    rw [Polynomial.map_map]
    exact IsAlgClosed.splits _
  obtain ⟨β, hβ, hαβ⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (K := Comp w)
    (L := AlgCl w) hε'pos (minpoly.aeval _ α) hfm (hgm.map _)
    (by rw [natDegree_map, ← hgdeg]) hgc hsplit
  refine ⟨β, ⟨g, hgm, ?_⟩, ?_⟩
  · rw [mem_aroots] at hβ
    have h2 := hβ.2
    rw [aeval_def, eval₂_map] at h2
    exact h2
  · rw [← hd_def] at hαβ
    have h1 : ((d : ℝ) + 1) * ε' = (ε / R) ^ d := by
      rw [hε']
      field_simp
    rw [h1, Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hαβ
    calc ‖α - β‖ < ε / R * R := hαβ
      _ = ε := by field_simp

/-- **Density**: the elements of `Ω w` algebraic over `K` (for the algebra `toΩ w`) are dense. -/
theorem dense_isAlgebraic :
    letI : Algebra K (Ω w) := (toΩ w).toAlgebra
    Dense {y : Ω w | IsAlgebraic K y} := by
  letI : Algebra K (Ω w) := (toΩ w).toAlgebra
  set S : Set (AlgCl w) := {β | ∃ g : K[X], g.Monic ∧ g.eval₂ (toAlgCl w) β = 0} with hS
  have hSd : Dense S := by
    rw [Metric.dense_iff]
    intro α r hr
    obtain ⟨β, hβ, hαβ⟩ := exists_root_near w α hr
    exact ⟨β, by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hαβ, hβ⟩
  have himg := UniformSpace.Completion.denseRange_coe.dense_image
    (UniformSpace.Completion.continuous_coe _) hSd
  refine himg.mono ?_
  rintro _ ⟨β, ⟨g, hgm, hg⟩, rfl⟩
  refine ⟨g, hgm.ne_zero, ?_⟩
  rw [aeval_def]
  change g.eval₂ ((UniformSpace.Completion.coeRingHom : AlgCl w →+* Ω w).comp (toAlgCl w))
    (UniformSpace.Completion.coeRingHom β) = 0
  rw [← hom_eval₂, hg, map_zero]

end CompletedAlgClosure

/-! ## Axiom check -/
#print axioms CompletedAlgClosure.isAlgClosed
#print axioms CompletedAlgClosure.value_toΩ
#print axioms CompletedAlgClosure.dense_isAlgebraic
#print axioms CompletedAlgClosure.completeSpace_withAbs
#print axioms CompletedAlgClosure.dense_withAbs
