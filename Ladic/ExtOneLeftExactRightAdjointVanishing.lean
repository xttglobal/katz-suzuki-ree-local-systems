/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtTwoInjectiveProductPresentation
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! Degree-one vanishing descends along a left-exact right adjoint. The
original cokernel comparison is monic by left exactness; adjunction
lifts its presenting map. No exactness of the right adjoint is assumed. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u v u' v' w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [EnoughInjectives D] [HasExt.{w} D]
  (L : C ⥤ D) (R : D ⥤ C)
  [R.Additive] [PreservesFiniteLimits R] [R.PreservesInjectiveObjects]

theorem extOne_leftExactRightAdjoint_eq_zero
    (a : L ⊣ R) (A : C) (N : D) (hN : ∀ x : Ext.{w} (L.obj A) N 1, x = 0)
    (x : Ext.{w} A (R.obj N) 1) : x = 0 := by
  let S := injectiveCokernelSequence N
  have hS : S.ShortExact := injectiveCokernelSequence_shortExact N
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono R).mp
    (inferInstanceAs (PreservesFiniteLimits R)) S hS
  letI : Mono (R.map S.f) := h.2
  let T := ShortComplex.mk (R.map S.f) (cokernel.π (R.map S.f))
    (cokernel.condition (R.map S.f))
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel (R.map S.f) }
  letI : Injective T.X₂ := by
    change Injective (R.obj (Injective.under N))
    infer_instance
  obtain ⟨q₀, hq₀⟩ := Ext.covariant_sequence_exact₁ A hT x
    (Ext.eq_zero_of_injective _) (by rfl : 0 + 1 = 1)
  let q := Ext.homEquiv₀ q₀
  have hq : (Ext.mk₀ q).comp hT.extClass (zero_add 1) = x :=
    (congrArg (fun b : Ext.{w} A T.X₃ 0 => b.comp hT.extClass (zero_add 1))
      (Ext.mk₀_homEquiv₀_apply q₀)).trans hq₀
  let t : T.X₃ ⟶ R.obj S.X₃ :=
    cokernel.desc (R.map S.f) (R.map S.g) (S.map R).zero
  letI : Mono t := h.1.mono_cokernelDesc
  let u : L.obj A ⟶ S.X₃ := (Adjunction.homEquiv a A S.X₃).symm (q ≫ t)
  obtain ⟨v₀, hv₀⟩ := Ext.covariant_sequence_exact₃ (L.obj A) hS
    (Ext.mk₀ u) (zero_add 1) (hN _)
  let v := Ext.homEquiv₀ v₀
  have hv : v ≫ S.g = u := by
    apply (Ext.mk₀_bijective (L.obj A) S.X₃).1
    exact (Ext.mk₀_comp_mk₀ v S.g).symm.trans
      ((congrArg (fun b : Ext.{w} (L.obj A) S.X₂ 0 =>
        b.comp (Ext.mk₀ S.g) (zero_add 0)) (Ext.mk₀_homEquiv₀_apply v₀)).trans hv₀)
  let p : A ⟶ T.X₂ := Adjunction.homEquiv a A S.X₂ v
  have hp : p ≫ R.map S.g = q ≫ t :=
    (Adjunction.homEquiv_naturality_right a v S.g).symm.trans
      ((congrArg (Adjunction.homEquiv a A S.X₃) hv).trans
        ((Adjunction.homEquiv a A S.X₃).apply_symm_apply (q ≫ t)))
  have hpq : p ≫ T.g = q := by
    apply (cancel_mono t).mp
    calc
      (p ≫ T.g) ≫ t = p ≫ R.map S.g := by
        dsimp only [T, t]
        rw [Category.assoc, cokernel.π_desc]
      _ = q ≫ t := hp
  calc
    x = (Ext.mk₀ q).comp hT.extClass (zero_add 1) := hq.symm
    _ = (Ext.mk₀ (p ≫ T.g)).comp hT.extClass (zero_add 1) :=
      congrArg (fun f : A ⟶ T.X₃ => (Ext.mk₀ f).comp hT.extClass (zero_add 1)) hpq.symm
    _ = 0 := by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
        hT.comp_extClass, Ext.comp_zero]
end Ladic
