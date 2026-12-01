/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Arbitrary products of Bézout rings are Bézout: the two coefficients
in a Bézout identity can be chosen coordinatewise. -/
theorem product_isBezout {ι : Type*} (V : ι → Type*)
    [∀ i, CommRing (V i)] [∀ i, IsBezout (V i)] : IsBezout (∀ i, V i) := by
  classical
  apply IsBezout.iff_span_pair_isPrincipal.mpr
  intro x y
  let g : ∀ i, V i := fun i ↦ IsBezout.gcd (x i) (y i)
  choose a b hab using fun i ↦ IsBezout.gcd_eq_sum (x i) (y i)
  refine ⟨g, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hx | hy
    · rw [hx]
      apply Ideal.mem_span_singleton.mpr
      choose c hc using fun i ↦ IsBezout.gcd_dvd_left (x i) (y i)
      exact ⟨c, funext hc⟩
    · rw [Set.mem_singleton_iff.mp hy]
      apply Ideal.mem_span_singleton.mpr
      choose c hc using fun i ↦ IsBezout.gcd_dvd_right (x i) (y i)
      exact ⟨c, funext hc⟩
  · apply Ideal.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Ideal.mem_span_pair.mpr ⟨a, b, funext hab⟩

/-- A principal ideal in a product of domains is flat. Its multiplication
map has the same kernel as the support idempotent, so the ideal is
linearly equivalent to an idempotent localization. -/
theorem product_principal_ideal_flat {ι : Type*} (V : ι → Type*)
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] (g : ∀ i, V i) :
    Module.Flat (∀ i, V i) (Ideal.span {g}) := by
  classical
  let R := ∀ i, V i
  let e : R := fun i ↦ if g i = 0 then 0 else 1
  have he : IsIdempotentElem e := by
    change e * e = e
    ext i
    change e i * e i = e i
    by_cases h : g i = 0 <;> simp [e, h]
  let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R g
  have hk : LinearMap.ker f = Ideal.span {1 - e} := by
    rw [← he.ker_toSpanSingleton_eq_span]
    ext r
    change (r * g = 0) ↔ (r * e = 0)
    constructor
    · intro h
      ext i
      change r i * e i = 0
      have hi : r i * g i = 0 := congrFun h i
      by_cases hg : g i = 0
      · simp [e, hg]
      · simp [e, hg, (mul_eq_zero.mp hi).resolve_right hg]
    · intro h
      ext i
      change r i * g i = 0
      have hi : r i * e i = 0 := congrFun h i
      by_cases hg : g i = 0
      · simp [hg]
      · have hr : r i = 0 := by simpa [e, hg] using hi
        simp [hr]
  haveI : IsLocalization.Away e (R ⧸ Ideal.span {1 - e}) :=
    IsLocalization.Away.quotient_of_isIdempotentElem he
  haveI : Module.Flat R (R ⧸ Ideal.span {1 - e}) := IsLocalization.flat _ (.powers e)
  haveI : Module.Flat R (R ⧸ LinearMap.ker f) := by
    rw [hk]
    infer_instance
  let E : (R ⧸ LinearMap.ker f) ≃ₗ[R] Ideal.span {g} :=
    f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton g))
  exact Module.Flat.of_linearEquiv E.symm

/-- Finitely generated ideals of a product of Bézout domains are flat;
in particular this applies to arbitrary products of valuation domains. -/
theorem product_fg_ideal_flat {ι : Type*} (V : ι → Type*)
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, IsBezout (V i)]
    (I : Ideal (∀ i, V i)) (hI : I.FG) : Module.Flat (∀ i, V i) I := by
  haveI : IsBezout (∀ i, V i) := product_isBezout V
  obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG I hI).1
  rw [hg]
  exact product_principal_ideal_flat V g

end Ladic
