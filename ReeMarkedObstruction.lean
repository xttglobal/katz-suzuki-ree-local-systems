/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTable
import Ree.GrossMarkedPoint
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! At Gross's third marked point, the published decomposition group has order
seven. No unitary constant twist of a degree-D representation of that group
has the trace of Katz's normalized sheaf at 1. -/
namespace Ree.GrossMarkedPoint
open Polynomial Module ComplexConjugate
open DefiningField

noncomputable local instance (n : ℕ) : Fintype (ReeField n) := Fintype.ofFinite _
noncomputable local instance (n : ℕ) : DecidableEq (ReeField n) := Classical.decEq _

theorem normalizedTrace_one (n : ℕ) (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) :
    normalizedTrace n φ (1 : ReeField n) = 1 := by
  classical
  have hq : Fintype.card (ReeField n) = q n := Fintype.card_eq_nat_card.trans (reeField_card n)
  let σ := tits (K := ReeField n) n
  have roots : Finset.univ.filter (fun y : ReeField n => y^2 + y^(3*h n) = 1-1) = {0,-1} := by
    ext y
    have hy : σ y = y ^ (3*h n) := by simp [σ, tits, iterateFrobenius_def, h, pow_succ, Nat.mul_comm]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Finset.mem_insert,
      Finset.mem_singleton, ← hy]
    constructor
    · intro eq
      have hy' : σ y = -y^2 := by linear_combination eq
      have hs := tits_square n hq y
      change σ (σ y) = y^3 at hs
      rw [hy', map_neg, map_pow, hy'] at hs
      have hz : y^3 * (y+1) = 0 := by linear_combination -hs
      rcases mul_eq_zero.mp hz with z|z
      · exact Or.inl (by simpa using z)
      · right; linear_combination z
    · rintro (rfl|rfl) <;> simp
  rw [katz_ree_trace n hq φ hp, roots]
  have hne : (0 : ReeField n) ≠ -1 := by simp
  norm_num [hne]

private theorem rootsPolynomial {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7)
    (m : Multiset ℂ) (hm : ∀ z ∈ m, z^7 = 1) :
    ∃ P : ℤ[X], P.eval 1 = (m.card : ℤ) ∧ aeval ζ P = m.sum ∧
      aeval (ζ^6) P = conj m.sum := by
  have hc : conj ζ = ζ^6 := by
    have hu : ζ * conj ζ = 1 := by rw [Complex.mul_conj', hζ.norm'_eq_one (by decide)]; norm_num
    have hv : ζ * ζ^6 = 1 := by simpa [pow_succ'] using hζ.pow_eq_one
    exact mul_left_cancel₀ (hζ.ne_zero (by decide)) (hu.trans hv.symm)
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons z m ih =>
    obtain ⟨P,hd,hp,hc'⟩ := ih (fun y hy => hm y (Multiset.mem_cons_of_mem hy))
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one (hm z (Multiset.mem_cons_self _ _))
    refine ⟨X^i + P, ?_, ?_, ?_⟩ <;> simp [hd, hp, hc', hc, add_comm]

theorem orderSeven_trace_norm_ne_one (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hD : finrank ℂ V = D n) (T : Module.End ℂ V)
    (hT : T^7 = 1) : ‖LinearMap.trace ℂ V T‖ ≠ 1 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 7)
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  have hall (z : ℂ) (hz : z ∈ T.charpoly.roots) : z^7 = 1 := by
    have hev := (Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr
      ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hz)
    obtain ⟨v,hv⟩ := hev.exists_hasEigenvector
    have hh := hv.pow_apply 7
    rw [hT, Module.End.one_apply] at hh
    have hzero : (z^7-1) • v = 0 := by rw [sub_smul, ← hh, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv.2)
  obtain ⟨P,hd,hp,hc⟩ := rootsPolynomial hζ T.charpoly.roots hall
  have split := IsAlgClosed.splits T.charpoly
  rw [← split.natDegree_eq_card_roots, T.charpoly_natDegree, hD] at hd
  have tr := Module.End.trace_eq_sum_roots_charpoly_of_splits (f := T) split
  intro he
  apply order_seven_trace_product_ne_one n P hd hζ
  rw [hp, hc, ← tr, Complex.mul_conj', he]
  norm_num

/-- The unscaled trace discrepancy survives every constant twist of weight zero. -/
theorem unscaled_marked_obstruction (n : ℕ) (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hD : finrank ℂ V = D n) (T : Module.End ℂ V) (hT : T^7 = 1)
    (u : ℂ) (hu : ‖u‖ = 1) :
    normalizedTrace n φ (1 : ReeField n) ≠ u * LinearMap.trace ℂ V T := by
  rw [normalizedTrace_one n φ hp]
  intro ht
  apply orderSeven_trace_norm_ne_one n hD T hT
  simpa only [norm_one, norm_mul, hu, one_mul] using (congrArg norm ht).symm

end Ree.GrossMarkedPoint

namespace Ree.GrossMarkedPoint
open Module DefiningField
noncomputable local instance (n : ℕ) : Fintype (ReeField n) := Fintype.ofFinite _
noncomputable local instance (n : ℕ) : DecidableEq (ReeField n) := Classical.decEq _

/-- No geometrically irreducible action can have both marked Frobenius
operators implementing the same conjugation. Only the determinant consequence
of purity on the Fourier side and Gross's seventh-power identity are needed. -/
theorem unscaled_frobenius_incompatible (n : ℕ) (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (hD : finrank ℂ V = D n) {I : Type*} (ρ : I → End ℂ V) (α : I → I)
    (irreducible : ∀ W : Submodule ℂ V, (∀ s x, x ∈ W → ρ s x ∈ W) → W = ⊥ ∨ W = ⊤)
    (A B : End ℂ V) (traceA : LinearMap.trace ℂ V A = normalizedTrace n φ (1 : ReeField n))
    (pureA : ‖LinearMap.det A‖ = 1) (orderB : B^7 = 1)
    (airy : ∀ s, A * ρ s = ρ (α s) * A) (gross : ∀ s, B * ρ s = ρ (α s) * B) : False := by
  let T := B^6 * A
  have left : B^6 * B = 1 := by simpa only [← pow_succ] using orderB
  have right : B * B^6 = 1 := by simpa only [← pow_succ'] using orderB
  have BT : B * T = A := by rw [show T = B^6*A from rfl, ← mul_assoc, right, one_mul]
  have inj : Function.Injective (fun f : End ℂ V => B*f) := by
    intro x y h
    change B*x = B*y at h
    calc
      x = B^6 * (B*x) := by rw [← mul_assoc, left, one_mul]
      _ = B^6 * (B*y) := congrArg (fun f : End ℂ V => B^6*f) h
      _ = y := by rw [← mul_assoc, left, one_mul]
  have comm (s : I) : T * ρ s = ρ s * T := by
    apply inj
    change B * (T * ρ s) = B * (ρ s * T)
    rw [← mul_assoc, BT, ← mul_assoc, gross, mul_assoc, BT, airy]
  obtain ⟨u,hu⟩ := T.exists_eigenvalue
  have stable (s : I) (x : V) (hx : x ∈ T.eigenspace u) : ρ s x ∈ T.eigenspace u := by
    apply End.mem_eigenspace_iff.mpr
    have eq := DFunLike.congr_fun (comm s) x
    change T (ρ s x) = ρ s (T x) at eq
    rw [eq,End.mem_eigenspace_iff.mp hx,map_smul]
  have top := (irreducible _ stable).resolve_left hu
  have scalar : A = u • B := by
    ext x
    have mem : x ∈ T.eigenspace u := by rw [top]; trivial
    have eq := DFunLike.congr_fun BT x
    change B (T x) = A x at eq
    rw [End.mem_eigenspace_iff.mp mem, map_smul] at eq
    exact eq.symm
  have detB : ‖LinearMap.det B‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 7 ≠ 0)).mp
    simpa only [map_pow, map_one, norm_pow, norm_one] using
      congrArg (fun f : End ℂ V => ‖LinearMap.det f‖) orderB
  have pu : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u) (finrank_pos.ne' : finrank ℂ V ≠ 0)).mp
    simpa only [scalar, LinearMap.det_smul, norm_mul, norm_pow, detB, mul_one] using pureA
  apply unscaled_marked_obstruction n φ hp hD B orderB u pu
  rw [← traceA, scalar, map_smul, smul_eq_mul]

/-- Restriction to the geometric normal subgroup cannot identify a pure
representation with Katz's marked trace and a representation with Gross's
marked Frobenius order. Both arithmetic representations remain explicit. -/
theorem unscaled_geometric_restrictions (n : ℕ) (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0)
    {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] (F : G)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    [AddCommGroup W] [Module ℂ W] (hD : finrank ℂ V = D n)
    (airy : G →* End ℂ V) (gross : G →* End ℂ W)
    (irreducible : ∀ U : Submodule ℂ V,
      (∀ s : N, ∀ x, x ∈ U → airy s x ∈ U) → U = ⊥ ∨ U = ⊤)
    (traceA : LinearMap.trace ℂ V (airy F) = normalizedTrace n φ (1 : ReeField n))
    (pureA : ‖LinearMap.det (airy F)‖ = 1) (orderG : (gross F)^7 = 1) :
    ¬ ∃ e : V ≃ₗ[ℂ] W, ∀ (s : N) (x : V), e (airy s x) = gross s (e x) := by
  rintro ⟨e,he⟩
  let J : G →* End ℂ V := e.symm.conjRingEquiv.toMonoidHom.comp gross
  have eq (s : N) : J s = airy s := by
    ext x
    change e.symm (gross s (e x)) = airy s x
    rw [← he, LinearEquiv.symm_apply_apply]
  let α (s : N) : N := ⟨F * s * F⁻¹, hN.conj_mem _ s.property F⟩
  have equivariance (π : G →* End ℂ V) (s : N) : π F * π s = π (α s) * π F := by
    change π F * π (s : G) = π (F * s * F⁻¹) * π F
    rw [← map_mul, ← map_mul, mul_assoc (F * (s : G)), inv_mul_cancel, mul_one]
  have order : (J F)^7 = 1 := by
    change (e.symm.conjRingEquiv (gross F))^7 = 1
    rw [← map_pow, orderG, map_one]
  apply unscaled_frobenius_incompatible n φ hp hD (fun s : N => airy s) α
    irreducible (airy F) (J F) traceA pureA order (equivariance airy)
  intro s
  rw [← eq s, ← eq (α s)]
  exact equivariance J s

end Ree.GrossMarkedPoint
