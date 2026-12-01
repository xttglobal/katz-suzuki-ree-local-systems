/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! If a finite boundary is fixed by the sign involution, its localization
sequence induces an isomorphism on the joint sign and cubic character. -/
noncomputable section
namespace Katz.FiniteBoundary

variable {E B U V : Type*} [Field E] [CharZero E]
  [AddCommGroup B] [Module E B] [AddCommGroup U] [Module E U]
  [AddCommGroup V] [Module E V]

def characterSpace {W : Type*} [AddCommGroup W] [Module E W]
    (s t : Module.End E W) (c : E) :=
  LinearMap.ker (s + LinearMap.id) ⊓ LinearMap.ker (t - c • LinearMap.id)

omit [CharZero E] in
theorem mem_characterSpace {W : Type*} [AddCommGroup W] [Module E W]
    (s t : Module.End E W) (c : E) (x : W) :
    x ∈ characterSpace s t c ↔ s x = -x ∧ t x = c • x := by
  simp [characterSpace, LinearMap.mem_ker, add_eq_zero_iff_eq_neg, sub_eq_zero]

variable (delta : B →ₗ[E] U) (f : U →ₗ[E] V)
  (exactAtOpen : LinearMap.range delta = LinearMap.ker f)
  (onto : Function.Surjective f) (s t : Module.End E U) (s' t' : Module.End E V)
  (fixed : ∀ b, s (delta b) = delta b)
  (fs : ∀ x, f (s x) = s' (f x)) (ft : ∀ x, f (t x) = t' (f x))
  (comm : ∀ x, s (t x) = t (s x)) (c : E)

include exactAtOpen onto fixed fs ft comm in
theorem fillingEquiv :
    ∃ e : characterSpace s t c ≃ₗ[E] characterSpace s' t' c,
      ∀ x, (e x : V) = f x := by
  have fixedKer (x : U) (hx : f x = 0) : s x = x := by
    have h : x ∈ LinearMap.range delta := exactAtOpen.symm ▸ (show x ∈ LinearMap.ker f from hx)
    obtain ⟨b, rfl⟩ := h
    exact fixed b
  have zeroKer (x : U) (hs : s x = -x) (hx : f x = 0) : x = 0 := by
    have h : (2 : E) • x = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact hs.symm.trans (fixedKer x hx)
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  let g := f.restrict (p := characterSpace s t c) (q := characterSpace s' t' c) (by
    intro x hx
    obtain ⟨hs,ht⟩ := (mem_characterSpace _ _ _ _).mp hx
    apply (mem_characterSpace _ _ _ _).mpr
    exact ⟨(fs x).symm.trans (by rw [hs, map_neg]), (ft x).symm.trans (by rw [ht, map_smul])⟩)
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    apply Subtype.ext
    exact zeroKer x ((mem_characterSpace _ _ _ _).mp x.property).1
      (congrArg Subtype.val hx)
  have surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨ys, yt⟩ := (mem_characterSpace _ _ _ _).mp hy
    obtain ⟨x, rfl⟩ := onto y
    have k : s (s x + x) = s x + x := fixedKer _ (by rw [map_add, fs, ys, neg_add_cancel])
    have ss : s (s x) = x := by
      rw [map_add, add_comm (s x) x] at k
      exact add_right_cancel k
    let z := (2 : E)⁻¹ • (x - s x)
    have zs : s z = -z := by
      dsimp only [z]
      rw [map_smul, map_sub, ss, ← smul_neg, neg_sub]
    have fz : f z = f x := by
      simp only [z, map_smul, map_sub, fs, ys, sub_neg_eq_add, ← two_smul E, smul_smul]
      simp
    have zt : t z = c • z := by
      apply sub_eq_zero.mp
      apply zeroKer
      · calc
          s (t z - c • z) = t (s z) - c • s z := by rw [map_sub, comm, s.map_smul c z]
          _ = -(t z - c • z) := by rw [zs, map_neg, smul_neg]; abel
      · calc
          f (t z - c • z) = t' (f z) - c • f z := by rw [map_sub, ft, f.map_smul c z]
          _ = 0 := by rw [fz, yt, sub_self]
    refine ⟨⟨z,(mem_characterSpace _ _ _ _).mpr ⟨zs,zt⟩⟩, Subtype.ext fz⟩
  exact ⟨LinearEquiv.ofBijective g ⟨inj,surj⟩, fun _ => rfl⟩

end Katz.FiniteBoundary
