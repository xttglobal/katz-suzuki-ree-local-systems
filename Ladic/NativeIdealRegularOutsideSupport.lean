/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EffectiveCartierDivisorData

/-! Outside the closed support an ideal sheaf has unit regular equations
on an affine neighborhood. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
variable {X : Scheme}

theorem nativeIdeal_regularOutsideSupport (D : X.IdealSheafData) (x : X)
    (hx : x ∉ D.support) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ a : Γ(X, U.1), a ∈ nonZeroDivisors Γ(X, U.1) ∧ D.ideal U = Ideal.span {a} := by
  let W : X.Opens := ⟨(D.support : Set X)ᶜ, D.support.isClosed.isOpen_compl⟩
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ W from hx)
  have hi : hU.fromSpec '' PrimeSpectrum.zeroLocus (D.ideal ⟨U, hU⟩) = ∅ := by
    rw [hU.fromSpec_image_zeroLocus, ← D.coe_support_inter ⟨U, hU⟩]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hUW hy.2 hy.1
  have hI : D.ideal ⟨U, hU⟩ = ⊤ :=
    PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.image_eq_empty.mp hi)
  exact ⟨⟨U, hU⟩, hxU, 1, (nonZeroDivisors Γ(X, U)).one_mem,
    hI.trans Ideal.span_singleton_one.symm⟩

end Ladic
