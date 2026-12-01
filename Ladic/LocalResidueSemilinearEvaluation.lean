/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! A local endomorphism acts on a rational residue field by its
coefficient automorphism. Every residue class has a constant lift; the
maximal ideal is preserved by the local homomorphism. Thus a fixed
regular germ has coefficient-fixed residue, without conjugating a
rational-function coordinate or its induced projective automorphism. -/
noncomputable section
namespace Ladic
set_option autoImplicit false
universe u v
variable {R : Type u} {K : Type v} [CommRing R] [IsLocalRing R] [Field K]
  (j : K →+* R) (e : R →+* K) (hj : ∀ c, e (j c) = c)
  (s : R →+* R) [IsLocalHom s] (a : K →+* K)
  (hc : ∀ c, s (j c) = j (a c))

include j hj hc

theorem localResidueSemilinear_evaluate (r : R) : e (s r) = a (e r) := by
  have he : Function.Surjective e := fun c => ⟨j c, hj c⟩
  have hker : RingHom.ker e = IsLocalRing.maximalIdeal R :=
    IsLocalRing.ker_eq_maximalIdeal e he
  have hr : r - j (e r) ∈ IsLocalRing.maximalIdeal R := by
    rw [← hker, RingHom.mem_ker, map_sub, hj, sub_self]
  have hs := _root_.map_nonunit s (r - j (e r)) hr
  rw [← hker, RingHom.mem_ker, map_sub, map_sub, hc, hj] at hs
  exact sub_eq_zero.mp hs

theorem localResidueSemilinear_fixed_germ (r : R) (hr : s r = r) :
    a (e r) = e r :=
  (localResidueSemilinear_evaluate j e hj s a hc r).symm.trans (congrArg e hr)

end Ladic
