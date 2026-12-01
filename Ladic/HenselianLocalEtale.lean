/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianStandardEtale
public import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section
open IsLocalRing Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every residue-field point of an étale algebra over a henselian local ring
lifts uniquely. This is the pointed étale formulation of Stacks 04GG (1) → (8). -/
theorem henselianLocal_etale_comp_bijective (R A : Type u) [CommRing R] [CommRing A]
    [HenselianLocalRing R] [Algebra R A] [Algebra.Etale R A] :
    Function.Bijective (fun f : A →ₐ[R] R =>
      (Ideal.Quotient.mkₐ R (maximalIdeal R)).comp f) := by
  refine ⟨unramified_comp_quotient_injective R A R (maximalIdeal R) HenselianRing.jac, ?_⟩
  intro f
  let Q := RingHom.ker f.toRingHom
  haveI : Q.IsPrime := RingHom.ker_isPrime f.toRingHom
  obtain ⟨s, hs, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  haveI := hstd
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  have hn : f s ≠ 0 := hs
  have hu : IsUnit (f s) := isUnit_iff_ne_zero.mpr hn
  let f' : Localization.Away s →ₐ[R] R ⧸ maximalIdeal R :=
    IsLocalization.Away.liftAlgHom s hu (f := f)
  obtain ⟨g, hg⟩ := (henselian_isStandardEtale_comp_bijective R (maximalIdeal R)
    (Localization.Away s)).surjective f'
  refine ⟨g.comp (IsScalarTower.toAlgHom R A (Localization.Away s)), ?_⟩
  ext a
  have h := DFunLike.congr_fun hg (algebraMap A (Localization.Away s) a)
  exact h.trans (IsLocalization.Away.lift_eq s hu a)

end Ladic
