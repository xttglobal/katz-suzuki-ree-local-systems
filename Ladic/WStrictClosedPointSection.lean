/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleClosedPointCover
public import Ladic.HenselianWStrictAscent
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A map from a product to a local ring selects the first factor if an
element inverted in the second factor is a nonunit in the target. -/
theorem algHom_prod_fst_of_not_isUnit (R A B S : Type u)
    [CommRing R] [CommRing A] [CommRing B] [CommRing S]
    [Algebra R A] [Algebra R B] [Algebra R S] [IsLocalRing S]
    (f : (A × B) →ₐ[R] S) (r : R)
    (hr : IsUnit (algebraMap R B r)) (hs : ¬IsUnit (algebraMap R S r)) :
    Nonempty (A →ₐ[R] S) := by
  have hadd : f (1, 0) + f (0, 1) = 1 := by
    rw [← map_add]
    have he : ((1, 0) + (0, 1) : A × B) = 1 := by ext <;> simp
    rw [he, map_one]
  have hright : ¬IsUnit (f (0, 1)) := by
    intro hu
    have he : algebraMap R S r * f (0, (↑hr.unit⁻¹ : B)) = f (0, 1) := by
      rw [← f.commutes r, ← map_mul]
      congr 1
      ext <;> simp [hr.mul_val_inv]
    exact hs (isUnit_of_mul_isUnit_left (he.symm ▸ hu))
  have hu := (IsLocalRing.isUnit_or_isUnit_of_add_one hadd).resolve_right hright
  have hidem : IsIdempotentElem (f (1, 0)) := by
    change f (1, 0) * f (1, 0) = f (1, 0)
    rw [← map_mul]
    congr 1
    ext <;> simp
  have hone : f (1, 0) = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hidem
  refine ⟨{
    toFun := fun a => f (a, 0)
    map_one' := hone
    map_zero' := map_zero f
    map_add' := fun a b => by simpa only [Prod.mk_add_mk, add_zero] using map_add f (a, 0) (b, 0)
    map_mul' := fun a b => by simpa only [Prod.mk_mul_mk, mul_zero] using map_mul f (a, 0) (b, 0)
    commutes' := ?_ }⟩
  intro a
  calc
    f (algebraMap R A a, 0) =
        f (algebraMap R (A × B) a * (1, 0)) := by congr 1; ext <;> simp
    _ = algebraMap R S a := by rw [map_mul, f.commutes, hone, mul_one]

/-- Over a w-strictly local ring, every étale neighborhood of a closed
point has a point in the corresponding maximal localization. -/
theorem wStrictLocal_closedPoint_etale_point (R A : Type u)
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (hR : IsWStrictLocalRing R) (m : Ideal R) [m.IsMaximal]
    (hpoint : (⟨m, inferInstance⟩ : PrimeSpectrum R) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R A))) :
    Nonempty (A →ₐ[R] Localization.AtPrime m) := by
  obtain ⟨s, hs, hE, hF⟩ := etale_closedPoint_cover R A m hpoint
  haveI := hE
  haveI := hF
  obtain ⟨f⟩ := hR.2 (A × Localization.Away s)
  apply algHom_prod_fst_of_not_isUnit R A (Localization.Away s) (Localization.AtPrime m)
    ((Algebra.ofId R (Localization.AtPrime m)).comp f) s
    (IsLocalization.Away.algebraMap_isUnit s)
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m s).mp hu hs

end Ladic
