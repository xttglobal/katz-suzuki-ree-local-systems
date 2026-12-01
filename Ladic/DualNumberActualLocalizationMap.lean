/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.DualNumberInfinitesimalUnitKernel
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Group.Submonoid.Membership

/-! Dual-number coefficients localize by constant denominators. The
proof uses a common denominator for the two original coordinates and
independently clears the two kernel coordinates. This supplies
principal-open ring comparison data for the structural-pushforward
sheaf. -/
noncomputable section
namespace Ladic
universe u
variable {R : Type u} [CommRing R] (M : Submonoid R)
  (S : Type u) [CommRing S] [Algebra R S]

theorem dualNumberActualLocalizationMap [IsLocalization M S] :
    (M.map (TrivSqZeroExt.inlHom R R).toMonoidHom).IsLocalizationMap
      (dualNumberRingMap (algebraMap R S)) where
  map_units y := by
    obtain ⟨r, hr, hy⟩ := y.property
    have hy' : y.val = TrivSqZeroExt.inl r := hy.symm
    rw [hy']
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (algebraMap R S r)
    exact IsLocalization.map_units S ⟨r, hr⟩
  surj z := by
    obtain ⟨rf, rs, d, hd⟩ := IsLocalization.surj₂ M S z.fst z.snd
    let d' : M.map (TrivSqZeroExt.inlHom R R).toMonoidHom :=
      ⟨TrivSqZeroExt.inl (d : R), Submonoid.mem_map.mpr ⟨d, d.property, rfl⟩⟩
    refine ⟨((⟨rf, rs⟩ : DualNumber R), d'), ?_⟩
    apply TrivSqZeroExt.ext
    · change z.fst * algebraMap R S d = algebraMap R S rf
      exact hd.1
    · change z.fst * algebraMap R S 0 + z.snd * algebraMap R S d = algebraMap R S rs
      simpa only [map_zero, mul_zero, zero_add] using hd.2
  exists_of_eq {x y} h := by
    have hf : algebraMap R S x.fst = algebraMap R S y.fst := congrArg TrivSqZeroExt.fst h
    have hs : algebraMap R S x.snd = algebraMap R S y.snd := congrArg TrivSqZeroExt.snd h
    obtain ⟨df, hdf⟩ := IsLocalization.exists_of_eq (M := M) (S := S) hf
    obtain ⟨ds, hds⟩ := IsLocalization.exists_of_eq (M := M) (S := S) hs
    let d' : M.map (TrivSqZeroExt.inlHom R R).toMonoidHom :=
      ⟨TrivSqZeroExt.inl ((df * ds : M) : R),
        Submonoid.mem_map.mpr ⟨df * ds, (df * ds).property, rfl⟩⟩
    refine ⟨d', ?_⟩
    apply TrivSqZeroExt.ext
    · change (df : R) * (ds : R) * x.fst = (df : R) * (ds : R) * y.fst
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        congrArg (fun t : R => (ds : R) * t) hdf
    · change (df : R) * (ds : R) * x.snd + 0 * x.fst =
        (df : R) * (ds : R) * y.snd + 0 * y.fst
      simpa only [zero_mul, add_zero, mul_assoc] using
        congrArg (fun t : R => (df : R) * t) hds

variable {M} in
theorem dualNumberActualAwayLocalizationMap (r : R) [IsLocalization.Away r S] :
    (Submonoid.powers (TrivSqZeroExt.inl r : DualNumber R)).IsLocalizationMap
      (dualNumberRingMap (algebraMap R S)) := by
  have hM : (Submonoid.powers r).map (TrivSqZeroExt.inlHom R R).toMonoidHom =
      Submonoid.powers (TrivSqZeroExt.inl r : DualNumber R) := by
    calc
      _ = Submonoid.powers ((TrivSqZeroExt.inlHom R R) r) := Submonoid.map_powers _ _
      _ = Submonoid.powers (TrivSqZeroExt.inl r : DualNumber R) :=
        congrArg Submonoid.powers (show (TrivSqZeroExt.inlHom R R) r =
          (TrivSqZeroExt.inl r : DualNumber R) from rfl)
  exact hM ▸ dualNumberActualLocalizationMap (Submonoid.powers r) S

end Ladic
