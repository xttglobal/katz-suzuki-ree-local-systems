/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianNeighborhoodPair
public import Ladic.AbsolutelyFlatSpectrum

@[expose] public section
open Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The usual generalized-inverse criterion makes all ideals pure. -/
theorem pure_ideals_of_generalized_inverses (S : Type u) [CommRing S]
    (h : ∀ a : S, ∃ b : S, a * a * b = a) : ∀ I : Ideal S, I.Pure := by
  intro I
  apply Ideal.Pure.of_inf_eq_mul I
  intro J _
  apply le_antisymm _ Ideal.mul_le_inf
  intro x hx
  obtain ⟨b, hb⟩ := h x
  have hm : x * (x * b) ∈ I * J :=
    Ideal.mul_mem_mul hx.1 (J.mul_mem_right b hx.2)
  simpa only [← mul_assoc, hb] using hm

/-- The neighborhood evaluation lifts all idempotents of its target. -/
theorem etaleNeighborhoodEvaluation_lift_idempotent (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (e : S) (he : IsIdempotentElem e) :
    ∃ d : etaleNeighborhoodColimit R S, IsIdempotentElem d ∧
      (etaleNeighborhoodEvaluation R S).hom d = e := by
  let P := idempotentStandardEtalePair R
  let p := P.lift e (idempotentStandardEtalePair_hasMap R S e he)
  obtain ⟨g, hg⟩ := (etaleNeighborhoodEvaluation_algHom_bijective R S P.Ring).surjective p
  have hx : IsIdempotentElem P.X := by
    change P.X * P.X = P.X
    have hr := P.hasMap_X.1
    change aeval P.X (X * (X - C 1) : R[X]) = 0 at hr
    simpa only [map_mul, map_sub, aeval_X, aeval_C, map_one,
      mul_sub, mul_one, sub_eq_zero] using hr
  refine ⟨g P.X, hx.map g, ?_⟩
  have hh := DFunLike.congr_fun hg P.X
  simpa only [AlgHom.comp_apply, p, StandardEtalePair.lift_X] using hh

/-- Over a target with generalized inverses, the evaluation image also has
generalized inverses. Unit reflection and idempotent lifting suffice. -/
theorem etaleNeighborhoodEvaluation_generalized_inverse (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (hS : ∀ a : S, ∃ b : S, a * a * b = a)
    (x : etaleNeighborhoodColimit R S) :
    ∃ y : etaleNeighborhoodColimit R S,
      (etaleNeighborhoodEvaluation R S).hom (x * x * y) =
        (etaleNeighborhoodEvaluation R S).hom x := by
  let ev := (etaleNeighborhoodEvaluation R S).hom
  let a := ev x
  obtain ⟨b, hb⟩ := hS a
  let e := a * b
  have he : IsIdempotentElem e := by
    change (a * b) * (a * b) = a * b
    calc
      (a * b) * (a * b) = (a * a * b) * b := by ring
      _ = a * b := by rw [hb]
  have hae : a * e = a := by simpa only [e, ← mul_assoc] using hb
  have hu : IsUnit (a + (1 - e)) := by
    apply IsUnit.of_mul_eq_one (b * e + (1 - e))
    calc
      (a + (1 - e)) * (b * e + (1 - e)) =
          (a * b) * e + a - a * e + 1 - 2 * e + e * e + b * e - b * (e * e) := by ring
      _ = 1 := by rw [show a * b = e from rfl, he.eq, hae]; ring
  obtain ⟨d, _, hd⟩ := etaleNeighborhoodEvaluation_lift_idempotent R S e he
  have hd' : ev d = e := hd
  have ht : IsUnit (x + (1 - d)) := by
    apply IsUnit.of_map ev.toRingHom
    change IsUnit (ev (x + (1 - d)))
    simpa only [map_add, map_sub, map_one, hd'] using hu
  let y := (↑ht.unit⁻¹ : etaleNeighborhoodColimit R S)
  have hy : (x + (1 - d)) * y = 1 := ht.mul_val_inv
  have hv : (a + (1 - e)) * ev y = 1 := by
    simpa only [map_mul, map_add, map_sub, map_one, hd'] using congrArg ev hy
  refine ⟨y, ?_⟩
  change ev (x * x * y) = a
  rw [map_mul, map_mul]
  change a * a * ev y = a
  calc
    a * a * ev y = (a * (a + (1 - e))) * ev y := by
      rw [mul_add, mul_sub, mul_one, hae]
      ring
    _ = a := by rw [mul_assoc, hv, mul_one]

/-- The quotient by the evaluation kernel is absolutely flat. -/
theorem etaleNeighborhoodEvaluation_quotient_pure (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (hS : ∀ a : S, ∃ b : S, a * a * b = a) :
    ∀ I : Ideal ((etaleNeighborhoodColimit R S) ⧸
      RingHom.ker (etaleNeighborhoodEvaluation R S).hom.toRingHom), I.Pure := by
  apply pure_ideals_of_generalized_inverses
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := etaleNeighborhoodEvaluation_generalized_inverse R S hS x
  refine ⟨Ideal.Quotient.mk _ y, ?_⟩
  rw [← map_mul, ← map_mul]
  apply Ideal.Quotient.eq.mpr
  change (etaleNeighborhoodEvaluation R S).hom (x * x * y - x) = 0
  rw [map_sub, hy, sub_self]

/-- An absolutely flat target makes the neighborhood colimit w-local;
evaluation need not be surjective onto the target. -/
theorem etaleNeighborhoodColimit_wLocal_of_generalized_inverses (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (hS : ∀ a : S, ∃ b : S, a * a * b = a) :
    IsWLocalRing (etaleNeighborhoodColimit R S) := by
  haveI := etaleNeighborhoodColimit_henselianPair R S
  apply henselianPair_wLocal_of_quotient _
    (RingHom.ker (etaleNeighborhoodEvaluation R S).hom.toRingHom)
  exact isWLocalRing_of_pure_ideals _ (etaleNeighborhoodEvaluation_quotient_pure R S hS)

end Ladic
