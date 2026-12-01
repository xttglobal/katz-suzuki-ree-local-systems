/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianStandardEtale
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The standard étale presentation of an idempotent. -/
noncomputable def idempotentStandardEtalePair (R : Type u) [CommRing R] : StandardEtalePair R :=
  { f := (X * (X - C 1) : R[X])
    monic_f := monic_X.mul (monic_X_sub_C 1)
    g := (X * (X - C 1) : R[X]).derivative
    cond := ⟨1, 0, 1, by simp⟩ }

/-- Every idempotent defines a point of the standard étale idempotent algebra. -/
theorem idempotentStandardEtalePair_hasMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (e : S) (he : IsIdempotentElem e) :
    (idempotentStandardEtalePair R).HasMap e := by
  have hu : IsUnit ((2 : S) * e - 1) := by
    apply IsUnit.of_mul_eq_one ((2 : S) * e - 1)
    calc
      (2 * e - 1) * (2 * e - 1) = 4 * (e * e - e) + 1 := by ring
      _ = 1 := by rw [he.eq, sub_self, mul_zero, zero_add]
  constructor
  · simp [idempotentStandardEtalePair, mul_sub, he.eq]
  · convert hu using 1
    simp [idempotentStandardEtalePair]
    ring

/-- Idempotents lift uniquely across a henselian ideal, without any locality assumption. -/
theorem henselianPair_idempotents_bijective (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] :
    Function.Bijective (fun e : {e : R // IsIdempotentElem e} =>
      (⟨Ideal.Quotient.mk I e.1, e.2.map (Ideal.Quotient.mk I)⟩ :
        {e : R ⧸ I // IsIdempotentElem e})) := by
  let P := idempotentStandardEtalePair R
  constructor
  · intro e f h
    have he := idempotentStandardEtalePair_hasMap R R e.1 e.2
    have hf := idempotentStandardEtalePair_hasMap R R f.1 f.2
    have hl : P.lift e.1 he = P.lift f.1 hf := by
      apply (henselian_standardEtale_comp_bijective R I P).injective
      apply P.hom_ext
      simpa only [AlgHom.comp_apply, StandardEtalePair.lift_X,
        Ideal.Quotient.mkₐ_eq_mk] using congrArg Subtype.val h
    apply Subtype.ext
    simpa only [StandardEtalePair.lift_X] using DFunLike.congr_fun hl P.X
  · intro e
    obtain ⟨a, ha, he⟩ := henselian_standardEtale_hasMap R I P e.1
      (idempotentStandardEtalePair_hasMap R (R ⧸ I) e.1 e.2)
    have hid : IsIdempotentElem a := by
      change a * a = a
      have hr := ha.1
      change aeval a (X * (X - C 1) : R[X]) = 0 at hr
      simpa only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply, mul_sub, mul_one, sub_eq_zero] using hr
    exact ⟨⟨a, hid⟩, Subtype.ext he⟩

/-- Reduction preserves and reflects the Boolean order on idempotents. -/
noncomputable def henselianPairIdempotentsOrderIso (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] :
    {e : R // IsIdempotentElem e} ≃o {e : R ⧸ I // IsIdempotentElem e} where
  toEquiv := Equiv.ofBijective _ (henselianPair_idempotents_bijective R I)
  map_rel_iff' := by
    intro e f
    change Ideal.Quotient.mk I e.1 * Ideal.Quotient.mk I f.1 =
      Ideal.Quotient.mk I e.1 ↔ e.1 * f.1 = e.1
    constructor
    · intro h
      have hh := (henselianPair_idempotents_bijective R I).injective
        (a₁ := ⟨e.1 * f.1, e.2.mul f.2⟩) (a₂ := e)
        (Subtype.ext (by simpa only [map_mul] using h))
      exact congrArg Subtype.val hh
    · intro h
      simpa only [map_mul] using congrArg (Ideal.Quotient.mk I) h

theorem henselianPairIdempotentsOrderIso_apply (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (e : {e : R // IsIdempotentElem e}) :
    (henselianPairIdempotentsOrderIso R I e).1 = Ideal.Quotient.mk I e.1 := rfl

end Ladic
