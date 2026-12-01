/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Ideal

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The factor on which an element becomes one. Idempotence is needed for
the product decomposition, but not for the quotient or its functoriality. -/
abbrev idempotentFactor (S : Type u) [CommRing S] (e : S) :=
  S ⧸ Ideal.span {1 - e}

theorem idempotentFactor_mk_self (S : Type u) [CommRing S] (e : S) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {1 - e}) (1 - e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact (sub_eq_zero.mp (by simpa only [map_sub, map_one] using h)).symm

/-- An algebra map induces the corresponding map between factors. -/
def idempotentFactorMap (R B S : Type u) [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S] (f : B →ₐ[R] S) (d : B) :
    idempotentFactor B d →ₐ[R] idempotentFactor S (f d) :=
  Ideal.quotientMapₐ (Ideal.span {1 - f d}) f (by
    apply Ideal.span_le.mpr
    intro x hx
    have hx' : x = 1 - d := Set.mem_singleton_iff.mp hx
    subst x
    change f (1 - d) ∈ Ideal.span {1 - f d}
    rw [map_sub, map_one]
    exact Ideal.subset_span (Set.mem_singleton _))

theorem idempotentFactorMap_mk (R B S : Type u)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    (f : B →ₐ[R] S) (d x : B) :
    idempotentFactorMap R B S f d (Ideal.Quotient.mk (Ideal.span {1 - d}) x) =
      Ideal.Quotient.mk (Ideal.span {1 - f d}) (f x) := rfl

/-- Split an idempotent and its complement in the order used by factor maps. -/
noncomputable def idempotentFactorProductEquiv (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (e : S) (he : IsIdempotentElem e) :
    S ≃ₐ[R] idempotentFactor S e × (S ⧸ Ideal.span {e}) :=
  AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
    (by ring) he.one_sub_mul_self

theorem idempotentFactorProductEquiv_self (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (e : S) (he : IsIdempotentElem e) :
    idempotentFactorProductEquiv R S e he e = (1, 0) := by
  change (Ideal.Quotient.mk (Ideal.span {1 - e}) e,
    Ideal.Quotient.mk (Ideal.span {e}) e) = (1, 0)
  apply Prod.ext
  · exact idempotentFactor_mk_self S e
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- A map from a product that sends the first projector to one factors
through the first component. No local-ring hypothesis is needed. -/
def algHom_prod_fst_of_projector (R A B C : Type u)
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    (f : (A × B) →ₐ[R] C) (hf : f (1, 0) = 1) : A →ₐ[R] C where
  toFun a := f (a, 0)
  map_one' := hf
  map_zero' := map_zero f
  map_add' a b := by simpa only [Prod.mk_add_mk, add_zero] using map_add f (a, 0) (b, 0)
  map_mul' a b := by simpa only [Prod.mk_mul_mk, mul_zero] using map_mul f (a, 0) (b, 0)
  commutes' r := by
    calc
      f (algebraMap R A r, 0) = f (algebraMap R (A × B) r * (1, 0)) := by
        congr 1
        ext <;> simp
      _ = algebraMap R C r := by rw [map_mul, f.commutes, hf, mul_one]

/-- A Jacobson kernel remains Jacobson on corresponding idempotent factors.
The source map need not be surjective. -/
theorem idempotentFactorMap_kernel_le_jacobson (R B S : Type u)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    (f : B →ₐ[R] S) (hf : RingHom.ker f.toRingHom ≤ Ideal.jacobson ⊥)
    (d : B) (hd : IsIdempotentElem d) :
    RingHom.ker (idempotentFactorMap R B S f d).toRingHom ≤ Ideal.jacobson ⊥ := by
  intro z hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (Ideal.span {1 - f d}) (f x) = 0 at hz
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hdx : d * x ∈ RingHom.ker f.toRingHom := by
    change f (d * x) = 0
    rw [map_mul, hc, ← mul_assoc, (hd.map f).mul_one_sub_self, zero_mul]
  let q := Ideal.Quotient.mk (Ideal.span {1 - d})
  have hq : q (d * x) = q x := by
    rw [map_mul, idempotentFactor_mk_self B d, one_mul]
  rw [← hq]
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  simpa only [map_add, map_mul, map_one] using
    ((Ideal.mem_jacobson_bot.mp (hf hdx)) b).map q

end Ladic
