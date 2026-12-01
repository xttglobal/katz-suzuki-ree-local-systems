/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianStandardEtale
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Idempotents

@[expose] public section
open Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A surjection carries a Jacobson ideal to a Jacobson ideal. -/
theorem map_le_jacobson_of_surjective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥) : I.map f ≤ Ideal.jacobson ⊥ := by
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_jacobson_of_surjective hf]
  exact hI.trans (Ideal.jacobson_mono bot_le)

/-- Transport of a henselian pair across a ring equivalence. -/
theorem henselianPair_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) [HenselianRing R I] : HenselianRing S (I.map e) := by
  have hj := map_le_jacobson_of_surjective e.toRingHom e.surjective I HenselianRing.jac
  letI : IsLocalHom (Ideal.Quotient.mk (I.map e)) :=
    isLocalHom_of_le_jacobson_bot _ hj
  refine ⟨hj, ?_⟩
  intro p hp b hb hd
  let q := p.map e.symm.toRingHom
  have heval (p : S[X]) (b : S) :
      (p.map e.symm.toRingHom).eval (e.symm b) = e.symm (p.eval b) := by
    rw [eval_map]
    exact Polynomial.eval₂_at_apply e.symm.toRingHom b
  have hmem {b : S} (hb : b ∈ I.map e) : e.symm b ∈ I := by
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective e e.surjective).mp hb
    simpa using ha
  have hroot : q.eval (e.symm b) ∈ I := heval p b ▸ hmem hb
  have hunit : IsUnit (Ideal.Quotient.mk I (q.derivative.eval (e.symm b))) := by
    have hu : IsUnit (p.derivative.eval b) :=
      IsUnit.of_map (Ideal.Quotient.mk (I.map e)) _ hd
    have hv : IsUnit (e.symm (p.derivative.eval b)) := hu.map e.symm
    apply IsUnit.map (Ideal.Quotient.mk I)
    dsimp only [q]
    rw [derivative_map, heval]
    exact hv
  obtain ⟨a, ha, hab⟩ := HenselianRing.is_henselian q (hp.map _) (e.symm b) hroot hunit
  refine ⟨e a, ?_, ?_⟩
  · change p.eval (e a) = 0
    apply e.symm.injective
    simpa only [q, Polynomial.IsRoot, ← heval, e.symm_apply_apply, map_zero] using ha
  · simpa only [map_sub, e.apply_symm_apply] using Ideal.mem_map_of_mem e hab

/-- Henselianity along an ideal passes to either direct factor.
The complementary polynomial is adjusted only in degrees zero and one. -/
theorem henselianPair_fst (R S : Type u) [CommRing R] [CommRing S]
    (I : Ideal (R × S)) [HenselianRing (R × S) I] :
    HenselianRing R (I.map (RingHom.fst R S)) := by
  let f := RingHom.fst R S
  have hj := map_le_jacobson_of_surjective f Prod.fst_surjective I HenselianRing.jac
  letI : IsLocalHom (Ideal.Quotient.mk (I.map f)) := isLocalHom_of_le_jacobson_bot _ hj
  refine ⟨hj, ?_⟩
  intro p hp a ha hd
  nontriviality R
  have hproper : I.map f ≠ ⊤ := by
    intro h
    exact bot_ne_top (Ideal.jacobson_eq_top_iff.mp (top_unique (h ▸ hj)))
  by_cases hn0 : p.natDegree = 0
  · have hone : (1 : R) ∈ I.map f := by
      simpa only [eq_one_of_monic_natDegree_zero hp hn0, eval_one] using ha
    exact False.elim (hproper ((I.map f).eq_top_iff_one.mpr hone))
  by_cases hn1 : p.natDegree = 1
  · have heq := hp.eq_X_add_C hn1
    refine ⟨-p.coeff 0, ?_, ?_⟩
    · change p.eval (-p.coeff 0) = 0
      rw [heq, eval_add, eval_X, eval_C]
      simp
    · have hh : a + p.coeff 0 ∈ I.map f := by
        rw [heq, eval_add, eval_X, eval_C] at ha
        exact ha
      simpa only [neg_add_rev, sub_eq_add_neg] using (I.map f).neg_mem hh
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_degree_eq_and_monic
    (mem_lifts_of_surjective (f := f) Prod.fst_surjective p) hp
  let c : (R × S)[X] := C (0, -(q.coeff 0).2) + C (0, 1 - (q.coeff 1).2) * X
  let t := q + c
  have hc : c.natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · simpa only [pow_one] using natDegree_C_mul_X_pow_le (0, 1 - (q.coeff 1).2) 1
  have htm : t.Monic := hqm.add_of_left (degree_lt_degree (hc.trans_lt (by
    rw [natDegree_eq_of_degree_eq hqd]
    omega)))
  have htf : t.map f = p := by simp [t, c, f, hq]
  have hfst (r : (R × S)[X]) (x : R × S) :
      (r.eval x).1 = (r.map f).eval x.1 := by
    rw [eval_map]
    exact (Polynomial.eval₂_at_apply f x).symm
  have hsnd (r : (R × S)[X]) (x : R × S) :
      (r.eval x).2 = (r.map (RingHom.snd R S)).eval x.2 := by
    rw [eval_map]
    exact (Polynomial.eval₂_at_apply (RingHom.snd R S) x).symm
  have hzero : (t.eval (a, 0)).2 = 0 := by
    rw [hsnd]
    simp [t, c, ← coeff_zero_eq_eval_zero]
  have hroot : t.eval (a, 0) ∈ I := by
    rw [I.ideal_prod_eq, Ideal.mem_prod]
    refine ⟨by simpa only [hfst, htf] using ha, ?_⟩
    rw [hzero]
    exact (I.map (RingHom.snd R S)).zero_mem
  have hder : IsUnit (t.derivative.eval (a, 0)) := by
    rw [Prod.isUnit_iff]
    constructor
    · rw [hfst, ← derivative_map, htf]
      exact IsUnit.of_map (Ideal.Quotient.mk (I.map f)) _ hd
    · have hderzero : (t.derivative.eval (a, 0)).2 = 1 := by
        rw [hsnd]
        simp [t, c, ← coeff_zero_eq_eval_zero, coeff_derivative]
      rw [hderzero]
      exact isUnit_one
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian t htm (a, 0) hroot
    (hder.map (Ideal.Quotient.mk I))
  refine ⟨b.1, ?_, ?_⟩
  · change p.eval b.1 = 0
    rw [← htf, ← hfst, hb]
    rfl
  · exact Ideal.mem_map_of_mem f hba

/-- Restriction of a henselian pair to a clopen factor, expressed as an idempotent quotient. -/
theorem henselianPair_idempotent_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (e : R) (he : IsIdempotentElem e) :
    HenselianRing (R ⧸ Ideal.span {e}) (I.map (Ideal.Quotient.mk (Ideal.span {e}))) := by
  let E := (AlgEquiv.prodQuotientOfIsIdempotentElem R he he.one_sub
    (add_sub_cancel ..) (by rw [mul_sub, mul_one, he.eq, sub_self])).toRingEquiv
  haveI := henselianPair_of_ringEquiv E I
  have h := henselianPair_fst (R ⧸ Ideal.span {e}) (R ⧸ Ideal.span {1 - e}) (I.map E)
  have hh : (RingHom.fst _ _).comp E.toRingHom = Ideal.Quotient.mk (Ideal.span {e}) := rfl
  change HenselianRing _ ((I.map E.toRingHom).map (RingHom.fst _ _)) at h
  rw [Ideal.map_map, hh] at h
  exact h

end Ladic
