/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianLocalEtale

@[expose] public section
open IsLocalRing Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Lifting points of standard étale algebras recovers the polynomial henselian condition. -/
theorem henselianRing_of_standardEtale_lifting (R : Type u) [CommRing R] (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥)
    (hlift : ∀ P : StandardEtalePair R, Function.Surjective
      (fun f : P.Ring →ₐ[R] R => (Ideal.Quotient.mkₐ R I).comp f)) : HenselianRing R I where
  jac := hI
  is_henselian := by
    intro f hf a₀ hroot hder
    let P : StandardEtalePair R :=
      { f := f, monic_f := hf, g := f.derivative, cond := ⟨1, 0, 1, by simp⟩ }
    have hval (q : R[X]) : aeval (Ideal.Quotient.mk I a₀) q =
        Ideal.Quotient.mk I (q.eval a₀) := Polynomial.eval₂_at_apply _ _
    have hP : P.HasMap (Ideal.Quotient.mk I a₀) :=
      ⟨(hval f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hroot), (hval f.derivative).symm ▸ hder⟩
    obtain ⟨g, hg⟩ := hlift P (P.lift (Ideal.Quotient.mk I a₀) hP)
    refine ⟨g P.X, ?_, ?_⟩
    · have hr := (P.hasMap_X.map g).1
      simpa only [Polynomial.IsRoot, StandardEtalePair.HasMap, aeval_def,
        Algebra.algebraMap_self, eval₂_id] using hr
    · apply Ideal.Quotient.eq.mp
      simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, StandardEtalePair.lift_X] using
        DFunLike.congr_fun hg P.X

/-- The standard-étale point criterion for a henselian pair. -/
theorem henselianRing_iff_standardEtale (R : Type u) [CommRing R] (I : Ideal R) :
    HenselianRing R I ↔ I ≤ Ideal.jacobson ⊥ ∧
      ∀ P : StandardEtalePair R, Function.Bijective
        (fun f : P.Ring →ₐ[R] R => (Ideal.Quotient.mkₐ R I).comp f) := by
  constructor
  · intro h
    haveI := h
    exact ⟨HenselianRing.jac, henselian_standardEtale_comp_bijective R I⟩
  · rintro ⟨hI, h⟩
    exact henselianRing_of_standardEtale_lifting R I hI (fun P => (h P).surjective)

/-- The pointed étale characterization of a henselian local ring (Stacks 04GG). -/
theorem henselianLocalRing_iff_etale_lifting (R : Type u) [CommRing R] [IsLocalRing R] :
    HenselianLocalRing R ↔ ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.Etale R A],
      Function.Bijective (fun f : A →ₐ[R] R =>
        (Ideal.Quotient.mkₐ R (maximalIdeal R)).comp f) := by
  constructor
  · intro h
    haveI := h
    exact fun A _ _ _ => henselianLocal_etale_comp_bijective R A
  · intro h
    have hj : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
      rw [Ideal.jacobson, le_sInf_iff]
      rintro J ⟨_, hJ⟩
      exact (eq_maximalIdeal hJ).ge
    haveI : HenselianRing R (maximalIdeal R) :=
      henselianRing_of_standardEtale_lifting R (maximalIdeal R) hj
        (fun P => (h P.Ring).surjective)
    exact { is_henselian := fun f hf a hroot hder =>
      HenselianRing.is_henselian f hf a hroot (hder.map (Ideal.Quotient.mk (maximalIdeal R))) }

end Ladic
