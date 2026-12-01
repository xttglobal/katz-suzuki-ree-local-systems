/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleStageFactorization
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section
open CategoryTheory CategoryTheory.Limits Algebra TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Quotient form of lifting étale algebras across surjective base maps. -/
theorem etale_exists_quotient_lift (R : Type u) [CommRing R] (I : Ideal R)
    (B : Type u) [CommRing B] [Algebra (R ⧸ I) B] [Algebra.Etale (R ⧸ I) B] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A), Algebra.Etale R A ∧
      Nonempty ((A ⧸ I.map (algebraMap R A)) ≃ₐ[R ⧸ I] B) := by
  obtain ⟨A, hA, hRA, hE, ⟨e⟩⟩ := etale_exists_lift_of_surjective R (R ⧸ I) B
    Ideal.Quotient.mk_surjective
  letI := hA
  letI := hRA
  exact ⟨A, hA, hRA, hE, ⟨(Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).trans e⟩⟩

/-- Refine an étale neighborhood so that a specified kernel element lies
in the extended base ideal. This is the kernel step of Bhatt–Scholze 2.2.12. -/
theorem etale_quotient_kernel_refinement (R : Type u) [CommRing R] (I : Ideal R)
    (B : Type u) [CommRing B] [Algebra (R ⧸ I) B] [Algebra R B]
    [IsScalarTower R (R ⧸ I) B] (hB : IsIndEtale (R ⧸ I) B)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (f : A →ₐ[R] B) (x : A) (hx : f x = 0) :
    ∃ (E : CommAlgCat.{u} R), Algebra.Etale R E ∧
      ∃ (g : A →ₐ[R] E) (p : E →ₐ[R] B), p.comp g = f ∧
        g x ∈ I.map (algebraMap R E) := by
  let J := I.map (algebraMap R A)
  let C := A ⧸ J
  haveI : Algebra.Etale (R ⧸ I) C :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  have hker : J ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change f (algebraMap R A r) = 0
    rw [f.commutes, IsScalarTower.algebraMap_apply R (R ⧸ I) B]
    change algebraMap (R ⧸ I) B (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  let fbar : C →ₐ[R ⧸ I] B := (Ideal.Quotient.liftₐ J f (fun _ h => hker h)).extendScalarsOfSurjective
    (S := R ⧸ I) Ideal.Quotient.mk_surjective
  obtain ⟨D, hD, g, p, hgp, hgx⟩ := indEtale_factor_killing (R ⧸ I) B hB
    (CommAlgCat.of (R ⧸ I) C) (CommAlgCat.ofHom fbar) (Ideal.Quotient.mk J x) hx
  haveI := hD
  letI : Algebra C D := g.hom.toAlgebra
  haveI : IsScalarTower (R ⧸ I) C D := .of_algebraMap_eq' g.hom.comp_algebraMap.symm
  haveI : Algebra.Etale C D := Algebra.Etale.of_restrictScalars (R ⧸ I) C D
  obtain ⟨E, hE, hAE, hEtale, ⟨e⟩⟩ := etale_exists_quotient_lift A J D
  letI := hE
  letI := hAE
  haveI := hEtale
  letI : Algebra R E := Algebra.compHom E (algebraMap R A)
  haveI : IsScalarTower R A E := .of_algebraMap_eq' rfl
  have he (a : A) : e (Ideal.Quotient.mk (J.map (algebraMap A E)) (algebraMap A E a)) =
      g.hom (Ideal.Quotient.mk J a) := e.commutes (Ideal.Quotient.mk J a)
  have hpoint (a : A) : p.hom (g.hom (Ideal.Quotient.mk J a)) = f a :=
    congrArg (fun t : CommAlgCat.of (R ⧸ I) C ⟶ CommAlgCat.of (R ⧸ I) B =>
      t.hom (Ideal.Quotient.mk J a)) hgp
  let q : E →ₐ[R] B :=
    { toRingHom := p.hom.toRingHom.comp (e.toRingHom.comp (Ideal.Quotient.mk _))
      commutes' r := by
        change p.hom (e (Ideal.Quotient.mk _ (algebraMap R E r))) = algebraMap R B r
        rw [IsScalarTower.algebraMap_apply R A E, he, hpoint, f.commutes] }
  refine ⟨CommAlgCat.of R E, Algebra.Etale.comp R A E,
    IsScalarTower.toAlgHom R A E, q, ?_, ?_⟩
  · ext a
    exact (congrArg p.hom (he a)).trans (hpoint a)
  · have hzero : Ideal.Quotient.mk (J.map (algebraMap A E)) (algebraMap A E x) = 0 := by
      apply e.injective
      rw [he, map_zero]
      exact hgx
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp hzero
    have hid : J.map (algebraMap A E) = I.map (algebraMap R E) := by
      dsimp [J]
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A E]
    exact hid ▸ hm

end Ladic
