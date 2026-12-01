/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualRationalBaseAutomorphisms

/-! Chart and point formulas for translations of the original proper
rational base, used to normalize its two branch points. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem affineFractionGenericHom_ext {R : CommRingCat} [IsDomain R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {Y : Scheme} [Y.IsSeparated] (f g : Spec R ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g) : f = g := by
  let e := IsFractionRing.ringEquivOfRingEquiv
    (K := (Spec R).functionField) (L := K) (RingEquiv.refl R)
  have he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (Spec R).fromSpecStalk (genericPoint (Spec R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Spec.fromSpecStalk_eq', ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R) r
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom).mp
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      ((Spec R).fromSpecStalk (genericPoint (Spec R)) ≫ f) =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      ((Spec R).fromSpecStalk (genericPoint (Spec R)) ≫ g)
  rw [← Category.assoc, he, ← Category.assoc, he]
  exact h

private theorem baseTranslation_generic_embedding (n : ℕ) (c : LaurentTower.Constants n) :
    Spec.map (CommRingCat.ofHom (baseCoordinateTranslation n c).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) =
      Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.algEquivAevalXAddC c).toRingHom) := by
  let a : CommRingCat.of (PolynomialBase n) ⟶ CommRingCat.of (Base n) :=
    CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n))
  let s : CommRingCat.of (Base n) ⟶ CommRingCat.of (Base n) :=
    CommRingCat.ofHom (baseCoordinateTranslation n c).toRingHom
  let τ : CommRingCat.of (PolynomialBase n) ⟶ CommRingCat.of (PolynomialBase n) :=
    CommRingCat.ofHom (Polynomial.algEquivAevalXAddC c).toRingHom
  have h : a ≫ s = τ ≫ a := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact baseCoordinateTranslation_polynomial n c p
  change Spec.map s ≫ Spec.map a = Spec.map a ≫ Spec.map τ
  exact (Spec.map_comp a s).symm.trans
    ((congrArg (fun f => Spec.map f) h).trans (Spec.map_comp τ a))

theorem baseTranslationAutomorphism_affine (n : ℕ) (c : LaurentTower.Constants n) :
    affineBaseToGlued n ≫ (baseTranslationAutomorphism n c).hom =
      Spec.map (CommRingCat.ofHom (Polynomial.algEquivAevalXAddC c).toRingHom) ≫
        affineBaseToGlued n := by
  apply affineFractionGenericHom_ext (K := Base n)
  rw [← Category.assoc, ← baseGenericPoint_chart]
  change baseGenericPoint n ≫ (baseRationalAutomorphism n (baseCoordinateTranslation n c)).hom = _
  rw [baseRationalAutomorphism_generic]
  change Spec.map (CommRingCat.ofHom (baseCoordinateTranslation n c).toRingHom) ≫
      baseGenericPoint n = _
  rw [baseGenericPoint_chart, ← Category.assoc,
    baseTranslation_generic_embedding, Category.assoc]

theorem polynomialTranslation_point (n : ℕ) (c d : LaurentTower.Constants n) :
    Spec.map (CommRingCat.ofHom (Polynomial.algEquivAevalXAddC d).toRingHom)
        ⟨Ladic.polynomialPointIdeal c, inferInstance⟩ =
      ⟨Ladic.polynomialPointIdeal (c + d), inferInstance⟩ := by
  apply PrimeSpectrum.ext
  ext p
  change Polynomial.algEquivAevalXAddC d p ∈ Ladic.polynomialPointIdeal c ↔
    p ∈ Ladic.polynomialPointIdeal (c + d)
  rw [Ladic.polynomialPointIdeal, ← Polynomial.ker_evalRingHom,
    Ladic.polynomialPointIdeal, ← Polynomial.ker_evalRingHom]
  simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom,
    Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

theorem baseTranslationAutomorphism_finitePoint (n : ℕ) (c d : LaurentTower.Constants n) :
    (baseTranslationAutomorphism n d).hom (baseFinitePoint n c) = baseFinitePoint n (c + d) := by
  have he := congrArg (fun f : affineBase n ⟶ gluedBaseScheme n =>
    f ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) (baseTranslationAutomorphism_affine n d)
  change _ = affineBaseToGlued n
    (Spec.map (CommRingCat.ofHom (Polynomial.algEquivAevalXAddC d).toRingHom)
      ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) at he
  rw [polynomialTranslation_point] at he
  exact he

theorem baseTranslationAutomorphism_infinityPoint (n : ℕ) (d : LaurentTower.Constants n) :
    (baseTranslationAutomorphism n d).hom (baseInfinityPoint n) = baseInfinityPoint n := by
  let E := baseTranslationAutomorphism n d
  have hg := genericPoint_eq_of_isOpenImmersion E.hom
  have hn : E.hom (baseInfinityPoint n) ≠ genericPoint (gluedBaseScheme n) := by
    intro he
    exact baseInfinityPoint_nonGeneric n (E.hom.isOpenEmbedding.injective (he.trans hg.symm))
  obtain (⟨c, hc⟩ | hinf) := baseNonGeneric_actualPoint_cover n _ hn
  · have hp : E.hom (baseFinitePoint n (c - d)) = baseFinitePoint n c := by
      simpa only [sub_add_cancel] using baseTranslationAutomorphism_finitePoint n (c - d) d
    have he : baseFinitePoint n (c - d) = baseInfinityPoint n :=
      E.hom.isOpenEmbedding.injective (hp.trans hc)
    exact False.elim (baseInfinityPoint_not_mem_affine n
      ⟨⟨Ladic.polynomialPointIdeal (c - d), inferInstance⟩, he⟩)
  · exact hinf

end Ree.RationalEquationField
