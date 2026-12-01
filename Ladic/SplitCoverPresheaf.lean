/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleSplitCover
public import Ladic.IndEtaleCoverGeneration
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem splitCover_finiteFamily_retraction (R : Type u) [CommRing R]
    (A : IndEtaleAlgebra R) (hA : HasSplitWeaklyEtaleCovers A.obj)
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R) (a : ∀ k, A ⟶ B k)
    (hs : ∀ x : Spec (.of A.obj), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (a k).hom.hom.toRingHom))) :
    ∃ b : indEtaleAlgebraPi R B ⟶ A, indEtaleAlgebraPiMap R a ≫ b = 𝟙 A := by
  let T := indEtaleAlgebraPi R B
  let q := indEtaleAlgebraPiMap R a
  letI : Algebra A.obj T.obj := q.hom.hom.toRingHom.toAlgebra
  haveI : IsScalarTower R A.obj T.obj :=
    .of_algebraMap_eq (fun r => (q.hom.hom.commutes r).symm)
  haveI : Algebra.WeaklyEtale A.obj T.obj := indEtale_weaklyEtale A.obj T.obj
    (indEtale_of_restrictScalars R A.obj T.obj A.property T.property)
  haveI : Module.FaithfullyFlat A.obj T.obj :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      (indEtaleAlgebraPiMap_faithfullyFlat R a hs)
  obtain ⟨r⟩ := hA T.obj
  refine ⟨ObjectProperty.homMk (CommAlgCat.ofHom (r.restrictScalars R)), ?_⟩
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  ext x
  exact r.commutes x

/-- The explicit finite-product section condition, including the empty product. -/
def IndEtaleProductSections (R : Type u) [CommRing R]
    (P : ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R),
    Function.Bijective (fun z : P.obj (op (.op (indEtaleAlgebraPi R B))) =>
      fun k => P.map (indEtaleAlgebraPiProj R B k).op.op z)

/-- Local equality can be tested globally on a split-cover affine ring
for every presheaf having the finite-product section property. -/
theorem splitCoverPresheaf_localEquality (R : Type u) [CommRing R]
    (A : IndEtaleAlgebra R) (hA : HasSplitWeaklyEtaleCovers A.obj)
    (P : ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type v) (hP : IndEtaleProductSections R P)
    (x y : P.obj (op (.op A)))
    (h : Presheaf.equalizerSieve (F := P) x y ∈ indEtaleAlgebraTopology R (.op A)) : x = y := by
  obtain ⟨K, hK, B, a, he, hs⟩ := indEtaleAlgebra_cover_finite_refinement R A _ h
  letI := hK
  obtain ⟨b, hb⟩ := splitCover_finiteFamily_retraction R A hA B a hs
  let q := indEtaleAlgebraPiMap R a
  have hb' : q ≫ b = 𝟙 A := hb
  have hxy : P.map q.op.op x = P.map q.op.op y := by
    apply (hP B).injective
    funext k
    change P.map (indEtaleAlgebraPiProj R B k).op.op (P.map q.op.op x) =
      P.map (indEtaleAlgebraPiProj R B k).op.op (P.map q.op.op y)
    simp only [← comp_apply, ← P.map_comp]
    exact he k
  have hh := congrArg (fun z => P.map b.op.op z) hxy
  simpa only [← comp_apply, ← P.map_comp, ← op_comp, hb', op_id, P.map_id,
    id_apply] using hh

/-- A sheaf is separated on the finite product decomposition. -/
theorem indEtaleSheaf_productSections_injective (R : Type u) [CommRing R]
    (Q : Sheaf (indEtaleAlgebraTopology R) (Type v))
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R) :
    Function.Injective (fun z : Q.obj.obj (op (.op (indEtaleAlgebraPi R B))) =>
      fun k => Q.obj.map (indEtaleAlgebraPiProj R B k).op.op z) := by
  intro x y hxy
  have hc := indEtaleAlgebra_zariski_cover R B (indEtaleAlgebraPiProj R B)
    (indEtaleAlgebraPi_zariskiCover R B)
  have hQ := (isSheaf_iff_isSheaf_of_type _ _).mp Q.property
  apply (hQ.isSheafFor _ hc).isSeparatedFor.ext
  rintro Z f ⟨k⟩
  exact congrFun hxy k

/-- Sheafification does not change sections on a split-cover object when
the presheaf has finite-product sections. The statement applies to any
locally bijective map to a sheaf, including the sheafification unit. -/
theorem splitCoverPresheaf_localBijective_bijective (R : Type u) [CommRing R]
    (A : IndEtaleAlgebra R) (hA : HasSplitWeaklyEtaleCovers A.obj)
    (P : ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type v) (hP : IndEtaleProductSections R P)
    (Q : Sheaf (indEtaleAlgebraTopology R) (Type v)) (φ : P ⟶ Q.obj)
    [Presheaf.IsLocallyInjective (indEtaleAlgebraTopology R) φ]
    [Presheaf.IsLocallySurjective (indEtaleAlgebraTopology R) φ] :
    Function.Bijective (φ.app (op (.op A))) := by
  constructor
  · intro x y h
    exact splitCoverPresheaf_localEquality R A hA P hP x y
      (Presheaf.equalizerSieve_mem _ φ x y h)
  · intro s
    obtain ⟨K, hK, B, a, hm, hs⟩ := indEtaleAlgebra_cover_finite_refinement R A
      (Presheaf.imageSieve φ s) (Presheaf.imageSieve_mem _ φ s)
    letI := hK
    obtain ⟨b, hb⟩ := splitCover_finiteFamily_retraction R A hA B a hs
    choose t ht using hm
    obtain ⟨z, hz⟩ := (hP B).surjective t
    have hz' (k : K) : P.map (indEtaleAlgebraPiProj R B k).op.op z = t k := congrFun hz k
    let q := indEtaleAlgebraPiMap R a
    have hb' : q ≫ b = 𝟙 A := hb
    have he : φ.app _ z = Q.obj.map q.op.op s := by
      apply indEtaleSheaf_productSections_injective R Q B
      funext k
      change Q.obj.map (indEtaleAlgebraPiProj R B k).op.op (φ.app _ z) =
        Q.obj.map (indEtaleAlgebraPiProj R B k).op.op (Q.obj.map q.op.op s)
      rw [← NatTrans.naturality_apply φ, hz' k, ht k]
      simp only [← comp_apply, ← Q.obj.map_comp]
      rfl
    refine ⟨P.map b.op.op z, ?_⟩
    rw [NatTrans.naturality_apply φ, he]
    simp only [← comp_apply, ← Q.obj.map_comp, ← op_comp, hb', op_id, Q.obj.map_id]
    rfl

/-- The sheafification unit is bijective on the specified object. -/
theorem splitCoverPresheaf_toSheafify_bijective (R : Type u) [CommRing R]
    (A : IndEtaleAlgebra R) (hA : HasSplitWeaklyEtaleCovers A.obj)
    (P : ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1))
    (hP : IndEtaleProductSections R P) :
    Function.Bijective ((toSheafify (indEtaleAlgebraTopology R) P).app (op (.op A))) :=
  splitCoverPresheaf_localBijective_bijective R A hA P hP
    ((presheafToSheaf (indEtaleAlgebraTopology R) (Type (u + 1))).obj P)
    (toSheafify (indEtaleAlgebraTopology R) P)

end Ladic
