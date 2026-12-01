/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleSplitCover
public import Ladic.IndEtaleCoverRefinement
public import Ladic.IndEtaleProductSections
public import Mathlib.CategoryTheory.Sites.EpiMono

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Local lifts on a finite family glue on its product spectrum. No
compatibility between the lifts on the original cover is required. -/
theorem indEtaleProductSheaf_lift (R : Type u) [CommRing R]
    {K : Type u} [Finite K] {A : IndEtaleAlgebra R}
    (B : K → IndEtaleAlgebra R) (a : ∀ k, A ⟶ B k)
    {F G : Sheaf (ProEt.topology (Spec (.of R))) (Type v)} (φ : F ⟶ G)
    (s : G.obj.obj (op ((indEtaleAlgebraSpec R).obj (.op A))))
    (t : ∀ k, F.obj.obj (op ((indEtaleAlgebraSpec R).obj (.op (B k)))))
    (ht : ∀ k, φ.hom.app _ (t k) =
      G.obj.map ((indEtaleAlgebraSpec R).map (a k).op).op s) :
    ∃ z : F.obj.obj (op ((indEtaleAlgebraSpec R).obj (.op (indEtaleAlgebraPi R B)))),
      φ.hom.app _ z =
        G.obj.map ((indEtaleAlgebraSpec R).map (indEtaleAlgebraPiMap R a).op).op s := by
  obtain ⟨z, hz, _⟩ := indEtaleProductSheaf_glue R B F t
  refine ⟨z, ?_⟩
  let q := (indEtaleAlgebraSpec R).map (indEtaleAlgebraPiMap R a).op
  let p (k : K) := (indEtaleAlgebraSpec R).map (indEtaleAlgebraPiProj R B k).op
  have hp (k : K) : p k ≫ q = (indEtaleAlgebraSpec R).map (a k).op := by
    rw [← Functor.map_comp]
    rfl
  obtain ⟨w, hw, huw⟩ := indEtaleProductSheaf_glue R B G
    (fun k => G.obj.map ((indEtaleAlgebraSpec R).map (a k).op).op s)
  apply (huw _ ?_).trans (huw _ ?_).symm
  · intro k
    change G.obj.map (p k).op (φ.hom.app _ z) = _
    rw [← NatTrans.naturality_apply φ.hom, hz k, ht k]
  · intro k
    change G.obj.map (p k).op (G.obj.map q.op s) = _
    rw [← comp_apply, ← G.obj.map_comp, ← op_comp, hp k]

/-- If every faithfully flat weakly étale algebra over the coordinate ring
splits, a locally surjective sheaf map is surjective on this affine object.
The proof glues local lifts on a finite product before using its section. -/
theorem splitWeaklyEtaleCovers_surjective_sections (R : Type u) [CommRing R]
    (A : IndEtaleAlgebra R) (hA : HasSplitWeaklyEtaleCovers A.obj)
    {F G : Sheaf (ProEt.topology (Spec (.of R))) (Type v)} (φ : F ⟶ G)
    [Sheaf.IsLocallySurjective φ] :
    Function.Surjective (φ.hom.app (op ((indEtaleAlgebraSpec R).obj (.op A)))) := by
  classical
  intro s
  let E := indEtaleAlgebraSpec R
  haveI : IsAffine (E.obj (.op A)).left := inferInstanceAs (IsAffine (Spec (.of A.obj)))
  obtain ⟨K, hK, B, f, hm, hs⟩ :=
    proetale_affine_cover_finite_indEtale_refinement R (E.obj (.op A))
      (Presheaf.imageSieve φ.hom s) (Presheaf.imageSieve_mem _ φ.hom s)
  letI := hK
  let a (k : K) : A ⟶ B k := (E.preimage (f k)).unop
  have ha (k : K) : E.map (a k).op = f k := E.map_preimage (f k)
  have hs' : ∀ x : Spec (.of A.obj), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (a k).hom.hom.toRingHom)) := by
    intro x
    obtain ⟨k, y, hy⟩ := hs x
    refine ⟨k, y, ?_⟩
    change (E.map (a k).op).left y = x
    rw [ha]
    exact hy
  let T := indEtaleAlgebraPi R B
  let q := indEtaleAlgebraPiMap R a
  letI : Algebra A.obj T.obj := q.hom.hom.toRingHom.toAlgebra
  haveI : IsScalarTower R A.obj T.obj :=
    .of_algebraMap_eq (fun r => (q.hom.hom.commutes r).symm)
  haveI : Algebra.WeaklyEtale A.obj T.obj := indEtale_weaklyEtale A.obj T.obj
    (indEtale_of_restrictScalars R A.obj T.obj A.property T.property)
  haveI : Module.FaithfullyFlat A.obj T.obj :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      (indEtaleAlgebraPiMap_faithfullyFlat R a hs')
  obtain ⟨r⟩ := hA T.obj
  let b : T ⟶ A := ObjectProperty.homMk (CommAlgCat.ofHom (r.restrictScalars R))
  have hqb : q ≫ b = 𝟙 A := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    ext x
    exact r.commutes x
  choose t ht using hm
  have ht' (k : K) : φ.hom.app _ (t k) = G.obj.map (E.map (a k).op).op s := by
    rw [ha]
    exact ht k
  obtain ⟨z, hz⟩ := indEtaleProductSheaf_lift R B a φ s t ht'
  refine ⟨F.obj.map (E.map b.op).op z, ?_⟩
  rw [NatTrans.naturality_apply φ.hom, hz]
  rw [← comp_apply, ← G.obj.map_comp, ← op_comp, ← E.map_comp]
  change G.obj.map (E.map (q ≫ b).op).op s = s
  rw [hqb, op_id, E.map_id, op_id, G.obj.map_id]
  rfl

end Ladic
