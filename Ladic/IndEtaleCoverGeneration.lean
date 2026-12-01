/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoverRefinement

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every covering sieve for the induced algebra topology contains a
finite jointly surjective family of algebra arrows. -/
theorem indEtaleAlgebra_cover_finite_refinement (R : Type u) [CommRing R]
    (A : IndEtaleAlgebra R) (S : Sieve (Opposite.op A))
    (hS : S ∈ indEtaleAlgebraTopology R (.op A)) :
    ∃ (K : Type u) (_ : Finite K) (B : K → IndEtaleAlgebra R) (f : ∀ k, A ⟶ B k),
      (∀ k, S (f k).op) ∧ ∀ x : Spec (.of A.obj), ∃ k,
        x ∈ Set.range (Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom)) := by
  classical
  let F := indEtaleAlgebraSpec R
  haveI : IsAffine (F.obj (.op A)).left := inferInstanceAs (IsAffine (Spec (.of A.obj)))
  have ht := (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).mp hS
  obtain ⟨K, hK, B, f, hm, hs⟩ :=
    proetale_affine_cover_finite_indEtale_refinement R (F.obj (.op A))
      (S.functorPushforward F) ht
  let q (k : K) : A ⟶ B k := (F.preimage (f k)).unop
  have hq (k : K) : F.map (q k).op = f k := F.map_preimage (f k)
  refine ⟨K, hK, B, q, ?_, ?_⟩
  · intro k
    rw [← Sieve.functorPullback_functorPushforward_eq (F := F) (S := S)]
    change S.functorPushforward F (F.map (q k).op)
    rw [hq]
    exact hm k
  · intro x
    obtain ⟨k, y, hy⟩ := hs x
    refine ⟨k, y, ?_⟩
    change (F.map (q k).op).left y = x
    rw [hq]
    exact hy

/-- Faithfully flat singleton covers and finite Zariski product
decompositions generate the induced pro-étale topology. -/
theorem indEtaleAlgebraTopology_le_of_singleton_zariski
    (R : Type u) [CommRing R] (J : GrothendieckTopology (IndEtaleAlgebra R)ᵒᵖ)
    (hff : ∀ {A B : IndEtaleAlgebra R} (q : A ⟶ B),
      q.hom.hom.toRingHom.FaithfullyFlat →
        Sieve.generate (Presieve.singleton q.op) ∈ J (.op A))
    (hz : ∀ {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R),
      Sieve.ofArrows (fun k => Opposite.op (B k))
        (fun k => (indEtaleAlgebraPiProj R B k).op) ∈ J (.op (indEtaleAlgebraPi R B))) :
    indEtaleAlgebraTopology R ≤ J := by
  intro X S hS
  obtain ⟨K, hK, B, f, hm, hs⟩ :=
    indEtaleAlgebra_cover_finite_refinement R X.unop S hS
  letI := hK
  apply J.superset_covering _
    (indEtale_finiteFamily_mem_of_singleton_zariski R J hff hz B f hs)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro Y g ⟨k⟩
  exact hm k

/-- Concrete fpqc criterion for covering sieves on ind-étale algebras. -/
theorem indEtaleAlgebraTopology_mem_iff_finite_family
    (R : Type u) [CommRing R] (A : IndEtaleAlgebra R) (S : Sieve (Opposite.op A)) :
    S ∈ indEtaleAlgebraTopology R (.op A) ↔
      ∃ (K : Type u) (_ : Finite K) (B : K → IndEtaleAlgebra R) (f : ∀ k, A ⟶ B k),
        (∀ k, S (f k).op) ∧ ∀ x : Spec (.of A.obj), ∃ k,
          x ∈ Set.range (Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom)) := by
  refine ⟨indEtaleAlgebra_cover_finite_refinement R A S, ?_⟩
  rintro ⟨K, hK, B, f, hm, hs⟩
  letI := hK
  apply (indEtaleAlgebraTopology R).superset_covering _
    (indEtale_finiteFamily_mem_of_singleton_zariski R (indEtaleAlgebraTopology R)
      (indEtaleAlgebra_faithfullyFlat_cover R)
      (fun B => indEtaleAlgebra_zariski_cover R B (indEtaleAlgebraPiProj R B)
        (indEtaleAlgebraPi_zariskiCover R B)) B f hs)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro Y g ⟨k⟩
  exact hm k

end Ladic
