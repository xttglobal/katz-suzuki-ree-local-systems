/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoverGeneration

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An arbitrary covering family of ind-étale affine objects has a
finite jointly surjective subfamily of its original members. -/
theorem indEtaleAlgebra_cover_finite_subfamily (R : Type u) [CommRing R]
    {K : Type v} {A : IndEtaleAlgebra R} (B : K → IndEtaleAlgebra R)
    (f : ∀ k, A ⟶ B k)
    (hcover : Sieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op) ∈
      indEtaleAlgebraTopology R (.op A)) :
    ∃ (L : Type u) (_ : Finite L) (i : L → K),
      ∀ x : Spec (.of A.obj), ∃ l,
        x ∈ Set.range (Spec.map (CommRingCat.ofHom (f (i l)).hom.hom.toRingHom)) := by
  classical
  obtain ⟨L, hL, C, q, hm, hs⟩ := indEtaleAlgebra_cover_finite_refinement R A _ hcover
  have hf (l : L) : ∃ i : K, ∃ a : Opposite.op (C l) ⟶ Opposite.op (B i),
      (q l).op = a ≫ (f i).op := (Sieve.mem_ofArrows_iff _ _ _).mp (hm l)
  choose i a ha using hf
  refine ⟨L, hL, i, ?_⟩
  intro x
  obtain ⟨l, y, hy⟩ := hs x
  refine ⟨l, Spec.map (CommRingCat.ofHom (a l).unop.hom.hom.toRingHom) y, ?_⟩
  have he := congrArg (indEtaleAlgebraSpec R).map (ha l).symm
  rw [Functor.map_comp] at he
  exact (congrArg (fun m => m.left y) he).trans hy

end Ladic
