/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleSplitCoverBasis

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A covering singleton can be followed by a covering sieve. -/
theorem sieve_covering_of_singleton_pullback
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {X Y : C} (f : Y ⟶ X) (S : Sieve X)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J X)
    (hS : S.pullback f ∈ J Y) : S ∈ J X := by
  apply J.transitive hf S
  rintro Z g ⟨W, k, l, hl, rfl⟩
  cases hl
  exact J.arrow_stable f S hS k

/-- To test an affine sheaf map, it suffices to cover each split object
by objects on which its component is bijective. The construction first
takes the proved split refinement, then the supplied local cover. -/
theorem indEtaleSheaf_isIso_of_bijective_cover_splitObjects
    (R : Type u) [CommRing R]
    {F G : Sheaf (indEtaleAlgebraTopology R) (Type v)} (φ : F ⟶ G)
    (h : ∀ A : IndEtaleAlgebra R, HasSplitWeaklyEtaleCovers A.obj →
      ∃ (κ : Type u) (_ : Finite κ) (B : κ → IndEtaleAlgebra R)
        (f : ∀ k, A ⟶ B k),
        Sieve.ofArrows (fun k => op (B k)) (fun k => (f k).op) ∈
          indEtaleAlgebraTopology R (op A) ∧
        ∀ k, Function.Bijective (φ.hom.app (op (op (B k))))) : IsIso φ := by
  have hc (A : IndEtaleAlgebra R) :
      ∃ (κ : Type u) (_ : Finite κ) (B : κ → IndEtaleAlgebra R)
        (f : ∀ k, A ⟶ B k),
        Sieve.ofArrows (fun k => op (B k)) (fun k => (f k).op) ∈
          indEtaleAlgebraTopology R (op A) ∧
        ∀ k, Function.Bijective (φ.hom.app (op (op (B k)))) := by
    let q := indEtaleSplitCoverMap R A
    obtain ⟨κ, hκ, B, f, hf, hb⟩ := h (indEtaleSplitCover R A)
      (indEtaleSplitCover_splits R A)
    refine ⟨κ, hκ, B, (fun k => q ≫ f k), ?_, hb⟩
    apply sieve_covering_of_singleton_pullback (indEtaleAlgebraTopology R) q.op
      _ (indEtaleSplitCoverMap_cover R A)
    apply (indEtaleAlgebraTopology R).superset_covering ?_ hf
    apply (Sieve.generate_le_iff _ _).mpr
    rintro V g ⟨k⟩
    exact Sieve.ofArrows_mk (fun k => op (B k)) (fun k => (q ≫ f k).op) k
  haveI : Presheaf.IsLocallySurjective (indEtaleAlgebraTopology R) φ.hom :=
    ⟨fun {U} s => by
      obtain ⟨κ, hκ, B, f, hf, hb⟩ := hc U.unop
      apply (indEtaleAlgebraTopology R).superset_covering ?_ hf
      apply (Sieve.generate_le_iff _ _).mpr
      rintro V g ⟨k⟩
      exact (hb k).surjective (G.obj.map (f k).op.op s)⟩
  haveI : Presheaf.IsLocallyInjective (indEtaleAlgebraTopology R) φ.hom :=
    ⟨fun {U} x y hxy => by
      obtain ⟨κ, hκ, B, f, hf, hb⟩ := hc U.unop.unop
      apply (indEtaleAlgebraTopology R).superset_covering ?_ hf
      apply (Sieve.generate_le_iff _ _).mpr
      rintro V g ⟨k⟩
      apply (hb k).injective
      rw [NatTrans.naturality_apply φ.hom, NatTrans.naturality_apply φ.hom, hxy]⟩
  exact (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨inferInstance, inferInstance⟩

end Ladic
