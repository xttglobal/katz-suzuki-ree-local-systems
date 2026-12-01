/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraPushout
public import Ladic.IndEtaleCoverGeneration
public import Mathlib.CategoryTheory.Sites.Canonical

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Singleton descent is universal because the concrete ind-étale
pushout remains faithfully flat. -/
theorem indEtaleAlgebra_singleton_mem_finestTopology
    (R : Type u) [CommRing R] (P : ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type v)
    (hff : ∀ {A B : IndEtaleAlgebra R} (f : A ⟶ B),
      f.hom.hom.toRingHom.FaithfullyFlat → Presieve.IsSheafFor P (Presieve.singleton f.op))
    {A B : IndEtaleAlgebra R} (f : A ⟶ B) (hf : f.hom.hom.toRingHom.FaithfullyFlat) :
    Sieve.generate (Presieve.singleton f.op) ∈ Sheaf.finestTopologySingle P (.op A) := by
  rintro ⟨C⟩ g
  have he : (Sieve.generate (Presieve.singleton f.op)).pullback g =
      Sieve.generate (Presieve.singleton (indEtaleAlgebraPushoutInr R f g.unop).op) := by
    simpa only [Sieve.ofArrows, Presieve.ofArrows_pUnit, Quiver.Hom.op_unop] using
      (Sieve.ofArrows_eq_pullback_of_isPullback (fun _ : PUnit.{1} => f.op)
        (fun _ => indEtaleAlgebraPushout_isPullback R f g.unop)).symm
  rw [he]
  exact (Presieve.isSheafFor_iff_generate _).mp
    (hff _ (indEtaleAlgebraPushout_faithfullyFlat R f g.unop hf))

/-- Ordinary affine Zariski descent is universal, using the same algebra
pushouts and geometric base change of Zariski covers. -/
theorem indEtaleAlgebra_zariski_mem_finestTopology
    (R : Type u) [CommRing R] (P : ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type v)
    (hz : ∀ {A : IndEtaleAlgebra R} {K : Type u} (B : K → IndEtaleAlgebra R)
      (f : ∀ k, A ⟶ B k),
      Presieve.ofArrows (fun k => Spec (.of (B k).obj))
        (fun k => Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom)) ∈
          zariskiPrecoverage (Spec (.of A.obj)) →
      Presieve.IsSheafFor P (Presieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op)))
    {A : IndEtaleAlgebra R} {K : Type u} (B : K → IndEtaleAlgebra R) (f : ∀ k, A ⟶ B k)
    (hc : Presieve.ofArrows (fun k => Spec (.of (B k).obj))
      (fun k => Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of A.obj))) :
    Sieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op) ∈
      Sheaf.finestTopologySingle P (.op A) := by
  rintro ⟨C⟩ g
  have he := Sieve.ofArrows_eq_pullback_of_isPullback (fun k => (f k).op)
    (fun k => indEtaleAlgebraPushout_isPullback R (f k) g.unop)
  simp only [Quiver.Hom.op_unop] at he
  rw [← he]
  apply (Presieve.isSheafFor_iff_generate _).mp
  apply hz (fun k => indEtaleAlgebraPushout R (f k) g.unop)
    (fun k => indEtaleAlgebraPushoutInr R (f k) g.unop)
  exact Precoverage.mem_coverings_of_isPullback _ hc
    (Spec.map (CommRingCat.ofHom g.unop.hom.hom.toRingHom)) _ _
    (fun k => indEtaleAlgebraPushout_spec_isPullback R (f k) g.unop)

/-- The affine-base case of the BS sheaf criterion on the algebra site:
ordinary singleton and Zariski descent imply full sheafness. -/
theorem indEtaleAlgebra_isSheaf_of_singleton_zariski
    (R : Type u) [CommRing R] (P : ((IndEtaleAlgebra R)ᵒᵖ)ᵒᵖ ⥤ Type v)
    (hff : ∀ {A B : IndEtaleAlgebra R} (f : A ⟶ B),
      f.hom.hom.toRingHom.FaithfullyFlat → Presieve.IsSheafFor P (Presieve.singleton f.op))
    (hz : ∀ {A : IndEtaleAlgebra R} {K : Type u} (B : K → IndEtaleAlgebra R)
      (f : ∀ k, A ⟶ B k),
      Presieve.ofArrows (fun k => Spec (.of (B k).obj))
        (fun k => Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom)) ∈
          zariskiPrecoverage (Spec (.of A.obj)) →
      Presieve.IsSheafFor P (Presieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op))) :
    Presieve.IsSheaf (indEtaleAlgebraTopology R) P := by
  have hle := indEtaleAlgebraTopology_le_of_singleton_zariski R (Sheaf.finestTopologySingle P)
    (indEtaleAlgebra_singleton_mem_finestTopology R P hff)
    (fun B => indEtaleAlgebra_zariski_mem_finestTopology R P hz B
      (indEtaleAlgebraPiProj R B) (indEtaleAlgebraPi_zariskiCover R B))
  intro X S hS
  simpa only [Sieve.pullback_id] using hle X hS X (𝟙 X)

end Ladic
