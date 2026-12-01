/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FamilyCechGluing
public import Ladic.EtaleKanZariskiSheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every affine Zariski covering family has a finite covering subfamily;
every finite enlargement of that subfamily remains a covering family. -/
theorem commAlg_zariskiCover_finite_enlargements
    (R : Type u) [CommRing R] (B : CommAlgCat.{u} R)
    {K : Type u} (T : K → CommAlgCat.{u} R) (g : ∀ k, B ⟶ T k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (T k)))
      (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of B))) :
    ∃ s : Finset K, ∀ t : Finset K, s ⊆ t →
      Presieve.ofArrows (fun k : t => Spec (.of (T k)))
        (fun k : t => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
          zariskiPrecoverage (Spec (.of B)) := by
  classical
  obtain ⟨hsurj, hopen⟩ := (ofArrows_mem_precoverage_iff _).mp hcover
  let U (k : K) : Set (Spec (.of B)) :=
    Set.range (Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)).base
  have ho (k : K) : IsOpen (U k) := by
    haveI := hopen k
    exact (Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)).isOpenEmbedding.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho (by
    intro x _
    obtain ⟨k, hk⟩ := hsurj x
    exact Set.mem_iUnion.mpr ⟨k, hk⟩)
  refine ⟨s, fun t ht => (ofArrows_mem_precoverage_iff _).mpr ⟨?_, fun k => hopen k⟩⟩
  intro x
  obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨k, ht hk⟩, hx⟩

/-- The affine extension of a small étale sheaf satisfies arbitrary
affine Zariski covering descent on every ind-étale algebra. -/
noncomputable def etaleKan_indEtale_zariski_isLimit
    (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    (B : CommAlgCat.{u} R) (hB : IsIndEtale R B)
    {K : Type u} (T : K → CommAlgCat.{u} R) (g : ∀ k, B ⟶ T k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (T k)))
      (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of B))) :
    IsLimit (((etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)).mapCone
      (familyCechCone g)) := by
  classical
  apply Classical.choice
  obtain ⟨s, hs⟩ := commAlg_zariskiCover_finite_enlargements R B T g hcover
  exact ⟨familyCechCone_isLimit_of_finite_enlargements _ g s (fun t ht =>
    ⟨etaleKan_indEtale_finite_zariski_isLimit R S B hB
      (fun k : t => T k) (fun k : t => g k) (hs t ht)⟩)⟩

/-- The ordinary presieve sheaf condition for every affine Zariski
cover of an ind-étale algebra, without a finite-index assumption. -/
theorem etaleKan_indEtale_zariski_isSheafFor
    (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    (B : CommAlgCat.{u} R) (hB : IsIndEtale R B)
    {K : Type u} (T : K → CommAlgCat.{u} R) (g : ∀ k, B ⟶ T k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (T k)))
      (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of B))) :
    Presieve.IsSheafFor (unopUnop (CommAlgCat R) ⋙
      (etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S))
      (Presieve.ofArrows (fun k => Opposite.op (T k)) (fun k => (g k).op)) :=
  familyCechCone_isSheafFor _ g (etaleKan_indEtale_zariski_isLimit R S B hB T g hcover)

end Ladic
