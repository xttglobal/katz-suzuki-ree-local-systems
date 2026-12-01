/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmTorsorOrbit
public import Ladic.EtaleClassicalCoverFamily

/-! Structural Gm torsor carriers are classical over affine schemes. The
proof refines the torsor's existing local-section sieve and uses orbit
isomorphisms with the structural multiplicative sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] largeProetaleMultiplicativeGroup

/-- Any structural Gm torsor over an affine base has a classical carrier. Its
given local-nonempty sieve is refined to ind-etale affine schemes. -/
theorem proetaleGmTorsor_carrier_classical (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage P.carrier := by
  classical
  let O : IndEtaleAlgebra R := ⟨CommAlgCat.of R R, etale_isIndEtale R R⟩
  let V := (indEtaleAlgebraSpec R).obj (op O)
  haveI : IsAffine V.left := inferInstanceAs (IsAffine (Spec (.of R)))
  obtain ⟨K, hK, B, f, hm, hs⟩ :=
    proetale_affine_cover_finite_indEtale_refinement R V
      (sheafSectionsSieve P.carrier V) (P.locally_nonempty V)
  letI := hK
  have hs' : ∀ x : Spec (.of R), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj))) := by
    intro x
    obtain ⟨k, y, hy⟩ := hs x
    refine ⟨k, y, ?_⟩
    have hw := MorphismProperty.Over.w (f k)
    change (f k).left ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj)) at hw
    have hid : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) :=
      Scheme.Spec.map_id _
    rw [hid] at hw
    have hw' : (f k).left =
        Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj)) :=
      (Category.comp_id (f k).left).symm.trans hw
    exact (congrArg (fun g => g y) hw').symm.trans hy
  apply etaleClassical_of_finite_indEtale_family R B hs' P.carrier
  intro k
  obtain ⟨p⟩ := hm k
  have e : proetaleStructuralUnitsSet (Spec (.of (B k).obj)) ≅
      (indEtaleProetaleRestriction R (B k).obj (B k).property).obj P.carrier :=
    proetaleGmTorsorOrbitIso P ((indEtaleAlgebraSpec R).obj (op (B k))) p
  obtain ⟨S, ⟨s⟩⟩ := proetaleStructuralUnitsSet_classical (B k).obj
  exact ⟨S, ⟨s ≪≫ e⟩⟩

end Ladic
