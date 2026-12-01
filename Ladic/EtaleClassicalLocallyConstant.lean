/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleLocallyConstant
public import Ladic.EtaleConstantSets
public import Ladic.EtaleClassicalCoverFamily

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every locally constant set-valued sheaf on the pro-étale site of
an affine scheme is classical, even with non-affine trivializing covers. -/
theorem etaleClassical_of_proetaleLocallyConstant (R : Type u) [CommRing R]
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (h : IsProetaleLocallyConstant T) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T := by
  classical
  obtain ⟨I, U, hc, hU⟩ := h
  let O : IndEtaleAlgebra R := ⟨CommAlgCat.of R R, etale_isIndEtale R R⟩
  let V := (indEtaleAlgebraSpec R).obj (.op O)
  haveI : IsAffine V.left := inferInstanceAs (IsAffine (Spec (.of R)))
  obtain ⟨K, hK, B, f, hm, hs⟩ :=
    proetale_affine_cover_finite_indEtale_refinement R V (Sieve.ofObjects U V) (hc V)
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
  apply etaleClassical_of_finite_indEtale_family R B hs' T
  intro k
  obtain ⟨i, ⟨g⟩⟩ := hm k
  exact etaleClassical_of_isConstant _ _
    (proetaleSetRestriction_isConstant_of_over T g (hU i))

end Ladic
