/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraSpec

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Spectra of ind-étale algebras cover the entire small site. -/
instance indEtaleAlgebraSpec_coverDense (R : Type u) [CommRing R] :
    (indEtaleAlgebraSpec R).IsCoverDense (ProEt.topology (Spec (.of R))) where
  is_cover U := by
    apply (ProEt.topology (Spec (.of R))).superset_covering _
      (indEtaleAffineSieve_covering R U)
    apply (Sieve.generate_le_iff _ _).mpr
    intro V f hV
    obtain ⟨B, hB, hRB, hi, ⟨e⟩⟩ := hV
    letI := hB
    letI := hRB
    exact ⟨⟨Opposite.op (⟨CommAlgCat.of R B, hi⟩ : IndEtaleAlgebra R),
      e.hom, e.inv ≫ f, by simp⟩⟩

/-- The pro-étale topology transported to ind-étale algebras. An
independent fpqc presentation of this topology is a separate assertion. -/
noncomputable def indEtaleAlgebraTopology (R : Type u) [CommRing R] :
    GrothendieckTopology (IndEtaleAlgebra R)ᵒᵖ :=
  (indEtaleAlgebraSpec R).inducedTopology (ProEt.topology (Spec (.of R)))

/-- Comparison with pro-étale sheaves, using the induced topology. -/
noncomputable def indEtaleAlgebraSheafEquiv (R : Type u) [CommRing R] :
    Sheaf (indEtaleAlgebraTopology R) (Type (u + 1)) ≌
      Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)) :=
  Functor.sheafInducedTopologyEquivOfIsCoverDense (indEtaleAlgebraSpec R)
    (ProEt.topology (Spec (.of R))) (Type (u + 1))

/-- A faithfully flat algebra map gives a covering singleton. -/
theorem indEtaleAlgebra_faithfullyFlat_cover (R : Type u) [CommRing R]
    {A B : IndEtaleAlgebra R} (f : A ⟶ B)
    (hf : f.hom.hom.toRingHom.FaithfullyFlat) :
    Sieve.generate (Presieve.singleton f.op) ∈ indEtaleAlgebraTopology R (.op A) := by
  apply (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).mpr
  rw [← Sieve.generate_map_eq_functorPushforward, Presieve.map_singleton]
  haveI : QuasiCompact ((indEtaleAlgebraSpec R).map f.op).left :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom f.hom.hom.toRingHom)))
  haveI : Surjective ((indEtaleAlgebraSpec R).map f.op).left :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.hom.hom.toRingHom)).mpr hf).2
  exact proetale_quasiCompact_surjective_cover _

/-- Every affine Zariski covering family is a cover in the transported
topology, with no finite-index assumption. -/
theorem indEtaleAlgebra_zariski_cover (R : Type u) [CommRing R]
    {A : IndEtaleAlgebra R} {K : Type u} (B : K → IndEtaleAlgebra R)
    (f : ∀ k, A ⟶ B k)
    (hc : Presieve.ofArrows (fun k => Spec (.of (B k).obj))
      (fun k => Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of A.obj))) :
    Sieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op) ∈
      indEtaleAlgebraTopology R (.op A) := by
  apply (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ _).mpr
  rw [Sieve.functorPushforward_ofArrows]
  obtain ⟨hs, ho⟩ := (ofArrows_mem_precoverage_iff _).mp hc
  haveI (k : K) : IsOpenImmersion ((indEtaleAlgebraSpec R).map (f k).op).left := ho k
  exact proetale_etale_family_cover (fun k => (indEtaleAlgebraSpec R).map (f k).op) hs

end Ladic
