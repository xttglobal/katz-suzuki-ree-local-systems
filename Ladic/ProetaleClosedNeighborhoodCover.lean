/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleClosedNeighborhood

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace Ladic

/-- A finite jointly surjective family of quasi-compact weakly étale maps
is a covering family in the small pro-étale site. -/
theorem proetale_quasiCompact_finite_family_cover {X : Scheme.{u}} {V : X.ProEt}
    {ι : Type v} [Finite ι] {U : ι → X.ProEt} (f : ∀ i, U i ⟶ V)
    [∀ i, WeaklyEtale (f i).left] [∀ i, QuasiCompact (f i).left]
    (hf : ∀ x : V.left, ∃ i, x ∈ Set.range (f i).left) :
    Sieve.ofArrows U f ∈ ProEt.topology X V := by
  let E : V.left.Cover (Scheme.precoverage @WeaklyEtale) :=
    Scheme.Cover.mkOfCovers ι (fun i => (U i).left) (fun i => (f i).left) hf
  haveI : Finite E.I₀ := inferInstanceAs (Finite ι)
  haveI (i : E.I₀) : QuasiCompact (E.f i) := inferInstanceAs (QuasiCompact (f i).left)
  haveI : QuasiCompactCover E.toPreZeroHypercover := by
    exact QuasiCompactCover.of_finite
  have hc : E.presieve₀ ∈ Scheme.qcPrecoverage V.left :=
    Scheme.presieve₀_mem_qcPrecoverage_iff.mpr
      (inferInstanceAs (QuasiCompactCover E.toPreZeroHypercover))
  apply Precoverage.generate_mem_toGrothendieck
  change (Presieve.ofArrows U f).map (ProEt.forget X ⋙ Over.forget X) ∈
    Scheme.proetalePrecoverage V.left
  rw [Presieve.map_ofArrows]
  exact ⟨hc, E.mem₀⟩

variable {A : Type u} [CommRing A] {ι : Type v} (f : ι → A)

/-- The closed neighborhood and the principal opens complementary to `V(f)`. -/
def closedNeighborhoodCoverScheme : Option ι → Scheme.{u}
  | none => closedNeighborhoodScheme (Ideal.span (Set.range f))
  | some i => Spec (CommRingCat.of (Localization.Away (f i)))

def closedNeighborhoodCoverMap : ∀ i, closedNeighborhoodCoverScheme f i ⟶ Spec (CommRingCat.of A)
  | none => closedNeighborhoodInclusion (Ideal.span (Set.range f))
  | some i => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i))))

instance closedNeighborhoodCoverMap_weaklyEtale (i : Option ι) :
    WeaklyEtale (closedNeighborhoodCoverMap f i) := by
  cases i with
  | none => exact closedNeighborhoodInclusion_weaklyEtale _
  | some i =>
    change WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))))
    infer_instance

instance closedNeighborhoodCoverMap_quasiCompact (i : Option ι) :
    QuasiCompact (closedNeighborhoodCoverMap f i) := by
  cases i with
  | none =>
    change QuasiCompact (closedNeighborhoodInclusion (Ideal.span (Set.range f)))
    infer_instance
  | some i =>
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))))
    infer_instance

theorem closedNeighborhoodCoverMap_jointlySurjective (p : Spec (CommRingCat.of A)) :
    ∃ i, p ∈ Set.range (closedNeighborhoodCoverMap f i) := by
  classical
  by_cases hp : ∀ i, f i ∈ p.asIdeal
  · refine ⟨none, ?_⟩
    change p ∈ Set.range (closedNeighborhoodInclusion (Ideal.span (Set.range f)))
    rw [closedNeighborhoodInclusion_range]
    refine ⟨p, le_rfl, Ideal.span_le.mpr ?_⟩
    rintro a ⟨i, rfl⟩
    exact hp i
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    refine ⟨some i, ?_⟩
    change p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (f i))))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f i)) (f i)]
    exact hi

def closedNeighborhoodCoverProetale (i : Option ι) : (Spec (CommRingCat.of A)).ProEt :=
  ProEt.mk (closedNeighborhoodCoverMap f i)

def closedNeighborhoodCoverProetaleMap (i : Option ι) :
    closedNeighborhoodCoverProetale f i ⟶ ProEt.mk (𝟙 (Spec (CommRingCat.of A))) :=
  MorphismProperty.Over.homMk (closedNeighborhoodCoverMap f i)

theorem closedNeighborhoodCoverProetale_cover [Finite ι] :
    Sieve.ofArrows (closedNeighborhoodCoverProetale f) (closedNeighborhoodCoverProetaleMap f) ∈
      ProEt.topology (Spec (CommRingCat.of A)) (ProEt.mk (𝟙 (Spec (CommRingCat.of A)))) := by
  haveI (i : Option ι) : WeaklyEtale (closedNeighborhoodCoverProetaleMap f i).left :=
    closedNeighborhoodCoverMap_weaklyEtale f i
  haveI (i : Option ι) : QuasiCompact (closedNeighborhoodCoverProetaleMap f i).left :=
    closedNeighborhoodCoverMap_quasiCompact f i
  exact proetale_quasiCompact_finite_family_cover (closedNeighborhoodCoverProetaleMap f)
    (closedNeighborhoodCoverMap_jointlySurjective f)

end Ladic
