/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiOuterDiscComparison
import Suzuki.QuadraticGluedIntegral
import Suzuki.QuadraticGluedInfinityPoint
import Suzuki.QuadraticGluedSmooth
import Suzuki.QuadraticGluedProper
import Mathlib.AlgebraicGeometry.Limits

/-! The finite disjoint union of the proper quadratic residue curves, with
the product-spectrum open immersion and its coefficient map. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

abbrev OuterResidueLabel (n : ℕ) := (SuzukiField n)ˣ

abbrev OuterResidueAlgebra (n : ℕ) (z : OuterResidueLabel n) :=
  WittAlgebra (originalSuzukiConstantQuadraticPhase n z)

private abbrev outerResidueRing (n : ℕ) (z : OuterResidueLabel n) :=
  CommRingCat.of (OuterResidueAlgebra n z)

private abbrev outerResidueCurves (n : ℕ) (_ : OuterResidueLabel n) :=
  quadraticGluedCurve (K := GeometricConstants) n

abbrev outerResidueCompactification (n : ℕ) : Scheme :=
  ∐ outerResidueCurves n

private def outerResidueAffineIso (n : ℕ) (z : OuterResidueLabel n) :
    Spec (outerResidueRing n z) ≅ quadraticASCurve (K := GeometricConstants) n :=
  quadraticASCurveIso n (geometricFiniteEmbedding n z ^ (e n - 1))
    (pow_ne_zero _ ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero))

private def outerResidueAffineOpen (n : ℕ) (z : OuterResidueLabel n) :
    Spec (outerResidueRing n z) ⟶ outerResidueCurves n z :=
  (outerResidueAffineIso n z).hom ≫ quadraticGluedAffineInclusion n

private instance outerResidueAffineOpen_isOpenImmersion (n : ℕ) (z : OuterResidueLabel n) :
    IsOpenImmersion (outerResidueAffineOpen n z) := by
  dsimp only [outerResidueAffineOpen]
  infer_instance

private theorem outerResidueAffineOpen_dense (n : ℕ) (z : OuterResidueLabel n) :
    DenseRange (outerResidueAffineOpen n z) := by
  let e := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (outerResidueAffineIso n z))
  exact (quadraticGluedAffineInclusion_denseRange (K := GeometricConstants) n).comp
    e.surjective.denseRange (quadraticGluedAffineInclusion (K := GeometricConstants) n).continuous

private theorem outerResidueAffineOpen_over (n : ℕ) (z : OuterResidueLabel n) :
    outerResidueAffineOpen n z ≫ quadraticGluedCurveStructureMap n =
      Spec.map (CommRingCat.ofHom
        ((algebraMap GeometricConstants[X] (OuterResidueAlgebra n z)).comp Polynomial.C)) := by
  rw [outerResidueAffineOpen, Category.assoc, quadraticGluedAffineInclusion_over]
  exact quadraticASCurveIso_over n (geometricFiniteEmbedding n z ^ (e n - 1))
    (pow_ne_zero _ ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero))

private theorem outerResidueSigmaInclusion_open {ι : Type} (Q : ι → Scheme) (i : ι) :
    IsOpenImmersion (Sigma.ι Q i) := by
  change IsOpenImmersion ((sigmaOpenCover Q).f i)
  infer_instance

private def outerResidueUnionOpen (n : ℕ) :
    (∐ fun z => Spec (outerResidueRing n z)) ⟶ outerResidueCompactification n :=
  Sigma.desc fun z => outerResidueAffineOpen n z ≫ Sigma.ι (outerResidueCurves n) z

private instance outerResidueUnionOpen_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (outerResidueUnionOpen n) := by
  unfold outerResidueUnionOpen
  letI (i : OuterResidueLabel n) : IsOpenImmersion
      (outerResidueAffineOpen n i ≫ Sigma.ι (outerResidueCurves n) i) := by
    letI := outerResidueSigmaInclusion_open (outerResidueCurves n) i
    infer_instance
  apply isOpenImmersion_sigmaDesc
  intro i j hij
  refine Set.disjoint_iff_forall_ne.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  change Sigma.ι (outerResidueCurves n) i (outerResidueAffineOpen n i x) =
    Sigma.ι (outerResidueCurves n) j (outerResidueAffineOpen n j y) at hxy
  exact hij (congrArg Sigma.fst ((sigmaι_eq_iff (outerResidueCurves n) _ _ _ _).mp hxy))

/-- The chosen affine source is the spectrum of the product of the residue
Witt algebras. Each chart is embedded in its own proper curve. -/
def outerResidueOpen (n : ℕ) :
    Spec (.of (∀ z, OuterResidueAlgebra n z)) ⟶ outerResidueCompactification n :=
  (asIso (sigmaSpec (outerResidueRing n))).inv ≫ outerResidueUnionOpen n

instance outerResidueOpen_isOpenImmersion (n : ℕ) :
    IsOpenImmersion (outerResidueOpen n) := by
  dsimp only [outerResidueOpen]
  infer_instance

private theorem outerResidueAffineOpen_range (n : ℕ) (z : OuterResidueLabel n) :
    Set.range (outerResidueAffineOpen n z) =
      Set.range (quadraticGluedAffineInclusion (K := GeometricConstants) n) := by
  let e := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (outerResidueAffineIso n z))
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := e.surjective x
    exact ⟨z, congrArg (quadraticGluedAffineInclusion (K := GeometricConstants) n) hz⟩

/-- There is exactly one point missing on each of the proper residue curves. -/
theorem outerResidueOpen_affine_complement (n : ℕ) :
    (Set.range (outerResidueOpen n))ᶜ = Set.range (fun i : OuterResidueLabel n =>
      Sigma.ι (outerResidueCurves n) i (quadraticGluedInfinityPoint (K := GeometricConstants) n)) := by
  let e := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (sigmaSpec (outerResidueRing n))).symm)
  have he : Set.range (outerResidueOpen n) = Set.range (outerResidueUnionOpen n) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := e.surjective x
      exact ⟨u, congrArg (outerResidueUnionOpen n) hu⟩
  rw [he]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk (outerResidueCurves n)).surjective x
    rw [sigmaMk_mk]
    refine ⟨i, congrArg (Sigma.ι (outerResidueCurves n) i) ?_⟩
    symm
    apply quadraticGluedCurve_eq_infinity_of_not_affine
    rw [← outerResidueAffineOpen_range n i]
    rintro ⟨u, rfl⟩
    apply hx
    refine ⟨Sigma.ι (fun z => Spec (outerResidueRing n z)) i u, ?_⟩
    rw [← Scheme.Hom.comp_apply, outerResidueUnionOpen, Sigma.ι_desc, Scheme.Hom.comp_apply, sigmaMk_mk]
  · rintro ⟨i, rfl⟩ ⟨x, hx⟩
    obtain ⟨⟨j, y⟩, rfl⟩ := (sigmaMk (fun z => Spec (outerResidueRing n z))).surjective x
    rw [sigmaMk_mk] at hx
    have hx' : Sigma.ι (outerResidueCurves n) j (outerResidueAffineOpen n j y) =
        Sigma.ι (outerResidueCurves n) i (quadraticGluedInfinityPoint (K := GeometricConstants) n) := by
      simpa only [← Scheme.Hom.comp_apply, outerResidueUnionOpen, Sigma.ι_desc] using hx
    have hij := (sigmaι_eq_iff (outerResidueCurves n) _ _ _ _).mp hx'
    have hji : j = i := congrArg Sigma.fst hij
    subst j
    have hpoint : outerResidueAffineOpen n i y = quadraticGluedInfinityPoint (K := GeometricConstants) n :=
      eq_of_heq (Sigma.mk.inj_iff.mp hij).2
    apply quadraticGluedInfinityPoint_not_mem_affine (K := GeometricConstants) n
    rw [← outerResidueAffineOpen_range n i]
    exact ⟨y, hpoint⟩

def outerResidueStructureMap (n : ℕ) :
    outerResidueCompactification n ⟶ Spec (.of GeometricConstants) :=
  Sigma.desc fun _ => quadraticGluedCurveStructureMap (K := GeometricConstants) n

theorem outerResidueOpen_over (n : ℕ) :
    outerResidueOpen n ≫ outerResidueStructureMap n =
      Spec.map (CommRingCat.ofHom (RingHom.pi fun i =>
        (algebraMap GeometricConstants[X] (OuterResidueAlgebra n i)).comp Polynomial.C)) := by
  apply (cancel_epi (sigmaSpec (outerResidueRing n))).mp
  have hid : sigmaSpec (outerResidueRing n) ≫ (asIso (sigmaSpec (outerResidueRing n))).inv = 𝟙 _ :=
    (asIso (sigmaSpec (outerResidueRing n))).hom_inv_id
  rw [outerResidueOpen, ← Category.assoc, ← Category.assoc, hid, Category.id_comp]
  apply Sigma.hom_ext
  intro i
  simp only [Category.assoc, outerResidueUnionOpen, outerResidueStructureMap,
    Sigma.ι_desc_assoc, Sigma.ι_desc, outerResidueAffineOpen_over, ι_sigmaSpec_assoc, ← Spec.map_comp]
  rfl

theorem outerResidueOpen_dense (n : ℕ) : DenseRange (outerResidueOpen n) := by
  have h : DenseRange (outerResidueUnionOpen n) := by
    intro x
    obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk (outerResidueCurves n)).surjective x
    rw [sigmaMk_mk]
    have hmem := mem_closure_image (Sigma.ι (outerResidueCurves n) i).continuous.continuousAt
      (outerResidueAffineOpen_dense n i y)
    apply closure_mono _ hmem
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨Sigma.ι (fun z => Spec (outerResidueRing n z)) i u, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    simp only [outerResidueUnionOpen, Sigma.ι_desc, Scheme.Hom.comp_apply]
  let e := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (sigmaSpec (outerResidueRing n))).symm)
  exact h.comp e.surjective.denseRange (outerResidueUnionOpen n).continuous

theorem outerResidueStructureMap_smooth (n : ℕ) (hn : 1 ≤ n) :
    Smooth (outerResidueStructureMap n) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (sigmaOpenCover (outerResidueCurves n))]
  intro i
  change Smooth (Sigma.ι (outerResidueCurves n) i ≫ outerResidueStructureMap n)
  rw [outerResidueStructureMap, Sigma.ι_desc]
  exact quadraticGluedCurveStructureMap_smooth (K := GeometricConstants) n hn

set_option maxHeartbeats 1000000 in
theorem outerResidueStructureMap_proper (n : ℕ) :
    IsProper (outerResidueStructureMap n) := by
  let K := GeometricConstants
  let ι := OuterResidueLabel n
  let p := quadraticGluedCurveStructureMap (K := K) n
  let S : ι → Scheme := fun _ => Spec (.of K)
  let Q := outerResidueCurves n
  let f : (∐ Q) ⟶ (∐ S) := Sigma.desc (fun i => p ≫ Sigma.ι S i)
  have hf : IsProper f := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (sigmaOpenCover S)]
    intro i
    have pb : IsPullback p (Sigma.ι Q i) (Sigma.ι S i) f := by
      letI := outerResidueSigmaInclusion_open Q i
      letI := outerResidueSigmaInclusion_open S i
      apply IsOpenImmersion.isPullback
      · exact Sigma.ι_desc (fun i : ι => p ≫ Sigma.ι S i) i
      · ext x
        change (∃ y, Sigma.ι S i y = f x) ↔ ∃ u, Sigma.ι Q i u = x
        have fc (j : ι) (u : Q j) : f (Sigma.ι Q j u) = Sigma.ι S j (p u) := by
          rw [← Scheme.Hom.comp_apply, show Sigma.ι Q j ≫ f = p ≫ Sigma.ι S j from
            Sigma.ι_desc (fun i : ι => p ≫ Sigma.ι S i) j]
          rfl
        obtain ⟨⟨j, x⟩, rfl⟩ := (sigmaMk Q).surjective x
        rw [sigmaMk_mk, fc]
        constructor
        · rintro ⟨y, hy⟩
          have he := (sigmaι_eq_iff S _ _ _ _).mp hy
          have hij : i = j := congrArg Sigma.fst he
          subst j
          exact ⟨x, rfl⟩
        · rintro ⟨u, hu⟩
          have he := (sigmaι_eq_iff Q _ _ _ _).mp hu
          have hij : i = j := congrArg Sigma.fst he
          subst j
          exact ⟨p x, rfl⟩
    change IsProper (pullback.snd f (Sigma.ι S i))
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) pb.flip.isoPullback.hom,
      pb.flip.isoPullback_hom_snd]
    exact quadraticGluedCurveStructureMap_isProper (K := K) n
  let g := sigmaSpec (fun _ : ι => CommRingCat.of K)
  let scale := Spec.map (CommRingCat.ofHom (algebraMap K (ι → K)))
  have hfinite : IsFinite scale := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (ι → K))))
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have he : f ≫ g ≫ scale = outerResidueStructureMap n := by
    apply Sigma.hom_ext
    intro i
    have hscale : Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => K) i)) ≫ scale =
        𝟙 (Spec (.of K)) := by
      rw [← Spec.map_comp]
      exact Spec.map_id _
    have hι : Sigma.ι S i ≫ g =
        Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => K) i)) :=
      ι_sigmaSpec _ _
    calc
      _ = p ≫ (Sigma.ι S i ≫ g) ≫ scale := by
        simp only [f, Category.assoc, Sigma.ι_desc_assoc]
      _ = p := by rw [hι, hscale, Category.comp_id]
      _ = _ := by rw [outerResidueStructureMap, Sigma.ι_desc]
  rw [← he]
  letI : IsProper f := hf
  letI : IsFinite scale := hfinite
  infer_instance

end Suzuki
