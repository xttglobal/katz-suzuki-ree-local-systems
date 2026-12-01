/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossQuotientCurve
public import Ree.RationalDimension
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Topology.NoetherianSpace

@[expose] public noncomputable section

/-! The full Ree quotient morphism is finite. The argument uses the dimension-one
and Noetherian properties of the equation curve, and the proper, surjective
morphism constructed in `GrossQuotientCurve`. Its closed fibers are proper
closed subsets of a Noetherian integral curve, hence finite; its generic
fiber contains only the generic point. Mathlib's finite-fiber criterion gives
local quasi-finiteness, and its proved Zariski main theorem gives finiteness.

The final section removes the finite images of the nonidentity
scheme-theoretic fixed loci and constructs a nonempty open with a finite
surjective cover and no nonidentity element fixing any geometric point. It
does not establish étaleness, the two-point branch locus or the Gm torsor.
The mathematics is standard curve theory.
-/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Set

private theorem curve_point_closed_of_ne_generic {X : Scheme} [IsIntegral X]
    (hd : topologicalKrullDim X ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  letI : PartialOrder X := specializationOrder X
  letI : OrderTop X := { top := genericPoint X, le_top := genericPoint_specializes }
  have hd' : Order.krullDim X ≤ 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
    exact hd
  have hm : IsMin x :=
    Order.krullDim_le_one_iff_forall_isMin.mp hd' x hx
  have he : closure ({x} : Set X) = {x} := by
    apply Subset.antisymm ?_ subset_closure
    intro y hy
    have hxy : y ≤ x := specializes_iff_mem_closure.mpr hy
    exact hm.eq_of_le hxy
  rw [← he]
  exact isClosed_closure

private theorem curve_proper_closed_finite {X : Scheme} [IsIntegral X] [NoetherianSpace X]
    (hd : topologicalKrullDim X ≤ 1) {s : Set X} (hs : IsClosed s) (hne : s ≠ univ) :
    s.Finite := by
  obtain ⟨S, hS, hc, hi, hUnion⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [hUnion]
  apply hS.sUnion
  intro Z hZ
  let z := (hi Z hZ).genericPoint
  have hz : IsGenericPoint z Z := (hi Z hZ).isGenericPoint_genericPoint (hc Z hZ)
  have hZs : Z ⊆ s := by
    rw [hUnion]
    exact subset_sUnion_of_mem hZ
  have hz' : z ≠ genericPoint X := by
    intro he
    apply hne
    apply Subset.antisymm (subset_univ _) ?_
    exact ((genericPoint_spec X).mem_closed_set_iff hs).mp
      (he ▸ hZs hz.mem)
  have hcz : IsClosed ({z} : Set X) := curve_point_closed_of_ne_generic hd z hz'
  have he : Z = {z} := hz.def.symm.trans hcz.closure_eq
  rw [he]
  exact finite_singleton z

private theorem curve_generic_not_closed {Y : Scheme} [IsIntegral Y]
    (hd : 1 ≤ topologicalKrullDim Y) :
    ¬ IsClosed ({genericPoint Y} : Set Y) := by
  intro hc
  have hd' : 1 ≤ Order.krullDim Y := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
    exact hd
  obtain ⟨x, y, hxy⟩ := Order.one_le_krullDim_iff.mp hd'
  have he : (univ : Set Y) = {genericPoint Y} :=
    (genericPoint_closure Y).symm.trans hc.closure_eq
  have hx : x = genericPoint Y := by
    have h : x ∈ (univ : Set Y) := mem_univ x
    rwa [he] at h
  have hy : y = genericPoint Y := by
    have h : y ∈ (univ : Set Y) := mem_univ y
    rwa [he] at h
  exact hxy.ne (hx.trans hy.symm)

private theorem finite_fibers_of_proper_surjective_curve {X Y : Scheme}
    [IsIntegral X] [IsIntegral Y] [NoetherianSpace X]
    (f : X ⟶ Y) [IsProper f] [Surjective f]
    (hdX : topologicalKrullDim X ≤ 1)
    (hdY : topologicalKrullDim Y = 1) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  have hg : f (genericPoint X) = genericPoint Y :=
    Ladic.genericPoint_eq_of_surjective f f.surjective
  by_cases hy : y = genericPoint Y
  · subst y
    apply (finite_singleton (genericPoint X)).subset
    intro x hx
    change f x = genericPoint Y at hx
    by_contra hx'
    have hcx := curve_point_closed_of_ne_generic hdX x hx'
    have hcy := f.isClosedMap ({x} : Set X) hcx
    rw [image_singleton, hx] at hcy
    exact curve_generic_not_closed hdY.ge hcy
  · have hcy := curve_point_closed_of_ne_generic hdY.le y hy
    apply curve_proper_closed_finite hdX (hcy.preimage f.continuous)
    intro he
    have hm : genericPoint X ∈ f ⁻¹' {y} := by rw [he]; trivial
    change f (genericPoint X) = y at hm
    exact hy (hm.symm.trans hg)

instance reeQuotientCurve_source_noetherian (n : ℕ) : IsNoetherian (gluedScheme n) := by
  haveI : CompactSpace (gluedScheme n) :=
    QuasiCompact.compactSpace_of_compactSpace (reeQuotientCurve n)
  exact ⟨⟩

/-- Every fiber of the full Ree quotient curve morphism is finite. -/
theorem reeQuotientCurve_finite_fiber (n : ℕ) (y : gluedBaseScheme n) :
    (reeQuotientCurve n ⁻¹' {y}).Finite :=
  finite_fibers_of_proper_surjective_curve (reeQuotientCurve n)
    (gluedScheme_dimension_le_one n) (gluedBaseScheme_dimension_one n) y

instance reeQuotientCurve_locallyQuasiFinite (n : ℕ) :
    LocallyQuasiFinite (reeQuotientCurve n) :=
  LocallyQuasiFinite.of_finite_preimage_singleton (reeQuotientCurve n)
    (reeQuotientCurve_finite_fiber n)

/-- The full Ree quotient of the proper equation curve is a finite morphism
to the rational base curve. -/
instance reeQuotientCurve_finite (n : ℕ) : IsFinite (reeQuotientCurve n) :=
  IsFinite.of_isProper_of_locallyQuasiFinite (reeQuotientCurve n)

/-- Only the source generic point lies over the target generic point.
This statement concerns underlying points; the scheme-theoretic generic
fiber is identified separately in `GrossGenericFiber`. -/
theorem reeQuotientCurve_eq_generic_of_map_eq_generic (n : ℕ) (x : gluedScheme n)
    (hx : reeQuotientCurve n x = genericPoint (gluedBaseScheme n)) :
    x = genericPoint (gluedScheme n) := by
  by_contra hne
  have hc := curve_point_closed_of_ne_generic (gluedScheme_dimension_le_one n) x hne
  have hi := (reeQuotientCurve n).isClosedMap ({x} : Set (gluedScheme n)) hc
  rw [Set.image_singleton, hx] at hi
  exact curve_generic_not_closed (gluedBaseScheme_dimension_one n).ge hi

/-- Scheme-theoretic fixed locus, which tests the residue action as well as
the underlying topological point. All automorphisms fix the underlying
generic point; replacing this equalizer by a topological equalizer would
therefore give the wrong construction. -/
def reeFixedScheme (n : ℕ) (g : ReeMatrixGroup n) : Scheme :=
  equalizer (matrixCurveAction n g).hom (𝟙 (gluedScheme n))

def reeFixedInclusion (n : ℕ) (g : ReeMatrixGroup n) :
    reeFixedScheme n g ⟶ gluedScheme n :=
  equalizer.ι (matrixCurveAction n g).hom (𝟙 (gluedScheme n))

def reeFixedLocus (n : ℕ) (g : ReeMatrixGroup n) : Set (gluedScheme n) :=
  Set.range (reeFixedInclusion n g)

instance reeFixedInclusion_closedImmersion (n : ℕ) (g : ReeMatrixGroup n) :
    IsClosedImmersion (reeFixedInclusion n g) :=
  inferInstanceAs (IsClosedImmersion
    (equalizer.ι (matrixCurveAction n g).hom (𝟙 (gluedScheme n))))

theorem reeFixedLocus_closed (n : ℕ) (g : ReeMatrixGroup n) :
    IsClosed (reeFixedLocus n g) :=
  (reeFixedInclusion n g).isClosedEmbedding.isClosed_range

theorem reeFixedLocus_ne_univ (n : ℕ) (g : ReeMatrixGroup n) (hg : g ≠ 1) :
    reeFixedLocus n g ≠ univ := by
  intro he
  haveI : Surjective (reeFixedInclusion n g) := ⟨Set.range_eq_univ.mp he⟩
  haveI : IsIso (reeFixedInclusion n g) :=
    isIso_of_isClosedImmersion_of_surjective (reeFixedInclusion n g)
  have ha : (matrixCurveAction n g).hom = 𝟙 (gluedScheme n) := by
    apply (cancel_epi (reeFixedInclusion n g)).mp
    exact equalizer.condition _ _
  have heq : matrixCurveAction n g = 1 := Iso.ext ha
  apply hg
  apply matrixCurveAction_injective n
  exact heq.trans (map_one (matrixCurveAction n)).symm

theorem reeFixedLocus_finite (n : ℕ) (g : ReeMatrixGroup n) (hg : g ≠ 1) :
    (reeFixedLocus n g).Finite :=
  curve_proper_closed_finite (gluedScheme_dimension_le_one n)
    (reeFixedLocus_closed n g) (reeFixedLocus_ne_univ n g hg)

theorem reeFixedLocus_generic_notMem (n : ℕ) (g : ReeMatrixGroup n) (hg : g ≠ 1) :
    genericPoint (gluedScheme n) ∉ reeFixedLocus n g := by
  intro hx
  apply reeFixedLocus_ne_univ n g hg
  exact Subset.antisymm (subset_univ _)
    (((genericPoint_spec _).mem_closed_set_iff (reeFixedLocus_closed n g)).mp hx)

/-- The finite set of quotient points lying below a nonidentity
scheme-theoretic fixed locus. This is not yet identified with the branch locus. -/
def reeFixedImageSet (n : ℕ) : Set (gluedBaseScheme n) :=
  ⋃ g : {g : ReeMatrixGroup n // g ≠ 1},
    reeQuotientCurve n '' reeFixedLocus n g.val

theorem reeFixedImageSet_finite (n : ℕ) : (reeFixedImageSet n).Finite :=
  Set.finite_iUnion fun g => (reeFixedLocus_finite n g.val g.property).image _

theorem reeFixedImageSet_closed (n : ℕ) : IsClosed (reeFixedImageSet n) :=
  isClosed_iUnion_of_finite fun g =>
    (reeQuotientCurve n).isClosedMap _ (reeFixedLocus_closed n g.val)

theorem reeFixedImageSet_generic_notMem (n : ℕ) :
    genericPoint (gluedBaseScheme n) ∉ reeFixedImageSet n := by
  intro h
  obtain ⟨g, x, hx, hfx⟩ := Set.mem_iUnion.mp h
  have hx' : x ≠ genericPoint (gluedScheme n) := by
    intro he
    exact reeFixedLocus_generic_notMem n g.val g.property (he ▸ hx)
  have hc := curve_point_closed_of_ne_generic (gluedScheme_dimension_le_one n) x hx'
  have hf := (reeQuotientCurve n).isClosedMap ({x} : Set (gluedScheme n)) hc
  rw [image_singleton, hfx] at hf
  exact curve_generic_not_closed (gluedBaseScheme_dimension_one n).ge hf

/-- A nonempty open in the full quotient base with all nonidentity
scheme-theoretic fixed loci removed upstairs. -/
def reeFreeBaseOpen (n : ℕ) : (gluedBaseScheme n).Opens :=
  ⟨(reeFixedImageSet n)ᶜ, (reeFixedImageSet_closed n).isOpen_compl⟩

instance reeFreeBaseOpen_nonempty (n : ℕ) : Nonempty (reeFreeBaseOpen n).toScheme :=
  ⟨⟨genericPoint (gluedBaseScheme n), reeFixedImageSet_generic_notMem n⟩⟩

def reeFreeSourceOpen (n : ℕ) : (gluedScheme n).Opens :=
  reeQuotientCurve n ⁻¹ᵁ reeFreeBaseOpen n

def reeFreeCover (n : ℕ) : (reeFreeSourceOpen n).toScheme ⟶ (reeFreeBaseOpen n).toScheme :=
  reeQuotientCurve n ∣_ reeFreeBaseOpen n

instance reeFreeCover_finite (n : ℕ) : IsFinite (reeFreeCover n) :=
  inferInstanceAs (IsFinite (reeQuotientCurve n ∣_ reeFreeBaseOpen n))

instance reeFreeCover_surjective (n : ℕ) : Surjective (reeFreeCover n) := by
  constructor
  intro y
  obtain ⟨x, hx⟩ := (reeQuotientCurve n).surjective y.val
  have hxm : x ∈ reeFreeSourceOpen n := by
    change reeQuotientCurve n x ∈ reeFreeBaseOpen n
    rw [hx]
    exact y.property
  refine ⟨⟨x, hxm⟩, Subtype.ext ?_⟩
  exact (morphismRestrict_base_coe (reeQuotientCurve n) (reeFreeBaseOpen n) ⟨x, hxm⟩).trans hx

/-- On this open cover, no nonidentity group element fixes any nonempty
test-scheme point. In particular the action is free on geometric points.
This is freeness only; an étale torsor conclusion needs more work. -/
theorem reeFreeCover_no_fixed_testPoint (n : ℕ) {T : Scheme} [Nonempty T]
    (p : T ⟶ (reeFreeSourceOpen n).toScheme) (g : ReeMatrixGroup n)
    (hp : (p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n g).hom =
      p ≫ (reeFreeSourceOpen n).ι) : g = 1 := by
  by_contra hg
  let q := p ≫ (reeFreeSourceOpen n).ι
  let z : T ⟶ reeFixedScheme n g := equalizer.lift q (by simpa only [Category.comp_id] using hp)
  let t : T := Classical.choice inferInstance
  have hx : q t ∈ reeFixedLocus n g := by
    refine ⟨z t, ?_⟩
    change reeFixedInclusion n g (z t) = q t
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun f : T ⟶ gluedScheme n => f t) (equalizer.lift_ι q _)
  have hbad : reeQuotientCurve n (q t) ∈ reeFixedImageSet n :=
    Set.mem_iUnion.mpr ⟨⟨g, hg⟩, q t, hx, rfl⟩
  have hgood : reeQuotientCurve n (q t) ∉ reeFixedImageSet n := (p t).property
  exact hgood hbad

end Ree.RationalEquationField
