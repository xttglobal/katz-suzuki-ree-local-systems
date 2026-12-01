/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization

/-! Compact specialization is induced by the unit of the specialization-site
adjunction, followed by compact comparison and extension by zero into the
ambient curve. This file proves its compatibility with forgetting supports
and with changes of model. Realization of the formal and analytic sites and
their comparison with the algebraic coefficients is an explicit input. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open AlgebraicGeometry CategoryTheory Ladic Polynomial

open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Forgetting supports on the algebraic compactification intertwines the
pair action with the proper scheme action. -/
theorem compactToProperHOne_naturality (E : Type) [Field E] [TopologicalSpace E]
    [IsTopologicalRing E] {U P : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j]
    (a : CompactPairAut j) :
    (compactToProperHOne E j).comp (compactHOneAction E a) =
      (forwardGlobalCohomologyTransport (largeCoefficientPushforward E a.proper.hom)
        (largeCoefficientGlobalCohomology E P 1)
        (largeCoefficientSchemeIsoGlobalCohomologyIso E a.proper 1)
        (largeCoefficientUnitForward E a.proper.hom)).hom.comp (compactToProperHOne E j) := by
  exact congrArg ModuleCat.Hom.hom (forwardGlobalCohomologyTransport_naturality
    (largeCoefficientPushforward E a.proper.hom) (largeCoefficientGlobalCohomology E P 1)
    (largeCoefficientSchemeIsoGlobalCohomologyIso E a.proper 1) _ _ _
    (coefficientOpenNativeRestrictedForward_counit E j a.affine a.proper a.square _ _))

/-- Algebra of finite-level specialization, also applicable after coefficient
comparison. S and G index a formal model with a coefficient complex on its
special or generic fibre, respectively. Changes of model are isomorphisms.
O admits open immersions with extension by zero. On special and generic
coefficient pairs the comparison RΓc(RΨ -) ≅ RΓc(-) is natural.
Mieda, *Geometric approach to the explicit local Langlands correspondence*,
§2, before Thm 2.1, and *Variants of formal nearby cycles*, Cor 4.29:
quasicompact, flat, topologically finite type, pseudo-compactifiable formal
models over the valuation ring of a complete algebraically closed field,
torsion of order invertible in the residue field. The degree-one rational
version requires passage to the inverse system and inversion of ℓ.
These operations are parameters here, not formalizations of the analytic sites. -/
structure SpecializationOperations (E : Type) [Field E] where
  S : Type 3
  G : Type 3
  O : Type 3
  [specialCategory : Category.{2} S]
  [genericCategory : Category.{2} G]
  [openCategory : Category.{2} O]
  inverseImage : S ⥤ G
  nearbyCycles : G ⥤ S
  adj : inverseImage ⊣ nearbyCycles
  compact : S ⥤ ModuleCat.{1} E
  ordinary : S ⥤ ModuleCat.{1} E
  forgetSupports : compact ⟶ ordinary
  viewGeneric : G ⥤ O
  compactOpen : O ⥤ ModuleCat.{1} E
  compactComparison : nearbyCycles ⋙ compact ≅ viewGeneric ⋙ compactOpen

attribute [instance] SpecializationOperations.specialCategory
  SpecializationOperations.genericCategory SpecializationOperations.openCategory

namespace SpecializationOperations
variable {E : Type} [Field E] (F : SpecializationOperations E)

/-- RΓc applied to the adjunction unit, followed by the nearby-cycle comparison. -/
def localMap (K : F.S) :
    F.compact.obj K ⟶ F.compactOpen.obj (F.viewGeneric.obj (F.inverseImage.obj K)) :=
  F.compact.map (F.adj.unit.app K) ≫ F.compactComparison.hom.app (F.inverseImage.obj K)

/-- This equation is deduced for every morphism of coefficient pairs.
In particular a model change can act trivially on the special fibre while
acting nontrivially on the generic fibre. -/
theorem localMap_naturality {K K' : F.S} (f : K ⟶ K') :
    F.compact.map f ≫ F.localMap K' =
      F.localMap K ≫ F.compactOpen.map (F.viewGeneric.map (F.inverseImage.map f)) := by
  have unit := F.adj.unit.naturality f
  change f ≫ F.adj.unit.app K' = F.adj.unit.app K ≫ F.nearbyCycles.map (F.inverseImage.map f) at unit
  have compare := F.compactComparison.hom.naturality (F.inverseImage.map f)
  change F.compact.map (F.nearbyCycles.map (F.inverseImage.map f)) ≫ _ =
    _ ≫ F.compactOpen.map (F.viewGeneric.map (F.inverseImage.map f)) at compare
  unfold localMap
  rw [← Category.assoc, ← F.compact.map_comp, unit, F.compact.map_comp, Category.assoc, compare, Category.assoc]

end SpecializationOperations

abbrev OrdinaryHOne (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    (X : Scheme.{0}) :=
  (largeCoefficientGlobalCohomology E X 1).obj (SheafOfModules.unit (largeCoefficientRing X E))

/-- Cohomology and the open-immersion adjunction at an individual immersion.
Here compact supports on the open are computed by extension by zero on the
ambient space. The inverse of the unit identifies j* j! with the identity. -/
structure OpenLocalization (E : Type) [Field E] where
  U : Type 3
  Z : Type 3
  [categoryU : Category.{2} U]
  [categoryZ : Category.{2} Z]
  extend : U ⥤ Z
  restrict : Z ⥤ U
  adj : extend ⊣ restrict
  coeff : Z
  [unitIso : IsIso (adj.unit.app (restrict.obj coeff))]
  compact : Z ⥤ ModuleCat.{1} E
  ordinary : Z ⥤ ModuleCat.{1} E
  ordinaryOpen : U ⥤ ModuleCat.{1} E
  forgetSupports : compact ⟶ ordinary
  pullback : ordinary ⟶ restrict ⋙ ordinaryOpen

attribute [instance] OpenLocalization.categoryU OpenLocalization.categoryZ OpenLocalization.unitIso

namespace OpenLocalization
variable {E : Type} [Field E] (J : OpenLocalization E)

def extensionMap : J.compact.obj (J.extend.obj (J.restrict.obj J.coeff)) ⟶ J.compact.obj J.coeff := J.compact.map (J.adj.counit.app J.coeff)
def restrictionMap : J.compact.obj J.coeff ⟶ J.ordinaryOpen.obj (J.restrict.obj J.coeff) := J.forgetSupports.app J.coeff ≫ J.pullback.app J.coeff

def forgetOpen := J.forgetSupports.app (J.extend.obj (J.restrict.obj J.coeff)) ≫
  J.pullback.app (J.extend.obj (J.restrict.obj J.coeff)) ≫
  J.ordinaryOpen.map (inv (J.adj.unit.app (J.restrict.obj J.coeff)))

/-- Restriction after extension by zero and forgetting supports. This proves
the open-excision identity using naturality and the adjunction triangle. -/
theorem excision : J.extensionMap ≫ J.restrictionMap = J.forgetOpen := by
  let c : J.extend.obj (J.restrict.obj J.coeff) ⟶ J.coeff := J.adj.counit.app J.coeff
  have recover : J.restrict.map c = inv (J.adj.unit.app (J.restrict.obj J.coeff)) := by
    apply (cancel_epi (J.adj.unit.app (J.restrict.obj J.coeff))).mp
    exact (J.adj.right_triangle_components J.coeff).trans (IsIso.hom_inv_id _).symm
  have h := J.pullback.naturality c
  change J.ordinary.map c ≫ _ = _ ≫ J.ordinaryOpen.map (J.restrict.map c) at h
  change J.compact.map c ≫ J.forgetSupports.app J.coeff ≫ _ = _
  rw [← Category.assoc, J.forgetSupports.naturality c, Category.assoc, h, recover]
  rfl

end OpenLocalization

/-- Object-level realization of a chart union. The open immersion is an arrow
before applying cohomology. The local comparison with forgetting supports is the
lower right square of Mieda, Cor 2.7. Open excision is j* after j! on the chart.
Smooth ordinary specialization makes the image of the unit invertible. The two
identifications and the model-change lifts below must be supplied for the formal
models, adic coefficient field and pro-étale groups. -/
structure ChartRealization (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {Y X P₀ P : Scheme.{0}} (j₀ : Y ⟶ P₀) (j : X ⟶ P)
    [IsOpenImmersion j₀] [IsOpenImmersion j] where
  ops : SpecializationOperations E
  coeff : ops.S
  ambient : ops.O
  inclusion : ops.viewGeneric.obj (ops.inverseImage.obj coeff) ⟶ ambient
  specialCompact : ModuleCat.of E (CompactHOne E j₀) ≅ ops.compact.obj coeff
  ambientCompact : ops.compactOpen.obj ambient ≅ ModuleCat.of E (CompactHOne E j)
  specialOrdinary : ops.ordinary.obj coeff ≅ OrdinaryHOne E Y
  properRestriction : OrdinaryHOne E P₀ ⟶ OrdinaryHOne E Y
  properRestriction_injective : Function.Injective properRestriction
  specialForget : specialCompact.hom ≫ ops.forgetSupports.app coeff ≫ specialOrdinary.hom =
    ModuleCat.ofHom (compactToProperHOne E j₀) ≫ properRestriction
  ordinaryUnitIso : IsIso (ops.ordinary.map (ops.adj.unit.app coeff))
  localization : OpenLocalization E
  openCompact : ops.compactOpen.obj (ops.viewGeneric.obj (ops.inverseImage.obj coeff)) ≅
    localization.compact.obj (localization.extend.obj (localization.restrict.obj localization.coeff))
  targetCompact : ops.compactOpen.obj ambient ≅ localization.compact.obj localization.coeff
  inclusionCounit : ops.compactOpen.map inclusion ≫ targetCompact.hom =
    openCompact.hom ≫ localization.extensionMap
  ordinaryComparison : ops.ordinary.obj (ops.nearbyCycles.obj (ops.inverseImage.obj coeff)) ≅
    localization.ordinaryOpen.obj (localization.restrict.obj localization.coeff)
  comparisonForget : ops.compactComparison.hom.app (ops.inverseImage.obj coeff) ≫
      openCompact.hom ≫ localization.forgetOpen =
    ops.forgetSupports.app (ops.nearbyCycles.obj (ops.inverseImage.obj coeff)) ≫ ordinaryComparison.hom

namespace ChartRealization
variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {Y X P₀ P : Scheme.{0}} {j₀ : Y ⟶ P₀} {j : X ⟶ P} [IsOpenImmersion j₀] [IsOpenImmersion j]
    (R : ChartRealization E j₀ j)

def specialize : ModuleCat.of E (CompactHOne E j₀) ⟶ ModuleCat.of E (CompactHOne E j) :=
  R.specialCompact.hom ≫ R.ops.localMap R.coeff ≫ R.ops.compactOpen.map R.inclusion ≫
    R.ambientCompact.hom

/-- A lift of the three geometric arrows, plus identification of the two
endpoint actions. The middle equality is in the open-immersion category.
There is no cohomological intertwining hypothesis on the specialization. -/
def LiftsActions (a : CompactPairAut j₀) (b : CompactPairAut j) : Prop :=
  ∃ (f : R.coeff ⟶ R.coeff) (g : R.ambient ⟶ R.ambient),
    ModuleCat.ofHom (compactHOneAction E a) ≫ R.specialCompact.hom =
      R.specialCompact.hom ≫ R.ops.compact.map f ∧
    R.ops.viewGeneric.map (R.ops.inverseImage.map f) ≫ R.inclusion = R.inclusion ≫ g ∧
    R.ops.compactOpen.map g ≫ R.ambientCompact.hom =
      R.ambientCompact.hom ≫ ModuleCat.ofHom (compactHOneAction E b)

theorem specialize_natural (a : CompactPairAut j₀) (b : CompactPairAut j)
    (h : R.LiftsActions a b) : SmoothChartHOneNatural E R.specialize.hom a b := by
  obtain ⟨f, g, hs, hi, ha⟩ := h
  have comm : ModuleCat.ofHom (compactHOneAction E a) ≫ R.specialize =
      R.specialize ≫ ModuleCat.ofHom (compactHOneAction E b) := by
    unfold specialize
    rw [← Category.assoc, hs, Category.assoc, ← Category.assoc (R.ops.compact.map f),
      R.ops.localMap_naturality f]
    simp only [Category.assoc]
    rw [← Category.assoc (R.ops.compactOpen.map _) (R.ops.compactOpen.map _),
      ← R.ops.compactOpen.map_comp, hi, R.ops.compactOpen.map_comp, Category.assoc, ha]
  exact congrArg ModuleCat.Hom.hom comm

/-- The ordinary square follows from naturality of forgetting supports on the
unit, compatibility of the two local comparison isomorphisms, and open excision. -/
theorem support_square :
    ∃ res : ModuleCat.of E (CompactHOne E j) ⟶ OrdinaryHOne E Y,
      R.specialize ≫ res = ModuleCat.ofHom (compactToProperHOne E j₀) ≫ R.properRestriction := by
  letI := R.ordinaryUnitIso
  let u := asIso (R.ops.ordinary.map (R.ops.adj.unit.app R.coeff))
  refine ⟨R.ambientCompact.inv ≫ R.targetCompact.hom ≫ R.localization.restrictionMap ≫ R.ordinaryComparison.inv ≫
    u.inv ≫ R.specialOrdinary.hom, ?_⟩
  unfold specialize SpecializationOperations.localMap
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (R.ops.compactOpen.map R.inclusion) R.targetCompact.hom, R.inclusionCounit]
  simp only [Category.assoc]
  rw [← Category.assoc R.localization.extensionMap R.localization.restrictionMap, R.localization.excision]
  have compat := congrArg (fun h => h ≫ R.ordinaryComparison.inv ≫ u.inv ≫ R.specialOrdinary.hom)
    R.comparisonForget
  simp only [Category.assoc] at compat
  rw [compat]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have natural := R.ops.forgetSupports.naturality (R.ops.adj.unit.app R.coeff)
  have result := congrArg (fun h => R.specialCompact.hom ≫ h ≫ u.inv ≫ R.specialOrdinary.hom) natural
  change R.specialCompact.hom ≫ (_ ≫ _) ≫ u.inv ≫ R.specialOrdinary.hom =
    R.specialCompact.hom ≫ (_ ≫ u.hom) ≫ u.inv ≫ R.specialOrdinary.hom at result
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Functor.comp_obj] using result.trans
    (by simpa only [Category.assoc, Iso.hom_inv_id_assoc, Functor.id_obj] using R.specialForget)

end ChartRealization

set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward false

/-- Missing realization on chart models. This names the formal/analytic input
separately from the categorical deductions above. The chosen geometry must
lift every permitted transition to the same diagram. -/
def SmoothNearbyCyclesComparison : Prop :=
  ∀ {L k : Type} [Field L] [Field k]
    {ι : Type} [Fintype ι] (v : Valuation L NNReal) [v.IsNontrivial]
    [IsAlgClosed L] [CompleteSpace (WithAbs (Ladic.valuationRealAbsoluteValue v))] [IsAlgClosed k]
    (constants : k →+* L) (centres : ι → L) (scales : ι → Lˣ)
    (A : Type) [CommRing A] [Algebra L[X] A]
    (A₀ : ι → Type) [(i : ι) → CommRing (A₀ i)] [(i : ι) → Algebra k[X] (A₀ i)]
    (charts : SmoothConstantCharts v constants centres scales A A₀)
    (reduction : GaussSectionReduction v constants charts.constantsUnit)
    (chosen : ∀ i, ChartModelEquiv v constants (centres i) (scales i) A (A₀ i))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    {P : Scheme} (j : Spec (.of A) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of L)) [IsProper p]
    {P₀ : Scheme} (j₀ : Spec (.of (∀ i, A₀ i)) ⟶ P₀) [IsOpenImmersion j₀]
    (p₀ : P₀ ⟶ Spec (.of k)) [IsProper p₀] [Smooth p₀],
  j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap L[X] A).comp Polynomial.C)) →
  j₀ ≫ p₀ = Spec.map (CommRingCat.ofHom
      (RingHom.pi fun i => (algebraMap k[X] (A₀ i)).comp Polynomial.C)) →
  DenseRange j₀ →
    ∃ R : ChartRealization E j₀ j,
      ∀ (t : ChartModelTransition (fun i => canonicalChartModel v constants (centres i)
            (scales i) A (A₀ i) charts.constantsUnit reduction (chosen i)))
        (a : CompactPairAut j₀) (b : CompactPairAut j),
        a.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom) →
        b.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom) → R.LiftsActions a b

theorem compactChartComparison (nearby : SmoothNearbyCyclesComparison)
    {L k : Type} [Field L] [Field k]
    {ι : Type} [Fintype ι] (v : Valuation L NNReal) [v.IsNontrivial]
    [IsAlgClosed L] [CompleteSpace (WithAbs (Ladic.valuationRealAbsoluteValue v))] [IsAlgClosed k]
    (constants : k →+* L) (centres : ι → L) (scales : ι → Lˣ)
    (A : Type) [CommRing A] [Algebra L[X] A]
    (A₀ : ι → Type) [(i : ι) → CommRing (A₀ i)] [(i : ι) → Algebra k[X] (A₀ i)]
    (charts : SmoothConstantCharts v constants centres scales A A₀)
    (reduction : GaussSectionReduction v constants charts.constantsUnit)
    (chosen : ∀ i, ChartModelEquiv v constants (centres i) (scales i) A (A₀ i))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    {P : Scheme} (j : Spec (.of A) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of L)) [IsProper p]
    {P₀ : Scheme} (j₀ : Spec (.of (∀ i, A₀ i)) ⟶ P₀) [IsOpenImmersion j₀]
    (p₀ : P₀ ⟶ Spec (.of k)) [IsProper p₀] [Smooth p₀] :
    CanonicalChartSpecializationStatement v constants centres scales A A₀ charts reduction chosen ℓ E j p j₀ p₀ := by
  intro overField residueOver dense
  obtain ⟨R, lift⟩ := nearby v constants centres scales A A₀ charts reduction chosen ℓ E
    j p j₀ p₀ overField residueOver dense
  obtain ⟨res, square⟩ := R.support_square
  refine ⟨R.specialize.hom, ?_, fun t a b ha hb => R.specialize_natural a b (lift t a b ha hb)⟩
  intro V onV x y heq
  apply onV
  apply R.properRestriction_injective
  exact (ConcreteCategory.congr_hom square x.val).symm.trans
    ((congrArg res heq).trans (ConcreteCategory.congr_hom square y.val))

end Katz.GaussChartSpecialization
