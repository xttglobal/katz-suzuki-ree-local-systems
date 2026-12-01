/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootsSectionsNaturality
public import Ladic.KummerSheafExact

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w r
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Functorial transport of roots of unity, retaining their group law. -/
def rootsOfUnityRingMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) : rootsOfUnity n R →* rootsOfUnity n S where
  toFun a := ⟨Units.map f.toMonoidHom a.val, by
    rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n a.val).mp a.property, map_one]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

/-- A natural map of constant rings induces a natural, group-compatible
map of constant roots into the categorical kernel sheaf. -/
def constantRootPresheafMap {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (K : Type r) [CommRing K]
    (R : Sheaf J CommRingCat.{r}) (n : ℕ)
    (c : (Functor.const Cᵒᵖ).obj (CommRingCat.of K) ⟶ R.obj) :
    (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (Additive (rootsOfUnity n K))) ⟶
      (ringRootsOfUnitySheaf R n).obj where
  app U := AddCommGrpCat.ofHom (rootsOfUnityRingMap (c.app U).hom n).toAdditive ≫
    (ringRootsOfUnitySectionsIso R n U).inv
  naturality {U V} f := by
    ext a
    apply (ringRootsOfUnitySectionsIso R n V).addCommGroupIsoToAddEquiv.injective
    apply Additive.ext
    apply Subtype.ext
    symm
    change ((ringRootsOfUnitySectionsIso R n V).hom
      ((ringRootsOfUnitySheaf R n).obj.map f
        ((ringRootsOfUnitySectionsIso R n U).inv
          (Additive.ofMul (rootsOfUnityRingMap (c.app U).hom n a.toMul))))).toMul.val =
      ((ringRootsOfUnitySectionsIso R n V).hom
        ((ringRootsOfUnitySectionsIso R n V).inv
          (Additive.ofMul (rootsOfUnityRingMap (c.app V).hom n a.toMul)))).toMul.val
    rw [ringRootsOfUnitySectionsIso_naturality_val]
    simp only [Iso.inv_hom_id_apply]
    apply Units.ext
    exact (ConcreteCategory.congr_hom (c.naturality f) (a.toMul.val : K)).symm

/-- Base-field constants as regular sections on the pro-etale site. -/
def proetaleStructureConstantMap {K : Type u} [CommRing K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) :
    (Functor.const X.ProEtᵒᵖ).obj (CommRingCat.of K) ⟶
      (proetaleStructureRing X).obj where
  app U := (ΓSpecIso (.of K)).inv ≫ (U.unop.hom ≫ f).appTop
  naturality {U V} g := by
    change (ΓSpecIso (.of K)).inv ≫ (V.unop.hom ≫ f).appTop =
      ((ΓSpecIso (.of K)).inv ≫ (U.unop.hom ≫ f).appTop) ≫ g.unop.left.appTop
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc,
      MorphismProperty.Over.w]

/-- The small-universe constant-root map, before sheafification. -/
def proetaleConstantRootPresheafMap {K : Type u} [CommRing K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (n : ℕ) :
    (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (Additive (rootsOfUnity n K))) ⟶
      (proetaleRootsOfUnity X n).obj :=
  constantRootPresheafMap K (proetaleStructureRing X) n (proetaleStructureConstantMap f)

/-- The large map has exactly the universe used by sheaf cohomology. The
kernel-lift isomorphism supplies its target. -/
def largeProetaleConstantRootPresheafMap {K : Type u} [CommRing K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (n : ℕ) :
    (Functor.const X.ProEtᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n K)))) ⟶
        (largeProetaleRootsOfUnity X n).obj :=
  Functor.whiskerRight (proetaleConstantRootPresheafMap f n) AddCommGrpCat.uliftFunctor.{u + 1, u} ≫
    (largeProetaleRootsOfUnityLiftIso X n).hom.hom

/-- The canonical map from the constant abelian sheaf, obtained by
sheafification rather than an assumed identification of coefficients. -/
def largeProetaleConstantRootSheafMap {K : Type u} [CommRing K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (n : ℕ) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n K)))) ⟶
        largeProetaleRootsOfUnity X n :=
  ObjectProperty.homMk (sheafifyLift (ProEt.topology X)
    (largeProetaleConstantRootPresheafMap f n) (largeProetaleRootsOfUnity X n).property)

theorem largeProetaleConstantRootSheafMap_unit {K : Type u} [CommRing K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (n : ℕ) :
    toSheafify (ProEt.topology X) _ ≫ (largeProetaleConstantRootSheafMap f n).hom =
      largeProetaleConstantRootPresheafMap f n :=
  toSheafify_sheafifyLift _ _ _

end Ladic
