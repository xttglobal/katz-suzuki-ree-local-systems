/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleProetaleSite
public import Mathlib.CategoryTheory.Sites.Over

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} (U : X.Etale)

/-- The slice of the small etale category maps to the covering scheme's etale category. -/
def etaleSliceFunctor : Over U ⥤ U.left.Etale where
  obj V := Etale.mk V.hom.left
  map f := MorphismProperty.Over.homMk f.left.left
    (congrArg (fun g => g.left) f.w)
  map_id _ := by apply MorphismProperty.Over.Hom.ext; rfl
  map_comp _ _ := by apply MorphismProperty.Over.Hom.ext; rfl

/-- Composition with the etale covering map gives the inverse slice functor. -/
def etaleSliceInverse : U.left.Etale ⥤ Over U where
  obj V := Over.mk (MorphismProperty.Over.homMk V.hom (A := Etale.mk (V.hom ≫ U.hom)))
  map {V W} f := Over.homMk (MorphismProperty.Over.homMk f.left (by
    change f.left ≫ (W.hom ≫ U.hom) = V.hom ≫ U.hom
    simpa only [Category.assoc] using congrArg (fun g => g ≫ U.hom)
      (MorphismProperty.Over.w f))) (by
        apply MorphismProperty.Over.Hom.ext
        exact MorphismProperty.Over.w f)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The small etale category of a covering scheme is its slice category. -/
def etaleSliceEquivalence : Over U ≌ U.left.Etale where
  functor := etaleSliceFunctor U
  inverse := etaleSliceInverse U
  unitIso := NatIso.ofComponents (fun V => Over.isoMk
    (MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (V.hom.left ≫ U.hom) = V.left.hom
      simpa only [Category.id_comp] using MorphismProperty.Over.w V.hom))) (by
        intro V W f
        apply Over.OverMorphism.ext
        apply MorphismProperty.Over.Hom.ext
        change f.left.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left.left
        simp)
  counitIso := NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl _)) (by
    intro V W f
    apply MorphismProperty.Over.Hom.ext
    change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
    simp)
  functor_unitIso_comp V := by
    apply MorphismProperty.Over.Hom.ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 V.left.left
    simp

instance : (etaleSliceFunctor U).IsEquivalence :=
  inferInstanceAs (etaleSliceEquivalence U).functor.IsEquivalence

instance : (etaleSliceInverse U).IsEquivalence :=
  inferInstanceAs (etaleSliceEquivalence U).inverse.IsEquivalence

/-- Both sides have the same jointly surjective covering families. -/
instance etaleSliceFunctor_continuous :
    (etaleSliceFunctor U).IsContinuous ((smallEtaleTopology X).over U)
      (smallEtaleTopology U.left) := by
  apply Functor.isContinuous_iff_coverPreserving.mpr
  constructor
  intro V S hS
  obtain ⟨I, W, f, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, ofArrows_mem_smallEtaleTopology_iff]
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
    ofArrows_mem_smallEtaleTopology_iff] at hS
  exact hS

instance etaleSliceInverse_continuous :
    (etaleSliceInverse U).IsContinuous (smallEtaleTopology U.left)
      ((smallEtaleTopology X).over U) := by
  apply Functor.isContinuous_iff_coverPreserving.mpr
  constructor
  intro V S hS
  obtain ⟨I, W, f, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_ofArrows, ofArrows_mem_smallEtaleTopology_iff]
  rw [ofArrows_mem_smallEtaleTopology_iff] at hS
  exact hS

instance etaleSliceInverse_dense :
    (etaleSliceInverse U).IsDenseSubsite (smallEtaleTopology U.left)
      ((smallEtaleTopology X).over U) where
  functorPushforward_mem_iff {V S} := by
    constructor
    · intro h
      have h' := (CoverPreserving.of_isContinuous (etaleSliceFunctor U)
        ((smallEtaleTopology X).over U) (smallEtaleTopology U.left)).cover_preserve h
      have h'' := (smallEtaleTopology U.left).pullback_stable
        ((etaleSliceEquivalence U).symm.unit.app V) h'
      change Sieve.pullback ((etaleSliceEquivalence U).symm.unit.app V)
        (Sieve.functorPushforward (etaleSliceEquivalence U).symm.inverse
          (Sieve.functorPushforward (etaleSliceEquivalence U).symm.functor S)) ∈
            (smallEtaleTopology U.left) V at h''
      simpa only [Sieve.pullback_functorPushforward_equivalence_eq] using h''
    · exact (CoverPreserving.of_isContinuous (etaleSliceInverse U)
        (smallEtaleTopology U.left) ((smallEtaleTopology X).over U)).cover_preserve

/-- Sheaves on the small etale slice are sheaves on the covering scheme. -/
def etaleSliceSheafEquivalence (A : Type*) [Category* A] :
    Sheaf ((smallEtaleTopology X).over U) A ≌ Sheaf (smallEtaleTopology U.left) A :=
  letI : (etaleSliceEquivalence U).inverse.IsDenseSubsite
      (smallEtaleTopology U.left) ((smallEtaleTopology X).over U) := etaleSliceInverse_dense U
  (etaleSliceEquivalence U).sheafCongr _ _ A

end Ladic
