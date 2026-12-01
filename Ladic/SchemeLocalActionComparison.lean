/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeLocalizedStalk
public import Ladic.SchemeValuativeStalkExtension
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

/-- Equality after an injective affine ring map detects morphisms from
a reduced affine scheme into a separated scheme. -/
theorem hom_eq_of_injective_specMap {R S : CommRingCat.{u}} [_root_.IsReduced R]
    {X : Scheme.{u}} [X.IsSeparated] (a : R ⟶ S) (ha : Function.Injective a)
    (f g : Spec R ⟶ X) (h : Spec.map a ≫ f = Spec.map a ≫ g) : f = g := by
  letI : IsDominant (Spec.map a) := ⟨by
    change DenseRange (PrimeSpectrum.comap a.hom)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a.hom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot a.hom).mp ha]
    exact bot_le⟩
  exact ext_of_isDominant (Spec.map a) h

theorem localizedStalkEquiv_fromSpecStalk (R A : CommRingCat.{u})
    [Algebra R A] [IsLocalRing A] (M : Submonoid R) [IsLocalization M A] :
    Spec.map (CommRingCat.ofHom (localizedStalkEquiv R A M).toRingHom) ≫
        (Spec R).fromSpecStalk (localizationPoint R A) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  have he : StructureSheaf.toStalk R (localizationPoint R A) ≫
      CommRingCat.ofHom (localizedStalkEquiv R A M).toRingHom =
        CommRingCat.ofHom (algebraMap R A) := by
    ext r
    exact localizedStalkEquiv_toStalk R A M r
  exact (congrArg
    (fun t => Spec.map (CommRingCat.ofHom (localizedStalkEquiv R A M).toRingHom) ≫ t)
      (Spec.fromSpecStalk_eq' R (localizationPoint R A))).trans
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map he))

/-- The chart-localization map is the canonical marked-stalk map after
the already constructed stalk equivalence. -/
theorem localizedChartStalk_fromSpecStalk {R A : CommRingCat.{u}}
    [Algebra R A] [IsLocalRing A] (M : Submonoid R) [IsLocalization M A]
    {X : Scheme.{u}} (i : Spec R ⟶ X) [hi : IsOpenImmersion i] :
    Spec.map (CommRingCat.ofHom
        (((asIso (i.stalkMap (localizationPoint R A))).commRingCatIsoToRingEquiv.trans
          (localizedStalkEquiv R A M)).toRingHom)) ≫
        X.fromSpecStalk (i (localizationPoint R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ i := by
  let x := localizationPoint R A
  let l := CommRingCat.ofHom (localizedStalkEquiv R A M).toRingHom
  change Spec.map (i.stalkMap x ≫ l) ≫ X.fromSpecStalk (i x) = _
  calc
    Spec.map (i.stalkMap x ≫ l) ≫ X.fromSpecStalk (i x) =
        (Spec.map l ≫ Spec.map (i.stalkMap x)) ≫ X.fromSpecStalk (i x) :=
      congrArg (fun t => t ≫ X.fromSpecStalk (i x)) (Spec.map_comp _ _)
    _ = Spec.map l ≫ (Spec.map (i.stalkMap x) ≫ X.fromSpecStalk (i x)) :=
      Category.assoc _ _ _
    _ = Spec.map l ≫ ((Spec R).fromSpecStalk x ≫ i) :=
      congrArg (fun t => Spec.map l ≫ t) (Scheme.SpecMap_stalkMap_fromSpecStalk i)
    _ = (Spec.map l ≫ (Spec R).fromSpecStalk x) ≫ i := (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ i :=
      congrArg (fun t => t ≫ i) (localizedStalkEquiv_fromSpecStalk R A M)

/-- A commuting local/global ring square determines the corresponding
map from the generic field into the model. -/
theorem specStalkField_comparison {X : Scheme.{u}} [IsIntegral X]
    (x : X) {A K : CommRingCat.{u}}
    (e : X.presheaf.stalk x ⟶ A) (k : X.functionField ⟶ K) (a : A ⟶ K)
    (h : e ≫ a = CommRingCat.ofHom
      (algebraMap (X.presheaf.stalk x) X.functionField) ≫ k) :
    Spec.map a ≫ (Spec.map e ≫ X.fromSpecStalk x) =
      Spec.map k ≫ X.fromSpecStalk (genericPoint X) := by
  let j := CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)
  calc
    Spec.map a ≫ (Spec.map e ≫ X.fromSpecStalk x) =
        (Spec.map a ≫ Spec.map e) ≫ X.fromSpecStalk x := (Category.assoc _ _ _).symm
    _ = Spec.map (e ≫ a) ≫ X.fromSpecStalk x :=
      congrArg (fun t => t ≫ X.fromSpecStalk x) (Spec.map_comp _ _).symm
    _ = Spec.map (j ≫ k) ≫ X.fromSpecStalk x :=
      congrArg (fun t => Spec.map t ≫ X.fromSpecStalk x) h
    _ = (Spec.map k ≫ Spec.map j) ≫ X.fromSpecStalk x :=
      congrArg (fun t => t ≫ X.fromSpecStalk x) (Spec.map_comp _ _)
    _ = Spec.map k ≫ (Spec.map j ≫ X.fromSpecStalk x) := Category.assoc _ _ _
    _ = Spec.map k ≫ X.fromSpecStalk (genericPoint X) :=
      congrArg (fun t => Spec.map k ≫ t) (specStalkFieldMap_fromSpecStalk X x)

end Ladic
