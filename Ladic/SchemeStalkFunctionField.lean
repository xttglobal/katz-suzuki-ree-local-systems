/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeGenericStalkMap
public import Ladic.SchemeLocalizedStalk

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem stalkMapAt_specializes {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x x' : X) (y y' : Y) (hx : f x = y) (hx' : f x' = y')
    (hX : x ⤳ x') (hY : y ⤳ y') :
    Y.presheaf.stalkSpecializes hY ≫ stalkMapAt f x y hx =
      stalkMapAt f x' y' hx' ≫ X.presheaf.stalkSpecializes hX := by
  subst y
  subst y'
  change Y.presheaf.stalkSpecializes hY ≫ f.stalkMap x =
    f.stalkMap x' ≫ X.presheaf.stalkSpecializes hX
  exact f.stalkSpecializes_stalkMap x x' hX

/-- Functoriality of the canonical embedding of a local stalk into the function field. -/
theorem functionFieldMap_stalk {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y) (x : X) :
    (functionFieldMap f hf).comp
        (algebraMap (Y.presheaf.stalk (f x)) Y.functionField) =
      (algebraMap (X.presheaf.stalk x) X.functionField).comp (f.stalkMap x).hom :=
  congrArg CommRingCat.Hom.hom
    (stalkMapAt_specializes f (genericPoint X) x (genericPoint Y) (f x) hf rfl
      (genericPoint_specializes x) (genericPoint_specializes (f x)))

theorem spec_toStalk_stalkSpecializes (R : CommRingCat.{u}) (x y : Spec R) (h : x ⤳ y) :
    StructureSheaf.toStalk R y ≫ (Spec R).presheaf.stalkSpecializes h =
      StructureSheaf.toStalk R x := by
  let F := structurePresheafInCommRingCat R
  let a : CommRingCat.of R ⟶ F.obj (Opposite.op ⊤) :=
    CommRingCat.ofHom (algebraMap R _)
  exact (Category.assoc a (F.germ ⊤ y trivial) (F.stalkSpecializes h)).trans
    (congrArg (fun g => a ≫ g) (F.germ_stalkSpecializes (U := ⊤) trivial h))

theorem specStalk_to_functionField (R : CommRingCat.{u}) [IsDomain R]
    (x : Spec R) (r : R) :
    algebraMap ((Spec R).presheaf.stalk x) (Spec R).functionField
        (StructureSheaf.toStalk R x r) = algebraMap R (Spec R).functionField r :=
  congrArg (fun g : R ⟶ (Spec R).functionField => g r)
    (spec_toStalk_stalkSpecializes R (genericPoint (Spec R)) x
      (genericPoint_specializes x))

local instance fractionComparisonStalkAlgebra (R : CommRingCat.{u}) (x : Spec R) :
    Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x

local instance fractionComparisonStalkLocalization (R : CommRingCat.{u}) (x : Spec R) :
    IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk R x

def specFractionFieldEquiv (R : CommRingCat.{u}) (K : Type u)
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    (Spec R).functionField ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (K := (Spec R).functionField) (L := K) (RingEquiv.refl R)

/-- The affine stalk comparison preserves its canonical embedding into a specified fraction field. -/
theorem localizedStalk_to_fractionField (R A : CommRingCat.{u}) (K : Type u)
    [IsDomain R] [IsLocalRing A] [Field K] [Algebra R A] [Algebra R K]
    [IsFractionRing R K] [Algebra A K] [IsScalarTower R A K]
    (M : Submonoid R) [IsLocalization M A]
    (z : (Spec R).presheaf.stalk (localizationPoint R A)) :
    specFractionFieldEquiv R K
        (algebraMap ((Spec R).presheaf.stalk (localizationPoint R A)) (Spec R).functionField z) =
      algebraMap A K (localizedStalkEquiv R A M z) := by
  let e := specFractionFieldEquiv R K
  let g := e.toRingHom.comp
    (algebraMap ((Spec R).presheaf.stalk (localizationPoint R A)) (Spec R).functionField)
  let h := (algebraMap A K).comp (localizedStalkEquiv R A M).toRingHom
  have he : g = h := by
    apply IsLocalization.ringHom_ext (localizationPoint R A).asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change e (algebraMap ((Spec R).presheaf.stalk (localizationPoint R A)) (Spec R).functionField
        (StructureSheaf.toStalk R (localizationPoint R A) r)) =
      algebraMap A K (localizedStalkEquiv R A M (StructureSheaf.toStalk R (localizationPoint R A) r))
    rw [specStalk_to_functionField, localizedStalkEquiv_toStalk]
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R) r).trans
      (IsScalarTower.algebraMap_apply R A K r)
  exact RingHom.congr_fun he z

/-- Package the open-chart and localization comparisons before specializing
to large concrete normalization rings. -/
theorem localizedChartStalk_to_fractionField {R A : CommRingCat.{u}} {K : Type u}
    [IsDomain R] [IsLocalRing A] [Field K] [Algebra R A] [Algebra R K]
    [IsFractionRing R K] [Algebra A K] [IsScalarTower R A K]
    {X : Scheme.{u}} [IsIntegral X]
    (i : Spec R ⟶ X) [hi : IsOpenImmersion i]
    (M : Submonoid R) [IsLocalization M A]
    (z : X.presheaf.stalk (i (localizationPoint R A))) :
    functionFieldEquivOfAffineChart (K := K) i
        (algebraMap (X.presheaf.stalk (i (localizationPoint R A))) X.functionField z) =
      algebraMap A K
        (((asIso (i.stalkMap (localizationPoint R A))).commRingCatIsoToRingEquiv.trans
          (localizedStalkEquiv R A M)) z) := by
  have he := RingHom.congr_fun (functionFieldMap_stalk i
    (genericPoint_eq_of_isOpenImmersion i) (localizationPoint R A)) z
  rw [functionFieldMap_open i] at he
  exact (congrArg (specFractionFieldEquiv R K) he).trans
    (localizedStalk_to_fractionField R A K M (i.stalkMap (localizationPoint R A) z))

end Ladic
