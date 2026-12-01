/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeFunctionFieldChart

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

/-- The stalk map with its target point specified by an equality. -/
def stalkMapAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y)
    (h : f x = y) : Y.presheaf.stalk y ⟶ X.presheaf.stalk x :=
  eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap x

theorem stalkMapAt_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) (y : Y) (z : Z) (hxy : f x = y) (hyz : g y = z) :
    stalkMapAt (f ≫ g) x z ((congrArg g hxy).trans hyz) =
      stalkMapAt g y z hyz ≫ stalkMapAt f x y hxy := by
  subst y
  subst z
  change (f ≫ g).stalkMap x = g.stalkMap (f x) ≫ f.stalkMap x
  exact Scheme.Hom.stalkMap_comp f g x

theorem genericPoint_eq_of_surjective {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) (hf : Function.Surjective f) :
    f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ, Set.range_eq_univ.mpr hf, closure_univ] using
    (genericPoint_spec X).image f.continuous

/-- The generic-stalk map of a morphism preserving the generic point. -/
def functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (h : f (genericPoint X) = genericPoint Y) :
    Y.functionField →+* X.functionField :=
  (stalkMapAt f (genericPoint X) (genericPoint Y) h).hom

theorem functionFieldMap_comp {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f (genericPoint X) = genericPoint Y)
    (hg : g (genericPoint Y) = genericPoint Z) :
    functionFieldMap (f ≫ g) ((congrArg g hf).trans hg) =
      (functionFieldMap f hf).comp (functionFieldMap g hg) :=
  congrArg CommRingCat.Hom.hom
    (stalkMapAt_comp f g (genericPoint X) (genericPoint Y) (genericPoint Z) hf hg)

theorem functionFieldMap_open {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (i : X ⟶ Y) [IsOpenImmersion i] :
    functionFieldMap i (genericPoint_eq_of_isOpenImmersion i) =
      (functionFieldEquivOfOpenImmersion i).toRingHom := rfl

theorem functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f g : X ⟶ Y) (hfg : f = g)
    (hf : f (genericPoint X) = genericPoint Y)
    (hg : g (genericPoint X) = genericPoint Y) :
    functionFieldMap f hf = functionFieldMap g hg := by
  subst g
  rfl

theorem toStalk_stalkMapAt {R S : CommRingCat.{u}} (f : R ⟶ S)
    (x : Spec S) (y : Spec R) (h : Spec.map f x = y) :
    StructureSheaf.toStalk R y ≫ stalkMapAt (Spec.map f) x y h =
      f ≫ StructureSheaf.toStalk S x := by
  subst y
  change StructureSheaf.toStalk R (PrimeSpectrum.comap f.hom x) ≫
      (Spec.sheafedSpaceMap f).hom.stalkMap x = f ≫ StructureSheaf.toStalk S x
  exact AlgebraicGeometry.stalkMap_toStalk f x

theorem functionFieldMap_spec_algebraMap {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] (f : R ⟶ S)
    (h : Spec.map f (genericPoint (Spec S)) = genericPoint (Spec R)) (r : R) :
    functionFieldMap (Spec.map f) h (algebraMap R (Spec R).functionField r) =
      algebraMap S (Spec S).functionField (f r) :=
  congrArg (fun g : R ⟶ (Spec S).functionField => g r)
    (toStalk_stalkMapAt f (genericPoint (Spec S)) (genericPoint (Spec R)) h)

/-- A commuting affine-chart square determines the induced map on chart
functions in the ambient function fields. -/
theorem functionFieldMap_chart_germ {R S : CommRingCat.{u}}
    [IsDomain R] [IsDomain S] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : R ⟶ S) (i : Spec S ⟶ X) (j : Spec R ⟶ Y)
    [hi : IsOpenImmersion i] [hj : IsOpenImmersion j] (F : X ⟶ Y)
    (w : i ≫ F = Spec.map f ≫ j)
    (hF : F (genericPoint X) = genericPoint Y)
    (hf : Spec.map f (genericPoint (Spec S)) = genericPoint (Spec R)) (r : R) :
    functionFieldMap F hF (affineChartToFunctionField j r) =
      affineChartToFunctionField i (f r) := by
  have hs :
      (functionFieldMap i (genericPoint_eq_of_isOpenImmersion i)).comp
          (functionFieldMap F hF) =
        (functionFieldMap (Spec.map f) hf).comp
          (functionFieldMap j (genericPoint_eq_of_isOpenImmersion j)) := by
    rw [← functionFieldMap_comp, ← functionFieldMap_comp]
    exact functionFieldMap_congr _ _ w _ _
  have he := RingHom.congr_fun hs (affineChartToFunctionField j r)
  rw [functionFieldMap_open i, functionFieldMap_open j] at he
  apply (functionFieldEquivOfOpenImmersion i).injective
  simp only [RingHom.comp_apply, affineChartToFunctionField,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at he ⊢
  exact he.trans (functionFieldMap_spec_algebraMap f hf r)

end Ladic
