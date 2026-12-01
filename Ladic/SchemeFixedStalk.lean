/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkFunctionField
public import Ladic.SchemeGenericAutomorphism

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem functionFieldMap_fixedStalk {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ X) (hf : f (genericPoint X) = genericPoint X)
    (x : X) (hx : f x = x) :
    (functionFieldMap f hf).comp (algebraMap (X.presheaf.stalk x) X.functionField) =
      (algebraMap (X.presheaf.stalk x) X.functionField).comp (stalkMapAt f x x hx).hom :=
  congrArg CommRingCat.Hom.hom
    (stalkMapAt_specializes f (genericPoint X) x (genericPoint X) x hf hx
      (genericPoint_specializes x) (genericPoint_specializes x))

/-- Recover the pullback on functions from its identified generic map. -/
theorem identifiedGeneric_functionFieldMap {X : Scheme.{u}} [IsIntegral X]
    {F : Type u} [Field F] (d : X.functionField ≃+* F)
    (f : X ⟶ X) (hf : f (genericPoint X) = genericPoint X) (e : F →+* F)
    (he : (Spec.map (CommRingCat.ofHom d.toRingHom) ≫
        X.fromSpecStalk (genericPoint X)) ≫ f =
      Spec.map (CommRingCat.ofHom e) ≫ (Spec.map (CommRingCat.ofHom d.toRingHom) ≫
        X.fromSpecStalk (genericPoint X))) :
    d.toRingHom.comp (functionFieldMap f hf) = e.comp d.toRingHom := by
  let D := CommRingCat.ofHom d.toRingHom
  let P := CommRingCat.ofHom (functionFieldMap f hf)
  let E := CommRingCat.ofHom e
  let η := X.fromSpecStalk (genericPoint X)
  have hs : Spec.map D ≫ Spec.map P = Spec.map E ≫ Spec.map D := by
    apply (cancel_mono η).mp
    calc
      (Spec.map D ≫ Spec.map P) ≫ η = Spec.map D ≫ (Spec.map P ≫ η) := Category.assoc _ _ _
      _ = Spec.map D ≫ (η ≫ f) :=
        congrArg (fun t => Spec.map D ≫ t) (functionFieldMap_fromSpecStalk f hf)
      _ = (Spec.map D ≫ η) ≫ f := (Category.assoc _ _ _).symm
      _ = Spec.map E ≫ (Spec.map D ≫ η) := he
      _ = (Spec.map E ≫ Spec.map D) ≫ η := (Category.assoc _ _ _).symm
  rw [← Spec.map_comp, ← Spec.map_comp] at hs
  exact congrArg CommRingCat.Hom.hom
    (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hs))

theorem identifiedGeneric_fixedStalk_range {X : Scheme.{u}} [IsIntegral X]
    {F : Type u} [Field F] (d : X.functionField ≃+* F)
    (f : X ⟶ X) (hf : f (genericPoint X) = genericPoint X) (e : F →+* F)
    (he : (Spec.map (CommRingCat.ofHom d.toRingHom) ≫
        X.fromSpecStalk (genericPoint X)) ≫ f =
      Spec.map (CommRingCat.ofHom e) ≫ (Spec.map (CommRingCat.ofHom d.toRingHom) ≫
        X.fromSpecStalk (genericPoint X)))
    (x : X) (hx : f x = x) (z : X.presheaf.stalk x) :
    ∃ y : X.presheaf.stalk x,
      d (algebraMap (X.presheaf.stalk x) X.functionField y) =
        e (d (algebraMap (X.presheaf.stalk x) X.functionField z)) := by
  refine ⟨stalkMapAt f x x hx z, ?_⟩
  calc
    _ = d (functionFieldMap f hf (algebraMap (X.presheaf.stalk x) X.functionField z)) :=
      congrArg d (RingHom.congr_fun (functionFieldMap_fixedStalk f hf x hx) z).symm
    _ = _ := RingHom.congr_fun (identifiedGeneric_functionFieldMap d f hf e he) _

end Ladic
