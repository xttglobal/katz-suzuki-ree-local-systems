/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeCurveAutomorphism
public import Ladic.SchemeGenericStalkMap

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem functionFieldMap_fromSpecStalk {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (hf : f (genericPoint X) = genericPoint Y) :
    Spec.map (CommRingCat.ofHom (functionFieldMap f hf)) ≫
      Y.fromSpecStalk (genericPoint Y) = X.fromSpecStalk (genericPoint X) ≫ f := by
  have h (x : X) (y : Y) (he : f x = y) :
      Spec.map (stalkMapAt f x y he) ≫ Y.fromSpecStalk y = X.fromSpecStalk x ≫ f := by
    subst y
    exact Scheme.SpecMap_stalkMap_fromSpecStalk f
  exact h (genericPoint X) (genericPoint Y) hf

theorem genericRingEquiv_preserves_base {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (hf : f (genericPoint X) = genericPoint Y)
    (e : X.functionField ≃+* X.functionField)
    (he : e.toRingHom.comp (functionFieldMap f hf) = functionFieldMap f hf) :
    (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫
        (X.fromSpecStalk (genericPoint X) ≫ f) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  have hs : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (functionFieldMap f hf)) =
      Spec.map (CommRingCat.ofHom (functionFieldMap f hf)) := by
    rw [← Spec.map_comp]
    exact congrArg (fun t => Spec.map (CommRingCat.ofHom t)) he
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _ = _
  calc
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (X.fromSpecStalk (genericPoint X) ≫ f) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (functionFieldMap f hf)) ≫
          Y.fromSpecStalk (genericPoint Y)) :=
      congrArg (fun t => Spec.map (CommRingCat.ofHom e.toRingHom) ≫ t)
        (functionFieldMap_fromSpecStalk f hf).symm
    _ = (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (functionFieldMap f hf))) ≫
          Y.fromSpecStalk (genericPoint Y) := (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap f hf)) ≫
        Y.fromSpecStalk (genericPoint Y) :=
      congrArg (fun t => t ≫ Y.fromSpecStalk (genericPoint Y)) hs
    _ = X.fromSpecStalk (genericPoint X) ≫ f := functionFieldMap_fromSpecStalk f hf

/-- A function-field automorphism fixing the generic base map extends to
the proper model, preserving its structural morphism. -/
theorem proper_ringEquiv_extends {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [X.IsSeparated] [Y.IsSeparated]
    (f : X ⟶ Y) [IsProper f]
    (hf : f (genericPoint X) = genericPoint Y)
    (hvaluation : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (e : X.functionField ≃+* X.functionField)
    (he : e.toRingHom.comp (functionFieldMap f hf) = functionFieldMap f hf) :
    ∃ E : X ≅ X,
      X.fromSpecStalk (genericPoint X) ≫ E.hom =
        (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫
          X.fromSpecStalk (genericPoint X) ∧ E.hom ≫ f = f :=
  proper_genericIso_extends f hvaluation (Scheme.Spec.mapIso e.toCommRingCatIso.op)
    (genericRingEquiv_preserves_base f hf e he)

end Ladic
