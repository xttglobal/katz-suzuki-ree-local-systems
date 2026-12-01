/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.TildePullbackSectionsBaseNaturality

/-! The comparison for morphisms over Spec R. The given equality of
structural maps is transported by the geometric pullbackCongr. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y Z : Scheme.{u}} {R : CommRingCat.{u}}

/-- The map on regular functions for a morphism over the affine base. -/
def affineMapSectionAlgebraMapOver (h : Y ⟶ X) (f : X ⟶ Spec R) (g : Y ⟶ Spec R)
    (w : h ≫ f = g) : affineMapSectionAlgebra f →ₐ[R] affineMapSectionAlgebra g := by
  subst g
  exact affineMapSectionAlgebraMap h f

@[simp] theorem affineMapSectionAlgebraMapOver_apply
    (h : Y ⟶ X) (f : X ⟶ Spec R) (g : Y ⟶ Spec R) (w : h ≫ f = g)
    (a : affineMapSectionAlgebra f) :
    affineMapSectionAlgebraMapOver h f g w a = h.appTop a := by
  subst g
  rfl

/-- Geometric restriction with the equality of structural maps inserted. -/
def geometricPullbackSectionsRestrictionOver (h : Y ⟶ X) (f : X ⟶ Spec R)
    (g : Y ⟶ Spec R) (w : h ≫ f = g) (M : ModuleCat.{u} R) :
    (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback f).obj (tilde M)) ⟶
      (ModuleCat.restrictScalars h.appTop.hom).obj
        ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).obj
          ((Scheme.Modules.pullback g).obj (tilde M))) :=
  geometricPullbackSectionsRestriction h f M ≫
    (ModuleCat.restrictScalars h.appTop.hom).map
      ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).map
        ((Scheme.Modules.pullbackCongr w).hom.app (tilde M)))

/-- Naturality on an over-category, with its explicit commutative triangle. -/
theorem tildePullbackTensorSectionsIso_baseNaturalityOver
    (h : Y ⟶ X) (f : X ⟶ Spec R) (g : Y ⟶ Spec R) (w : h ≫ f = g)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (t : (affineMapSectionAlgebra f) ⊗[R] M) :
    geometricPullbackSectionsRestrictionOver h f g w M
        ((tildePullbackTensorSectionsIso f M).hom t) =
      (tildePullbackTensorSectionsIso g M).hom
        (TensorProduct.map (affineMapSectionAlgebraMapOver h f g w).toLinearMap
          LinearMap.id t) := by
  subst g
  let N := (Scheme.Modules.pullback (h ≫ f)).obj (tilde M)
  let E := SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)
  let Q := ModuleCat.restrictScalars h.appTop.hom
  have hi : Q.map (E.map (𝟙 N)) = 𝟙 (Q.obj (E.obj N)) :=
    (congrArg (fun k => Q.map k) (E.map_id N)).trans (Q.map_id (E.obj N))
  have hr : geometricPullbackSectionsRestrictionOver h f (h ≫ f) rfl M =
      geometricPullbackSectionsRestriction h f M := by
    calc
      _ = geometricPullbackSectionsRestriction h f M ≫ Q.map (E.map (𝟙 N)) := rfl
      _ = geometricPullbackSectionsRestriction h f M ≫ 𝟙 (Q.obj (E.obj N)) :=
        congrArg (fun k => geometricPullbackSectionsRestriction h f M ≫ k) hi
      _ = geometricPullbackSectionsRestriction h f M :=
        Category.comp_id (geometricPullbackSectionsRestriction h f M)
  exact (congrArg (fun k => k ((tildePullbackTensorSectionsIso f M).hom t)) hr).trans
    (tildePullbackTensorSectionsIso_baseNaturality h f M t)

/-- Identity for the geometric restriction, obtained from the verified
comparison with the tensor restriction. -/
theorem geometricPullbackSectionsRestrictionOver_id (f : X ⟶ Spec R)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (x : ((Scheme.Modules.pullback f).obj (tilde M)).val.obj (op ⊤)) :
    geometricPullbackSectionsRestrictionOver (𝟙 X) f f (Category.id_comp f) M x = x := by
  obtain ⟨t, rfl⟩ := (tildePullbackTensorSectionsIso f M).toLinearEquiv.surjective x
  have ht : TensorProduct.map
      (affineMapSectionAlgebraMapOver (𝟙 X) f f (Category.id_comp f)).toLinearMap
      (LinearMap.id : M →ₗ[R] M) t = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul a m =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        affineMapSectionAlgebraMapOver_apply, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  exact (tildePullbackTensorSectionsIso_baseNaturalityOver
    (𝟙 X) f f (Category.id_comp f) M t).trans
      (congrArg (fun z => (tildePullbackTensorSectionsIso f M).hom z) ht)

/-- Composition for the geometric restriction maps on finite projective
pullbacks. No new chosen restriction map replaces the geometric one. -/
theorem geometricPullbackSectionsRestrictionOver_comp
    (h : Y ⟶ X) (k : Z ⟶ Y) (f : X ⟶ Spec R) (g : Y ⟶ Spec R) (l : Z ⟶ Spec R)
    (wh : h ≫ f = g) (wk : k ≫ g = l) (whk : (k ≫ h) ≫ f = l)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (x : ((Scheme.Modules.pullback f).obj (tilde M)).val.obj (op ⊤)) :
    geometricPullbackSectionsRestrictionOver k g l wk M
        (geometricPullbackSectionsRestrictionOver h f g wh M x) =
      geometricPullbackSectionsRestrictionOver (k ≫ h) f l whk M x := by
  obtain ⟨t, rfl⟩ := (tildePullbackTensorSectionsIso f M).toLinearEquiv.surjective x
  let A := (affineMapSectionAlgebraMapOver h f g wh).toLinearMap
  let B := (affineMapSectionAlgebraMapOver k g l wk).toLinearMap
  let C := (affineMapSectionAlgebraMapOver (k ≫ h) f l whk).toLinearMap
  have ht : TensorProduct.map B (LinearMap.id : M →ₗ[R] M)
      (TensorProduct.map A LinearMap.id t) = TensorProduct.map C LinearMap.id t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul a m =>
      have hm : B (A a) = C a := by
        calc
          _ = k.appTop (h.appTop a) :=
            (affineMapSectionAlgebraMapOver_apply k g l wk (A a)).trans
              (congrArg (fun z : affineMapSectionAlgebra g => k.appTop z)
                (affineMapSectionAlgebraMapOver_apply h f g wh a))
          _ = (k ≫ h).appTop a :=
            congrArg (fun q => q a) (Scheme.Hom.comp_appTop k h).symm
          _ = _ := (affineMapSectionAlgebraMapOver_apply (k ≫ h) f l whk a).symm
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using
        congrArg (fun z : affineMapSectionAlgebra l => z ⊗ₜ[R] m) hm
  exact (congrArg (fun z => geometricPullbackSectionsRestrictionOver k g l wk M z)
    (tildePullbackTensorSectionsIso_baseNaturalityOver h f g wh M t)).trans
      ((tildePullbackTensorSectionsIso_baseNaturalityOver k g l wk M
        (TensorProduct.map A LinearMap.id t)).trans
        ((congrArg (fun z => (tildePullbackTensorSectionsIso l M).hom z) ht).trans
          (tildePullbackTensorSectionsIso_baseNaturalityOver (k ≫ h) f l whk M t).symm))

end Ladic
