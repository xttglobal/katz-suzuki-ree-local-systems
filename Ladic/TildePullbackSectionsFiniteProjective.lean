/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.TildePullbackSectionsRankOne
public import Ladic.FiniteProjectiveComparison

/-! The canonical geometric sections comparison on finite projective modules.
Finite coproducts and split finite presentations extend the proved rank-one
normalization; the isomorphism remains the adjunction-defined map. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

/-- The canonical comparison is invertible on finite free modules because both
functors preserve finite coproducts and it is invertible on the scalar module. -/
theorem tildePullbackSectionsComparison_finiteFree_isIso (n : ℕ) :
    IsIso ((tildePullbackSectionsComparison f).app (ModuleCat.of R (Fin n → R))) := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  letI : E.Additive := by
    change (SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.evaluation X.ringCatSheaf.obj (op ⊤)).Additive
    infer_instance
  let F := ModuleCat.extendScalars (affineMapSectionRingHom f)
  let G := tilde.functor R ⋙ Scheme.Modules.pullback f ⋙ E
  let τ : F ⟶ G := tildePullbackSectionsComparison f
  let K : Discrete (ULift.{u} (Fin n)) ⥤ ModuleCat.{u} R :=
    Discrete.functor (fun _ => ModuleCat.of R R)
  letI : IsIso (Functor.whiskerLeft K τ) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro i
    exact tildePullbackSectionsComparison_self_isIso f
  haveI : IsIso (τ.app (ModuleCat.of R (ULift.{u} (Fin n) →₀ R))) :=
    isIso_app_coconePt_of_preservesColimit K τ
      (ModuleCat.finsuppCocone R R (ULift.{u} (Fin n)))
      (ModuleCat.finsuppCoconeIsColimit R R (ULift.{u} (Fin n)))
  let e : ModuleCat.of R (ULift.{u} (Fin n) →₀ R) ≅ ModuleCat.of R (Fin n → R) :=
    ((Finsupp.linearEquivFunOnFinite R R (ULift.{u} (Fin n))).trans
      (LinearEquiv.piCongrLeft R (fun _ : Fin n => R) Equiv.ulift)).toModuleIso
  apply (isIso_comp_left_iff (F.map e.hom) (τ.app (ModuleCat.of R (Fin n → R)))).mp
  rw [τ.naturality e.hom]
  infer_instance

/-- The canonical comparison on an arbitrary finite projective module. -/
theorem tildePullbackSectionsComparison_isIso (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] :
    IsIso ((tildePullbackSectionsComparison f).app M) :=
  finiteProjectiveComparison_isIso (tildePullbackSectionsComparison f)
    (tildePullbackSectionsComparison_finiteFree_isIso f) M

/-- The scalar-extension/global-sections isomorphism, with the canonical
comparison as its forward map. -/
def tildePullbackSectionsIso (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] :
    (ModuleCat.extendScalars (affineMapSectionRingHom f)).obj M ≅
      (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback f).obj (tilde M)) := by
  letI := tildePullbackSectionsComparison_isIso f M
  exact asIso ((tildePullbackSectionsComparison f).app M)

/-- In tensor notation: regular functions tensored with M are exactly the global
sections of its geometric pullback, for finite projective M. -/
def tildePullbackTensorSectionsIso (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] :
    ModuleCat.of (affineMapSectionAlgebra f)
        ((affineMapSectionAlgebra f) ⊗[R] M) ≅
      (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback f).obj (tilde M)) := by
  letI : Algebra R Γ(X, ⊤) := (affineMapSectionRingHom f).toAlgebra
  exact scalarExtensionTensorIso R Γ(X, ⊤) M ≪≫ tildePullbackSectionsIso f M

end Ladic
