/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExactPrecompDerivedNaturality
import Ladic.RightDerivedExactPostcomp

/-! A proved ordinary section square induces its higher square, using the
exact-precomposition comparison on injective resolutions. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F F' : C ⥤ D) [F.Additive] [F'.Additive]
  [F.PreservesHomology] [F'.PreservesHomology]
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]
  (Γ : C ⥤ E) [Γ.Additive] (G : D ⥤ E) [G.Additive]
  (Q : C ⥤ E) [Q.Additive]
  (ψ : Γ ⟶ F ⋙ G) (θ : F ⟶ F') (κ : F' ⋙ G ≅ Q) (ρ : Γ ⟶ Q)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

 theorem derivedSectionsExactFunctor_restriction_square
    (hOrd : ψ ≫ Functor.whiskerRight θ G ≫ κ.hom = ρ)
    (n : ℕ) (Y : C) :
    (ψ.rightDerived n).app Y ≫
      (exactPrecompRightDerivedIso F G n).inv.app Y ≫
      (G.rightDerived n).map (θ.app Y) ≫
      (exactPrecompRightDerivedIso F' G n).hom.app Y ≫
      (κ.hom.rightDerived n).app Y = (ρ.rightDerived n).app Y := by
  have h := exactPrecompRightDerivedIso_naturality_functor F F' G θ n Y
  have h' := congrArg
    (fun q => (exactPrecompRightDerivedIso F G n).inv.app Y ≫ q) h
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at h'
  have hd : (ψ.rightDerived n).app Y ≫
      ((Functor.whiskerRight θ G).rightDerived n).app Y ≫
      (κ.hom.rightDerived n).app Y = (ρ.rightDerived n).app Y := by
    simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using
      congrArg (fun q => (q.rightDerived n).app Y) hOrd
  calc
    _ = (ψ.rightDerived n).app Y ≫
        ((Functor.whiskerRight θ G).rightDerived n).app Y ≫
        (κ.hom.rightDerived n).app Y := by
      simpa only [Category.assoc] using congrArg
        (fun q => (ψ.rightDerived n).app Y ≫ q ≫ (κ.hom.rightDerived n).app Y) h'
    _ = _ := hd

end Ladic
