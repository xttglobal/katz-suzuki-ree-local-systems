/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExactPrecompDerivedNaturality
public import Ladic.ExactPrecompDerivedComposition
public import Ladic.ExactPrecompDerivedPostNaturality
public import Ladic.RightDerivedExactPostcomp

/-! A fixed-source forward transport induces the identity on ambient
derived global sections once its same ordinary section square is
identity. The exact-precomposition comparisons are the existing ones;
all their coherence is proved. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (Q : C ⥤ D) (P : D ⥤ D) (G : D ⥤ E)
  [Q.Additive] [P.Additive] [G.Additive]
  [Q.PreservesHomology] [P.PreservesHomology]
  [Q.PreservesInjectiveObjects] [P.PreservesInjectiveObjects]

theorem exactClosedForwardGlobalAction_eq_id
    (θ : Q ⟶ Q ⋙ P) (κ : P ⋙ G ≅ G)
    (h : Functor.whiskerRight θ G ≫ Functor.whiskerLeft Q κ.hom = 𝟙 (Q ⋙ G))
    (X : C) (degree : ℕ) :
    (G.rightDerived degree).map (θ.app X) ≫
        (exactPrecompRightDerivedIso P G degree ≪≫ rightDerivedNatIso (P ⋙ G) κ degree).hom.app
          (Q.obj X) = 𝟙 _ := by
  let e := exactPrecompRightDerivedIso Q G degree
  apply (cancel_mono (e.hom.app X)).mp
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.id_comp,
    rightDerivedNatIso, Category.assoc]
  change (G.rightDerived degree).map (θ.app X) ≫
      (exactPrecompRightDerivedIso P G degree).hom.app (Q.obj X) ≫
      (κ.hom.rightDerived degree).app (Q.obj X) ≫ e.hom.app X = e.hom.app X
  calc
    _ = (G.rightDerived degree).map (θ.app X) ≫
        (exactPrecompRightDerivedIso P G degree).hom.app (Q.obj X) ≫
        (exactPrecompRightDerivedIso Q (P ⋙ G) degree).hom.app X ≫
        ((Functor.whiskerLeft Q κ.hom).rightDerived degree).app X := by
      simpa only [Category.assoc] using congrArg
        (fun t => (G.rightDerived degree).map (θ.app X) ≫
          (exactPrecompRightDerivedIso P G degree).hom.app (Q.obj X) ≫ t)
        (exactPrecompRightDerivedIso_naturality_post Q (P ⋙ G) G κ.hom degree X)
    _ = (G.rightDerived degree).map (θ.app X) ≫
        (exactPrecompRightDerivedIso (Q ⋙ P) G degree).hom.app X ≫
        ((Functor.whiskerLeft Q κ.hom).rightDerived degree).app X := by
      simpa only [Category.assoc] using congrArg
        (fun t => (G.rightDerived degree).map (θ.app X) ≫ t ≫
          ((Functor.whiskerLeft Q κ.hom).rightDerived degree).app X)
        (exactPrecompRightDerivedIso_comp_hom_app Q P G X degree)
    _ = e.hom.app X ≫
        ((Functor.whiskerRight θ G).rightDerived degree).app X ≫
        ((Functor.whiskerLeft Q κ.hom).rightDerived degree).app X := by
      simpa only [Category.assoc] using congrArg (fun t => t ≫
          ((Functor.whiskerLeft Q κ.hom).rightDerived degree).app X)
        (exactPrecompRightDerivedIso_naturality_functor Q (Q ⋙ P) G θ degree X)
    _ = e.hom.app X := by
      have hc :
          (Functor.whiskerRight θ G).rightDerived degree ≫
            (Functor.whiskerLeft Q κ.hom).rightDerived degree =
          𝟙 ((Q ⋙ G).rightDerived degree) :=
        (NatTrans.rightDerived_comp (Functor.whiskerRight θ G)
          (Functor.whiskerLeft Q κ.hom) degree).symm.trans
          ((congrArg (fun z => z.rightDerived degree) h).trans
            (NatTrans.rightDerived_id (Q ⋙ G) degree))
      have hx := congrArg (fun z => z.app X) hc
      change ((Functor.whiskerRight θ G).rightDerived degree).app X ≫
          ((Functor.whiskerLeft Q κ.hom).rightDerived degree).app X = 𝟙 _ at hx
      exact (congrArg (fun z => e.hom.app X ≫ z) hx).trans (Category.comp_id _)

end Ladic
