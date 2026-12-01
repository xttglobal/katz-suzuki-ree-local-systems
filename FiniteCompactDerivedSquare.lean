/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExactPrecompDerivedComposition
import Ladic.ExactPrecompDerivedNaturality
import Ladic.ExactPrecompDerivedPostNaturality
import Ladic.RightDerivedExactPostcomp

/-! Transport of a square of sections across arbitrary exact functors
preserving injectives. Each comparison is computed on resolutions. -/
noncomputable section
namespace Katz.FiniteCompact
open CategoryTheory Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
variable {C D V : Type*} [Category* C] [Category* D] [Category* V]
  [Abelian C] [Abelian D] [Abelian V] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (A : C ⥤ C) (B : D ⥤ D) (P Q : C ⥤ D)
  [A.Additive] [B.Additive] [P.Additive] [Q.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [P.PreservesHomology] [Q.PreservesHomology]
  [A.PreservesInjectiveObjects] [B.PreservesInjectiveObjects] [P.PreservesInjectiveObjects] [Q.PreservesInjectiveObjects]
  (S : C ⥤ V) (T : D ⥤ V) [S.Additive] [T.Additive]
  (a : A ⋙ S ≅ S) (b : B ⋙ T ≅ T) (s : S ⟶ P ⋙ T) (t : S ⟶ Q ⋙ T) (d : A ⋙ Q ⟶ P ⋙ B)

theorem derivedRestrictionSquare
    (square : a.hom ≫ s =
      (Functor.whiskerLeft A t) ≫ (Functor.whiskerRight d T) ≫ Functor.whiskerLeft P b.hom)
    (n : ℕ) (M : C) :
    (exactPrecompRightDerivedIso A S n).hom.app M ≫
      (a.hom.rightDerived n).app M ≫ (s.rightDerived n).app M ≫
      (exactPrecompRightDerivedIso P T n).inv.app M =
    (t.rightDerived n).app (A.obj M) ≫ (exactPrecompRightDerivedIso Q T n).inv.app (A.obj M) ≫
      (T.rightDerived n).map (d.app M) ≫ (exactPrecompRightDerivedIso B T n).hom.app (P.obj M) ≫
      (b.hom.rightDerived n).app (P.obj M) := by
  have hs := congrArg (fun e => (e.rightDerived n).app M) square
  simp only [NatTrans.rightDerived_comp,NatTrans.comp_app] at hs
  have left := exactPrecompRightDerivedIso_naturality_post A S (Q ⋙ T) t n M
  have mid := exactPrecompRightDerivedIso_naturality_functor (A ⋙ Q) (P ⋙ B) T d n M
  have right := exactPrecompRightDerivedIso_naturality_post P (B ⋙ T) T b.hom n M
  have c₁ := exactPrecompRightDerivedIso_comp_hom_app A Q T M n
  have c₂ := exactPrecompRightDerivedIso_comp_hom_app P B T M n
  apply (cancel_mono ((exactPrecompRightDerivedIso P T n).hom.app M)).mp
  simp only [Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
  rw [hs,← Category.assoc,← left,Category.assoc]
  rw [right]
  rw [← c₁,← c₂] at mid
  have m := congrArg (fun z => (exactPrecompRightDerivedIso Q T n).inv.app (A.obj M) ≫ z) mid
  simp only [Category.assoc,Iso.inv_hom_id_app_assoc] at m
  rw [← Category.assoc ((exactPrecompRightDerivedIso A (Q ⋙ T) n).hom.app M)]
  rw [← m]
  simp only [Category.assoc]

end Katz.FiniteCompact
