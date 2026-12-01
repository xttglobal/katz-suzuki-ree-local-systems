/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DerivedCoefficientForgetResolution
public import Ladic.RightDerivedExactPostcompNaturality
public import Ladic.ExactPrecompDerivedComposition
public import Ladic.ExactPrecompDerivedNaturality
public import Ladic.ExactPrecompDerivedPostNaturality

/-! A commuting ordinary coefficient-forget/direct-image square induces
the square for the derived comparisons. This is the specific categorical
diagram underlying the original scheme action. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem derivedForget_inv_square
    {C : Type*} [Category* C] {A B D E : C}
    (p : A ≅ B) (q : D ≅ E) (f : A ⟶ D) (g : B ⟶ E)
    (h : f ≫ q.hom = p.hom ≫ g) : p.inv ≫ f = g ≫ q.inv := by
  apply (cancel_mono q.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  simp only [Iso.inv_hom_id_assoc]

variable {A B C D M N : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* M] [Category* N]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian M] [Abelian N]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (P : A ⥤ B) [P.Additive] [P.PreservesHomology] [P.PreservesInjectiveObjects]
  (Q : C ⥤ D) [Q.Additive] [Q.PreservesHomology] [Q.PreservesInjectiveObjects]
  (U : A ⥤ C) [U.Additive] [U.PreservesHomology] [U.PreservesInjectiveObjects]
  (W : B ⥤ D) [W.Additive] [W.PreservesHomology] [W.PreservesInjectiveObjects]
  (G : A ⥤ M) [G.Additive] (H : B ⥤ M) [H.Additive]
  (S : C ⥤ N) [S.Additive] (T : D ⥤ N) [T.Additive]
  (V : M ⥤ N) [V.Additive] [V.PreservesHomology]
  (eX : G ⋙ V ≅ U ⋙ S) (eY : H ⋙ V ≅ W ⋙ T)
  (δ : P ⋙ W ≅ U ⋙ Q) (γ : P ⋙ H ≅ G) (ζ : Q ⋙ T ≅ S)

theorem derivedCoefficientForgetComparison_transport
    (h : Functor.whiskerRight γ.hom V ≫ eX.hom =
      Functor.whiskerLeft P eY.hom ≫
        Functor.whiskerRight δ.hom T ≫ Functor.whiskerLeft U ζ.hom)
    (n : ℕ) (X : A) :
    V.map ((exactPrecompRightDerivedIso P H n).hom.app X ≫
        (γ.hom.rightDerived n).app X) ≫
      (derivedCoefficientForgetComparison U G S V eX n).hom.app X =
    (derivedCoefficientForgetComparison W H T V eY n).hom.app (P.obj X) ≫
      (T.rightDerived n).map (δ.hom.app X) ≫
      (exactPrecompRightDerivedIso Q T n).hom.app (U.obj X) ≫
      (ζ.hom.rightDerived n).app (U.obj X) := by
  have hγ := derivedForget_inv_square
    ((rightDerivedExactPostcompIso (P ⋙ H) V n).app X)
    ((rightDerivedExactPostcompIso G V n).app X)
    (((Functor.whiskerRight γ.hom V).rightDerived n).app X)
    (V.map ((γ.hom.rightDerived n).app X))
    (rightDerivedExactPostcompIso_naturality (P ⋙ H) G V γ.hom n X)
  have hP := derivedForget_inv_square
    ((rightDerivedExactPostcompIso H V n).app (P.obj X))
    ((rightDerivedExactPostcompIso (P ⋙ H) V n).app X)
    ((exactPrecompRightDerivedIso P (H ⋙ V) n).hom.app X)
    (V.map ((exactPrecompRightDerivedIso P H n).hom.app X))
    (exactPrecompRightDerivedIso_exactPostcomp P H V n X)
  have hζ := derivedForget_inv_square
    ((exactPrecompRightDerivedIso U (Q ⋙ T) n).app X)
    ((exactPrecompRightDerivedIso U S n).app X)
    ((ζ.hom.rightDerived n).app (U.obj X))
    (((Functor.whiskerLeft U ζ.hom).rightDerived n).app X)
    (exactPrecompRightDerivedIso_naturality_post U (Q ⋙ T) S ζ.hom n X)
  have hδ := derivedForget_inv_square
    ((exactPrecompRightDerivedIso (P ⋙ W) T n).app X)
    ((exactPrecompRightDerivedIso (U ⋙ Q) T n).app X)
    ((T.rightDerived n).map (δ.hom.app X))
    (((Functor.whiskerRight δ.hom T).rightDerived n).app X)
    (exactPrecompRightDerivedIso_naturality_functor
      (P ⋙ W) (U ⋙ Q) T δ.hom n X)
  have hUQ : (exactPrecompRightDerivedIso U (Q ⋙ T) n).inv.app X =
      (exactPrecompRightDerivedIso (U ⋙ Q) T n).inv.app X ≫
        (exactPrecompRightDerivedIso Q T n).hom.app (U.obj X) := by
    have hc := exactPrecompRightDerivedIso_comp_hom_app U Q T X n
    apply (cancel_epi ((exactPrecompRightDerivedIso (U ⋙ Q) T n).hom.app X)).mp
    calc
      _ = (exactPrecompRightDerivedIso Q T n).hom.app (U.obj X) := by
        have he := congrArg (fun y => y ≫
          (exactPrecompRightDerivedIso U (Q ⋙ T) n).inv.app X) hc.symm
        simp only [Category.assoc, Iso.hom_inv_id_app] at he
        dsimp only [Functor.comp_obj] at he ⊢
        exact he.trans (Category.comp_id _)
      _ = _ := by
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  have hPW : (exactPrecompRightDerivedIso P (W ⋙ T) n).hom.app X ≫
      (exactPrecompRightDerivedIso (P ⋙ W) T n).inv.app X =
      (exactPrecompRightDerivedIso W T n).inv.app (P.obj X) := by
    have hc := exactPrecompRightDerivedIso_comp_hom_app P W T X n
    apply (cancel_epi ((exactPrecompRightDerivedIso W T n).hom.app (P.obj X))).mp
    calc
      _ = 𝟙 _ := by
        have he := congrArg (fun y => y ≫
          (exactPrecompRightDerivedIso (P ⋙ W) T n).inv.app X) hc
        simp only [Category.assoc, Iso.hom_inv_id_app] at he
        change (exactPrecompRightDerivedIso W T n).hom.app (P.obj X) ≫
          (exactPrecompRightDerivedIso P (W ⋙ T) n).hom.app X ≫
          (exactPrecompRightDerivedIso (P ⋙ W) T n).inv.app X =
          𝟙 ((T.rightDerived n).obj (W.obj (P.obj X))) at he
        exact he
      _ = _ := (Iso.hom_inv_id_app _ _).symm
  have hOrd : ((Functor.whiskerRight γ.hom V).rightDerived n).app X ≫
      (eX.hom.rightDerived n).app X =
      ((Functor.whiskerLeft P eY.hom).rightDerived n).app X ≫
        ((Functor.whiskerRight δ.hom T).rightDerived n).app X ≫
        ((Functor.whiskerLeft U ζ.hom).rightDerived n).app X := by
    have hh := congrArg (fun k => (k.rightDerived n).app X) h
    simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using hh
  have hPost := exactPrecompRightDerivedIso_naturality_post
    P (H ⋙ V) (W ⋙ T) eY.hom n X
  dsimp only [Iso.app, Functor.comp_obj] at hγ hP hζ hδ
  let p := V.map ((exactPrecompRightDerivedIso P H n).hom.app X)
  let r := V.map ((γ.hom.rightDerived n).app X)
  let a := (rightDerivedExactPostcompIso H V n).inv.app (P.obj X)
  let t := (rightDerivedExactPostcompIso (P ⋙ H) V n).inv.app X
  let g := (rightDerivedExactPostcompIso G V n).inv.app X
  let b := (exactPrecompRightDerivedIso P (H ⋙ V) n).hom.app X
  let c := ((Functor.whiskerRight γ.hom V).rightDerived n).app X
  let d := (eX.hom.rightDerived n).app X
  let e := (exactPrecompRightDerivedIso U S n).inv.app X
  let f := ((Functor.whiskerLeft P eY.hom).rightDerived n).app X
  let j := ((Functor.whiskerRight δ.hom T).rightDerived n).app X
  let l := ((Functor.whiskerLeft U ζ.hom).rightDerived n).app X
  let m := (eY.hom.rightDerived n).app (P.obj X)
  let o := (exactPrecompRightDerivedIso P (W ⋙ T) n).hom.app X
  let q := (exactPrecompRightDerivedIso U (Q ⋙ T) n).inv.app X
  let z := (ζ.hom.rightDerived n).app (U.obj X)
  let u := (exactPrecompRightDerivedIso (U ⋙ Q) T n).inv.app X
  let v := (exactPrecompRightDerivedIso Q T n).hom.app (U.obj X)
  let k := (exactPrecompRightDerivedIso (P ⋙ W) T n).inv.app X
  let w := (T.rightDerived n).map (δ.hom.app X)
  let x := (exactPrecompRightDerivedIso W T n).inv.app (P.obj X)
  dsimp only [derivedCoefficientForgetComparison, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, NatIso.ofComponents_hom_app, rightDerivedNatIso]
  rw [V.map_comp]
  change (p ≫ r) ≫ g ≫ d ≫ e = (a ≫ m ≫ x) ≫ w ≫ v ≫ z
  simp only [Category.assoc]
  calc
    _ = p ≫ t ≫ c ≫ d ≫ e := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => p ≫ y ≫ d ≫ e) hγ.symm
    _ = a ≫ b ≫ c ≫ d ≫ e := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => y ≫ c ≫ d ≫ e) hP.symm
    _ = a ≫ b ≫ f ≫ j ≫ l ≫ e := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => a ≫ b ≫ y ≫ e) hOrd
    _ = a ≫ m ≫ o ≫ j ≫ l ≫ e := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => a ≫ y ≫ j ≫ l ≫ e) hPost.symm
    _ = a ≫ m ≫ o ≫ j ≫ q ≫ z := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => a ≫ m ≫ o ≫ j ≫ y) hζ.symm
    _ = a ≫ m ≫ o ≫ j ≫ u ≫ v ≫ z := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => a ≫ m ≫ o ≫ j ≫ y ≫ z) hUQ
    _ = a ≫ m ≫ o ≫ k ≫ w ≫ v ≫ z := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => a ≫ m ≫ o ≫ y ≫ v ≫ z) hδ.symm
    _ = a ≫ m ≫ x ≫ w ≫ v ≫ z := by
      simpa only [p, r, a, t, g, b, c, d, e, f, j, l, m, o, q, z, u, v, k, w, x,
        Iso.app_inv, Functor.comp_obj, Category.assoc] using congrArg (fun y => a ≫ m ≫ y ≫ w ≫ v ≫ z) hPW

end Ladic
