/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RightDerivedAdditive
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

/-! Right derivation commutes with postcomposition by an exact functor. -/
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] [G.PreservesHomology]

noncomputable def exactFunctorHomologyIso (n : ℕ) :
    G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙ HomologicalComplex.homologyFunctor E _ n ≅
      HomologicalComplex.homologyFunctor D _ n ⋙ G :=
  NatIso.ofComponents (fun M => (M.sc n).mapHomologyIso G) (by
    intro M N f
    exact ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℕ) n).map f) G)

noncomputable def rightDerivedExactPostcompObjIso (n : ℕ) (X : C) :
    ((F ⋙ G).rightDerived n).obj X ≅ G.obj ((F.rightDerived n).obj X) :=
  (injectiveResolution X).isoRightDerivedObj (F ⋙ G) n ≪≫
    (exactFunctorHomologyIso G n).app ((F.mapHomologicalComplex _).obj (injectiveResolution X).cocomplex) ≪≫
    G.mapIso ((injectiveResolution X).isoRightDerivedObj F n).symm

noncomputable def rightDerivedExactPostcompIso (n : ℕ) :
    (F ⋙ G).rightDerived n ≅ F.rightDerived n ⋙ G :=
  NatIso.ofComponents (rightDerivedExactPostcompObjIso F G n) (by
    intro X Y f
    let I := injectiveResolution X
    let J := injectiveResolution Y
    let φ := InjectiveResolution.desc f J I
    have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
      simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
        congrArg (fun k => k.f 0) (InjectiveResolution.desc_commutes f J I)
    dsimp only [rightDerivedExactPostcompObjIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.comp_map]
    simp only [Category.assoc]
    rw [← Category.assoc,
      InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ (F ⋙ G) n]
    simp only [Category.assoc]
    congr 1
    rw [← G.map_comp,
      InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ hφ F n,
      G.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (exactFunctorHomologyIso G n).hom.naturality ((F.mapHomologicalComplex _).map φ))

noncomputable def rightDerivedNatIso {F' : C ⥤ D} [F'.Additive]
    (e : F ≅ F') (n : ℕ) : F.rightDerived n ≅ F'.rightDerived n where
  hom := e.hom.rightDerived n
  inv := e.inv.rightDerived n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]

end Ladic
