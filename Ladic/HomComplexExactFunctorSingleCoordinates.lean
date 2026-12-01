/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexPrecomposition
public import Ladic.HomComplexAdditiveFunctorMap

/-! Single-source Homcomplex coordinates carry the
exact-functor/source-precomposition cochain map to ordinary Hom transport
f ↦ a ≫ F.map f. This computes the cochain map; it does not define a
higher comparison by conjugating Ext equivalences. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex CochainComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : C} {A' : D} (a : A' ⟶ F.obj A)
  (K : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def homComplexExactFunctorSingleMap :
    HomComplex ((singleFunctor C 0).obj A) K ⟶
      HomComplex ((singleFunctor D 0).obj A')
        ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
  homComplexAdditiveFunctorMap F ((singleFunctor C 0).obj A) K ≫
    homComplexPrecomp
      ((singleFunctor D 0).map a ≫
        (singleMapHomologicalComplex F (.up ℤ) 0).inv.app A)
      ((F.mapHomologicalComplex (.up ℤ)).obj K)

theorem homComplexExactFunctorSingleMap_coordinate
    (n : ℤ) (α : HomComplex.Cochain ((singleFunctor C 0).obj A) K n) :
    HomComplex.Cochain.fromSingleEquiv (zero_add n)
        ((homComplexExactFunctorSingleMap F a K).f n α) =
      a ≫ F.map (HomComplex.Cochain.fromSingleEquiv (zero_add n) α) := by
  simp only [homComplexExactFunctorSingleMap, comp_f, AddCommGrpCat.comp_apply,
    homComplexAdditiveFunctorMap_apply]
  dsimp only [homComplexPrecomp, CochainComplex.singleFunctor,
    CochainComplex.singleFunctors]
  change (singleObjXSelf (.up ℤ) 0 A').inv ≫
      ((HomComplex.Cochain.ofHom
        ((single D (.up ℤ) 0).map a ≫
          (singleMapHomologicalComplex F (.up ℤ) 0).inv.app A)).comp
        (α.map F) (zero_add n)).v 0 n (zero_add n) =
    a ≫ F.map ((singleObjXSelf (.up ℤ) 0 A).inv ≫ α.v 0 n (zero_add n))
  rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.map_v]
  rw [comp_f, single_map_f_self, singleMapHomologicalComplex_inv_app_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, F.map_comp]

end Ladic
