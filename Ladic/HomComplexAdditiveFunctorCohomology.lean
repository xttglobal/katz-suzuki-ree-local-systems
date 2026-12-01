/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexAdditiveFunctorMap
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-! The additive-functor Homcomplex map sends cocycles and boundaries to
cocycles and boundaries. Its map on the homology is the resulting
cohomology-class map. These are concrete cross-category maps, without an
Ext comparison assumption. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def homComplexAdditiveFunctorCocycle (n : ℤ) :
    HomComplex.Cocycle K L n →+
      HomComplex.Cocycle ((F.mapHomologicalComplex _).obj K)
        ((F.mapHomologicalComplex _).obj L) n where
  toFun z := HomComplex.Cocycle.mk ((z : HomComplex.Cochain K L n).map F)
    (n+1) rfl (by
      rw [HomComplex.δ_map, HomComplex.Cocycle.δ_eq_zero,
        HomComplex.Cochain.map_zero])
  map_zero' := by
    apply HomComplex.Cocycle.ext
    exact HomComplex.Cochain.map_zero K L n F
  map_add' z w := by
    apply HomComplex.Cocycle.ext
    exact HomComplex.Cochain.map_add (z : HomComplex.Cochain K L n)
      (w : HomComplex.Cochain K L n) F

def homComplexAdditiveFunctorCohomologyClass (n : ℤ) :
    HomComplex.CohomologyClass K L n →+
      HomComplex.CohomologyClass ((F.mapHomologicalComplex _).obj K)
        ((F.mapHomologicalComplex _).obj L) n :=
  HomComplex.CohomologyClass.descAddMonoidHom
    ((HomComplex.CohomologyClass.mkAddMonoidHom _ _ n).comp
      (homComplexAdditiveFunctorCocycle F K L n)) (by
        rintro z ⟨m, hm, β, hβ⟩
        change HomComplex.CohomologyClass.mk
          (homComplexAdditiveFunctorCocycle F K L n z) = 0
        rw [HomComplex.CohomologyClass.mk_eq_zero_iff]
        refine ⟨m, hm, β.map F, ?_⟩
        rw [HomComplex.δ_map, hβ]
        rfl)

theorem homComplexAdditiveFunctorCohomologyClass_mk
    (n : ℤ) (z : HomComplex.Cocycle K L n) :
    homComplexAdditiveFunctorCohomologyClass F K L n
        (HomComplex.CohomologyClass.mk z) =
      HomComplex.CohomologyClass.mk (homComplexAdditiveFunctorCocycle F K L n z) := rfl

def homComplexAdditiveFunctorLeftHomologyMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor AddCommGrpCat (.up ℤ) n).map
        (homComplexAdditiveFunctorMap F K L))
      (HomComplex.leftHomologyData K L n)
      (HomComplex.leftHomologyData ((F.mapHomologicalComplex _).obj K)
        ((F.mapHomologicalComplex _).obj L) n) where
  φK := AddCommGrpCat.ofHom (homComplexAdditiveFunctorCocycle F K L n)
  φH := AddCommGrpCat.ofHom (homComplexAdditiveFunctorCohomologyClass F K L n)
  commi := by ext z; rfl
  commf' := by
    apply (cancel_mono (HomComplex.leftHomologyData
      ((F.mapHomologicalComplex _).obj K) ((F.mapHomologicalComplex _).obj L) n).i).mp
    have hi : AddCommGrpCat.ofHom (homComplexAdditiveFunctorCocycle F K L n) ≫
        (HomComplex.leftHomologyData ((F.mapHomologicalComplex _).obj K)
          ((F.mapHomologicalComplex _).obj L) n).i =
      (HomComplex.leftHomologyData K L n).i ≫
        (homComplexAdditiveFunctorMap F K L).f n := by
      ext z
      rfl
    rw [Category.assoc, hi, ← Category.assoc, ShortComplex.LeftHomologyData.f'_i,
      Category.assoc, ShortComplex.LeftHomologyData.f'_i]
    exact ((shortComplexFunctor AddCommGrpCat (.up ℤ) n).map
      (homComplexAdditiveFunctorMap F K L)).comm₁₂.symm
  commπ := by ext z; rfl

theorem homComplexHomologyAddEquiv_additiveFunctor
    (n : ℤ) (x : (HomComplex K L).homology n) :
    HomComplex.homologyAddEquiv ((F.mapHomologicalComplex _).obj K)
        ((F.mapHomologicalComplex _).obj L) n
        (homologyMap (homComplexAdditiveFunctorMap F K L) n x) =
      homComplexAdditiveFunctorCohomologyClass F K L n
        (HomComplex.homologyAddEquiv K L n x) :=
  ConcreteCategory.congr_hom
    (homComplexAdditiveFunctorLeftHomologyMapData F K L n).homologyMap_comm x

end Ladic
