/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Applying an additive functor to every component gives the map
between the two Hom complexes. Mathlib's cochain-map differential
identity proves this is a cochain-complex morphism. This is the concrete
cross-category map needed for the Ext/derived-action comparison, before
localization and injective-resolution transport. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def homComplexAdditiveFunctorMap :
    HomComplex K L ⟶
      HomComplex ((F.mapHomologicalComplex _).obj K)
        ((F.mapHomologicalComplex _).obj L) where
  f n := AddCommGrpCat.ofHom
    { toFun z := z.map F
      map_zero' := HomComplex.Cochain.map_zero K L n F
      map_add' z w := HomComplex.Cochain.map_add z w F }
  comm' i j _ := by
    ext z
    change HomComplex.δ i j (z.map F) = (HomComplex.δ i j z).map F
    simp only [HomComplex.δ_map]

theorem homComplexAdditiveFunctorMap_apply
    (n : ℤ) (z : HomComplex.Cochain K L n) :
    (homComplexAdditiveFunctorMap F K L).f n z = z.map F := rfl

theorem homComplexAdditiveFunctorMap_ofHom (f : K ⟶ L) :
    (homComplexAdditiveFunctorMap F K L).f 0 (HomComplex.Cochain.ofHom f) =
      HomComplex.Cochain.ofHom ((F.mapHomologicalComplex _).map f) :=
  HomComplex.Cochain.map_ofHom K L f F

end Ladic
