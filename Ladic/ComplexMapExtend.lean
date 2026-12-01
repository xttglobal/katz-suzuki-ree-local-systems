/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Additive

@[expose] public section
open CategoryTheory Limits HomologicalComplex
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c)

noncomputable def mapExtendComponentIso (i : Option ι) :
    F.obj (extend.X K i) ≅ extend.X ((F.mapHomologicalComplex c).obj K) i :=
  match i with
  | none => F.mapZeroObject
  | some _ => Iso.refl _

theorem mapExtendComponentIso_comm (i j : Option ι) :
    F.map (extend.d K i j) ≫ (mapExtendComponentIso F K j).hom =
      (mapExtendComponentIso F K i).hom ≫ extend.d ((F.mapHomologicalComplex c).obj K) i j := by
  cases i with
  | none =>
    change F.map (0 : (0 : C) ⟶ extend.X K j) ≫ _ = _ ≫ 0
    rw [Functor.map_zero, zero_comp, comp_zero]
  | some i =>
    cases j with
    | none =>
      change F.map (0 : K.X i ⟶ (0 : C)) ≫ _ = 𝟙 _ ≫ 0
      rw [Functor.map_zero, zero_comp, comp_zero]
    | some j =>
      change F.map (K.d i j) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (K.d i j)
      rw [Category.comp_id, Category.id_comp]

noncomputable def mapComplexExtendIso (e : c.Embedding c') :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (fun i => mapExtendComponentIso F K (e.r i))
    (fun i j _ => (mapExtendComponentIso_comm F K (e.r i) (e.r j)).symm)
end Ladic
