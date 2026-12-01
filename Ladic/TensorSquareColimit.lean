/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.CommAlgCat.Monoidal

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- The tensor square, viewed as the coproduct of an algebra with itself. -/
def tensorSquare : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R where
  obj A := CommAlgCat.of R (A ⊗[R] A)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom f.hom)
  map_id _ := CommAlgCat.hom_ext Algebra.TensorProduct.map_id
  map_comp _ _ := CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp _ _ _ _)

def tensorSquareLeft : 𝟭 (CommAlgCat.{u} R) ⟶ tensorSquare R where
  app A := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  naturality := by
    intro A B f
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeLeft f.hom f.hom).symm

def tensorSquareRight : 𝟭 (CommAlgCat.{u} R) ⟶ tensorSquare R where
  app A := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  naturality := by
    intro A B f
    exact CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight f.hom f.hom).symm

def tensorSquareMultiply : tensorSquare R ⟶ 𝟭 (CommAlgCat.{u} R) where
  app A := CommAlgCat.ofHom (Algebra.TensorProduct.lmul' R (S := A))
  naturality := by
    intro A B f
    apply CommAlgCat.hom_ext
    change (Algebra.TensorProduct.lmul' R (S := B)).comp
      (Algebra.TensorProduct.map f.hom f.hom) =
      f.hom.comp (Algebra.TensorProduct.lmul' R (S := A))
    ext <;> simp

variable {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R)

/-- A cocone on tensor squares restricts along either tensor-factor inclusion. -/
def tensorSquareRestrict (a : 𝟭 (CommAlgCat.{u} R) ⟶ tensorSquare R)
    (s : Cocone (F ⋙ tensorSquare R)) : Cocone F where
  pt := s.pt
  ι :=
    { app := fun j => a.app (F.obj j) ≫ s.ι.app j
      naturality := by
        intro i j f
        change F.map f ≫ (a.app (F.obj j) ≫ s.ι.app j) =
          (a.app (F.obj i) ≫ s.ι.app i) ≫ 𝟙 s.pt
        erw [Category.comp_id, ← Category.assoc, a.naturality (F.map f),
          Category.assoc, s.w f] }

/-- Tensor squares preserve colimits because tensor products are coproducts here. -/
noncomputable def tensorSquareIsColimit (c : Cocone F) (hc : IsColimit c) :
    IsColimit ((tensorSquare R).mapCocone c) := by
  let hl := fun s => hc.desc (tensorSquareRestrict R F (tensorSquareLeft R) s)
  let hr := fun s => hc.desc (tensorSquareRestrict R F (tensorSquareRight R) s)
  let hB := CommAlgCat.binaryCofanIsColimit c.pt c.pt
  let desc := fun s => BinaryCofan.IsColimit.desc hB (hl s) (hr s)
  have hleft (s) : (tensorSquareLeft R).app c.pt ≫ desc s = hl s :=
    BinaryCofan.IsColimit.inl_desc hB _ _
  have hright (s) : (tensorSquareRight R).app c.pt ≫ desc s = hr s :=
    BinaryCofan.IsColimit.inr_desc hB _ _
  refine { desc := desc, fac := ?_, uniq := ?_ }
  · intro s j
    apply BinaryCofan.IsColimit.hom_ext
      (CommAlgCat.binaryCofanIsColimit (F.obj j) (F.obj j))
    · change (tensorSquareLeft R).app (F.obj j) ≫
        ((tensorSquare R).map (c.ι.app j) ≫ desc s) =
          (tensorSquareLeft R).app (F.obj j) ≫ s.ι.app j
      erw [← Category.assoc, ← (tensorSquareLeft R).naturality (c.ι.app j),
        Category.assoc, hleft s]
      exact hc.fac _ j
    · change (tensorSquareRight R).app (F.obj j) ≫
        ((tensorSquare R).map (c.ι.app j) ≫ desc s) =
          (tensorSquareRight R).app (F.obj j) ≫ s.ι.app j
      erw [← Category.assoc, ← (tensorSquareRight R).naturality (c.ι.app j),
        Category.assoc, hright s]
      exact hc.fac _ j
  · intro s m hm
    apply BinaryCofan.IsColimit.hom_ext hB
    · change (tensorSquareLeft R).app c.pt ≫ m = (tensorSquareLeft R).app c.pt ≫ desc s
      erw [hleft s]
      refine hc.uniq (tensorSquareRestrict R F (tensorSquareLeft R) s)
        ((tensorSquareLeft R).app c.pt ≫ m) ?_
      intro j
      change c.ι.app j ≫ ((tensorSquareLeft R).app c.pt ≫ m) =
        (tensorSquareLeft R).app (F.obj j) ≫ s.ι.app j
      erw [← Category.assoc, (tensorSquareLeft R).naturality (c.ι.app j), Category.assoc]
      exact congrArg ((tensorSquareLeft R).app (F.obj j) ≫ ·) (hm j)
    · change (tensorSquareRight R).app c.pt ≫ m = (tensorSquareRight R).app c.pt ≫ desc s
      erw [hright s]
      refine hc.uniq (tensorSquareRestrict R F (tensorSquareRight R) s)
        ((tensorSquareRight R).app c.pt ≫ m) ?_
      intro j
      change c.ι.app j ≫ ((tensorSquareRight R).app c.pt ≫ m) =
        (tensorSquareRight R).app (F.obj j) ≫ s.ι.app j
      erw [← Category.assoc, (tensorSquareRight R).naturality (c.ι.app j), Category.assoc]
      exact congrArg ((tensorSquareRight R).app (F.obj j) ≫ ·) (hm j)

end Ladic
