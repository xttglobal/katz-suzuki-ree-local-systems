/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexPostcomposition
public import Ladic.ComplexExtendNaturality

/-! The extended single-source Hom complex computes ordinary covariant
Hom cohomology naturally in coefficient complexes. -/
@[expose] public noncomputable section
universe v u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CochainComplex HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] [Abelian C]

def extendedCoyonedaHomologyIso (X : C) (K : CochainComplex C ℕ) (n : ℕ) :
    (HomComplex ((CochainComplex.singleFunctor C 0).obj X)
      (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≅
    (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  (homologyFunctor _ (.up ℤ) (n : ℤ)).mapIso
    (homComplexSingleCoyonedaIso X (K.extend ComplexShape.embeddingUpNat)) ≪≫
  (homologyFunctor _ (.up ℤ) (n : ℤ)).mapIso
    (mapComplexExtendIso (preadditiveCoyoneda.obj (op X)) K ComplexShape.embeddingUpNat) ≪≫
  (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl

theorem extendedCoyonedaHomologyIso_naturality (X : C) {K L : CochainComplex C ℕ}
    (φ : K ⟶ L) (n : ℕ) :
    homologyMap (homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X)
      (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) ≫
        (extendedCoyonedaHomologyIso X L n).hom =
    (extendedCoyonedaHomologyIso X K n).hom ≫
      homologyMap (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℕ)).map φ) n := by
  let F := preadditiveCoyoneda.obj (op X)
  let H := homologyFunctor AddCommGrpCat (.up ℤ) (n : ℤ)
  let a := homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X)
    (extendMap φ ComplexShape.embeddingUpNat)
  let b := (F.mapHomologicalComplex (.up ℤ)).map (extendMap φ ComplexShape.embeddingUpNat)
  let c := extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) ComplexShape.embeddingUpNat
  let d := homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ) n
  let e₁K := homComplexSingleCoyonedaIso X (K.extend ComplexShape.embeddingUpNat)
  let e₁L := homComplexSingleCoyonedaIso X (L.extend ComplexShape.embeddingUpNat)
  let e₂K := mapComplexExtendIso F K ComplexShape.embeddingUpNat
  let e₂L := mapComplexExtendIso F L ComplexShape.embeddingUpNat
  let e₃K := ((F.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  let e₃L := ((F.mapHomologicalComplex (.up ℕ)).obj L).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  have h₁ : H.map a ≫ H.map e₁L.hom = H.map e₁K.hom ≫ H.map b :=
    (H.map_comp a e₁L.hom).symm.trans
      ((congrArg H.map (homComplexSingleCoyonedaIso_naturality
        (extendMap φ ComplexShape.embeddingUpNat) X)).trans (H.map_comp e₁K.hom b))
  have h₂ : H.map b ≫ H.map e₂L.hom = H.map e₂K.hom ≫ H.map c :=
    (H.map_comp b e₂L.hom).symm.trans
      ((congrArg H.map (mapComplexExtendIso_naturality F φ ComplexShape.embeddingUpNat)).trans
        (H.map_comp e₂K.hom c))
  have h₃ : H.map c ≫ e₃L.hom = e₃K.hom ≫ d :=
    extendHomologyIso_hom_naturality ((F.mapHomologicalComplex (.up ℕ)).map φ)
      ComplexShape.embeddingUpNat (j := n) rfl
  change H.map a ≫ (H.map e₁L.hom ≫ H.map e₂L.hom ≫ e₃L.hom) =
    (H.map e₁K.hom ≫ H.map e₂K.hom ≫ e₃K.hom) ≫ d
  simp only [Category.assoc]
  calc
    _ = H.map e₁K.hom ≫ H.map b ≫ H.map e₂L.hom ≫ e₃L.hom := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ H.map e₂L.hom ≫ e₃L.hom) h₁
    _ = H.map e₁K.hom ≫ H.map e₂K.hom ≫ H.map c ≫ e₃L.hom := by
      simpa only [Category.assoc] using congrArg (fun f => H.map e₁K.hom ≫ f ≫ e₃L.hom) h₂
    _ = _ := congrArg (fun f => H.map e₁K.hom ≫ H.map e₂K.hom ≫ f) h₃

theorem extendedCoyonedaHomologyIso_apply_naturality (X : C)
    {K L : CochainComplex C ℕ} (φ : K ⟶ L) (n : ℕ)
    (x : (HomComplex ((CochainComplex.singleFunctor C 0).obj X)
      (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ)) :
    (extendedCoyonedaHomologyIso X L n).hom
      (homologyMap (homComplexPostcomp ((CochainComplex.singleFunctor C 0).obj X)
        (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) x) =
    homologyMap (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (.up ℕ)).map φ) n
      ((extendedCoyonedaHomologyIso X K n).hom x) :=
  ConcreteCategory.congr_hom (extendedCoyonedaHomologyIso_naturality X φ n) x

end Ladic
