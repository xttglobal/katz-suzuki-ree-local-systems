/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiTensorSections
public import Ladic.NativeRankOneTrivializations

/-! The sheaf-tensor morphism induced by the structural pro-etale
pairing, using the universal property of tensor sheafification. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable (X : Scheme.{u})
  (P Q T : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
  (b : moduleTensor (R := (largeProetaleStructureRing X).obj)
    (proetaleTorsorAssociatedLine X P) (proetaleTorsorAssociatedLine X Q) ⟶
      proetaleTorsorAssociatedLine X T)

def gmTorsorZariskiTensorPresheafMap :
    PresheafOfModules.Monoidal.tensorObj (R := X.sheaf.obj)
      (gmTorsorZariskiModule X P).val (gmTorsorZariskiModule X Q).val ⟶
      (gmTorsorZariskiModule X T).val where
  app U := ModuleCat.ofHom
    (X := (PresheafOfModules.Monoidal.tensorObj (R := X.sheaf.obj)
      (gmTorsorZariskiModule X P).val (gmTorsorZariskiModule X Q).val).obj U)
    (Y := (gmTorsorZariskiModule X T).val.obj U)
    (TensorProduct.lift (gmTorsorZariskiTensorBilinear X P Q T b U.unop))
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change gmTorsorZariskiTensorBilinear X P Q T b V.unop
      ((gmTorsorZariskiModule X P).val.map f m)
      ((gmTorsorZariskiModule X Q).val.map f n) =
      (gmTorsorZariskiModule X T).val.map f
        (gmTorsorZariskiTensorBilinear X P Q T b U.unop m n)
    exact (gmTorsorZariskiTensorBilinear_naturality X P Q T b f.unop m n).symm

def gmTorsorZariskiTensorMap :
    moduleTensor (R := X.sheaf.obj) (gmTorsorZariskiModule X P) (gmTorsorZariskiModule X Q) ⟶
      gmTorsorZariskiModule X T :=
  (moduleTensorHomEquiv (R := X.sheaf.obj) _ _ _).symm
    (gmTorsorZariskiTensorPresheafMap X P Q T b)

theorem gmTorsorZariskiTensorMap_tmul (U : X.Opens)
    (m : (gmTorsorZariskiModule X P).val.obj (op U))
    (n : (gmTorsorZariskiModule X Q).val.obj (op U)) :
    (gmTorsorZariskiTensorMap X P Q T b).val.app (op U)
      (moduleLineTensorSection.{u,u} X.sheaf (gmTorsorZariskiModule X P)
        (gmTorsorZariskiModule X Q) (op U) m n) =
      gmTorsorZariskiTensorBilinear X P Q T b U m n := by
  have h := congrArg (fun k => k.app (op U))
    (moduleTensorUnit_desc (R := X.sheaf.obj)
      (gmTorsorZariskiModule X P) (gmTorsorZariskiModule X Q)
      (gmTorsorZariskiModule X T) (gmTorsorZariskiTensorPresheafMap X P Q T b))
  exact ConcreteCategory.congr_hom h (m ⊗ₜ[Γ(X, U)] n)

end Ladic
