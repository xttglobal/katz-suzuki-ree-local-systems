/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.BilinearSectionTransport
public import Ladic.GmTorsorZariskiFrames
public import Ladic.ModuleTensorLineFrames

/-! The bilinear pairing obtained from a pro-etale tensor map. Its
normalization and restrictions retain the proved section maps. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})
  (P Q T : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
  (b : moduleTensor (R := (largeProetaleStructureRing X).obj)
    (proetaleTorsorAssociatedLine X P) (proetaleTorsorAssociatedLine X Q) ⟶
      proetaleTorsorAssociatedLine X T)

def gmTorsorZariskiTensorBilinear (U : X.Opens) :
    (gmTorsorZariskiModule X P).val.obj (op U) →ₗ[Γ(X, U)]
      (gmTorsorZariskiModule X Q).val.obj (op U) →ₗ[Γ(X, U)]
        (gmTorsorZariskiModule X T).val.obj (op U) := by
  let V := op (ProEt.mk U.ι)
  let S := (largeProetaleStructureRing X).obj.obj V
  let A := (proetaleTorsorAssociatedLine X P).val.obj V
  let B := (proetaleTorsorAssociatedLine X Q).val.obj V
  let C := (proetaleTorsorAssociatedLine X T).val.obj V
  let a : Γ(X, U) →+* S := (proetaleZariskiNativeCoefficientMap X).app (op U)
  let eA : (gmTorsorZariskiModule X P).val.obj (op U) ≃+ A :=
    (gmTorsorZariskiSectionEquiv X P U).toAddEquiv
  let eB : (gmTorsorZariskiModule X Q).val.obj (op U) ≃+ B :=
    (gmTorsorZariskiSectionEquiv X Q U).toAddEquiv
  let eC : (gmTorsorZariskiModule X T).val.obj (op U) ≃+ C :=
    (gmTorsorZariskiSectionEquiv X T U).toAddEquiv
  let k : A ⊗[S] B →ₗ[S] C := (b.val.app V).hom.comp
    ((moduleTensorUnit (proetaleTorsorAssociatedLine X P)
      (proetaleTorsorAssociatedLine X Q)).app V).hom
  exact bilinearSectionTransport (S := S) (M' := A) (N' := B) (P' := C) a eA eB eC
    (fun r x => ((gmTorsorZariskiSectionEquiv X P U).map_smul r x).trans
      (proetaleZariskiNativeRestriction_smul X (proetaleTorsorAssociatedLine X P) U r _))
    (fun r x => ((gmTorsorZariskiSectionEquiv X Q U).map_smul r x).trans
      (proetaleZariskiNativeRestriction_smul X (proetaleTorsorAssociatedLine X Q) U r _))
    (fun r x => ((gmTorsorZariskiSectionEquiv X T U).map_smul r x).trans
      (proetaleZariskiNativeRestriction_smul X (proetaleTorsorAssociatedLine X T) U r _))
    ((TensorProduct.mk S A B).compr₂ k)

theorem gmTorsorZariskiTensorBilinear_coordinate (U : X.Opens)
    (m : (gmTorsorZariskiModule X P).val.obj (op U))
    (n : (gmTorsorZariskiModule X Q).val.obj (op U)) :
    gmTorsorZariskiSectionEquiv X T U (gmTorsorZariskiTensorBilinear X P Q T b U m n) =
      b.val.app (op (ProEt.mk U.ι))
        (moduleLineTensorSection.{u+1,u} (largeProetaleStructureRing X)
          (proetaleTorsorAssociatedLine X P) (proetaleTorsorAssociatedLine X Q)
          (op (ProEt.mk U.ι)) (gmTorsorZariskiSectionEquiv X P U m)
            (gmTorsorZariskiSectionEquiv X Q U n)) :=
  (gmTorsorZariskiSectionEquiv X T U).apply_symm_apply _

theorem gmTorsorZariskiTensorBilinear_naturality {U V : X.Opens} (f : U ⟶ V)
    (m : (gmTorsorZariskiModule X P).val.obj (op V))
    (n : (gmTorsorZariskiModule X Q).val.obj (op V)) :
    (gmTorsorZariskiModule X T).val.map f.op (gmTorsorZariskiTensorBilinear X P Q T b V m n) =
      gmTorsorZariskiTensorBilinear X P Q T b U
        ((gmTorsorZariskiModule X P).val.map f.op m)
        ((gmTorsorZariskiModule X Q).val.map f.op n) := by
  apply (gmTorsorZariskiSectionEquiv X T U).injective
  let O := largeProetaleStructureRing X
  let MP := proetaleTorsorAssociatedLine X P
  let MQ := proetaleTorsorAssociatedLine X Q
  let MT := proetaleTorsorAssociatedLine X T
  let V' := op (ProEt.mk V.ι)
  let U' := op (ProEt.mk U.ι)
  let f' : V' ⟶ U' := ((opensToProetale X).map f).op
  let m' : MP.val.obj V' := gmTorsorZariskiSectionEquiv X P V m
  let n' : MQ.val.obj V' := gmTorsorZariskiSectionEquiv X Q V n
  let z := moduleLineTensorSection.{u+1,u} O MP MQ V' m' n'
  have hb := PresheafOfModules.naturality_apply b.val f' z
  have ht := moduleLineTensorSection_restrict.{u+1,u} O MP MQ f' m' n'
  have hm := gmTorsorZariskiSectionEquiv_naturality X P f m
  have hn := gmTorsorZariskiSectionEquiv_naturality X Q f n
  have hmn := congrArg₂
    (fun (a : MP.val.obj U') (c : MQ.val.obj U') =>
      moduleLineTensorSection.{u+1,u} O MP MQ U' a c) hm.symm hn.symm
  exact (gmTorsorZariskiSectionEquiv_naturality X T f
    (gmTorsorZariskiTensorBilinear X P Q T b V m n)).trans
    ((congrArg (fun a : MT.val.obj V' => (MT.val.map f' a : MT.val.obj U'))
      (gmTorsorZariskiTensorBilinear_coordinate X P Q T b V m n)).trans
      (hb.symm.trans ((congrArg (fun a => b.val.app U' a) ht).trans
        ((congrArg (fun a => b.val.app U' a) hmn).trans
          (gmTorsorZariskiTensorBilinear_coordinate X P Q T b U
            ((gmTorsorZariskiModule X P).val.map f.op m)
            ((gmTorsorZariskiModule X Q).val.map f.op n)).symm))))

end Ladic
