/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmH1PullbackTorsor
public import Ladic.AffineGmTorsorDifference
public import Ladic.IndEtaleSpecBaseChange

/-! The Ext-induced H1 pullback on tensor-product affine covers. The
canonical geometric base-change isomorphism transports its torsor map; its
transition units are the tensor-product inclusions. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- On the tensor-product affine cover, the structural unit map of
geometric base change is inclusion of the original affine algebra. -/
theorem affineGmBaseChange_coordinate (A : IndEtaleAlgebra R)
    (a : (largeProetaleMultiplicativeGroup (Spec (.of R))).obj.obj
      ((indEtaleAlgebraSpec R).rightOp.obj A)) :
    (affineGmCoordinate (.of (S ⊗[R] A.obj))
      ((largeProetaleMultiplicativeGroup (Spec (.of S))).obj.map
        ((indEtaleSpecBaseChangeObjIso R S (op A)).hom.op)
        ((proetaleGmBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S)))).hom.app
          ((indEtaleAlgebraSpec R).rightOp.obj A) a))).toMul =
      Units.map (Algebra.TensorProduct.includeRight : A.obj →ₐ[R] S ⊗[R] A.obj).toRingHom.toMonoidHom
        ((affineGmCoordinate (.of A.obj) a).toMul) := by
  let i : CommRingCat.of A.obj ⟶ CommRingCat.of (S ⊗[R] A.obj) :=
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A.obj →ₐ[R] S ⊗[R] A.obj).toRingHom
  have he := (indEtaleSpecBaseChange_isPullback R S A).isoPullback_hom_fst
  have hc :
      (largeProetaleMultiplicativeGroup (Spec (.of S))).obj.map
        ((indEtaleSpecBaseChangeObjIso R S (op A)).hom.op)
        ((proetaleGmBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S)))).hom.app
          ((indEtaleAlgebraSpec R).rightOp.obj A) a) =
      ULift.up (Additive.ofMul
        (Units.map (Spec.map i).appTop.hom.toMonoidHom a.down.toMul)) := by
    apply ULift.ext
    change Units.map _ (Units.map _ a.down.toMul) = Units.map _ a.down.toMul
    apply Units.ext
    exact congrArg (fun k : Spec (.of (S ⊗[R] A.obj)) ⟶ Spec (.of A.obj) =>
      k.appTop.hom a.down.toMul.val) he
  exact (congrArg (fun b => (affineGmCoordinate (.of (S ⊗[R] A.obj)) b).toMul) hc).trans
    (affineGmCoordinate_naturality i a)

variable (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1)

/-- A natural map of the affine torsor sections to the sections of the
cohomological pullback on tensor-product algebras. -/
def affineGmH1PullbackSections :
    affineGmTorsorSections R
        (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x) ⟶
      indEtaleBaseChangeFunctor R S ⋙ affineGmTorsorSections S
        (proetaleH1FiberTorsor (Spec (.of S)) (largeProetaleMultiplicativeGroup (Spec (.of S)))
          (proetaleGmCohomologyPullback
            (Spec.map (CommRingCat.ofHom (algebraMap R S))) 1 x)) :=
  Functor.whiskerLeft (indEtaleAlgebraSpec R).rightOp
      (proetaleGmH1PullbackTorsorMap
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) x).hom ≫
    Functor.whiskerRight
      (NatTrans.rightOp (indEtaleSpecBaseChangeIso R S).hom)
      (proetaleH1FiberTorsor (Spec (.of S)) (largeProetaleMultiplicativeGroup (Spec (.of S)))
        (proetaleGmCohomologyPullback
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) 1 x)).carrier.obj

/-- The transition unit between two pulled-back affine sections is the
inclusion of the original transition unit into the tensor product. -/
theorem affineGmH1PullbackSections_difference (A : IndEtaleAlgebra R)
    (p q : (affineGmTorsorSections R
      (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x)).obj A) :
    affineGmTorsorDifference S
        (proetaleH1FiberTorsor (Spec (.of S)) (largeProetaleMultiplicativeGroup (Spec (.of S)))
          (proetaleGmCohomologyPullback
            (Spec.map (CommRingCat.ofHom (algebraMap R S))) 1 x))
        ((indEtaleBaseChangeFunctor R S).obj A)
        ((affineGmH1PullbackSections R S x).app A p)
        ((affineGmH1PullbackSections R S x).app A q) =
      Units.map (Algebra.TensorProduct.includeRight : A.obj →ₐ[R] S ⊗[R] A.obj).toRingHom.toMonoidHom
        (affineGmTorsorDifference R
          (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x)
          A p q) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let P := proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x
  let Q := proetaleH1FiberTorsor (Spec (.of S)) (largeProetaleMultiplicativeGroup (Spec (.of S)))
    (proetaleGmCohomologyPullback f 1 x)
  let U := (indEtaleAlgebraSpec R).rightOp.obj A
  let j := (indEtaleSpecBaseChangeObjIso R S (op A)).hom.op
  let p' := (proetaleGmH1PullbackTorsorMap f x).hom.app U p
  let q' := (proetaleGmH1PullbackTorsorMap f x).hom.app U q
  have hd := (Q.difference_naturality j p' q').symm.trans
    (congrArg ((largeProetaleMultiplicativeGroup (Spec (.of S))).obj.map j)
      (proetaleGmH1PullbackTorsorMap_difference f x U p q).symm)
  exact (congrArg (fun a => (affineGmCoordinate (.of (S ⊗[R] A.obj)) a).toMul) hd).trans
    (affineGmBaseChange_coordinate R S A (P.difference p q))

end Ladic
