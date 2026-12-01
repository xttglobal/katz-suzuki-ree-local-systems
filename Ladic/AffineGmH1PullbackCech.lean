/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineGmH1PullbackSections
public import Ladic.AffineGmTorsorCechCocycle
public import Ladic.IndEtaleCechBaseChange

/-! The normalized Čech cocycle of the Ext-induced H1 pullback is the
base change of the original torsor cocycle, on the base-changed
ind-etale affine cover. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] (hS : IsIndEtale R S)
  (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1)
  (p : (affineGmTorsorSections R
    (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x)).obj
      (IndEtaleCech.single R S hS))

/-- The unit on the pulled-back double overlap is the algebraic base
change of the original transition unit. -/
theorem affineGmH1PullbackCech_unit :
    (affineGmTorsorCechCocycle A (A ⊗[R] S) (indEtale_baseChange R S A hS)
      (proetaleH1FiberTorsor (Spec (.of A)) (largeProetaleMultiplicativeGroup (Spec (.of A)))
        (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) 1 x))
      ((affineGmH1PullbackSections R A x).app (IndEtaleCech.single R S hS) p)).unit =
    ((affineGmTorsorCechCocycle R S hS
      (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x)
      p).baseChange R S A).unit := by
  let P := proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x
  let Q := proetaleH1FiberTorsor (Spec (.of A)) (largeProetaleMultiplicativeGroup (Spec (.of A)))
    (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) 1 x)
  let F := affineGmTorsorSections R P
  let G := affineGmTorsorSections A Q
  let B := indEtaleBaseChangeFunctor R A
  let η := affineGmH1PullbackSections R A x
  let V := IndEtaleCech.single R S hS
  let W := IndEtaleCech.double R S hS
  let W' := IndEtaleCech.double A (A ⊗[R] S) (indEtale_baseChange R S A hS)
  let l := IndEtaleCech.left R S hS
  let r := IndEtaleCech.right R S hS
  let l' := IndEtaleCech.left A (A ⊗[R] S) (indEtale_baseChange R S A hS)
  let r' := IndEtaleCech.right A (A ⊗[R] S) (indEtale_baseChange R S A hS)
  let k := IndEtaleCech.baseChangeDouble R S A hS
  let p' := η.app V p
  let p1 := F.map l p
  let p2 := F.map r p
  have hl : G.map l' p' = G.map k (η.app W p1) := by
    have hn := ConcreteCategory.congr_hom (η.naturality l) p
    exact (congrArg (fun a : B.obj V ⟶ W' => G.map a p')
      (IndEtaleCech.baseChange_left R S A hS).symm).trans
      ((G.map_comp_apply (B.map l) k p').trans (congrArg (G.map k) hn.symm))
  have hr : G.map r' p' = G.map k (η.app W p2) := by
    have hn := ConcreteCategory.congr_hom (η.naturality r) p
    exact (congrArg (fun a : B.obj V ⟶ W' => G.map a p')
      (IndEtaleCech.baseChange_right R S A hS).symm).trans
      ((G.map_comp_apply (B.map r) k p').trans (congrArg (G.map k) hn.symm))
  change affineGmTorsorDifference A Q W' (G.map l' p') (G.map r' p') =
    Units.map (cechUnitBaseChangeMap R S A).toMonoidHom
      (affineGmTorsorDifference R P W p1 p2)
  calc
    _ = affineGmTorsorDifference A Q W'
        (G.map k (η.app W p1)) (G.map k (η.app W p2)) :=
      congrArg₂ (affineGmTorsorDifference A Q W') hl hr
    _ = Units.map k.hom.hom.toRingHom.toMonoidHom
        (affineGmTorsorDifference A Q (B.obj W) (η.app W p1) (η.app W p2)) :=
      (affineGmTorsorDifference_naturality A Q k (η.app W p1) (η.app W p2)).symm
    _ = Units.map k.hom.hom.toRingHom.toMonoidHom
        (Units.map (Algebra.TensorProduct.includeRight : W.obj →ₐ[R] A ⊗[R] W.obj).toRingHom.toMonoidHom
          (affineGmTorsorDifference R P W p1 p2)) :=
      congrArg (Units.map k.hom.hom.toRingHom.toMonoidHom)
        (affineGmH1PullbackSections_difference R A x W p1 p2)
    _ = _ := rfl

/-- The full descent datum, including its diagonal and triple-overlap
identities, agrees with algebraic base change. -/
theorem affineGmH1PullbackCech :
    affineGmTorsorCechCocycle A (A ⊗[R] S) (indEtale_baseChange R S A hS)
      (proetaleH1FiberTorsor (Spec (.of A)) (largeProetaleMultiplicativeGroup (Spec (.of A)))
        (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) 1 x))
      ((affineGmH1PullbackSections R A x).app (IndEtaleCech.single R S hS) p) =
    (affineGmTorsorCechCocycle R S hS
      (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x)
      p).baseChange R S A := by
  have hext (g g' : CechUnitCocycle A (A ⊗[R] S)) (h : g.unit = g'.unit) : g = g' := by
    cases g
    cases g'
    cases h
    rfl
  exact hext _ _ (affineGmH1PullbackCech_unit R S A hS x p)

end Ladic
