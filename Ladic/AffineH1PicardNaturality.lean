/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineH1PicardCechClass
public import Ladic.AffineGmH1PullbackCech
public import Ladic.AffineH1Picard

/-! Naturality of the affine Picard/H1 equivalence for arbitrary ring
homomorphisms. The H1 map is the exact-inverse-image Ext map; the
comparison follows from its transition units and effective descent,
without defining cohomological pullback through Picard groups. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] affineH1PicardClass affineH1PicardEquiv
  affineGmTorsorCechCocycle cechUnitPicardClass

variable (R A : Type u) [CommRing R] [CommRing A]

/-- Cohomological pullback and Picard scalar extension agree for every
algebra, with no flatness assumption on the base change. -/
theorem affineH1PicardClass_pullback_algebra [Algebra R A]
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    affineH1PicardClass A
        (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) 1 x) =
      CommRing.Pic.mapAlgebra R A (affineH1PicardClass R x) := by
  let P := proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x
  let B := Classical.choice (affineGmTorsorTrivializingAlgebra_nonempty R P)
  let y := proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom (algebraMap R A))) 1 x
  let Q := proetaleH1FiberTorsor (Spec (.of A)) (largeProetaleMultiplicativeGroup (Spec (.of A))) y
  let p' := (affineGmH1PullbackSections R A x).app
    (IndEtaleCech.single R B.carrier B.isIndEtale) B.sectionPoint
  let g := affineGmTorsorCechCocycle R B.carrier B.isIndEtale P B.sectionPoint
  let g' := affineGmTorsorCechCocycle A (A ⊗[R] B.carrier)
    (indEtale_baseChange R B.carrier A B.isIndEtale) Q p'
  have hg : g' = g.baseChange R B.carrier A :=
    affineGmH1PullbackCech R B.carrier A B.isIndEtale x B.sectionPoint
  have hi : g'.inverse A (A ⊗[R] B.carrier) =
      (g.inverse R B.carrier).baseChange R B.carrier A :=
    (congrArg (fun c : CechUnitCocycle A (A ⊗[R] B.carrier) =>
      c.inverse A (A ⊗[R] B.carrier)) hg).trans
      (CechUnitCocycle.inverse_baseChange R B.carrier A g).symm
  calc
    _ = cechUnitPicardClass A (A ⊗[R] B.carrier) (g'.inverse A (A ⊗[R] B.carrier)) :=
      affineH1PicardClass_eq_cech A (A ⊗[R] B.carrier)
        (indEtale_baseChange R B.carrier A B.isIndEtale) y p'
    _ = cechUnitPicardClass A (A ⊗[R] B.carrier)
        ((g.inverse R B.carrier).baseChange R B.carrier A) :=
      congrArg (cechUnitPicardClass A (A ⊗[R] B.carrier)) hi
    _ = CommRing.Pic.mapAlgebra R A (cechUnitPicardClass R B.carrier (g.inverse R B.carrier)) :=
      (cechUnitPicardClass_baseChange R B.carrier A (g.inverse R B.carrier)).symm
    _ = _ := congrArg (CommRing.Pic.mapAlgebra R A)
      (affineH1PicardClass_eq_cech R B.carrier B.isIndEtale x B.sectionPoint).symm

/-- The comparison for an arbitrary ring homomorphism and the
cohomological pullback along its spectrum map. -/
theorem affineH1PicardClass_pullback (f : R →+* A)
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    affineH1PicardClass A
        (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom f)) 1 x) =
      CommRing.Pic.mapRingHom f (affineH1PicardClass R x) := by
  letI : Algebra R A := f.toAlgebra
  exact affineH1PicardClass_pullback_algebra R A x

/-- Naturality of the additive equivalence with Mathlib's original Picard
group, for every ring homomorphism. -/
theorem affineH1PicardEquiv_naturality (f : R →+* A)
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1) :
    affineH1PicardEquiv A
        (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom f)) 1 x) =
      Additive.ofMul (CommRing.Pic.mapRingHom f ((affineH1PicardEquiv R x).toMul)) := by
  have hA : affineH1PicardEquiv A
      (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom f)) 1 x) =
      Additive.ofMul (affineH1PicardClass A
        (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom f)) 1 x)) := by
    simpa only [affineH1PicardClass] using affineH1PicardEquiv_apply A
      (proetaleGmCohomologyPullback (Spec.map (CommRingCat.ofHom f)) 1 x)
  have hR : (affineH1PicardEquiv R x).toMul = affineH1PicardClass R x := by
    simpa only [affineH1PicardClass, _root_.toMul_ofMul] using
      congrArg Additive.toMul (affineH1PicardEquiv_apply R x)
  exact hA.trans ((congrArg Additive.ofMul (affineH1PicardClass_pullback R A f x)).trans
    (congrArg (fun p : CommRing.Pic R => Additive.ofMul (CommRing.Pic.mapRingHom f p)) hR.symm))

end Ladic
