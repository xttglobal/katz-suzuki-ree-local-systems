/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationSheafPullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Direct image on the geometric site agrees with direct image on the
dense affine algebra site, through the tensor-product comparison. -/
noncomputable def indEtaleGeometricPushforwardComparison (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S)))).sheafPushforwardContinuous
        (Type (u + 1)) (ProEt.topology (Spec (.of R))) (ProEt.topology (Spec (.of S))) ⋙
      (indEtaleAlgebraSheafEquiv R).inverse ≅
    (indEtaleAlgebraSheafEquiv S).inverse ⋙
      (indEtaleBaseChangeFunctor R S).op.sheafPushforwardContinuous (Type (u + 1))
        (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S) := by
  haveI : (indEtaleAlgebraSpec R).IsContinuous
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R))) := by
    unfold indEtaleAlgebraTopology
    infer_instance
  haveI : (indEtaleAlgebraSpec S).IsContinuous
      (indEtaleAlgebraTopology S) (ProEt.topology (Spec (.of S))) := by
    unfold indEtaleAlgebraTopology
    infer_instance
  haveI := Functor.isContinuous_comp (indEtaleAlgebraSpec R)
    (proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R))) (ProEt.topology (Spec (.of S)))
  haveI := Functor.isContinuous_comp (indEtaleBaseChangeFunctor R S).op (indEtaleAlgebraSpec S)
    (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S) (ProEt.topology (Spec (.of S)))
  haveI : (indEtaleAlgebraSpec R ⋙
      proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S)))).IsContinuous
      ((indEtaleAlgebraSpec R).inducedTopology (ProEt.topology (Spec (.of R))))
      (ProEt.topology (Spec (.of S))) := by
    change (indEtaleAlgebraSpec R ⋙
      proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S)))).IsContinuous
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of S)))
    infer_instance
  haveI : ((indEtaleBaseChangeFunctor R S).op ⋙ indEtaleAlgebraSpec S).IsContinuous
      ((indEtaleAlgebraSpec R).inducedTopology (ProEt.topology (Spec (.of R))))
      (ProEt.topology (Spec (.of S))) := by
    change ((indEtaleBaseChangeFunctor R S).op ⋙ indEtaleAlgebraSpec S).IsContinuous
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of S)))
    infer_instance
  exact Functor.sheafPushforwardContinuousIso (indEtaleSpecBaseChangeIso R S).symm _ _ _

end Ladic
