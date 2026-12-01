/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QcProetaleCompactProducts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-! Pullbacks of compact pro-etale objects are compact over a
quasi-separated matching object. The proof uses the preserved scheme
pullback, so the finite hypercover matching objects retain their
original geometric objects and projections. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X : Scheme.{u}}

def proetalePullbackIsoSchemePullback {A B T : X.ProEt}
    (f : A ⟶ T) (g : B ⟶ T) :
    (pullback f g).left ≅ (pullback f.left g.left : Scheme.{u}) :=
  PreservesPullback.iso (ProEt.forget X ⋙ Over.forget X) f g

instance qcProetalePullback_compactSpace {A B T : X.ProEt}
    (f : A ⟶ T) (g : B ⟶ T)
    [CompactSpace A.left] [CompactSpace B.left] [QuasiSeparatedSpace T.left] :
    CompactSpace (pullback f g).left := by
  have hf : QuasiCompact f.left := quasiCompact_of_compactSpace f.left
  haveI : QuasiCompact (pullback.snd f.left g.left) :=
    MorphismProperty.pullback_snd f.left g.left hf
  haveI : CompactSpace (pullback f.left g.left : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f.left g.left)
  exact (proetalePullbackIsoSchemePullback f g).hom.homeomorph.isClosedEmbedding.compactSpace

instance qcProetalePullback_quasiSeparatedSpace {A B T : X.ProEt}
    (f : A ⟶ T) (g : B ⟶ T)
    [QuasiSeparatedSpace A.left] [QuasiSeparatedSpace B.left] :
    QuasiSeparatedSpace (pullback f g).left := by
  haveI : QuasiSeparated f.left := inferInstance
  haveI : QuasiSeparated (pullback.snd f.left g.left) := inferInstance
  haveI : QuasiSeparatedSpace (pullback f.left g.left : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f.left g.left)
  exact (quasiSeparatedSpace_congr
    (proetalePullbackIsoSchemePullback f g).hom.homeomorph).mpr inferInstance

instance qcProetaleProduct_quasiSeparatedSpace (A B : X.ProEt)
    [QuasiSeparatedSpace A.left] [QuasiSeparatedSpace B.left] :
    QuasiSeparatedSpace (A ⨯ B).left := by
  let f : A.left ⟶ X := A.hom
  let g : B.left ⟶ X := B.hom
  haveI : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
  haveI : QuasiSeparated (pullback.snd f g) :=
    MorphismProperty.pullback_snd f g (inferInstance : QuasiSeparated f)
  haveI : QuasiSeparatedSpace (pullback f g : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f g)
  haveI : QuasiSeparatedSpace (pullback A.hom B.hom : Scheme.{u}) := by
    change QuasiSeparatedSpace (pullback f g : Scheme.{u})
    infer_instance
  exact (quasiSeparatedSpace_congr
    (proetaleProdIsoPullback A B).hom.homeomorph).mpr inferInstance

end Ladic
