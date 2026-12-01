/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleCover
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! Products of compact pro-etale objects over a quasi-separated scheme
are compact, through the scheme fiber-product comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X : Scheme.{u}} [QuasiSeparatedSpace X]

instance qcProetaleProduct_compactSpace (U V : X.ProEt)
    [CompactSpace U.left] [CompactSpace V.left] : CompactSpace (U ⨯ V).left := by
  let f : U.left ⟶ X := U.hom
  let g : V.left ⟶ X := V.hom
  have hf : QuasiCompact f := quasiCompact_of_compactSpace f
  haveI : QuasiCompact (Limits.pullback.snd f g) :=
    MorphismProperty.pullback_snd f g hf
  haveI : CompactSpace (Limits.pullback f g : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd f g)
  haveI : CompactSpace (Limits.pullback U.hom V.hom : Scheme.{u}) := by
    change CompactSpace (Limits.pullback f g : Scheme.{u})
    infer_instance
  exact (proetaleProdIsoPullback U V).hom.homeomorph.isClosedEmbedding.compactSpace

end Ladic
