/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EtaleSetRestriction

/-! The inclusion on a covering scheme is the inclusion on slices, in
the small-etale/proetale categories. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def etaleToProetaleSliceInclusionIso {X : Scheme.{u}} (U : X.Etale) :
    etaleSliceInverse U ⋙ Over.post (etaleToProetale X) ≅
      etaleToProetale U.left ⋙
        proetaleSliceInverse ((etaleToProetale X).obj U) := Iso.refl _

end Ladic
