/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleIndKanExtension

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

instance etaleToIndEtale_full (R : Type u) [CommRing R] : (etaleToIndEtale R).Full := by
  unfold etaleToIndEtale
  infer_instance

instance etaleToIndEtale_faithful (R : Type u) [CommRing R] : (etaleToIndEtale R).Faithful := by
  unfold etaleToIndEtale
  infer_instance

/-- The Kan unit is invertible on the fully faithful étale subcategory. -/
instance etaleIndKanUnit_isIso (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) : IsIso (etaleIndKanUnit R P) :=
  (etaleIndKan_isPointwise R P).isIso_hom

end Ladic
