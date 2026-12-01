/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleSliceEquivalence
public import Ladic.ProetaleSetRestriction

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]

/-- Composition with an etale morphism on the small etale categories. -/
def etaleCompose : X.Etale ⥤ Y.Etale :=
  etaleSliceInverse (Etale.mk f) ⋙ Over.forget (Etale.mk f)

instance etaleCompose_continuous :
    (etaleCompose f).IsContinuous (smallEtaleTopology X) (smallEtaleTopology Y) := by
  letI : (etaleSliceInverse (Etale.mk f)).IsContinuous (smallEtaleTopology X)
      ((smallEtaleTopology Y).over (Etale.mk f)) := etaleSliceInverse_continuous (Etale.mk f)
  exact Functor.isContinuous_comp _ _ _ ((smallEtaleTopology Y).over (Etale.mk f)) _

/-- Restriction of set sheaves to an etale covering scheme. -/
noncomputable def etaleSetRestriction :
    Sheaf (smallEtaleTopology Y) (Type (u + 1)) ⥤
      Sheaf (smallEtaleTopology X) (Type (u + 1)) :=
  (etaleCompose f).sheafPushforwardContinuous (Type (u + 1)) _ _

/-- Etale composition commutes with the inclusion into proetale objects. -/
def etaleComposeToProetaleIso :
    etaleCompose f ⋙ etaleToProetale Y ≅ etaleToProetale X ⋙ proetaleCompose f :=
  Iso.refl _

/-- Etale/proetale direct image commutes with restriction to an etale
covering scheme, by the underlying strictly commuting site square. -/
noncomputable def etaleProetaleDirectImageRestrictionIso :
    (etaleToProetale Y).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology Y) (ProEt.topology Y) ⋙ etaleSetRestriction f ≅
      proetaleSetRestriction f ⋙
        (etaleToProetale X).sheafPushforwardContinuous (Type (u + 1))
          (smallEtaleTopology X) (ProEt.topology X) :=
  Iso.refl _

end Ladic
