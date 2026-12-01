/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafCohomologyRightDerivedSections
public import Ladic.CoefficientGlobalSections
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- On the small pro-etale site, Mathlib's Ext-defined ordinary
cohomology agrees with right-derived evaluation at the identity object.
Sheafification, Ext and injective resolutions are supplied by the proved
Grothendieck property of this site; none are endpoint hypotheses. -/
def proetaleSheafCohomologySectionsObjIso (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1}) (n : ℕ) :
    (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) n).obj F ≅
      ((((sheafSections (ProEt.topology X) Ab.{u + 1}).obj
        (op (ProEt.mk (𝟙 X)))).rightDerived n).obj F) :=
  sheafCohomologyRightDerivedSectionsObjIso.{u + 1, u}
    (ProEt.topology X) (proetaleIdentityIsTerminal X) F n

/-- The same comparison as an additive equivalence of the cohomology
groups in every degree. -/
def proetaleSheafCohomologySectionsAddEquiv (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1}) (n : ℕ) :
    F.H n ≃+
      ((((sheafSections (ProEt.topology X) Ab.{u + 1}).obj
        (op (ProEt.mk (𝟙 X)))).rightDerived n).obj F) :=
  (proetaleSheafCohomologySectionsObjIso X F n).addCommGroupIsoToAddEquiv

end Ladic
