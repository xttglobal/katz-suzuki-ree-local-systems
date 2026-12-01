/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianEtaleTorsorHomDescent
import Ladic.GlobalConstantAbelianEtaleTorsorInverseImage

/-! An additive equivalence on the H1 groups over every scheme, induced by the
torsor restriction/inverse-image constructions. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u})
  {F : Sheaf (ProEt.topology X) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology X)
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))

theorem globalConstantAbelianEtaleHOneRestriction_surjective :
    Function.Surjective (globalConstantAbelianEtaleHOneRestriction X hF) := by
  intro y
  let E := globalEtaleRestrictedConstantAbelianGroup X F
  let Q := sheafH1FiberTorsor E y
  obtain ⟨x, ⟨h⟩⟩ := sheafH1FiberTorsor_exists_class F
    (globalConstantAbelianEtaleTorsorInverseImage X hF Q)
  refine ⟨x, ?_⟩
  have hc := sheafH1TorsorClass_eq_of_equivariant E
    ((globalConstantAbelianEtaleTorsorInverseUnitHom X hF Q).comp
      (globalEtaleRestrictedConstantAbelianTorsorHom X hF h))
  exact hc.symm.trans (sheafH1TorsorClass_fiber E y)

def globalConstantAbelianProetaleEtaleHOneAddEquiv :
    Sheaf.H.{u+1,u+1} F 1 ≃+
      Sheaf.H.{u+1,u+1} (globalEtaleRestrictedConstantAbelianGroup X F) 1 :=
  AddEquiv.ofBijective (globalConstantAbelianEtaleHOneRestrictionAddHom X hF)
    ⟨globalConstantAbelianEtaleHOneRestriction_injective X hF,
      globalConstantAbelianEtaleHOneRestriction_surjective X hF⟩

theorem globalConstantAbelianProetaleEtaleHOneAddEquiv_apply
    (x : Sheaf.H.{u+1,u+1} F 1) :
    globalConstantAbelianProetaleEtaleHOneAddEquiv X hF x =
      globalConstantAbelianEtaleHOneRestriction X hF x := rfl

end Ladic
