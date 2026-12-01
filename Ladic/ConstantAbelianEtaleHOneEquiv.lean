/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianEtaleTorsorHomDescent
import Ladic.ConstantAbelianEtaleTorsorInverseImage

/-! An additive equivalence on the affine H1 groups, induced by the
torsor restriction/inverse-image constructions. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type u) [CommRing R]
  {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
  (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
    ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))

theorem constantAbelianEtaleHOneRestriction_surjective :
    Function.Surjective (constantAbelianEtaleHOneRestriction R hF) := by
  intro y
  let E := etaleRestrictedConstantAbelianGroup R F
  let Q := sheafH1FiberTorsor E y
  obtain ⟨x, ⟨h⟩⟩ := sheafH1FiberTorsor_exists_class F
    (constantAbelianEtaleTorsorInverseImage R hF Q)
  refine ⟨x, ?_⟩
  have hc := sheafH1TorsorClass_eq_of_equivariant E
    ((constantAbelianEtaleTorsorInverseUnitHom R hF Q).comp
      (etaleRestrictedConstantAbelianTorsorHom R hF h))
  exact hc.symm.trans (sheafH1TorsorClass_fiber E y)

def constantAbelianProetaleEtaleHOneAddEquiv :
    Sheaf.H.{u+1,u+1} F 1 ≃+
      Sheaf.H.{u+1,u+1} (etaleRestrictedConstantAbelianGroup R F) 1 :=
  AddEquiv.ofBijective (constantAbelianEtaleHOneRestrictionAddHom R hF)
    ⟨constantAbelianEtaleHOneRestriction_injective R hF,
      constantAbelianEtaleHOneRestriction_surjective R hF⟩

theorem constantAbelianProetaleEtaleHOneAddEquiv_apply
    (x : Sheaf.H.{u+1,u+1} F 1) :
    constantAbelianProetaleEtaleHOneAddEquiv R hF x =
      constantAbelianEtaleHOneRestriction R hF x := rfl

end Ladic
