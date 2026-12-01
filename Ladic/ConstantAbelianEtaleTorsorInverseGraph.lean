/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianEtaleTorsorInverseCarrier
import Ladic.SheafTorsorActionGraph

/-! Inverse-image torsor construction for the constant-underlying abelian group.
The action is recovered by canonical unit/counit Hom descent; all original Gm
proof steps are specialized to this same classical group. -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem constantAbelianEtaleTorsorInverseGraph_isIso (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    IsIso (sheafActionGraph (F)
      (constantAbelianEtaleTorsorInverseCarrier R hF Q) (constantAbelianEtaleTorsorInverseAction R hF Q)) := by
  let X := Spec (.of R)
  let P := constantAbelianEtaleTorsorInverseCarrier R hF Q
  let T := constantAbelianEtaleTorsorOnInverseCarrier R hF Q
  let G := (etaleToProetale X).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  let g := sheafActionGraph (F) P
    (constantAbelianEtaleTorsorInverseAction R hF Q)
  have hg : G.map g = sheafActionGraph (etaleRestrictedConstantAbelianGroup R F) T.carrier T.actionMap := by
    ext U p
    apply Prod.ext
    · exact congrArg (fun m => m.hom.app U p) (constantAbelianEtaleTorsorInverseAction_restrict R hF Q)
    · rfl
  haveI : IsIso (G.map g) := by
    rw [hg]
    exact AbelianSheafTorsor.actionGraph_isIso (etaleRestrictedConstantAbelianGroup R F) T
  have hP := constantAbelianEtaleTorsorInverseCarrier_classical R hF Q
  haveI : IsIso (A.counit.app
      ((sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).obj
        (F) ⊗ P)) :=
    etaleSetCounit_tensor_isIso R (((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F)) P
      (etaleClassical_of_isConstant _ _ hF) hP
  haveI : IsIso (A.counit.app (P ⊗ P)) :=
    etaleSetCounit_tensor_isIso R _ _ hP hP
  exact isIso_of_map_of_counit_isIso A g

end Ladic
