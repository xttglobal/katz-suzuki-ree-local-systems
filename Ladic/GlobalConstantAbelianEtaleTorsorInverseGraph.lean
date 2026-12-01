/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianEtaleTorsorInverseCarrier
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

theorem globalConstantAbelianEtaleTorsorInverseGraph_isIso (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    IsIso (sheafActionGraph (F)
      (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q) (globalConstantAbelianEtaleTorsorInverseAction X hF Q)) := by
  let P := globalConstantAbelianEtaleTorsorInverseCarrier X hF Q
  let T := globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q
  let G := (etaleToProetale X).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology _) (ProEt.topology _)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  let g := sheafActionGraph (F) P
    (globalConstantAbelianEtaleTorsorInverseAction X hF Q)
  have hg : G.map g = sheafActionGraph (globalEtaleRestrictedConstantAbelianGroup X F) T.carrier T.actionMap := by
    ext U p
    apply Prod.ext
    · exact congrArg (fun m => m.hom.app U p) (globalConstantAbelianEtaleTorsorInverseAction_restrict X hF Q)
    · rfl
  haveI : IsIso (G.map g) := by
    rw [hg]
    exact AbelianSheafTorsor.actionGraph_isIso (globalEtaleRestrictedConstantAbelianGroup X F) T
  have hP := globalConstantAbelianEtaleTorsorInverseCarrier_classical X hF Q
  haveI : IsIso (A.counit.app
      ((sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).obj
        (F) ⊗ P)) :=
    globalEtaleSetCounit_tensor_isIso X (((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F)) P
      (etaleClassical_of_isConstant _ _ hF) hP
  haveI : IsIso (A.counit.app (P ⊗ P)) :=
    globalEtaleSetCounit_tensor_isIso X _ _ hP hP
  exact isIso_of_map_of_counit_isIso A g

end Ladic
