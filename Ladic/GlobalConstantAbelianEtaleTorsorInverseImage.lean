/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.GlobalConstantAbelianEtaleTorsorInverseGraph
import Ladic.SheafTorsorActionRestriction
import Ladic.GlobalConstantAbelianTorsorEtaleRestriction

/-! Inverse-image torsor construction for the constant-underlying abelian group.
The action is recovered by canonical unit/counit Hom descent; all original Gm
proof steps are specialized to this same classical group. -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem globalConstantAbelianEtaleTorsorInverseAction_zero (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ∀ (U : X.ProEtᵒᵖ) (p : (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q).obj.obj U),
      (globalConstantAbelianEtaleTorsorInverseAction X hF Q).hom.app U
        ((0 : (F).obj.obj U), p) = p := by
  let P := globalConstantAbelianEtaleTorsorInverseCarrier X hF Q
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso (A.counit.app P) :=
    (globalEtaleInverseImage_counit_isIso_iff X P).mpr (globalConstantAbelianEtaleTorsorInverseCarrier_classical X hF Q)
  apply sheafAction_zero_of_restriction
    (F) P (globalConstantAbelianEtaleTorsorInverseAction X hF Q) (etaleToProetale X)
    (map_bijective_of_counit_isIso A P P).1
  intro U p
  have h := congrArg (fun m => m.hom.app U
      ((0 : (F).obj.obj ((etaleToProetale X).op.obj U)), p))
    (globalConstantAbelianEtaleTorsorInverseAction_restrict X hF Q)
  exact h.trans ((globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q).zero_act p)

theorem globalConstantAbelianEtaleTorsorInverseAction_add (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ∀ (U : X.ProEtᵒᵖ)
      (a b : (F).obj.obj U)
      (p : (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q).obj.obj U),
      (globalConstantAbelianEtaleTorsorInverseAction X hF Q).hom.app U (a + b, p) =
        (globalConstantAbelianEtaleTorsorInverseAction X hF Q).hom.app U
          (a, (globalConstantAbelianEtaleTorsorInverseAction X hF Q).hom.app U (b, p)) := by
  let P := globalConstantAbelianEtaleTorsorInverseCarrier X hF Q
  let M := ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  have hMP := (globalEtaleInverseImage_counit_isIso_iff X (M ⊗ P)).mp
    (globalEtaleSetCounit_tensor_isIso X M P (etaleClassical_of_isConstant _ _ hF)
      (globalConstantAbelianEtaleTorsorInverseCarrier_classical X hF Q))
  haveI : IsIso (A.counit.app (M ⊗ (M ⊗ P))) :=
    globalEtaleSetCounit_tensor_isIso X M (M ⊗ P) (etaleClassical_of_isConstant _ _ hF) hMP
  apply sheafAction_add_of_restriction
    (F) P (globalConstantAbelianEtaleTorsorInverseAction X hF Q) (etaleToProetale X)
    (map_bijective_of_counit_isIso A (M ⊗ (M ⊗ P)) P).1
  intro U a b p
  have hm (c : (F).obj.obj ((etaleToProetale X).op.obj U))
      (q : P.obj.obj ((etaleToProetale X).op.obj U)) :
      (globalConstantAbelianEtaleTorsorInverseAction X hF Q).hom.app ((etaleToProetale X).op.obj U) (c, q) =
        (globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q).act c q :=
    congrArg (fun m => m.hom.app U (c, q)) (globalConstantAbelianEtaleTorsorInverseAction_restrict X hF Q)
  exact (hm (a + b) p).trans
    (((globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q).add_act a b p).trans
      ((congrArg ((globalConstantAbelianEtaleTorsorOnInverseCarrier X hF Q).act a) (hm b p).symm).trans
        (hm a ((globalConstantAbelianEtaleTorsorInverseAction X hF Q).hom.app
          ((etaleToProetale X).op.obj U) (b, p))).symm))

/-- Inverse-image constant-underlying abelian torsor, with every torsor axiom proved. -/
def globalConstantAbelianEtaleTorsorInverseImage (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    AbelianSheafTorsor (F) := by
  haveI := globalConstantAbelianEtaleTorsorInverseGraph_isIso X hF Q
  exact torsorOfActionGraphIso (F)
    (globalConstantAbelianEtaleTorsorInverseCarrier X hF Q) (globalConstantAbelianEtaleTorsorInverseAction X hF Q)
    (globalConstantAbelianEtaleTorsorInverseAction_zero X hF Q) (globalConstantAbelianEtaleTorsorInverseAction_add X hF Q)
    (globalConstantAbelianEtaleTorsorInverseCarrier_locally_nonempty X hF Q)

/-- The adjunction unit is an equivariant morphism to the restriction of the
constructed inverse-image torsor. All torsor morphisms are invertible. -/
def globalConstantAbelianEtaleTorsorInverseUnitHom (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    AbelianSheafTorsor.Hom Q
      (globalEtaleRestrictedConstantAbelianTorsor X hF (globalConstantAbelianEtaleTorsorInverseImage X hF Q)) where
  hom := (globalConstantAbelianEtaleTorsorInverseUnitIso X hF Q).hom
  equivariant {U} a p := by
    let e := globalConstantAbelianEtaleTorsorInverseUnitIso X hF Q
    change e.hom.hom.app U (Q.act a p) =
      (globalConstantAbelianEtaleTorsorInverseAction X hF Q).hom.app
        ((etaleToProetale X).op.obj U) (a, e.hom.hom.app U p)
    have h := congrArg (fun m => m.hom.app U (a, e.hom.hom.app U p))
      (globalConstantAbelianEtaleTorsorInverseAction_restrict X hF Q)
    exact ((Q.transportCarrierHom e).equivariant a p).trans h.symm

/-- Every étale constant-underlying abelian torsor is the restriction of a pro-étale
torsor, up to an equivariant carrier isomorphism. -/
theorem globalConstantAbelianEtaleTorsor_restriction_essentially_surjective (X : Scheme.{u})
    {F : Sheaf (ProEt.topology X) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology X)
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology X)).obj F))
    (Q : AbelianSheafTorsor (globalEtaleRestrictedConstantAbelianGroup X F)) :
    ∃ P : AbelianSheafTorsor (F),
      Nonempty (AbelianSheafTorsor.Hom Q (globalEtaleRestrictedConstantAbelianTorsor X hF P)) :=
  ⟨globalConstantAbelianEtaleTorsorInverseImage X hF Q, ⟨globalConstantAbelianEtaleTorsorInverseUnitHom X hF Q⟩⟩

end Ladic
