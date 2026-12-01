/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ConstantAbelianEtaleTorsorInverseGraph
import Ladic.SheafTorsorActionRestriction
import Ladic.ConstantAbelianTorsorEtaleRestriction

/-! Inverse-image torsor construction for the constant-underlying abelian group.
The action is recovered by canonical unit/counit Hom descent; all original Gm
proof steps are specialized to this same classical group. -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem constantAbelianEtaleTorsorInverseAction_zero (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ∀ (U : (Spec (.of R)).ProEtᵒᵖ) (p : (constantAbelianEtaleTorsorInverseCarrier R hF Q).obj.obj U),
      (constantAbelianEtaleTorsorInverseAction R hF Q).hom.app U
        ((0 : (F).obj.obj U), p) = p := by
  let X := Spec (.of R)
  let P := constantAbelianEtaleTorsorInverseCarrier R hF Q
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso (A.counit.app P) :=
    (etaleInverseImage_counit_isIso_iff R P).mpr (constantAbelianEtaleTorsorInverseCarrier_classical R hF Q)
  apply sheafAction_zero_of_restriction
    (F) P (constantAbelianEtaleTorsorInverseAction R hF Q) (etaleToProetale X)
    (map_bijective_of_counit_isIso A P P).1
  intro U p
  have h := congrArg (fun m => m.hom.app U
      ((0 : (F).obj.obj ((etaleToProetale X).op.obj U)), p))
    (constantAbelianEtaleTorsorInverseAction_restrict R hF Q)
  exact h.trans ((constantAbelianEtaleTorsorOnInverseCarrier R hF Q).zero_act p)

theorem constantAbelianEtaleTorsorInverseAction_add (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ∀ (U : (Spec (.of R)).ProEtᵒᵖ)
      (a b : (F).obj.obj U)
      (p : (constantAbelianEtaleTorsorInverseCarrier R hF Q).obj.obj U),
      (constantAbelianEtaleTorsorInverseAction R hF Q).hom.app U (a + b, p) =
        (constantAbelianEtaleTorsorInverseAction R hF Q).hom.app U
          (a, (constantAbelianEtaleTorsorInverseAction R hF Q).hom.app U (b, p)) := by
  let X := Spec (.of R)
  let P := constantAbelianEtaleTorsorInverseCarrier R hF Q
  let M := ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  have hMP := (etaleInverseImage_counit_isIso_iff R (M ⊗ P)).mp
    (etaleSetCounit_tensor_isIso R M P (etaleClassical_of_isConstant _ _ hF)
      (constantAbelianEtaleTorsorInverseCarrier_classical R hF Q))
  haveI : IsIso (A.counit.app (M ⊗ (M ⊗ P))) :=
    etaleSetCounit_tensor_isIso R M (M ⊗ P) (etaleClassical_of_isConstant _ _ hF) hMP
  apply sheafAction_add_of_restriction
    (F) P (constantAbelianEtaleTorsorInverseAction R hF Q) (etaleToProetale X)
    (map_bijective_of_counit_isIso A (M ⊗ (M ⊗ P)) P).1
  intro U a b p
  have hm (c : (F).obj.obj ((etaleToProetale X).op.obj U))
      (q : P.obj.obj ((etaleToProetale X).op.obj U)) :
      (constantAbelianEtaleTorsorInverseAction R hF Q).hom.app ((etaleToProetale X).op.obj U) (c, q) =
        (constantAbelianEtaleTorsorOnInverseCarrier R hF Q).act c q :=
    congrArg (fun m => m.hom.app U (c, q)) (constantAbelianEtaleTorsorInverseAction_restrict R hF Q)
  exact (hm (a + b) p).trans
    (((constantAbelianEtaleTorsorOnInverseCarrier R hF Q).add_act a b p).trans
      ((congrArg ((constantAbelianEtaleTorsorOnInverseCarrier R hF Q).act a) (hm b p).symm).trans
        (hm a ((constantAbelianEtaleTorsorInverseAction R hF Q).hom.app
          ((etaleToProetale X).op.obj U) (b, p))).symm))

/-- Inverse-image constant-underlying abelian torsor, with every torsor axiom proved. -/
def constantAbelianEtaleTorsorInverseImage (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    AbelianSheafTorsor (F) := by
  haveI := constantAbelianEtaleTorsorInverseGraph_isIso R hF Q
  exact torsorOfActionGraphIso (F)
    (constantAbelianEtaleTorsorInverseCarrier R hF Q) (constantAbelianEtaleTorsorInverseAction R hF Q)
    (constantAbelianEtaleTorsorInverseAction_zero R hF Q) (constantAbelianEtaleTorsorInverseAction_add R hF Q)
    (constantAbelianEtaleTorsorInverseCarrier_locally_nonempty R hF Q)

/-- The adjunction unit is an equivariant morphism to the restriction of the
constructed inverse-image torsor. All torsor morphisms are invertible. -/
def constantAbelianEtaleTorsorInverseUnitHom (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    AbelianSheafTorsor.Hom Q
      (etaleRestrictedConstantAbelianTorsor R hF (constantAbelianEtaleTorsorInverseImage R hF Q)) where
  hom := (constantAbelianEtaleTorsorInverseUnitIso R hF Q).hom
  equivariant {U} a p := by
    let e := constantAbelianEtaleTorsorInverseUnitIso R hF Q
    change e.hom.hom.app U (Q.act a p) =
      (constantAbelianEtaleTorsorInverseAction R hF Q).hom.app
        ((etaleToProetale (Spec (.of R))).op.obj U) (a, e.hom.hom.app U p)
    have h := congrArg (fun m => m.hom.app U (a, e.hom.hom.app U p))
      (constantAbelianEtaleTorsorInverseAction_restrict R hF Q)
    exact ((Q.transportCarrierHom e).equivariant a p).trans h.symm

/-- Every étale constant-underlying abelian torsor is the restriction of a pro-étale
torsor, up to an equivariant carrier isomorphism. -/
theorem constantAbelianEtaleTorsor_restriction_essentially_surjective (R : Type u) [CommRing R]
    {F : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u+1}}
    (hF : Sheaf.IsConstant (ProEt.topology (Spec (.of R)))
      ((abSheafUnderlyingSet.{u+1,u} (ProEt.topology (Spec (.of R)))).obj F))
    (Q : AbelianSheafTorsor (etaleRestrictedConstantAbelianGroup R F)) :
    ∃ P : AbelianSheafTorsor (F),
      Nonempty (AbelianSheafTorsor.Hom Q (etaleRestrictedConstantAbelianTorsor R hF P)) :=
  ⟨constantAbelianEtaleTorsorInverseImage R hF Q, ⟨constantAbelianEtaleTorsorInverseUnitHom R hF Q⟩⟩

end Ladic
