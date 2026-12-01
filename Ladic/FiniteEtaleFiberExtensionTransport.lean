/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleFiberFieldExtension

/-! The value of the geometric fiber isomorphism under field extension,
including transport along the proved equality of its geometric basepoint. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

def finiteEtaleFiberExtensionTransport {X : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [Field Ω'] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (ι : CommRingCat.of Ω ⟶ CommRingCat.of Ω') (ξ' : Spec (.of Ω') ⟶ X)
    (h : Spec.map ι ≫ ξ = ξ') : finiteEtaleGeometricFiber ξ ≅ finiteEtaleGeometricFiber ξ' :=
  finiteEtaleFiberExtensionIso ξ ι ≪≫ eqToIso (congrArg finiteEtaleGeometricFiber h)

theorem finiteEtaleFiberExtensionTransport_apply {X : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [Field Ω'] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (ι : CommRingCat.of Ω ⟶ CommRingCat.of Ω') (ξ' : Spec (.of Ω') ⟶ X)
    (h : Spec.map ι ≫ ξ = ξ') (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber ξ).obj Y) :
    ((finiteEtaleFiberExtensionTransport ξ ι ξ' h).hom.app Y p).val = Spec.map ι ≫ p.val := by
  subst ξ'
  rfl

end Ladic
