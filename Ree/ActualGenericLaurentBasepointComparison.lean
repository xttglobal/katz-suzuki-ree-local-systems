/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGenericLaurentEmbedding
public import Ladic.FiniteEtaleFiberExtensionTransport

/-! Global/Laurent finite-etale fiber-functor comparison and the correct
local-to-global Borel quotient diagram. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeGenericLaurentFiberIso (n : ℕ) :
    finiteEtaleGeometricFiber (reeFreeFiberBasePoint n (reeFreeGenericPoint n)) ≅
      finiteEtaleGeometricFiber (reeFreeFiberBasePoint n (reeLaurentFreePoint n)) :=
  finiteEtaleFiberExtensionTransport (reeFreeFiberBasePoint n (reeFreeGenericPoint n))
    (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom)
    (reeFreeFiberBasePoint n (reeLaurentFreePoint n)) (reeGenericToLaurentClosure_freeBase n)

theorem reeGenericLaurentFiberIso_torsorPoint (n : ℕ) :
    (reeGenericLaurentFiberIso n).hom.app (reeFreeFiniteEtaleObject n)
        (reeFreeFiberPoint n (reeFreeGenericPoint n)) =
      reeFreeFiberPoint n (reeLaurentFreePoint n) := by
  apply Subtype.ext
  exact (finiteEtaleFiberExtensionTransport_apply
    (reeFreeFiberBasePoint n (reeFreeGenericPoint n))
    (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom)
    (reeFreeFiberBasePoint n (reeLaurentFreePoint n)) (reeGenericToLaurentClosure_freeBase n)
    (reeFreeFiniteEtaleObject n) (reeFreeFiberPoint n (reeFreeGenericPoint n))).trans
      (reeGenericToLaurentClosure_freePoint n)

def reeGenericLaurentFundamentalGroupEquiv (n : ℕ) :
    reeFreeGeometricFundamentalGroup n ≃* reeLaurentFreeFundamentalGroup n :=
  Aut.autMulEquivOfIso (reeGenericLaurentFiberIso n)

def reeLaurentInertiaToGlobalFundamentalGroup (n : ℕ) :
    ReeLaurentAbsoluteGaloisGroup n →* reeFreeGeometricFundamentalGroup n :=
  (reeGenericLaurentFundamentalGroupEquiv n).symm.toMonoidHom.comp
    (reeLaurentInertiaToFundamentalGroup n)

end Ree.RationalEquationField
