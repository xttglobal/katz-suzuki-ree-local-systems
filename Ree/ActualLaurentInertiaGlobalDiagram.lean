/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGenericLaurentBasepointComparison
public import Ladic.TorsorFiberMonodromyBasepoint

/-! Compatibility of the geometric basepoint comparison with the
original torsor quotient and the Laurent local Borel quotient. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem reeGenericLaurentFundamentalGroupEquiv_monodromy (n : ℕ)
    (α : reeLaurentFreeFundamentalGroup n) :
    reeFreeGeometricMonodromy n ((reeGenericLaurentFundamentalGroupEquiv n).symm α) =
      reeLaurentFreeMonodromy n α := by
  exact torsorFiberMonodromy_iso (reeFreeFiniteEtaleObject n) (reeFreeFiniteEtaleDeckAction n)
    (reeFreeFiberPoint n (reeFreeGenericPoint n)) (reeFreeFiberPoint n (reeLaurentFreePoint n))
    (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n))
    (reeFreeFiniteEtaleFiber_regular n (reeLaurentFreePoint n)) (reeGenericLaurentFiberIso n)
    (reeGenericLaurentFiberIso_torsorPoint n) α

theorem reeLaurentInertiaToGlobalFundamentalGroup_quotient (n : ℕ) :
    (reeFreeGeometricMonodromy n).comp (reeLaurentInertiaToGlobalFundamentalGroup n) =
      (matrixGroupBorel n).comp (reeLaurentInertiaQuotient n) := by
  apply MonoidHom.ext
  intro σ
  exact (reeGenericLaurentFundamentalGroupEquiv_monodromy n
    (reeLaurentInertiaToFundamentalGroup n σ)).trans
      (reeLaurentFreeMonodromy_localGalois n σ)

end Ree.RationalEquationField
