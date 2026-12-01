/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleModuleClassicalDescent

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Classical set sheaves over an affine base are closed under finite limits. -/
theorem etaleClassical_of_finiteLimit (R : Type u) [CommRing R]
    {D : Type w} [SmallCategory D] [FinCategory D]
    (F : D ⥤ Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (c : Cone F) (hc : IsLimit c)
    (h : ∀ j, ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage (F.obj j)) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage c.pt := by
  apply (etaleInverseImage_counit_isIso_iff R c.pt).mp
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI (j : D) : IsIso ((Functor.whiskerLeft F A.counit).app j) :=
    (etaleInverseImage_counit_isIso_iff R (F.obj j)).mpr (h j)
  haveI : IsIso (Functor.whiskerLeft F A.counit) := NatIso.isIso_of_isIso_app _
  exact natTrans_isIso_at_limit F A.counit c hc

/-- The chosen pointwise product of classical set sheaves is classical. -/
theorem etaleClassical_tensor (R : Type u) [CommRing R]
    (T V : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (hT : ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T)
    (hV : ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage V) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage (T ⊗ V) :=
  (etaleInverseImage_counit_isIso_iff R _).mp (etaleSetCounit_tensor_isIso R T V hT hV)

end Ladic
