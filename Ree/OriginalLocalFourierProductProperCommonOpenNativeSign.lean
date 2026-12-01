/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProductLaurentNativeSign
public import Ree.OriginalLocalFourierProductProperCommonOpenCoefficient

/-! The geometric original product sign and proper common-open reflection
agree under the constructed original cover comparison. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalLocalFourierProductProperCommonOpenIso_nativeSign (n : ℕ) (s : Kˣ) :
    (originalLocalFourierProductCoverAction n s (-1, 1)).inv.left ≫
      (originalLocalFourierProductProperCommonOpenIso n s).hom =
    (originalLocalFourierProductProperCommonOpenIso n s).hom ≫
      Spec.map (CommRingCat.ofHom (InfinityChart.overlapReflection n (s : K) s.ne_zero).toRingHom) := by
  let A := originalLocalFourierProductLaurentCubicIso n s
  let B := InfinityChart.originalFourierLaurentCubicOpenIso n (s : K)
  let R := Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicReflection n (s : K)))
  let D := (originalLocalFourierProductCoverAction n s (-1, 1)).inv.left
  let S := Spec.map (CommRingCat.ofHom
    (InfinityChart.overlapReflection n (s : K) s.ne_zero).toRingHom)
  have ha : D ≫ A.inv = A.inv ≫ R := by
    apply (cancel_mono A.hom).mp
    calc
      _ = D := by rw [Category.assoc, A.inv_hom_id, Category.comp_id]
      _ = A.inv ≫ (A.hom ≫ D) := (Iso.inv_hom_id_assoc A D).symm
      _ = A.inv ≫ (R ≫ A.hom) := congrArg (fun f => A.inv ≫ f)
        (originalLocalFourierProductLaurentCubicIso_nativeSign n s).symm
      _ = _ := (Category.assoc _ _ _).symm
  have hb : R ≫ B.hom = B.hom ≫ S := by
    apply (cancel_mono B.inv).mp
    calc
      _ = R := by
        rw [Category.assoc, B.hom_inv_id]
        change R ≫ 𝟙 (Spec (.of (PrimeASAlgebra 3
          (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K)))))) = R
        exact Category.comp_id R
      _ = B.hom ≫ (B.inv ≫ R) := (Iso.hom_inv_id_assoc B R).symm
      _ = B.hom ≫ (S ≫ B.inv) := congrArg (fun f => B.hom ≫ f)
        (InfinityChart.originalFourierLaurentCubicOpenIso_reflection n (s : K) s.ne_zero).symm
      _ = _ := (Category.assoc _ _ _).symm
  change D ≫ (A.inv ≫ B.hom) = (A.inv ≫ B.hom) ≫ S
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ B.hom) ha).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun f => A.inv ≫ f) hb).trans (Category.assoc _ _ _).symm)))

end Ree
