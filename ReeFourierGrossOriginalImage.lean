/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossAdditive
import Mathlib.RepresentationTheory.Intertwining

/-! Geometric monodromy on the original additive parameter line. The
multiplicative open inclusion is followed by the relative Frobenius. Its
induced fundamental-group map is surjective by the open restriction and
topological invariance theorems for finite étale covers. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Representation Module
set_option autoImplicit false
set_option maxHeartbeats 350000

abbrev reeOriginalFourierPoint {n : ℕ} (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n) :=
  (x ≫ multiplicativeLineInclusion (LaurentTower.Constants n)) ≫ reeAffineFourierFrobenius n

/-- The étale fundamental-group map to the original Fourier line. -/
def reeOriginalFourierFundamentalMap {n : ℕ}
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n) :
    FiniteEtaleFundamentalGroup x →* FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) :=
  (finiteEtaleBaseChangeFundamentalGroupMap (reeAffineFourierFrobenius n)
    (x ≫ multiplicativeLineInclusion (LaurentTower.Constants n))).comp
      (finiteEtaleBaseChangeFundamentalGroupMap
        (multiplicativeLineInclusion (LaurentTower.Constants n)) x)

private def imageEquivOfPullback
    {E Γ Δ V W : Type*} [Field E] [Group Γ] [Group Δ]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (j : Γ →* Δ) (onto : Function.Surjective j)
    {r : Representation E Γ V} {s : Representation E Δ W} (e : r.Equiv (s.comp j)) :
    r.asGroupHom.range ≃* s.asGroupHom.range := by
  let a := r.asGroupHom
  let b := Representation.asGroupHom (s.comp j)
  have hab : a.ker = b.ker := by
    ext x
    change a x = 1 ↔ b x = 1
    have h : e.conj (r x) = s (j x) := e.conj_apply_self x
    have hUn : e.conj 1 = 1 := by
      ext x
      exact e.toLinearEquiv.apply_symm_apply x
    constructor
    · intro hx
      apply Units.ext
      change s (j x) = 1
      have hx' : r x = 1 := congrArg Units.val hx
      rw [← h, hx', hUn]
    · intro hx
      apply Units.ext
      change r x = 1
      have hx' : s (j x) = 1 := congrArg Units.val hx
      exact e.conj.injective (h.trans (hx'.trans hUn.symm))
  have hMap : a.ker.map (MulEquiv.refl Γ).toMonoidHom = b.ker := by
    change a.ker.map (MonoidHom.id Γ) = b.ker
    rw [Subgroup.map_id, hab]
  have hRange : b.range = s.asGroupHom.range := by
    ext z
    constructor
    · rintro ⟨y, hy⟩
      have h : s (j y) = z.val := congrArg Units.val hy
      exact ⟨j y, Units.ext h⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := onto y
      have h : s (j x) = z.val := congrArg Units.val hy
      exact ⟨x, Units.ext h⟩
  exact (QuotientGroup.quotientKerEquivRange a).symm.trans
    ((QuotientGroup.congr _ _ (MulEquiv.refl Γ) hMap).trans
      ((QuotientGroup.quotientKerEquivRange b).trans (MulEquiv.subgroupCongr hRange)))

/-- The image on the affine parameter line is the image already
calculated on the signed Kummer cover, using the finite-étale realization
of the exact sheaf isomorphism `reeMarkedKummer_affineFourierIso`. -/
def reeOriginalFourier_imageEquiv {n : ℕ}
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (onto : Function.Surjective (reeOriginalFourierFundamentalMap x))
    {E V W : Type*} [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (r : Representation E (FiniteEtaleFundamentalGroup x) V)
    (a : Representation E (FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x)) W)
    (sectionIso : Representation.Equiv r (a.comp (reeOriginalFourierFundamentalMap x))) :
    r.asGroupHom.range ≃* a.asGroupHom.range :=
  imageEquivOfPullback _ onto sectionIso

end Ree.RationalEquationField
