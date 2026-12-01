/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeLaurentRigiditySource

/-! The specific subgroup used in the Ree comparison is the full
point stabilizer for the Kummer cover over the completed Laurent base.
Its action on the original affine parameter is field precomposition. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic RigidityInertia
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {n : ℕ} (hn : 1≤n) (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn=reeFreeGroupPoint n)
variable (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
variable (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
variable (hsub : (reeMarkedKummerFundamentalMap hn x hx).range=deck.ker)
local notation "i" => CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom
local notation "w" => reeFreeFiberBasePoint n (reeLaurentFreePoint n)
local notation "I" => reeLaurentInertiaToGlobalFundamentalGroup n
local notation "J" => (reeOriginalFourierFillMap hn x hx deck hsub inj).comp (reeCoverInertiaUp n deck)
local notation "z" => Spec.map i ≫ x

include hsub in
theorem reeRigidityInertiaKernel (g : ReeLaurentAbsoluteGaloisGroup n) :
    g∈(deck.comp I).ker ↔ (reeLaurentGaloisSpecIso n g).hom ≫ z=z := by
  change I g∈deck.ker ↔ _
  rw [←hsub]
  exact fieldLoop_mem_range_iff (reeMarkedKummerToFree hn) x (reeFreeGroupPoint n) hx i w
    (reeGenericToLaurentClosure_freeBase n) (reeLaurentGaloisSpecIso n g) (reeLaurentGaloisSpecIso_freeBase n g)

theorem reeRigidityInertiaOnCover (g : (deck.comp I).ker) :
    (reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj).symm (reeCoverInertiaUp n deck g)=
      fieldLoop x i z rfl (reeLaurentGaloisSpecIso n g.val)
        ((reeRigidityInertiaKernel hn x hx deck hsub g.val).mp g.property) := by
  apply (reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (fieldLoop_map (reeMarkedKummerToFree hn) x (reeFreeGroupPoint n) hx i z rfl w
    (by rw [Category.assoc,hx]; exact reeGenericToLaurentClosure_freeBase n) (reeGenericToLaurentClosure_freeBase n)
    (reeLaurentGaloisSpecIso n g.val) ((reeRigidityInertiaKernel hn x hx deck hsub g.val).mp g.property)
    (reeLaurentGaloisSpecIso_freeBase n g.val)).symm

private abbrev affInclusion (n : ℕ) := multiplicativeLineInclusion (LaurentTower.Constants n)
private abbrev affinePoint {n : ℕ} (x : Spec (.of (reeLaurentClosure n)) ⟶ actualGm n) :=
  (x ≫ affInclusion n) ≫ reeAffineFourierFrobenius n

theorem reeRigidityInertiaOnAffine (g : (deck.comp I).ker) :
    J g=fieldLoop (reeOriginalFourierPoint x) i (affinePoint z) (by simp only [reeOriginalFourierPoint,affinePoint,affInclusion,Category.assoc])
      (reeLaurentGaloisSpecIso n g.val) (by
        have hs := (reeRigidityInertiaKernel hn x hx deck hsub g.val).mp g.property
        unfold affinePoint
        rw [←Category.assoc,←Category.assoc,hs]) := by
  change reeOriginalFourierFundamentalMap x ((reeMarkedKummerSubgroupEquiv hn x hx deck hsub inj).symm
    (reeCoverInertiaUp n deck g))=_
  rw [reeRigidityInertiaOnCover]
  let s := reeLaurentGaloisSpecIso n g.val
  have hs := (reeRigidityInertiaKernel hn x hx deck hsub g.val).mp g.property
  have hs' : s.hom ≫ z ≫ affInclusion n=z ≫ affInclusion n := by rw [←Category.assoc,hs]
  have hi := fieldLoop_map (affInclusion n) x _ rfl i z rfl _ rfl (by rw [Category.assoc]) s hs hs'
  have hf := fieldLoop_map (reeAffineFourierFrobenius n) (x ≫ affInclusion n) _ rfl i (z ≫ affInclusion n)
    (by rw [Category.assoc]) _ rfl (by simp only [Category.assoc]) s hs'
    (by rw [←Category.assoc,hs'])
  change finiteEtaleBaseChangeFundamentalGroupMap (reeAffineFourierFrobenius n) _
    (finiteEtaleBaseChangeFundamentalGroupMap (affInclusion n) x _)=_
  change finiteEtaleBaseChangeFundamentalGroupMap (affInclusion n) x _=_ at hi
  rw [hi]
  exact hf

end Ree.RationalEquationField
