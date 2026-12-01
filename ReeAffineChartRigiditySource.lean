/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKummerRigiditySource
import ReeFourierGrossOrbitPoint
import ReeLaurentPowerRigiditySource

/-! The Laurent lift over the Gross quotient has t^e equal to the
inverse uniformizer of the completed base. Its Fourier coordinate is
t^q, and its coefficients are the chosen Laurent constants. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n : ℕ} (hn : 1≤n) (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn=reeFreeGroupPoint n)
local notation "k" => LaurentTower.Constants n
local notation "B" => LaurentTower.Base n
local notation "L" => reeLaurentClosure n
local notation "i" => CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom
local notation "z" => Spec.map i ≫ x
local instance : Algebra k L := signedChartLaurentConstants n

def reeRigidityUpperRing : LaurentPolynomial k →+* L := (Spec.preimage z).hom
def reeRigidityUpperParameter : Lˣ := Units.map (reeRigidityUpperRing x).toMonoidHom (laurentPowerVariableUnit k)

include hx in
private theorem upperRing_downstairs :
    (reeRigidityUpperRing x).comp (laurentPowerRingHom k (e n))=
      LaurentPolynomial.eval₂ (algebraMap k L) ((signedChartLaurentUnit hn)^(q n-1)) := by
  have hp : z ≫ reeMarkedKummerToFree hn=reeFreeFiberBasePoint n (reeLaurentFreePoint n) := by
    rw [Category.assoc,hx]
    exact reeGenericToLaurentClosure_freeBase n
  have hf : reeMarkedKummerToFree hn ≫ (originalOrbitBranchGmIso hn).hom=fourierDegreeEParameterMap k n := by
    unfold reeMarkedKummerToFree
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have h : z ≫ fourierDegreeEParameterMap k n=reeOrbitBranchLaurentPoint hn := by
    rw [←hf,←Category.assoc,hp]
    exact Category.assoc _ _ _
  rw [reeOrbitBranchLaurentPoint_eq hn] at h
  have hz : Spec.map (CommRingCat.ofHom (reeRigidityUpperRing x))=z := Spec.map_preimage _
  rw [←hz] at h
  unfold markedScaledPoint at h
  simp only [neg_neg,map_one,one_mul] at h
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (laurentPowerRingHom k (e n)))=_ at h
  rw [←Spec.map_comp,←CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

include hx in
theorem reeRigidityUpperRing_constants (c : k) : reeRigidityUpperRing x (LaurentPolynomial.C c)=algebraMap k L c := by
  have h := DFunLike.congr_fun (upperRing_downstairs hn x hx) (LaurentPolynomial.C c)
  simpa only [RingHom.comp_apply,laurentPowerRingHom,LaurentPolynomial.eval₂_C] using h

include hx in
theorem reeRigidityUpperParameter_power :
    ((reeRigidityUpperParameter x : L)^e n)=algebraMap B L (originalBranchLaurentParameter hn) := by
  have h := DFunLike.congr_fun (upperRing_downstairs hn x hx) (LaurentPolynomial.T 1)
  change (reeRigidityUpperRing x) (laurentPowerRingHom k (e n) (LaurentPolynomial.T 1))=_ at h
  rw [laurentPowerRingHom_variable,map_pow,LaurentPolynomial.eval₂_T,zpow_one] at h
  change ((reeRigidityUpperParameter x : L)^e n)=((signedChartLaurentUnit hn : L)^(q n-1)) at h
  rw [h]
  change (algebraMap (LaurentTower.Extension n) L (signedChartCompletedTower hn (LaurentTower.originalClusterS n)))^(q n-1)=_
  rw [←map_pow,signedChartCompletedTower_input,←IsScalarTower.algebraMap_apply]

include hx in
private theorem upperRing_eval : reeRigidityUpperRing x=LaurentPolynomial.eval₂ (algebraMap k L) (reeRigidityUpperParameter x) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C,
      LaurentPolynomial.eval₂_C]
    exact reeRigidityUpperRing_constants hn x hx c
  · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X,
      LaurentPolynomial.eval₂_T,zpow_one]
    rfl

include hx in
theorem reeRigidityAffineParameter :
    Spec.map i ≫ reeOriginalFourierPoint x=Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom (algebraMap k L) ((reeRigidityUpperParameter x : L)^q n))) := by
  change Spec.map i ≫ (x ≫ multiplicativeLineInclusion k) ≫ reeAffineFourierFrobenius n=_
  rw [←Category.assoc,←Category.assoc]
  have hz : z=Spec.map (CommRingCat.ofHom (reeRigidityUpperRing x)) := (Spec.map_preimage _).symm
  rw [hz,upperRing_eval hn x hx]
  unfold multiplicativeLineInclusion reeAffineFourierFrobenius
  rw [←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp]
  apply congrArg (fun g => Spec.map (CommRingCat.ofHom g))
  apply Polynomial.ringHom_ext
  · intro c
    simp [LaurentPolynomial.eval₂_C]
  · simp [Polynomial.toLaurent_X_pow,LaurentPolynomial.eval₂_T]

private theorem rigidityConstants_tower (n : ℕ) (c : LaurentTower.Constants n) :
    letI := signedChartLaurentConstants n
    algebraMap (LaurentTower.Constants n) (reeLaurentClosure n) c=algebraMap (LaurentTower.Base n) (reeLaurentClosure n)
      (algebraMap (LaurentTower.Constants n) (LaurentTower.Base n) c) := by
  rw [IsScalarTower.algebraMap_apply (LaurentTower.Base n) (LaurentTower.Extension n) (reeLaurentClosure n)]
  change algebraMap (LaurentTower.Extension n) (reeLaurentClosure n)
    (algebraMap (Base n) (LaurentTower.Extension n) (RatFunc.C c))=_
  apply congrArg (algebraMap (LaurentTower.Extension n) (reeLaurentClosure n))
  change algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
    (algebraMap (Base n) (LaurentTower.Base n) (algebraMap (LaurentTower.Constants n) (Base n) c))=_
  apply congrArg (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n))
  change algebraMap (Base n) (LaurentTower.Base n) (RatFunc.C c)=_
  rw [←RatFunc.algebraMap_C,←IsScalarTower.algebraMap_apply (Polynomial (LaurentTower.Constants n)) (Base n) (LaurentTower.Base n)]
  change algebraMap (Polynomial (LaurentTower.Constants n)) (LaurentSeries (LaurentTower.Constants n)) (C c)=algebraMap _ (LaurentSeries _) c
  simp only [Polynomial.algebraMap_hahnSeries_apply,Polynomial.coe_C,HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

/-- The old Laurent base is exactly the complete field in 1/ξ. -/
def reeRigidityLowerChart : LaurentSeries k →ₐ[k] L where
  toRingHom := (algebraMap B L).comp (originalOrbitBranchCompletedLaurentAlgEquiv hn).toRingHom
  commutes' c := by
    change algebraMap B L (originalOrbitBranchCompletedLaurentAlgEquiv hn (algebraMap k _ c))=_
    rw [AlgEquiv.commutes,rigidityConstants_tower n]

include hx in
theorem reeRigidityLowerChart_parameter :
    ((reeRigidityUpperParameter x : L)⁻¹)^e n=reeRigidityLowerChart hn (RigidityLaurent.parameter k) := by
  rw [inv_pow,reeRigidityUpperParameter_power hn x hx]
  change _=algebraMap B L (originalOrbitBranchCompletedLaurentAlgEquiv hn (HahnSeries.single (1 : ℤ) (1 : k)))
  rw [originalOrbitBranchCompletedLaurentAlgEquiv_X,map_inv₀]

theorem reeRigidityLowerChart_range (g : L ≃+* L) :
    (∀ y,g (reeRigidityLowerChart hn y)=reeRigidityLowerChart hn y) ↔
      ∀ v : B,g (algebraMap B L v)=algebraMap B L v := by
  constructor
  · intro h v
    obtain ⟨y,rfl⟩ := (originalOrbitBranchCompletedLaurentAlgEquiv hn).surjective v
    exact h y
  · intro h y
    exact h _

include hx in
/-- The geometric stabilizer of the lifted Kummer point fixes exactly
its parameter, since the Laurent coefficients come from the base. -/
theorem reeRigidityLocalPoint_fixed (g : ReeLaurentAbsoluteGaloisGroup n) :
    (reeLaurentGaloisSpecIso n g).hom ≫ z=z ↔ g (reeRigidityUpperParameter x : L)=reeRigidityUpperParameter x := by
  have hz : z=Spec.map (CommRingCat.ofHom (reeRigidityUpperRing x)) := (Spec.map_preimage _).symm
  rw [hz]
  change Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ Spec.map _=Spec.map _ ↔ _
  rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
  constructor
  · intro h
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) (LaurentPolynomial.T 1)
  · intro ht
    apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C,
        reeRigidityUpperRing_constants hn x hx]
      rw [rigidityConstants_tower n]
      exact g.commutes (algebraMap k B c)
    · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X]
      exact ht

end Ree.RationalEquationField
