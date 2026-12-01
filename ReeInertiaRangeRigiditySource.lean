/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeAffineChartRigiditySource
import ReeStandardInfinityRigiditySource
import ReeFullInertiaRigiditySource

/-! The image of the precise Laurent/Kummer inertia map in the original
Ree affine endpoint equals the image of the entire inertia group of
infinity for the original affine coordinate. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial Katz.PolynomialFourier RigidityInertia
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} (hn : 1≤n) (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn=reeFreeGroupPoint n)
variable (deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n)
variable (inj : Function.Injective (reeMarkedKummerFundamentalMap hn x hx))
variable (hsub : (reeMarkedKummerFundamentalMap hn x hx).range=deck.ker)
local notation "k" => LaurentTower.Constants n
local notation "B" => LaurentTower.Base n
local notation "L" => reeLaurentClosure n
local notation "i" => CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom
local notation "I" => reeLaurentInertiaToGlobalFundamentalGroup n
local notation "J" => (reeOriginalFourierFillMap hn x hx deck hsub inj).comp (reeCoverInertiaUp n deck)
local instance : Algebra k L := signedChartLaurentConstants n

private theorem loop_eq_of_same_spec {K F : Type} [Field K] [IsAlgClosed K] [Field F] [IsAlgClosed F]
    {X : Scheme} (b : Spec (.of K) ⟶ X) (e : CommRingCat.of K ⟶ CommRingCat.of F) {z w : Spec (.of F) ⟶ X}
    (hz : Spec.map e ≫ b=z) (hw : Spec.map e ≫ b=w) (s : Spec (.of F) ≅ Spec (.of F))
    (h1 : s.hom ≫ z=z) (h2 : s.hom ≫ w=w) : fieldLoop b e z hz s h1=fieldLoop b e w hw s h2 := by
  subst z w
  rfl

theorem reeRigidityFullInertiaRange :
    ∃ C : InfinityChart (reeOriginalFourierPoint x) i, Set.range C.loop=(J).range := by
  let b := reeRigidityLowerChart hn
  let t := (reeRigidityUpperParameter x : L)
  have alg : Algebra.IsAlgebraic b.fieldRange L := RigidityLaurent.algebraic_larger («B» := B) b.fieldRange.toSubfield
    (by intro z; obtain ⟨y,rfl⟩ := (originalOrbitBranchCompletedLaurentAlgEquiv hn).surjective z; exact ⟨y,rfl⟩)
  obtain ⟨v,c,algv,hval,fix⟩ := RigidityLaurent.full_chart («k» := k) (e n) (e_pos n) (2*n+1) b
    (a := t⁻¹) (reeRigidityLowerChart_parameter hn x hx) alg
  have eval := reeRigidityAffineParameter hn x hx
  change (t⁻¹)^(q n)=_ at hval
  have he : t^q n=(algebraMap k L (c : k)*v (RigidityLaurent.parameter k))⁻¹ := by
    rw [←hval,inv_pow,inv_inv]
  let C : InfinityChart (reeOriginalFourierPoint x) i := ⟨v,algv,c,by rw [eval,←he]⟩
  have fixed (s : L ≃+* L) :
      (∀ y,s (C.series y)=C.series y) ↔ (∀ a : B,s (algebraMap B L a)=algebraMap B L a) ∧ s t=t := by
    rw [show C.series=v by rfl,fix,reeRigidityLowerChart_range hn]
    simp only [map_inv₀,inv_inj]
  refine ⟨C,Set.Subset.antisymm ?_ ?_⟩
  · rintro a ⟨s,rfl⟩
    have hs (y : LaurentSeries k) : s.toRingEquiv (C.series y)=C.series y := s.commutes (C.series.equivFieldRange y)
    obtain ⟨hb,ht⟩ := (fixed _).mp hs
    let g : ReeLaurentAbsoluteGaloisGroup n := { s.toRingEquiv with commutes' := hb }
    have hg : g∈(deck.comp I).ker := (reeRigidityInertiaKernel hn x hx deck hsub g).mpr
      ((reeRigidityLocalPoint_fixed hn x hx g).mpr ht)
    refine ⟨⟨g,hg⟩,?_⟩
    rw [reeRigidityInertiaOnAffine]
    exact loop_eq_of_same_spec _ _ _ _ _ _ _
  · rintro a ⟨g,rfl⟩
    have ht := (reeRigidityLocalPoint_fixed hn x hx g.val).mp
      ((reeRigidityInertiaKernel hn x hx deck hsub g.val).mp g.property)
    have hf := (fixed g.val.toRingEquiv).mpr ⟨g.val.commutes,ht⟩
    let s : L ≃ₐ[C.series.fieldRange] L := { g.val.toRingEquiv with
      commutes' := fun y => by obtain ⟨f,hf'⟩ := y.property; change g.val.toRingEquiv (y : L)=(y : L); rw [←hf']; exact hf f }
    refine ⟨s,?_⟩
    rw [reeRigidityInertiaOnAffine]
    exact loop_eq_of_same_spec _ _ _ _ _ _ _

end Ree.RationalEquationField
