/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeProperSemilinearInertia
import ReeFourierGrossSemilinearCompare
import ReeFourierGrossParameter
import ReeFourierGrossStalkAction

/-! The affine semilinear lift and the geometric-point lift on the
Cartesian Fourier cover have the same action on the common open. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization Ree.InfinityChart Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]
variable (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
variable (hs : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)

private abbrev j := originalGeometryFibreOpen n (s : K) s.ne_zero
private abbrev α := originalGeometryProductRingAction n σ s η hs hη

/-- Every inertia automorphism acts on the original Fourier stalk through
its semilinear automorphism of the same compactified affine curve. -/
theorem originalStalk_actualInertia (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)] [IsAlgClosed K]
    (fixedF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x)
    (compare : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ)) :
    let E := primeCoefficientField 3 ℓ
    let g := Scheme.Spec.mapIso σ.toCommRingCatIso.op
    let b := descendedPoint (F := F) n s
    let hb := descendedPoint_fixed (F := F) n s η σ hs hη fixedF
    let φ := originalStalk_fillingIso (F := F) n ℓ s compare
    ∃ a : CompactPairAut (j n s),
      a.affine.hom = Spec.map (CommRingCat.ofHom (α n s η σ hs hη).toRingHom) ∧
      FillingCompatible (Suzuki.pointSections E b) φ (Suzuki.pointSectionsAction E b g.hom hb)
        (fun z : originalCharacter n ℓ s => (z : CompactHOne E (j n s))) (compactHOneAction E a) := by
  let g := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  let hb := descendedPoint_fixed (F := F) n s η σ hs hη fixedF
  obtain ⟨a, ha, hp⟩ := originalGeometryInertiaCompactPair_native n σ s η hs hη
  obtain ⟨a₀, ho⟩ := originalGeometryFibreInertia_preservesOpen n s η σ hs hη a ha
  have ht := originalOpenInertia_toTotal (F := F) n s η σ hs hη fixedF a ha a₀ ho
  exact ⟨a, ha, originalStalk_filling_action (F := F) n ℓ s compare g hb a₀ a ho ht hp⟩

end Ree.FourierGrossStalk
