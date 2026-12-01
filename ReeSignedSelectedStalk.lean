/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedSelectedComparison
import ReeSelectedGaussianCoordinates
import ReeSignedOriginCharacter
import ReeGeometrySelectedPairs

/-! Compose the cohomology of the signed Fourier stalk with the selected
comparison on the same proper curve. The chart transition hypothesis here
refers to the original affine and residue actions at that completed point. -/
noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Ree.LaurentTower Ree.FourierGrossStalk
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def SelectedAction {X B U : Type*} (e : X → B) (i : B → U) (r : X → X) (u : U → U) : Prop :=
  ∀ x, i (e (r x)) = u (i (e x))

private theorem restrict_action {E X A B U V : Type*} [Field E]
    [AddCommGroup X] [Module E X] [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
    (f : X ≃ₗ[E] A) (e : B ≃ₗ[E] A) (i : B → U) (j : A → V)
    (t : U ≃ V) (square : ∀ b, j (e b) = t (i b)) (x : X)
    (ρ : X → X) (u : U → U) (v : V → V)
    (hf : j (f (ρ x)) = v (j (f x))) (ht : ∀ z, t (u z) = v (t z)) :
    i (e.symm (f (ρ x))) = u (i (e.symm (f x))) := by
  apply t.injective
  rw [← square, e.apply_symm_apply, hf, ht, ← square, e.apply_symm_apply]

private theorem restrict_point_action {E : Type} [Field E]
    {D : Type*} [Category D] (P : D ⥤ ModuleCat E) {Z : D} (a : P ⟶ P)
    {A B U V : Type*} [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
    [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
    (f : P.obj Z ≃ₗ[E] A) (e : B ≃ₗ[E] A) (t : U ≃ₗ[E] V) (i : B → U) (j : A → V)
    (r : Module.End E (P.obj Z)) (u : U →ₗ[E] U) (v : V →ₗ[E] V)
    (h : r = (a.app Z).hom) (square : ∀ b, j (e b) = t (i b))
    (hf : FillingCompatible P f a j v) (ht : t.toLinearMap.comp u = v.comp t.toLinearMap) :
    SelectedAction (f.trans e.symm) i r u := by
  intro x
  apply restrict_action f e i j t.toEquiv square x r u v
  · rw [h]
    exact hf x
  · exact fun z => DFunLike.congr_fun ht z

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : Ω)]
variable (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]
local notation "E" => primeCoefficientField 3 ℓ
local notation "sv" => signedChartCompleteUnit hn ι
local notation "j" => originalGeometryFibreOpen n (sv : Ω) (signedChartCompleteUnit hn ι).ne_zero
local notation "Q" => ReeTransitionData.compactPair (k := k) (originalReeDeckResidue n true 0)
local notation "C" => ReeTransitionData.compactPair (k := k) (originalReeDeckResidue n false 1)
variable (comp : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ))
  (S : SignedSelectedComparison hn ι ℓ k)
  (M : SignedFourierStalkMonodromy hn ι ℓ)

include comp S in
def signedResidueStalkIso :
    SignedFourierStalk hn ι ℓ ≃ₗ[E] signedSelectedResidue (n := n) ℓ k := by
  exact (signedChartFillingIso hn ι ℓ comp).trans S.selected.symm

variable (g : ReeLaurentAbsoluteGaloisGroup n) (σ : Ω ≃+* Ω)
  (he : ∀ x, σ (ι x) = ι (g x))

include he in
theorem signedStalkScale_eq :
    signedInertiaScale hn ι σ = signedChartTameMultiplier hn ι g := by
  apply mul_right_cancel (b := signedChartCompleteUnit hn ι)
  apply Units.ext
  exact (signedInertiaScale_input hn ι σ).symm.trans (signedChartTameMultiplier_action hn ι g σ he)

def SignedModelNaturality (d : ReeTransitionData n) : Prop :=
  ∀ (a : CompactPairAut j),
    a.affine.hom = Spec.map (CommRingCat.ofHom (originalGeometryProductRingAction n σ sv
      (signedChartTameMultiplier hn ι g) (signedChartTameMultiplier_action hn ι g σ he)
      (signedChartTameMultiplier_order hn ι g)).toRingHom) →
    SmoothChartHOneNatural E S.whole.toLinearMap (d.compactPair (k := k)) a

theorem signedSelectedStalk_action (d : ReeTransitionData n)
    (natural : SignedModelNaturality hn ι ℓ k S g σ he d)
    : SelectedAction (signedResidueStalkIso hn ι ℓ k comp S)
      (fun x : signedSelectedResidue (n := n) ℓ k => (x : CompactHOne E (reeResidueOpen n k)))
      ((M.global hn ι ℓ).comp (reeLaurentInertiaToGlobalFundamentalGroup n) g)
      (compactHOneAction E (d.compactPair (k := k))) := by
  letI := signedChartCompleteConstants ι
  obtain ⟨a, ha, hf⟩ := originalStalk_actualInertia (F := Constants n) n sv (signedChartTameMultiplier hn ι g) σ
    (signedChartTameMultiplier_action hn ι g σ he) (signedChartTameMultiplier_order hn ι g)
    ℓ (signedInertia_constants ι g σ he) comp
  exact restrict_point_action (Suzuki.pointSections E (signedChartCompleteFourierPoint hn ι))
    (Suzuki.pointSectionsAction E (signedChartCompleteFourierPoint hn ι)
      (Scheme.Spec.mapIso σ.toCommRingCatIso.op).hom (signedChartCompleteFourierPoint_fixed hn ι g σ he))
    (signedChartFillingIso hn ι ℓ comp) S.selected S.whole Subtype.val Subtype.val
    _ (compactHOneAction E (d.compactPair (k := k))) (compactHOneAction E a)
    (M.global_inertia hn ι ℓ g σ he) S.underlying hf (natural a ha)

end Ree.RationalEquationField
