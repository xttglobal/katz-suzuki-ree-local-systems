/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKatzOriginalAffineEndpoint

/-! Transfer the full Suzuki image by the Kummer isomorphism of the Fourier
sheaves and the geometric surjectivity of filling the puncture. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem nonabelian_suzuki {n : ℕ} (hn : 1 ≤ n) : ∃ x y : G n, x*y ≠ y*x := by
  letI : IsSimpleGroup (G n) := suzukiSimpleGroup_isSimple hn
  by_contra! h
  have comm : IsMulCommutative (G n) := ⟨⟨h⟩⟩
  have bot := (commutator_eq_bot_iff (G n)).mpr comm
  rw [suzukiSimpleGroup_perfect hn] at bot
  exact top_ne_bot bot

private theorem kummerSource_fullImage {n : ℕ} (hn : 1 ≤ n)
    {Γ Δ C S : Type*} [Group Γ] [Group Δ] [CommGroup C] [Group S]
    (d : Γ →* C) (p : Δ →* Γ) (ran : p.range = d.ker) (r : Γ →* S)
    (e : r.range ≃* G n) : (r.comp p).range = r.range := by
  letI : IsSimpleGroup (G n) := suzukiSimpleGroup_isSimple hn
  let π := e.toMonoidHom.comp r.rangeRestrict
  have onto := Katz.KummerRigidity.simpleImage_surjects_on_ker d π
    (e.surjective.comp r.rangeRestrict_surjective) (nonabelian_suzuki hn)
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨p x,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := onto (π a)
    have mem : b.val ∈ p.range := ran.symm ▸ b.property
    obtain ⟨x,hx⟩ := mem
    refine ⟨x, ?_⟩
    change r (p x) = r a
    rw [hx]
    exact congrArg Subtype.val (e.injective hb)

theorem affineImage_from_kummer {n : ℕ} (hn : 1 ≤ n) {Γ Δ A C : Type*}
    [Group Γ] [Group Δ] [Group A] [CommGroup C] {E V W : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    (d : Γ →* C) (p : Δ →* Γ) (ran : p.range = d.ker) (j : Δ →* A)
    (onto : Function.Surjective j) (r : Representation E Γ V) (a : Representation E A W)
    (iso : Representation.Equiv (r.comp p) (a.comp j))
    (image : Nonempty (r.toHomUnits.range ≃* G n)) : Nonempty (a.toHomUnits.range ≃* G n) := by
  obtain ⟨e⟩ := image
  have src := kummerSource_fullImage hn d p ran r.toHomUnits e
  have src' : (r.comp p).toHomUnits.range = r.toHomUnits.range := by
    have comp : (r.comp p).toHomUnits = r.toHomUnits.comp p := MonoidHom.ext fun _ => Units.ext rfl
    rw [comp, src]
  have ker := equiv_ker (r.comp p) (a.comp j) iso
  let eq := (QuotientGroup.quotientKerEquivRange (a.comp j).toHomUnits).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq ker.symm).trans (QuotientGroup.quotientKerEquivRange (r.comp p).toHomUnits))
  exact ⟨(MulEquiv.subgroupCongr (surjectivePullback_range j onto a).symm).trans
    (eq.trans ((MulEquiv.subgroupCongr src').trans e))⟩

open Representation
local notation "kbar" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    (K : ClosureKummerMark n C) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : kbar)] [Fintype (SuzukiField n)ˣ]
variable (P : PublishedSuzukiCover n C.value) (inputs : FourierComparisonInputs ℓ)
    (desc : ∀ κ, closedDescendedAction n C κ ℓ)
    [fd : ∀ κ, FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
    (rankD : ∀ κ, finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)
    (subgroup : ConnectedRegularCoverSubgroup) (invariance : FrobeniusFactorEtaleInvariance)
    (original : closureOriginalAffineStalks n C K ℓ)
local notation "Ebar" => AlgebraicClosure (fourthCoefficientField ℓ)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "deck" => closureKummerDeck n C K
local notation "extended" => closureExtendedAction n C ℓ desc rankD
local notation "originalAction" => closureOriginalAffineRepresentation n C K ℓ original
local notation "powers" => closureAffinePowerEquiv n C K invariance

/-- At an affine geometric point of Katz's original Airy sheaf the image is
the full Suzuki group. The dense-open surjectivity used here is for the
inverse Kummer coordinate. The proof needs no comparison of the original
and descended global groups as a separate input. -/
theorem katzSuzukiAffineImage_viaKummer (hn : 1 ≤ n) (hℓ : ℓ ≠ 2) (std : CompleteValuationTheory)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter C.value)
    (ramification : LaurentKummerRamification)
    (table : BorelDegreeBound n Ebar) (exceptional : ExceptionalCharacters n Ebar)
    (localIrred : ∀ κ, (closureStalkRepresentation n C κ ℓ inputs.transport).IsIrreducible)
    (absIrred : ∀ κ, Representation.IsIrreducible ((extended κ).comp (closureInertiaMap n C)))
    (stalks : ∀ κ, closureOriginalStalkFunctoriality n C K ℓ desc rankD subgroup invariance original κ)
    (fills : closureGrossFilling n C K P subgroup)
    (rigid : closureOriginalOnePunctureRigidity n C K ℓ P subgroup invariance original)
    (ontoFill : Function.Surjective (Dgm).fill)
    (changeBase : WittCompactBaseChange ℓ) (scale : WittCompactScaleInvariance ℓ) :
    ∃ γ : kbarˣ, let H := (originalAction γ).toHomUnits.range
      geometricMatrixPoints (D n) H = (H : Set _) ∧ Nonempty (H ≃* G n) := by
  obtain ⟨κ, compare⟩ := closureNormalizedImage n C P K ℓ hn std orbits ramification table exceptional
  letI := localIrred κ
  let ri := closureRigidityInputFromOriginal n C K ℓ P desc rankD subgroup invariance original stalks fills rigid
  have normalized := compare (desc κ) (rankD κ) (absIrred κ)
    (closureKatzChartKernel n C κ ℓ std hn hℓ inputs (desc κ) (rankD κ))
    (closureAiryPhysicalRigidity n C K ℓ P desc rankD subgroup ri κ ramification changeBase scale)
  have extImage := (suzukiScalarExtension_image n _ (rankD κ)).mp normalized
  obtain ⟨γ, ⟨norm⟩⟩ := normalizedKummerFourierIso_actualMaps kbar n ℓ κ changeBase scale
  obtain ⟨e⟩ := stalks κ γ norm
  have ran : (Dgm).cover.range = (deck).ker := by
    rw [← (Dgm).overCover]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ((Dgm).identify a).property
    · intro hx
      exact ⟨(Dgm).identify.symm ⟨x,hx⟩, congrArg Subtype.val ((Dgm).identify.apply_symm_apply _)⟩
  have full := affineImage_from_kummer hn (deck) (Dgm).cover ran ((powers γ).toMonoidHom.comp (Dgm).fill)
    ((powers γ).surjective.comp ontoFill) (extended κ) (originalAction γ) e extImage
  obtain ⟨iso⟩ := full
  letI := Finite.of_injective _ iso.injective
  exact ⟨γ, finite_geometricMatrixPoints _ _, ⟨iso⟩⟩

end Suzuki.GrossMonodromy
