/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyClosedImage
import ReeCohomologyClosedChartLocalization
import Ladic.CoefficientCartesianUnitNativeForward
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Geometric inverse image along an open and its closed complement
jointly detect cohomological sheaves. The unit restriction to the closed
subscheme becomes an isomorphism after inverse image there. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T1Space E]
local notation "unit" X => SheafOfModules.unit (largeCoefficientRing X E)

def pullbackSquareIso {X Y V W : Scheme} (a : W ⟶ X) (b : W ⟶ V)
    (f : X ⟶ Y) (g : V ⟶ Y) (h : a ≫ f = b ≫ g) :
    largeCoefficientPullback E f ⋙ largeCoefficientPullback E a ≅
      largeCoefficientPullback E g ⋙ largeCoefficientPullback E b :=
  largeCoefficientPullbackCompIso E a f ≪≫ eqToIso (congrArg (largeCoefficientPullback E) h) ≪≫
    (largeCoefficientPullbackCompIso E b g).symm

theorem openCoverReflectIso {X : Scheme} {J : Type} (V : J → X.ProEt)
    [∀ i, IsOpenImmersion (V i).hom] (hV : ∀ x : X, ∃ i, x ∈ Set.range (V i).hom)
    {M N : SheafOfModules.{1} (largeCoefficientRing X E)} (f : M ⟶ N)
    (hf : ∀ i, IsIso ((largeCoefficientPullback E (V i).hom).map f)) : IsIso f := by
  letI : ∀ i, Etale (V i).hom := fun i => inferInstanceAs (Etale (V i).hom)
  letI : Mono f := Preadditive.mono_of_isZero_kernel f
    (largeCoefficient_isZero_of_etale_cover E V hV _ (fun i => by
      letI := hf i
      exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso _ f)))
  letI : Epi f := coherentLargeCoefficient_epi_of_etale_cover E V hV f (fun i => by
    letI := hf i
    infer_instance)
  exact isIso_of_mono_of_epi f

theorem cartesianUnitForward {Z X V W : Scheme} (g : W ⟶ V) (i : W ⟶ Z) (v : V ⟶ X) (z : Z ⟶ X)
    [IsOpenImmersion v] [IsOpenImmersion i] (h : IsPullback g i v z) :
    (largeCoefficientOpenRestriction E v).map (largeCoefficientUnitForward E z) ≫
        (coefficientCartesianNativeUnitIso g i v z h E).hom =
      (coefficientOpenUnitRestrictionIso E v).hom ≫ largeCoefficientUnitForward E g := by
  ext A
  apply ContinuousMap.ext
  intro x
  let s : C(A.unop.left, ULift.{1} E) := 1
  change s ((pullback.fst (A.unop.hom ≫ v) z).base.hom
      ((proetaleCartesianRestrictionObjIso g i v z h A.unop).hom.base.hom x)) =
    s ((pullback.fst A.unop.hom g).base.hom x)
  exact congrArg (fun f : (pullback A.unop.hom g : Scheme) ⟶ A.unop.left => s (f.base.hom x))
    (proetaleCartesianRestrictionObjIso_fst g i v z h A.unop)

variable {W Z X : Scheme} [IsLocallyNoetherian X] (z : Z ⟶ X) [IsClosedImmersion z]
  (j : W ⟶ X) [IsOpenImmersion j] (hc : Set.range z = (Set.range j)ᶜ)
local notation "V" => X.affineOpenCover

include hc in
theorem openClosed_reflectZero (M : SheafOfModules.{1} (largeCoefficientRing X E))
    (hj : IsZero ((largeCoefficientPullback E j).obj M))
    (hz : IsZero ((largeCoefficientPullback E z).obj M)) : IsZero M := by
  let C (a : (V).I₀) := ProEt.mk ((V).f a)
  letI : ∀ a, Etale (C a).hom := fun a => inferInstanceAs (Etale ((V).f a))
  apply largeCoefficient_isZero_of_etale_cover E C (fun x => ⟨(V).idx x, (V).covers x⟩)
  intro a
  let v := (V).f a
  let u := pullback.fst v j
  let w := pullback.fst v z
  have comp : Set.range w = (Set.range u)ᶜ := by
    rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, hc]; rfl
  apply ClosedChart.jointlyReflectZero E (localClosedChart z a) u comp
  · let A := largeCoefficientPullback E (pullback.snd v j)
    exact (A.map_isZero hj).of_iso ((pullbackSquareIso E u (pullback.snd v j) v j pullback.condition).app M)
  · let A := largeCoefficientPullback E (pullback.snd v z)
    exact (A.map_isZero hz).of_iso ((pullbackSquareIso E w (pullback.snd v z) v z pullback.condition).app M)

include hc in
theorem openClosed_reflectIso {M N : SheafOfModules.{1} (largeCoefficientRing X E)} (f : M ⟶ N)
    (hj : IsIso ((largeCoefficientPullback E j).map f))
    (hz : IsIso ((largeCoefficientPullback E z).map f)) : IsIso f := by
  let A := largeCoefficientPullback E j
  let I := largeCoefficientPullback E z
  letI : PreservesFiniteLimits I := closedPullback_preservesFiniteLimits E z
  letI : I.IsLeftAdjoint := (largeCoefficientPullbackAdjunction E z).isLeftAdjoint
  letI := hj
  letI := hz
  letI : Mono f := Preadditive.mono_of_isZero_kernel f (openClosed_reflectZero E z j hc (kernel f)
    ((isZero_kernel_of_mono (A.map f)).of_iso (PreservesKernel.iso A f))
    ((isZero_kernel_of_mono (I.map f)).of_iso (PreservesKernel.iso I f)))
  letI : Epi f := Preadditive.epi_of_isZero_cokernel f (openClosed_reflectZero E z j hc (cokernel f)
    ((isZero_cokernel_of_epi (A.map f)).of_iso (PreservesCokernel.iso A f))
    ((isZero_cokernel_of_epi (I.map f)).of_iso (PreservesCokernel.iso I f)))
  exact isIso_of_mono_of_epi f

theorem closedUnitForward_pullback_isIso :
    IsIso ((largeCoefficientPullback E z).map (largeCoefficientUnitForward E z)) := by
  let C (a : (V).I₀) := ProEt.mk (pullback.snd ((V).f a) z)
  letI : ∀ a, IsOpenImmersion (C a).hom := fun a => inferInstanceAs (IsOpenImmersion (pullback.snd ((V).f a) z))
  have cover (x : Z) : ∃ a, x ∈ Set.range (C a).hom := by
    refine ⟨(V).idx (z x), ?_⟩
    exact (IsOpenImmersion.range_pullbackSnd _ z).ge ((V).covers (z x))
  apply openCoverReflectIso E C cover
  intro a
  let v := (V).f a
  let g := pullback.fst v z
  let i := pullback.snd v z
  let G := largeCoefficientPullback E g
  let R := largeCoefficientOpenRestriction E v
  let e := coefficientCartesianNativeUnitIso g i v z (IsPullback.of_hasPullback _ _) E
  let u := largeCoefficientUnitForward E z
  have commute := congrArg G.map (cartesianUnitForward E g i v z (IsPullback.of_hasPullback _ _))
  rw [G.map_comp,G.map_comp] at commute
  let c := localClosedChart z a
  haveI : IsIso (G.map (largeCoefficientUnitForward E g)) := by
    have eq : (largeCoefficientPullbackAdjunction E g).unit.app (unit (Spec ((V).X a))) ≫
        (largeCoefficientPushforward E g).map (largeCoefficientPullbackUnitIso E g).hom =
      largeCoefficientUnitForward E g := by
      simpa only [largeCoefficientUnitForward] using largeCoefficientPullbackUnitIso_forward E g
    rw [← eq, G.map_comp]
    letI := ClosedChart.pullback_unit_isIso E c (unit (Spec ((V).X a)))
    infer_instance
  haveI : IsIso (G.map (R.map u) ≫ G.map e.hom) := commute.symm ▸ inferInstance
  haveI : IsIso ((R ⋙ G).map u) := (isIso_comp_right_iff (G.map (R.map u)) (G.map e.hom)).mp inferInstance
  let t := pullbackSquareIso E i g z v pullback.condition.symm ≪≫
    Functor.isoWhiskerRight (largeCoefficientOpenRestrictionIsoPullback E v).symm G
  exact (NatIso.isIso_map_iff t u).mpr inferInstance

end Katz.FiniteBoundary
