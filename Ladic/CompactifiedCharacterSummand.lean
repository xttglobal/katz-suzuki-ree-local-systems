/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveInvariantTransport
public import Ladic.RelativeCompactificationCohomology

@[expose] public noncomputable section

/-! Character summands in the specified-compactification cohomology functor.
These follow from split averaging, not an assumed exactness theorem for
higher direct images. Compactification independence and comparison with
classical constructible ℓ-adic cohomology remain separate. -/

open CategoryTheory AlgebraicGeometry
universe u v w w' z
namespace Ladic
variable {X : Scheme.{u}} {K : Type u} [Field K] [CharZero K]
  [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type z} [Group G] [Fintype G] {U : X.ProEt}
  (a : G →* Aut U) (χ : G →* Kˣ)
  {C : Type w} [Category.{w'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v}}
  (T : SheafOfModules.{u} (coefficientRing X K) ⥤ SheafOfModules.{v} R) [T.Additive]

abbrev additiveCharacterSummand : SheafOfModules.{v} R :=
  invariantSheaf (additiveTransportAction (characterCoveringAction a χ) T)

def characterSheafAdditiveIso :
    T.obj (characterSheaf a χ) ≅ additiveCharacterSummand a χ T :=
  invariantSheafAdditiveIso (characterCoveringAction a χ) T

def additiveCharacterSummandι :
    additiveCharacterSummand a χ T ⟶ T.obj (coveringModule (coefficientRing X K) U) :=
  invariantSheafι (additiveTransportAction (characterCoveringAction a χ) T)

/-- The character convention is the inverse character under the chosen
inverse-precomposition deck action, including after applying cohomology. -/
theorem additiveCharacterSummand_character (g : G) :
    additiveCharacterSummandι a χ T ≫
      T.map (coveringGroupAction (coefficientRing X K) U a g).hom =
    additiveCharacterSummandι a χ T ≫
      T.map (coefficientScalar _ (↑(χ g)⁻¹ : K)) := by
  have hf := invariantSheafι_fixed
    (additiveTransportAction (characterCoveringAction a χ) T) g
  change additiveCharacterSummandι a χ T ≫
    T.map ((coveringGroupAction (coefficientRing X K) U a g).hom ≫
      coefficientScalar _ (χ g : K)) = additiveCharacterSummandι a χ T at hf
  rw [T.map_comp, ← Category.assoc] at hf
  calc
    _ = (additiveCharacterSummandι a χ T ≫
        T.map (coveringGroupAction (coefficientRing X K) U a g).hom ≫
        T.map (coefficientScalar _ (χ g : K))) ≫
        T.map (coefficientScalar _ (↑(χ g)⁻¹ : K)) := by
      rw [Category.assoc, Category.assoc, ← T.map_comp, ← coefficientScalar_mul,
        Units.mul_inv, coefficientScalar_one, T.map_id, Category.comp_id]
    _ = _ := by rw [← Category.assoc, hf]

variable {S : Scheme.{u}} (f : X ⟶ S) (c : ProetaleCompactification f)

def smallRelativeCompactificationCohomologyFunctor (i : ℕ) :
    SheafOfModules.{u} (coefficientRing X K) ⥤
      SheafOfModules.{u+1} (largeCoefficientRing S K) :=
  coefficientModuleLiftFunctor X K ⋙ relativeCompactificationCohomologyFunctor K f c i

instance smallRelativeCompactificationCohomologyFunctor_additive (i : ℕ) :
    (smallRelativeCompactificationCohomologyFunctor (K := K) f c i).Additive := by
  unfold smallRelativeCompactificationCohomologyFunctor
  infer_instance

/-- The specified-compactification higher direct image of the character
sheaf is the character summand of that of its covering module. -/
def relativeCompactificationCharacterIso (i : ℕ) :
    (smallRelativeCompactificationCohomologyFunctor (K := K) f c i).obj
        (characterSheaf a χ) ≅
      additiveCharacterSummand a χ
        (smallRelativeCompactificationCohomologyFunctor (K := K) f c i) :=
  characterSheafAdditiveIso a χ _

end Ladic
