/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCurveBoundaryAction
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The original proper curve retains its cubic deck automorphisms. Their
 ell-adic inverse-pullback commutes with the original reflection, so
 preserves its negative summand. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic Module
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def originalProperCubicDeckAut (c : ZMod 3) : Aut (properCubicScheme n s hs) :=
  eqToIso (properCubicScheme_eq n s hs) ≪≫ globalCubicIso n s hs c ≪≫
    (eqToIso (properCubicScheme_eq n s hs)).symm

theorem originalProperCubicDeckAut_over (c : ZMod 3) :
    (originalProperCubicDeckAut n s hs c).hom ≫ properCubicStructure n s hs =
      properCubicStructure n s hs := by
  rw [← properCubicStructure_transport n s hs]
  exact transportedAut_over (eqToIso (properCubicScheme_eq n s hs))
    (globalCubicIso n s hs c) (gluedStructure n s hs)
    (globalCubicIso_overK n s hs c)

theorem originalProperCubicDeckAut_reflection_commute (c : ZMod 3) :
    Commute (originalProperCubicDeckAut n s hs c) (originalProperCubicReflection n s hs) := by
  apply Aut.ext
  have hc := congrArg
    (fun f => (eqToIso (properCubicScheme_eq n s hs)).hom ≫ f ≫
      (eqToIso (properCubicScheme_eq n s hs)).inv)
    (globalCubicIso_reflection_commute n s hs c)
  simpa only [originalProperCubicDeckAut, originalProperCubicReflection,
    Aut.Aut_mul_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc] using hc.symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

def originalProperRationalCubicDeckEnd (c : ZMod 3) :
    Module.End ℚ_[ℓ] (RationalEllAdicHOne ℓ (properCubicScheme n s hs)) :=
  ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs)
    (originalProperCubicDeckAut n s hs c)

theorem originalProperRationalCubicDeckEnd_reflection_commute (c : ZMod 3) :
    Commute (originalProperRationalCubicDeckEnd n s hs ℓ c)
      (ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs)
        (originalProperCubicReflection n s hs)) :=
  (originalProperCubicDeckAut_reflection_commute n s hs c).map
    (ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs))

theorem originalProperRationalCubicDeckEnd_preserves_negative (c : ZMod 3)
    (x : RationalEllAdicHOne ℓ (properCubicScheme n s hs))
    (hx : x ∈ Module.End.eigenspace
      (ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs)
        (originalProperCubicReflection n s hs)) (-1 : ℚ_[ℓ])) :
    originalProperRationalCubicDeckEnd n s hs ℓ c x ∈ Module.End.eigenspace
      (ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs)
        (originalProperCubicReflection n s hs)) (-1 : ℚ_[ℓ]) := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have hc := LinearMap.congr_fun
    (originalProperRationalCubicDeckEnd_reflection_commute n s hs ℓ c).eq x
  change originalProperRationalCubicDeckEnd n s hs ℓ c
      (ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs)
        (originalProperCubicReflection n s hs) x) =
    ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs)
      (originalProperCubicReflection n s hs)
      (originalProperRationalCubicDeckEnd n s hs ℓ c x) at hc
  rw [← hc, hx, map_smul]

end Ree.InfinityChart
