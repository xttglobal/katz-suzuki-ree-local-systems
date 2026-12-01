/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossMarkedInertia
public import Ree.RationalCompletionAction

/-! The original full-Galois marked decomposition subgroup extends as an
action on the Laurent completion. The extension is the Borel action, with
labels obtained from the proved decomposition subgroup equality. This is
the local trace input, not a Borel section into a fundamental group. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false

abbrev ReeOriginalMarkedDecomposition (n : ℕ) :=
  (valuationRing n).decompositionSubgroup (reeInvariantField n)

def reeBorelDecompositionHom (n : ℕ) : BorelGroup n →* ReeOriginalMarkedDecomposition n where
  toFun b := ⟨reeInvariantGaloisEquiv n (matrixGroupBorel n b),
    (reeMarked_decomposition_mem_iff n (matrixGroupBorel n b)).mpr ⟨b, rfl⟩⟩
  map_one' := Subtype.ext (by simp only [map_one]; rfl)
  map_mul' a b := Subtype.ext (by simp only [map_mul]; rfl)

theorem reeBorelDecompositionHom_bijective (n : ℕ) :
    Function.Bijective (reeBorelDecompositionHom n) := by
  constructor
  · intro a b he
    apply matrixGroupBorel_injective n
    apply (reeInvariantGaloisEquiv n).injective
    exact congrArg Subtype.val he
  · intro σ
    let g := (reeInvariantGaloisEquiv n).symm σ.val
    have hg : g ∈ (matrixGroupBorel n).range := by
      apply (reeMarked_decomposition_mem_iff n g).mp
      change reeInvariantGaloisEquiv n ((reeInvariantGaloisEquiv n).symm σ.val) ∈ _
      rw [MulEquiv.apply_symm_apply]
      exact σ.property
    obtain ⟨b, hb⟩ := hg
    refine ⟨b, Subtype.ext ?_⟩
    change reeInvariantGaloisEquiv n (matrixGroupBorel n b) = σ.val
    rw [hb]
    exact (reeInvariantGaloisEquiv n).apply_symm_apply σ.val

def reeBorelDecompositionEquiv (n : ℕ) : BorelGroup n ≃* ReeOriginalMarkedDecomposition n :=
  MulEquiv.ofBijective (reeBorelDecompositionHom n) (reeBorelDecompositionHom_bijective n)

def reeDecompositionLaurentAction (n : ℕ) : ReeOriginalMarkedDecomposition n →*
    (LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n) :=
  (LaurentTower.borelGaloisEquiv n).toMonoidHom.comp
    (reeBorelDecompositionEquiv n).symm.toMonoidHom

theorem reeDecompositionLaurentAction_commutes (n : ℕ)
    (σ : ReeOriginalMarkedDecomposition n) (x : embeddedField n) :
    reeDecompositionLaurentAction n σ (x : LaurentTower.Extension n) =
      (σ.val x : LaurentTower.Extension n) := by
  let b := (reeBorelDecompositionEquiv n).symm σ
  have he : reeBorelDecompositionHom n b = σ :=
    (reeBorelDecompositionEquiv n).apply_symm_apply σ
  have hx : reeInvariantGaloisEquiv n (matrixGroupBorel n b) x = σ.val x :=
    congrArg (fun z : ReeOriginalMarkedDecomposition n => z.val x) he
  have hb : borelGaloisEquiv n b x = σ.val x := by
    rw [reeInvariantGaloisEquiv_apply, matrixFieldAction_borel] at hx
    exact hx
  change LaurentTower.borelGaloisEquiv n b (x : LaurentTower.Extension n) = _
  rw [← restriction_commutes]
  change (borelGaloisEquiv n b x : LaurentTower.Extension n) = _
  exact congrArg (fun z : embeddedField n => (z : LaurentTower.Extension n)) hb

theorem reeDecompositionLaurentAction_continuous (n : ℕ) (σ : ReeOriginalMarkedDecomposition n) :
    Continuous (reeDecompositionLaurentAction n σ) :=
  (LaurentTower.automorphism_uniformContinuous n (reeDecompositionLaurentAction n σ)).continuous

end Ree.RationalEquationField
