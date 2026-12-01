/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittZeroSplitting
import Suzuki.WittAlgebraTranslation

/-! A chosen solution splits the Witt algebra into its four translates.
The evaluation formula records which factor corresponds to each constant
Witt translation.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

omit [Nontrivial A] in
theorem wittSolutionPhaseEq (f b : W₂ A) (hb : W₂.artinSchreier b = f) :
    f = 0 + W₂.artinSchreier b := hb.symm.trans (zero_add _).symm

theorem wittCoboundaryEquiv_universal (f g b : W₂ A) (hh : f = g + W₂.artinSchreier b) :
    W₂.map (wittCoboundaryEquiv f g b hh).toRingHom (wittUniversal f) =
      wittUniversal g + W₂.map (algebraMap A (WittAlgebra g)) b :=
  wittCoboundaryForward_universal f g b hh

noncomputable def wittSolutionEquiv (f b : W₂ A) (hb : W₂.artinSchreier b = f) :
    WittAlgebra f ≃ₐ[A] (W₂ (ZMod 2) → A) :=
  (wittCoboundaryEquiv f 0 b (wittSolutionPhaseEq f b hb)).trans wittZeroEquiv

theorem wittSolutionEquiv_apply (f b : W₂ A) (hb : W₂.artinSchreier b = f)
    (x : WittAlgebra f) (d : W₂ (ZMod 2)) :
    wittSolutionEquiv f b hb x d = wittZeroEvaluation d
      (wittCoboundaryEquiv f 0 b (wittSolutionPhaseEq f b hb) x) := rfl

theorem wittSolutionEquiv_evaluation (f b : W₂ A) (hb : W₂.artinSchreier b = f) (d : W₂ (ZMod 2)) :
    (Pi.evalAlgHom A (fun _ : W₂ (ZMod 2) => A) d).comp (wittSolutionEquiv f b hb).toAlgHom =
      (wittZeroEvaluation d).comp (wittCoboundaryEquiv f 0 b (wittSolutionPhaseEq f b hb)).toAlgHom := rfl

theorem wittSolutionEquiv_universal (f b : W₂ A) (hb : W₂.artinSchreier b = f) (d : W₂ (ZMod 2)) :
    W₂.map (((Pi.evalAlgHom A (fun _ : W₂ (ZMod 2) => A) d).comp
      (wittSolutionEquiv f b hb).toAlgHom).toRingHom) (wittUniversal f) = b + wittConstant d := by
  rw [wittSolutionEquiv_evaluation]
  change W₂.map ((wittZeroEvaluation d).toRingHom.comp
    (wittCoboundaryEquiv f 0 b (wittSolutionPhaseEq f b hb)).toRingHom) (wittUniversal f) = _
  rw [← W₂.map_comp, wittCoboundaryEquiv_universal, map_add,
    wittZeroEvaluation_universal, W₂.map_algebraMap]
  rw [show algebraMap A A = RingHom.id A from rfl, W₂.map_id]
  exact add_comm _ _

end Suzuki
