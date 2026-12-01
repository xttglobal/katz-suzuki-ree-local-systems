/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittSolutionSplitting
import Suzuki.WittAlgebraBaseChange

/-! The canonical Galois comparison for the Witt algebra is an
isomorphism: after base change to the covering algebra, its four factors
are precisely the constant deck translates.
-/

namespace Suzuki

open scoped TensorProduct

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittTorsorComponent (f : W₂ A) (d : W₂ (ZMod 2)) :
    WittAlgebra f →ₐ[A] WittAlgebra f :=
  (((Pi.evalAlgHom (WittAlgebra f) (fun _ : W₂ (ZMod 2) => WittAlgebra f) d).comp
    (wittSolutionEquiv (W₂.map (algebraMap A (WittAlgebra f)) f) (wittUniversal f)
      (wittUniversal_equation f)).toAlgHom).restrictScalars A).comp (wittBaseChangeHom f)

theorem wittTorsorComponent_eq_deck (f : W₂ A) (d : W₂ (ZMod 2)) :
    wittTorsorComponent f d = wittDeckMap f d := by
  apply wittAlgebra_hom_ext_universal f
  change W₂.map ((((Pi.evalAlgHom (WittAlgebra f) (fun _ : W₂ (ZMod 2) => WittAlgebra f) d).comp
    (wittSolutionEquiv (W₂.map (algebraMap A (WittAlgebra f)) f) (wittUniversal f)
      (wittUniversal_equation f)).toAlgHom).toRingHom.comp (wittBaseChangeHom f).toRingHom))
    (wittUniversal f) = _
  rw [← W₂.map_comp, wittBaseChangeHom_universal, wittSolutionEquiv_universal,
    wittDeckMap_universal, wittConstant_natural]

noncomputable def wittTorsorEquiv (f : W₂ A) :
    WittAlgebra f ⊗[A] WittAlgebra f ≃ₐ[WittAlgebra f] (W₂ (ZMod 2) → WittAlgebra f) :=
  (wittBaseChangeEquiv f).trans
    (wittSolutionEquiv (W₂.map (algebraMap A (WittAlgebra f)) f) (wittUniversal f)
      (wittUniversal_equation f))

theorem wittTorsorEquiv_tmul (f : W₂ A) (x y : WittAlgebra f) (d : W₂ (ZMod 2)) :
    wittTorsorEquiv f (x ⊗ₜ[A] y) d = x * wittDeckMap f d y := by
  change (wittSolutionEquiv (W₂.map (algebraMap A (WittAlgebra f)) f) (wittUniversal f)
    (wittUniversal_equation f)) (wittTensorForward f (x ⊗ₜ[A] y)) d = _
  rw [wittTensorForward, AlgHom.liftEquiv_tmul, map_smul]
  change x * wittTorsorComponent f d y = _
  rw [wittTorsorComponent_eq_deck]

noncomputable def wittCyclicTorsorEquiv (f : W₂ A) :
    WittAlgebra f ⊗[A] WittAlgebra f ≃ₐ[WittAlgebra f] (Multiplicative (ZMod 4) → WittAlgebra f) :=
  (wittTorsorEquiv f).trans
    (AlgEquiv.piCongrLeft' (WittAlgebra f) (fun _ : W₂ (ZMod 2) => WittAlgebra f)
      wittCyclicGroupEquiv.symm.toEquiv)

theorem wittCyclicTorsorEquiv_tmul (f : W₂ A) (x y : WittAlgebra f) (d : Multiplicative (ZMod 4)) :
    wittCyclicTorsorEquiv f (x ⊗ₜ[A] y) d = x * wittCyclicAction f d y := by
  exact wittTorsorEquiv_tmul f x y (wittCyclicGroupEquiv d).toAdd

end Suzuki
