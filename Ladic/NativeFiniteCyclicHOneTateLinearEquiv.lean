/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeFiniteCyclicHOneTowerEquiv
import Ladic.NativeEllAdicHOneFiniteTowerEquiv
import Ladic.EllAdicCohomologyModule
import Ladic.AdditiveTorsionTateModule

/-! Compatible finite cyclic H¹ equivalences with torsion subgroups
induce a linear comparison from the ℓ-adic H¹. The source action comes
from the coefficient sheaf; the target action comes independently from
residue scalars on torsion coordinates. -/
noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
variable (A : Type v) [AddCommGroup A]
variable (e : ∀ r, proetaleConstantCyclicCohomologyGroup X (ℓ ^ r) 1 ≃+
  additiveTorsionSubgroup A (ℓ ^ r))
variable (he : ∀ r x, e r (constantCyclicHOneReduction X ℓ r x) =
  additiveTorsionTransition A ℓ r (e (r + 1) x))

def nativeFiniteCyclicHOneTateLinearEquiv :
    X.EllAdicCohomology ℓ 1 ≃ₗ[ℤ_[ℓ]] additiveTorsionTate A ℓ := by
  let E := nativeFiniteCyclicHOneTowerEquiv X ℓ
    (fun r => additiveTorsionSubgroup A (ℓ ^ r))
    (additiveTorsionTransition A ℓ) e he
  let L := nativeEllAdicHOneFiniteTowerEquiv X ℓ
  refine { L.trans E with map_smul' := ?_ }
  intro a x
  apply Subtype.ext
  funext r
  change e r ((L (a • x)).val r) =
    (PadicInt.toZModPow r a) • e r ((L x).val r)
  rw [nativeEllAdicHOneFiniteTowerEquiv_coordinate,
    nativeEllAdicHOneFiniteTowerEquiv_coordinate]
  letI : Module (ZMod (ℓ ^ r))
      (proetaleConstantCyclicCohomologyGroup X (ℓ ^ r) 1) :=
    ellAdicFiniteCohomologyModule X ℓ r 1
  exact (congrArg (e r) (ellAdicCohomology_reduction_smul X ℓ r 1 a x)).trans
    (ZMod.map_smul (e r) (PadicInt.toZModPow r a)
      (Sheaf.H.map ((ellAdicConstantCone X ℓ).π.app (op r)) 1 x))

theorem nativeFiniteCyclicHOneTateLinearEquiv_coordinate
    (x : X.EllAdicCohomology ℓ 1) (r : ℕ) :
    (nativeFiniteCyclicHOneTateLinearEquiv X ℓ A e he x).val r =
      e r (Sheaf.H.map ((ellAdicConstantCone X ℓ).π.app (op r)) 1 x) :=
  congrArg (e r) (nativeEllAdicHOneFiniteTowerEquiv_coordinate X ℓ x r)

theorem nativeFiniteCyclicHOneTateLinearEquiv_toAddEquiv :
    (nativeFiniteCyclicHOneTateLinearEquiv X ℓ A e he).toAddEquiv =
      (nativeEllAdicHOneFiniteTowerEquiv X ℓ).trans
        (nativeFiniteCyclicHOneTowerEquiv X ℓ
          (fun r => additiveTorsionSubgroup A (ℓ ^ r))
          (additiveTorsionTransition A ℓ) e he) := rfl

end Ladic
