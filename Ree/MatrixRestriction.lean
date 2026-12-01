/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixSimple
public import Ree.BorelRestriction

@[expose] public noncomputable section

/-! # Representation consequences for the concrete Ree matrix group

Simplicity and the Borel embedding are proved inputs. A faithful degree-D
representation is still required; this module does not construct one.
-/

namespace Ree

variable (n : ℕ) (hn : 1 ≤ n)
  {E V : Type} [Field E] [AddCommGroup V] [Module E V]

include hn

theorem matrixGroup_representation_det (ρ : Representation E (ReeMatrixGroup n) V)
    (g : ReeMatrixGroup n) : LinearMap.det (ρ g) = 1 := by
  let χ := (LinearMap.det.comp ρ).toHomUnits
  have hg : g ∈ χ.ker := by rw [matrixGroup_hom_ker_eq_top n hn χ]; trivial
  exact congrArg (fun u : Eˣ => (u : E)) hg

variable [CharZero E] [FiniteDimensional E V] [Fintype (ReeField n)]

theorem matrixGroup_borel_restriction
    (ρ : Representation E (ReeMatrixGroup n) V) (hρ : Function.Injective ρ)
    (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)
    (hdim : Module.finrank E V = D n) :
    Nonempty (((borelQuadraticLine (E := E) n).prod (borelRepresentation n ψ)).Equiv
      (ρ.comp (matrixGroupBorel n))) := by
  letI := matrixGroup_isSimple n hn
  exact borel_restriction_of_simple n (matrixGroupBorel n)
    (matrixGroupBorel_injective n) ρ hρ ψ hψ hn hdim

end Ree
