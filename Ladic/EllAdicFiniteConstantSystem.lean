/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PadicConstantSystem
public import Ladic.ConstantDiagramForgetAb

/-! Finite cyclic constant sheaves with their canonical reductions. The
ring-valued completion diagram is compared to this abelian diagram by
forgetting multiplication and the constant-sheaf comparison. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

/-- The constant cyclic coefficient tower, including level zero. -/
def ellAdicFiniteConstantSystem : ℕᵒᵖ ⥤ Sheaf (ProEt.topology X) Ab.{u + 1} :=
  (padicFiniteRingSystem.{u} p ⋙ forget₂ RingCat Ab) ⋙
    constantSheaf (ProEt.topology X) Ab.{u + 1}

/-- Forgetting multiplication in the finite constant ring sheaves
recovers the constant cyclic sheaves. -/
def ellAdicConstantSystemForgetIso :
    padicConstantSystem X p ⋙
        sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1}) ≅
      ellAdicFiniteConstantSystem X p :=
  letI : (ProEt.topology X).PreservesSheafification
      (forget₂ RingCat Ab.{u + 1}) :=
    ringForgetAbPreservesSheafification (ProEt.topology X)
  constantDiagramComposeIso (ProEt.topology X)
    (forget₂ RingCat Ab.{u + 1}) (padicFiniteRingSystem.{u} p)

/-- The cyclic constant sheaf at each level is the sheaf of continuous finite
cyclic valued functions, compatibly with its specified ring comparison. -/
def ellAdicFiniteCoefficientIso (n : ℕᵒᵖ) :
    (ellAdicFiniteConstantSystem X p).obj n ≅
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).obj
        ((padicLiftedCoefficientSystem X p).obj n) :=
  (ellAdicConstantSystemForgetIso X p).symm.app n ≪≫
    (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).mapIso
      ((padicConstantSystemIso X p).app n)

end Ladic
