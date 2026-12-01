/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteCoefficientPullback
public import Ladic.SheafPullbackSquareCoordinates

/-! Coefficient reduction commutes with geometric pullback. Every square is
proved in continuous-function coordinates, then transported through the
specified coefficient isomorphisms and adjunction. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

/-- The infinite coefficient map is precomposition in its given coordinates. -/
theorem ellAdicBaseChange_coordinates :
    ellAdicBaseChange f p ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
            (ellAdicLiftCoefficientIso X p).hom =
      (ellAdicLiftCoefficientIso Y p).hom ≫
        continuousCoefficientAbBaseChange f (ULift.{u+1} ℤ_[p]) := by
  let R := (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
    (ProEt.topology Y) (ProEt.topology X)
  let d := R.mapIso (ellAdicLiftCoefficientIso X p)
  change (_ ≫ _ ≫ d.inv) ≫ d.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

attribute [local irreducible] ellAdicLiftCoefficientIso ellAdicFiniteCoefficientIso

/-- The canonical leg of the ell-adic cone commutes with
finite-coefficient precomposition, on every scheme. -/
theorem ellAdicBaseChange_reduction (n : ℕ) :
    (ellAdicConstantCone Y p).π.app (op n) ≫ ellAdicFiniteBaseChange f p n =
      ellAdicBaseChange f p ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
            ((ellAdicConstantCone X p).π.app (op n)) := by
  let R := (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
    (ProEt.topology Y) (ProEt.topology X)
  let VY := sheafCompose (ProEt.topology Y) (forget₂ RingCat Ab.{u+1})
  let VX := sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u+1})
  let φ : ULift.{u+1} ℤ_[p] →+* ULift.{u+1} (ZMod (p ^ n)) :=
    (PadicInt.toZModPow n).ulift.{u+1,u+1}
  let aY := VY.map (coefficientRingHom Y φ (continuous_padicReduction_ulift p n))
  let aX := VX.map (coefficientRingHom X φ (continuous_padicReduction_ulift p n))
  have hx : R.map ((ellAdicConstantCone X p).π.app (op n)) ≫
      (R.mapIso (ellAdicFiniteCoefficientIso X p (op n))).hom =
        (R.mapIso (ellAdicLiftCoefficientIso X p)).hom ≫ R.map aX :=
    (R.map_comp _ _).symm.trans
      ((congrArg R.map (ellAdicConstantCone_reduction X p (op n))).trans
        (R.map_comp _ _))
  exact square_of_iso_coordinates
    (ellAdicLiftCoefficientIso Y p) (ellAdicFiniteCoefficientIso Y p (op n))
    (R.mapIso (ellAdicLiftCoefficientIso X p))
    (R.mapIso (ellAdicFiniteCoefficientIso X p (op n)))
    _ _ _ _ aY (R.map aX)
    (continuousCoefficientAbBaseChange f (ULift.{u+1} ℤ_[p]))
    (continuousCoefficientAbBaseChange f (ULift.{u+1} (ZMod (p ^ n))))
    (ellAdicConstantCone_reduction Y p (op n)) hx
    (ellAdicBaseChange_coordinates f p) (ellAdicFiniteBaseChange_coordinates f p n)
    (continuousCoefficientAbBaseChange_coefficient f φ (continuous_padicReduction_ulift p n))

/-- Adjoint transposition gives the inverse-image reduction square. -/
theorem ellAdicInverseImageMap_reduction (n : ℕ) :
    (proetaleAbInverseImage f).map ((ellAdicConstantCone Y p).π.app (op n)) ≫
        ellAdicFiniteInverseImageMap f p n =
      ellAdicInverseImageMap f p ≫ (ellAdicConstantCone X p).π.app (op n) :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    ((ellAdicConstantCone Y p).π.app (op n)) (ellAdicFiniteBaseChange f p n)
    (ellAdicBaseChange f p) ((ellAdicConstantCone X p).π.app (op n))
    (ellAdicBaseChange_reduction f p n)

/-- Adjacent finite reductions are compatible with geometric pullback. -/
theorem ellAdicFiniteBaseChange_transition (n : ℕ) :
    (ellAdicFiniteConstantSystem Y p).map (homOfLE (Nat.le_succ n)).op ≫
        ellAdicFiniteBaseChange f p n =
      ellAdicFiniteBaseChange f p (n + 1) ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
            ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) := by
  let R := (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
    (ProEt.topology Y) (ProEt.topology X)
  let VY := sheafCompose (ProEt.topology Y) (forget₂ RingCat Ab.{u+1})
  let VX := sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u+1})
  let φ : ULift.{u+1} (ZMod (p ^ (n + 1))) →+* ULift.{u+1} (ZMod (p ^ n)) :=
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).ulift.{u+1,u+1}
  let aY := VY.map (coefficientRingHom Y φ continuous_of_discreteTopology)
  let aX := VX.map (coefficientRingHom X φ continuous_of_discreteTopology)
  have hx : R.map ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) ≫
      (R.mapIso (ellAdicFiniteCoefficientIso X p (op n))).hom =
        (R.mapIso (ellAdicFiniteCoefficientIso X p (op (n + 1)))).hom ≫ R.map aX :=
    (R.map_comp _ _).symm.trans
      ((congrArg R.map (ellAdicFiniteCoefficientIso_naturality X p
        (homOfLE (Nat.le_succ n)).op)).trans (R.map_comp _ _))
  exact square_of_iso_coordinates
    (ellAdicFiniteCoefficientIso Y p (op (n + 1)))
    (ellAdicFiniteCoefficientIso Y p (op n))
    (R.mapIso (ellAdicFiniteCoefficientIso X p (op (n + 1))))
    (R.mapIso (ellAdicFiniteCoefficientIso X p (op n)))
    _ _ _ _ aY (R.map aX)
    (continuousCoefficientAbBaseChange f (ULift.{u+1} (ZMod (p ^ (n + 1)))))
    (continuousCoefficientAbBaseChange f (ULift.{u+1} (ZMod (p ^ n))))
    (ellAdicFiniteCoefficientIso_naturality Y p (homOfLE (Nat.le_succ n)).op) hx
    (ellAdicFiniteBaseChange_coordinates f p (n + 1))
    (ellAdicFiniteBaseChange_coordinates f p n)
    (continuousCoefficientAbBaseChange_coefficient f φ continuous_of_discreteTopology)

theorem ellAdicFiniteInverseImageMap_transition (n : ℕ) :
    (proetaleAbInverseImage f).map
        ((ellAdicFiniteConstantSystem Y p).map (homOfLE (Nat.le_succ n)).op) ≫
      ellAdicFiniteInverseImageMap f p n =
    ellAdicFiniteInverseImageMap f p (n + 1) ≫
      (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    ((ellAdicFiniteConstantSystem Y p).map (homOfLE (Nat.le_succ n)).op)
    (ellAdicFiniteBaseChange f p n) (ellAdicFiniteBaseChange f p (n + 1))
    ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op)
    (ellAdicFiniteBaseChange_transition f p n)

end Ladic
