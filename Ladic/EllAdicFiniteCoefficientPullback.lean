/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicCoefficientPullback

/-! Pullback of the finite constant coefficient sheaves through their canonical
continuous-coefficient realization, followed by adjoint transposition. -/
@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Coefficient homomorphisms commute with geometric precomposition. -/
theorem continuousCoefficientAbBaseChange_coefficient
    {K L : Type v} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    (φ : K →+* L) (hφ : Continuous φ) :
    (sheafCompose (ProEt.topology Y) (forget₂ RingCat Ab.{max u v})).map
        (coefficientRingHom Y φ hφ) ≫ continuousCoefficientAbBaseChange f L =
      continuousCoefficientAbBaseChange f K ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{max u v}
          (ProEt.topology Y) (ProEt.topology X)).map
            ((sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{max u v})).map
              (coefficientRingHom X φ hφ)) := by
  ext U s
  change C(U.unop.left, K) at s
  apply ContinuousMap.ext
  intro x
  rfl

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def ellAdicFiniteBaseChange :
    (ellAdicFiniteConstantSystem Y p).obj (op n) ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj
          ((ellAdicFiniteConstantSystem X p).obj (op n)) :=
  (ellAdicFiniteCoefficientIso Y p (op n)).hom ≫
    continuousCoefficientAbBaseChange f (ULift.{u+1} (ZMod (p ^ n))) ≫
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).map
          (ellAdicFiniteCoefficientIso X p (op n)).inv

def ellAdicFiniteInverseImageMap :
    (proetaleAbInverseImage f).obj ((ellAdicFiniteConstantSystem Y p).obj (op n)) ⟶
      (ellAdicFiniteConstantSystem X p).obj (op n) :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).symm
    (ellAdicFiniteBaseChange f p n)

theorem ellAdicFiniteInverseImageMap_transpose :
    (proetaleAbInverseImageAdjunction f).homEquiv _ _
        (ellAdicFiniteInverseImageMap f p n) = ellAdicFiniteBaseChange f p n :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).apply_symm_apply _

/-- The finite map is precisely precomposition in continuous-function coordinates. -/
theorem ellAdicFiniteBaseChange_coordinates :
    ellAdicFiniteBaseChange f p n ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
            (ellAdicFiniteCoefficientIso X p (op n)).hom =
      (ellAdicFiniteCoefficientIso Y p (op n)).hom ≫
        continuousCoefficientAbBaseChange f (ULift.{u+1} (ZMod (p ^ n))) := by
  let R := (proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
    (ProEt.topology Y) (ProEt.topology X)
  let d := R.mapIso (ellAdicFiniteCoefficientIso X p (op n))
  change (_ ≫ _ ≫ d.inv) ≫ d.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Ladic
