/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientScalarEnd
public import Ladic.EllAdicConstantLimit

/-! Scalar endomorphisms of Mathlib's ell-adic coefficient sheaf and of the
finite constant coefficient sheaves. The finite action is multiplication in
the specified finite coefficient ring, via the checked constant/continuous
comparison. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

def ellAdicCoefficientScalarAction :
    ℤ_[p] →+* End ((sheafCompose (ProEt.topology X)
      AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf p)) :=
  scalarEndConjugate (ellAdicLiftCoefficientIso X p)
    ((continuousCoefficientScalarAction X (ULift.{u + 1} ℤ_[p])).comp
      ULift.ringEquiv.symm.toRingHom)

def ellAdicFiniteCoefficientScalarAction (n : ℕ) :
    ZMod (p ^ n) →+* End ((ellAdicFiniteConstantSystem X p).obj (op n)) :=
  scalarEndConjugate (ellAdicFiniteCoefficientIso X p (op n))
    ((continuousCoefficientScalarAction X (ULift.{u + 1} (ZMod (p ^ n)))).comp
      ULift.ringEquiv.symm.toRingHom)

theorem ellAdicFiniteCoefficientIso_naturality {n m : ℕᵒᵖ} (f : n ⟶ m) :
    (ellAdicFiniteConstantSystem X p).map f ≫ (ellAdicFiniteCoefficientIso X p m).hom =
      (ellAdicFiniteCoefficientIso X p n).hom ≫
        (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).map
          ((padicLiftedCoefficientSystem X p).map f) :=
  ((ellAdicConstantSystemForgetIso X p).symm ≪≫
    Functor.isoWhiskerRight (padicConstantSystemIso X p)
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1}))).hom.naturality f

attribute [local irreducible] ellAdicLiftCoefficientIso ellAdicFiniteCoefficientIso
  continuousCoefficientScalarAction

/-- Coefficient reduction sends multiplication by a p-adic integer to
multiplication by its residue modulo p^n. -/
@[reassoc]
theorem ellAdicCoefficientScalarAction_reduction (n : ℕ) (a : ℤ_[p]) :
    ellAdicCoefficientScalarAction X p a ≫ (ellAdicConstantCone X p).π.app (op n) =
      (ellAdicConstantCone X p).π.app (op n) ≫
        ellAdicFiniteCoefficientScalarAction X p n (PadicInt.toZModPow n a) := by
  let V := sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})
  let φ : ULift.{u + 1} ℤ_[p] →+* ULift.{u + 1} (ZMod (p ^ n)) :=
    (PadicInt.toZModPow n).ulift.{u + 1, u + 1}
  let f' : V.obj (coefficientRing X (ULift.{u + 1} ℤ_[p])) ⟶
      V.obj (coefficientRing X (ULift.{u + 1} (ZMod (p ^ n)))) :=
    V.map (coefficientRingHom X φ (continuous_padicReduction_ulift p n))
  let ρ : ℤ_[p] →+* End (V.obj (coefficientRing X (ULift.{u + 1} ℤ_[p]))) :=
    (continuousCoefficientScalarAction X (ULift.{u + 1} ℤ_[p])).comp
      ULift.ringEquiv.symm.toRingHom
  let σ : ℤ_[p] →+* End (V.obj (coefficientRing X (ULift.{u + 1} (ZMod (p ^ n))))) :=
    ((continuousCoefficientScalarAction X (ULift.{u + 1} (ZMod (p ^ n)))).comp
      ULift.ringEquiv.symm.toRingHom).comp (PadicInt.toZModPow n)
  have hr (r : ℤ_[p]) : ρ r ≫ f' = f' ≫ σ r :=
    continuousCoefficientScalarAction_naturality X
      (K := ULift.{u + 1} ℤ_[p]) (L := ULift.{u + 1} (ZMod (p ^ n)))
      φ (continuous_padicReduction_ulift p n) (ULift.up r)
  have he : (ellAdicConstantCone X p).π.app (op n) ≫
      (ellAdicFiniteCoefficientIso X p (op n)).hom =
        (ellAdicLiftCoefficientIso X p).hom ≫ f' :=
    ellAdicConstantCone_reduction X p (op n)
  exact scalarEndConjugate_naturality (ellAdicLiftCoefficientIso X p)
    (ellAdicFiniteCoefficientIso X p (op n)) ρ σ
    ((ellAdicConstantCone X p).π.app (op n)) f' he hr a

/-- The finite transition maps intertwine the two reduced scalar actions. -/
@[reassoc]
theorem ellAdicFiniteCoefficientScalarAction_transition (n : ℕ) (a : ℤ_[p]) :
    ellAdicFiniteCoefficientScalarAction X p (n + 1) (PadicInt.toZModPow (n + 1) a) ≫
        (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op =
      (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op ≫
        ellAdicFiniteCoefficientScalarAction X p n (PadicInt.toZModPow n a) := by
  let V := sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})
  let φ : ULift.{u + 1} (ZMod (p ^ (n + 1))) →+* ULift.{u + 1} (ZMod (p ^ n)) :=
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).ulift.{u + 1, u + 1}
  let f' : V.obj (coefficientRing X (ULift.{u + 1} (ZMod (p ^ (n + 1))))) ⟶
      V.obj (coefficientRing X (ULift.{u + 1} (ZMod (p ^ n)))) :=
    V.map (coefficientRingHom X φ continuous_of_discreteTopology)
  let ρ : ℤ_[p] →+* End (V.obj (coefficientRing X (ULift.{u + 1} (ZMod (p ^ (n + 1)))))) :=
    ((continuousCoefficientScalarAction X (ULift.{u + 1} (ZMod (p ^ (n + 1))))).comp
      ULift.ringEquiv.symm.toRingHom).comp (PadicInt.toZModPow (n + 1))
  let σ : ℤ_[p] →+* End (V.obj (coefficientRing X (ULift.{u + 1} (ZMod (p ^ n))))) :=
    ((continuousCoefficientScalarAction X (ULift.{u + 1} (ZMod (p ^ n)))).comp
      ULift.ringEquiv.symm.toRingHom).comp (PadicInt.toZModPow n)
  have hr (r : ℤ_[p]) : ρ r ≫ f' = f' ≫ σ r := by
    have hscalar : φ (ULift.up (PadicInt.toZModPow (n + 1) r)) =
        ULift.up (PadicInt.toZModPow n r) :=
      congrArg (ULift.up : ZMod (p ^ n) → ULift.{u + 1} (ZMod (p ^ n)))
        (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n)) r)
    have h := continuousCoefficientScalarAction_naturality X
      (K := ULift.{u + 1} (ZMod (p ^ (n + 1)))) (L := ULift.{u + 1} (ZMod (p ^ n)))
      φ continuous_of_discreteTopology (ULift.up (PadicInt.toZModPow (n + 1) r))
    exact h.trans (congrArg (fun z : ULift.{u + 1} (ZMod (p ^ n)) =>
      f' ≫ continuousCoefficientScalarAction X (ULift.{u + 1} (ZMod (p ^ n))) z) hscalar)
  have he : (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op ≫
      (ellAdicFiniteCoefficientIso X p (op n)).hom =
        (ellAdicFiniteCoefficientIso X p (op (n + 1))).hom ≫ f' :=
    ellAdicFiniteCoefficientIso_naturality X p (homOfLE (Nat.le_succ n)).op
  exact scalarEndConjugate_naturality
    (ellAdicFiniteCoefficientIso X p (op (n + 1)))
    (ellAdicFiniteCoefficientIso X p (op n)) ρ σ
    ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op) f' he hr a

end Ladic
