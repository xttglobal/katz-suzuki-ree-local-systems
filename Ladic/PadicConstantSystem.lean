/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DiscreteCoefficientNaturality

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

/-- The finite coefficient rings, enlarged only in universe. -/
noncomputable def padicFiniteRingSystem : ℕᵒᵖ ⥤ RingCat.{u + 1} where
  obj n := RingCat.of (ULift.{u + 1} (ZMod (p ^ n.unop)))
  map {n m} f := RingCat.ofHom (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop))
    (ZMod (p ^ m.unop))).ulift
  map_id n := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro r
    apply ULift.ext
    exact RingHom.congr_fun
      (Subsingleton.elim (ZMod.castHom dvd_rfl (ZMod (p ^ n.unop)))
        (RingHom.id (ZMod (p ^ n.unop)))) r.down
  map_comp {n m k} f g := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro r
    apply ULift.ext
    exact RingHom.congr_fun
      (Subsingleton.elim
        (ZMod.castHom (pow_dvd_pow p (leOfHom (f ≫ g).unop)) (ZMod (p ^ k.unop)))
        ((ZMod.castHom (pow_dvd_pow p (leOfHom g.unop)) (ZMod (p ^ k.unop))).comp
          (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ m.unop))))) r.down

/-- The constant ring sheaves and their reduction maps. -/
noncomputable def padicConstantSystem : ℕᵒᵖ ⥤ Sheaf (ProEt.topology X) RingCat.{u + 1} :=
  padicFiniteRingSystem.{u} p ⋙ constantSheaf (ProEt.topology X) RingCat.{u + 1}

/-- Continuous finite coefficient sheaves in the universe used for sheafification. -/
noncomputable def padicLiftedCoefficientSystem : ℕᵒᵖ ⥤ Sheaf (ProEt.topology X) RingCat.{u + 1} where
  obj n := coefficientRing X (ULift.{u + 1} (ZMod (p ^ n.unop)))
  map {n m} f := coefficientRingHom X
    (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ m.unop))).ulift
    continuous_of_discreteTopology
  map_id n := by
    ext U r
    change C(U.unop.left, ULift.{u + 1} (ZMod (p ^ n.unop))) at r
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun f : (padicFiniteRingSystem.{u} p).obj n ⟶
      (padicFiniteRingSystem.{u} p).obj n => f (r x)) ((padicFiniteRingSystem.{u} p).map_id n)
  map_comp {n m k} f g := by
    ext U r
    change C(U.unop.left, ULift.{u + 1} (ZMod (p ^ n.unop))) at r
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun h : (padicFiniteRingSystem.{u} p).obj n ⟶
      (padicFiniteRingSystem.{u} p).obj k => h (r x)) ((padicFiniteRingSystem.{u} p).map_comp f g)

/-- The constant-sheaf comparison is compatible with the whole inverse system. -/
noncomputable def padicConstantSystemIso :
    padicConstantSystem X p ≅ padicLiftedCoefficientSystem X p :=
  NatIso.ofComponents (fun n => finiteCoefficientConstantIso X (p ^ n.unop)) (by
    intro n m f
    exact discreteCoefficientConstantIso_naturality X
      (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ m.unop))).ulift)

/-- Continuity of the integral reduction after universe enlargement. -/
theorem continuous_padicReduction_ulift (n : ℕ) :
    Continuous (PadicInt.toZModPow (p := p) n).ulift.{u + 1, u + 1} :=
  continuous_uliftUp.comp ((continuous_padicReduction p n).comp continuous_uliftDown)

noncomputable def padicLiftedCoefficientCone : Cone (padicLiftedCoefficientSystem X p) where
  pt := coefficientRing X (ULift.{u + 1} ℤ_[p])
  π := {
    app n := coefficientRingHom X (PadicInt.toZModPow n.unop).ulift
      (continuous_padicReduction_ulift p n.unop)
    naturality n m f := by
      ext U r
      change C(U.unop.left, ULift.{u + 1} ℤ_[p]) at r
      apply ContinuousMap.ext
      intro x
      apply ULift.ext
      exact (RingHom.congr_fun
        (PadicInt.zmod_cast_comp_toZModPow m.unop n.unop (leOfHom f.unop)) (r x).down).symm }

end Ladic
