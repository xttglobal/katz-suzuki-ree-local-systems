/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleSequenceModule
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.NumberTheory.Padics.RingHoms

/-! The canonical p-adic module on the torsion Tate system of any abelian
group. Its finite coordinates carry their canonical Z/p^r actions. -/

@[expose] public noncomputable section
universe u
namespace Ladic

variable (A : Type u) [AddCommGroup A]

/-- An n-torsion subgroup has its canonical Z/n-module structure. -/
instance additiveTorsionZModModule (n : ℕ) : Module (ZMod n) (additiveTorsionSubgroup A n) :=
  AddCommGroup.zmodModule (fun x => by
    apply Subtype.ext
    change n • x.val = 0
    exact x.property)

/-- Multiplication transition maps are linear with respect to residue reduction. -/
theorem additiveTorsionTransition_reduction_smul (p r : ℕ)
    (c : ZMod (p ^ (r + 1))) (x : additiveTorsionSubgroup A (p ^ (r + 1))) :
    additiveTorsionTransition A p r (c • x) =
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) c) •
        additiveTorsionTransition A p r x := by
  letI : Module (ZMod (p ^ (r + 1))) (additiveTorsionSubgroup A (p ^ r)) :=
    Module.compHom _ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)))
  exact ZMod.map_smul (additiveTorsionTransition A p r) c x

variable (p : ℕ) [Fact p.Prime]

/-- The p-adic action on finite torsion is reduction of the scalar. -/
instance additiveTorsionPadicModule (r : ℕ) :
    Module ℤ_[p] (additiveTorsionSubgroup A (p ^ r)) :=
  Module.compHom _ (PadicInt.toZModPow r)

theorem additiveTorsionTransition_padic_smul (r : ℕ) (a : ℤ_[p])
    (x : additiveTorsionSubgroup A (p ^ (r + 1))) :
    additiveTorsionTransition A p r (a • x) =
      a • additiveTorsionTransition A p r x := by
  change additiveTorsionTransition A p r ((PadicInt.toZModPow (r + 1) a) • x) =
    (PadicInt.toZModPow r a) • additiveTorsionTransition A p r x
  exact (additiveTorsionTransition_reduction_smul A p r
    (PadicInt.toZModPow (r + 1) a) x).trans
      (congrArg (fun c : ZMod (p ^ r) => c • additiveTorsionTransition A p r x)
        (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow r (r + 1)
          (Nat.le_succ r)) a))

/-- The compatible-sequence subgroup, with its original additive
structure, is canonically a module over the p-adic integers. -/
instance additiveTorsionTatePadicModule : Module ℤ_[p] (additiveTorsionTate A p) :=
  compatibleSequenceModule ℤ_[p] (fun r => additiveTorsionSubgroup A (p ^ r))
    (additiveTorsionTransition A p) (additiveTorsionTransition_padic_smul A p)

/-- Every finite coordinate uses precisely the corresponding residue scalar. -/
theorem additiveTorsionTate_smul_coordinate (a : ℤ_[p]) (x : additiveTorsionTate A p) (r : ℕ) :
    (a • x).val r = (PadicInt.toZModPow r a) • x.val r := rfl

end Ladic
