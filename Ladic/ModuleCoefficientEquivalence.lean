/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleSheafCoefficientRestriction

/-! Module-sheaf equivalence for inverse coefficient homomorphisms,
including different universes for the coefficient rings. -/

@[expose] public noncomputable section
universe u v w t s
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type t} [Category.{s} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {S : Sheaf J RingCat.{v}}
  (a : ModuleCoefficientMap R.obj S.obj) (b : ModuleCoefficientMap S.obj R.obj)

/-- Restriction along inverse coefficient homomorphisms leaves every section
and every restriction map unchanged. -/
def moduleCoefficientRestrictionInverseIso
    (h : ∀ U (r : R.obj.obj U), b.app U (a.app U r) = r) :
    moduleSheafCoefficientRestriction b ⋙
      moduleSheafCoefficientRestriction a ≅ 𝟭 (SheafOfModules.{w} R) :=
  NatIso.ofComponents (fun M =>
    (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (fun U =>
        LinearEquiv.toModuleIso
          (X₁ := ((moduleSheafCoefficientRestriction a).obj
            ((moduleSheafCoefficientRestriction b).obj M)).val.obj U)
          (X₂ := M.val.obj U)
          { toAddEquiv := AddEquiv.refl _
            map_smul' := fun r x => by
              let y : M.val.obj U := x
              change b.app U (a.app U r) • y = r • y
              exact congrArg (fun c : R.obj.obj U => c • y) (h U r) })
        (by intro U V f; ext x; rfl)))
    (by intro M N f; ext U x; rfl)

/-- The equivalence of module sheaves induced by inverse coefficient maps.
It uses section modules and is independent of any local basis. -/
def moduleCoefficientEquivalence
    (hba : ∀ U (r : R.obj.obj U), b.app U (a.app U r) = r)
    (hab : ∀ U (r : S.obj.obj U), a.app U (b.app U r) = r) :
    SheafOfModules.{w} R ≌ SheafOfModules.{w} S where
  functor := moduleSheafCoefficientRestriction b
  inverse := moduleSheafCoefficientRestriction a
  unitIso := (moduleCoefficientRestrictionInverseIso a b hba).symm
  counitIso := moduleCoefficientRestrictionInverseIso b a hab
  functor_unitIso_comp M := by ext U x; rfl

end Ladic
