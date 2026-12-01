/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ModuleForgetNatIsoAddEquiv
import Ladic.SheafCohomologyRightDerivedSectionsNaturality

/-! Thin component formulas keep the established coefficient forget
comparison separate from its large derived functor definitions. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite
universe u v w

theorem moduleForgetNatIsoAddEquiv_inverse_comparison
    {L : Type u} [Ring L] {C : Type*} [Category* C]
    (F : C ⥤ ModuleCat.{w} L) (G H : C ⥤ Ab.{w})
    (η : F ⋙ forget₂ (ModuleCat.{w} L) Ab.{w} ≅ G) (σ : H ≅ G)
    (M : C) (x : F.obj M) :
    σ.hom.app M (moduleForgetNatIsoAddEquiv F H (η ≪≫ σ.symm) M x) =
      η.hom.app M x := by
  change σ.hom.app M (σ.inv.app M (η.hom.app M x)) = _
  exact ConcreteCategory.congr_hom (σ.inv_hom_id_app M) (η.hom.app M x)

theorem sheafCohomologyRightDerivedSectionsNatIso_hom_apply
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J Ab.{max u v}] {T : C} (hT : IsTerminal T)
    [HasInjectiveResolutions (Sheaf J Ab.{max u v})]
    [HasExt.{max u v} (Sheaf J Ab.{max u v})]
    (M : Sheaf J Ab.{max u v}) (n : ℕ) (x : M.H n) :
    (sheafCohomologyRightDerivedSectionsNatIso J hT n).hom.app M x =
      sheafCohomologyRightDerivedSectionsAddEquiv J hT M n x := rfl

end Ladic
