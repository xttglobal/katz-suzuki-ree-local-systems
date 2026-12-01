/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleRepresentableSections
public import Ladic.FlasqueCohomologyVanishing

/-! Injective module sheaves have flasque and acyclic underlying abelian
sheaves, without asserting that the underlying sheaf is injective. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

theorem nativeInjective_sections_surjective (M : SheafOfModules.{u} R) [Injective M]
    {U V : Opens X} (i : U ⟶ V) : Function.Surjective (M.val.map i.op) := by
  intro s
  let g := (nativeFreeRepresentableHomEquiv X R U M).symm s
  let f := (nativeFreeRepresentableFunctor X R).map i
  letI : Mono f := nativeFreeRepresentable_mono X R i
  refine ⟨nativeFreeRepresentableHomEquiv X R V M (Injective.factorThru g f), ?_⟩
  rw [← nativeFreeRepresentableHomEquiv_restrict]
  change nativeFreeRepresentableHomEquiv X R U M (f ≫ Injective.factorThru g f) = s
  rw [Injective.comp_factorThru]
  exact (nativeFreeRepresentableHomEquiv X R U M).apply_symm_apply s

instance nativeInjective_underlying_isFlasque (M : SheafOfModules.{u} R) [Injective M] :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj M) where
  epi {U V} i := (AddCommGrpCat.epi_iff_surjective _).mpr
    (nativeInjective_sections_surjective X R M i.unop)

instance nativeInjective_underlying_H_succ_subsingleton
    (M : SheafOfModules.{u} R) [Injective M] (i : ℕ) :
    Subsingleton (Sheaf.H.{u,u} ((SheafOfModules.toSheaf R).obj M) (i + 1)) :=
  topologicalFlasque_H_succ_subsingleton X ((SheafOfModules.toSheaf R).obj M) i

end Ladic
