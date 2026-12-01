/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeRankOneTrivializations
public import Ladic.ModuleTensorFramePairing
public import Ladic.ModuleLineTensorPowers

/-! Geometric lines are closed under the sheaf tensor product, its
structural unit, and its iterated powers. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

/-- The structure sheaf is a geometric line, trivial on the top open. -/
def nativeUnitLineTrivializations (X : Scheme.{u}) :
    ModuleLineTrivializationData X.sheaf (SheafOfModules.unit X.ringCatSheaf) where
  I := PUnit.{u+1}
  X _ := ⊤
  coversTop := (Opens.coversTop_iff (X : Type u) (fun _ : PUnit.{u+1} => ⊤)).mpr (by
    change (⨆ _ : PUnit.{u+1}, (⊤ : X.Opens)) = ⊤
    simp)
  trivialization _ := Iso.refl _

/-- Tensor the slice frames, including the tensor sheafification. -/
def nativeTensorLineTrivializations (X : Scheme.{u}) (M N : X.Modules)
    (qM : ModuleLineTrivializationData X.sheaf M)
    (qN : ModuleLineTrivializationData X.sheaf N) :
    ModuleLineTrivializationData X.sheaf (moduleTensor (R := X.sheaf.obj) M N) :=
  moduleTensorLineTrivializations.{u,u} X.sheaf M N qM qN

/-- Tensor powers remain geometric lines without redefining tensor
through a cohomological class or an abstract class-group operation. -/
def nativeTensorPowerLineTrivializations (X : Scheme.{u}) (M : X.Modules)
    (q : ModuleLineTrivializationData X.sheaf M) :
    ∀ n, ModuleLineTrivializationData X.sheaf (moduleLineTensorPower X.sheaf M n)
  | 0 => nativeUnitLineTrivializations X
  | n + 1 => nativeTensorLineTrivializations X _ M
      (nativeTensorPowerLineTrivializations X M q n) q

theorem nativeTensorPower_exists_rankOneLocalGenerators (X : Scheme.{u}) (M : X.Modules)
    (q : M.LocalGeneratorsData.{u}) [q.IsLocallyFreeData]
    (hI : ∀ i, (q.generators i).I = PUnit.{u+1}) (n : ℕ) :
    ∃ p : (moduleLineTensorPower X.sheaf M n).LocalGeneratorsData.{u},
      p.IsLocallyFreeData ∧ ∀ i, (p.generators i).I = PUnit.{u+1} :=
  nativeLine_exists_rankOneLocalGenerators X _
    (nativeTensorPowerLineTrivializations X M (nativeRankOneModuleTrivializations X M q hI) n)

end Ladic
