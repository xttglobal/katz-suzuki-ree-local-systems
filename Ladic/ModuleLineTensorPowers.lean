/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleTensor
public import Ladic.ModuleLineFrameSheaf
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FilteredColimits

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})

/-- Iterated sheaf tensor product, starting with the structural unit
module. This definition does not use cohomology or a class group. -/
def moduleLineTensorPower (M : SheafOfModules.{max u v} (frameCoefficientRing R)) :
    ℕ → SheafOfModules.{max u v} (frameCoefficientRing R) :=
  Nat.rec (SheafOfModules.unit _) (fun _ P => moduleTensor (R := R.obj) P M)

/-- Module-sheaf isomorphisms induce isomorphisms of their tensor powers. -/
def moduleLineTensorPowerIso
    {M N : SheafOfModules.{max u v} (frameCoefficientRing R)} (e : M ≅ N) :
    ∀ n, moduleLineTensorPower R M n ≅ moduleLineTensorPower R N n :=
  Nat.rec (Iso.refl _) (fun _ ih => moduleTensorIso (R := R.obj) ih e)

/-- A family of module sheaves compatible with zero and addition
identifies natural multiples with their tensor powers. -/
def moduleLineTensorPowerIsoOfAdd {A : Type w} [AddMonoid A]
    (L : A → SheafOfModules.{max u v} (frameCoefficientRing R))
    (e0 : L 0 ≅ SheafOfModules.unit (frameCoefficientRing R))
    (eadd : ∀ x y, L (x + y) ≅ moduleTensor (R := R.obj) (L x) (L y))
    (x : A) : ∀ n, L (n • x) ≅ moduleLineTensorPower R (L x) n :=
  Nat.rec ((eqToIso (congrArg L (zero_nsmul x))).trans e0)
    (fun n ih => (eqToIso (congrArg L (succ_nsmul x n))).trans
      ((eadd (n • x) x).trans (moduleTensorIso (R := R.obj) ih (Iso.refl (L x)))))

end Ladic
