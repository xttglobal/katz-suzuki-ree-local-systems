/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafKernelSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The concrete sheaf kernel gives the categorical kernel and an exact
sequence, without replacing the section modules. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

def concreteSheafKernelFork (f : M ⟶ N) : KernelFork f :=
  KernelFork.ofι (sheafConcreteKernelι f) (sheafConcreteKernelι_comp f)

def concreteSheafKernelForkIsLimit (f : M ⟶ N) :
    IsLimit (concreteSheafKernelFork f) := by
  apply isLimitOfReflects (SheafOfModules.forget R)
  exact ((concreteSheafKernelFork f).isLimitMapConeEquiv (SheafOfModules.forget R)).symm
    (sheafKernelForkIsLimit f)

instance concreteSheafKernelι_mono (f : M ⟶ N) : Mono (sheafConcreteKernelι f) :=
  mono_of_isLimit_fork (concreteSheafKernelForkIsLimit f)

def concreteSheafKernelSequence (f : M ⟶ N) : ShortComplex (SheafOfModules.{u} R) :=
  ShortComplex.mk (sheafConcreteKernelι f) f (sheafConcreteKernelι_comp f)

theorem concreteSheafKernelSequence_exact (f : M ⟶ N) :
    (concreteSheafKernelSequence f).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (concreteSheafKernelForkIsLimit f)

theorem concreteSheafKernelSequence_shortExact (f : M ⟶ N) [Epi f] :
    (concreteSheafKernelSequence f).ShortExact where
  exact := concreteSheafKernelSequence_exact f
  mono_f := concreteSheafKernelι_mono f
  epi_g := inferInstanceAs (Epi f)

end Ladic
