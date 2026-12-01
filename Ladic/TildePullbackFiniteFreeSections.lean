/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Global sections of a geometric pullback of a finite free affine module. The
target scheme need not be affine. The tensor scalar action is the one induced by
its scheme morphism to the affine base. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}}

/-- Inverse image of opens is final: it carries the terminal open to the
terminal open. Consequently geometric pullback preserves free modules. -/
theorem schemeOpensMap_final (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f.base).Final := by
  let F := TopologicalSpace.Opens.map f.base
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : X.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens) ⋙ F).Final :=
    Functor.final_of_natIso (F := Functor.fromPUnit.{0} (⊤ : X.Opens))
      (Discrete.natIso (fun _ => eqToIso (by simp [F])))
  exact Functor.final_of_final_comp (Functor.fromPUnit.{0} (⊤ : Y.Opens)) F

variable (X)

/-- Evaluation of the finite free structure-module sheaf is the finite power
of regular functions. Evaluation preserves products, and the finite coproduct
defining `free` is its biproduct. -/
def geometricFreeGlobalSectionsIso (ι : Type u) [Fintype ι] :
    (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        (SheafOfModules.free (R := X.ringCatSheaf) ι) ≅
      ModuleCat.of Γ(X, ⊤) (ι → Γ(X, ⊤)) := by
  let E := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  let V : ι → X.Modules := fun _ => SheafOfModules.unit X.ringCatSheaf
  letI : HasBiproduct V := HasBiproduct.of_hasProduct V
  exact E.mapIso ((biproduct.isoCoproduct V).symm ≪≫ biproduct.isoProduct V) ≪≫
    PreservesProduct.iso E V ≪≫ ModuleCat.piIsoPi (fun i => E.obj (V i))

variable {X} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

/-- Regular functions with the base-ring action supplied by the scheme map. -/
def affineMapSectionAlgebra : CommAlgCat.{u} R := by
  letI : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra
  exact CommAlgCat.of R Γ(X, ⊤)

/-- Pulling the tilde sheaf of a finite free module to any scheme gives the
finite free structure-module sheaf, without an affineness hypothesis. -/
def tildePullbackFiniteFreeIso (ι : Type u) [Fintype ι] :
    (Scheme.Modules.pullback f).obj (tilde (ModuleCat.of R (ι → R))) ≅
      SheafOfModules.free (R := X.ringCatSheaf) ι := by
  letI := schemeOpensMap_final f
  let e : ModuleCat.of R (ι → R) ≅ ModuleCat.of R (ι →₀ R) :=
    (Finsupp.linearEquivFunOnFinite R R ι).symm.toModuleIso
  exact (Scheme.Modules.pullback f).mapIso
    ((tilde.functor R).mapIso e ≪≫ tildeFinsupp ι) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom ι

/-- Global sections of the geometric pullback are the scalar extension on
finite free modules. This holds for arbitrary target schemes. -/
def tildePullbackFiniteFreeGlobalSectionsIso (ι : Type u) [Fintype ι] :
    (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback f).obj (tilde (ModuleCat.of R (ι → R)))) ≅
      ModuleCat.of (affineMapSectionAlgebra f)
        ((affineMapSectionAlgebra f) ⊗[R] (ι → R)) := by
  classical
  exact (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso
      (tildePullbackFiniteFreeIso f ι) ≪≫
    geometricFreeGlobalSectionsIso X ι ≪≫
    (TensorProduct.piScalarRight R (affineMapSectionAlgebra f)
      (affineMapSectionAlgebra f) ι).symm.toModuleIso

end Ladic
