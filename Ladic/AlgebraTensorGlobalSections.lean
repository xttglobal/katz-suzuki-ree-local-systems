/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.GeometricProetaleModuleTensor
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! The canonical tensor-to-sections map determined by sections on a terminal
object. All restrictions and scalar compatibility come from the given module
presheaf; no naturality data is added to the input. -/

@[expose] public noncomputable section
universe u v w t z
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section TensorLift
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {M : Type u} [AddCommGroup M] [Module R M] (N : ModuleCat.{z} S)

/-- Scalar extension of a map into the restricted module. The target keeps
its S-action throughout the balanced tensor construction. -/
def algebraTensorRestrictedLift
    (α : M →ₗ[R] (ModuleCat.restrictScalars (algebraMap R S)).obj N) :
    S ⊗[R] M →ₗ[S] N := by
  let b : S →+ M →+ N :=
    { toFun := fun a =>
        { toFun := fun m => a • (show N from α m)
          map_zero' := by simp only [map_zero, smul_zero]
          map_add' := fun m n => by simp only [map_add, smul_add] }
      map_zero' := by ext m; exact zero_smul S (show N from α m)
      map_add' := fun a c => by ext m; exact add_smul a c (show N from α m) }
  have hb : ∀ (r : R) (a : S) (m : M), b (r • a) m = b a (r • m) := by
    intro r a m
    let x : N := α m
    have hα : (show N from α (r • m)) = algebraMap R S r • x := α.map_smul r m
    change (r • a) • x = a • (show N from α (r • m))
    exact (congrArg (fun c : S => c • x) (Algebra.smul_def r a)).trans
      ((congrArg (fun c : S => c • x) (mul_comm (algebraMap R S r) a)).trans
        ((mul_smul a (algebraMap R S r) x).trans
          (congrArg (fun y : N => a • y) hα.symm)))
  let l := TensorProduct.liftAddHom b hb
  exact
    { toFun := l
      map_add' := l.map_add
      map_smul' := by
        intro a x
        induction x using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | tmul c m =>
          change l (a • (c ⊗ₜ[R] m)) = a • l (c ⊗ₜ[R] m)
          rw [TensorProduct.smul_tmul']
          exact mul_smul a c (show N from α m) }

@[simp] theorem algebraTensorRestrictedLift_tmul
    (α : M →ₗ[R] (ModuleCat.restrictScalars (algebraMap R S)).obj N)
    (a : S) (m : M) :
    algebraTensorRestrictedLift N α (a ⊗ₜ[R] m) = a • (show N from α m) := rfl
end TensorLift

variable {C : Type w} [Category.{t} C] {R : Type u} [CommRing R]
  (A : Cᵒᵖ ⥤ CommAlgCat.{v} R)
  (F : PresheafOfModules.{max u v} (algebraCoefficientPresheaf A))

/-- Sections with their R-action obtained from the coefficient algebra. -/
abbrev algebraModuleSectionsOverBase (U : Cᵒᵖ) : ModuleCat.{max u v} R :=
  (ModuleCat.restrictScalars (algebraMap R (A.obj U))).obj (F.obj U)

/-- Every restriction is R-linear: this follows from semilinearity over A
and the fact that A's maps are R-algebra homomorphisms. -/
def algebraModuleRestrictionOverBase {U V : Cᵒᵖ} (f : U ⟶ V) :
    algebraModuleSectionsOverBase A F U →ₗ[R] algebraModuleSectionsOverBase A F V where
  toFun x := F.map f x
  map_add' x y := (F.map f).hom.map_add (show F.obj U from x) (show F.obj U from y)
  map_smul' r x := by
    let y : F.obj V := F.map f x
    change F.map f (algebraMap R (A.obj U) r • (show F.obj U from x)) =
      algebraMap R (A.obj V) r • y
    exact (F.map_smul f (algebraMap R (A.obj U) r) x).trans
      (congrArg (fun a : A.obj V => a • y) ((A.map f).hom.commutes r))

variable {T : C} (hT : IsTerminal T) {M : Type u} [AddCommGroup M] [Module R M]
  (α : M →ₗ[R] algebraModuleSectionsOverBase A F (op T))

/-- The R-linear family obtained by restricting the supplied global sections. -/
def algebraGlobalSectionsRestriction (U : Cᵒᵖ) :
    M →ₗ[R] algebraModuleSectionsOverBase A F U :=
  (algebraModuleRestrictionOverBase A F (hT.from U.unop).op).comp α

theorem algebraGlobalSectionsRestriction_naturality {U V : Cᵒᵖ}
    (f : U ⟶ V) (m : M) :
    F.map f (algebraGlobalSectionsRestriction A F hT α U m) =
      algebraGlobalSectionsRestriction A F hT α V m := by
  have h : (hT.from U.unop).op ≫ f = (hT.from V.unop).op :=
    Quiver.Hom.unop_inj ((hT.hom_ext _ _))
  exact (F.map_comp_apply (hT.from U.unop).op f (α m)).symm.trans
    (F.congr_map_apply h (α m))

/-- The canonical morphism a tensor m ↦ a times the restriction of α(m).
Its naturality is proved from the presheaf laws and the terminal object's
unique arrows. -/
def algebraTensorGlobalSectionsMap : algebraTensorPresheaf A M ⟶ F where
  app U := ModuleCat.ofHom (X := (algebraTensorPresheaf A M).obj U) (Y := F.obj U)
    (algebraTensorRestrictedLift (R := R) (S := A.obj U) (M := M)
      (F.obj U) (algebraGlobalSectionsRestriction A F hT α U))
  naturality {U V} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      let p : F.obj U := algebraGlobalSectionsRestriction A F hT α U m
      let q : F.obj V := algebraGlobalSectionsRestriction A F hT α V m
      let r : F.obj V := F.map f p
      change (A.map f).hom a • q = F.map f (a • p)
      exact (congrArg (fun z : F.obj V => (A.map f).hom a • z)
        (algebraGlobalSectionsRestriction_naturality A F hT α f m).symm).trans
          (F.map_smul f a p).symm

@[simp] theorem algebraTensorGlobalSectionsMap_tmul (U : Cᵒᵖ)
    (a : A.obj U) (m : M) :
    (algebraTensorGlobalSectionsMap A F hT α).app U (a ⊗ₜ[R] m) =
      (let x : F.obj U := F.map (hT.from U.unop).op (α m); a • x) := rfl

/-- The map extends the given terminal sections. -/
theorem algebraTensorGlobalSectionsMap_terminal (m : M) :
    (algebraTensorGlobalSectionsMap A F hT α).app (op T)
      ((1 : A.obj (op T)) ⊗ₜ[R] m) = α m := by
  rw [algebraTensorGlobalSectionsMap_tmul]
  change (1 : A.obj (op T)) •
    (show F.obj (op T) from F.map (hT.from T).op (α m)) = α m
  rw [one_smul, hT.from_self]
  change F.map (𝟙 (op T)) (α m) = α m
  rw [F.map_id]
  rfl

end Ladic
