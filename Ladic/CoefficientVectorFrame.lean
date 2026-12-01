/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientVectorModule
public import Ladic.Restriction

/-! A finite vector of continuous coefficient functions is the finite
free coefficient sheaf, with coordinate projections as its frame. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (r : ℕ)

def coefficientVectorProjection (i : Fin r) :
    coefficientVectorModule (X := X) (K := K) r ⟶ SheafOfModules.unit (coefficientRing X K) where
  val.app V := by
    let M := (coefficientVectorModule (X := X) (K := K) r).val.obj V
    letI : Module (C(V.unop.left, K)) M := M.isModule
    exact @ModuleCat.ofHom (C(V.unop.left, K)) _ M (C(V.unop.left, K))
      _ M.isModule _ _ {
      toFun := fun s => (ContinuousMap.eval i).comp s
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  val.naturality {V W} f := by
    ext s
    apply ContinuousMap.ext
    intro x
    rfl

def coefficientVectorAssemble :
    finiteFree (coefficientRing X K) r ⟶ coefficientVectorModule (X := X) (K := K) r where
  val.app V := by
    let M := (finiteFree (coefficientRing X K) r).val.obj V
    let N := (coefficientVectorModule (X := X) (K := K) r).val.obj V
    letI : Module (C(V.unop.left, K)) M := M.isModule
    letI : Module (C(V.unop.left, K)) N := N.isModule
    exact @ModuleCat.ofHom (C(V.unop.left, K)) _ M N _ M.isModule _ N.isModule {
      toFun := fun s => ContinuousMap.pi (fun i =>
        (Pi.π (fun _ : Fin r => SheafOfModules.unit (coefficientRing X K)) i).val.app V s)
      map_add' := by
        intro s t
        apply ContinuousMap.ext
        intro x
        funext i
        exact congrArg (fun z : C(V.unop.left, K) => z x)
          (((Pi.π (fun _ : Fin r => SheafOfModules.unit (coefficientRing X K)) i).val.app V).hom.map_add s t)
      map_smul' := by
        intro c s
        apply ContinuousMap.ext
        intro x
        funext i
        exact congrArg (fun z : C(V.unop.left, K) => z x)
          (((Pi.π (fun _ : Fin r => SheafOfModules.unit (coefficientRing X K)) i).val.app V).hom.map_smul c s) }
  val.naturality {V W} f := by
    ext s
    apply ContinuousMap.ext
    intro x
    funext i
    exact congrArg (fun z : C(W.unop.left, K) => z x)
      (CategoryTheory.congr_fun
        ((Pi.π (fun _ : Fin r => SheafOfModules.unit (coefficientRing X K)) i).val.naturality f) s)

theorem coefficientVectorAssemble_projection (i : Fin r) :
    coefficientVectorAssemble (X := X) (K := K) r ≫ coefficientVectorProjection r i =
      Pi.π (fun _ : Fin r => SheafOfModules.unit (coefficientRing X K)) i := by
  ext V s
  apply ContinuousMap.ext
  intro x
  rfl

def coefficientVectorFrame :
    coefficientVectorModule (X := X) (K := K) r ≅ finiteFree (coefficientRing X K) r where
  hom := Pi.lift (coefficientVectorProjection r)
  inv := coefficientVectorAssemble r
  hom_inv_id := by
    ext V s
    apply ContinuousMap.ext
    intro x
    funext i
    have he : (Pi.lift (coefficientVectorProjection (X := X) (K := K) r) ≫
        coefficientVectorAssemble r) ≫ coefficientVectorProjection r i =
        coefficientVectorProjection r i := by
      rw [Category.assoc, coefficientVectorAssemble_projection, Pi.lift_π]
    exact congrArg (fun f => (show C(V.unop.left, K) from f.val.app V s) x) he
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_π, coefficientVectorAssemble_projection, Category.id_comp]

end Ladic
