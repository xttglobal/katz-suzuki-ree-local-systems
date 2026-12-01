/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringModule
public import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

/-! # Character coefficient sheaves

Constant coefficient scalars act on coefficient module sheaves.
Combining this with the deck action defines a character-twisted action;
its fixed-section sheaf has the proved pointwise equivariance formula.
Local freeness is a separate theorem, not part of this definition.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {X : Scheme.{u}} {K : Type v} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

set_option backward.isDefEq.respectTransparency false in
noncomputable def coefficientScalar (M : SheafOfModules.{max u v} (coefficientRing X K))
    (c : K) : M ⟶ M where
  val.app V := ModuleCat.ofHom
    (LinearMap.lsmul (C(V.unop.left, K)) (M.val.obj V) (ContinuousMap.const _ c))
  val.naturality {V W} f := by
    ext s
    change (ContinuousMap.const W.unop.left c) • M.val.map f s =
      M.val.map f ((ContinuousMap.const V.unop.left c) • s)
    rw [M.val.map_smul]
    rfl

@[simp]
theorem coefficientScalar_one (M : SheafOfModules.{max u v} (coefficientRing X K)) :
    coefficientScalar M (1 : K) = 𝟙 M := by
  ext V s
  change (ContinuousMap.const V.unop.left (1 : K)) • s = s
  simp

theorem coefficientScalar_mul (M : SheafOfModules.{max u v} (coefficientRing X K)) (c d : K) :
    coefficientScalar M (c * d) = coefficientScalar M c ≫ coefficientScalar M d := by
  ext V s
  change (ContinuousMap.const V.unop.left (c * d)) • s =
    (ContinuousMap.const V.unop.left d) • (ContinuousMap.const V.unop.left c) • s
  rw [← mul_smul]
  congr 1
  ext x
  exact mul_comm c d

@[reassoc]
theorem coefficientScalar_naturality {M N : SheafOfModules.{max u v} (coefficientRing X K)}
    (f : M ⟶ N) (c : K) : coefficientScalar M c ≫ f = f ≫ coefficientScalar N c := by
  ext V s
  exact (f.val.app V).hom.map_smul (ContinuousMap.const V.unop.left c) s

noncomputable def coefficientScalarAut (M : SheafOfModules.{max u v} (coefficientRing X K))
    (c : Kˣ) : Aut M where
  hom := coefficientScalar M c
  inv := coefficientScalar M ↑c⁻¹
  hom_inv_id := by rw [← coefficientScalar_mul, Units.mul_inv, coefficientScalar_one]
  inv_hom_id := by rw [← coefficientScalar_mul, Units.inv_mul, coefficientScalar_one]

variable {G : Type*} [Group G] {U : X.ProEt}

noncomputable def characterCoveringAut (a : G →* Aut U) (χ : G →* Kˣ) (g : G) :
    Aut (coveringModule (coefficientRing X K) U) :=
  coefficientScalarAut _ (χ g) * coveringGroupAction (coefficientRing X K) U a g

noncomputable def characterCoveringAction (a : G →* Aut U) (χ : G →* Kˣ) :
    G →* Aut (coveringModule (coefficientRing X K) U) where
  toFun := characterCoveringAut a χ
  map_one' := by
    apply Iso.ext
    change (coveringGroupAction (coefficientRing X K) U a 1).hom ≫
      coefficientScalar _ ↑(χ 1) = 𝟙 _
    simp [coefficientScalar_one]
    rfl
  map_mul' g h := by
    apply Iso.ext
    change (coveringGroupAction (coefficientRing X K) U a (g * h)).hom ≫
      coefficientScalar _ ↑(χ (g * h)) =
      ((coveringGroupAction (coefficientRing X K) U a h).hom ≫ coefficientScalar _ ↑(χ h)) ≫
        ((coveringGroupAction (coefficientRing X K) U a g).hom ≫ coefficientScalar _ ↑(χ g))
    rw [map_mul, map_mul, Units.val_mul, mul_comm (↑(χ g) : K), coefficientScalar_mul]
    change (_ ≫ _) ≫ (_ ≫ _) = (_ ≫ _) ≫ (_ ≫ _)
    simp only [Category.assoc, coefficientScalar_naturality_assoc]

variable [Finite G]

noncomputable def characterSheaf (a : G →* Aut U) (χ : G →* Kˣ) :
    SheafOfModules.{max u v} (coefficientRing X K) :=
  invariantSheaf (characterCoveringAction a χ)

noncomputable def characterSheafι (a : G →* Aut U) (χ : G →* Kˣ) :
    characterSheaf a χ ⟶ coveringModule (coefficientRing X K) U :=
  invariantSheafι _

noncomputable def characterSection (a : G →* Aut U) (χ : G →* Kˣ)
    (V : X.ProEt) (s : (characterSheaf a χ).val.obj (Opposite.op V)) :
    C((U ⨯ V).left, K) :=
  (characterSheafι a χ).val.app (Opposite.op V) s

theorem characterSection_equivariance (a : G →* Aut U) (χ : G →* Kˣ)
    (V : X.ProEt) (s : (characterSheaf a χ).val.obj (Opposite.op V))
    (g : G) (x : (U ⨯ V).left) :
    (χ g : K) * characterSection a χ V s ((prod.map (a g).inv (𝟙 V)).left x) =
      characterSection a χ V s x := by
  have h := invariantSheafι_fixed (characterCoveringAction a χ) g
  exact congrArg (fun f => (show C((U ⨯ V).left, K) from f.val.app (Opposite.op V) s) x) h

omit [Finite G] in
theorem characterCoveringAction_trivial (a : G →* Aut U) :
    characterCoveringAction a (1 : G →* Kˣ) =
      coveringGroupAction (coefficientRing X K) U a := by
  ext g : 1
  apply Iso.ext
  change _ ≫ coefficientScalar _ (1 : K) = _
  rw [coefficientScalar_one, Category.comp_id]

end Ladic
