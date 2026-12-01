/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleTensor
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.RingTheory.Finiteness.Projective

@[expose] public noncomputable section

universe u v w t
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{t} C] (J : GrothendieckTopology C)

/-- A split retract of a sheaf is a sheaf. The proof uses the equalizer
of the splitting idempotent and the identity. -/
theorem geometric_isSheaf_of_split {P Q : Cᵒᵖ ⥤ Type v}
    (i : P ⟶ Q) (r : Q ⟶ P) (h : i ≫ r = 𝟙 P)
    (hQ : Presheaf.IsSheaf J Q) : Presheaf.IsSheaf J P := by
  let c : Fork (r ≫ i) (𝟙 Q) := Fork.ofι i (by simp [← Category.assoc, h])
  have hc : IsLimit c := Fork.IsLimit.mk c (fun s => s.ι ≫ r)
    (fun s => by simpa [c, Category.assoc] using s.condition)
    (fun s m hm => by
      let m' : s.pt ⟶ P := m
      have hm' : m' ≫ i = s.ι := hm
      change m' = s.ι ≫ r
      calc
        m' = m' ≫ (i ≫ r) := by rw [h, Category.comp_id]
        _ = (m' ≫ i) ≫ r := (Category.assoc _ _ _).symm
        _ = s.ι ≫ r := congrArg (fun k => k ≫ r) hm')
  exact ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf J) hc
    (by rintro (_ | _) <;> exact hQ)

variable {R : Type u} [CommRing R] (A : Cᵒᵖ ⥤ CommAlgCat.{v} R)

/-- The concrete finite tensor/power equivalence, with explicit lifted Types morphisms. -/
def tensorFreeFunctionEquiv (B : CommAlgCat.{v} R) (n : ℕ) :
    (B ⊗[R] (Fin n → R)) ≃
      (ULift.{max u v} (Fin n) ⟶ ULift.{u} B) where
  toFun x := ↾fun i =>
    ULift.up (TensorProduct.piScalarRight R B B (Fin n) x i.down)
  invFun x := (TensorProduct.piScalarRight R B B (Fin n)).symm
    (fun i => (x (ULift.up i)).down)
  left_inv x := (TensorProduct.piScalarRight R B B (Fin n)).symm_apply_apply x
  right_inv x := by ext i; simp

/-- The finite-free tensor presheaf is a finite power of the lifted
coefficient presheaf, via the canonical tensor/pi equivalence. -/
def algebraTensorFreeUnderlyingIso (n : ℕ) :
    (algebraTensorPresheaf A (Fin n → R)).presheaf ⋙ forget Ab ≅
      (A ⋙ forget (CommAlgCat.{v} R) ⋙ uliftFunctor.{u}) ⋙
        coyoneda.obj (op (ULift.{max u v} (Fin n))) :=
  NatIso.ofComponents (fun U => (tensorFreeFunctionEquiv (A.obj U) n).toIso) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro x
    change tensorFreeFunctionEquiv (A.obj V) n
        (TensorProduct.map (A.map f).hom.toLinearMap LinearMap.id x) =
      tensorFreeFunctionEquiv (A.obj U) n x ≫
        (↾fun a : ULift.{u} (A.obj U) => ULift.up ((A.map f).hom a.down))
    apply ConcreteCategory.hom_ext
    intro i
    apply ULift.ext
    change (TensorProduct.piScalarRight R (A.obj V) (A.obj V) (Fin n)
        (TensorProduct.map (A.map f).hom.toLinearMap LinearMap.id x)) i.down =
      (A.map f).hom
        ((TensorProduct.piScalarRight R (A.obj U) (A.obj U) (Fin n) x) i.down)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
        map_smul]
    | add x y hx hy => simp_all)

theorem algebraTensorPresheaf_isSheaf_free
    (hA : Presheaf.IsSheaf J (A ⋙ forget (CommAlgCat.{v} R))) (n : ℕ) :
    Presheaf.IsSheaf J
      ((algebraTensorPresheaf A (Fin n → R)).presheaf ⋙ forget Ab) := by
  apply (Presheaf.isSheaf_of_iso_iff (algebraTensorFreeUnderlyingIso A n)).mpr
  apply Presheaf.isSheaf_comp_of_isSheaf
  exact Presheaf.isSheaf_comp_of_isSheaf J _ uliftFunctor.{u} hA

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- Finite projectivity proves descent for the tensor sections. The only
sheaf hypothesis is descent of the coefficient ring itself. -/
theorem algebraTensorPresheaf_isSheaf
    (hA : Presheaf.IsSheaf J (A ⋙ forget (CommAlgCat.{v} R)))
    [Module.Finite R M] [Module.Projective R M] :
    Presheaf.IsSheaf J (algebraTensorPresheaf A M).presheaf := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let F := PresheafOfModules.toPresheaf (algebraCoefficientPresheaf A) ⋙
    (Functor.whiskeringRight Cᵒᵖ Ab (Type (max u v))).obj (forget Ab)
  have hsplit : F.map (algebraTensorPresheafMap A g) ≫
      F.map (algebraTensorPresheafMap A f) = 𝟙 _ := by
    rw [← F.map_comp, algebraTensorPresheafMap_comp, hfg,
      algebraTensorPresheafMap_id, F.map_id]
  have h := geometric_isSheaf_of_split J _ _ hsplit
    (algebraTensorPresheaf_isSheaf_free J A hA n)
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (forget Ab) h

end Ladic
