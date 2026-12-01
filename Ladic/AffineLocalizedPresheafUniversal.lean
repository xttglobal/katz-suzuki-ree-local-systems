/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineModulePresheafHom

/-! An affine module presheaf whose basic-open maps are localizations
represents the same morphisms into module sheaves as its original
coefficient module. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry TopologicalSpace Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : CommRingCat.{u}}

def affineCoefficientTopRestriction (F : TopCat.Presheaf (ModuleCat R) (Spec R)) :
    (Functor.const (Spec R).Opensᵒᵖ).obj (F.obj (.op ⊤)) ⟶ F where
  app U := F.map (homOfLE le_top).op
  naturality := by
    intro U V i
    simp only [Functor.const_obj_map, ← F.map_comp]
    rfl

variable (P : (Spec R).PresheafOfModules) (M : ModuleCat R)
  (ι : (Functor.const (Spec R).Opensᵒᵖ).obj M ⟶ affineModulePresheafCoefficients P)
  (hl : ∀ r : R, IsLocalizedModule (.powers r)
    (ι.app (.op (PrimeSpectrum.basicOpen r))).hom)

def affineLocalizedPresheafDesc (N : (Spec R).Modules)
    (l : M ⟶ (modulesSpecToSheaf.obj N).obj.obj (.op ⊤)) :
    affineModulePresheafCoefficients P ⟶ (modulesSpecToSheaf.obj N).obj :=
  TopCat.Sheaf.restrictHomEquivHom _ _ PrimeSpectrum.isBasis_basic_opens
    { app (r : Rᵒᵖ) := by
        letI := hl r.unop
        exact ModuleCat.ofHom
          (X := (affineModulePresheafCoefficients P).obj (.op (PrimeSpectrum.basicOpen r.unop)))
          (Y := (modulesSpecToSheaf.obj N).obj.obj (.op (PrimeSpectrum.basicOpen r.unop)))
          (IsLocalizedModule.lift (.powers r.unop)
          (ι.app (.op (PrimeSpectrum.basicOpen r.unop))).hom
          (l ≫ (modulesSpecToSheaf.obj N).obj.map (homOfLE le_top).op).hom (by
            rw [Subtype.forall]
            change Submonoid.powers _ ≤ (IsUnit.submonoid _).comap _
            simp only [Submonoid.powers_le, Submonoid.mem_comap]
            exact N.isUnit_algebraMap_end_of_le_basicOpen r.unop le_rfl))
      naturality {r s : Rᵒᵖ} i := by
        letI := hl r.unop
        letI := hl s.unop
        ext1
        apply IsLocalizedModule.ext (.powers r.unop)
          (ι.app (.op (PrimeSpectrum.basicOpen r.unop))).hom
        · rw [Subtype.forall]
          change Submonoid.powers _ ≤ (IsUnit.submonoid _).comap _
          simp only [Submonoid.powers_le, Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
          obtain ⟨n, a, e⟩ : ∃ n, r.unop ∣ s.unop ^ n := by
            simpa only [Ideal.mem_radical_iff, Ideal.mem_span_singleton] using
              (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp (i.1.hom.le)
          refine ((Commute.isUnit_mul_iff (b := algebraMap R _ a)
            (.map (.all _ _) _)).mp ?_).1
          rw [← map_mul, ← e, map_pow]
          exact (N.isUnit_algebraMap_end_of_le_basicOpen s.unop le_rfl).pow n
        · ext x
          have hi := congr($(ι.naturality ((inducedFunctor PrimeSpectrum.basicOpen).op.map i)).hom x)
          change (ι.app (.op (PrimeSpectrum.basicOpen s.unop))).hom x =
            ((affineModulePresheafCoefficients P).map
              ((inducedFunctor PrimeSpectrum.basicOpen).op.map i)).hom
                ((ι.app (.op (PrimeSpectrum.basicOpen r.unop))).hom x) at hi
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Functor.comp_map]
          erw [← hi]
          erw [IsLocalizedModule.lift_apply, IsLocalizedModule.lift_apply]
          have ht : (modulesSpecToSheaf.obj N).obj.map (homOfLE le_top).op =
              (modulesSpecToSheaf.obj N).obj.map (homOfLE le_top).op ≫
                (modulesSpecToSheaf.obj N).obj.map
                  ((inducedFunctor PrimeSpectrum.basicOpen).op.map i) :=
            (modulesSpecToSheaf.obj N).obj.map_comp (homOfLE le_top).op
              ((inducedFunctor PrimeSpectrum.basicOpen).op.map i)
          exact congrArg (fun j => j (l x)) ht }

theorem affineLocalizedPresheafDesc_factor (N : (Spec R).Modules)
    (l : M ⟶ (modulesSpecToSheaf.obj N).obj.obj (.op ⊤)) :
    ι ≫ affineLocalizedPresheafDesc P M ι hl N l =
      (Functor.const (Spec R).Opensᵒᵖ).map l ≫
        affineCoefficientTopRestriction (modulesSpecToSheaf.obj N).obj := by
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro r
  letI := hl r
  ext x
  change (affineLocalizedPresheafDesc P M ι hl N l).app
      (.op (PrimeSpectrum.basicOpen r)) (ι.app _ x) = _
  simp only [affineLocalizedPresheafDesc, TopCat.Sheaf.extend_hom_app]
  exact IsLocalizedModule.lift_apply _ _ _ _ x

include hl in
theorem affineLocalizedPresheafHom_ext (N : (Spec R).Modules)
    {f g : affineModulePresheafCoefficients P ⟶ (modulesSpecToSheaf.obj N).obj}
    (he : ι ≫ f = ι ≫ g) : f = g := by
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro r
  letI := hl r
  apply ModuleCat.hom_ext
  apply IsLocalizedModule.ext (.powers r) (ι.app (.op (PrimeSpectrum.basicOpen r))).hom
  · rw [Subtype.forall]
    change Submonoid.powers _ ≤ (IsUnit.submonoid _).comap _
    simp only [Submonoid.powers_le, Submonoid.mem_comap]
    exact N.isUnit_algebraMap_end_of_le_basicOpen r le_rfl
  · exact congrArg (fun j => (j.app (.op (PrimeSpectrum.basicOpen r))).hom) he

theorem affineCoefficientHom_top_factor (N : (Spec R).Modules)
    (f : affineModulePresheafCoefficients P ⟶ (modulesSpecToSheaf.obj N).obj) :
    ι ≫ f =
      (Functor.const (Spec R).Opensᵒᵖ).map (ι.app (.op ⊤) ≫ f.app (.op ⊤)) ≫
        affineCoefficientTopRestriction (modulesSpecToSheaf.obj N).obj := by
  apply NatTrans.ext
  funext U
  have hi := ι.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op
  simp only [Functor.const_obj_map] at hi
  change ι.app U ≫ f.app U = (ι.app (.op ⊤) ≫ f.app (.op ⊤)) ≫ _
  have hi' : ι.app U = ι.app (.op ⊤) ≫
      (affineModulePresheafCoefficients P).map (homOfLE (le_top : U.unop ≤ ⊤)).op :=
    (Category.id_comp _).symm.trans hi
  exact (congrArg (fun j => j ≫ f.app U) hi').trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun j => ι.app (.op ⊤) ≫ j)
        (f.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)).trans
          (Category.assoc _ _ _).symm))

def affineLocalizedPresheafHomEquiv (N : (Spec R).Modules) :
    (P ⟶ N.val) ≃ (M ⟶ (modulesSpecToSheaf.obj N).obj.obj (.op ⊤)) where
  toFun f := ι.app (.op ⊤) ≫ (affineModulePresheafCoefficientsMap f).app (.op ⊤)
  invFun l := affineModulePresheafHom P N (affineLocalizedPresheafDesc P M ι hl N l)
  left_inv f := by
    apply (affineModulePresheafHomEquiv P N).injective
    apply affineLocalizedPresheafHom_ext P M ι hl N
    change ι ≫ affineLocalizedPresheafDesc P M ι hl N _ = _
    rw [affineLocalizedPresheafDesc_factor, affineCoefficientHom_top_factor]
    rfl
  right_inv l := by
    have h := congrArg (fun j => j.app (.op ⊤))
      (affineLocalizedPresheafDesc_factor P M ι hl N l)
    change ι.app (.op ⊤) ≫ (affineLocalizedPresheafDesc P M ι hl N l).app (.op ⊤) = l
    change ι.app (.op ⊤) ≫ (affineLocalizedPresheafDesc P M ι hl N l).app (.op ⊤) =
      l ≫ (modulesSpecToSheaf.obj N).obj.map (𝟙 (op (⊤ : (Spec R).Opens))) at h
    exact h.trans ((congrArg (fun j => l ≫ j)
      ((modulesSpecToSheaf.obj N).obj.map_id (op (⊤ : (Spec R).Opens)))).trans
        (Category.comp_id l))

end Ladic
