/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleNativeModulePullback
public import Ladic.ModuleLiftCoefficientOver
public import Ladic.NativeRankOneTrivializations

/-! Local singleton bases become structural-unit bases for the lifted
Zariski source of pro-etale inverse image. Both the universe lift and the
coefficient conversion are proved on the slice modules. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable (X : Scheme.{u})

/-- The lifted coefficient-conversion functor on a slice. -/
def proetaleNativeSliceSource (U : X.Opens) :
    SheafOfModules.{u} (X.ringCatSheaf.over U) ⥤
      SheafOfModules.{u+1} ((frameCoefficientRing (proetaleZariskiStructureRing X)).over U) :=
  moduleSheafULiftFunctor.{u,u,u+1} (X.ringCatSheaf.over U) ⋙
    moduleSheafCoefficientRestriction
      (moduleCoefficientMapOver (proetaleZariskiLiftedCoefficientMap X) U)

/-- The source module commutes with passing to the Zariski slice. -/
def proetaleNativeSourceOverIso (M : X.Modules) (U : X.Opens) :
    (((proetaleZariskiCoefficientEquivalence X).functor.obj
      (moduleSheafULift.{u,u,u+1} M)).over U) ≅
        (proetaleNativeSliceSource X U).obj (M.over U) :=
  moduleCoefficientRestrictionOverIso (proetaleZariskiLiftedCoefficientMap X)
    (moduleSheafULift.{u,u,u+1} M) U ≪≫
      (moduleSheafCoefficientRestriction
        (moduleCoefficientMapOver (proetaleZariskiLiftedCoefficientMap X) U)).mapIso
          (moduleSheafULiftOverIso.{u,u,u+1} M U)

/-- The lifted unit identifies with the large structural unit on the
slice, through the canonical open-section ring isomorphism. -/
def proetaleNativeSliceSourceUnitIso (U : X.Opens) :
    (proetaleNativeSliceSource X U).obj (SheafOfModules.unit (X.ringCatSheaf.over U)) ≅
      SheafOfModules.unit ((frameCoefficientRing (proetaleZariskiStructureRing X)).over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V =>
      LinearEquiv.toModuleIso
        (X₁ := ((proetaleNativeSliceSource X U).obj
          (SheafOfModules.unit (X.ringCatSheaf.over U))).val.obj V)
        (X₂ := (SheafOfModules.unit
          ((frameCoefficientRing (proetaleZariskiStructureRing X)).over U)).val.obj V)
        { toFun := fun a => ULift.up
            ((Scheme.Opens.topIso (X := X) V.unop.left).inv a.down)
          invFun := fun a => ULift.up
            ((Scheme.Opens.topIso (X := X) V.unop.left).hom a.down)
          left_inv := fun a => by
            apply ULift.ext
            exact ConcreteCategory.congr_hom
              (Scheme.Opens.topIso (X := X) V.unop.left).inv_hom_id a.down
          right_inv := fun a => by
            apply ULift.ext
            exact ConcreteCategory.congr_hom
              (Scheme.Opens.topIso (X := X) V.unop.left).hom_inv_id a.down
          map_add' := fun a b => by
            apply ULift.ext
            exact (Scheme.Opens.topIso (X := X) V.unop.left).inv.hom.map_add a.down b.down
          map_smul' := fun r a => by
            apply ULift.ext
            let e := Scheme.Opens.topIso (X := X) V.unop.left
            let r₀ : Γ(Scheme.Opens.toScheme (X := X) V.unop.left, ⊤) := r.down
            let a₀ : Γ(X, V.unop.left) := a.down
            change e.inv (e.hom r₀ * a₀) = r₀ * e.inv a₀
            exact (e.inv.hom.map_mul (e.hom r₀) a₀).trans
              (congrArg (fun z : Γ(Scheme.Opens.toScheme (X := X) V.unop.left, ⊤) =>
                z * e.inv a₀) (ConcreteCategory.congr_hom e.hom_inv_id r₀)) })
      (by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact (geometricOpenRingIso_inv_ulift_naturality f.unop.left.le a.down).symm))

/-- Any slice trivialization induces the local structural-unit
comparison required by module inverse image. -/
def proetaleNativeLocalSourceIso (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    (((proetaleZariskiCoefficientEquivalence X).functor.obj
      (moduleSheafULift.{u,u,u+1} M)).over U) ≅
        SheafOfModules.unit ((frameCoefficientRing (proetaleZariskiStructureRing X)).over U) :=
  proetaleNativeSourceOverIso X M U ≪≫
    (proetaleNativeSliceSource X U).mapIso e ≪≫ proetaleNativeSliceSourceUnitIso X U

/-- The original singleton local-generator data supplies the local source
line isomorphisms without a comparison or local-triviality assumption. -/
def proetaleNativeLineSourceIso (M : X.Modules) (q : M.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) (hI : ∀ i, (q.generators i).I = PUnit.{u+1}) (i : q.I) :
    (((proetaleZariskiCoefficientEquivalence X).functor.obj
      (moduleSheafULift.{u,u,u+1} M)).over (q.X i)) ≅
        SheafOfModules.unit
          ((frameCoefficientRing (proetaleZariskiStructureRing X)).over (q.X i)) := by
  letI := hq
  exact proetaleNativeLocalSourceIso X M (q.X i)
    ((nativeRankOneModuleTrivializations X M q hI).trivialization i).symm

end Ladic
