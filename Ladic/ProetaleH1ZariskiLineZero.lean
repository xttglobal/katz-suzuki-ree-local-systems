/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleH1ZariskiLineInjective
public import Ladic.ProetaleH1LineUnit
public import Ladic.ModuleSheafULiftIsoDown

/-! The zero class in the H1(Gm) corresponds to the structural sheaf, through
the canonical comparison of open regular functions. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- The restriction of the pro-etale structural unit is the universe lift
of the scheme's structural unit, including its scalar action. -/
def proetaleZariskiNativeUnitIso :
    moduleSheafULift.{u,u,u+1} (SheafOfModules.unit X.ringCatSheaf) ≅
      (proetaleZariskiNativeModuleRestriction X).obj
        (SheafOfModules.unit (frameCoefficientRing (largeProetaleStructureRing X))) :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
    (PresheafOfModules.isoMk (fun U =>
      LinearEquiv.toModuleIso
        (X₁ := (moduleSheafULift.{u,u,u+1}
          (SheafOfModules.unit X.ringCatSheaf)).val.obj U)
        (X₂ := ((proetaleZariskiNativeModuleRestriction X).obj
          (SheafOfModules.unit (frameCoefficientRing (largeProetaleStructureRing X)))).val.obj U)
        { toFun := fun a => ULift.up
            ((Scheme.Opens.topIso (X := X) U.unop).inv a.down)
          invFun := fun a => ULift.up
            ((Scheme.Opens.topIso (X := X) U.unop).hom a.down)
          left_inv := fun a => by
            apply ULift.ext
            exact ConcreteCategory.congr_hom
              (Scheme.Opens.topIso (X := X) U.unop).inv_hom_id a.down
          right_inv := fun a => by
            apply ULift.ext
            exact ConcreteCategory.congr_hom
              (Scheme.Opens.topIso (X := X) U.unop).hom_inv_id a.down
          map_add' := fun a b => by
            apply ULift.ext
            exact (Scheme.Opens.topIso (X := X) U.unop).inv.hom.map_add a.down b.down
          map_smul' := fun r a => by
            apply ULift.ext
            exact (Scheme.Opens.topIso (X := X) U.unop).inv.hom.map_mul r a.down })
      (by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact (geometricOpenRingIso_inv_ulift_naturality f.unop.le a.down).symm))

/-- The line of zero is the structural sheaf. -/
def proetaleH1ZariskiLineZeroIso :
    proetaleH1ZariskiLine X 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  moduleSheafULiftIsoDown.{u,u,u+1}
    (gmTorsorZariskiLiftIso X
      (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) 0) ≪≫
      (proetaleZariskiNativeModuleRestriction X).mapIso
        (Classical.choice (proetaleH1AssociatedLineZero_nonempty X)) ≪≫
      (proetaleZariskiNativeUnitIso X).symm)

/-- Geometric triviality detects exactly the zero cohomology class. -/
theorem proetaleH1ZariskiLine_trivial_iff
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    Nonempty (proetaleH1ZariskiLine X x ≅ SheafOfModules.unit X.ringCatSheaf) ↔ x = 0 := by
  constructor
  · rintro ⟨e⟩
    exact proetaleH1ZariskiLine_class_eq_of_iso X x 0
      (e ≪≫ (proetaleH1ZariskiLineZeroIso X).symm)
  · rintro rfl
    exact ⟨proetaleH1ZariskiLineZeroIso X⟩

end Ladic
