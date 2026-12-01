/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeZariskiUnitH1PullbackPresentation
public import Ladic.NativeZariskiUnitCohomologyPullback
public import Ladic.SheafH1TorsorUniqueClass

/-! A concrete semilinear map of the fibers representing the cross-site
H1 pullback. This uses the mapped extension and the adjunction unit, not
a Picard-defined pullback of cohomology classes. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) Ab.{u}) :=
  IsGrothendieckAbelian.hasExt _

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def nativeZariskiUnitPullbackInjectiveMap :
    Injective.under ((ringUnitsSheaf Y.sheaf)) ⟶
      ((Opens.map f.base).sheafPushforwardContinuous Ab.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (Injective.under ((ringUnitsSheaf X.sheaf))) :=
  (nativeZariskiAbInverseImageAdjunction f).homEquiv _ _ (nativeZariskiUnitPullbackExtensionMap f).τ₂

def nativeZariskiUnitPullbackCokernelMap :
    cokernel (Injective.ι ((ringUnitsSheaf Y.sheaf))) ⟶
      ((Opens.map f.base).sheafPushforwardContinuous Ab.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (cokernel (Injective.ι ((ringUnitsSheaf X.sheaf)))) :=
  (nativeZariskiAbInverseImageAdjunction f).homEquiv _ _ (nativeZariskiUnitPullbackExtensionMap f).τ₃

theorem nativeZariskiUnitPullbackInjectiveMap_comm :
    Injective.ι ((ringUnitsSheaf Y.sheaf)) ≫ nativeZariskiUnitPullbackInjectiveMap f =
      nativeZariskiUnitBaseChange f ≫
        ((Opens.map f.base).sheafPushforwardContinuous Ab.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
          (Injective.ι ((ringUnitsSheaf X.sheaf))) := by
  have h := (nativeZariskiAbInverseImageAdjunction f).homEquiv_naturality_left_square
    (Injective.ι ((ringUnitsSheaf Y.sheaf)))
    (nativeZariskiUnitPullbackExtensionMap f).τ₂ (nativeZariskiUnitInverseImageMap f)
    (Injective.ι ((ringUnitsSheaf X.sheaf)))
    (nativeZariskiUnitPullbackExtensionMap f).comm₁₂.symm
  exact h.trans (congrArg (fun k => k ≫
    ((Opens.map f.base).sheafPushforwardContinuous Ab.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
      (Injective.ι ((ringUnitsSheaf X.sheaf))))
    (nativeZariskiUnitInverseImageMap_transpose f))

theorem nativeZariskiUnitPullbackCokernelMap_comm :
    cokernel.π (Injective.ι ((ringUnitsSheaf Y.sheaf))) ≫
        nativeZariskiUnitPullbackCokernelMap f =
      nativeZariskiUnitPullbackInjectiveMap f ≫
        ((Opens.map f.base).sheafPushforwardContinuous Ab.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
          (cokernel.π (Injective.ι ((ringUnitsSheaf X.sheaf)))) :=
  (nativeZariskiAbInverseImageAdjunction f).homEquiv_naturality_left_square
    (cokernel.π (Injective.ι ((ringUnitsSheaf Y.sheaf))))
    (nativeZariskiUnitPullbackExtensionMap f).τ₃ (nativeZariskiUnitPullbackExtensionMap f).τ₂
    (cokernel.π (Injective.ι ((ringUnitsSheaf X.sheaf))))
    (nativeZariskiUnitPullbackExtensionMap f).comm₂₃.symm

variable (x : Sheaf.H.{u,u} ((ringUnitsSheaf Y.sheaf)) 1)

def nativeZariskiUnitH1PullbackSection (U : X.Opensᵒᵖ) :
    (cokernel (Injective.ι ((ringUnitsSheaf X.sheaf)))).obj.obj U :=
  (nativeZariskiUnitH1PullbackPresentationMap f x).hom.app U (constantIntegerSheafOne U)

theorem nativeZariskiUnitH1PullbackSection_naturality {U V : X.Opensᵒᵖ} (a : U ⟶ V) :
    (cokernel (Injective.ι ((ringUnitsSheaf X.sheaf)))).obj.map a
        (nativeZariskiUnitH1PullbackSection f x U) = nativeZariskiUnitH1PullbackSection f x V :=
  (ConcreteCategory.congr_hom ((nativeZariskiUnitH1PullbackPresentationMap f x).hom.naturality a)
    (constantIntegerSheafOne U)).symm.trans
      (congrArg ((nativeZariskiUnitH1PullbackPresentationMap f x).hom.app V)
        (constantIntegerSheafOne_naturality a))

theorem nativeZariskiUnitPullbackCokernelMap_section (U : Y.Opens) :
    (nativeZariskiUnitPullbackCokernelMap f).hom.app (op U)
        (sheafH1CokernelSection ((ringUnitsSheaf Y.sheaf)) x (op U)) =
      nativeZariskiUnitH1PullbackSection f x (op ((Opens.map f.base).obj U)) := by
  let V := op ((Opens.map f.base).obj U)
  let d := (nativeZariskiUnitPullbackExtensionMap f).τ₃
  let q := sheafH1PresentationMap ((ringUnitsSheaf Y.sheaf)) x
  have h := congrArg (fun k => k.hom.app (op U) (constantIntegerSheafOne (op U)))
    ((nativeZariskiAbInverseImageAdjunction f).unit.naturality q)
  change d.hom.app V
      (((nativeZariskiAbInverseImageAdjunction f).unit.app _).hom.app (op U)
        (q.hom.app (op U) (constantIntegerSheafOne (op U)))) =
    d.hom.app V (((nativeZariskiAbInverseImage f).map q).hom.app V
      ((nativeZariskiAbInverseImageIntegerIso f).inv.hom.app V (constantIntegerSheafOne V)))
  exact (congrArg (d.hom.app V) h).trans
    (congrArg (fun z => d.hom.app V (((nativeZariskiAbInverseImage f).map q).hom.app V z))
      (nativeZariskiAbInverseImageInteger_inv_one f U))

/-- The target fiber of the pulled-back presenting section. -/
def nativeZariskiUnitH1PullbackPresentedTorsor :
    AbelianSheafTorsor ((ringUnitsSheaf X.sheaf)) :=
  shortExactSheafFiberTorsor
    (injectiveCokernelSequence ((ringUnitsSheaf X.sheaf)))
    (injectiveCokernelSequence_shortExact ((ringUnitsSheaf X.sheaf)))
    (nativeZariskiUnitH1PullbackSection f x) (nativeZariskiUnitH1PullbackSection_naturality f x)

/-- Translation identifies the mapped presentation with the fixed fiber
representing the cohomological pullback class. -/
def nativeZariskiUnitH1PullbackPresentedHom :
    AbelianSheafTorsor.Hom (nativeZariskiUnitH1PullbackPresentedTorsor f x)
      (sheafH1FiberTorsor (ringUnitsSheaf X.sheaf)
        (nativeZariskiUnitCohomologyPullback f 1 x)) :=
  Classical.choice (shortExactSheafFiberHom_of_boundary_eq
    (injectiveCokernelSequence ((ringUnitsSheaf X.sheaf)))
    (injectiveCokernelSequence_shortExact ((ringUnitsSheaf X.sheaf)))
    (nativeZariskiUnitH1PullbackPresentationMap f x)
    (sheafH1PresentationMap ((ringUnitsSheaf X.sheaf))
      (nativeZariskiUnitCohomologyPullback f 1 x))
    (nativeZariskiUnitH1PullbackSection f x)
    (sheafH1CokernelSection ((ringUnitsSheaf X.sheaf))
      (nativeZariskiUnitCohomologyPullback f 1 x))
    (nativeZariskiUnitH1PullbackSection_naturality f x)
    (sheafH1CokernelSection_naturality ((ringUnitsSheaf X.sheaf))
      (nativeZariskiUnitCohomologyPullback f 1 x))
    (fun _ => rfl) (fun _ => rfl)
    ((nativeZariskiUnitH1PullbackPresentationMap_boundary f x).trans
      (sheafH1PresentationMap_boundary ((ringUnitsSheaf X.sheaf))
        (nativeZariskiUnitCohomologyPullback f 1 x)).symm))

/-- The map of source fibers into target fibers over base-changed site
objects. It is induced by the transposed injective-sheaf map. -/
def nativeZariskiUnitH1PullbackFiberMap :
    (sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).carrier ⟶
      ((Opens.map f.base).sheafPushforwardContinuous (Type u)
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (nativeZariskiUnitH1PullbackPresentedTorsor f x).carrier :=
  ObjectProperty.homMk {
    app U := ↾fun p => by
      change {a : (Injective.under ((ringUnitsSheaf Y.sheaf))).obj.obj U //
        (cokernel.π (Injective.ι ((ringUnitsSheaf Y.sheaf)))).hom.app U a =
          sheafH1CokernelSection ((ringUnitsSheaf Y.sheaf)) x U} at p
      refine ⟨(nativeZariskiUnitPullbackInjectiveMap f).hom.app U p.val, ?_⟩
      have h := congrArg (fun k => k.hom.app U p.val) (nativeZariskiUnitPullbackCokernelMap_comm f)
      exact h.symm.trans ((congrArg ((nativeZariskiUnitPullbackCokernelMap f).hom.app U) p.property).trans
        (nativeZariskiUnitPullbackCokernelMap_section f x U.unop))
    naturality {U V} a := by
      ext p
      apply Subtype.ext
      exact ConcreteCategory.congr_hom ((nativeZariskiUnitPullbackInjectiveMap f).hom.naturality a) p.val }

/-- This fiber map is equivariant for the pullback of regular units
along the fiber-product projection. -/
theorem nativeZariskiUnitH1PullbackFiberMap_equivariant (U : Y.Opensᵒᵖ)
    (a : ((ringUnitsSheaf Y.sheaf)).obj.obj U)
    (p : (sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).carrier.obj.obj U) :
    (nativeZariskiUnitH1PullbackFiberMap f x).hom.app U
        ((sheafH1FiberTorsor (ringUnitsSheaf Y.sheaf) x).act a p) =
      (nativeZariskiUnitH1PullbackPresentedTorsor f x).act
        ((nativeZariskiUnitBaseChange f).hom.app U a)
        ((nativeZariskiUnitH1PullbackFiberMap f x).hom.app U p) := by
  apply Subtype.ext
  have h := congrArg (fun k => k.hom.app U a) (nativeZariskiUnitPullbackInjectiveMap_comm f)
  exact (((nativeZariskiUnitPullbackInjectiveMap f).hom.app U).hom.map_add _ _).trans
    (congrArg (fun z => z + (nativeZariskiUnitPullbackInjectiveMap f).hom.app U p.val) h)

end Ladic
