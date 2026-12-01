/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmH1PullbackPresentation
public import Ladic.ProetaleCohomologyPullbackIntegerSections
public import Ladic.SheafH1TorsorUniqueClass

/-! A concrete semilinear map of the fibers representing the cross-site
H1 pullback. This uses the mapped extension and the adjunction unit, not
a Picard-defined pullback of cohomology classes. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def proetaleGmPullbackInjectiveMap :
    Injective.under (largeProetaleMultiplicativeGroup Y) ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj
        (Injective.under (largeProetaleMultiplicativeGroup X)) :=
  (proetaleAbInverseImageAdjunction f).homEquiv _ _ (proetaleGmPullbackExtensionMap f).τ₂

def proetaleGmPullbackCokernelMap :
    cokernel (Injective.ι (largeProetaleMultiplicativeGroup Y)) ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj
        (cokernel (Injective.ι (largeProetaleMultiplicativeGroup X))) :=
  (proetaleAbInverseImageAdjunction f).homEquiv _ _ (proetaleGmPullbackExtensionMap f).τ₃

theorem proetaleGmPullbackInjectiveMap_comm :
    Injective.ι (largeProetaleMultiplicativeGroup Y) ≫ proetaleGmPullbackInjectiveMap f =
      proetaleGmBaseChange f ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
          (Injective.ι (largeProetaleMultiplicativeGroup X)) := by
  have h := (proetaleAbInverseImageAdjunction f).homEquiv_naturality_left_square
    (Injective.ι (largeProetaleMultiplicativeGroup Y))
    (proetaleGmPullbackExtensionMap f).τ₂ (proetaleGmInverseImageMap f)
    (Injective.ι (largeProetaleMultiplicativeGroup X))
    (proetaleGmPullbackExtensionMap f).comm₁₂.symm
  exact h.trans (congrArg (fun k => k ≫
    ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
      (ProEt.topology Y) (ProEt.topology X)).map
      (Injective.ι (largeProetaleMultiplicativeGroup X)))
    (proetaleGmInverseImageMap_transpose f))

theorem proetaleGmPullbackCokernelMap_comm :
    cokernel.π (Injective.ι (largeProetaleMultiplicativeGroup Y)) ≫
        proetaleGmPullbackCokernelMap f =
      proetaleGmPullbackInjectiveMap f ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
          (cokernel.π (Injective.ι (largeProetaleMultiplicativeGroup X))) :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_left_square
    (cokernel.π (Injective.ι (largeProetaleMultiplicativeGroup Y)))
    (proetaleGmPullbackExtensionMap f).τ₃ (proetaleGmPullbackExtensionMap f).τ₂
    (cokernel.π (Injective.ι (largeProetaleMultiplicativeGroup X)))
    (proetaleGmPullbackExtensionMap f).comm₂₃.symm

variable (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1)

def proetaleGmH1PullbackSection (U : X.ProEtᵒᵖ) :
    (cokernel (Injective.ι (largeProetaleMultiplicativeGroup X))).obj.obj U :=
  (proetaleGmH1PullbackPresentationMap f x).hom.app U (constantIntegerSheafOne U)

theorem proetaleGmH1PullbackSection_naturality {U V : X.ProEtᵒᵖ} (a : U ⟶ V) :
    (cokernel (Injective.ι (largeProetaleMultiplicativeGroup X))).obj.map a
        (proetaleGmH1PullbackSection f x U) = proetaleGmH1PullbackSection f x V :=
  (ConcreteCategory.congr_hom ((proetaleGmH1PullbackPresentationMap f x).hom.naturality a)
    (constantIntegerSheafOne U)).symm.trans
      (congrArg ((proetaleGmH1PullbackPresentationMap f x).hom.app V)
        (constantIntegerSheafOne_naturality a))

theorem proetaleGmPullbackCokernelMap_section (U : Y.ProEt) :
    (proetaleGmPullbackCokernelMap f).hom.app (op U)
        (sheafH1CokernelSection (largeProetaleMultiplicativeGroup Y) x (op U)) =
      proetaleGmH1PullbackSection f x (op ((proetaleBaseChange f).obj U)) := by
  let V := op ((proetaleBaseChange f).obj U)
  let d := (proetaleGmPullbackExtensionMap f).τ₃
  let q := sheafH1PresentationMap (largeProetaleMultiplicativeGroup Y) x
  have h := congrArg (fun k => k.hom.app (op U) (constantIntegerSheafOne (op U)))
    ((proetaleAbInverseImageAdjunction f).unit.naturality q)
  change d.hom.app V
      (((proetaleAbInverseImageAdjunction f).unit.app _).hom.app (op U)
        (q.hom.app (op U) (constantIntegerSheafOne (op U)))) =
    d.hom.app V (((proetaleAbInverseImage f).map q).hom.app V
      ((proetaleAbInverseImageIntegerIso f).inv.hom.app V (constantIntegerSheafOne V)))
  exact (congrArg (d.hom.app V) h).trans
    (congrArg (fun z => d.hom.app V (((proetaleAbInverseImage f).map q).hom.app V z))
      (proetaleAbInverseImageInteger_inv_one f U))

/-- The target fiber of the pulled-back presenting section. -/
def proetaleGmH1PullbackPresentedTorsor :
    AbelianSheafTorsor (largeProetaleMultiplicativeGroup X) :=
  shortExactSheafFiberTorsor
    (injectiveCokernelSequence (largeProetaleMultiplicativeGroup X))
    (injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup X))
    (proetaleGmH1PullbackSection f x) (proetaleGmH1PullbackSection_naturality f x)

/-- Translation identifies the mapped presentation with the fixed fiber
representing the cohomological pullback class. -/
def proetaleGmH1PullbackPresentedHom :
    AbelianSheafTorsor.Hom (proetaleGmH1PullbackPresentedTorsor f x)
      (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X)
        (proetaleGmCohomologyPullback f 1 x)) :=
  Classical.choice (shortExactSheafFiberHom_of_boundary_eq
    (injectiveCokernelSequence (largeProetaleMultiplicativeGroup X))
    (injectiveCokernelSequence_shortExact (largeProetaleMultiplicativeGroup X))
    (proetaleGmH1PullbackPresentationMap f x)
    (sheafH1PresentationMap (largeProetaleMultiplicativeGroup X)
      (proetaleGmCohomologyPullback f 1 x))
    (proetaleGmH1PullbackSection f x)
    (sheafH1CokernelSection (largeProetaleMultiplicativeGroup X)
      (proetaleGmCohomologyPullback f 1 x))
    (proetaleGmH1PullbackSection_naturality f x)
    (sheafH1CokernelSection_naturality (largeProetaleMultiplicativeGroup X)
      (proetaleGmCohomologyPullback f 1 x))
    (fun _ => rfl) (fun _ => rfl)
    ((proetaleGmH1PullbackPresentationMap_boundary f x).trans
      (sheafH1PresentationMap_boundary (largeProetaleMultiplicativeGroup X)
        (proetaleGmCohomologyPullback f 1 x)).symm))

/-- The map of source fibers into target fibers over base-changed site
objects. It is induced by the transposed injective-sheaf map. -/
def proetaleGmH1PullbackFiberMap :
    (proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).carrier ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous (Type (u+1))
        (ProEt.topology Y) (ProEt.topology X)).obj
        (proetaleGmH1PullbackPresentedTorsor f x).carrier :=
  ObjectProperty.homMk {
    app U := ↾fun p => by
      change {a : (Injective.under (largeProetaleMultiplicativeGroup Y)).obj.obj U //
        (cokernel.π (Injective.ι (largeProetaleMultiplicativeGroup Y))).hom.app U a =
          sheafH1CokernelSection (largeProetaleMultiplicativeGroup Y) x U} at p
      refine ⟨(proetaleGmPullbackInjectiveMap f).hom.app U p.val, ?_⟩
      have h := congrArg (fun k => k.hom.app U p.val) (proetaleGmPullbackCokernelMap_comm f)
      exact h.symm.trans ((congrArg ((proetaleGmPullbackCokernelMap f).hom.app U) p.property).trans
        (proetaleGmPullbackCokernelMap_section f x U.unop))
    naturality {U V} a := by
      ext p
      apply Subtype.ext
      exact ConcreteCategory.congr_hom ((proetaleGmPullbackInjectiveMap f).hom.naturality a) p.val }

/-- This fiber map is equivariant for the pullback of regular units
along the fiber-product projection. -/
theorem proetaleGmH1PullbackFiberMap_equivariant (U : Y.ProEtᵒᵖ)
    (a : (largeProetaleMultiplicativeGroup Y).obj.obj U)
    (p : (proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).carrier.obj.obj U) :
    (proetaleGmH1PullbackFiberMap f x).hom.app U
        ((proetaleH1FiberTorsor Y (largeProetaleMultiplicativeGroup Y) x).act a p) =
      (proetaleGmH1PullbackPresentedTorsor f x).act
        ((proetaleGmBaseChange f).hom.app U a)
        ((proetaleGmH1PullbackFiberMap f x).hom.app U p) := by
  apply Subtype.ext
  have h := congrArg (fun k => k.hom.app U a) (proetaleGmPullbackInjectiveMap_comm f)
  exact (((proetaleGmPullbackInjectiveMap f).hom.app U).hom.map_add _ _).trans
    (congrArg (fun z => z + (proetaleGmPullbackInjectiveMap f).hom.app U p.val) h)

end Ladic
