/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtOneInjectivePresentation
public import Ladic.ShortExactSheafFiberTorsor
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

/-!
The forward construction from first sheaf cohomology to a locally
nonempty torsor. It follows the injective-embedding proof of Stacks
03AG, Lemma 21.4.3.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
section Site
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

abbrev constantIntegerSheaf : Sheaf J Ab.{max u v} :=
  (constantSheaf J Ab.{max u v}).obj (AddCommGrpCat.of (ULift.{max u v} ℤ))

/-- The canonical section 1 of the constant integer sheaf. -/
def constantIntegerSheafOne (U : Cᵒᵖ) :
    (constantIntegerSheaf (J := J)).obj.obj U :=
  (toSheafify J ((Functor.const Cᵒᵖ).obj
    (AddCommGrpCat.of (ULift.{max u v} ℤ)))).app U (ULift.up (1 : ℤ))

theorem constantIntegerSheafOne_naturality {U V : Cᵒᵖ} (f : U ⟶ V) :
    (constantIntegerSheaf (J := J)).obj.map f (constantIntegerSheafOne U) =
      constantIntegerSheafOne V :=
  (ConcreteCategory.congr_hom
    ((toSheafify J ((Functor.const Cᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{max u v} ℤ)))).naturality f)
    (ULift.up (1 : ℤ))).symm

variable [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  (F : Sheaf J Ab.{max u v}) (x : Sheaf.H.{max u v, max u v} F 1)

/-- A morphism presenting the given cohomology class through an
injective embedding and its cokernel. -/
def sheafH1PresentationMap :
    constantIntegerSheaf (J := J) ⟶ cokernel (Injective.ι F) :=
  extOneInjectiveCokernelLift (constantIntegerSheaf (J := J)) F x

/-- The chosen presentation has precisely the input class as boundary. -/
theorem sheafH1PresentationMap_boundary :
    (Ext.mk₀ (sheafH1PresentationMap F x)).comp
      (injectiveCokernelSequence_shortExact F).extClass (by rfl : 0 + 1 = 1) = x :=
  extOneInjectiveCokernelLift_boundary (constantIntegerSheaf (J := J)) F x

/-- Evaluate the presenting morphism at 1, giving compatible sections of
the quotient sheaf on every object of the site. -/
def sheafH1CokernelSection (U : Cᵒᵖ) : (cokernel (Injective.ι F)).obj.obj U :=
  (sheafH1PresentationMap F x).hom.app U (constantIntegerSheafOne U)

theorem sheafH1CokernelSection_naturality {U V : Cᵒᵖ} (f : U ⟶ V) :
    (cokernel (Injective.ι F)).obj.map f (sheafH1CokernelSection F x U) =
      sheafH1CokernelSection F x V := by
  calc
    _ = (sheafH1PresentationMap F x).hom.app V
        ((constantIntegerSheaf (J := J)).obj.map f (constantIntegerSheafOne U)) :=
      (ConcreteCategory.congr_hom ((sheafH1PresentationMap F x).hom.naturality f)
        (constantIntegerSheafOne U)).symm
    _ = _ := congrArg ((sheafH1PresentationMap F x).hom.app V)
      (constantIntegerSheafOne_naturality (J := J) f)

/-- The fiber of I→I/F over the image of 1 under a presentation of x.
Its locally nonempty, free and transitive F-action is proved by the
short-exact fiber construction. -/
def sheafH1FiberTorsor : AbelianSheafTorsor F :=
  shortExactSheafFiberTorsor (injectiveCokernelSequence F)
    (injectiveCokernelSequence_shortExact F)
    (sheafH1CokernelSection F x) (sheafH1CokernelSection_naturality F x)

end Site

/-- On the pro-etale site the required injectives and Ext groups already
exist. Thus every H1 class gives a torsor without an additional
existence or classification hypothesis. -/
def proetaleH1FiberTorsor (X : Scheme.{u})
    (F : Sheaf (ProEt.topology X) Ab.{u + 1})
    (x : Sheaf.H.{u + 1, u + 1} F 1) : AbelianSheafTorsor F :=
  sheafH1FiberTorsor F x

end Ladic
