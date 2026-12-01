/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleLineFrameIsoMap
public import Ladic.ProetaleTorsorAssociatedLine
public import Ladic.SheafH1TorsorUniqueClass
public import Mathlib.CategoryTheory.Skeletal

@[expose] public noncomputable section

universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- The structural line associated to a class in the Ext-defined H1 of
the large geometric multiplicative-group sheaf. -/
def proetaleH1AssociatedLine
    (x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1) :=
  proetaleTorsorAssociatedLine X (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x)

/-- Module-line isomorphisms induce equivariant maps between the original
geometric torsors, using the proved frame recovery. -/
def proetaleTorsorHomOfAssociatedLineIso
    (P Q : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (e : proetaleTorsorAssociatedLine X P ≅ proetaleTorsorAssociatedLine X Q) :
    AbelianSheafTorsor.Hom P Q := by
  let h : AbelianSheafTorsor.Hom (proetaleTorsorAssociatedFrameTorsor X P)
      (proetaleTorsorAssociatedFrameTorsor X Q) :=
    { hom := moduleLineFrameIsoMap (largeProetaleStructureRing X) e
      equivariant := fun {U} a p => moduleLineFrameIsoMap_equivariant
        (largeProetaleStructureRing X) e U
        ((((largeProetaleStructureUnitsIso X).inv.hom.app U a :
          Additive (((largeProetaleStructureRing X).obj.obj U)ˣ))).toMul) p }
  exact ((proetaleTorsorAssociatedLineFrameHom X P).comp h).comp
    (proetaleTorsorAssociatedLineFrameHom X Q).inv

/-- Isomorphic associated structural module lines determine the same H1(Gm)
class. -/
theorem proetaleH1AssociatedLine_class_eq_of_iso
    (x y : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1)
    (e : proetaleH1AssociatedLine X x ≅ proetaleH1AssociatedLine X y) : x = y :=
  proetaleH1FiberTorsor_class_eq_of_hom X (largeProetaleMultiplicativeGroup X) x y
    (proetaleTorsorHomOfAssociatedLineIso X _ _ e)

theorem proetaleH1AssociatedLine_isomorphic_iff
    (x y : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1) :
    Nonempty (proetaleH1AssociatedLine X x ≅ proetaleH1AssociatedLine X y) ↔ x = y := by
  constructor
  · rintro ⟨e⟩
    exact proetaleH1AssociatedLine_class_eq_of_iso X x y e
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The map to structural module-sheaf isomorphism classes. -/
def proetaleH1AssociatedLineIsoClass
    (x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1) :
    Quotient (isIsomorphicSetoid
      (SheafOfModules.{u + 1} (frameCoefficientRing (largeProetaleStructureRing X)))) :=
  Quotient.mk _ (proetaleH1AssociatedLine X x)

/-- Injectivity into module-sheaf isomorphism classes, with no
replacement definition of H1 or Picard and no descent assumption. -/
theorem proetaleH1AssociatedLineIsoClass_injective :
    Function.Injective (proetaleH1AssociatedLineIsoClass X) := by
  intro x y h
  obtain ⟨e⟩ := Quotient.exact h
  exact proetaleH1AssociatedLine_class_eq_of_iso X x y e

end Ladic
