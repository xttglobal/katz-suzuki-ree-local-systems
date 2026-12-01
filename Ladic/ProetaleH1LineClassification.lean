/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleFrameTorsorRecovery
public import Ladic.ProetaleAssociatedLineMap
public import Ladic.ProetaleH1LineInjective

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- Every locally trivial rank-one structural module on the pro-etale
site is the associated line of an H1(Gm) class. -/
theorem proetaleH1AssociatedLine_exists_class
    (M : SheafOfModules.{u + 1} (frameCoefficientRing (largeProetaleStructureRing X)))
    (q : ModuleLineTrivializationData (largeProetaleStructureRing X) M) :
    ∃ x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1,
      Nonempty (proetaleH1AssociatedLine X x ≅ M) := by
  let R := largeProetaleStructureRing X
  let e := largeProetaleStructureUnitsIso X
  let T := moduleFrameTorsor R M q
  let P := T.restrictIso e.symm
  obtain ⟨x, ⟨h⟩, _⟩ := proetaleH1FiberTorsor_existsUnique_class X
    (largeProetaleMultiplicativeGroup X) P
  refine ⟨x, ⟨?_⟩⟩
  exact (proetaleAssociatedLineIsoOfHom X h).trans
    ((torsorAssociatedLineIsoOfHom R (T.restrictIsoSymmHom e)).trans
      (moduleFrameTorsorAssociatedLineIso R M q))

/-- Classification by a unique cohomology class. -/
theorem proetaleH1AssociatedLine_existsUnique_class
    (M : SheafOfModules.{u + 1} (frameCoefficientRing (largeProetaleStructureRing X)))
    (q : ModuleLineTrivializationData (largeProetaleStructureRing X) M) :
    ∃! x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1,
      Nonempty (proetaleH1AssociatedLine X x ≅ M) := by
  obtain ⟨x, ⟨ex⟩⟩ := proetaleH1AssociatedLine_exists_class X M q
  refine ⟨x, ⟨ex⟩, ?_⟩
  rintro y ⟨ey⟩
  exact proetaleH1AssociatedLine_class_eq_of_iso X y x (ey.trans ex.symm)

/-- Every locally trivial rank-one module lies in the image of H1 in
module-sheaf isomorphism classes. -/
theorem proetaleH1AssociatedLineIsoClass_range
    (M : SheafOfModules.{u + 1} (frameCoefficientRing (largeProetaleStructureRing X)))
    (q : ModuleLineTrivializationData (largeProetaleStructureRing X) M) :
    Quotient.mk (isIsomorphicSetoid _) M ∈ Set.range (proetaleH1AssociatedLineIsoClass X) := by
  obtain ⟨x, ⟨e⟩⟩ := proetaleH1AssociatedLine_exists_class X M q
  exact ⟨x, Quotient.sound ⟨e⟩⟩

end Ladic
