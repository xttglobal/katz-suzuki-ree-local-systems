/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorGeometricAlgebraization
public import Ladic.ProetaleOpenTorsorLine
public import Mathlib.Logic.Small.Basic

/-! Associated-line sections on affine objects are small in the geometric
universe. This follows from proved affine algebraization and the
restriction comparison, rather than a smallness assumption. -/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- On Spec R, the all-torsor algebraization theorem gives small sections on
every pro-étale object, as lifted geometric module sections. -/
theorem specGmTorsorAssociatedLine_sections_small (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
    (U : (Spec (.of R)).ProEt) :
    Small.{u} ((proetaleTorsorAssociatedLine (Spec (.of R)) P).val.obj (op U)) := by
  let A := affineGmTorsorGeometricAlgebraization R P
  let e := (SheafOfModules.evaluation
    (frameCoefficientRing (largeProetaleStructureRing (Spec (.of R)))) (op U)).mapIso
      A.associatedIso
  haveI : Small.{u} ((geometricProetaleModule R A.algebraicModule).val.obj (op U)) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1}
      ((SheafOfModules.evaluation U.left.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback U.hom).obj (tilde (ModuleCat.of R A.algebraicModule))))))
  exact small_map (β := (geometricProetaleModule R A.algebraicModule).val.obj (op U))
    e.toLinearEquiv.toEquiv

/-- The terminal object of an affine scheme is isomorphic in its
pro-étale site to the affine-spectrum object transported along isoSpec. -/
def affineSchemeProetaleSelfIso (X : Scheme.{u}) [IsAffine X] :
    ProEt.mk (𝟙 X) ≅ (proetaleCompose X.isoSpec.inv).obj
      (ProEt.mk (𝟙 (Spec Γ(X, ⊤)))) :=
  MorphismProperty.Over.isoMk X.isoSpec (by
    change X.isoSpec.hom ≫ (𝟙 _ ≫ X.isoSpec.inv) = 𝟙 X
    simp only [Category.id_comp, Iso.hom_inv_id])

/-- Affine-scheme global associated-line sections are u-small, even
though the pro-étale sheaf was initially formed in universe u+1. -/
theorem affineGmTorsorAssociatedLine_globalSections_small (X : Scheme.{u}) [IsAffine X]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    Small.{u} ((proetaleTorsorAssociatedLine X P).val.obj (op (ProEt.mk (𝟙 X)))) := by
  let j := X.isoSpec.inv
  let Q := proetaleTorsorRestriction j P
  let V : (Spec Γ(X, ⊤)).ProEt := ProEt.mk (𝟙 _)
  haveI : Small.{u} ((proetaleTorsorAssociatedLine (Spec Γ(X, ⊤)) Q).val.obj (op V)) :=
    specGmTorsorAssociatedLine_sections_small Γ(X, ⊤) Q V
  let e := (SheafOfModules.evaluation
    (frameCoefficientRing (largeProetaleStructureRing (Spec Γ(X, ⊤)))) (op V)).mapIso
      (proetaleTorsorLineRestrictionIso j P)
  haveI : Small.{u} ((proetaleTorsorAssociatedLine X P).val.obj
      (op ((proetaleCompose j).obj V))) :=
    small_map (β := (proetaleTorsorAssociatedLine (Spec Γ(X, ⊤)) Q).val.obj (op V))
      e.toLinearEquiv.toEquiv
  let k := (proetaleTorsorAssociatedLine X P).val.presheaf.mapIso
    (affineSchemeProetaleSelfIso X).symm.op
  exact small_map
    (β := (proetaleTorsorAssociatedLine X P).val.obj (op ((proetaleCompose j).obj V)))
    k.addCommGroupIsoToAddEquiv.toEquiv

/-- Smallness on an arbitrary affine object of an arbitrary scheme's
pro-étale site. This is the affine-local input for shrinking the Zariski
associated module sheaf without changing its sections. -/
theorem proetaleTorsorAssociatedLine_sections_small_of_affine
    (X : Scheme.{u}) (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (U : X.ProEt) [IsAffine U.left] :
    Small.{u} ((proetaleTorsorAssociatedLine X P).val.obj (op U)) := by
  let Q := proetaleTorsorRestriction U.hom P
  let V : U.left.ProEt := ProEt.mk (𝟙 U.left)
  haveI : Small.{u} ((proetaleTorsorAssociatedLine U.left Q).val.obj (op V)) :=
    affineGmTorsorAssociatedLine_globalSections_small U.left Q
  let e := (SheafOfModules.evaluation
    (frameCoefficientRing (largeProetaleStructureRing U.left)) (op V)).mapIso
      (proetaleTorsorLineRestrictionIso U.hom P)
  haveI : Small.{u} ((proetaleTorsorAssociatedLine X P).val.obj
      (op ((proetaleCompose U.hom).obj V))) :=
    small_map (β := (proetaleTorsorAssociatedLine U.left Q).val.obj (op V))
      e.toLinearEquiv.toEquiv
  let k : U ≅ (proetaleCompose U.hom).obj V :=
    MorphismProperty.Over.isoMk (Iso.refl U.left) (by
      change 𝟙 U.left ≫ (𝟙 U.left ≫ U.hom) = U.hom
      simp only [Category.id_comp])
  exact small_map
    (β := (proetaleTorsorAssociatedLine X P).val.obj (op ((proetaleCompose U.hom).obj V)))
    ((proetaleTorsorAssociatedLine X P).val.presheaf.mapIso k.symm.op).addCommGroupIsoToAddEquiv.toEquiv

end Ladic
