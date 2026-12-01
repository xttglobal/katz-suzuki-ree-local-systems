/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AnalyticStrictAffinoidSite
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB

/-! The sheaf morphism extending a chart coefficient into the coefficient
on the original algebraic open. Both live on the same strict analytic
test site of the proper ambient scheme. It is induced by the original
ring homomorphism and the j! adjunction. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.Affinoid Katz.GaussChartSpecialization Polynomial Opposite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 25000

def linearize (Λ : Type 1) [AddCommGroup Λ] : Type ⥤ Ab.{1} where
  obj S := AddCommGrpCat.of (S →₀ Λ)
  map f := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom f)
  map_id X := by
    apply AddCommGrpCat.hom_ext
    exact Finsupp.mapDomain.addMonoidHom_id
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    exact Finsupp.mapDomain.addMonoidHom_comp g f

variable {L : Type} [Field L] (v : Valuation L NNReal) {P : Scheme.{0}} (p : P ⟶ Spec (.of L))
local notation "S" => (StrictTests v p)ᵒᵖ
local notation "J" => strictTopology v p
local instance : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} S := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

private def testRings : StrictTests v p ⥤ CommRingCat where
  obj M := .of M.obj.1.ring
  map f := CommRingCat.ofHom f.hom.val.map
  map_id _ := rfl
  map_comp _ _ := rfl

def testScheme : S ⥤ Over P :=
  ((testRings v p).op ⋙ Scheme.Spec).toOver P (fun M => M.unop.obj.2.point) (by
    intro M N f
    exact congrArg Test.point f.unop.hom.property)

def algebraicOpenPoints {X : Scheme.{0}} (j : X ⟶ P) : Sᵒᵖ ⥤ Type :=
  (testScheme v p).op ⋙ yoneda.obj (Over.mk j)

def affineSupport {X : Scheme.{0}} (j : X ⟶ P) (Λ : Type) [AddCommGroup Λ] : Sheaf J Ab.{1} :=
  (presheafToSheaf J Ab.{1}).obj (algebraicOpenPoints v p j ⋙ linearize (ULift.{1} Λ))

/-- Sections on a subterminal open determine the map out of its
extension by zero, via the two adjunctions. -/
def fromOpenSections {C : Type 1} [Category.{0} C] (J' : GrothendieckTopology C)
    (U : C) (hu : IsSubterminal U) (Λ : Ab.{1}) (F : Sheaf J' Ab.{1})
    (s : Λ ⟶ F.obj.obj (op U)) :
    (openExtensionSheafFunctor.{1,0,1} U hu J').obj ((constantSheaf (J'.over U) Ab.{1}).obj Λ) ⟶ F :=
  ((openExtensionSheafAdjunction.{1,0,1} U hu J').homEquiv _ _).symm
    (((constantSheafAdj (J'.over U) Ab.{1} (Over.mkIdTerminal (X := U))).homEquiv _ _).symm s)

variable {k A D : Type} [Field k] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] {c : k →+* L} {unit : ∀ s : k, s ≠ 0 → v (c s) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
    (j : Spec (.of A) ⟶ P) [IsOpenImmersion j] (square : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap L[X] A).comp (C : L →+* L[X]))))
local notation "U" => op (chartTest v p red model π nz small j square)
local notation "ch" => canonicalChartModel v c a r A D unit red model
variable (Λ : Type) [AddCommGroup Λ]

def chartIntoAlgebraicOpen : (algebraicOpenPoints v p j).obj (op U) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ch).restrict)) rfl

def chartSupportMap : chartSupportedCoefficient v p red model π nz small j square Λ ⟶ affineSupport v p j Λ := by
  let F := algebraicOpenPoints v p j ⋙ linearize (ULift.{1} Λ)
  let e := chartIntoAlgebraicOpen v p red model π nz small j square
  let atChart : AddCommGrpCat.of (ULift.{1} Λ) ⟶ F.obj (op U) := AddCommGrpCat.ofHom (Finsupp.singleAddHom e)
  exact fromOpenSections J U (chartTest_subterminal v p red model π nz small j square) _ _ (atChart ≫ (toSheafify J F).app (op U))

/-- Degree i compact-support map at any finite coefficient, in particular
at every ℤ/ℓⁿ. Cohomology is the Ext group of abelian sheaves. -/
def chartCompactExtension (i : ℕ) :
    (chartSupportedCoefficient v p red model π nz small j square Λ).H.{1} i →+
      (affineSupport v p j Λ).H.{1} i :=
  Sheaf.H.map (chartSupportMap v p red model π nz small j square Λ) i

end Katz.AnalyticSite
