/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AnalyticStrictAffinoidSite
import GaussChartBanachEtaleCohomology

/-! The full subcategory of the strict analytic slice consisting of
standard étale tests over its distinguished object. A generating cover
of any such test is already represented by standard étale tests: the
source's composite structure map is standard. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Ladic Katz.Affinoid
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option quotPrecheck false
variable {L : Type} [Field L] {v : Valuation L NNReal} {P : Scheme.{0}} {p : P ⟶ Spec (.of L)}
abbrev standardTestsOver (U : (StrictTests v p)ᵒᵖ) : ObjectProperty (Over U) :=
  fun Y => TatePair.StandardMap Y.hom.unop.hom.val
abbrev SmallOver (U : (StrictTests v p)ᵒᵖ) := (standardTestsOver U).FullSubcategory

def smallOverTerminal (U : (StrictTests v p)ᵒᵖ) : SmallOver U :=
  ⟨Over.mk (𝟙 U),TatePair.StandardMap.id _⟩

def smallOver_isTerminal (U : (StrictTests v p)ᵒᵖ) : IsTerminal (smallOverTerminal U) :=
  IsTerminal.ofUniqueHom (fun X => ObjectProperty.homMk (Over.mkIdTerminal.from X.obj))
    (fun X f => ObjectProperty.hom_ext _ (Over.mkIdTerminal.hom_ext f.hom _))

def smallOverPrecoverage (U : (StrictTests v p)ᵒᵖ) : Precoverage (SmallOver U) where
  coverings X R := ∀ x : X.obj.left.unop.obj.1.points, ∃ (Y : SmallOver U) (g : Y ⟶ X),
    R g ∧ TatePair.StandardMap g.hom.left.unop.hom.val ∧
    x ∈ Set.range (TatePair.Hom.points g.hom.left.unop.hom.val)

def smallOverTopology (U : (StrictTests v p)ᵒᵖ) := (smallOverPrecoverage U).toGrothendieck

variable {U : (StrictTests v p)ᵒᵖ}
theorem smallOver_generator_lifts (X : SmallOver U) (R : Presieve X.obj.left)
    (hR : R ∈ strictPrecoverage v p X.obj.left) :
    ((Sieve.generate R).functorPullback ((standardTestsOver U).ι ⋙ Over.forget U))
      ∈ smallOverTopology U X := by
  let G := (standardTestsOver U).ι ⋙ Over.forget U
  let S := (Sieve.generate R).functorPullback G
  have cover : S.arrows ∈ smallOverPrecoverage U X := by
    intro x
    obtain ⟨Y,g,gr,gs,gx⟩ := hR x
    let Z : SmallOver U := ⟨Over.mk (g ≫ X.obj.hom),TatePair.StandardMap.comp _ _ X.property gs⟩
    let h : Z ⟶ X := ObjectProperty.homMk (Over.homMk g rfl)
    exact ⟨Z,h,Sieve.le_generate R _ _ gr,gs,gx⟩
  change S ∈ _
  rw [← Sieve.generate_sieve S]
  exact Precoverage.generate_mem_toGrothendieck cover

theorem smallOver_generator_maps (X : SmallOver U) (R : Presieve X)
    (hR : R ∈ smallOverPrecoverage U X) :
    R.map ((standardTestsOver U).ι ⋙ Over.forget U) ∈ strictPrecoverage v p X.obj.left := by
  intro x
  obtain ⟨Y,g,gr,gs,gx⟩ := hR x
  exact ⟨Y.obj.left,g.hom.left,Presieve.map_map gr,gs,gx⟩

end Katz.AnalyticSite
