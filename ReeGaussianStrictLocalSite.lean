/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianPointRefinement

/-! The usual pointwise covering rule is a Grothendieck topology on
strict locally étale affinoids. Valuation amalgamation is the only
base-change issue in the verification of the site axioms. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite Katz.Affinoid TatePair
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
section Points
variable {D : Type 1} [Category.{0} D] (pt : D ⥤ Type)

def PointAmalgamation : Prop :=
  ∀ {U B C : D} (b : B ⟶ U) (c : C ⟶ U) (x : pt.obj B) (y : pt.obj C), pt.map b x = pt.map c y →
    ∃ (T : D) (l : T ⟶ B) (r : T ⟶ C) (z : pt.obj T), l ≫ b = r ≫ c ∧ pt.map l z = x ∧ pt.map r z = y

def pointwisePrecoverage : Precoverage D where
  coverings U R := ∀ x : pt.obj U, ∃ (V : D) (f : V ⟶ U), R f ∧ x ∈ Set.range (pt.map f)

def pointwiseTopology (h : PointAmalgamation pt) : GrothendieckTopology D where
  sieves U := {S | S.arrows ∈ pointwisePrecoverage pt U}
  top_mem' U x := ⟨U,𝟙 U,trivial,x,by simp⟩
  pullback_stable' U V S f hs x := by
    obtain ⟨B,b,hb,y,hy⟩ := hs (pt.map f x)
    obtain ⟨T,l,r,z,w,_,hz⟩ := h b f y x hy
    refine ⟨T,r,?_,z,hz⟩
    change S (r ≫ f)
    rw [← w]
    exact S.downward_closed hb l
  transitive' U S hs R hr x := by
    obtain ⟨V,f,hf,y,hy⟩ := hs x
    obtain ⟨W,g,hg,z,hz⟩ := hr hf y
    exact ⟨W,g ≫ f,hg,z,by simp [Functor.map_comp,hz,hy]⟩

theorem pointwiseTopology_eq_generated (h : PointAmalgamation pt) :
    pointwiseTopology pt h = (pointwisePrecoverage pt).toGrothendieck := by
  apply le_antisymm
  · intro U S hS
    simpa only [Sieve.generate_sieve] using Precoverage.generate_mem_toGrothendieck
      (show S.arrows ∈ pointwisePrecoverage pt U from hS)
  · apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro U R hR x
    obtain ⟨V,f,hf,y,hy⟩ := hR x
    exact ⟨V,f,Sieve.le_generate R _ _ hf,y,hy⟩
end Points

variable {L : Type} [Field L] {v : Valuation L NNReal} (A : TatePair.{0}) (u : L →+* A.ring)
def strictLocallyEtaleProperty (v : Valuation L NNReal) (A : TatePair.{0}) (u : L →+* A.ring) (B : Under A) : Prop :=
  Strict v B.right (B.hom.map.comp u) ∧ LocallyStandard B.hom
abbrev strictLocallyEtale := (ObjectProperty.FullSubcategory (strictLocallyEtaleProperty v A u))ᵒᵖ

def strictLocallyEtalePoints : strictLocallyEtale (v := v) A u ⥤ Type where
  obj X := X.unop.obj.right.points
  map f := TypeCat.ofHom (Hom.points f.unop.hom.right)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (geo : StrictEtaleGeometry v) (sa : Strict v A u)
local notation "loc" => strictLocallyEtale (v := v) A u
local notation "pt" => strictLocallyEtalePoints (v := v) A u
abbrev standardIntoStrictLocal : (Neighborhood A)ᵒᵖ ⥤ loc :=
  (ObjectProperty.ιOfLE (P := fun U : Under A => StandardMap U.hom)
    (P' := strictLocallyEtaleProperty v A u) (fun U h => ⟨geo.stable _ _ _ _ sa h,standard_locallyStandard h⟩)).op

local notation "F" => standardIntoStrictLocal A u geo sa

theorem strictLocallyEtale_chart (U : loc) (x : (pt).obj U) :
    ∃ (V : (Neighborhood A)ᵒᵖ) (g : (F).obj V ⟶ U), x ∈ Set.range ((pt).map g) := by
  obtain ⟨T,j,_,mem,hj⟩ := U.unop.property.2 x
  let V : Neighborhood A := ⟨Under.mk (U.unop.obj.hom ≫ j),hj⟩
  let g : (F).obj (op V) ⟶ U := (ObjectProperty.homMk (Under.homMk j rfl)).op
  exact ⟨op V,g,mem⟩

include geo sa in
theorem strictLocallyEtale_amalgamation : PointAmalgamation (pt) := by
  intro U B C b c x y xy
  obtain ⟨B₀,i,p,⟨x₀,hx⟩,hb₀⟩ := B.unop.property.2 x
  obtain ⟨C₀,j,q,⟨y₀,hy⟩,hc₀⟩ := C.unop.property.2 y
  let g := b.unop.hom.right ≫ i
  let h := c.unop.hom.right ≫ j
  have gb : U.unop.obj.hom ≫ g = B.unop.obj.hom ≫ i := by dsimp [g]; rw [← Category.assoc,Under.w]
  have hc : U.unop.obj.hom ≫ h = C.unop.obj.hom ≫ j := by dsimp [h]; rw [← Category.assoc,Under.w]
  have eq : Hom.points g x₀ = Hom.points h y₀ := by
    change Hom.points b.unop.hom.right (Hom.points i x₀) = Hom.points c.unop.hom.right (Hom.points j y₀)
    rw [hx,hy]
    exact xy
  obtain ⟨w⟩ := standardPointRefinement_exists geo u sa U.unop.obj.hom U.unop.property.1
    U.unop.property.2 g h (gb ▸ hb₀) (hc ▸ hc₀) x₀ y₀ eq
  let V := Under.mk ((U.unop.obj.hom ≫ g) ≫ w.left)
  let T : loc := op ⟨V,geo.stable _ _ _ _ sa w.standard,standard_locallyStandard w.standard⟩
  have lb : B.unop.obj.hom ≫ (i ≫ w.left) = V.hom := by rw [← Category.assoc,← gb]; rfl
  have rc : C.unop.obj.hom ≫ (j ≫ w.right) = V.hom := by
    change _ = (U.unop.obj.hom ≫ g) ≫ w.left
    rw [← Category.assoc,← hc,Category.assoc,← w.square,← Category.assoc]
  let l : T ⟶ B := (ObjectProperty.homMk (Under.homMk (i ≫ w.left) lb)).op
  let r : T ⟶ C := (ObjectProperty.homMk (Under.homMk (j ≫ w.right) rc)).op
  refine ⟨T,l,r,w.point,?_,(congrArg (Hom.points i) w.onLeft).trans hx,(congrArg (Hom.points j) w.onRight).trans hy⟩
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  change b.unop.hom.right ≫ i ≫ w.left = c.unop.hom.right ≫ j ≫ w.right
  simpa only [g,h,Category.assoc] using w.square

local notation "K" => (pointwisePrecoverage (pt)).toGrothendieck

/-- Standard tests are a dense subsite of all strictly affinoid locally
étale maps for the topology generated by all pointwise covers. -/
theorem standardIntoStrictLocal_dense : (F).IsDenseSubsite (etaleTopology A) (K) := by
  let h : HuberEtaleAffineCharts A (K) (F) (pt) := {
    affinePoints := fun _ => Equiv.refl _
    affineMap := fun _ _ => rfl
    charts := strictLocallyEtale_chart A u geo sa
    covers := fun U S => by
      rw [← pointwiseTopology_eq_generated (pt) (strictLocallyEtale_amalgamation A u geo sa)]
      rfl }
  exact spaEtale_denseSubsite A (K) (F) (pt) h

end Katz.AnalyticSite
