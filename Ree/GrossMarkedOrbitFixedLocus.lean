/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossMarkedOrbitCoordinates
public import Ree.GrossQuotientFinite

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Membership in the scheme-theoretic equalizer implies fixedness on points.
The converse is not used: it would be false at the generic point. -/
theorem reeFixedLocus_fixed (n : ℕ) (g : ReeMatrixGroup n)
    (x : gluedScheme n) (hx : x ∈ reeFixedLocus n g) :
    (matrixCurveAction n g).hom x = x := by
  obtain ⟨z, rfl⟩ := hx
  exact congrArg (fun k : reeFixedScheme n g ⟶ gluedScheme n => k z)
    (equalizer.condition (matrixCurveAction n g).hom (𝟙 (gluedScheme n)))

/-- The marked geometric point factors through each Borel equalizer. -/
theorem markedPoint_mem_reeFixedLocus_borel (n : ℕ) (b : BorelGroup n) :
    markedPoint n ∈ reeFixedLocus n (matrixGroupBorel n b) := by
  let z : constantsScheme n := IsLocalRing.closedPoint (LaurentTower.Constants n)
  have hb : markedGeometricPoint n ≫ (matrixCurveAction n (matrixGroupBorel n b)).hom =
      markedGeometricPoint n ≫ 𝟙 (gluedScheme n) := by
    rw [Category.comp_id]
    exact matrixCurveAction_borel_fixes_markedGeometricPoint n b
  refine ⟨(equalizer.lift (markedGeometricPoint n) hb) z, ?_⟩
  have he := congrArg (fun k : constantsScheme n ⟶ gluedScheme n => k z)
    (equalizer.lift_ι (markedGeometricPoint n) hb)
  exact he.trans (markedGeometricPoint_value n z)

/-- A scheme-theoretic fixed-locus computation on the entire marked orbit,
for each nonidentity element of the concrete wild subgroup. -/
theorem reeWild_fixedLocus_inter_markedOrbit (n : ℕ)
    (a : ThreeGroup n (ReeField n)) (ha : a ≠ 1) :
    reeFixedLocus n (reeWildMatrix n a) ∩ reeMarkedOrbit n = {markedPoint n} := by
  ext x
  constructor
  · intro hx
    exact (reeWildMatrix_fixed_on_markedOrbit_iff n a ha x hx.2).mp
      (reeFixedLocus_fixed n (reeWildMatrix n a) x hx.1)
  · rintro rfl
    exact ⟨markedPoint_mem_reeFixedLocus_borel n (borelWild n a),
      markedPoint_mem_reeMarkedOrbit n⟩

/-- The whole concrete Borel orbit has precisely the marked quotient image. -/
theorem reeMarkedOrbit_quotient_image (n : ℕ) :
    reeQuotientCurve n '' reeMarkedOrbit n = {reeQuotientCurve n (markedPoint n)} := by
  ext y
  constructor
  · rintro ⟨x, ⟨g, rfl⟩, rfl⟩
    exact congrArg (fun k : gluedScheme n ⟶ gluedBaseScheme n => k (markedPoint n))
      (reeQuotientCurve_invariant n g)
  · rintro rfl
    exact ⟨markedPoint n, markedPoint_mem_reeMarkedOrbit n, rfl⟩

/-- The marked quotient point is in the branch-image set, witnessed by the
explicit nonidentity central wild matrix. -/
theorem reeMarkedImage_mem_fixedImageSet (n : ℕ) :
    reeQuotientCurve n (markedPoint n) ∈ reeFixedImageSet n := by
  let a : ThreeGroup n (ReeField n) := ThreeGroup.central 1
  have ha : a ≠ 1 := by
    intro he
    have hc := congrArg ThreeGroup.C he
    exact one_ne_zero (show (1 : ReeField n) = 0 from hc)
  have hg : reeWildMatrix n a ≠ 1 := by
    intro he
    exact ha (reeWildMatrix_injective n (he.trans (map_one (reeWildMatrix n)).symm))
  apply Set.mem_iUnion.mpr
  refine ⟨⟨reeWildMatrix n a, hg⟩, ?_⟩
  exact ⟨markedPoint n, markedPoint_mem_reeFixedLocus_borel n (borelWild n a), rfl⟩

end Ree.RationalEquationField
