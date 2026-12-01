/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeExtensionFrobeniusPoint

/-! The arithmetic degree of a geometric Frobenius at an arbitrary
closed parameter, transported by any path to the defining-field stalk. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
open MarkedWeil
open Ree.DefiningField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 1 ≤ n)
local notation "k" => FieldOf n
local notation "Ω" => LaurentTower.Constants n
local notation "F" => definingKrullFrobenius n
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
local notation "base" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
local notation "d" => reeAffineStructureMap n
local notation "degMap" => finiteEtaleBaseChangeFundamentalGroupMap d y
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber (reeOriginalKummerPoint hn)
local notation "Gq" => FiniteEtaleFundamentalGroup (y ≫ d)
local instance (m : ℕ) : Fintype (FieldOf m) := Fintype.ofFinite _
local instance : TopologicalSpace Gq := fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber (y ≫ d))

theorem stabilizer_degree (mark : Route) (b : Ω)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter b) ≅ finiteEtaleGeometricFiber y)
    (σ : geometricPointStabilizer («k» := k) (geometricFourierParameter b)) :
    degMap (Aut.autMulEquivOfIso r (geometricPointStabilizerAction _ σ)) = markedConstantGalois hn mark σ.val := by
  let s := krullFieldSpecIso σ.val
  let x := geometricFourierParameter b
  have baseEq :=  geometricFourierParameter_over b
  let path := (pointFiberIso baseEq).symm ≪≫ pathAlong d r
  have rule :
      degMap (Aut.autMulEquivOfIso r (geometricPointStabilizerAction _ σ)) =
        Aut.autMulEquivOfIso path (finiteEtaleKrullFieldFundamentalGroupMap σ.val) := by
    change degMap (Aut.autMulEquivOfIso r (finiteEtaleFiberPrecompose x s σ.property)) =
      Aut.autMulEquivOfIso ((pointFiberIso baseEq).symm ≪≫ pathAlong d r)
        (finiteEtaleFiberPrecompose base s (krullFieldSpecIso_base σ.val))
    rw [← pathAlong_map,finiteEtaleBaseChangeFundamentalGroupMap_precompose,transport_aut_comp,changePoint_symm,
      changePoint_precompose]
  have comm (a b : Gq) : a*b = b*a := (fourierDefiningFieldDegree hn mark).injective
    (by rw [map_mul,map_mul,unramifiedDegree_comm])
  exact rule.trans (transport_independent path (markedConstantRoute hn mark) comm _)

theorem closedParameterFrobenius_degree (mark : Route) (m : ℕ) (b : Ω) (rational : b^(q n^m) = b)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter b) ≅ finiteEtaleGeometricFiber y) :
    fourierDefiningFieldDegree hn mark (degMap (closedParameterFrobenius hn m b rational r)) =
      degreeFrobenius^m := by
  change fourierDefiningFieldDegree hn mark (degMap (Aut.autMulEquivOfIso r
    (geometricPointStabilizerAction _ ⟨(F^m)⁻¹,_⟩))) = _
  rw [stabilizer_degree]
  change fourierDefiningFieldDegree hn mark (markedConstantGalois hn mark ((F^m)⁻¹)) = _
  rw [← inv_pow, map_pow, map_pow,← markedArithmeticFrobenius_constant, fourierDefiningFieldDegree_mark]

end Ree.RationalEquationField
