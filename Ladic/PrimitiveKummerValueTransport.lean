/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimitiveRootKummerComparisonData
public import Ladic.FiniteKummerTowerData

/-! Transport of the finite Kummer value along an equality of schemes. All
maps in the conclusion are the original coefficient and kernel maps. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

theorem primitiveKummerValue_of_heq
    {K : Type u} [Field K] [IsSepClosed K] {X Y : Scheme.{u}}
    (hXY : X = Y) (bX : X ⟶ Spec (.of K)) (bY : Y ⟶ Spec (.of K))
    (hb : HEq bX bY) (p : ℕ) (hp : 0 < p) (hunit : IsUnit (p : K)) (r : ℕ)
    (eX : ellAdicFiniteHOne X p r ≃+
      additiveTorsionSubgroup (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) (p ^ r))
    (eY : ellAdicFiniteHOne Y p r ≃+
      additiveTorsionSubgroup (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup Y) 1) (p ^ r))
    (he : HEq eX eY)
    (hy : ∀ x, (eY x).val =
      Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower Y (p ^ r))) 1
        (Sheaf.H.map (primitiveRootKummerIso K p hp hunit r bY).hom 1 x)) :
    ∀ x, (eX x).val =
      Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower X (p ^ r))) 1
        (Sheaf.H.map (primitiveRootKummerIso K p hp hunit r bX).hom 1 x) := by
  cases hXY
  have hb' : bX = bY := eq_of_heq hb
  have he' : eX = eY := eq_of_heq he
  subst bY
  subst eY
  exact hy

end Ladic
