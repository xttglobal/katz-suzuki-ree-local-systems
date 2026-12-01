/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimitiveRootKummerTowerData
public import Ladic.PrimitiveRootKummerCohomology
public import Ladic.ProetaleKummerTatePullback
import Ladic.ProetaleKummerCohomologyDataCompatibility
import all Ladic.ProetaleKummerObjects

/-! The finite-coefficient cohomology tower identifies with the roots tower.
Its Kummer Tate map is natural under geometric pullback. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

@[expose] def finiteCoefficientCohomologyTower (X : Scheme.{u}) (p i : ℕ) [Fact p.Prime] :=
  compatibleSequenceSubgroup
    (fun r => Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op r)) i)
    (fun r => Sheaf.H.map.{u+1,u+1}
      ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op) i)

@[expose] def finiteCoefficientCohomologyTowerPullback {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p i : ℕ) [Fact p.Prime] :
    finiteCoefficientCohomologyTower Y p i →+ finiteCoefficientCohomologyTower X p i :=
  compatibleSequenceMap
    (A := fun r => Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op r)) i)
    (B := fun r => Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op r)) i)
    (fun r => Sheaf.H.map.{u+1,u+1}
      ((ellAdicFiniteConstantSystem Y p).map (homOfLE (Nat.le_succ r)).op) i)
    (fun r => Sheaf.H.map.{u+1,u+1}
      ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op) i)
    (fun r => ellAdicFiniteCohomologyPullback f p r i)
    (fun r x => ellAdicFiniteCohomologyPullback_transition f p r i x)

theorem finiteCoefficientCohomologyTowerPullback_coordinate {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p i : ℕ) [Fact p.Prime]
    (x : finiteCoefficientCohomologyTower Y p i) (r : ℕ) :
    (finiteCoefficientCohomologyTowerPullback f p i x).val r =
      ellAdicFiniteCohomologyPullback f p r i (x.val r) := rfl

variable {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
  (b : X ⟶ Spec (.of K)) (p : ℕ) [Fact p.Prime] (hunit : IsUnit (p : K))

@[expose] def primitiveRootKummerTowerCohomologyEquiv (r i : ℕ) :
    Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op r)) i ≃+
      KummerRootsH X (p ^ r) i :=
  ((Sheaf.functorH.{u+1,u+1} (ProEt.topology X) i).mapIso
    (primitiveRootKummerTowerIso b p hunit r)).addCommGroupIsoToAddEquiv

theorem primitiveRootKummerTowerCohomologyEquiv_apply (r i : ℕ)
    (x : Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op r)) i) :
    primitiveRootKummerTowerCohomologyEquiv b p hunit r i x =
      Sheaf.H.map (primitiveRootKummerTowerIso b p hunit r).hom i x := rfl

theorem primitiveRootKummerTowerCohomologyEquiv_transition (r i : ℕ)
    (x : Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op (r + 1))) i) :
    primitiveRootKummerTowerCohomologyEquiv b p hunit r i
      (Sheaf.H.map ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op) i x) =
    Sheaf.H.map (kummerTransition X p r) i
      (primitiveRootKummerTowerCohomologyEquiv b p hunit (r + 1) i x) :=
  (Sheaf.H.map_comp_apply
    ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op)
    (primitiveRootKummerTowerIso b p hunit r).hom x).symm.trans
      ((congrArg (fun k => Sheaf.H.map k i x)
        (primitiveRootKummerTowerIso_transition b p hunit r)).trans
          (Sheaf.H.map_comp_apply (primitiveRootKummerTowerIso b p hunit (r + 1)).hom
            (kummerTransition X p r) x))

/-- An equivalence of the two compatible-sequence groups, with the
specified primitive-root isomorphism on every coordinate. -/
@[expose] def primitiveRootKummerTowerEquiv (i : ℕ) :
    finiteCoefficientCohomologyTower X p i ≃+ kummerRootsTower X p i :=
  compatibleSequenceEquiv
    (A := fun r => Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem X p).obj (op r)) i)
    (B := fun r => KummerRootsH X (p ^ r) i)
    (fun r => Sheaf.H.map.{u+1,u+1}
      ((ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ r)).op) i)
    (fun r => Sheaf.H.map (kummerTransition X p r) i)
    (fun r => primitiveRootKummerTowerCohomologyEquiv b p hunit r i)
    (fun r x => primitiveRootKummerTowerCohomologyEquiv_transition b p hunit r i x)

theorem primitiveRootKummerTowerEquiv_coordinate (i : ℕ)
    (x : finiteCoefficientCohomologyTower X p i) (r : ℕ) :
    (primitiveRootKummerTowerEquiv b p hunit i x).val r =
      Sheaf.H.map (primitiveRootKummerTowerIso b p hunit r).hom i (x.val r) := rfl

/-- The Kummer inclusion on every coordinate, following the specified
primitive-root equivalence. This is a map, with no extra claim that the
Kummer inclusion is invertible for arbitrary schemes or degrees. -/
@[expose] def primitiveRootKummerTateMap (i : ℕ) :
    finiteCoefficientCohomologyTower X p i →+
      additiveTorsionTate (KummerGmH X i) p :=
  (kummerTateMap X p i).comp (primitiveRootKummerTowerEquiv b p hunit i).toAddMonoidHom

theorem primitiveRootKummerTateMap_coordinate (i : ℕ)
    (x : finiteCoefficientCohomologyTower X p i) (r : ℕ) :
    ((primitiveRootKummerTateMap b p hunit i x).val r).val =
      Sheaf.H.map (kummerInclusion X (p ^ r)) i
        (Sheaf.H.map (primitiveRootKummerTowerIso b p hunit r).hom i (x.val r)) := rfl

variable {Y : Scheme.{u}} (f : X ⟶ Y)
  (bY : Y ⟶ Spec (.of K)) (hf : f ≫ bY = b)

include hf in
theorem primitiveRootKummerTowerCohomologyEquiv_naturality (r i : ℕ)
    (x : Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op r)) i) :
    primitiveRootKummerTowerCohomologyEquiv b p hunit r i
        (ellAdicFiniteCohomologyPullback f p r i x) =
      kummerRootsCohomologyPullback f (p ^ r) i
        (primitiveRootKummerTowerCohomologyEquiv bY p hunit r i x) := by
  have hX := eq_of_heq (primitiveRootKummerTowerIso_hom_heq b p hunit r)
  have hY := eq_of_heq (primitiveRootKummerTowerIso_hom_heq bY p hunit r)
  have hP := eq_of_heq (kummerRootsCohomologyPullback_heq f (p ^ r) i)
  simp only [primitiveRootKummerTowerCohomologyEquiv_apply, hX, hY, hP]
  exact primitiveRootKummerCohomology_naturality f b bY hf p hunit r i x

include hf in
theorem primitiveRootKummerTowerEquiv_naturality (i : ℕ)
    (x : finiteCoefficientCohomologyTower Y p i) :
    primitiveRootKummerTowerEquiv b p hunit i
        (finiteCoefficientCohomologyTowerPullback f p i x) =
      kummerRootsTowerPullback f p i (primitiveRootKummerTowerEquiv bY p hunit i x) := by
  apply Subtype.ext
  funext r
  exact primitiveRootKummerTowerCohomologyEquiv_naturality b p hunit f bY hf r i (x.val r)

include hf in
theorem primitiveRootKummerTateMap_naturality (i : ℕ)
    (x : finiteCoefficientCohomologyTower Y p i) :
    primitiveRootKummerTateMap b p hunit i
        (finiteCoefficientCohomologyTowerPullback f p i x) =
      kummerGmTatePullback f p i (primitiveRootKummerTateMap bY p hunit i x) :=
  (congrArg (kummerTateMap X p i)
    (primitiveRootKummerTowerEquiv_naturality b p hunit f bY hf i x)).trans
      (kummerTateMap_pullback f p i (primitiveRootKummerTowerEquiv bY p hunit i x))

end Ladic
