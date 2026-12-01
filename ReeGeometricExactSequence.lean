/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzArithmeticApplication
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! The degree-one coset, normality and density used in arithmetic descent
follow from the geometric fundamental exact sequence and procyclicity of
the Galois group of the finite field. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial

theorem dense_geometric_frobenius {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Q] (d : G →* Q) (closed : IsClosedMap d)
    (F : G) (procyclic : Dense (Subgroup.zpowers (d F) : Set Q)) :
    Dense (Subgroup.closure ((d.ker : Set G) ∪ {F}) : Set G) := by
  let H := Subgroup.closure ((d.ker : Set G) ∪ {F})
  let K := H.topologicalClosure
  have kernel : d.ker ≤ K := fun _ h => H.le_topologicalClosure (Subgroup.subset_closure (Or.inl h))
  have mem : F ∈ K := H.le_topologicalClosure (Subgroup.subset_closure (Or.inr rfl))
  have imageClosed : IsClosed (d '' (K : Set G)) := closed _ H.isClosed_topologicalClosure
  have powers : (Subgroup.zpowers (d F) : Set Q) ⊆ d '' (K : Set G) := by
    intro q h
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨F^m, K.zpow_mem mem m, map_zpow d F m⟩
  intro g
  obtain ⟨a, ha, eq⟩ := (closure_minimal powers imageClosed) (procyclic (d g))
  have factor : g*a⁻¹ ∈ d.ker := by simp [MonoidHom.mem_ker, eq]
  have hg := K.mul_mem (kernel factor) ha
  change g ∈ K
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hg

def reeAffineStructureMap (n : ℕ) :
    Spec (.of (Polynomial (Ree.DefiningField.FieldOf n))) ⟶ Spec (.of (Ree.DefiningField.FieldOf n)) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

variable {n : ℕ} (hn : 1 ≤ n)
local notation "xA" => reeOriginalFourierPoint (reeOriginalKummerPoint hn)
local notation "proj" => reeAffineDefiningFieldProjection n
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ proj)
local notation "Gq" => FiniteEtaleFundamentalGroup ((xA ≫ proj) ≫ reeAffineStructureMap n)
local notation "d" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineStructureMap n) (xA ≫ proj)
local notation "ιG" => finiteEtaleBaseChangeFundamentalGroupMap proj xA

local instance : TopologicalSpace Γq := fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber (xA ≫ proj))
local instance : TopologicalSpace Gq :=
  fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber ((xA ≫ proj) ≫ reeAffineStructureMap n))

theorem definingField_frobenius_coset (exactness : (ιG).range = (d).ker) (F : Γq)
    (frob : Ree.DefiningField.FieldOf n → Γq) (rational : ∀ t, d (frob t) = d F) :
    (ιG).range.Normal ∧ ∀ t, frob t * F⁻¹ ∈ (ιG).range := by
  rw [exactness]
  refine ⟨inferInstance, fun t => ?_⟩
  simp [MonoidHom.mem_ker, rational]

theorem definingField_frobenius_dense (exactness : (ιG).range = (d).ker) (F : Γq)
    [IsTopologicalGroup Γq] (closed : IsClosedMap d) (procyclic : Dense (Subgroup.zpowers (d F) : Set Gq)) :
    Dense (Subgroup.closure (((ιG).range : Set Γq) ∪ {F}) : Set Γq) := by
  rw [exactness]
  exact dense_geometric_frobenius d closed F procyclic

end Ree.RationalEquationField
