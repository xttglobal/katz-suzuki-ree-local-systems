/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyFiniteOpen
import ReeCohomologyFinitePullbackLaws
import Ladic.StrictHenselianNativeAbCohomology
import Ladic.EllAdicFiniteReductionInterface

/-! # Extending residue classes to a tree-like closed fibre, by contractions

Unit (A), the family-independent `extend` field of a proper chart model.

**Input form.** The residue curve is a finite coproduct `P₀ = ∐ₖ E k` (one
smooth proper curve per component), each `E k` has a point `pt k` over a
separably closed field `F`, and every `E m` has a structure map to `Spec F`.
For the closed fibre `X₀` we ask, for every component `k`, a **contraction**
`c k : X₀ ⟶ E k`, compatible with the residue charts
`ρ i : D i ⟶ X₀`, `d i : D i ⟶ P₀` in the sense

`ρ i ≫ c k = d i ≫ componentContraction k`,

where `componentContraction k : P₀ ⟶ E k` is the identity on `E k` and sends
every other component to `pt k` (through `Spec F`).

**Why a glued model supplies it.** If `X₀` is a nodal curve whose dual graph
is a tree, and each `E k` meets the rest of `X₀` in the single node `pt k`
(true for the Ree and Suzuki stable fibres: the complement of each residue
disc is connected), then `c k` is the identity on `E k` and collapses the
complementary connected subcurve to `pt k`. On a glued presentation of `X₀` it
is defined chart by chart: the identity on charts of `E k`, the structure map
followed by `pt k` on charts missing `E k`, and on a node chart
`Spec F[x,y]/(xy)` the ring map `F[x] → F[x,y]/(xy)`, `x ↦ x`. No gluing theorem
for finite étale covers and no normalisation sequence is needed.

**Conclusion.** For every `x ∈ H¹(P₀, ℤ/ℓ^r)` the class
`u = ∑ₖ (c k)^* (x|E k)` on `X₀` restricts to `x|D i` on every residue chart
(`extend_of_contractions`). The only cohomological input is that `H¹` of a
separably closed field vanishes, proved in the library
(`sepClosedNativeAbCohomology_succ_subsingleton`), and that `H¹` of a finite
coproduct is detected on the components (`finiteCoproduct_joint_zero`).
-/
noncomputable section
namespace Katz.ChartModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.FiniteCoefficients
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

private theorem pullComp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (ℓ : ℕ) [Fact ℓ.Prime]
    (r : ℕ) (x : ellAdicFiniteHOne Z ℓ r) :
    ellAdicFiniteCohomologyPullback (f ≫ g) ℓ r 1 x =
      ellAdicFiniteCohomologyPullback f ℓ r 1 (ellAdicFiniteCohomologyPullback g ℓ r 1 x) :=
  ellAdicFiniteHOnePullback_comp f g ℓ r x

/-- Pullback along a map through a separably closed point kills `H¹`. -/
theorem pullback_through_sepClosed_eq_zero {X Y : Scheme.{0}} (F : Type) [Field F] [IsSepClosed F]
    (a : X ⟶ Spec (CommRingCat.of F)) (b : Spec (CommRingCat.of F) ⟶ Y) (ℓ : ℕ) [Fact ℓ.Prime]
    (r : ℕ) (y : ellAdicFiniteHOne Y ℓ r) :
    ellAdicFiniteCohomologyPullback (a ≫ b) ℓ r 1 y = 0 := by
  rw [pullComp]
  have h : ellAdicFiniteCohomologyPullback b ℓ r 1 y = 0 := by
    have hs := sepClosedNativeAbCohomology_succ_subsingleton F
      ((ellAdicFiniteConstantSystem (Spec (CommRingCat.of F)) ℓ).obj (Opposite.op r)) 0
    exact @Subsingleton.elim _ hs _ _
  rw [h, map_zero]

variable {K : Type} [Fintype K] [DecidableEq K] (E : K → Scheme.{0})
  (F : Type) [Field F] [IsSepClosed F]
  (str : ∀ k, E k ⟶ Spec (CommRingCat.of F)) (pt : ∀ k, Spec (CommRingCat.of F) ⟶ E k)

/-- The map `∐ E ⟶ E k`: identity on `E k`, the point `pt k` on the others. -/
def componentContraction (k : K) : (∐ E) ⟶ E k :=
  Sigma.desc fun m => if h : m = k then eqToHom (congrArg E h) else str m ≫ pt k

theorem ι_componentContraction_self (k : K) :
    Sigma.ι E k ≫ componentContraction E F str pt k = 𝟙 (E k) := by
  rw [componentContraction, Sigma.ι_desc, dif_pos rfl, eqToHom_refl]

theorem ι_componentContraction_ne {m k : K} (h : m ≠ k) :
    Sigma.ι E m ≫ componentContraction E F str pt k = str m ≫ pt k := by
  rw [componentContraction, Sigma.ι_desc, dif_neg h]

variable (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)

/-- Every class on `∐ E` is the sum of its component contractions. -/
theorem sum_componentContraction (x : ellAdicFiniteHOne (∐ E) ℓ r) :
    ∑ k, ellAdicFiniteCohomologyPullback (componentContraction E F str pt k) ℓ r 1
      (ellAdicFiniteCohomologyPullback (Sigma.ι E k) ℓ r 1 x) = x := by
  apply sub_eq_zero.mp
  apply finiteCoproduct_joint_zero ℓ r E 1
  intro m
  rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single m]
  · rw [← pullComp, ← pullComp, ι_componentContraction_self, Category.id_comp]
  · intro k _ hk
    rw [← pullComp, ι_componentContraction_ne E F str pt (Ne.symm hk)]
    exact pullback_through_sepClosed_eq_zero F (str m) (pt k) ℓ r _
  · intro h
    exact absurd (Finset.mem_univ m) h

/-- **Extension from contractions.** Residue charts `ρ i : D i ⟶ X₀` and
`d i : D i ⟶ ∐ E`, and contractions `c k : X₀ ⟶ E k` with
`ρ i ≫ c k = d i ≫ componentContraction k`. Then every class on `∐ E`,
restricted to the residue charts, is the restriction of one class on `X₀`. -/
theorem extend_of_contractions {I : Type} {D : I → Scheme.{0}} {X₀ : Scheme.{0}}
    (ρ : ∀ i, D i ⟶ X₀) (d : ∀ i, D i ⟶ ∐ E) (c : ∀ k, X₀ ⟶ E k)
    (hc : ∀ i k, ρ i ≫ c k = d i ≫ componentContraction E F str pt k)
    (x : ellAdicFiniteHOne (∐ E) ℓ r) :
    ∃ u : ellAdicFiniteHOne X₀ ℓ r, ∀ i,
      ellAdicFiniteCohomologyPullback (ρ i) ℓ r 1 u =
        ellAdicFiniteCohomologyPullback (d i) ℓ r 1 x := by
  refine ⟨∑ k, ellAdicFiniteCohomologyPullback (c k) ℓ r 1
    (ellAdicFiniteCohomologyPullback (Sigma.ι E k) ℓ r 1 x), fun i => ?_⟩
  conv_rhs => rw [← sum_componentContraction E F str pt ℓ r x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pullComp, ← pullComp, hc i k, pullComp, pullComp]

end Katz.ChartModel

#print axioms Katz.ChartModel.sum_componentContraction
#print axioms Katz.ChartModel.extend_of_contractions
