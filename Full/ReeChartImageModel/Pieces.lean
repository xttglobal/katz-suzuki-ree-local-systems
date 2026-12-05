/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ReeChartImage.ProperModelReduction
import Ladic.StrictHenselianNativeAbCohomology

/-! # Proper chart models assembled from pieces

A generic construction, for an arbitrary chart family
`m i : ChartModelAlgebras A (T i) (B i) (D i)`, a residue map
`j₀ : Spec (∏ D i) → P₀` and a generic map `j₁ : Spec A → Q`.

A `ChartModelPiece` is everything in `Ree.ChartImage.ProperChartModel`
except the cohomological field `extend`: a proper scheme over a fixed local
ring `Base`, a map from `Q`, maps from the bounded chart rings compatible on
the generic charts, and residue charts into the closed fibre. The maps from
`Q` and from the charts are required to lie over fixed maps `q` and `b i` to
`Spec Base`, so that pieces can be multiplied.

* `ChartModelPiece.prod`: the fibre product over `Spec Base` of two pieces is
  a piece, and a class on each closed fibre gives a class on the closed fibre
  of the product whose residue restrictions are the sums.
* `properChartModel_of_pieces`: a finite family of pieces over a Henselian
  local ring, whose closed fibres together carry the residue restrictions of
  every class of `P₀` (as a sum over the pieces), gives a
  `ProperChartModel`. No flatness and no identification of a generic fibre is
  needed, because `ProperChartModel` asks for none.
* `pullback_eq_zero_of_factors_sepClosed`: a class pulled back along a map
  that factors through the spectrum of a separably closed field is zero
  (library: `sepClosedNativeAbCohomology_succ_subsingleton`).
* `properChartModel_of_vertexPieces`: the case used for the Ree charts. One
  piece per chart label `g`; on piece `g` the residue chart `i ≠ g` factors
  through a separably closed point (it is collapsed), and every class of `P₀`
  restricted to the residue chart `g` extends over the closed fibre of
  piece `g`.

Everything here is proved; there are no hypotheses.
-/
noncomputable section
namespace Ree.ChartImageModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.FiniteCoefficients
  Katz.GaussChartSpecialization Ree.ChartImage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Generic

variable {I A : Type} [CommRing A] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
  {P₀ Q : Scheme.{0}} (j₀ : Spec (CommRingCat.of (∀ i, D i)) ⟶ P₀)
  (j₁ : Spec (CommRingCat.of A) ⟶ Q)
  (Base : Type) [CommRing Base] [HenselianLocalRing Base]
  (q : Q ⟶ Spec (CommRingCat.of Base)) (b : ∀ i, Spec (CommRingCat.of (B i)) ⟶ Spec (CommRingCat.of Base))

/-- A proper chart model without its `extend` field, over fixed structure maps. -/
structure ChartModelPiece : Type 1 where
  total : Scheme.{0}
  structureMap : total ⟶ Spec (CommRingCat.of Base)
  [proper : IsProper structureMap]
  generic : Q ⟶ total
  generic_structure : generic ≫ structureMap = q
  chart : ∀ i, Spec (CommRingCat.of (B i)) ⟶ total
  chart_structure : ∀ i, chart i ≫ structureMap = b i
  chart_generic : ∀ i, Spec.map (CommRingCat.ofHom (m i).generic) ≫ chart i =
    Spec.map (CommRingCat.ofHom (m i).restrict) ≫ j₁ ≫ generic
  residueChart : ∀ i, Spec (CommRingCat.of (D i)) ⟶ closedFibre structureMap
  residueChart_comm : ∀ i, Spec.map (CommRingCat.ofHom (m i).reduce) ≫ chart i =
    residueChart i ≫ closedFibreInclusion structureMap

variable {m j₁ Base q b}

namespace ChartModelPiece

attribute [instance] ChartModelPiece.proper

/-- The residue point of `Spec Base` is a monomorphism. -/
instance residuePoint_mono :
    Mono (Spec.map (CommRingCat.ofHom (IsLocalRing.residue Base))) := by
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (IsLocalRing.residue Base))) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  infer_instance

/-- The two residue charts of two pieces have the same image in the residue point. -/
theorem residue_snd_eq (P₁ P₂ : ChartModelPiece m j₁ Base q b) (i : I) :
    P₁.residueChart i ≫ pullback.snd _ _ = P₂.residueChart i ≫ pullback.snd _ _ := by
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (IsLocalRing.residue Base))),
    Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
    ← Category.assoc, ← Category.assoc, ← P₁.residueChart_comm, ← P₂.residueChart_comm,
    Category.assoc, Category.assoc, P₁.chart_structure, P₂.chart_structure]

/-- The fibre product of two pieces over `Spec Base`. -/
def prod (P₁ P₂ : ChartModelPiece m j₁ Base q b) : ChartModelPiece m j₁ Base q b where
  total := pullback P₁.structureMap P₂.structureMap
  structureMap := pullback.fst _ _ ≫ P₁.structureMap
  proper := inferInstance
  generic := pullback.lift P₁.generic P₂.generic
    (by rw [P₁.generic_structure, P₂.generic_structure])
  generic_structure := by rw [pullback.lift_fst_assoc, P₁.generic_structure]
  chart i := pullback.lift (P₁.chart i) (P₂.chart i)
    (by rw [P₁.chart_structure, P₂.chart_structure])
  chart_structure i := by rw [pullback.lift_fst_assoc, P₁.chart_structure]
  chart_generic i := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      exact P₁.chart_generic i
    · simp only [Category.assoc, pullback.lift_snd]
      exact P₂.chart_generic i
  residueChart i := pullback.lift
    (Spec.map (CommRingCat.ofHom (m i).reduce) ≫ pullback.lift (P₁.chart i) (P₂.chart i)
      (by rw [P₁.chart_structure, P₂.chart_structure]))
    (P₁.residueChart i ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, pullback.lift_fst_assoc, ← Category.assoc, P₁.residueChart_comm,
        Category.assoc, Category.assoc, pullback.condition])
  residueChart_comm i := by
    rw [pullback.lift_fst]

/-- The closed fibre of the product maps to the closed fibre of the first factor. -/
def closedFst (P₁ P₂ : ChartModelPiece m j₁ Base q b) :
    closedFibre (P₁.prod P₂).structureMap ⟶ closedFibre P₁.structureMap :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst P₁.structureMap P₂.structureMap)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, ← pullback.condition]
      rfl)

/-- The closed fibre of the product maps to the closed fibre of the second factor. -/
def closedSnd (P₁ P₂ : ChartModelPiece m j₁ Base q b) :
    closedFibre (P₁.prod P₂).structureMap ⟶ closedFibre P₂.structureMap :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd P₁.structureMap P₂.structureMap)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, ← pullback.condition]
      exact pullback.condition)

theorem residueChart_closedFst (P₁ P₂ : ChartModelPiece m j₁ Base q b) (i : I) :
    (P₁.prod P₂).residueChart i ≫ closedFst P₁ P₂ = P₁.residueChart i := by
  apply pullback.hom_ext
  · change (P₁.prod P₂).residueChart i ≫ closedFst P₁ P₂ ≫ pullback.fst _ _ = _
    rw [closedFst, pullback.lift_fst, ← Category.assoc]
    change ((P₁.prod P₂).residueChart i ≫ closedFibreInclusion _) ≫ _ = _
    rw [← (P₁.prod P₂).residueChart_comm, Category.assoc]
    change Spec.map _ ≫ pullback.lift (P₁.chart i) (P₂.chart i) _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst, P₁.residueChart_comm]
  · rw [Category.assoc, closedFst, pullback.lift_snd]
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd]

theorem residueChart_closedSnd (P₁ P₂ : ChartModelPiece m j₁ Base q b) (i : I) :
    (P₁.prod P₂).residueChart i ≫ closedSnd P₁ P₂ = P₂.residueChart i := by
  apply pullback.hom_ext
  · change (P₁.prod P₂).residueChart i ≫ closedSnd P₁ P₂ ≫ pullback.fst _ _ = _
    rw [closedSnd, pullback.lift_fst, ← Category.assoc]
    change ((P₁.prod P₂).residueChart i ≫ closedFibreInclusion _) ≫ _ = _
    rw [← (P₁.prod P₂).residueChart_comm, Category.assoc]
    change Spec.map _ ≫ pullback.lift (P₁.chart i) (P₂.chart i) _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, P₂.residueChart_comm]
  · rw [Category.assoc, closedSnd, pullback.lift_snd]
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd]
    exact residue_snd_eq P₁ P₂ i

/-- Classes on the closed fibres of two pieces give a class on the closed fibre
of their product whose residue restrictions are the sums. -/
theorem prod_extend (P₁ P₂ : ChartModelPiece m j₁ Base q b) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (c₁ c₂ : ∀ i, ellAdicFiniteHOne (Spec (CommRingCat.of (D i))) ℓ r)
    (h₁ : ∃ u : ellAdicFiniteHOne (closedFibre P₁.structureMap) ℓ r,
      ∀ i, ellAdicFiniteCohomologyPullback (P₁.residueChart i) ℓ r 1 u = c₁ i)
    (h₂ : ∃ u : ellAdicFiniteHOne (closedFibre P₂.structureMap) ℓ r,
      ∀ i, ellAdicFiniteCohomologyPullback (P₂.residueChart i) ℓ r 1 u = c₂ i) :
    ∃ u : ellAdicFiniteHOne (closedFibre (P₁.prod P₂).structureMap) ℓ r,
      ∀ i, ellAdicFiniteCohomologyPullback ((P₁.prod P₂).residueChart i) ℓ r 1 u =
        c₁ i + c₂ i := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  refine ⟨ellAdicFiniteCohomologyPullback (closedFst P₁ P₂) ℓ r 1 u₁ +
    ellAdicFiniteCohomologyPullback (closedSnd P₁ P₂) ℓ r 1 u₂, fun i => ?_⟩
  rw [map_add, ← ellAdicFiniteHOnePullback_comp, ← ellAdicFiniteHOnePullback_comp,
    residueChart_closedFst, residueChart_closedSnd, hu₁, hu₂]

/-- The fibre product of a nonempty finite list of pieces. -/
def finProd : ∀ N : ℕ, (Fin (N + 1) → ChartModelPiece m j₁ Base q b) →
    ChartModelPiece m j₁ Base q b
  | 0, P => P 0
  | N + 1, P => (P 0).prod (finProd N fun k => P k.succ)

theorem finProd_extend (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) : ∀ (N : ℕ)
    (P : Fin (N + 1) → ChartModelPiece m j₁ Base q b)
    (c : Fin (N + 1) → ∀ i, ellAdicFiniteHOne (Spec (CommRingCat.of (D i))) ℓ r),
    (∀ k, ∃ u : ellAdicFiniteHOne (closedFibre (P k).structureMap) ℓ r,
      ∀ i, ellAdicFiniteCohomologyPullback ((P k).residueChart i) ℓ r 1 u = c k i) →
    ∃ u : ellAdicFiniteHOne (closedFibre (finProd N P).structureMap) ℓ r,
      ∀ i, ellAdicFiniteCohomologyPullback ((finProd N P).residueChart i) ℓ r 1 u =
        ∑ k, c k i
  | 0, P, c, h => by
    obtain ⟨u, hu⟩ := h 0
    exact ⟨u, fun i => by rw [Fin.sum_univ_one]; exact hu i⟩
  | N + 1, P, c, h => by
    obtain ⟨u, hu⟩ := prod_extend (P 0) (finProd N fun k => P k.succ) ℓ r (c 0)
      (fun i => ∑ k : Fin (N + 1), c k.succ i) (h 0)
      (finProd_extend ℓ r N (fun k => P k.succ) (fun k => c k.succ) (fun k => h k.succ))
    exact ⟨u, fun i => by rw [Fin.sum_univ_succ]; exact hu i⟩

end ChartModelPiece

open ChartModelPiece

/-- **A proper chart model from finitely many pieces.** If, for every class `x`
of `P₀`, its residue restrictions are sums `∑ g, c g i` of families each of
which extends over the closed fibre of piece `g`, then the fibre product of the
pieces is a `ProperChartModel`. -/
theorem properChartModel_of_pieces (ℓ : ℕ) [Fact ℓ.Prime] {G : Type} [Fintype G] [Nonempty G]
    (P : G → ChartModelPiece m j₁ Base q b)
    (extend : ∀ (r : ℕ) (x : ellAdicFiniteHOne P₀ ℓ r),
      ∃ c : G → ∀ i, ellAdicFiniteHOne (Spec (CommRingCat.of (D i))) ℓ r,
        (∀ g, ∃ u : ellAdicFiniteHOne (closedFibre (P g).structureMap) ℓ r,
          ∀ i, ellAdicFiniteCohomologyPullback ((P g).residueChart i) ℓ r 1 u = c g i) ∧
        ∀ i, ∑ g, c g i = ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ i) ℓ r 1 x) :
    Nonempty (ProperChartModel m j₀ j₁ ℓ) := by
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card G = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : G ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN
  let R := finProd N fun k => P (e.symm k)
  exact ⟨{
    Base := Base
    total := R.total
    structureMap := R.structureMap
    proper := R.proper
    generic := R.generic
    chart := R.chart
    chart_generic := R.chart_generic
    residueChart := R.residueChart
    residueChart_comm := R.residueChart_comm
    extend := by
      intro r x
      obtain ⟨c, hc, hsum⟩ := extend r x
      obtain ⟨u, hu⟩ := finProd_extend ℓ r N (fun k => P (e.symm k)) (fun k => c (e.symm k))
        (fun k => hc (e.symm k))
      refine ⟨u, fun i => ?_⟩
      rw [hu i, ← hsum i]
      exact e.symm.sum_comp (fun g => c g i) }⟩

/-- A class pulled back along a map that factors through the spectrum of a
separably closed field is zero. -/
theorem pullback_eq_zero_of_factors_sepClosed {X Y : Scheme.{0}} (f : X ⟶ Y) (K : Type)
    [Field K] [IsSepClosed K] (t : X ⟶ Spec (CommRingCat.of K)) (p : Spec (CommRingCat.of K) ⟶ Y)
    (h : f = t ≫ p) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (y : ellAdicFiniteHOne Y ℓ r) :
    ellAdicFiniteCohomologyPullback f ℓ r 1 y = 0 := by
  have hz : ellAdicFiniteCohomologyPullback p ℓ r 1 y = 0 :=
    @Subsingleton.elim _ (sepClosedNativeAbCohomology_succ_subsingleton K _ 0) _ _
  rw [h, ellAdicFiniteHOnePullback_comp, hz, map_zero]

/-- **One piece per chart label.** Piece `g` collapses every residue chart
`i ≠ g` to a separably closed point, and carries the residue restriction of
every class of `P₀` to the chart `g`. Then the pieces form a proper chart
model. -/
theorem properChartModel_of_vertexPieces (ℓ : ℕ) [Fact ℓ.Prime] [Fintype I] [DecidableEq I]
    [Nonempty I] (P : I → ChartModelPiece m j₁ Base q b)
    (collapse : ∀ g i, g ≠ i → ∃ (K : Type) (_ : Field K) (_ : IsSepClosed K)
      (t : Spec (CommRingCat.of (D i)) ⟶ Spec (CommRingCat.of K))
      (p : Spec (CommRingCat.of K) ⟶ closedFibre (P g).structureMap),
      (P g).residueChart i = t ≫ p)
    (extend : ∀ g (r : ℕ) (x : ellAdicFiniteHOne P₀ ℓ r),
      ∃ u : ellAdicFiniteHOne (closedFibre (P g).structureMap) ℓ r,
        ellAdicFiniteCohomologyPullback ((P g).residueChart g) ℓ r 1 u =
          ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ g) ℓ r 1 x) :
    Nonempty (ProperChartModel m j₀ j₁ ℓ) := by
  refine properChartModel_of_pieces j₀ ℓ P fun r x => ?_
  refine ⟨fun g i => if g = i then
      ellAdicFiniteCohomologyPullback (algebraicResidueInclusion j₀ i) ℓ r 1 x else 0,
    fun g => ?_, fun i => ?_⟩
  · obtain ⟨u, hu⟩ := extend g r x
    refine ⟨u, fun i => ?_⟩
    by_cases hgi : g = i
    · subst hgi
      exact hu.trans (if_pos rfl).symm
    · obtain ⟨K, _, _, t, p, h⟩ := collapse g i hgi
      exact (pullback_eq_zero_of_factors_sepClosed _ K t p h ℓ r u).trans (if_neg hgi).symm
  · rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

end Generic

end Ree.ChartImageModel
