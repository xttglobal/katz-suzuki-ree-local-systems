/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AlgebraicChartFiniteRestriction
import GaussChartSpecialization

/-! Transition squares for the ordinary spectra of the generic chart,
the integral model and the reduced components. A chosen coefficient
section need only be a section of reduction: any two resulting lifts
act identically on finite cohomology of the Henselian integral model. -/
noncomputable section
namespace Katz.FiniteCoefficients
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 500000

theorem schemeHOne_specialSquare {T T' B B' D P : Scheme.{0}}
    (inc : T ⟶ B) (inc' : T' ⟶ B') (f : B ⟶ P) (f' : B' ⟶ P) (d : D ⟶ B)
    (u : T ⟶ T') (w : B ⟶ B') (a : P ⟶ P) (comm : u ≫ inc' = inc ≫ w)
    (res : d ≫ f ≫ a = d ≫ w ≫ f') (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (detect : Function.Injective (ellAdicFiniteCohomologyPullback d ℓ r 1)) (x : ellAdicFiniteHOne P ℓ r) :
    ellAdicFiniteCohomologyPullback (inc ≫ f) ℓ r 1 (ellAdicFiniteCohomologyPullback a ℓ r 1 x) =
      ellAdicFiniteCohomologyPullback u ℓ r 1 (ellAdicFiniteCohomologyPullback (inc' ≫ f') ℓ r 1 x) := by
  have eq := schemeHOne_of_detecting_fibre (f ≫ a) (w ≫ f') d res ℓ r detect x
  rw [ellAdicFiniteHOnePullback_comp,ellAdicFiniteHOnePullback_comp] at eq
  rw [ellAdicFiniteHOnePullback_comp,eq,← ellAdicFiniteHOnePullback_comp,
    ← comm,ellAdicFiniteHOnePullback_comp,ellAdicFiniteHOnePullback_comp]

end Katz.FiniteCoefficients

namespace Katz.GaussChartSpecialization
open AlgebraicGeometry CategoryTheory Ladic Katz.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 700000
variable {I A : Type} [CommRing A] {T B D : I → Type}
    [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
    (m : ∀ i, ChartModelAlgebras A (T i) (B i) (D i))
    (s : ∀ i, D i →+* B i)
local notation "Sch(" R ")" => Spec (CommRingCat.of R)
local notation "sp(" h ")" => Spec.map (CommRingCat.ofHom h)
variable {P Q : Scheme.{0}} (j₀ : Sch(∀ i, D i) ⟶ P) (j₁ : Sch(A) ⟶ Q)
def algebraicResidueInclusion (i : I) : Sch(D i) ⟶ P :=
  sp(Pi.evalRingHom D i) ≫ j₀

def algebraicSpecialMap (i : I) : Sch(T i) ⟶ P :=
  sp((m i).generic) ≫ sp(s i) ≫ algebraicResidueInclusion j₀ i

def algebraicGenericMap (i : I) : Sch(T i) ⟶ Q :=
  sp((m i).restrict) ≫ j₁

variable (t : ChartModelTransition m)
def algebraicChartTransition (i : I) : Sch(T i) ⟶ Sch(T (t.permutation i)) :=
  sp((t.generic i).toRingHom)

theorem algebraicGenericMap_square (b : Q ⟶ Q)
    (hb : sp(t.ambient.toRingHom) ≫ j₁ = j₁ ≫ b) (i : I) :
    algebraicGenericMap m j₁ i ≫ b = algebraicChartTransition m t i ≫ algebraicGenericMap m j₁ (t.permutation i) := by
  unfold algebraicGenericMap algebraicChartTransition
  rw [← Category.assoc (sp((t.generic i).toRingHom)),(t.schemeSquares i).1]
  simp only [Category.assoc,hb]

theorem algebraicResidueInclusion_square (a : P ⟶ P)
    (ha : sp(t.residual.toRingHom) ≫ j₀ = j₀ ≫ a) (i : I) :
    sp((t.residue i).toRingHom) ≫ algebraicResidueInclusion j₀ (t.permutation i) = algebraicResidueInclusion j₀ i ≫ a := by
  unfold algebraicResidueInclusion
  rw [← Category.assoc,← (t.schemeSquares i).2.2.2,Category.assoc,ha,Category.assoc]

variable (split : ∀ i, (m i).reduce.comp (s i) = RingHom.id (D i))
include split in
theorem algebraicSection_split (i : I) : sp((m i).reduce) ≫ sp(s i) = 𝟙 _ := by
  rw [← Spec.map_comp]
  have eq : CommRingCat.ofHom (s i) ≫ CommRingCat.ofHom (m i).reduce = 𝟙 _ := CommRingCat.hom_ext (split i)
  rw [eq,Spec.map_id]

include split in
theorem algebraicSpecialMap_closedSquare (a : P ⟶ P) (ha : sp(t.residual.toRingHom) ≫ j₀ = j₀ ≫ a) (i : I) :
    sp((m i).reduce) ≫ (sp(s i) ≫ algebraicResidueInclusion j₀ i) ≫ a =
    sp((m i).reduce) ≫ sp((t.integral i).toRingHom) ≫ sp(s (t.permutation i)) ≫ algebraicResidueInclusion j₀ (t.permutation i) := by
  rw [Category.assoc,← Category.assoc (sp((m i).reduce)) (sp(s i)),algebraicSection_split m s split,Category.id_comp,
    ← Category.assoc (sp((m i).reduce)) (sp((t.integral i).toRingHom)),← (t.schemeSquares i).2.2.1,
    Category.assoc,← Category.assoc (sp((m (t.permutation i)).reduce)) (sp(s (t.permutation i))),
    algebraicSection_split m s split,Category.id_comp,algebraicResidueInclusion_square m j₀ t a ha]

include split in
theorem algebraicSpecialMap_action (a : P ⟶ P) (ha : sp(t.residual.toRingHom) ≫ j₀ = j₀ ≫ a)
    (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (i : I)
    (detect : Function.Injective (ellAdicFiniteCohomologyPullback sp((m i).reduce) ℓ r 1)) (x : ellAdicFiniteHOne P ℓ r) :
    ellAdicFiniteCohomologyPullback (algebraicSpecialMap m s j₀ i) ℓ r 1 (ellAdicFiniteCohomologyPullback a ℓ r 1 x) =
      ellAdicFiniteCohomologyPullback (algebraicChartTransition m t i) ℓ r 1
        (ellAdicFiniteCohomologyPullback (algebraicSpecialMap m s j₀ (t.permutation i)) ℓ r 1 x) :=
  schemeHOne_specialSquare _ _ _ _ _ _ _ _ (t.schemeSquares i).2.1 (algebraicSpecialMap_closedSquare m s j₀ t split a ha i) ℓ r detect x

include split in
theorem algebraicChartEquivariance (a : P ⟶ P) (b : Q ⟶ Q)
    (ha : sp(t.residual.toRingHom) ≫ j₀ = j₀ ≫ a) (hb : sp(t.ambient.toRingHom) ≫ j₁ = j₁ ≫ b)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (detect : ∀ i r, Function.Injective (ellAdicFiniteCohomologyPullback sp((m i).reduce) ℓ r 1)) :
    ∃ w : ∀ r, schemeChartLevel (fun i => Sch(T i)) ℓ r →+ schemeChartLevel (fun i => Sch(T i)) ℓ r,
      (∀ r x, schemeChartRestriction (algebraicSpecialMap m s j₀) ℓ r (ellAdicFiniteCohomologyPullback a ℓ r 1 x) =
        w r (schemeChartRestriction (algebraicSpecialMap m s j₀) ℓ r x)) ∧
      (∀ r x, schemeChartRestriction (algebraicGenericMap m j₁) ℓ r (ellAdicFiniteCohomologyPullback b ℓ r 1 x) =
        w r (schemeChartRestriction (algebraicGenericMap m j₁) ℓ r x)) := by
  refine ⟨schemeChartAction t.permutation (algebraicChartTransition m t) ℓ,?_,?_⟩
  · exact fun r x => funext fun i => algebraicSpecialMap_action m s j₀ t split a ha ℓ r i (detect i r) x
  · exact fun r x => funext fun i => schemeHOne_pullback_square _ _ _ _ (algebraicGenericMap_square m j₁ t b hb i) ℓ r x

end Katz.GaussChartSpecialization
