/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilPowerSums
import ReePrymRamificationHurwitz
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The Weil roots of a curve and the relative roots of a covering
are defined through the counts of their field-valued points over
every extension. They are multisets in a fixed algebraic closure of
the rationals. The relative Frobenius polynomial therefore depends
only on the two curves over the field of definition. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Ladic Polynomial Module InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev WeilField := AlgebraicClosure ℚ
variable {k : Type} [Field k] [Fintype k] [CharP k 3] {X Y : Scheme.{0}}

def extensionPointCount (p : X ⟶ Spec (.of k)) (d : ℕ) [NeZero d] : ℕ :=
  let K := FiniteField.Extension k 3 d
  Nat.card {a : Spec (.of K) ⟶ X // a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K))}

def curveWeilMoment (p : X ⟶ Spec (.of k)) (r : ℕ) : WeilField :=
  (Fintype.card k : WeilField)^(r+1) + 1 - extensionPointCount p (r+1)

def curveWeilRoots (p : X ⟶ Spec (.of k)) : Multiset WeilField :=
  rootsFromPowerSums (curveWeilMoment p)

def relativeWeilMoment (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k)) (r : ℕ) : WeilField :=
  (extensionPointCount p (r+1) : WeilField) - extensionPointCount p' (r+1)

def relativeWeilRoots (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k)) : Multiset WeilField :=
  rootsFromPowerSums (relativeWeilMoment p p')

def relativeFrobeniusPolynomial (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k)) : WeilField[X] :=
  ((relativeWeilRoots p p').map (fun α => Polynomial.X-C α)).prod

theorem relativeFrobeniusPolynomial_roots (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k)) :
    (relativeFrobeniusPolynomial p p').roots = relativeWeilRoots p p' := roots_multiset_prod_X_sub_C _

/-- Weil's theorem for the smooth projective model of a one-variable
function field with full constant field. A rational point of the normal
proper curve ensures this last condition. The finite separable extension
of k(t) is arbitrary. -/
def WeilRationalCurveTheorem : Prop :=
  ∀ (k L : Type) [Field k] [Fintype k] [CharP k 3] [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L],
    let p := cover k L ≫ RationalBase.structureMap
    (∃ a : Spec (.of k) ⟶ compactCurve k L, a ≫ p = 𝟙 _) →
    ∃ S : Multiset WeilField, realizesPowerSums (curveWeilMoment p) S ∧
      S.card = 2*curveGenus p ∧
      ∀ α ∈ S, ∀ j : WeilField →+* ℂ, ‖j α‖^2 = (Fintype.card k : ℝ)

/-- Pullback and norm on Jacobians give a factor of the Frobenius
polynomial for every finite dominant map of pointed global function
curves. For degree two the complementary factor is the Prym.
Mumford, Prym varieties I, Sections 2–3. -/
def JacobianPullbackFactor : Prop :=
  ∀ (k L L' : Type) [Field k] [Fintype k] [CharP k 3]
    [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
    [Field L'] [Algebra (RatFunc k) L'] [FiniteDimensional (RatFunc k) L'] [Algebra.IsSeparable (RatFunc k) L'],
    let p := cover k L ≫ RationalBase.structureMap
    let p' := cover k L' ≫ RationalBase.structureMap
    (∃ a : Spec (.of k) ⟶ compactCurve k L, a ≫ p = 𝟙 _) →
    (∃ a : Spec (.of k) ⟶ compactCurve k L', a ≫ p' = 𝟙 _) →
    ∀ π : compactCurve k L' ⟶ compactCurve k L, IsFinite π → IsDominant π → π ≫ p = p' →
      curveWeilRoots p ≤ curveWeilRoots p'

theorem relativeWeilRoots_of_factor (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k))
    (hs : realizesPowerSums (curveWeilMoment p) (curveWeilRoots p))
    (ht : realizesPowerSums (curveWeilMoment p') (curveWeilRoots p')) (inc : curveWeilRoots p ≤ curveWeilRoots p') :
    relativeWeilRoots p p' + curveWeilRoots p = curveWeilRoots p' ∧
    realizesPowerSums (relativeWeilMoment p p') (relativeWeilRoots p p') := by
  classical
  let S := curveWeilRoots p
  let T := curveWeilRoots p'
  let U := T-S
  have eq : U+S = T := tsub_add_cancel_of_le inc
  have sub : U ≤ T := tsub_le_self
  have hu : realizesPowerSums (relativeWeilMoment p p') U := by
    constructor
    · exact fun hz => ht.1 (Multiset.mem_of_le sub hz)
    · intro r
      have h : rootPowerSum U (r+1) + rootPowerSum S (r+1) = rootPowerSum T (r+1) := by
        rw [← eq]; simp [rootPowerSum]
      rw [hs.2,ht.2] at h
      unfold curveWeilMoment at h
      unfold relativeWeilMoment
      linear_combination h
  have same : relativeWeilRoots p p' = U := rootsFromPowerSums_eq hu
  rw [same]; exact ⟨eq,hu⟩

end Ree.DefiningField.PrymModel
