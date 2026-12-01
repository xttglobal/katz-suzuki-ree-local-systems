/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilIsogeny

/-! Descent of both Artin–Schreier equations to the finite field generated
by the parameter. The finite-field Prym statement therefore applies at
every parameter algebraic over the defining field. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry Polynomial Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable (n ℓ : ℕ) [Fact ℓ.Prime]
local notation "M" => Monoid.exponent (ReeMatrixGroup n)

def prymRealization {k : Type} [Field k] [CharP k 3] [Fintype k] (m : ℕ) (t : k) : Prop :=
  let f := prymPhase n t
  Nonempty (cubicPrymPresentation f) ∧
    ∀ P : cubicPrymPresentation f, P.prym.dimension = D n ∧ supersingularEllipticPowerAfter P.prym (4*M) ∧
      (abelianTateFrobenius ℓ P.prym)^(4*M) =
        ((q n : TateField ℓ)^(2*m*M)) • (1 : End (TateField ℓ) (abelianTate ℓ P.prym))

def allDefiningPryms : Prop :=
  ∀ {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
    (m : ℕ), Fintype.card k = q n^m → ∀ t : k, prymRealization n ℓ m t

variable {Ω : Type} [Field Ω] [CharP Ω 3] [Algebra (FieldOf n) Ω] [Algebra.IsAlgebraic (FieldOf n) Ω]

def geometricPrymRealization (t : Ω) : Prop :=
  let k : Type := geometricParameterField n t
  letI : CharP k 3 := charP_of_injective_ringHom (algebraMap (FieldOf n) k).injective 3
  letI : Fintype k := Fintype.ofFinite _
  let f := prymPhase n (descendedParameter n t)
  f.map (algebraMap k Ω) = prymPhase n t ∧
    (f.comp (X^2)).map (algebraMap k Ω) = (prymPhase n t).comp (X^2) ∧
    prymRealization n ℓ (finrank (FieldOf n) k) (descendedParameter n t)

theorem geometricPrymRealization_of_finite (h : allDefiningPryms n ℓ) (t : Ω) :
    geometricPrymRealization n ℓ t := by
  let k : Type := geometricParameterField n t
  letI : CharP k 3 := charP_of_injective_ringHom (algebraMap (FieldOf n) k).injective 3
  letI : Fintype k := Fintype.ofFinite _
  have phase := parameterField_phase n t
  have card : Fintype.card k = q n^(finrank (FieldOf n) k) :=
    Fintype.card_eq_nat_card.trans (parameterField_card n t)
  exact ⟨phase.1,phase.2,h (k := k) _ card (descendedParameter n t)⟩

end Ree.DefiningField.PrymModel
