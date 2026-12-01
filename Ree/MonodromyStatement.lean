/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelGroup
public import Suzuki.MonodromyRepresentation

@[expose] public noncomputable section

/-! # The statement of the Ree monodromy theorem

For every `n ≥ 1`, with `h = 3^n`, `q = 3h²`, `e = q - 3h + 1`, `a = q + 3h + 1`
and `D = q² - q + 1 = ea`, Katz's Ree Fourier sheaf `F_q` on `A¹/F₃` with traces

    T_m(t) = -β^(-m) Σ_(x ∈ F_(3^m)^*) χ₂(x) ψ Tr(f_q(x) + t x),
    f_q(x) = P(x^e),  P(y) = y^a - y^(3h+2) - y^(2h+1) - y,

has geometric monodromy group `G_geom(F_q) = ²G₂(q)` in its faithful irreducible
representation of degree `D`.

This module fixes the shape of that conclusion: it says what it means for an
abstract group, such as `G_geom(F_q)`, to satisfy it. The sheaf, its
cohomology and the comparison with Gross's Deligne–Lusztig torsor are treated
in the rest of the library.

The concrete generator group is constructed in `Ree.MatrixGroup`.
`ReeGroupData` is an abstract interface carrying an order and a Borel
embedding; these two facts alone do not characterize the group. The
concrete instance is `matrixReeGroupData`.

Source: Theorem 1 of the paper; [Katz 2019, Conjecture 3.2].
-/

namespace Ree

open Matrix Suzuki

/-- Abstract order-and-Borel interface. These fields alone do not identify
a group uniquely as Ree; use the proved concrete `matrixReeGroupData`
instance for the constructed generator model. -/
structure ReeGroupData (n : ℕ) where
  /-- the underlying group. -/
  carrier : Type
  [group : Group carrier]
  /-- `|²G₂(q)| = q³(q³+1)(q-1)`.  [Ree 1961] -/
  card : Nat.card carrier = reeOrder n
  /-- the Borel subgroup of the local tower, `B = P ⋊ F_q^*`, inside it. -/
  borel : BorelGroup n →* carrier
  /-- and it is a subgroup. -/
  borel_injective : Function.Injective borel

attribute [instance] ReeGroupData.group

/-- `G` has a faithful irreducible representation of degree `D = q² - q + 1`
over `E`. -/
def HasDegreeDRep (n : ℕ) (E : Type) [Field E] (G : Type) [Group G] : Prop :=
  ∃ ρ : G →* GL (Fin (D n)) E, Function.Injective ρ ∧ IsIrreducibleMatrixRep ρ

/-- **The Ree conclusion.** The group `G` is the Ree group `²G₂(q)` acting in a
faithful irreducible representation of degree `D = q² - q + 1` over the
coefficient field `E`. -/
def NMREE (n : ℕ) (E : Type) [Field E] (G : Type) [Group G] (R : ReeGroupData n) :
    Prop :=
  Nonempty (G ≃* R.carrier) ∧ HasDegreeDRep n E G

/-- A degree-`D` faithful irreducible representation transports along an
isomorphism of groups. -/
theorem HasDegreeDRep.of_mulEquiv {n : ℕ} {E : Type} [Field E] {G G' : Type}
    [Group G] [Group G'] (φ : G ≃* G') (H : HasDegreeDRep n E G') :
    HasDegreeDRep n E G := by
  obtain ⟨ρ, hinj, hirr⟩ := H
  refine ⟨ρ.comp φ.toMonoidHom, ?_, isIrreducibleMatrixRep_comp φ ρ hirr⟩
  intro x y hxy
  exact φ.injective (hinj hxy)

/-- The Ree conclusion transports along an isomorphism of groups. -/
theorem NMREE.of_mulEquiv {n : ℕ} {E : Type} [Field E] {G G' : Type} [Group G]
    [Group G'] {R : ReeGroupData n} (φ : G ≃* G') (H : NMREE n E G' R) :
    NMREE n E G R :=
  ⟨⟨φ.trans H.1.some⟩, HasDegreeDRep.of_mulEquiv φ H.2⟩

/-- The tautological faithful irreducible degree-`D` representation of a
geometric monodromy group: its own inclusion into `GL_D(E)`. -/
theorem hasDegreeDRep_geomMonodromy {n : ℕ} {E : Type} [Field E] {Γ : Type}
    [Group Γ] {ρ : MonodromyRep Γ E (D n)} (hirr : IsIrreducibleMatrixRep ρ) :
    HasDegreeDRep n E ↥(geomMonodromy ρ) := by
  refine ⟨(geomMonodromy ρ).subtype, Subtype.val_injective, ?_⟩
  refine hirr.of_geomMonodromy_eq ?_
  simpa [geomMonodromy] using (geomMonodromy ρ).range_subtype

/-- **The `Hom`-nonvanishing consequence of the Euler–Poincaré identity.** This
is all the rigidity argument uses; the identity itself is an ℓ-adic input. [The
paper, §1, Rigidity on the punctured line] -/
theorem hom_nonzero_of_euler {h0 h1 h2 : ℕ} (heuler : (h0 : ℤ) - h1 + h2 = 2) :
    h0 ≠ 0 ∨ h2 ≠ 0 := by
  rcases Nat.eq_zero_or_pos h0 with h0z | h0p
  · rcases Nat.eq_zero_or_pos h2 with h2z | h2p
    · rw [h0z, h2z] at heuler
      omega
    · exact Or.inr h2p.ne'
  · exact Or.inl h0p.ne'

/-- **The arithmetic behind the Euler characteristic**, kept as a control.  The
source computes `dim End(A)^{I₀} = e a²` at zero and `Swan_∞(End A) = e a²` at
infinity, with `dim End(A)^{I_∞} = 2`, so Grothendieck–Ogg–Shafarevich gives

    χ(P¹, j_* End A) = e a² + 2 - e a² = 2.

[The paper, §1, Rigidity on the punctured line] -/
def endInvariantsZero (n : ℕ) : ℕ := e n * a n ^ 2

/-- `Swan_∞(End A) = e a²` — the same number as the invariant dimension at zero,
which is what makes the Euler characteristic `2`. [The paper, §1, Rigidity on
the punctured line] -/
def endSwanInfinity (n : ℕ) : ℕ := e n * a n ^ 2

theorem endEuler_eq_two (n : ℕ) :
    (endInvariantsZero n : ℤ) + 2 - (endSwanInfinity n : ℤ) = 2 := by
  unfold endInvariantsZero endSwanInfinity
  ring

/-- The rank of `End A` is `D²`, and `D = ea`, so the invariant dimension `e a²`
at zero is `D²/e`: the `a` copies of the regular representation of `μ_e` pair
with any rank-`D` module. [The paper, §1, Rigidity on the punctured line] -/
theorem endInvariantsZero_mul_e (n : ℕ) :
    e n * endInvariantsZero n = D n ^ 2 := by
  unfold endInvariantsZero
  rw [D_eq_e_mul_a]
  ring

end Ree
