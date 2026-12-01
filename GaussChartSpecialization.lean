/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialUnitGaussCompletion
import Ladic.UnitGaussCoordinateNorm
import Ladic.UnitGaussIntegralPolynomialDensity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Ladic.CoefficientOpenLocalization
import Ladic.CoefficientGlobalSections
import Ladic.CoefficientOpenNativeRestrictedForward
import Ladic.CoefficientUnitForwardMap
import Ladic.ForwardGlobalCohomologyTransport
import Ladic.CoefficientSchemeIsoGlobalCohomology
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Algebraic input for specialization on completed curve charts

The original curve is a finite algebra over the polynomial line. A chart
is its tensor pullback to the completed unit Gauss ring via `x = c + rZ`.
A chart presentation identifies that pullback, over the completed base,
with a constant smooth special-fibre algebra. The base discs and their
separation are checked over each extension valuation. The residue algebra
may be disconnected, as for the two Ree sheets of a critical disc.

For the external specialization argument, take the valuation ring of a
complete field of definition containing the chart constants (or that of
the completed algebraic closure). Use the power-bounded unit Tate algebra
and extend the constant residue algebra along the coefficient section.
The constant finite free model is flat and topologically of finite type.
Its residue is the given smooth affine scheme. Its analytification is a
rational-domain pullback of the original finite cover because the chart
isomorphism commutes with the completed polynomial-line algebra map.
The separation lemma applies to coefficient extensions with arbitrary
ordered value group, including the valuations of adic points.

Berkovich's formal comparison (Vanishing cycles II, Corollary 3.7)
identifies ordinary cohomology with that of the reduction. The compact
comparison of Mieda (Variants of formal nearby cycles, published
Corollary 4.29) applies over a complete discrete chart field. The
constant smooth proper compactification gives the pseudo-compactification
of each affine formal model over that field. The comparison and the
coefficient extension to the completed algebraic closure identify the
compact-cohomology map by specialization. Its defining
extension-by-zero map followed by restriction agrees with ordinary
specialization followed by forgetting supports. Thus a subspace of the
reduction's compact cohomology on which forgetting supports is injective
injects into the ambient curve's compact cohomology. Apply this argument
to the single disjoint union of all charts, then Huber's algebraic/adic
comparison (AIF 57, Corollary 5.12) to the ambient algebraic curve. This
is also the smooth case of Mieda's preprint Geometric approach to the
explicit local Langlands correspondence, Theorem 2.8. Specialization is natural
for chart isomorphisms over coefficient automorphisms, so deck projectors
and inertia act on the maps. These analytic and cohomological results are
external to this file. A proof avoiding analytic compact supports uses
instead positive-genus vertices and equivariant semistable cohomology.
-/
noncomputable section
namespace Katz.GaussChartSpecialization
open scoped TensorProduct
open Polynomial AlgebraicGeometry CategoryTheory Ladic

variable {L k : Type} [Field L] [Field k]

/-- The original polynomial coordinate evaluated at `c + rZ`, in the
completion of the polynomials for the unit Gauss norm. -/
def coordinate (v : Valuation L NNReal) (c : L) (r : Lˣ) :
    L[X] →+* Ladic.unitGaussCompletion v :=
  (Ladic.polynomialUnitGaussEmbedding v).comp
    ((aeval (C c + C (r : L) * X)).toRingHom)

/-- The tensor pullback of the polynomial cover. -/
abbrev finitePullback (v : Valuation L NNReal) (c : L) (r : Lˣ)
    (A : Type) [CommRing A] [Algebra L[X] A] :=
  letI : Algebra L[X] (Ladic.unitGaussCompletion v) := (coordinate v c r).toAlgebra
  Ladic.unitGaussCompletion v ⊗[L[X]] A

/-- The generic fibre algebra of the constant residue model on the same
unit disc, using the given coefficient section on polynomials. -/
abbrev constantPullback (v : Valuation L NNReal) (constants : k →+* L)
    (A₀ : Type) [CommRing A₀] [Algebra k[X] A₀] :=
  letI : Algebra k[X] (Ladic.unitGaussCompletion v) :=
    ((Ladic.polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
  Ladic.unitGaussCompletion v ⊗[k[X]] A₀

/-- The original chart and constant model have the same generic algebra
over the completed unit disc. The explicit algebra structures keep the
comparison over the specified, unshifted disc coordinate `Z`. -/
def HasConstantModel (v : Valuation L NNReal) (constants : k →+* L) (c : L) (r : Lˣ)
    (A A₀ : Type) [CommRing A] [Algebra L[X] A] [CommRing A₀] [Algebra k[X] A₀] : Prop :=
  letI : Algebra L[X] (Ladic.unitGaussCompletion v) := (coordinate v c r).toAlgebra
  letI : Algebra k[X] (Ladic.unitGaussCompletion v) :=
    ((Ladic.polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
  Nonempty ((Ladic.unitGaussCompletion v ⊗[L[X]] A) ≃ₐ[Ladic.unitGaussCompletion v]
    (Ladic.unitGaussCompletion v ⊗[k[X]] A₀))

/-- The disc on the original polynomial line in any valued extension. -/
def disc {E Γ : Type*} [Field E] [Algebra L E] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation E Γ) (c : L) (r : Lˣ) : Set E :=
  {x | w (x - algebraMap L E c) ≤ w (algebraMap L E (r : L))}

/-- A uniform bound on the distance of centres separates the discs as
subsets of every extension valuation, without passing to residue labels. -/
theorem disc_disjoint {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    {E Δ : Type*} [Field E] [Algebra L E] [LinearOrderedCommGroupWithZero Δ]
    (w : Valuation E Δ) [v.HasExtension w] {c₁ c₂ : L} {r₁ r₂ : Lˣ}
    (h₁ : v r₁ < v (c₁ - c₂)) (h₂ : v r₂ < v (c₁ - c₂)) :
    Disjoint (disc w c₁ r₁) (disc w c₂ r₂) := by
  let f := algebraMap L E
  have hs₁ := (Valuation.HasExtension.val_map_lt_iff v w (r₁ : L) (c₁ - c₂)).mpr h₁
  have hs₂ := (Valuation.HasExtension.val_map_lt_iff v w (r₂ : L) (c₁ - c₂)).mpr h₂
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  change w (x - f c₁) ≤ w (f r₁) at hx₁
  change w (x - f c₂) ≤ w (f r₂) at hx₂
  have h := w.map_sub_lt (hx₂.trans_lt hs₂) (hx₁.trans_lt hs₁)
  have he : x - f c₂ - (x - f c₁) = f (c₁ - c₂) := by rw [map_sub]; abel
  rw [he] at h
  exact lt_irrefl _ h

/-- The algebraic hypotheses supplied to the smooth-chart specialization
argument. This packages finite polynomial cover algebras and their
residue schemes. It does not postulate a cohomology injection. -/
structure SmoothConstantCharts {ι : Type} [Fintype ι] (v : Valuation L NNReal)
    (constants : k →+* L) (centres : ι → L) (scales : ι → Lˣ)
    (A : Type) [CommRing A] [Algebra L[X] A]
    (A₀ : ι → Type) [(i : ι) → CommRing (A₀ i)] [(i : ι) → Algebra k[X] (A₀ i)] : Prop where
  constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1
  residueId : ∃ e : k ≃+* IsLocalRing.ResidueField v.valuationSubring,
    ∀ x : k, ∃ hx : constants x ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring ⟨constants x, hx⟩ = e x
  originalFinite : Module.Finite L[X] A
  residueFree : ∀ i, Module.Free k[X] (A₀ i)
  residueFinite : ∀ i, Module.Finite k[X] (A₀ i)
  residueSmooth : ∀ i, Smooth (Spec.map (CommRingCat.ofHom
    ((algebraMap k[X] (A₀ i)).comp Polynomial.C)))
  model : ∀ i, HasConstantModel v constants (centres i) (scales i) A (A₀ i)
  separated : ∀ i j, i ≠ j → v (scales i) < v (centres i - centres j)

/-- Pairwise separation comes from the polynomial centre and radius
inequalities and therefore survives every extension valuation. -/
theorem SmoothConstantCharts.pairwiseDisjoint
    {ι : Type} [Fintype ι] {v : Valuation L NNReal} {constants : k →+* L}
    {centres : ι → L} {scales : ι → Lˣ} {A : Type} [CommRing A] [Algebra L[X] A]
    {A₀ : ι → Type} [(i : ι) → CommRing (A₀ i)] [(i : ι) → Algebra k[X] (A₀ i)]
    (charts : SmoothConstantCharts v constants centres scales A A₀)
    {E Δ : Type*} [Field E] [Algebra L E] [LinearOrderedCommGroupWithZero Δ]
    (w : Valuation E Δ) [v.HasExtension w] : Pairwise (fun i j => Disjoint (disc w (centres i) (scales i))
      (disc w (centres j) (scales j))) := by
  intro i j ne
  apply disc_disjoint v w (charts.separated i j ne)
  calc
    v (scales j : L) < v (centres j - centres i) := charts.separated j i ne.symm
    _ = v (centres i - centres j) := by rw [← neg_sub (centres i) (centres j), Valuation.map_neg]

/-- Compatibility of the transported chart action with the action on the
constant model. The maps can be semilinear, so the comparison is an equality
of ring homomorphisms. The chosen chart isomorphisms are the particular
ones used for the specialization map. -/
def CompatibleChartActions
    {R₁ R₂ S₁ S₂ : Type} [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]
    (e₁ : R₁ ≃+* S₁) (e₂ : R₂ ≃+* S₂) (original : R₁ →+* R₂) (constant : S₁ →+* S₂) : Prop :=
  e₂.toRingHom.comp original = constant.comp e₁.toRingHom

/-- The same commuting square on the affine schemes, with the
contravariant orientation of `Spec`. This applies to the reduced action
as soon as the corresponding square is proved on the residue algebras. -/
theorem CompatibleChartActions.spec_square
    {R₁ R₂ S₁ S₂ : Type} [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]
    {e₁ : R₁ ≃+* S₁} {e₂ : R₂ ≃+* S₂} {original : R₁ →+* R₂} {constant : S₁ →+* S₂}
    (h : CompatibleChartActions e₁ e₂ original constant) :
    Spec.map (CommRingCat.ofHom e₂.toRingHom) ≫ Spec.map (CommRingCat.ofHom original) =
      Spec.map (CommRingCat.ofHom constant) ≫ Spec.map (CommRingCat.ofHom e₁.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

/-- The compact first cohomology of the constant coefficient sheaf on
`U`, implemented by extension by zero along a chosen compactification. -/
abbrev CompactHOne (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {U P : Scheme} (j : U ⟶ P) [IsOpenImmersion j] :=
  (largeCoefficientGlobalCohomology E P 1).obj
    (largeCoefficientOpenBoundarySequence E j (SheafOfModules.unit (largeCoefficientRing P E))).X₁

/-- The compact-to-proper map induced by the extension-by-zero counit.
Restriction to the affine curve gives forgetting supports. -/
def compactToProperHOne (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {U P : Scheme} (j : U ⟶ P) [IsOpenImmersion j] :
    CompactHOne E j →ₗ[E] (largeCoefficientGlobalCohomology E P 1).obj
      (SheafOfModules.unit (largeCoefficientRing P E)) :=
  ((largeCoefficientGlobalCohomology E P 1).map
    (largeCoefficientOpenBoundarySequence E j (SheafOfModules.unit (largeCoefficientRing P E))).f).hom

/-- The scheme action of an automorphism of the affine cover and its
chosen compactification, compatible with their open immersion. -/
structure CompactPairAut {U P : Scheme} (j : U ⟶ P) where
  affine : U ≅ U
  proper : P ≅ P
  square : affine.hom ≫ j = j ≫ proper.hom

/-- Pullback on the compact H¹, including the extension-by-zero counit
and coefficient transport from the geometric action. -/
def compactHOneAction (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {U P : Scheme} {j : U ⟶ P} [IsOpenImmersion j] (a : CompactPairAut j) :
    CompactHOne E j →ₗ[E] CompactHOne E j :=
  (forwardGlobalCohomologyTransport
    (largeCoefficientPushforward E a.proper.hom)
    (largeCoefficientGlobalCohomology E P 1)
    (largeCoefficientSchemeIsoGlobalCohomologyIso E a.proper 1)
    (coefficientOpenNativeRestrictedForward E j a.affine a.proper a.square
      (SheafOfModules.unit (largeCoefficientRing P E))
      (largeCoefficientUnitForward E a.proper.hom))).hom

/-- What the algebraic-chart form of the external comparison supplies. Here
`hproper` is injectivity after forgetting supports in the proper models. The
ordinary restriction from a smooth proper curve to any dense open is injective
in degree one. The residue curve is the spectrum of the finite product of
chart algebras. Its automorphism can permute its components, and both compact
actions are computed from the scheme automorphisms. To invoke the external
statement, the two actions must come from the same semilinear transition on
the chart pullbacks and their compatible model actions. -/
def SmoothChartHOneStatement
    {ι : Type} [Fintype ι] {v : Valuation L NNReal} {constants : k →+* L}
    {centres : ι → L} {scales : ι → Lˣ} {A : Type} [CommRing A] [Algebra L[X] A]
    {A₀ : ι → Type} [(i : ι) → CommRing (A₀ i)] [(i : ι) → Algebra k[X] (A₀ i)]
    [IsAlgClosed k] [v.IsNontrivial]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (vΩ : Valuation Ω NNReal)
    [v.HasExtension vΩ] [CompleteSpace (WithAbs (Ladic.valuationRealAbsoluteValue vΩ))]
    {AΩ : Type} [CommRing AΩ] [Algebra (Polynomial Ω) AΩ]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    {P : Scheme} (j : Spec (.of AΩ) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of Ω)) [IsProper p]
    {P₀ : Scheme} (j₀ : Spec (.of (∀ i, A₀ i)) ⟶ P₀) [IsOpenImmersion j₀]
    (p₀ : P₀ ⟶ Spec (.of k)) [IsProper p₀] [Smooth p₀]
    (specialize : CompactHOne E j₀ →ₗ[E] CompactHOne E j) : Prop :=
  letI : Algebra L[X] (Polynomial Ω) := (Polynomial.mapRingHom (algebraMap L Ω)).toAlgebra
  Nonempty (((Polynomial Ω) ⊗[L[X]] A) ≃ₐ[(Polynomial Ω)] AΩ) →
  SmoothConstantCharts v constants centres scales A A₀ →
    (∃ e : k ≃+* IsLocalRing.ResidueField vΩ.valuationSubring,
      ∀ x : k, ∃ hx : algebraMap L Ω (constants x) ∈ vΩ.valuationSubring,
        IsLocalRing.residue vΩ.valuationSubring ⟨algebraMap L Ω (constants x), hx⟩ = e x) →
    j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap (Polynomial Ω) AΩ).comp Polynomial.C)) →
    j₀ ≫ p₀ = Spec.map (CommRingCat.ofHom
      (RingHom.pi fun i => (algebraMap k[X] (A₀ i)).comp Polynomial.C)) →
    DenseRange j₀ →
    ∀ (V : Submodule E (CompactHOne E j₀)),
      Function.Injective (fun x : V => compactToProperHOne E j₀ x.val) →
        Function.Injective (fun x : V => specialize x.val)

/-- Naturality of the same specialization map, for the two actions induced by
one compatible semilinear chart transition. Published functoriality supplies
this equation for those actions once the algebra squares and their integral
reductions are checked. -/
def SmoothChartHOneNatural
    (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {U₀ P₀ U P : Scheme} {j₀ : U₀ ⟶ P₀} {j : U ⟶ P}
    [IsOpenImmersion j₀] [IsOpenImmersion j]
    (specialize : CompactHOne E j₀ →ₗ[E] CompactHOne E j)
    (source : CompactPairAut j₀) (target : CompactPairAut j) : Prop :=
  specialize.comp (compactHOneAction E source) = (compactHOneAction E target).comp specialize

/-- A chart model presented by its original affine-ring restriction, integral
model map into the generic completed chart, and residue map. -/
structure ChartModelAlgebras (A R O D : Type) [CommRing A] [CommRing R] [CommRing O]
    [CommRing D] where
  restrict : A →+* R
  generic : O →+* R
  reduce : O →+* D

private def normIntegralRing {R : Type} [NormedCommRing R]
    (hna : IsNonarchimedean (norm : R → ℝ)) (h1 : ‖(1 : R)‖ = 1) : Subring R where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := h1.le
  add_mem' {x y} hx hy := (hna x y).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change ‖x‖ ≤ 1 at hx
    change ‖-x‖ ≤ 1
    simpa only [norm_neg] using hx
  mul_mem' {x y} hx hy := by
    change ‖x‖ ≤ 1 at hx
    change ‖y‖ ≤ 1 at hy
    change ‖x * y‖ ≤ 1
    apply (norm_mul_le x y).trans
    nlinarith [norm_nonneg x, norm_nonneg y]

private def normReductionIdeal {R : Type} [NormedCommRing R]
    (hna : IsNonarchimedean (norm : R → ℝ)) (h1 : ‖(1 : R)‖ = 1) :
    Ideal (normIntegralRing hna h1) where
  carrier := {x | ‖(x : R)‖ < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hna (x : R) (y : R)).trans_lt (max_lt hx hy)
  smul_mem' r x hx := by
    change ‖(x : R)‖ < 1 at hx
    change ‖(r : R) * (x : R)‖ < 1
    exact (norm_mul_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_right r.property (norm_nonneg (x : R))).trans_lt
        (by simpa only [one_mul] using hx))

/-- The power-bounded subring of the unit Gauss completion. -/
abbrev integralGauss (v : Valuation L NNReal) :=
  normIntegralRing (Ladic.unitGaussCompletion_norm_nonarchimedean v)
    (Ladic.unitGaussCoordinateNorm_one v)

/-- The coefficient section on the bounded Tate disc. -/
def integralGaussConstants (v : Valuation L NNReal) (constants : k →+* L)
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1) : k[X] →+* integralGauss v :=
  ((Ladic.polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).codRestrict
    (integralGauss v) (fun p => by
      change ‖Ladic.polynomialUnitGaussEmbedding v (p.map constants)‖ ≤ 1
      apply (Ladic.polynomialUnitGaussEmbedding_norm_le_one_iff v _).mpr
      intro i
      rw [Polynomial.coeff_map]
      by_cases hz : p.coeff i = 0
      · rw [hz, map_zero, map_zero]
        exact zero_le_one
      · exact (constantsUnit _ hz).le)

/-- The Gauss reduction into the residue polynomial line. Its kernel is
exactly the elements of strict norm and its value on the section is fixed.
Consequently this map is the unique identification of the norm quotient with
the residue polynomial algebra that respects the section. -/
structure GaussSectionReduction (v : Valuation L NNReal) (constants : k →+* L)
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1) where
  reduce : integralGauss v →+* k[X]
  kernel : RingHom.ker reduce = normReductionIdeal
    (Ladic.unitGaussCompletion_norm_nonarchimedean v) (Ladic.unitGaussCoordinateNorm_one v)
  fixesSection : reduce.comp (integralGaussConstants v constants constantsUnit) = RingHom.id _

/-- Polynomial density identifies the strict-norm quotient with the residue
polynomial ring over a chosen coefficient section, in either characteristic. -/
def gaussSectionReductionOfResidue (v : Valuation L NNReal) (constants : k →+* L)
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (residue : k ≃+* IsLocalRing.ResidueField v.valuationSubring)
    (onConstants : ∀ x : k, ∃ hx : constants x ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring ⟨constants x, hx⟩ = residue x) :
    GaussSectionReduction v constants constantsUnit := by
  let I := normReductionIdeal (Ladic.unitGaussCompletion_norm_nonarchimedean v)
    (Ladic.unitGaussCoordinateNorm_one v)
  let q := Ideal.Quotient.mk I
  let s := q.comp (integralGaussConstants v constants constantsUnit)
  have hinj : Function.Injective s := by
    apply (injective_iff_map_eq_zero s).mpr
    intro p hp
    change q (integralGaussConstants v constants constantsUnit p) = 0 at hp
    have hp' := Ideal.Quotient.eq_zero_iff_mem.mp hp
    change ‖Ladic.polynomialUnitGaussEmbedding v (p.map constants)‖ < 1 at hp'
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    by_contra hne
    have ht := (Ladic.polynomialUnitGaussEmbedding_norm_lt_one_iff v _).mp hp' i
    rw [Polynomial.coeff_map, constantsUnit _ hne] at ht
    exact (lt_irrefl 1) ht
  let coeff : v.valuationSubring →+* k :=
    residue.symm.toRingHom.comp (IsLocalRing.residue v.valuationSubring)
  have small (a : v.valuationSubring) : v ((a : L) - constants (coeff a)) < 1 := by
    obtain ⟨h, he⟩ := onConstants (coeff a)
    let d : v.valuationSubring := ⟨constants (coeff a), h⟩
    have hd : IsLocalRing.residue v.valuationSubring d = residue (coeff a) := he
    change v ((a : L) - (d : L)) < 1
    apply (Valuation.mem_maximalIdeal_iff (v := v) (a := a - d)).mp
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    rw [map_sub, sub_eq_zero]
    rw [hd]
    exact (residue.apply_symm_apply _).symm
  have hsurj : Function.Surjective s := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp⟩ := Ladic.unitGaussIntegralPolynomial_approximation v
      (x : Ladic.unitGaussCompletion v) x.property 1 (by norm_num)
    let p₀ := p.map coeff
    have hsmall : ‖Ladic.polynomialUnitGaussEmbedding v
        (p.map v.valuationSubring.subtype) - Ladic.polynomialUnitGaussEmbedding v
          (p₀.map constants)‖ < 1 := by
      rw [← map_sub]
      apply Ladic.polynomialUnitGaussEmbedding_strict
      intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map]
      change v ((p.coeff j : L) - constants ((p.map coeff).coeff j)) < 1
      rw [Polynomial.coeff_map]
      exact small _
    refine ⟨p₀, ?_⟩
    change q (integralGaussConstants v constants constantsUnit p₀) = q x
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    change ‖Ladic.polynomialUnitGaussEmbedding v (p₀.map constants) -
      (x : Ladic.unitGaussCompletion v)‖ < 1
    rw [norm_sub_rev]
    rw [show (x : Ladic.unitGaussCompletion v) - Ladic.polynomialUnitGaussEmbedding v
      (p₀.map constants) = (x - Ladic.polynomialUnitGaussEmbedding v
      (p.map v.valuationSubring.subtype)) + (Ladic.polynomialUnitGaussEmbedding v
      (p.map v.valuationSubring.subtype) - Ladic.polynomialUnitGaussEmbedding v
      (p₀.map constants)) by abel]
    exact (Ladic.unitGaussCompletion_norm_nonarchimedean v _ _).trans_lt (max_lt hp hsmall)
  let iso := RingEquiv.ofBijective s ⟨hinj, hsurj⟩
  refine ⟨iso.symm.toRingHom.comp q, ?_, ?_⟩
  · ext x
    change iso.symm (q x) = 0 ↔ x ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      apply iso.symm.injective
      simpa only [map_zero] using h
    · intro h
      rw [h, map_zero]
  · apply RingHom.ext
    intro p
    exact iso.symm_apply_apply p

/-- Two identifications of the strict-norm quotient that preserve the same
polynomial section induce exactly the same residue map. -/
theorem GaussSectionReduction.reduce_eq (v : Valuation L NNReal) (constants : k →+* L)
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (r s : GaussSectionReduction v constants constantsUnit) : r.reduce = s.reduce := by
  apply RingHom.ext
  intro x
  let lift := integralGaussConstants v constants constantsUnit (r.reduce x)
  have first : r.reduce lift = r.reduce x := RingHom.congr_fun r.fixesSection (r.reduce x)
  have second : s.reduce lift = r.reduce x := RingHom.congr_fun s.fixesSection (r.reduce x)
  have h : x - lift ∈ RingHom.ker r.reduce := by
    change r.reduce (x - lift) = 0
    rw [map_sub, first, sub_self]
  have hs : x - lift ∈ RingHom.ker s.reduce := by
    rw [s.kernel, ← r.kernel]
    exact h
  change s.reduce (x - lift) = 0 at hs
  rw [map_sub, second, sub_eq_zero] at hs
  exact hs.symm

/-- An explicit chosen identification of the pullback with the constant
chart in the same Gauss variable. -/
abbrev ChartModelEquiv (v : Valuation L NNReal) (constants : k →+* L) (c : L) (r : Lˣ)
    (A A₀ : Type) [CommRing A] [Algebra L[X] A] [CommRing A₀] [Algebra k[X] A₀] :=
  finitePullback v c r A ≃ₐ[Ladic.unitGaussCompletion v] constantPullback v constants A₀

/-- The integral model of this particular constant chart. -/
abbrev boundedConstantPullback (v : Valuation L NNReal) (constants : k →+* L)
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (A₀ : Type) [CommRing A₀] [Algebra k[X] A₀] :=
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants constantsUnit).toAlgebra
  integralGauss v ⊗[k[X]] A₀

/-- Build the chart diagram from its chosen Gauss isomorphism. Restriction is
`1 ⊗ x`. Genericization is the norm-integral inclusion tensored with the
identity, carried back through that isomorphism. Reduction is the tensor of
the Gauss quotient with the identity on the given residue algebra. -/
def canonicalChartModel (v : Valuation L NNReal) (constants : k →+* L) (c : L) (r : Lˣ)
    (A A₀ : Type) [CommRing A] [Algebra L[X] A] [CommRing A₀] [Algebra k[X] A₀]
    (constantsUnit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (reduction : GaussSectionReduction v constants constantsUnit)
    (chosen : ChartModelEquiv v constants c r A A₀) :
    ChartModelAlgebras A (finitePullback v c r A)
      (boundedConstantPullback v constants constantsUnit A₀) A₀ := by
  letI : Algebra L[X] (Ladic.unitGaussCompletion v) := (coordinate v c r).toAlgebra
  letI : Algebra k[X] (Ladic.unitGaussCompletion v) :=
    ((Ladic.polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom constants)).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants constantsUnit).toAlgebra
  let inclusion : integralGauss v →ₐ[k[X]] Ladic.unitGaussCompletion v :=
    { toRingHom := (normIntegralRing (Ladic.unitGaussCompletion_norm_nonarchimedean v)
        (Ladic.unitGaussCoordinateNorm_one v)).subtype
      commutes' := fun _ => rfl }
  let red : integralGauss v →ₐ[k[X]] k[X] :=
    { toRingHom := reduction.reduce
      commutes' := fun p => RingHom.congr_fun reduction.fixesSection p }
  exact
    { restrict := (Algebra.TensorProduct.includeRight (R := L[X])
        (A := Ladic.unitGaussCompletion v) (B := A)).toRingHom
      generic := chosen.symm.toRingHom.comp
        (Algebra.TensorProduct.map (S := k[X]) inclusion (AlgHom.id k[X] A₀)).toRingHom
      reduce := (Algebra.TensorProduct.lid (k[X]) A₀).toRingHom.comp
        (Algebra.TensorProduct.map (S := k[X]) red (AlgHom.id k[X] A₀)).toRingHom }

/-- One compatible chart transition. All ring maps are the pullback maps,
so the label permutation is read in their contravariant direction. The
model maps commute before and after reduction. -/
structure ChartModelTransition {ι A : Type} [CommRing A]
    {R O D : ι → Type} [(i : ι) → CommRing (R i)] [(i : ι) → CommRing (O i)]
    [(i : ι) → CommRing (D i)] (models : ∀ i, ChartModelAlgebras A (R i) (O i) (D i)) where
  permutation : Equiv.Perm ι
  ambient : A ≃+* A
  residual : (∀ i, D i) ≃+* (∀ i, D i)
  generic : ∀ i, R (permutation i) ≃+* R i
  integral : ∀ i, O (permutation i) ≃+* O i
  residue : ∀ i, D (permutation i) ≃+* D i
  ambientSquare : ∀ i, (generic i).toRingHom.comp (models (permutation i)).restrict =
    (models i).restrict.comp ambient.toRingHom
  integralSquare : ∀ i, (generic i).toRingHom.comp (models (permutation i)).generic =
    (models i).generic.comp (integral i).toRingHom
  residueSquare : ∀ i, (residue i).toRingHom.comp (models (permutation i)).reduce =
    (models i).reduce.comp (integral i).toRingHom
  residualSquare : ∀ i, (Pi.evalRingHom D i).comp residual.toRingHom =
    (residue i).toRingHom.comp (Pi.evalRingHom D (permutation i))

private theorem Spec_square {A B C D : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] {ab : A →+* B} {ac : A →+* C} {bd : B →+* D} {cd : C →+* D}
    (h : bd.comp ab = cd.comp ac) :
    Spec.map (CommRingCat.ofHom bd) ≫ Spec.map (CommRingCat.ofHom ab) =
      Spec.map (CommRingCat.ofHom cd) ≫ Spec.map (CommRingCat.ofHom ac) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

/-- The scheme squares belonging to the original cover, the integral chart,
and its residue are consequences of one compatible transition. -/
theorem ChartModelTransition.schemeSquares {ι A : Type} [CommRing A]
    {R O D : ι → Type} [(i : ι) → CommRing (R i)] [(i : ι) → CommRing (O i)]
    [(i : ι) → CommRing (D i)] {models : ∀ i, ChartModelAlgebras A (R i) (O i) (D i)}
    (t : ChartModelTransition models) (i : ι) :
    (Spec.map (CommRingCat.ofHom (t.generic i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (models (t.permutation i)).restrict) =
       Spec.map (CommRingCat.ofHom (models i).restrict) ≫
         Spec.map (CommRingCat.ofHom t.ambient.toRingHom)) ∧
    (Spec.map (CommRingCat.ofHom (t.generic i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (models (t.permutation i)).generic) =
       Spec.map (CommRingCat.ofHom (models i).generic) ≫
         Spec.map (CommRingCat.ofHom (t.integral i).toRingHom)) ∧
    (Spec.map (CommRingCat.ofHom (t.residue i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (models (t.permutation i)).reduce) =
       Spec.map (CommRingCat.ofHom (models i).reduce) ≫
         Spec.map (CommRingCat.ofHom (t.integral i).toRingHom)) ∧
    (Spec.map (CommRingCat.ofHom (Pi.evalRingHom D i)) ≫
      Spec.map (CommRingCat.ofHom t.residual.toRingHom) =
      Spec.map (CommRingCat.ofHom (t.residue i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Pi.evalRingHom D (t.permutation i)))) :=
  ⟨Spec_square (t.ambientSquare i), Spec_square (t.integralSquare i),
    Spec_square (t.residueSquare i), Spec_square (t.residualSquare i)⟩

/-- The uniform specialization functoriality supplied by the external chart
comparison. Given the canonical specialization map for this family, it applies
to all compatible model transitions and their induced open-pair actions. -/
def UniformChartHOneNaturality
    (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {ι A : Type} [CommRing A]
    {R O D : ι → Type} [(i : ι) → CommRing (R i)] [(i : ι) → CommRing (O i)]
    [(i : ι) → CommRing (D i)] (models : ∀ i, ChartModelAlgebras A (R i) (O i) (D i))
    {P₀ P : Scheme} (j₀ : Spec (.of (∀ i, D i)) ⟶ P₀) (j : Spec (.of A) ⟶ P)
    [IsOpenImmersion j₀] [IsOpenImmersion j]
    (specialize : CompactHOne E j₀ →ₗ[E] CompactHOne E j) : Prop :=
  ∀ (t : ChartModelTransition models) (residueAction : CompactPairAut j₀)
    (ambientAction : CompactPairAut j),
    residueAction.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom) →
    ambientAction.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom) →
    SmoothChartHOneNatural E specialize residueAction ambientAction

/-- Use the same specialization map for any checked model transition. Checking
the transition is entirely at the level of the affine scheme maps and rings.
The last input is the family-independent external functoriality. -/
theorem ChartModelTransition.specialization_natural
    (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {ι A : Type} [CommRing A]
    {R O D : ι → Type} [(i : ι) → CommRing (R i)] [(i : ι) → CommRing (O i)]
    [(i : ι) → CommRing (D i)] {models : ∀ i, ChartModelAlgebras A (R i) (O i) (D i)}
    {P₀ P : Scheme} {j₀ : Spec (.of (∀ i, D i)) ⟶ P₀} {j : Spec (.of A) ⟶ P}
    [IsOpenImmersion j₀] [IsOpenImmersion j]
    {specialize : CompactHOne E j₀ →ₗ[E] CompactHOne E j}
    (t : ChartModelTransition models) (residueAction : CompactPairAut j₀)
    (ambientAction : CompactPairAut j)
    (residueEq : residueAction.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom))
    (ambientEq : ambientAction.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom))
    (functoriality : UniformChartHOneNaturality E models j₀ j specialize) :
    SmoothChartHOneNatural E specialize residueAction ambientAction :=
  functoriality t residueAction ambientAction residueEq ambientEq

/-- The external existence-and-naturality assertion for the chosen chart
models over the completed geometric field. Each diagram used by naturality
is built from the same chosen finite pullback isomorphism, power-bounded
model and residue quotient used to construct the one map. -/
def CanonicalChartSpecializationStatement
    {ι : Type} [Fintype ι] (v : Valuation L NNReal) [v.IsNontrivial]
    [IsAlgClosed L] [CompleteSpace (WithAbs (Ladic.valuationRealAbsoluteValue v))] [IsAlgClosed k]
    (constants : k →+* L) (centres : ι → L) (scales : ι → Lˣ)
    (A : Type) [CommRing A] [Algebra L[X] A]
    (A₀ : ι → Type) [(i : ι) → CommRing (A₀ i)] [(i : ι) → Algebra k[X] (A₀ i)]
    (charts : SmoothConstantCharts v constants centres scales A A₀)
    (reduction : GaussSectionReduction v constants charts.constantsUnit)
    (chosen : ∀ i, ChartModelEquiv v constants (centres i) (scales i) A (A₀ i))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    {P : Scheme} (j : Spec (.of A) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of L)) [IsProper p]
    {P₀ : Scheme} (j₀ : Spec (.of (∀ i, A₀ i)) ⟶ P₀) [IsOpenImmersion j₀]
    (p₀ : P₀ ⟶ Spec (.of k)) [IsProper p₀] [Smooth p₀] : Prop :=
  j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap L[X] A).comp Polynomial.C)) →
  j₀ ≫ p₀ = Spec.map (CommRingCat.ofHom
      (RingHom.pi fun i => (algebraMap k[X] (A₀ i)).comp Polynomial.C)) →
  DenseRange j₀ →
  ∃ specialize : CompactHOne E j₀ →ₗ[E] CompactHOne E j,
    (∀ (V : Submodule E (CompactHOne E j₀)),
      Function.Injective (fun x : V => compactToProperHOne E j₀ x.val) →
        Function.Injective (fun x : V => specialize x.val)) ∧
    UniformChartHOneNaturality E
      (fun i => canonicalChartModel v constants (centres i) (scales i) A (A₀ i)
        charts.constantsUnit reduction (chosen i)) j₀ j specialize

end Katz.GaussChartSpecialization
