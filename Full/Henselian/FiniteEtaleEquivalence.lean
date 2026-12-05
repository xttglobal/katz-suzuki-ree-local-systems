/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Henselian.Reduction
import ReeChartFiniteEtaleSpecialization

/-!
# Henselian reduction of finite étale algebras (Stacks 09ZL)

For a surjection `q : B → D` with kernel `I`:

* `finiteEtaleAlong_faithful` : if `I ≤ jacobson ⊥`, `finiteEtaleAlong q` is faithful.
* `finiteEtaleAlong_full` : if moreover idempotents of finite projective `B`-algebras lift
  modulo `I` (`FiniteIdempotentLifting B I`), it is full.
* `finiteEtaleAlong_essSurj_of_split` : if `q` has a ring section, it is essentially surjective.
* `finiteEtaleAlong_isEquivalence_of_split` : the three together.
* `henselianFiniteEtaleEquivalence_of` : the version-1 hypothesis
  `Katz.GaussChartSpecialization.HenselianFiniteEtaleEquivalence` from the two standard
  statements `HenselianFiniteIdempotentLifting` (Stacks 09XI) and `HenselianFiniteEtaleEssSurj`
  (Stacks 09ZL), which are not formalised. No version-2 endpoint uses this: the use sites of
  `HenselianFiniteEtaleEquivalence` are proved in `Full/Henselian/ChartUseSite.lean`.
-/

open CategoryTheory TensorProduct Katz.GaussChartSpecialization

namespace Katz.Henselian

set_option backward.isDefEq.respectTransparency false

/-- Idempotents of every finite projective `B`-algebra `F` lift modulo `I F`. -/
def FiniteIdempotentLifting (B : Type) [CommRing B] (I : Ideal B) : Prop :=
  ∀ (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Module.Projective B F],
    IdempotentsLift F (I.map (algebraMap B F))

/-- **Standard, not formalised** (Stacks Project, Lemma 15.11.6, Tag 09XI, (1) ⇒ (3), in the
case of a finite projective algebra). For a pair `(A, I)` that is Henselian in Mathlib's sense
(`I` in the Jacobson radical and simple roots of monic polynomials lift modulo `I`; this implies
Stacks' condition (5) of Tag 09XI, Gabber's criterion, hence Stacks' Henselian pair), for every
finite `A`-algebra `F` the map `F → F ⧸ I F` induces a bijection on idempotents. Only
surjectivity, and only for `F` finite projective over `A`, is stated here. Stacks proves it
through étale neighbourhoods and the local structure of étale algebras (Tags 0EM0, 09XI
(5) ⇒ (2) ⇒ (4)), none of which Mathlib has. -/
def HenselianFiniteIdempotentLifting : Prop :=
  ∀ (B : Type) [CommRing B] (I : Ideal B), HenselianRing B I → FiniteIdempotentLifting B I

/-- **Standard, not formalised** (Stacks Project, Lemma 15.13.2, Tag 09ZL, essential
surjectivity). For a surjection `q : B → D` whose kernel is a Henselian ideal (Mathlib's
`HenselianRing`), every finite étale `D`-algebra is `D ⊗[B] C` for a finite étale `B`-algebra
`C`. Not needed when `q` has a ring section (`finiteEtaleAlong_essSurj_of_split`). -/
def HenselianFiniteEtaleEssSurj : Prop :=
  ∀ {B D : Type} [CommRing B] [CommRing D] (q : B →+* D), Function.Surjective q →
    HenselianRing B (RingHom.ker q) → (finiteEtaleAlong q).EssSurj

section Functor

variable {B D : Type} [CommRing B] [CommRing D]

instance (C : CommAlgCat.FiniteEtale.{0} B) : Module.Projective B C := by
  haveI : Module.FinitePresentation B C :=
    Module.FinitePresentation.of_finite_of_finitePresentation B C
  exact Module.Flat.projective_of_finitePresentation

theorem finiteEtaleAlong_faithful (q : B →+* D) (hq : Function.Surjective q)
    (hI : RingHom.ker q ≤ Ideal.jacobson ⊥) : (finiteEtaleAlong q).Faithful := by
  letI := q.toAlgebra
  constructor
  intro C E f₁ f₂ h
  have h' : ∀ c : C, (1 : D) ⊗ₜ[B] f₁.hom.hom c = (1 : D) ⊗ₜ[B] f₂.hom.hom c := by
    intro c
    have := congrArg (fun φ => φ.hom.hom ((1 : D) ⊗ₜ[B] c)) h
    simpa [finiteEtaleAlong, CommAlgCat.FiniteEtale.baseChange] using this
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply algHom_eq_of_quotient (I := RingHom.ker q) hI
  ext c
  have := congrArg (comparison (E := E) hq) (h' c)
  rw [comparison_one_tmul, comparison_one_tmul] at this
  exact this

theorem finiteEtaleAlong_full (q : B →+* D) (hq : Function.Surjective q)
    (hI : RingHom.ker q ≤ Ideal.jacobson ⊥) (lift : FiniteIdempotentLifting B (RingHom.ker q)) :
    (finiteEtaleAlong q).Full := by
  letI := q.toAlgebra
  constructor
  intro C E g
  let G : D ⊗[B] C →ₐ[D] D ⊗[B] E := g.hom.hom
  let φb : C →ₐ[B] E ⧸ kerMap B D E :=
    (comparison (E := E) hq).comp ((G.restrictScalars B).comp Algebra.TensorProduct.includeRight)
  obtain ⟨φ, hφ⟩ := exists_algHom_lift (B := B) (C := C) (E := E) hI rfl rfl
    (lift (E ⊗[B] C)) φb
  refine ⟨ObjectProperty.homMk (CommAlgCat.ofHom φ), ?_⟩
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  have key : ∀ c : C, (1 : D) ⊗ₜ[B] φ c = G ((1 : D) ⊗ₜ[B] c) := by
    intro c
    apply comparison_injective (E := E) hq
    rw [comparison_one_tmul]
    have := congrArg (fun f : C →ₐ[B] E ⧸ kerMap B D E => f c) hφ
    exact this
  change Algebra.TensorProduct.map (AlgHom.id D D) φ = G
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul d c =>
    have hdc : d ⊗ₜ[B] c = d • ((1 : D) ⊗ₜ[B] c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hdc, map_smul, ← key,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem finiteEtaleAlong_essSurj_of_split (q : B →+* D) (s : D →+* B)
    (split : q.comp s = RingHom.id D) : (finiteEtaleAlong q).EssSurj :=
  ⟨fun Y => ⟨(finiteEtaleAlong s).obj Y, ⟨(splitFiniteEtaleReduction s q split).app Y⟩⟩⟩

/-- **Stacks 09ZL for a split reduction.** If `q : B → D` has a ring section and its kernel is
a Henselian ideal along which idempotents of finite projective algebras lift, base change along
`q` is an equivalence of categories of finite étale algebras. -/
theorem finiteEtaleAlong_isEquivalence_of_split (q : B →+* D) (s : D →+* B)
    (split : q.comp s = RingHom.id D) (hens : HenselianRing B (RingHom.ker q))
    (lift : FiniteIdempotentLifting B (RingHom.ker q)) : (finiteEtaleAlong q).IsEquivalence := by
  have hq : Function.Surjective q := fun d => ⟨s d, by
    simpa using congrArg (fun f : D →+* D => f d) split⟩
  haveI := finiteEtaleAlong_faithful q hq hens.jac
  haveI := finiteEtaleAlong_full q hq hens.jac lift
  haveI := finiteEtaleAlong_essSurj_of_split q s split
  exact {}

/-- The same, with idempotent lifting supplied by the Stacks 09XI statement (not formalised). -/
theorem finiteEtaleAlong_isEquivalence_of_split' (blocked : HenselianFiniteIdempotentLifting)
    (q : B →+* D) (s : D →+* B) (split : q.comp s = RingHom.id D)
    (hens : HenselianRing B (RingHom.ker q)) : (finiteEtaleAlong q).IsEquivalence :=
  finiteEtaleAlong_isEquivalence_of_split q s split hens (blocked B _ hens)

end Functor

/-- **Stacks 09ZL** (the version-1 hypothesis) from the two statements above. Faithfulness and
fullness are proved here; only the inputs named in the hypotheses are assumed. -/
theorem henselianFiniteEtaleEquivalence_of (lift : HenselianFiniteIdempotentLifting)
    (ess : HenselianFiniteEtaleEssSurj) : HenselianFiniteEtaleEquivalence := by
  intro B D _ _ q hq hens
  haveI := finiteEtaleAlong_faithful q hq hens.jac
  haveI := finiteEtaleAlong_full q hq hens.jac (lift B _ hens)
  haveI := ess q hq hens
  exact {}

end Katz.Henselian

#print axioms Katz.Henselian.finiteEtaleAlong_isEquivalence_of_split
#print axioms Katz.Henselian.henselianFiniteEtaleEquivalence_of
