/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.MonoidAlgebra.Module

/-! # Sum of squares of dimensions of pairwise non-isomorphic irreducibles

For a finite monoid `G` and an algebraically closed field `k`, three pairwise
non-isomorphic finite-dimensional irreducible representations `V₁, V₂, V₃` satisfy
`dim V₁ ^ 2 + dim V₂ ^ 2 + dim V₃ ^ 2 ≤ |G|`.

The proof is Burnside's theorem in the form of the Jacobson density theorem: the
algebra map `k[G] → End V₁ × End V₂ × End V₃` is surjective. Its source has dimension
`|G|` and its target has dimension `Σ dim² `. No hypothesis on the characteristic of `k`
is needed: the product of simple modules is semisimple, which is all the density
theorem uses. -/

open Module Representation

namespace IrreducibleSumSquares

section Density

variable (R : Type*) {P M N : Type*} [Ring R]
  [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A map commuting with every `R`-linear endomorphism. -/
def CommutesWithEnd (f : P → P) : Prop :=
  ∀ (φ : Module.End R P) (m : P), f (φ m) = φ (f m)

variable {R}

/-- When there are no nonzero `R`-linear maps between `M` and `N`, every endomorphism of
`M × N` is block diagonal. -/
theorem end_prod_apply [Subsingleton (M →ₗ[R] N)] [Subsingleton (N →ₗ[R] M)]
    (φ : Module.End R (M × N)) (a : M) (b : N) :
    φ (a, b) = ((LinearMap.fst R M N ∘ₗ φ ∘ₗ LinearMap.inl R M N) a,
      (LinearMap.snd R M N ∘ₗ φ ∘ₗ LinearMap.inr R M N) b) := by
  have h1 : (LinearMap.snd R M N ∘ₗ φ ∘ₗ LinearMap.inl R M N) = 0 := Subsingleton.elim _ _
  have h2 : (LinearMap.fst R M N ∘ₗ φ ∘ₗ LinearMap.inr R M N) = 0 := Subsingleton.elim _ _
  have e1 := LinearMap.congr_fun h1 a
  have e2 := LinearMap.congr_fun h2 b
  have hab : ((a, b) : M × N) = (a, 0) + (0, b) := by simp
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply] at e1 e2 ⊢
  rw [hab, map_add]
  ext
  · simp [e2]
  · simp [e1]

theorem commutesWithEnd_prodMap [Subsingleton (M →ₗ[R] N)] [Subsingleton (N →ₗ[R] M)]
    {f₁ : M → M} {f₂ : N → N} (h₁ : CommutesWithEnd R f₁) (h₂ : CommutesWithEnd R f₂) :
    CommutesWithEnd R (Prod.map f₁ f₂) := by
  rintro φ ⟨a, b⟩
  have e : Prod.map f₁ f₂ (a, b) = (f₁ a, f₂ b) := rfl
  rw [end_prod_apply φ a b, e, end_prod_apply φ (f₁ a) (f₂ b)]
  simp only [Prod.map_apply]
  rw [h₁, h₂]

theorem subsingleton_linearMap_prod_right {N' : Type*} [AddCommGroup N'] [Module R N']
    [Subsingleton (M →ₗ[R] N)] [Subsingleton (M →ₗ[R] N')] :
    Subsingleton (M →ₗ[R] N × N') := by
  refine ⟨fun f g => LinearMap.ext fun x => Prod.ext ?_ ?_⟩
  · exact LinearMap.congr_fun
      (Subsingleton.elim (LinearMap.fst R N N' ∘ₗ f) (LinearMap.fst R N N' ∘ₗ g)) x
  · exact LinearMap.congr_fun
      (Subsingleton.elim (LinearMap.snd R N N' ∘ₗ f) (LinearMap.snd R N N' ∘ₗ g)) x

theorem subsingleton_linearMap_prod_left {N' : Type*} [AddCommGroup N'] [Module R N']
    [Subsingleton (N →ₗ[R] M)] [Subsingleton (N' →ₗ[R] M)] :
    Subsingleton (N × N' →ₗ[R] M) :=
  ⟨fun _ _ => LinearMap.prod_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

theorem isSemisimpleModule_prod [IsSemisimpleModule R M] [IsSemisimpleModule R N] :
    IsSemisimpleModule R (M × N) := by
  have h₁ : IsSemisimpleModule R (LinearMap.range (LinearMap.inl R M N)) := .range _
  have h₂ : IsSemisimpleModule R (LinearMap.range (LinearMap.inr R M N)) := .range _
  have h := IsSemisimpleModule.sup h₁ h₂
  rw [LinearMap.sup_range_inl_inr] at h
  exact IsSemisimpleModule.congr (Submodule.topEquiv (R := R) (M := M × N)).symm

variable (k : Type*) [Field k] [Algebra k R]

/-- Schur's lemma over an algebraically closed field: every `k`-linear map of a simple
module commutes with its `R`-endomorphisms, which are scalars. -/
theorem commutesWithEnd_of_isSimpleModule [Module k M] [IsScalarTower k R M]
    [IsSimpleModule R M] [FiniteDimensional k M] [IsAlgClosed k] (A : M →ₗ[k] M) :
    CommutesWithEnd R A := by
  intro φ m
  obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k
    (A := R) (V := M)).2 φ
  rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]

/-- The Jacobson density theorem for a semisimple module finite-dimensional over `k`:
a `k`-linear map commuting with every `R`-endomorphism is the action of some `r : R`. -/
theorem exists_smul_eq_of_commutesWithEnd [Module k P] [IsScalarTower k R P]
    [FiniteDimensional k P] [IsSemisimpleModule R P] (f : P →ₗ[k] P)
    (hf : CommutesWithEnd R f) : ∃ r : R, ∀ m, f m = r • m := by
  classical
  let F : Module.End (Module.End R P) P :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun φ m => hf φ m }
  let b := Module.finBasis k P
  obtain ⟨r, hr⟩ := jacobson_density F (Finset.univ.image b)
  refine ⟨r, fun m => ?_⟩
  let g : P →ₗ[k] P :=
    { toFun := fun x => r • x
      map_add' := smul_add r
      map_smul' := fun c x => smul_comm r c x }
  have hfg : f = g := b.ext fun i => hr (b i) (by simp)
  exact LinearMap.congr_fun hfg m

end Density

section Representation

open scoped MonoidAlgebra

variable {k G : Type*} [Field k] [Monoid G]
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem subsingleton_asModule_linearMap (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (h : ¬ Nonempty (ρ.Equiv σ)) :
    Subsingleton (ρ.asModule →ₗ[k[G]] σ.asModule) := by
  haveI : IsEmpty (ρ.Equiv σ) := not_nonempty_iff.mp h
  exact (IntertwiningMap.equivLinearMapAsModule ρ σ).symm.injective.subsingleton

theorem not_nonempty_equiv_symm {ρ : Representation k G V} {σ : Representation k G W}
    (h : ¬ Nonempty (ρ.Equiv σ)) : ¬ Nonempty (σ.Equiv ρ) :=
  fun ⟨e⟩ => h ⟨e.symm⟩

omit [Monoid G] in
theorem finrank_monoidAlgebra [Finite G] : finrank k k[G] = Nat.card G := by
  classical
  letI := Fintype.ofFinite G
  rw [(MonoidAlgebra.coeffLinearEquiv k).finrank_eq, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

instance [Finite G] : Module.Finite k k[G] := by
  classical
  letI := Fintype.ofFinite G
  exact Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv k).symm

variable [IsAlgClosed k] [Finite G]
variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
  [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
  [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₃]

omit [Finite G] in
/-- Burnside's theorem for three pairwise non-isomorphic irreducibles: the algebra map
`k[G] → End V₁ × End V₂ × End V₃` is surjective. -/
theorem surjective_asAlgebraHom_prod (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] [ρ₃.IsIrreducible]
    (h₁₂ : ¬ Nonempty (ρ₁.Equiv ρ₂)) (h₁₃ : ¬ Nonempty (ρ₁.Equiv ρ₃))
    (h₂₃ : ¬ Nonempty (ρ₂.Equiv ρ₃)) :
    Function.Surjective ((asAlgebraHom ρ₁).toLinearMap.prod
      ((asAlgebraHom ρ₂).toLinearMap.prod (asAlgebraHom ρ₃).toLinearMap)) := by
  haveI := subsingleton_asModule_linearMap ρ₁ ρ₂ h₁₂
  haveI := subsingleton_asModule_linearMap ρ₂ ρ₁ (not_nonempty_equiv_symm h₁₂)
  haveI := subsingleton_asModule_linearMap ρ₁ ρ₃ h₁₃
  haveI := subsingleton_asModule_linearMap ρ₃ ρ₁ (not_nonempty_equiv_symm h₁₃)
  haveI := subsingleton_asModule_linearMap ρ₂ ρ₃ h₂₃
  haveI := subsingleton_asModule_linearMap ρ₃ ρ₂ (not_nonempty_equiv_symm h₂₃)
  haveI : Subsingleton (ρ₁.asModule →ₗ[k[G]] ρ₂.asModule × ρ₃.asModule) :=
    subsingleton_linearMap_prod_right
  haveI : Subsingleton (ρ₂.asModule × ρ₃.asModule →ₗ[k[G]] ρ₁.asModule) :=
    subsingleton_linearMap_prod_left
  haveI : IsSemisimpleModule k[G] (ρ₂.asModule × ρ₃.asModule) := isSemisimpleModule_prod
  haveI : IsSemisimpleModule k[G] (ρ₁.asModule × ρ₂.asModule × ρ₃.asModule) :=
    isSemisimpleModule_prod
  rintro ⟨A₁, A₂, A₃⟩
  let e₁ := ρ₁.asModuleEquiv
  let e₂ := ρ₂.asModuleEquiv
  let e₃ := ρ₃.asModuleEquiv
  let B₁ : ρ₁.asModule →ₗ[k] ρ₁.asModule := e₁.symm.toLinearMap ∘ₗ A₁ ∘ₗ e₁.toLinearMap
  let B₂ : ρ₂.asModule →ₗ[k] ρ₂.asModule := e₂.symm.toLinearMap ∘ₗ A₂ ∘ₗ e₂.toLinearMap
  let B₃ : ρ₃.asModule →ₗ[k] ρ₃.asModule := e₃.symm.toLinearMap ∘ₗ A₃ ∘ₗ e₃.toLinearMap
  let f := B₁.prodMap (B₂.prodMap B₃)
  have hf : CommutesWithEnd k[G] f := by
    have h23 : CommutesWithEnd k[G] (Prod.map B₂ B₃) :=
      commutesWithEnd_prodMap (commutesWithEnd_of_isSimpleModule k B₂)
        (commutesWithEnd_of_isSimpleModule k B₃)
    have h := commutesWithEnd_prodMap (commutesWithEnd_of_isSimpleModule k B₁) h23
    simpa [f, LinearMap.coe_prodMap] using h
  obtain ⟨r, hr⟩ := exists_smul_eq_of_commutesWithEnd k f hf
  refine ⟨r, ?_⟩
  have key : ∀ m, f m = r • m := hr
  simp only [LinearMap.prod_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext v
    have := congrArg Prod.fst (key (e₁.symm v, 0, 0))
    simp only [f, LinearMap.prodMap_apply, Prod.smul_mk] at this
    have h := congrArg e₁ this
    rw [asModuleEquiv_map_smul] at h
    simpa [B₁, e₁] using h.symm
  · ext v
    have := congrArg (fun p => p.2.1) (key (0, e₂.symm v, 0))
    simp only [f, LinearMap.prodMap_apply, Prod.smul_mk] at this
    have h := congrArg e₂ this
    rw [asModuleEquiv_map_smul] at h
    simpa [B₂, e₂] using h.symm
  · ext v
    have := congrArg (fun p => p.2.2) (key (0, 0, e₃.symm v))
    simp only [f, LinearMap.prodMap_apply, Prod.smul_mk] at this
    have h := congrArg e₃ this
    rw [asModuleEquiv_map_smul] at h
    simpa [B₃, e₃] using h.symm

/-- **Sum of squares bound.** Three pairwise non-isomorphic finite-dimensional irreducible
representations of a finite monoid over an algebraically closed field satisfy
`dim V₁ ^ 2 + dim V₂ ^ 2 + dim V₃ ^ 2 ≤ |G|`. -/
theorem sq_add_sq_add_sq_finrank_le_card (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] [ρ₃.IsIrreducible]
    (h₁₂ : ¬ Nonempty (ρ₁.Equiv ρ₂)) (h₁₃ : ¬ Nonempty (ρ₁.Equiv ρ₃))
    (h₂₃ : ¬ Nonempty (ρ₂.Equiv ρ₃)) :
    finrank k V₁ ^ 2 + finrank k V₂ ^ 2 + finrank k V₃ ^ 2 ≤ Nat.card G := by
  have h := LinearMap.finrank_le_finrank_of_surjective
    (surjective_asAlgebraHom_prod ρ₁ ρ₂ ρ₃ h₁₂ h₁₃ h₂₃)
  rw [finrank_monoidAlgebra, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_linearMap] at h
  nlinarith [h]

end Representation

end IrreducibleSumSquares

#print axioms IrreducibleSumSquares.sq_add_sq_add_sq_finrank_le_card
