/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Lisse.LisseLocal
import Full.Lisse.PathComposition

/-!
# `Katz.PointedLisseFunctoriality` from one canonical-realisation hypothesis

`Katz.PointedLisseFunctoriality ℓ E` has four fields. Here:

* `pullLisse` and `descendLisse` are theorems (`Full/Lisse/LisseLocal.lean`).
* `twoPullbacks` is derived. Intermediate schemes `Y, Y'` may be arbitrary (non-normal), the four
  geometric points and four étale paths arbitrary, and the given isomorphism of pullbacks
  arbitrary. Only one compatibility is used: pullback along a single morphism of normal noetherian
  affine schemes, twisted by one étale path (`CanonicalPointedRealization.pullbackPath`).
* `realization` (with `atPoint`) is taken from the hypothesis.

What remains is `Katz.FullLisse.CanonicalPointedRealization` (R1/S1 in `HYPOTHESES.md`, status K:
standard, not formalised). See its docstring. It cannot be derived from the published statements of
Bhatt–Scholze 7.4.7 and 7.4.10 alone; see `Full/Lisse/BhattScholze.lean` for those statements.
-/

noncomputable section
namespace Katz.FullLisse
open CategoryTheory AlgebraicGeometry Ladic
open scoped Padic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- **Standard, not formalised (R1/S1, status K: a property of the Bhatt–Scholze construction).**

The canonical pointed realisation of lisse `E`-sheaves on normal noetherian affine schemes
(`ℓ` invertible), with its two compatibilities:

* `realization`: for a lisse sheaf `A` of rank `d` on `Spec R` and a geometric point `x`, a
  continuous action of `π₁^ét(Spec R, x)` on the point sections `Γ(Spec Ω, x^*A)`, `d`-dimensional,
  such that an automorphism `s` of `Spec Ω` over `Spec R` acts by its natural pull-back map
  (`atPoint`). This is the representation attached to `A` by the equivalence of Bhatt–Scholze,
  Lemma 7.4.7, with `π₁^proét = π₁^ét` by Lemma 7.4.10 (normal ⇒ geometrically unibranch), read on
  the fibre functor. `atPoint` is not stated in B–S.
* `pullbackPath`: for a morphism `g : Spec Q → Spec R` of normal noetherian affine schemes, a
  geometric point `x` of `Spec Q`, a geometric point `z` of `Spec R` and a finite étale path
  `γ : F_{x≫g} ≅ F_z`, and any lisse `B` on `Spec Q` isomorphic to `g^*A`, the representation of
  `π₁(Spec Q, x)` obtained from `A` at `z` through `g_*` and `γ` is isomorphic to the one of `B` at
  `x`. This is naturality of the B–S equivalence under pullback and change of base point along a
  path; it is not stated in B–S.

Why it is a hypothesis: the published statements of B–S 7.4.7/7.4.10 assert the *existence of an
equivalence of categories* `Rep_{E,cont}(π₁^proét(X, x)) ≃ Loc_X(E)` (resp. an isomorphism of
groups). They supply no action of `π₁` on the particular space `Γ(Spec Ω, x^*A)`, so `realization`
and `atPoint` cannot even be stated from them; the fibre functor appears only in the proof ("visibly
compatible with the fibre functor"). Moreover the equivalence may be composed with any
autoequivalence of `Rep` (e.g. `ρ ↦ ρ ⊗ χ` for a continuous character `χ`), which need not preserve
the forgetful functor, so no naturality such as `pullbackPath` follows from the statements either.
These are properties of B–S's *particular* (fibre-functor) construction. Deriving them needs B–S §7
(`Loc_X`, `π₁^proét = Aut(ev_x)`, the Noohi-group Galois theory of Thm 7.2.5), which is not
formalised; `Full/Lisse/BhattScholze.lean` only states Lemmas 7.4.7 and 7.4.10. -/
structure CanonicalPointedRealization (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] where
  realization {R Ω : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E)) (rank : ℕ)
    (ell : IsUnit (ℓ : R)) (lisse : IsLisseOfRank A rank) : ContinuousPointedLisseAction E x A rank
  pullbackPath {Q R Ω Ω' : Type}
    [CommRing Q] [IsDomain Q] [IsIntegrallyClosed Q] [IsNoetherianRing Q]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    (g : Spec (.of Q) ⟶ Spec (.of R)) (x : Spec (.of Ω) ⟶ Spec (.of Q))
    (z : Spec (.of Ω') ⟶ Spec (.of R))
    (γ : finiteEtaleGeometricFiber (x ≫ g) ≅ finiteEtaleGeometricFiber z)
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E))
    (B : SheafOfModules (largeCoefficientRing (Spec (.of Q)) E))
    (d : ℕ) (ellR : IsUnit (ℓ : R)) (ellQ : IsUnit (ℓ : Q))
    (lisseA : IsLisseOfRank A d) (lisseB : IsLisseOfRank B d)
    (e : (largeCoefficientPullback E g).obj A ≅ B) :
    Nonempty (Representation.Equiv
      ((realization z A d ellR lisseA).action.comp (pullbackWithPath g x z γ))
      (realization x B d ellQ lisseB).action)

/-- `ℓ` stays invertible along a morphism of affine schemes. -/
theorem isUnit_natCast_of_spec_hom {Q R : Type} [CommRing Q] [CommRing R] (ℓ : ℕ)
    (g : Spec (.of Q) ⟶ Spec (.of R)) (h : IsUnit (ℓ : R)) : IsUnit (ℓ : Q) := by
  have := h.map (Spec.preimage g).hom
  simpa using this

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E]

/-- **`twoPullbacks`, derived.** The statement of the `twoPullbacks` field of
`Katz.PointedLisseFunctoriality`, for the realisation of a `CanonicalPointedRealization`. -/
theorem CanonicalPointedRealization.twoPullbacks (c : CanonicalPointedRealization ℓ E)
    {Q R S Ω Ω₁ Ω₂ Ω₃ Ω₄ : Type}
    [CommRing Q] [IsDomain Q] [IsIntegrallyClosed Q] [IsNoetherianRing Q]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsNoetherianRing S]
    [Field Ω] [IsAlgClosed Ω] [Field Ω₁] [IsAlgClosed Ω₁] [Field Ω₂] [IsAlgClosed Ω₂]
    [Field Ω₃] [IsAlgClosed Ω₃] [Field Ω₄] [IsAlgClosed Ω₄]
    {Y Y' : Scheme}
    (p : Spec (.of Q) ⟶ Y) (f : Y ⟶ Spec (.of R))
    (p' : Spec (.of Q) ⟶ Y') (f' : Y' ⟶ Spec (.of S))
    (x : Spec (.of Ω) ⟶ Spec (.of Q)) (y : Spec (.of Ω₁) ⟶ Y) (y' : Spec (.of Ω₂) ⟶ Y')
    (z : Spec (.of Ω₃) ⟶ Spec (.of R)) (z' : Spec (.of Ω₄) ⟶ Spec (.of S))
    (ip : finiteEtaleGeometricFiber (x ≫ p) ≅ finiteEtaleGeometricFiber y)
    (ip' : finiteEtaleGeometricFiber (x ≫ p') ≅ finiteEtaleGeometricFiber y')
    (iF : finiteEtaleGeometricFiber (y ≫ f) ≅ finiteEtaleGeometricFiber z)
    (iF' : finiteEtaleGeometricFiber (y' ≫ f') ≅ finiteEtaleGeometricFiber z')
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E))
    (B : SheafOfModules (largeCoefficientRing (Spec (.of S)) E))
    (d : ℕ) (ellR : IsUnit (ℓ : R)) (ellS : IsUnit (ℓ : S))
    (lisseA : IsLisseOfRank A d) (lisseB : IsLisseOfRank B d)
    (iso : (largeCoefficientPullback E (p ≫ f)).obj A ≅ (largeCoefficientPullback E (p' ≫ f')).obj B) :
    Nonempty (Representation.Equiv
      ((c.realization z A d ellR lisseA).action.comp
        ((pullbackWithPath f y z iF).comp (pullbackWithPath p x y ip)))
      ((c.realization z' B d ellS lisseB).action.comp
        ((pullbackWithPath f' y' z' iF').comp (pullbackWithPath p' x y' ip')))) := by
  have ellQ : IsUnit (ℓ : Q) := isUnit_natCast_of_spec_hom ℓ (p ≫ f) ellR
  have lC : IsLisseOfRank ((largeCoefficientPullback E (p ≫ f)).obj A) d :=
    pullLisse E (p ≫ f) A d lisseA
  rw [pullbackWithPath_comp, pullbackWithPath_comp]
  obtain ⟨e₁⟩ := c.pullbackPath (p ≫ f) x z (compPath p f x y z ip iF) A
    ((largeCoefficientPullback E (p ≫ f)).obj A) d ellR ellQ lisseA lC (Iso.refl _)
  obtain ⟨e₂⟩ := c.pullbackPath (p' ≫ f') x z' (compPath p' f' x y' z' ip' iF') B
    ((largeCoefficientPullback E (p ≫ f)).obj A) d ellS ellQ lisseB lC iso.symm
  exact ⟨e₁.trans e₂.symm⟩

/-- **Main construction.** `Katz.PointedLisseFunctoriality ℓ E` from the single hypothesis R1/S1,
`CanonicalPointedRealization ℓ E`; `pullLisse`, `descendLisse` and `twoPullbacks` are proved. -/
def pointedLisseFunctorialityOfCanonical (c : CanonicalPointedRealization ℓ E) :
    PointedLisseFunctoriality ℓ E where
  realization := c.realization
  pullLisse p A d h := pullLisse E p A d h
  descendLisse p _ _ A d h := descendLisse E p A d h
  twoPullbacks := c.twoPullbacks

/-- Propositional form. -/
theorem pointedLisseFunctoriality_of_canonical
    (h : Nonempty (CanonicalPointedRealization ℓ E)) :
    Nonempty (PointedLisseFunctoriality ℓ E) :=
  h.map pointedLisseFunctorialityOfCanonical

end Katz.FullLisse
