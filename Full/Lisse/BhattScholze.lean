/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PointedLisseFunctoriality
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Bhatt–Scholze, Lemmas 7.4.7 and 7.4.10, stated in the library's language

B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201;
arXiv:1309.1198. Section 7.4 ("Fundamental groups") assumes throughout that `X` is locally
topologically noetherian and connected and fixes a geometric point `x`, with
`ev_x : Loc_X → Set`, `F ↦ F_x`.

* Def. 7.4.2: `π₁^proét(X, x) := Aut(ev_x)`, topologised by the compact-open topology on `Aut(S)`
  for every set `S`.
* **Lemma 7.4.7.** For a local field `E`, there is an equivalence of categories
  `Rep_{E,cont}(π₁^proét(X, x)) ≃ Loc_X(E)`.
* **Lemma 7.4.10.** If `X` is geometrically unibranch, then `π₁^proét(X, x) ≃ π₁^ét(X, x)`.

How the statements are rendered here.

* `Loc_X` (locally constant sheaves of sets) is replaced by `Cov_X`, the category of *geometric
  coverings* (B–S Def. 7.3.1(3): étale `X`-schemes satisfying the valuative criterion of
  properness), which B–S Lemma 7.3.9 proves equal to `Loc_X` as subcategories of `Shv(X_proét)`.
  On a representable étale `Y`, `ev_x(Y)` is the set of `X`-lifts of `x` to `Y`. So
  `ProetaleFundamentalGroup x := Aut` of that fibre functor on `Cov_X` (B–S Def. 7.4.2 via 7.3.9).
  The valuative criterion is Mathlib's `AlgebraicGeometry.ValuativeCriterion` (existence and
  uniqueness of lifts over valuation rings).
* The topology is the compact-open topology on each `Aut(F(Y))`, i.e. pointwise convergence on
  the discrete fibres (`compactOpenAutTopology`).
* `Loc_X(E)` (B–S Def. 6.8.3: sheaves of `E_X`-modules on `X_proét`, locally free of finite rank)
  is `LocE X E`: modules over the library's `largeCoefficientRing X E` (`U ↦ C(U, E)`, B–S's `E_X`)
  that are, on some pro-étale cover, finite free of some (possibly varying) finite rank.
* `Rep_{E,cont}(G)` is `RepCont E G`: `E`-linear actions on finite-dimensional `E`-vector spaces
  whose matrix coefficients `g ↦ φ(ρ(g)v)` are continuous.
* `π₁^ét(X, x)` is the library's `Ladic.FiniteEtaleFundamentalGroup x` (`Aut` of the fibre functor
  on finite étale `X`-schemes, SGA 1 V), with the same compact-open topology (on finite fibres it
  is the library's `fiberFunctorAutomorphismTopology`). The map in 7.4.10 is restriction along the
  inclusion `FÉt_X ⊂ Cov_X` (finite ⇒ proper ⇒ valuative criterion).

Specialisations (each a special case of the published hypothesis, never a strengthening):
7.4.7 is stated for locally noetherian (⇒ locally topologically noetherian) connected `X`;
7.4.10 for `X = Spec R`, `R` a noetherian integrally closed domain (connected, topologically
noetherian, and normal ⇒ geometrically unibranch), the only case the paper uses.

Neither statement mentions pullbacks, paths, or the action of `Aut(Ω/κ(x))`; see
`Full/Lisse/Reduction.lean` (`CanonicalPointedRealization`) for why `PointedLisseFunctoriality`
cannot be derived from them alone.
-/

noncomputable section
namespace Katz.FullLisse.BhattScholze
open CategoryTheory AlgebraicGeometry
open scoped Padic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u w v₁ v₂

/-- B–S Def. 7.3.1(3): geometric coverings are étale and satisfy the valuative criterion of
properness. -/
def geometricCoveringProperty : MorphismProperty Scheme.{u} :=
  fun _ _ f => Etale f ∧ ValuativeCriterion f

/-- `Cov_X`. -/
abbrev GeometricCoveringOver (X : Scheme.{u}) :=
  MorphismProperty.Over geometricCoveringProperty ⊤ X

/-- The fibre functor `ev_x` on `Cov_X`: `X`-lifts of the geometric point. -/
def geometricCoveringFiber {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ X) : GeometricCoveringOver X ⥤ Type u where
  obj Y := {p : Spec (.of Ω) ⟶ Y.left // p ≫ Y.hom = ξ}
  map f := TypeCat.ofHom (fun p => ⟨p.val ≫ f.hom.left, by
    rw [Category.assoc, MorphismProperty.Over.w f]
    exact p.property⟩)
  map_id Y := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change p.val ≫ 𝟙 Y.left = p.val
    exact Category.comp_id _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change p.val ≫ (f.hom.left ≫ g.hom.left) = (p.val ≫ f.hom.left) ≫ g.hom.left
    exact (Category.assoc _ _ _).symm

/-- B–S Def. 7.4.2 (via Lemma 7.3.9, `Loc_X = Cov_X`): `π₁^proét(X, x) = Aut(ev_x)`. -/
abbrev ProetaleFundamentalGroup {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ X) := Aut (geometricCoveringFiber ξ)

/-- The compact-open topology of B–S Def. 7.2.1/7.4.2: `Aut(F)` carries the topology induced
from `∏_Y Map(F(Y), F(Y))`, each with the compact-open (= pointwise, the fibres being discrete)
topology. -/
abbrev compactOpenAutTopology {C : Type v₁} [Category.{v₂} C] (F : C ⥤ Type w) :
    TopologicalSpace (Aut F) :=
  letI : ∀ Y : C, TopologicalSpace (F.obj Y) := fun _ => ⊥
  TopologicalSpace.induced (fun σ : Aut F => fun (Y : C) (p : F.obj Y) => σ.hom.app Y p)
    inferInstance

theorem valuativeCriterion_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] :
    ValuativeCriterion f := by
  have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f := by
    rw [← IsProper.eq_valuativeCriterion]
    infer_instance
  exact h.1.1.1

/-- `FÉt_X ⊂ Cov_X`. -/
def finiteEtaleToGeometricCovering (X : Scheme.{u}) :
    Ladic.FiniteEtaleOver X ⥤ GeometricCoveringOver X :=
  MorphismProperty.Over.changeProp X (fun _ _ f hf => by
    obtain ⟨h₁, h₂⟩ := hf
    exact ⟨h₂, valuativeCriterion_of_isFinite f⟩) le_rfl

/-- The fibre functor on `Cov_X` restricts to the library's finite étale fibre functor. -/
def finiteEtaleFiberCompat {X : Scheme.{u}} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) :
    finiteEtaleToGeometricCovering X ⋙ geometricCoveringFiber ξ ≅
      Ladic.finiteEtaleGeometricFiber ξ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The canonical map `π₁^proét(X, x) → π₁^ét(X, x)` (restriction to finite étale covers). -/
def proetaleToEtale {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) : ProetaleFundamentalGroup ξ →* Ladic.FiniteEtaleFundamentalGroup ξ :=
  (Aut.autMulEquivOfIso (finiteEtaleFiberCompat ξ)).toMonoidHom.comp
    (Functor.mapAut (geometricCoveringFiber ξ)
      ((Functor.whiskeringLeft _ _ (Type u)).obj (finiteEtaleToGeometricCovering X)))

/-- **Bhatt–Scholze, Lemma 7.4.10** (arXiv:1309.1198v2, §7.4), for `X = Spec R` with `R` a
noetherian integrally closed domain (a special case: such `X` is connected, topologically
noetherian and geometrically unibranch). *If `X` is geometrically unibranch, then
`π₁^proét(X, x) ≃ π₁^ét(X, x)`*: the restriction map is a homeomorphic group isomorphism. -/
def Lemma_7_4_10 : Prop :=
  ∀ {R Ω : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R)),
    @IsHomeomorph _ _ (compactOpenAutTopology _) (compactOpenAutTopology _) (proetaleToEtale x)

/-- `Loc_X(E)` membership (B–S Def. 6.8.3): locally free of finite rank on `X_proét`. -/
def IsLocallyFreeOfFiniteRank {X : Scheme.{u}} {R : Sheaf (Scheme.ProEt.topology X) RingCat.{v₁}}
    (M : SheafOfModules.{v₁} R) : Prop :=
  ∃ (I : Type (u + 1)) (U : I → X.ProEt) (n : I → ℕ), (Scheme.ProEt.topology X).CoversTop U ∧
    ∀ i, Nonempty (M.over (U i) ≅ Ladic.finiteFree (R.over (U i)) (n i))

/-- `Loc_X(E)` (B–S Def. 6.8.3), a full subcategory of sheaves of `E_X`-modules. -/
abbrev LocE (X : Scheme.{u}) (E : Type u) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] :=
  ObjectProperty.FullSubcategory
    (IsLocallyFreeOfFiniteRank (R := Ladic.largeCoefficientRing X E))

/-- Continuous finite-dimensional representations. -/
def IsContinuousFDRep (E : Type) [Field E] [TopologicalSpace E] (G : Type w) [Monoid G]
    [TopologicalSpace G] (A : Action (ModuleCat.{0} E) G) : Prop :=
  FiniteDimensional E A.V ∧
    ∀ (v : A.V) (φ : Module.Dual E A.V), Continuous (fun g : G => φ ((A.ρ g).hom v))

/-- `Rep_{E,cont}(G)`. -/
abbrev RepCont (E : Type) [Field E] [TopologicalSpace E] (G : Type w) [Monoid G]
    [TopologicalSpace G] :=
  ObjectProperty.FullSubcategory (IsContinuousFDRep E G)

/-- **Bhatt–Scholze, Lemma 7.4.7** (arXiv:1309.1198v2, §7.4), for locally noetherian (a special
case of locally topologically noetherian) connected `X` and `E` a finite extension of `ℚ_ℓ`.
*For a local field `E`, there is an equivalence of categories
`Rep_{E,cont}(π₁^proét(X, x)) ≃ Loc_X(E)`.* -/
def Lemma_7_4_7 (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] : Prop :=
  ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] [ConnectedSpace X] {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X),
    Nonempty (@RepCont E _ _ (ProetaleFundamentalGroup x) _ (compactOpenAutTopology _) ≌ LocE X E)

end Katz.FullLisse.BhattScholze
