/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromy
import Ladic.FiniteEtaleNativeMonodromySurjective
import Ladic.FiniteEtaleKrullFieldFundamentalGroup
import Ladic.FiniteEtaleBaseChangeFiber
import Ladic.LaurentKummerPowerCoverGeometry
import Mathlib.Algebra.Polynomial.Laurent

/-! The geometric objects appearing in the Suzuki Gross comparison. The
descended line uses the inverse parameter; its wild point is zero on
this coordinate line. The local homomorphism is the map of finite-étale
fibre functors, composed with the Krull action. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic
open Module

abbrev multiplicativeLine (k : Type) [Field k] : Scheme :=
  Spec (.of (LaurentPolynomial k))

abbrev multiplicativeLinePoint (k K : Type) [Field k] [Field K] [Algebra k K]
    (u : Kˣ) : Spec (.of K) ⟶ multiplicativeLine k :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap k K) u))

variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
    [IsAlgClosed Ω]

private abbrev fieldPoint : Spec (.of Ω) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K Ω))

abbrev descendedPoint (u : Kˣ) : Spec (.of Ω) ⟶ multiplicativeLine k :=
  fieldPoint ≫ multiplicativeLinePoint k K u

/-- Inertia uses the map to the finite-étale geometric group of the
Laurent coordinate line, with the field automorphism action on each fibre. -/
def nativeInertia (u : Kˣ) :
    (Ω ≃ₐ[K] Ω) →* FiniteEtaleFundamentalGroup (descendedPoint (k := k) (Ω := Ω) u) :=
  (finiteEtaleBaseChangeFundamentalGroupMap (multiplicativeLinePoint k K u) fieldPoint).comp
    (finiteEtaleKrullFieldFundamentalGroupMap (k := K) (Ω := Ω))

section FiniteCover
variable (n : ℕ) (u : Kˣ)
  (Y : FiniteEtaleOver (multiplicativeLine k))
  (action : G n →* Aut Y)
  (p : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y)
  (regular : Function.Bijective (fun g : G n =>
    (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).map (action g).hom p))

/-- Gross's geometric quotient is the monodromy of its regular
finite-étale fibre, using the identified Suzuki deck action. -/
def nativeGrossQuotient :
    FiniteEtaleFundamentalGroup (descendedPoint (k := k) (Ω := Ω) u) →* G n :=
  torsorFiberMonodromy (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)) Y action p regular

theorem nativeGrossQuotient_surjective [ConnectedSpace Y.left] [IsNoetherian Y.left] :
    Function.Surjective (nativeGrossQuotient n u Y action p regular) :=
  finiteEtaleConnected_nativeTorsorMonodromy_surjective
    (descendedPoint (k := k) (Ω := Ω) u) Y action p regular

/-- At the selected Gross point the inertia quotient is trivial exactly when
the automorphism fixes the lift to the finite cover. -/
theorem nativeGrossQuotient_eq_one_iff (σ : Ω ≃ₐ[K] Ω) :
    nativeGrossQuotient n u Y action p regular (nativeInertia (k := k) u σ) = 1 ↔
      (krullFieldSpecIso σ).hom ≫ p.val = p.val := by
  let ξ := descendedPoint (k := k) (Ω := Ω) u
  let F := finiteEtaleGeometricFiber ξ
  let ι := torsorFiberEquiv F Y action p regular
  have hp : ι 1 = p := by
    change F.map (action 1).hom p = p
    rw [map_one]
    change F.map (𝟙 Y) p = p
    rw [F.map_id]
    rfl
  have hσ : nativeInertia (k := k) u σ = finiteEtaleFiberPrecompose ξ (krullFieldSpecIso σ)
      (by rw [show ξ = fieldPoint ≫ multiplicativeLinePoint k K u from rfl,
        ← Category.assoc, krullFieldSpecIso_base]) :=
    finiteEtaleBaseChangeFundamentalGroupMap_precompose _ _ _ (krullFieldSpecIso_base σ)
  rw [hσ]
  change (ι.symm ((finiteEtaleFiberPrecompose ξ (krullFieldSpecIso σ) _).hom.app Y p))⁻¹ = 1 ↔ _
  rw [inv_eq_one, ← hp, Equiv.symm_apply_eq]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

set_option backward.isDefEq.respectTransparency false in
/-- A completed field factor of the Gross fibre identifies the kernel of
local monodromy with the subgroup fixing its embedding into the geometric
field. The component inclusion is a monomorphism. -/
theorem nativeGrossQuotient_eq_one_iff_field {L : Type} [Field L] [Algebra K L]
    (a : L →ₐ[K] Ω)
    (z : Spec (.of L) ⟶ pullback Y.hom (multiplicativeLinePoint k K u))
    [Mono z]
    (lift : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ z ≫
      pullback.fst Y.hom (multiplicativeLinePoint k K u) = p.val)
    (base : z ≫ pullback.snd Y.hom (multiplicativeLinePoint k K u) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (σ : Ω ≃ₐ[K] Ω) :
    nativeGrossQuotient n u Y action p regular (nativeInertia (k := k) u σ) = 1 ↔
      ∀ x, σ (a x) = a x := by
  rw [nativeGrossQuotient_eq_one_iff]
  let f := Spec.map (CommRingCat.ofHom a.toRingHom)
  have hf : f ≫ z ≫ pullback.snd Y.hom (multiplicativeLinePoint k K u) = fieldPoint := by
    rw [base, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext a.comp_algebraMap)
  have hlift : f ≫ z ≫ pullback.fst Y.hom (multiplicativeLinePoint k K u) = p.val := lift
  let π := pullback.fst Y.hom (multiplicativeLinePoint k K u)
  have hπ : (f ≫ z) ≫ π = p.val := (Category.assoc _ _ _).trans hlift
  have hh : (krullFieldSpecIso σ).hom ≫ (f ≫ z) = f ≫ z ↔
      (krullFieldSpecIso σ).hom ≫ p.val = p.val := by
    constructor
    · intro e
      rw [← hπ, ← Category.assoc, e]
    · intro e
      apply pullback.hom_ext
      · change ((krullFieldSpecIso σ).hom ≫ (f ≫ z)) ≫ π = (f ≫ z) ≫ π
        rw [Category.assoc, hπ]
        exact e
      · rw [Category.assoc, Category.assoc, hf, krullFieldSpecIso_base]
  rw [← hh, ← Category.assoc, cancel_mono]
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) =
    Spec.map (CommRingCat.ofHom a.toRingHom) ↔ _
  rw [← Spec.map_comp]
  constructor
  · intro e
    have h := Spec.map_injective e
    exact fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x
  · intro e
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e))

end FiniteCover

/-- An embedded completed field determines its restriction kernel, without
choosing a common presentation or the same labels for its automorphisms. -/
theorem fixesEmbedding_iff_of_fieldRange
    {M₁ M₂ : Type} [Field M₁] [Field M₂] [Algebra K M₁] [Algebra K M₂]
    (a : M₁ →ₐ[K] Ω) (b : M₂ →ₐ[K] Ω)
    (same : a.fieldRange = b.fieldRange) (σ : Ω ≃ₐ[K] Ω) :
    (∀ x, σ (a x) = a x) ↔ (∀ y, σ (b y) = b y) := by
  constructor
  · intro ha y
    have hy : b y ∈ a.fieldRange := by
      rw [same]
      exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    rw [← hx]
    exact ha x
  · intro hb x
    have hx : a x ∈ b.fieldRange := by
      rw [← same]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    exact hb y

/-- The Kummer cover of degree `e n` on the Laurent coordinate line. The
finite étale proof comes from the universal root algebra. -/
def kummerCover (k : Type) [Field k] [CharP k 2] (n : ℕ) :
    FiniteEtaleOver (multiplicativeLine k) := by
  have hm : IsUnit (e n : LaurentPolynomial k) := by
    have hne : (e n : k) ≠ 0 := by
      intro hzero
      have he := (CharP.cast_eq_zero_iff k 2 (e n)).mp hzero
      exact ((e_odd n).not_two_dvd_nat he)
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hne).map (algebraMap k (LaurentPolynomial k))
  exact MorphismProperty.Over.mk ⊤ (laurentPowerSchemeMap k (e n))
    ⟨laurentPowerSchemeMap_finite k _ (e_pos n),
      laurentPowerSchemeMap_etale k _ (e_pos n) hm⟩

/-- The cyclic deck quotient is formed on the finite-étale Kummer fibre.
Choosing a primitive root identifies its deck group with a cyclic group
of order `e n`. -/
def nativeKummerQuotient [CharP k 2] (n : ℕ) (u : Kˣ)
    (action : Multiplicative (ZMod (e n)) →* Aut (kummerCover k n))
    (p : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj
      (kummerCover k n))
    (regular : Function.Bijective (fun c : Multiplicative (ZMod (e n)) =>
      (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).map (action c).hom p)) :
    FiniteEtaleFundamentalGroup (descendedPoint (k := k) (Ω := Ω) u) →*
      Multiplicative (ZMod (e n)) :=
  torsorFiberMonodromy _ (kummerCover k n) action p regular

section Application
variable [CharP k 2] (n : ℕ) (u : Kˣ)
local notation "Γ" => FiniteEtaleFundamentalGroup (descendedPoint (k := k) (Ω := Ω) u)

variable (I : Subgroup (Ω ≃ₐ[K] Ω))
abbrev chartInertiaToGeometric : I →* Γ := (nativeInertia (k := k) u).comp I.subtype

/-- For the finite-étale geometric group on the comparison line, the
image of the Katz representation is the concrete Suzuki group. The
infinite local intertwiner and equality of local restriction kernels are
both derived. The geometric inputs are the two specified field factors,
the Gross Borel and tame ramification, and the physical rigidity of the
Kummer-pulled-back Airy system. -/
theorem nativeGeometricImage
    (hn : 1 ≤ n) {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (table : BorelDegreeBound n E) (exceptional : ExceptionalCharacters n E)
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (r : Representation E Γ V)
    [Representation.IsIrreducible (r.comp (chartInertiaToGeometric u I))]
    (rank : finrank E V = D n)
    (b : I →* B n) (kernelFixes : b.ker ≤ (r.comp (chartInertiaToGeometric u I)).ker)
    {M L : Type} [Field M] [Field L] [Algebra K M] [Algebra K L]
    (a : M →ₐ[K] Ω) (aGross : L →ₐ[K] Ω) (sameField : a.fieldRange = aGross.fieldRange)
    (chartKernel : ∀ σ : I, b σ = 1 ↔ ∀ x, σ.val (a x) = a x)
    (Y : FiniteEtaleOver (multiplicativeLine k)) [ConnectedSpace Y.left] [IsNoetherian Y.left]
    (action : G n →* Aut Y)
    (p : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y)
    (regular : Function.Bijective (fun g : G n =>
      (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).map (action g).hom p))
    (z : Spec (.of L) ⟶ pullback Y.hom (multiplicativeLinePoint k K u)) [Mono z]
    (lift : Spec.map (CommRingCat.ofHom aGross.toRingHom) ≫ z ≫
      pullback.fst Y.hom (multiplicativeLinePoint k K u) = p.val)
    (base : z ≫ pullback.snd Y.hom (multiplicativeLinePoint k K u) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (grossBorel : ((nativeGrossQuotient n u Y action p regular).comp
      (chartInertiaToGeometric u I)).range = (borelToSuzuki n).range)
    (tameDeckAction : Multiplicative (ZMod (e n)) →* Aut (kummerCover k n))
    (q : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj (kummerCover k n))
    (kummerRegular : Function.Bijective (fun c : Multiplicative (ZMod (e n)) =>
      (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).map (tameDeckAction c).hom q))
    {I0 : Type} [Group I0] (iZero : I0 →* Γ) :
    letI : NeZero (e n) := ⟨(e_pos n).ne'⟩
    let deck := nativeKummerQuotient n u tameDeckAction q kummerRegular
    let gross := nativeGrossQuotient n u Y action p regular
    (∀ τ : (deck.comp iZero).ker, gross (iZero τ.val) = 1) →
    Function.Surjective (deck.comp (chartInertiaToGeometric u I)) →
    AiryPhysicalRigidity (n := n) iZero (chartInertiaToGeometric u I) deck r gross →
    Nonempty (r.toHomUnits.range ≃* G n) := by
  dsimp only
  intro zeroGross deckInfSurj rigid
  letI : NeZero (e n) := ⟨(e_pos n).ne'⟩
  let g := nativeGrossQuotient n u Y action p regular
  let iInf := chartInertiaToGeometric (k := k) u I
  have matched : b.ker = (g.comp iInf).ker := by
    ext σ
    change b σ = 1 ↔ g (nativeInertia (k := k) u σ.val) = 1
    rw [chartKernel, nativeGrossQuotient_eq_one_iff_field n u Y action p regular aGross z lift base]
    exact fixesEmbedding_iff_of_fieldRange a aGross sameField σ.val
  apply geometricImage_of_matchedField iZero iInf _ hn table exceptional r rank b kernelFixes g
    (nativeGrossQuotient_surjective n u Y action p regular) matched grossBorel zeroGross deckInfSurj
  · rw [Fintype.card_multiplicative, ZMod.card]
  · exact rigid

end Application
end Suzuki.GrossMonodromy
