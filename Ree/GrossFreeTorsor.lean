/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossFreeEtale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

@[expose] public noncomputable section

/-! The global torsor identity for the free Ree quotient. Restrict the curve
automorphisms to the free source U and construct the action graphs U → U
×_V U. These are open immersions because they are sections of an étale
morphism. Their images are disjoint by the already proved
scheme-theoretic freeness, and cover by the explicit orbit splitting of
every pointed fiber. Consequently the canonical map
  ∐ (g : ReeMatrixGroup n), U → U ×_V U, (g,x) ↦ (g x,x)
is an isomorphism. The coproduct is the constant finite Ree group times U.

The arguments are standard finite étale geometry.
-/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

/-- An algebra character of a finite product of copies of its scalar
field is one of the coordinate evaluations. -/
private theorem field_pi_character_eq_eval {K ι : Type*} [Field K] [Finite ι]
    (χ : (ι → K) →ₐ[K] K) : ∃ i, χ = Pi.evalAlgHom K (fun _ : ι => K) i := by
  let p : PrimeSpectrum (ι → K) :=
    PrimeSpectrum.comap χ.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨i, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq p
  have hq0 : q = ⟨⊥, Ideal.isPrime_bot⟩ := Subsingleton.elim _ _
  refine ⟨i, ?_⟩
  ext x
  have hx : x - algebraMap K (ι → K) (x i) ∈ p.asIdeal := by
    rw [← hq, hq0]
    change x i - x i ∈ (⊥ : Ideal K)
    simp
  change χ (x - algebraMap K (ι → K) (x i)) = 0 at hx
  change χ x = x i
  exact sub_eq_zero.mp (by simpa using hx)

set_option backward.isDefEq.respectTransparency false in
/-- The orbit sections exhaust all sections of the pointed fiber, as a
consequence of the proved coordinate-algebra splitting. -/
theorem reePointedFiber_section_exists (n : ℕ) (K : Type) [Field K]
    (p : Spec (.of K) ⟶ (reeFreeSourceOpen n).toScheme)
    (s : Spec (.of K) ⟶ reePointedFiber n K p)
    (hs : s ≫ reePointedFiberCover n K p = 𝟙 _) :
    ∃ g, s = reePointedFiberOrbit n K p g := by
  let χ : reePointedFiberRing n K p →ₐ[K] K :=
    { toRingHom := (s.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
      commutes' c := by
        have he : (Scheme.ΓSpecIso (.of K)).inv ≫
            (reePointedFiberCover n K p).appTop ≫
            s.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop_assoc, hs]
          simp
        exact congrArg (fun t : CommRingCat.of K ⟶ CommRingCat.of K => t c) he }
  let e := reePointedFiberSplit n K p
  obtain ⟨g, hg⟩ := field_pi_character_eq_eval (χ.comp e.symm.toAlgHom)
  have hχ : χ = reePointedFiberCharacter n K p g := by
    ext x
    have hx := DFunLike.congr_fun hg (e x)
    have hx' : χ x = (e x) g := by
      change χ (e.symm (e x)) = (e x) g at hx
      simpa only [AlgEquiv.symm_apply_apply] using hx
    exact hx'
  refine ⟨g, ?_⟩
  apply ext_of_isAffine
  apply (cancel_mono (Scheme.ΓSpecIso (.of K)).hom).mp
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom hχ

/-- Restrict the Ree automorphism to the inverse image of the free base
open. -/
def reeFreeActionHom (n : ℕ) (g : ReeMatrixGroup n) :
    (reeFreeSourceOpen n).toScheme ⟶ (reeFreeSourceOpen n).toScheme :=
  IsOpenImmersion.lift (reeFreeSourceOpen n).ι
    ((reeFreeSourceOpen n).ι ≫ (matrixCurveAction n g).hom) (by
      rintro z ⟨x, rfl⟩
      refine ⟨⟨_, ?_⟩, rfl⟩
      change reeQuotientCurve n (((reeFreeSourceOpen n).ι ≫
        (matrixCurveAction n g).hom) x) ∈ reeFreeBaseOpen n
      rw [← Scheme.Hom.comp_apply, Category.assoc, reeQuotientCurve_invariant]
      exact x.property)

@[reassoc (attr := simp)]
theorem reeFreeActionHom_fac (n : ℕ) (g : ReeMatrixGroup n) :
    reeFreeActionHom n g ≫ (reeFreeSourceOpen n).ι =
      (reeFreeSourceOpen n).ι ≫ (matrixCurveAction n g).hom :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem reeFreeActionHom_cover (n : ℕ) (g : ReeMatrixGroup n) :
    reeFreeActionHom n g ≫ reeFreeCover n = reeFreeCover n := by
  apply (cancel_mono (reeFreeBaseOpen n).ι).mp
  rw [Category.assoc, show reeFreeCover n ≫ (reeFreeBaseOpen n).ι =
    (reeFreeSourceOpen n).ι ≫ reeQuotientCurve n from morphismRestrict_ι _ _]
  rw [← Category.assoc, reeFreeActionHom_fac, Category.assoc, reeQuotientCurve_invariant]

/-- The convention agrees with the `Aut` multiplication: the
homomorphism for `g*h` applies `h` first and then `g`. -/
theorem reeFreeActionHom_mul (n : ℕ) (g h : ReeMatrixGroup n) :
    reeFreeActionHom n (g * h) = reeFreeActionHom n h ≫ reeFreeActionHom n g := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  simp only [Category.assoc, reeFreeActionHom_fac, reeFreeActionHom_fac_assoc, map_mul] <;> rfl

@[simp]
theorem reeFreeActionHom_one (n : ℕ) : reeFreeActionHom n 1 = 𝟙 _ := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  simp only [reeFreeActionHom_fac, map_one, Category.id_comp]
  change (reeFreeSourceOpen n).ι ≫ 𝟙 _ = _
  exact Category.comp_id _

def reeFreeAction (n : ℕ) (g : ReeMatrixGroup n) :
    (reeFreeSourceOpen n).toScheme ≅ (reeFreeSourceOpen n).toScheme where
  hom := reeFreeActionHom n g
  inv := reeFreeActionHom n g⁻¹
  hom_inv_id := by rw [← reeFreeActionHom_mul, inv_mul_cancel, reeFreeActionHom_one]
  inv_hom_id := by rw [← reeFreeActionHom_mul, mul_inv_cancel, reeFreeActionHom_one]

/-- The full Ree action on the free source, with its group law. -/
def reeFreeMatrixCurveAction (n : ℕ) :
    ReeMatrixGroup n →* Aut (reeFreeSourceOpen n).toScheme where
  toFun := reeFreeAction n
  map_one' := by
    apply Iso.ext
    exact reeFreeActionHom_one n
  map_mul' g h := by
    apply Iso.ext
    exact reeFreeActionHom_mul n g h

/-- Two field-valued points in the same free fiber differ by a Ree
automorphism. This transitivity is derived, not hypothesized. -/
theorem reeFreeAction_fieldPoint_transitive (n : ℕ) (K : Type) [Field K]
    (p r : Spec (.of K) ⟶ (reeFreeSourceOpen n).toScheme)
    (h : r ≫ reeFreeCover n = p ≫ reeFreeCover n) :
    ∃ g, r = p ≫ reeFreeActionHom n g := by
  have hp : (r ≫ (reeFreeSourceOpen n).ι) ≫ reeQuotientCurve n =
      reePointedBasePoint n K p := by
    have hh := congrArg (fun t => t ≫ (reeFreeBaseOpen n).ι) h
    simpa only [reeFreeCover, Category.assoc, morphismRestrict_ι,
      reeFreeSourceOpen, reePointedBasePoint] using hh
  let s : Spec (.of K) ⟶ reePointedFiber n K p :=
    pullback.lift (r ≫ (reeFreeSourceOpen n).ι) (𝟙 _) (by simpa using hp)
  obtain ⟨g, hg⟩ := reePointedFiber_section_exists n K p s (by
    exact pullback.lift_snd _ _ _)
  refine ⟨g, (cancel_mono (reeFreeSourceOpen n).ι).mp ?_⟩
  have hh := congrArg (fun t => t ≫ pullback.fst (reeQuotientCurve n)
    (reePointedBasePoint n K p)) hg
  simpa only [s, reePointedFiberOrbit, pullback.lift_fst,
    Category.assoc, reeFreeActionHom_fac] using hh

def reeFreeRelation (n : ℕ) : Scheme := pullback (reeFreeCover n) (reeFreeCover n)

/-- The graph `x ↦ (g x,x)` in the relation scheme. -/
def reeFreeActionGraph (n : ℕ) (g : ReeMatrixGroup n) :
    (reeFreeSourceOpen n).toScheme ⟶ reeFreeRelation n :=
  pullback.lift (reeFreeActionHom n g) (𝟙 _) (by simp)

@[reassoc (attr := simp)]
theorem reeFreeActionGraph_fst (n : ℕ) (g : ReeMatrixGroup n) :
    reeFreeActionGraph n g ≫ pullback.fst (reeFreeCover n) (reeFreeCover n) =
      reeFreeActionHom n g := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem reeFreeActionGraph_snd (n : ℕ) (g : ReeMatrixGroup n) :
    reeFreeActionGraph n g ≫ pullback.snd (reeFreeCover n) (reeFreeCover n) = 𝟙 _ :=
  pullback.lift_snd _ _ _

instance reeFreeActionGraph_mono (n : ℕ) (g : ReeMatrixGroup n) :
    Mono (reeFreeActionGraph n g) := mono_of_mono_fac (reeFreeActionGraph_snd n g)

set_option backward.isDefEq.respectTransparency false in
instance reeFreeActionGraph_openImmersion (n : ℕ) (g : ReeMatrixGroup n) :
    IsOpenImmersion (reeFreeActionGraph n g) := by
  haveI : Etale (reeFreeActionGraph n g ≫
      pullback.snd (reeFreeCover n) (reeFreeCover n)) := by
    rw [reeFreeActionGraph_snd]
    infer_instance
  haveI : Etale (reeFreeActionGraph n g) :=
    Etale.of_comp _ (pullback.snd (reeFreeCover n) (reeFreeCover n))
  exact IsOpenImmersion.of_flat_of_mono _

private theorem reeFreeActionHom_free (n : ℕ) {T : Scheme} [Nonempty T]
    (p : T ⟶ (reeFreeSourceOpen n).toScheme) (g h : ReeMatrixGroup n)
    (he : p ≫ reeFreeActionHom n g = p ≫ reeFreeActionHom n h) : g = h := by
  have he' : (p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n g).hom =
      (p ≫ (reeFreeSourceOpen n).ι) ≫ (matrixCurveAction n h).hom := by
    simpa only [Category.assoc, reeFreeActionHom_fac] using
      congrArg (fun t => t ≫ (reeFreeSourceOpen n).ι) he
  have hh : h⁻¹ * g = 1 := reeFreeCover_no_fixed_testPoint n p (h⁻¹ * g) (by
    rw [map_mul, map_inv]
    change (p ≫ (reeFreeSourceOpen n).ι) ≫
      ((matrixCurveAction n g).hom ≫ (matrixCurveAction n h).inv) = _
    rw [← Category.assoc, he', Category.assoc, Iso.hom_inv_id, Category.comp_id])
  exact (inv_mul_eq_one.mp hh).symm

set_option backward.isDefEq.respectTransparency false in
/-- Distinct action graphs are disjoint as open subschemes. The
residue-field map at a hypothetical intersection lifts to each open
graph, giving a forbidden fixed test point. -/
theorem reeFreeActionGraph_disjoint (n : ℕ) :
    Pairwise (fun g h : ReeMatrixGroup n =>
      Disjoint (Set.range (reeFreeActionGraph n g)) (Set.range (reeFreeActionGraph n h))) := by
  intro g h hne
  apply Set.disjoint_left.mpr
  intro z hzg hzh
  let K : Type := (reeFreeRelation n).residueField z
  let q : Spec (.of K) ⟶ reeFreeRelation n := (reeFreeRelation n).fromSpecResidueField z
  let p := q ≫ pullback.snd (reeFreeCover n) (reeFreeCover n)
  have factor (a : ReeMatrixGroup n) (ha : z ∈ Set.range (reeFreeActionGraph n a)) :
      p ≫ reeFreeActionGraph n a = q := by
    have hr : Set.range q ⊆ Set.range (reeFreeActionGraph n a) := by
      rintro _ ⟨t, rfl⟩
      have ht : q t = z := Scheme.fromSpecResidueField_apply _ _
      rw [ht]
      exact ha
    let l := IsOpenImmersion.lift (reeFreeActionGraph n a) q hr
    have hl : l ≫ reeFreeActionGraph n a = q := IsOpenImmersion.lift_fac _ _ _
    have hlp : l = p := by
      have he := congrArg (fun t => t ≫
        pullback.snd (reeFreeCover n) (reeFreeCover n)) hl
      simpa only [Category.assoc, reeFreeActionGraph_snd, Category.comp_id] using he
    rw [← hlp]
    exact hl
  have he : p ≫ reeFreeActionHom n g = p ≫ reeFreeActionHom n h := by
    have hh := congrArg (fun t => t ≫
      pullback.fst (reeFreeCover n) (reeFreeCover n)) ((factor g hzg).trans (factor h hzh).symm)
    simpa only [Category.assoc, reeFreeActionGraph_fst] using hh
  exact hne (reeFreeActionHom_free n p g h he)

/-- The source of the torsor map, the constant Ree group times the free
curve, expressed as its canonical disjoint union. -/
def reeFreeTorsorSource (n : ℕ) : Scheme :=
  ∐ (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme)

def reeFreeTorsorMap (n : ℕ) : reeFreeTorsorSource n ⟶ reeFreeRelation n :=
  Sigma.desc (reeFreeActionGraph n)

@[reassoc (attr := simp)]
theorem reeFreeTorsorMap_component (n : ℕ) (g : ReeMatrixGroup n) :
    Sigma.ι (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme) g ≫
      reeFreeTorsorMap n = reeFreeActionGraph n g :=
  Sigma.ι_desc _ _

instance reeFreeTorsorMap_openImmersion (n : ℕ) : IsOpenImmersion (reeFreeTorsorMap n) :=
  isOpenImmersion_sigmaDesc _ _ (reeFreeActionGraph_disjoint n)

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the relation lies in an action graph. Use its own
residue field; no algebraic closure or rationality assumption is
required. -/
instance reeFreeTorsorMap_surjective (n : ℕ) : Surjective (reeFreeTorsorMap n) := by
  constructor
  intro z
  let K : Type := (reeFreeRelation n).residueField z
  let q : Spec (.of K) ⟶ reeFreeRelation n := (reeFreeRelation n).fromSpecResidueField z
  let p := q ≫ pullback.snd (reeFreeCover n) (reeFreeCover n)
  let r := q ≫ pullback.fst (reeFreeCover n) (reeFreeCover n)
  have hr : r ≫ reeFreeCover n = p ≫ reeFreeCover n := by
    simpa only [p, r, Category.assoc] using
      congrArg (fun t => q ≫ t) (pullback.condition (f := reeFreeCover n) (g := reeFreeCover n))
  obtain ⟨g, hg⟩ := reeFreeAction_fieldPoint_transitive n K p r hr
  have hq : q = p ≫ reeFreeActionGraph n g := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, reeFreeActionGraph_fst] using hg
    · simp only [Category.assoc, reeFreeActionGraph_snd, Category.comp_id] <;> rfl
  refine ⟨Sigma.ι (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme) g
    (p (IsLocalRing.closedPoint K)), ?_⟩
  have hm : (p ≫ Sigma.ι (fun _ : ReeMatrixGroup n =>
      (reeFreeSourceOpen n).toScheme) g) ≫ reeFreeTorsorMap n = q := by
    rw [Category.assoc, reeFreeTorsorMap_component]
    exact hq.symm
  exact (congrArg (fun t => t (IsLocalRing.closedPoint K)) hm).trans
    (Scheme.fromSpecResidueField_apply _ _)

instance reeFreeTorsorMap_isIso (n : ℕ) : IsIso (reeFreeTorsorMap n) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr (reeFreeTorsorMap n).surjective

/-- The global Ree torsor identity over the free base. Its forward map
on the `g` component is exactly `x ↦ (g x,x)`. -/
def reeFreeTorsorIso (n : ℕ) : reeFreeTorsorSource n ≅ reeFreeRelation n :=
  asIso (reeFreeTorsorMap n)

@[reassoc (attr := simp)]
theorem reeFreeTorsorIso_component (n : ℕ) (g : ReeMatrixGroup n) :
    Sigma.ι (fun _ : ReeMatrixGroup n => (reeFreeSourceOpen n).toScheme) g ≫
      (reeFreeTorsorIso n).hom = reeFreeActionGraph n g :=
  reeFreeTorsorMap_component n g

set_option backward.isDefEq.respectTransparency false in
/-- The identity is an isomorphism over U: the second projection is
the disjoint-union projection on its source. -/
@[reassoc]
theorem reeFreeTorsorIso_snd (n : ℕ) :
    (reeFreeTorsorIso n).hom ≫ pullback.snd (reeFreeCover n) (reeFreeCover n) =
      Sigma.desc (fun _ : ReeMatrixGroup n => 𝟙 (reeFreeSourceOpen n).toScheme) := by
  apply Sigma.hom_ext
  intro g
  simp

end Ree.RationalEquationField
