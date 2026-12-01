/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import SuzukiPointDescent
import ReeStalkFibre
import ReeGeometryFibre
import Ree.ActualProperBoundaryComplement
import Ladic.ProductTorsorCharacterTensorIso
import Ladic.AffineLineBaseChange
import Ladic.QuadraticKummerGauge
import ReeFourierGrossTotalGauge

/-! Relative compact-support base change for a finite cover, including
radicial evaluation and filling a reflection-fixed finite boundary. The
general input uses the Cartesian fibre, finite pushforward and the same
comparison for every geometric automorphism. -/

noncomputable section
namespace Ree.FourierGrossStalk
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
open scoped Padic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

abbrev sign : OriginalFourierCoverGroup := (-1, 1)
abbrev cubic : OriginalFourierCoverGroup := (1, Multiplicative.ofAdd 1)

abbrev relativeCharacter (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {X Xplus S : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j]
    (p : Xplus ⟶ S) (c : ProetaleCompactification p) {U : X.ProEt}
    (deck : OriginalFourierCoverGroup →* Aut U) (χ : OriginalFourierCoverGroup →* Eˣ) :=
  (relativeCompactificationCohomologyFunctor E p c 1).obj
    ((largeCoefficientOpenExtension E j).obj (liftCoefficientModule (characterSheaf deck χ)))

def pairCharacter (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {V P : Scheme} (j : V ⟶ P) [IsOpenImmersion j]
    (r t : CompactPairAut j) (ψ : E) : Submodule E (CompactHOne E j) :=
  LinearMap.ker (compactHOneAction E r + LinearMap.id) ⊓
    LinearMap.ker (compactHOneAction E t - ψ • LinearMap.id)

/-- Constructible compact-support base change over a finite-type affine
base over a field of characteristic different from the coefficient prime.
Finite direct image and localization give the selected comparison. The first open is the Cartesian fibre
of the given finite cover. The second fills in a finite closed subscheme
fixed by the sign deck map. The character projector removes its cohomology. -/
structure RelativeProductCompactBaseChange (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] : Prop where
  compare :
    ∀ {K F R : Type} [Field K] [IsAlgClosed K] [NeZero (ℓ : K)]
      [Field F] [NeZero (ℓ : F)] [CommRing R] [Algebra F R] [Algebra.FiniteType F R]
      {X Xplus : Scheme}
      (j : X ⟶ Xplus) [IsOpenImmersion j] (p : Xplus ⟶ Spec (.of R))
      (c : ProetaleCompactification p)
      (U : X.ProEt) [IsFinite U.hom] [Etale U.hom]
      (deck : OriginalFourierCoverGroup →* Aut U) (χ : OriginalFourierCoverGroup →* Eˣ),
      (↑(χ sign) : E) = -1 →
      (b : Spec (.of K) ⟶ Spec (.of R)) → {V₀ V P Z : Scheme} →
      (toTotal : V₀ ⟶ U.left) → (i : V₀ ⟶ V) → [IsOpenImmersion i] →
      (jv : V ⟶ P) → [IsOpenImmersion jv] → (pv : P ⟶ Spec (.of K)) → [IsProper pv] →
      IsPullback toTotal (i ≫ jv ≫ pv) (U.hom ≫ j ≫ p) b →
      (boundary : Z ⟶ V) → [IsClosedImmersion boundary] → IsFinite (boundary ≫ jv ≫ pv) →
      Set.range boundary = (Set.range i)ᶜ →
      (sign₀ cubic₀ : V₀ ≅ V₀) → (signv cubicv : CompactPairAut jv) →
      sign₀.hom ≫ i = i ≫ signv.affine.hom → cubic₀.hom ≫ i = i ≫ cubicv.affine.hom →
      sign₀.hom ≫ toTotal = toTotal ≫ (deck sign).inv.left →
      cubic₀.hom ≫ toTotal = toTotal ≫ (deck cubic).inv.left →
      sign₀.hom ≫ i ≫ jv ≫ pv = i ≫ jv ≫ pv →
      cubic₀.hom ≫ i ≫ jv ≫ pv = i ≫ jv ≫ pv →
      boundary ≫ signv.affine.hom = boundary →
      let C := relativeCharacter E j p c deck χ
      let S := Suzuki.pointSections E b
      let W := pairCharacter E jv signv cubicv (↑(χ cubic)⁻¹ : E)
      ∃ iso : S.obj C ≃ₗ[E] W,
        ∀ (σ : Spec (.of K) ≅ Spec (.of K)) (hb : σ.hom ≫ b = b)
          (a₀ : V₀ ≅ V₀) (a : CompactPairAut jv),
          a₀.hom ≫ i = i ≫ a.affine.hom → a₀.hom ≫ toTotal = toTotal →
          a.proper.hom ≫ pv = pv ≫ σ.hom →
          ∀ x, (iso (((Suzuki.pointSectionsAction E b σ.hom hb).app C) x) : CompactHOne E jv) =
            compactHOneAction E a (iso x : CompactHOne E jv)

variable {F : Type} [Field F] [CharP F 3]

private abbrev A := LaurentPolynomial F
abbrev quadraticParameter (n : ℕ) : (LaurentPolynomial (A (F := F)))ˣ :=
  multiplicativeCoordinate (A (F := F)) ^ e n *
    (unitLaurentConstant (multiplicativeCoordinate F))⁻¹
abbrev cubicParameter (n : ℕ) : LaurentPolynomial (A (F := F)) :=
  Polynomial.toLaurent (unitDescendedCubicPhase n (multiplicativeCoordinate F))

def descendedProductCover (n : ℕ) : (Spec (.of (LaurentPolynomial (A (F := F))))).ProEt :=
  quadraticKummerProetaleObject (quadraticParameter (F := F) n) ⨯
    primeASProetaleObject 3 (cubicParameter (F := F) n)

def descendedProductDeck (n : ℕ) : OriginalFourierCoverGroup →* Aut (descendedProductCover (F := F) n) :=
  productTorsorDeckAction (quadraticKummerProetaleAction (quadraticParameter (F := F) n))
    (primeASProetaleAction 3 (cubicParameter (F := F) n))

private theorem product_over_first {P : Scheme} (U V : P.ProEt) :
    (U ⨯ V).hom = (proetaleProdIsoPullback U V).hom ≫ pullback.fst U.hom V.hom ≫ U.hom := by
  rw [← Category.assoc, proetaleProdIsoPullback_hom_fst]
  exact ((prod.fst : U ⨯ V ⟶ U).w).symm

instance descendedProductCover_finite (n : ℕ) : IsFinite (descendedProductCover (F := F) n).hom := by
  let q := quadraticParameter (F := F) n
  let g := cubicParameter (F := F) n
  let U := quadraticKummerProetaleObject q
  let V := primeASProetaleObject 3 g
  letI : IsFinite U.hom := inferInstanceAs (IsFinite (quadraticKummerCoverMap q))
  letI : IsFinite V.hom := inferInstanceAs (IsFinite (primeASCoverMap 3 g))
  change IsFinite (U ⨯ V).hom
  rw [product_over_first]
  infer_instance

instance descendedProductCover_etale (n : ℕ) : Etale (descendedProductCover (F := F) n).hom := by
  let q := quadraticParameter (F := F) n
  let g := cubicParameter (F := F) n
  let U := quadraticKummerProetaleObject q
  let V := primeASProetaleObject 3 g
  letI : Etale U.hom := inferInstanceAs (Etale (quadraticKummerCoverMap q))
  letI : Etale V.hom := inferInstanceAs (Etale (primeASCoverMap 3 g))
  change Etale (U ⨯ V).hom
  rw [product_over_first]
  infer_instance

abbrev descendedProjection := Spec.map (CommRingCat.ofHom (Polynomial.C : A (F := F) →+* (A (F := F))[X]))

/-- Both original Fourier factors survive descent as the selected character
of this product torsor. -/
def descendedFamilyCharacterIso (n ℓ : ℕ) [Fact ℓ.Prime] :
    descendedFourierCoefficientCohomologySheaf F ℓ n 1 ≅
      relativeCharacter (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion (A (F := F)))
        (descendedProjection (F := F)) (affineLineCompactification (A (F := F)))
        (descendedProductDeck (F := F) n) (originalFourierProductCharacter ℓ) := by
  let E := primeCoefficientField 3 ℓ
  let q := quadraticParameter (F := F) n
  let g := cubicParameter (F := F) n
  have h := productTorsorCharacterTensorIso (quadraticKummerProetaleAction q)
    (primeASProetaleAction 3 g) (quadraticSignCharacter E) (primeCoefficientCharacter 3 ℓ)
    (quadraticKummerProetaleObject_coversTop q) (primeASProetaleObject_coversTop 3 g)
  exact ((largeCoefficientOpenExtension E (multiplicativeLineInclusion (A (F := F)))) ⋙
    affineLineCoefficientCohomologyFunctor (A (F := F)) E 1).mapIso h

section CoordinateFibre
variable {K : Type} [Field K] [CharP K 3] [Algebra F K]

private abbrev evalParameter (n : ℕ) (s : Kˣ) := originalDescendedLocalParameter (F := F) n s

/-- Evaluation of the descended parameter and the scale z=sᵃW. -/
def localIntegrationMap (n : ℕ) (s : Kˣ) : LaurentPolynomial (LaurentPolynomial F) →+* LaurentPolynomial K :=
  (unitLaurentScale (s ^ a n)).comp (unitDescendedParameterMap (evalParameter (F := F) n s))

theorem localIntegration_cubic (n : ℕ) (s : Kˣ) :
    localIntegrationMap (F := F) n s (cubicParameter (F := F) n) =
      Polynomial.toLaurent (descentPhase n (s : K)) := by
  change unitLaurentScale (s ^ a n)
    (unitDescendedParameterMap (evalParameter (F := F) n s)
      (Polynomial.toLaurent (unitDescendedCubicPhase n (multiplicativeCoordinate F)))) = _
  rw [unitDescendedParameterMap_phase, originalDescendedLocalParameter_coordinate, unitLaurentScale_toLaurent]
  apply congrArg Polynomial.toLaurent
  change ((phasePoly n).comp (C _ * X ^ e n) + X).comp (C _ * X) = _
  simpa only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, descendedCubicPhase] using
    descendedCubicPhase_local n (s : K) s.ne_zero

private theorem e_odd (n : ℕ) : Odd (e n) := by
  have he := e_add n
  have hq := Nat.odd_iff.mp (odd_q n)
  have hh : Odd (3 * h n) := (by decide : Odd (3 : ℕ)).mul (Odd.pow (by decide : Odd (3 : ℕ)))
  exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hh; omega)

/-- The original Kummer root is (X W^{(e-1)/2}) in the local coordinates. -/
theorem localIntegration_quadratic (n : ℕ) (s : Kˣ) :
    Units.map (localIntegrationMap (F := F) n s).toMonoidHom (quadraticParameter (F := F) n) =
      (laurentConstantUnit s * multiplicativeCoordinate K) *
        (multiplicativeCoordinate K ^ ((e n - 1) / 2)) ^ 2 := by
  let φ := evalParameter (F := F) n s
  let c := unitLaurentConstant s
  let w := multiplicativeCoordinate K
  have map_pow_const : ∀ m : ℕ, unitLaurentConstant (s ^ m) = c ^ m := fun m =>
    (Units.map LaurentPolynomial.C.toMonoidHom).map_pow s m
  have he := Nat.odd_iff.mp (e_odd n)
  have he' : ((e n - 1) / 2) * 2 + 1 = e n := by omega
  have hp : a n * e n = q n * (q n - 1) + 1 := by rw [Nat.mul_comm, e_mul_a_sub]
  change Units.map (unitLaurentScale (s ^ a n)).toMonoidHom
    (Units.map (unitDescendedParameterMap φ).toMonoidHom (quadraticParameter (F := F) n)) = _
  simp only [quadraticParameter, map_mul, map_pow, map_inv, unitDescendedParameterMap_coordinate,
    unitDescendedParameterMap_constant, φ, originalDescendedLocalParameter_coordinate,
    unitLaurentScale_coordinate, map_pow_const]
  rw [show Units.map (unitLaurentScale (s ^ a n)).toMonoidHom c = c from
    unitLaurentScale_constant (s ^ a n) s]
  change (c ^ a n * w) ^ e n * (c ^ (q n * (q n - 1)))⁻¹ = (c * w) * (w ^ _) ^ 2
  rw [mul_pow, ← pow_mul, hp, pow_succ]
  have wpower : w ^ e n = w * (w ^ ((e n - 1) / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ', he']
  let t := c ^ (q n * (q n - 1))
  change (t * c * w ^ e n) * t⁻¹ = (c * w) * (w ^ ((e n - 1) / 2)) ^ 2
  calc
    _ = (t * (c * w ^ e n)) * t⁻¹ := by rw [mul_assoc t c]
    _ = (c * w ^ e n) * (t * t⁻¹) := by rw [mul_comm t (c * w ^ e n), mul_assoc]
    _ = _ := by rw [mul_inv_cancel, mul_one, wpower, mul_assoc]

abbrev integrationMorphism (n : ℕ) (s : Kˣ) :=
  Spec.map (CommRingCat.ofHom (localIntegrationMap (F := F) n s))

abbrev localQ (s : Kˣ) := laurentConstantUnit s * multiplicativeCoordinate K
abbrev localR (n : ℕ) := multiplicativeCoordinate K ^ ((e n - 1) / 2)
abbrev localAS (n : ℕ) (s : Kˣ) := Polynomial.toLaurent (descentPhase n (s : K))

def localQuadraticFibreIso (n : ℕ) (s : Kˣ) :
    quadraticKummerProetaleObject (localQ s) ≅
      (proetaleBaseChange (integrationMorphism (F := F) n s)).obj
        (quadraticKummerProetaleObject (quadraticParameter (F := F) n)) :=
  quadGaugeFibreIso (localIntegrationMap (F := F) n s) (quadraticParameter (F := F) n)
    (localQ s) (localR (K := K) n) (localIntegration_quadratic (F := F) n s).symm

def localCubicFibreIso (n : ℕ) (s : Kˣ) :
    primeASProetaleObject 3 (localAS n s) ≅
      (proetaleBaseChange (integrationMorphism (F := F) n s)).obj
        (primeASProetaleObject 3 (cubicParameter (F := F) n)) :=
  cubicGaugeFibreIso (localIntegrationMap (F := F) n s) (cubicParameter (F := F) n)
    (localAS n s) (localIntegration_cubic (F := F) n s).symm

def localProductFibreIso (n : ℕ) (s : Kˣ) :
    originalLocalFourierProductCover n s ≅
      (proetaleBaseChange (integrationMorphism (F := F) n s)).obj (descendedProductCover (F := F) n) :=
  prod.mapIso (localQuadraticFibreIso (F := F) n s) (localCubicFibreIso (F := F) n s) ≪≫
    (asIso (prodComparison (proetaleBaseChange (integrationMorphism (F := F) n s))
      (quadraticKummerProetaleObject (quadraticParameter (F := F) n))
      (primeASProetaleObject 3 (cubicParameter (F := F) n)))).symm

private theorem equivariance_comp {C : Type*} [Category C] {X Y Z : C}
    {a : X ⟶ X} {b : Y ⟶ Y} {c : Z ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : a ≫ f = f ≫ b) (hg : b ≫ g = g ≫ c) : a ≫ (f ≫ g) = (f ≫ g) ≫ c := by
  rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]

private theorem localQuadraticFibreIso_deck (n : ℕ) (s : Kˣ) (d : ℤˣ) :
    (quadraticKummerProetaleAction (localQ s) d).inv ≫ (localQuadraticFibreIso (F := F) n s).hom =
    (localQuadraticFibreIso (F := F) n s).hom ≫
      (proetaleBaseChange (integrationMorphism (F := F) n s)).map
        (quadraticKummerProetaleAction (quadraticParameter (F := F) n) d).inv :=
  quadGaugeFibreIso_deck (localIntegrationMap (F := F) n s) (quadraticParameter (F := F) n)
    (localQ s) (localR (K := K) n) (localIntegration_quadratic (F := F) n s).symm d

private theorem localCubicFibreIso_deck (n : ℕ) (s : Kˣ) (d : Multiplicative (ZMod 3)) :
    (primeASProetaleAction 3 (localAS n s) d).inv ≫ (localCubicFibreIso (F := F) n s).hom =
    (localCubicFibreIso (F := F) n s).hom ≫
      (proetaleBaseChange (integrationMorphism (F := F) n s)).map
        (primeASProetaleAction 3 (cubicParameter (F := F) n) d).inv :=
  cubicGaugeFibreIso_deck (localIntegrationMap (F := F) n s) (cubicParameter (F := F) n)
    (localAS n s) (localIntegration_cubic (F := F) n s).symm d

theorem localProductFibreIso_deck (n : ℕ) (s : Kˣ) (d : OriginalFourierCoverGroup) :
    (originalLocalFourierProductCoverAction n s d).inv ≫ (localProductFibreIso (F := F) n s).hom =
    (localProductFibreIso (F := F) n s).hom ≫
      (proetaleBaseChange (integrationMorphism (F := F) n s)).map
        (descendedProductDeck (F := F) n d).inv := by
  let f := proetaleBaseChange (integrationMorphism (F := F) n s)
  let q := quadraticKummerProetaleAction (quadraticParameter (F := F) n) d.1
  let g := primeASProetaleAction 3 (cubicParameter (F := F) n) d.2
  let U := quadraticKummerProetaleObject (quadraticParameter (F := F) n)
  let V := primeASProetaleObject 3 (cubicParameter (F := F) n)
  let a := (quadraticKummerProetaleAction (localQ s) d.1).inv
  let b := (primeASProetaleAction 3 (localAS n s) d.2).inv
  let iq := (localQuadraticFibreIso (F := F) n s).hom
  let ig := (localCubicFibreIso (F := F) n s).hom
  have h₁ : prod.map a b ≫ prod.map iq ig = prod.map iq ig ≫ prod.map (f.map q.inv) (f.map g.inv) := by
    rw [prod.map_map, prod.map_map, localQuadraticFibreIso_deck, localCubicFibreIso_deck]
  have h₂ : prod.map (f.map q.inv) (f.map g.inv) ≫ inv (prodComparison f U V) =
      inv (prodComparison f U V) ≫ f.map (prod.map q.inv g.inv) :=
    (prodComparison_inv_natural f q.inv g.inv).symm
  exact equivariance_comp h₁ h₂

abbrev localStructure (K : Type) [Field K] :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K))

abbrev descendedPoint (n : ℕ) (s : Kˣ) :=
  Spec.map (CommRingCat.ofHom (evalParameter (F := F) n s))

theorem localIntegrationSquare (n : ℕ) (s : Kˣ) :
    IsPullback (integrationMorphism (F := F) n s) (localStructure K)
      (multiplicativeLineInclusion (A (F := F)) ≫ descendedProjection (F := F))
      (descendedPoint (F := F) n s) := by
  let φ := evalParameter (F := F) n s
  have hbase := (unitDescendedParameter_multiplicativeLine_isPullback φ).paste_vert
    (affineLineBaseChange_isPullback φ)
  have hlocal : multiplicativeLineInclusion K ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) =
      localStructure K := by
    unfold multiplicativeLineInclusion
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Polynomial.toLaurent_C x
  rw [hlocal] at hbase
  have hscale : IsPullback (unitLaurentScaleMorphism (s ^ a n)) (localStructure K)
      (localStructure K) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    exact ⟨(unitLaurentScaleMorphism_over (s ^ a n)).trans (Category.comp_id _).symm⟩
  have h := hscale.paste_horiz hbase
  rw [Category.id_comp] at h
  have hm : unitLaurentScaleMorphism (s ^ a n) ≫ unitDescendedParameterMorphism φ =
      integrationMorphism (F := F) n s := by
    unfold unitLaurentScaleMorphism unitDescendedParameterMorphism
    rw [← Spec.map_comp]
    rfl
  rw [hm] at h
  exact h

def localProductToTotal (n : ℕ) (s : Kˣ) : (originalLocalFourierProductCover n s).left ⟶
    (descendedProductCover (F := F) n).left :=
  (localProductFibreIso (F := F) n s).hom.left ≫
    pullback.fst (descendedProductCover (F := F) n).hom (integrationMorphism (F := F) n s)

theorem localProductToTotal_deck (n : ℕ) (s : Kˣ) (d : OriginalFourierCoverGroup) :
    (originalLocalFourierProductCoverAction n s d).inv.left ≫ localProductToTotal (F := F) n s =
      localProductToTotal (F := F) n s ≫ (descendedProductDeck (F := F) n d).inv.left := by
  let f := integrationMorphism (F := F) n s
  let e := localProductFibreIso (F := F) n s
  let a := (originalLocalFourierProductCoverAction n s d).inv
  let b := (descendedProductDeck (F := F) n d).inv
  let c := (proetaleBaseChange f).map b
  let p := pullback.fst (descendedProductCover (F := F) n).hom f
  have h₁ : a.left ≫ e.hom.left = e.hom.left ≫ c.left :=
    congrArg (fun g => g.left) (localProductFibreIso_deck (F := F) n s d)
  have h₂ : c.left ≫ p = p ≫ b.left := (proetaleBaseChangeProjection f).naturality b
  exact equivariance_comp h₁ h₂

/-- The nonzero local product cover is the Cartesian fibre of the
descended family over the radicial geometric point. -/
theorem localProductSquare (n : ℕ) (s : Kˣ) :
    IsPullback (localProductToTotal (F := F) n s)
      ((originalLocalFourierProductCover n s).hom ≫ localStructure K)
      ((descendedProductCover (F := F) n).hom ≫
        multiplicativeLineInclusion (A (F := F)) ≫ descendedProjection (F := F))
      (descendedPoint (F := F) n s) := by
  let X := Spec (.of (LaurentPolynomial K))
  let e := localProductFibreIso (F := F) n s
  let e' := ((Scheme.ProEt.forget X) ⋙ Over.forget X).mapIso e
  have h : IsPullback (localProductToTotal (F := F) n s) (originalLocalFourierProductCover n s).hom
      (descendedProductCover (F := F) n).hom (integrationMorphism (F := F) n s) := by
    apply IsPullback.of_iso_pullback _ e' rfl e.hom.w
    exact ⟨(Category.assoc _ _ _).trans ((congrArg (fun f => e.hom.left ≫ f) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e.hom.w)))⟩
  exact h.paste_vert (localIntegrationSquare (F := F) n s)

end CoordinateFibre

end Ree.FourierGrossStalk
