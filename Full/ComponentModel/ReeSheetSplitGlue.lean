/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SchemeBinaryDescent
import Mathlib.AlgebraicGeometry.Limits

/-! # Gluing morphisms out of `Spec B` along an idempotent

For an idempotent `e` of a commutative ring `B`, `Spec B` is the disjoint union of the
clopen pieces `D(e) = Spec B_e` and `D(1 − e) = Spec B_{1−e}`. Two morphisms
`fp fn : Spec B ⟶ X` glue to `idemGlue e he fp fn`, which is `fp` on `D(e)` and `fn`
on `D(1 − e)`.

* `idemGlue_pos`, `idemGlue_neg`: the restrictions to the two pieces.
* `idem_hom_ext`: morphisms out of `Spec B` are determined on the two pieces.
* `specMap_idemGlue_of_unit_pos/neg`: if `φ : B → R` sends `e` (resp. `1 − e`) to a unit,
  then `Spec φ ≫ idemGlue = Spec φ ≫ fp` (resp. `fn`).
* `specMap_idemGlue`: naturality, `Spec φ ≫ idemGlue e fp fn = idemGlue (φ e) (Spec φ ≫ fp) (Spec φ ≫ fn)`.
-/
noncomputable section
namespace Katz.ComponentModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option autoImplicit false
open scoped TensorProduct

variable {B : Type} [CommRing B] (e : B)

/-- `D(e) ⊂ Spec B`. -/
abbrev idemPos : Spec (.of (Localization.Away e)) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away e)))

/-- `D(1 − e) ⊂ Spec B`. -/
abbrev idemNeg : Spec (.of (Localization.Away (1 - e))) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (1 - e))))

theorem idem_cover_points (x : Spec (.of B)) :
    (∃ a, idemPos e a = x) ∨ (∃ b, idemNeg e b = x) := by
  have hr : Set.range (idemPos e) = (PrimeSpectrum.basicOpen e).carrier := by
    change Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away e))) = _
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away e) e
  have hr' : Set.range (idemNeg e) = (PrimeSpectrum.basicOpen (1 - e)).carrier := by
    change Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away (1 - e)))) = _
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away (1 - e)) (1 - e)
  let p : PrimeSpectrum B := x
  by_cases he : e ∈ p.asIdeal
  · right
    have hx : x ∈ Set.range (idemNeg e) := by
      rw [hr']
      change (1 - e) ∉ p.asIdeal
      intro h1
      apply p.isPrime.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : B) = (1 - e) + e := by ring
      rw [this]
      exact p.asIdeal.add_mem h1 he
    exact hx
  · left
    have hx : x ∈ Set.range (idemPos e) := by
      rw [hr]
      exact he
    exact hx

/-- The cover `{D(e), D(1 − e)}` of `Spec B`. -/
def idemCover : (Spec (.of B)).OpenCover :=
  binaryOpenCover (idemPos e) (idemNeg e) (idem_cover_points e)

theorem idem_hom_ext {Y : Scheme} (a b : Spec (.of B) ⟶ Y) (hp : idemPos e ≫ a = idemPos e ≫ b)
    (hn : idemNeg e ≫ a = idemNeg e ≫ b) : a = b := by
  apply Scheme.Cover.hom_ext (idemCover e)
  intro i
  cases i
  · exact hp
  · exact hn

variable {e}

theorem idem_tensor_subsingleton (he : IsIdempotentElem e) :
    Subsingleton (Localization.Away e ⊗[B] Localization.Away (1 - e)) := by
  set T := Localization.Away e ⊗[B] Localization.Away (1 - e)
  have h1 : IsUnit (algebraMap B T e) := by
    rw [IsScalarTower.algebraMap_apply B (Localization.Away e) T]
    exact (IsLocalization.Away.algebraMap_isUnit e).map _
  have h2 : IsUnit (algebraMap B T (1 - e)) := by
    have h : algebraMap B T (1 - e) = (Algebra.TensorProduct.includeRight :
        Localization.Away (1 - e) →ₐ[B] T) (algebraMap B (Localization.Away (1 - e)) (1 - e)) :=
      ((Algebra.TensorProduct.includeRight :
        Localization.Away (1 - e) →ₐ[B] T).commutes _).symm
    rw [h]
    exact (IsLocalization.Away.algebraMap_isUnit (1 - e)).map _
  have h0 : algebraMap B T e * algebraMap B T (1 - e) = 0 := by
    rw [← map_mul, mul_sub, mul_one, he.eq, sub_self, map_zero]
  have hu := h1.mul h2
  rw [h0] at hu
  exact subsingleton_of_zero_eq_one ((isUnit_zero_iff).mp hu)

/-- The pieces of a glued morphism. -/
def idemPieces {X : Scheme} (fp fn : Spec (.of B) ⟶ X) :
    (i : Bool) → (idemCover e).X i ⟶ X
  | false => idemPos e ≫ fp
  | true => idemNeg e ≫ fn

theorem idemPieces_compat (he : IsIdempotentElem e) {X : Scheme} (fp fn : Spec (.of B) ⟶ X) :
    pullback.fst ((idemCover e).f false) ((idemCover e).f true) ≫ idemPieces fp fn false =
      pullback.snd ((idemCover e).f false) ((idemCover e).f true) ≫ idemPieces fp fn true := by
  change pullback.fst (idemPos e) (idemNeg e) ≫ (idemPos e ≫ fp) =
    pullback.snd (idemPos e) (idemNeg e) ≫ (idemNeg e ≫ fn)
  rw [← cancel_epi (pullbackSpecIso B (Localization.Away e) (Localization.Away (1 - e))).inv]
  haveI := idem_tensor_subsingleton he
  haveI : IsEmpty (Spec (.of (Localization.Away e ⊗[B] Localization.Away (1 - e)))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum _))
  exact (isInitialOfIsEmpty).hom_ext _ _

/-- **Gluing along an idempotent.** -/
def idemGlue (he : IsIdempotentElem e) {X : Scheme} (fp fn : Spec (.of B) ⟶ X) :
    Spec (.of B) ⟶ X :=
  Scheme.Cover.glueMorphisms (idemCover e) (idemPieces fp fn) (by
    intro i j
    cases i <;> cases j
    · rw [fst_eq_snd_of_mono_eq]
    · exact idemPieces_compat he fp fn
    · rw [← pullbackSymmetry_hom_comp_snd ((idemCover e).f true) ((idemCover e).f false),
        ← pullbackSymmetry_hom_comp_fst ((idemCover e).f true) ((idemCover e).f false),
        Category.assoc, Category.assoc, idemPieces_compat he fp fn]
    · rw [fst_eq_snd_of_mono_eq])

theorem idemGlue_pos (he : IsIdempotentElem e) {X : Scheme} (fp fn : Spec (.of B) ⟶ X) :
    idemPos e ≫ idemGlue he fp fn = idemPos e ≫ fp :=
  Scheme.Cover.ι_glueMorphisms (idemCover e) (idemPieces fp fn) _ false

theorem idemGlue_neg (he : IsIdempotentElem e) {X : Scheme} (fp fn : Spec (.of B) ⟶ X) :
    idemNeg e ≫ idemGlue he fp fn = idemNeg e ≫ fn :=
  Scheme.Cover.ι_glueMorphisms (idemCover e) (idemPieces fp fn) _ true

theorem specMap_idemGlue_of_unit_pos (he : IsIdempotentElem e) {X : Scheme}
    (fp fn : Spec (.of B) ⟶ X) {R : Type} [CommRing R] (φ : B →+* R) (hφ : IsUnit (φ e)) :
    Spec.map (CommRingCat.ofHom φ) ≫ idemGlue he fp fn = Spec.map (CommRingCat.ofHom φ) ≫ fp := by
  have hfac : φ = (IsLocalization.Away.lift e hφ).comp (algebraMap B (Localization.Away e)) :=
    (IsLocalization.Away.lift_comp e hφ).symm
  rw [hfac, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, idemGlue_pos]

theorem specMap_idemGlue_of_unit_neg (he : IsIdempotentElem e) {X : Scheme}
    (fp fn : Spec (.of B) ⟶ X) {R : Type} [CommRing R] (φ : B →+* R) (hφ : IsUnit (φ (1 - e))) :
    Spec.map (CommRingCat.ofHom φ) ≫ idemGlue he fp fn = Spec.map (CommRingCat.ofHom φ) ≫ fn := by
  have hfac : φ = (IsLocalization.Away.lift (1 - e) hφ).comp
      (algebraMap B (Localization.Away (1 - e))) :=
    (IsLocalization.Away.lift_comp (1 - e) hφ).symm
  rw [hfac, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, idemGlue_neg]

theorem isIdempotentElem_map (he : IsIdempotentElem e) {R : Type} [CommRing R] (φ : B →+* R) :
    IsIdempotentElem (φ e) := by
  unfold IsIdempotentElem
  rw [← map_mul, he.eq]

/-- Naturality of the glue. -/
theorem specMap_idemGlue (he : IsIdempotentElem e) {X : Scheme} (fp fn : Spec (.of B) ⟶ X)
    {R : Type} [CommRing R] (φ : B →+* R) :
    Spec.map (CommRingCat.ofHom φ) ≫ idemGlue he fp fn =
      idemGlue (isIdempotentElem_map he φ) (Spec.map (CommRingCat.ofHom φ) ≫ fp)
        (Spec.map (CommRingCat.ofHom φ) ≫ fn) := by
  apply idem_hom_ext (φ e)
  · rw [idemGlue_pos, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    apply specMap_idemGlue_of_unit_pos
    rw [RingHom.comp_apply]
    exact IsLocalization.Away.algebraMap_isUnit (φ e)
  · rw [idemGlue_neg, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    apply specMap_idemGlue_of_unit_neg
    rw [RingHom.comp_apply, map_sub, map_one]
    exact IsLocalization.Away.algebraMap_isUnit (1 - φ e)

/-- A morphism agreeing with `fp` on `D(e)` and `fn` on `D(1−e)` is the glue. -/
theorem eq_idemGlue (he : IsIdempotentElem e) {X : Scheme} (fp fn a : Spec (.of B) ⟶ X)
    (hp : idemPos e ≫ a = idemPos e ≫ fp) (hn : idemNeg e ≫ a = idemNeg e ≫ fn) :
    a = idemGlue he fp fn :=
  idem_hom_ext e _ _ (by rw [hp, idemGlue_pos]) (by rw [hn, idemGlue_neg])

end Katz.ComponentModel

#print axioms Katz.ComponentModel.specMap_idemGlue
