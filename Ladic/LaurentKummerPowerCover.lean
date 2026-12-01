/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootCover
public import Mathlib.Algebra.Polynomial.Laurent

/-! The universal Kummer root algebra is the Laurent power cover. All
scalar maps are retained explicitly; the original universal coordinate is
mapped to the m-th power of the root coordinate. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (k : Type) [CommRing k]

def laurentPowerVariableUnit : (LaurentPolynomial k)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  inv_val := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero

def laurentPowerRingHom (m : ℕ) : LaurentPolynomial k →+* LaurentPolynomial k :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (laurentPowerVariableUnit k ^ m)

theorem laurentPowerRingHom_variable (m : ℕ) :
    laurentPowerRingHom k m (LaurentPolynomial.T 1) =
      (LaurentPolynomial.T 1 : LaurentPolynomial k) ^ m := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (1 : ℕ)) = _
  rw [LaurentPolynomial.eval₂_T_n, pow_one]
  rfl

def laurentKummerToLaurent (m : ℕ) :
    KummerRootAlgebra m (laurentPowerVariableUnit k) →+* LaurentPolynomial k :=
  AdjoinRoot.lift (laurentPowerRingHom k m) (LaurentPolynomial.T 1) (by
    rw [kummerRootPolynomial_eval₂]
    change LaurentPolynomial.T 1 ^ m -
      laurentPowerRingHom k m (LaurentPolynomial.T 1) = 0
    rw [laurentPowerRingHom_variable, sub_self])

def laurentToKummer (m : ℕ) (hm : 0 < m) :
    LaurentPolynomial k →+* KummerRootAlgebra m (laurentPowerVariableUnit k) :=
  LaurentPolynomial.eval₂
    ((algebraMap (LaurentPolynomial k)
      (KummerRootAlgebra m (laurentPowerVariableUnit k))).comp LaurentPolynomial.C)
    (kummerRootUnit m hm (laurentPowerVariableUnit k))

theorem laurentKummerToLaurent_root (m : ℕ) :
    laurentKummerToLaurent k m (kummerRootGenerator m (laurentPowerVariableUnit k)) =
      LaurentPolynomial.T 1 :=
  AdjoinRoot.lift_root _

theorem laurentKummerToLaurent_scalar (m : ℕ) (a : LaurentPolynomial k) :
    laurentKummerToLaurent k m
      (algebraMap (LaurentPolynomial k)
        (KummerRootAlgebra m (laurentPowerVariableUnit k)) a) =
    laurentPowerRingHom k m a :=
  AdjoinRoot.lift_of _

theorem laurentToKummer_variable (m : ℕ) (hm : 0 < m) :
    laurentToKummer k m hm (LaurentPolynomial.T 1) =
      kummerRootGenerator m (laurentPowerVariableUnit k) := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (1 : ℕ)) = _
  rw [LaurentPolynomial.eval₂_T_n, pow_one]
  rfl

theorem laurentToKummer_power_comp (m : ℕ) (hm : 0 < m) :
    (laurentToKummer k m hm).comp (laurentPowerRingHom k m) =
      algebraMap (LaurentPolynomial k)
        (KummerRootAlgebra m (laurentPowerVariableUnit k)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C]
    change laurentToKummer k m hm (laurentPowerRingHom k m (LaurentPolynomial.C c)) = _
    rw [laurentPowerRingHom, LaurentPolynomial.eval₂_C]
    exact LaurentPolynomial.eval₂_C _ _ c
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X]
    change laurentToKummer k m hm (laurentPowerRingHom k m (LaurentPolynomial.T 1)) = _
    rw [laurentPowerRingHom_variable, map_pow, laurentToKummer_variable]
    exact kummerRootGenerator_equation m (laurentPowerVariableUnit k)

theorem laurentKummerToLaurent_comp (m : ℕ) (hm : 0 < m) :
    (laurentKummerToLaurent k m).comp (laurentToKummer k m hm) =
      RingHom.id (LaurentPolynomial k) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    change laurentKummerToLaurent k m (laurentToKummer k m hm (LaurentPolynomial.C c)) = _
    rw [laurentToKummer, LaurentPolynomial.eval₂_C, RingHom.comp_apply,
      laurentKummerToLaurent_scalar]
    exact LaurentPolynomial.eval₂_C _ _ c
  · simp only [RingHom.comp_apply, RingHom.id_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    change laurentKummerToLaurent k m (laurentToKummer k m hm (LaurentPolynomial.T 1)) = _
    rw [laurentToKummer_variable, laurentKummerToLaurent_root]

theorem laurentToKummer_comp (m : ℕ) (hm : 0 < m) :
    (laurentToKummer k m hm).comp (laurentKummerToLaurent k m) =
      RingHom.id (KummerRootAlgebra m (laurentPowerVariableUnit k)) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change laurentToKummer k m hm (laurentKummerToLaurent k m
      (algebraMap (LaurentPolynomial k) _ a)) = algebraMap (LaurentPolynomial k) _ a
    rw [laurentKummerToLaurent_scalar]
    exact RingHom.congr_fun (laurentToKummer_power_comp k m hm) a
  · change laurentToKummer k m hm (laurentKummerToLaurent k m
      (kummerRootGenerator m (laurentPowerVariableUnit k))) = _
    rw [laurentKummerToLaurent_root, laurentToKummer_variable]
    rfl

def laurentKummerPowerEquiv (m : ℕ) (hm : 0 < m) :
    KummerRootAlgebra m (laurentPowerVariableUnit k) ≃+* LaurentPolynomial k :=
  RingEquiv.ofRingHom (laurentKummerToLaurent k m) (laurentToKummer k m hm)
    (laurentKummerToLaurent_comp k m hm) (laurentToKummer_comp k m hm)

theorem laurentKummerPowerEquiv_scalar (m : ℕ) (hm : 0 < m) :
    (laurentKummerPowerEquiv k m hm).toRingHom.comp
      (algebraMap (LaurentPolynomial k)
        (KummerRootAlgebra m (laurentPowerVariableUnit k))) =
    laurentPowerRingHom k m :=
  RingHom.ext (laurentKummerToLaurent_scalar k m)

end Ladic
