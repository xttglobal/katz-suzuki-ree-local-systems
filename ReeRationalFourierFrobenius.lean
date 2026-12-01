/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedArithmeticPath
import ReeGeometricExactSequence
import Ladic.FiniteFieldNativeArithmeticQuotientGalois
import Ladic.FiniteEtaleFiberFiniteness

/-! Degree-one Frobenius elements on the arithmetic fundamental group of
the affine Fourier parameter. Each comes from its rational section, with
an arbitrary étale path to the fixed geometric basepoint. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial MarkedWeil
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem transport_aut_comp {C : Type*} [Category* C] {X Y Z : C} (u : X ≅ Y) (v : Y ≅ Z)
    (a : Aut X) : Aut.autMulEquivOfIso (u ≪≫ v) a =
      Aut.autMulEquivOfIso v (Aut.autMulEquivOfIso u a) := by
  apply Iso.ext
  simp [Aut.autMulEquivOfIso, Category.assoc]

theorem transport_independent {C : Type*} [Category* C] {X Y : C}
    (u v : X ≅ Y) (comm : ∀ a b : Aut Y, a*b = b*a) (a : Aut X) :
    Aut.autMulEquivOfIso u a = Aut.autMulEquivOfIso v a := by
  let b : Aut Y := u.symm ≪≫ v
  have fix (g : Aut Y) : Aut.autMulEquivOfIso b g = g := by
    calc
      Aut.autMulEquivOfIso b g = b*g*b⁻¹ := by apply Iso.ext; simp [Aut.autMulEquivOfIso, Aut.Aut_mul_def, Aut.Aut_inv_def, Category.assoc]
      _ = g := by rw [comm b g, mul_assoc, mul_inv_cancel, mul_one]
  have uv : u ≪≫ b = v := by
    apply Iso.ext
    simp [b]
  rw [← fix (Aut.autMulEquivOfIso u a), ← transport_aut_comp, uv]

theorem changePoint_precompose {X : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (hx : s.hom ≫ x = x) (hy : s.hom ≫ y = y) :
    Aut.autMulEquivOfIso (pointFiberIso h) (finiteEtaleFiberPrecompose x s hx) =
      finiteEtaleFiberPrecompose y s hy := by
  cases h
  apply Iso.ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  rfl

theorem changePoint_symm {X : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y) : (pointFiberIso h).symm = pointFiberIso h.symm := by
  cases h
  rfl

variable {n : ℕ} (hn : 1 ≤ n)
local notation "k" => ReeField n
local notation "Ω" => LaurentTower.Constants n
local notation "o" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
local notation "s" => (krullFieldSpecIso (definingKrullFrobenius n)).symm
local notation "x₁" => markedPointOne n
local notation "x₀" => reeOriginalKummerPoint hn
local notation "y₀" => reeOriginalFourierPoint x₀ ≫ reeAffineDefiningFieldProjection n
local notation "d" => reeAffineStructureMap n
local notation "Γ" => FiniteEtaleFundamentalGroup y₀
local notation "Gq" => FiniteEtaleFundamentalGroup (y₀ ≫ d)
local notation "degree" => finiteEtaleBaseChangeFundamentalGroupMap d y₀
local notation "Route" => finiteEtaleGeometricFiber x₁ ≅ finiteEtaleGeometricFiber x₀

def fourierRationalSection (t : ReeField n) : Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom t))

private theorem constant_fixed : (s).hom ≫ o = o :=
  ((krullFieldSpecIso (definingKrullFrobenius n)).inv_comp_eq).mpr (krullFieldSpecIso_base (definingKrullFrobenius n)).symm

def rationalFourierPoint (t : ReeField n) := reeDefiningPoint (fourierRationalSection t)

theorem rationalFourierPoint_fixed (t : ReeField n) :
    (s).hom ≫ rationalFourierPoint t = rationalFourierPoint t := by
  change _ ≫ o ≫ fourierRationalSection t = _
  rw [← Category.assoc, constant_fixed]
  rfl

private theorem rational_over (t : ReeField n) : rationalFourierPoint t ≫ d = o := by
  change (o ≫ Spec.map (CommRingCat.ofHom (evalRingHom t))) ≫ Spec.map (CommRingCat.ofHom C) = o
  rw [Category.assoc, ← Spec.map_comp]
  have eq : CommRingCat.ofHom (C : k →+* k[X]) ≫ CommRingCat.ofHom (evalRingHom t) = 𝟙 _ := by ext; simp
  rw [eq, Spec.map_id, Category.comp_id]

abbrev FourierRationalPaths := ∀ t : ReeField n, finiteEtaleGeometricFiber (rationalFourierPoint t) ≅
    finiteEtaleGeometricFiber y₀

def rationalFourierFrobenius (routes : FourierRationalPaths hn) (t : ReeField n) : Γ :=
  Aut.autMulEquivOfIso (routes t) (finiteEtaleFiberPrecompose (rationalFourierPoint t) s (rationalFourierPoint_fixed t))

theorem degree_at_section {x : Spec (.of Ω) ⟶ Spec (.of k[X])}
    (fixed : (s).hom ≫ x = x) (hbase : x ≫ d = o)
    (r : finiteEtaleGeometricFiber x ≅ finiteEtaleGeometricFiber y₀) :
    degree (Aut.autMulEquivOfIso r (finiteEtaleFiberPrecompose x s fixed)) =
      Aut.autMulEquivOfIso ((pointFiberIso hbase).symm ≪≫ pathAlong d r)
        (finiteEtaleFiberPrecompose o s (constant_fixed (n := n))) := by
  rw [← pathAlong_map, finiteEtaleBaseChangeFundamentalGroupMap_precompose, transport_aut_comp, changePoint_symm]
  congr 1

private theorem mark_over : (x₁ ≫ markedFourierProjection n) ≫ d = o := by
  rw [markedFourierPoint_rational]
  exact rational_over (1 : k)

private theorem mark_fixed : (s).hom ≫ (x₁ ≫ markedFourierProjection n) = x₁ ≫ markedFourierProjection n := by
  rw [markedFourierPoint_rational]
  exact rationalFourierPoint_fixed (1 : k)

private theorem mark_precompose : markedFourierGeometricFrobenius n =
    finiteEtaleFiberPrecompose (x₁ ≫ markedFourierProjection n) s mark_fixed := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  exact markedFourierGeometricFrobenius_action n U z

def markedConstantRoute (r : Route) := (pointFiberIso (mark_over (n := n))).symm ≪≫
  pathAlong d (markedArithmeticRoute hn r)

open scoped Ladic in
def markedConstantGalois (r : Route) : (Ω ≃ₐ[k] Ω) ≃ₜ* Gq := by
  letI : Fintype k := Fintype.ofFinite _
  exact finiteFieldNativeFundamentalGaloisHomeomorph.trans (fiberFunctorIsoAutHomeomorph (markedConstantRoute hn r))

theorem markedArithmeticFrobenius_constant (r : Route) :
    degree (markedArithmeticFrobenius hn r) = markedConstantGalois hn r ((definingKrullFrobenius n)⁻¹) := by
  change degree (Aut.autMulEquivOfIso (markedArithmeticRoute hn r) (markedFourierGeometricFrobenius n)) = _
  rw [mark_precompose, degree_at_section hn mark_fixed mark_over]
  apply congrArg (Aut.autMulEquivOfIso (markedConstantRoute hn r))
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  rfl

open scoped Ladic in
theorem fourierStructureMap_continuous : Continuous (degree) :=
  finiteEtaleBaseChangeFundamentalGroupMap_continuous d _

open scoped Ladic in
theorem fourierStructureMap_closed : IsClosedMap (degree) := by
  letI : CompactSpace Γ := fiberFunctorAutomorphism_compact _
  letI : T2Space Gq := fiberFunctorAutomorphism_t2 _
  exact (fourierStructureMap_continuous hn).isClosedMap

theorem rationalFourierFrobenius_degree (r : Route) (routes : FourierRationalPaths hn)
    (comm : ∀ a b : Gq, a*b = b*a) (t : ReeField n) :
    degree (rationalFourierFrobenius hn routes t) = degree (markedArithmeticFrobenius hn r) := by
  change degree (Aut.autMulEquivOfIso (routes t) _) =
    degree (Aut.autMulEquivOfIso (markedArithmeticRoute hn r) (markedFourierGeometricFrobenius n))
  rw [mark_precompose,degree_at_section hn (rationalFourierPoint_fixed t) (rational_over t), degree_at_section hn mark_fixed mark_over]
  exact transport_independent _ _ comm _

end Ree.RationalEquationField
