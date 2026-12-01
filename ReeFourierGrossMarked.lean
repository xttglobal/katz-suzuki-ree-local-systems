/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossPointed
import ReeFourierGrossEndpoint
import Ree.ActualMarkedGmLaurentStalkMonodromy
import Ladic.LaurentKummerPowerCoverGeometry
import Ladic.FiniteEtaleBaseChangeFiber
import Ladic.FiniteEtaleFiberExtensionTransport

/-! The pointed Fourier parameter on the retained marked Gross
multiplicative line. The scaling is applied before the radicial change
of parameter. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Ree.FourierGrossStalk
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- The marked domain and its free-open copy are over the algebraically
closed constant field `LaurentTower.Constants n`. -/
example (n : ℕ) : IsAlgClosed (LaurentTower.Constants n) := inferInstance

/-- From the marked coordinate τ, set (v=-τ/κ) and then (u=v^q). The
first morphism is a scale isomorphism, and the second is the relative
(q)-Frobenius of the `Gm` descended from the defining field. -/
def grossToFourierParameter (n : ℕ) (κ : (LaurentTower.Constants n)ˣ) :
    actualGm n ⟶ actualGm n :=
  unitLaurentScaleMorphism (-κ⁻¹) ≫ laurentPowerSchemeMap (LaurentTower.Constants n) (q n)

/-- The induced map uses the finite étale pullback on the marked line. -/
def grossToFourierFundamentalGroup (n : ℕ) (κ : (LaurentTower.Constants n)ˣ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ actualGm n) :
    FiniteEtaleFundamentalGroup x →*
      FiniteEtaleFundamentalGroup (x ≫ grossToFourierParameter n κ) :=
  finiteEtaleBaseChangeFundamentalGroupMap (grossToFourierParameter n κ) x

/-- Compatibility between this fundamental-group map and the semilinear
automorphism of the geometric point. -/
theorem grossToFourierFundamentalGroup_precompose
    (n : ℕ) (κ : (LaurentTower.Constants n)ˣ) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ actualGm n) (σ : Spec (.of Ω) ≅ Spec (.of Ω))
    (hσ : σ.hom ≫ x = x) :
    grossToFourierFundamentalGroup n κ x (finiteEtaleFiberPrecompose x σ hσ) =
      finiteEtaleFiberPrecompose (x ≫ grossToFourierParameter n κ) σ
        (by rw [← Category.assoc, hσ]) :=
  finiteEtaleBaseChangeFundamentalGroupMap_precompose (grossToFourierParameter n κ) x σ hσ

section Point
variable {K : Type} [Field K]

theorem laurentEval_postcompose {A B C : Type} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* B) (u : Bˣ) (g : B →+* C) :
    g.comp (LaurentPolynomial.eval₂ f u) =
      LaurentPolynomial.eval₂ (g.comp f) (Units.map g.toMonoidHom u) := by
  apply RingHom.ext
  intro z
  induction z using LaurentPolynomial.induction_on' with
  | add x y hx hy => simp only [map_add, hx, hy]
  | C_mul_T i x =>
      change g (LaurentPolynomial.eval₂ f u (LaurentPolynomial.C x * LaurentPolynomial.T i)) =
        LaurentPolynomial.eval₂ (g.comp f) (Units.map g.toMonoidHom u)
          (LaurentPolynomial.C x * LaurentPolynomial.T i)
      rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
        map_mul, RingHom.comp_apply]
      exact congrArg (g (f x) * ·) (congrArg Units.val ((Units.map g.toMonoidHom).map_zpow u i))

private theorem laurentEval_unitVariable {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (u : Bˣ) :
    Units.map (LaurentPolynomial.eval₂ f u).toMonoidHom (laurentPowerVariableUnit A) = u := by
  apply Units.ext
  change LaurentPolynomial.eval₂ f u (LaurentPolynomial.T (1 : ℕ)) = _
  rw [LaurentPolynomial.eval₂_T_n, pow_one]

variable (n : ℕ)
variable [Algebra (LaurentTower.Constants n) K]

/-- The marked evaluation at `τ=-κs^(q-1)`. -/
def markedScaledPoint (κ : (LaurentTower.Constants n)ˣ) (s : Kˣ) : Spec (.of K) ⟶ actualGm n :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap (LaurentTower.Constants n) K)
    (Units.map (algebraMap (LaurentTower.Constants n) K).toMonoidHom (-κ) * s ^ (q n - 1))))

/-- The signed marked point gives the exact original Fourier parameter;
this is equality of scheme morphisms. -/
theorem markedScaledPoint_toFourier [CharP K 3] (κ : (LaurentTower.Constants n)ˣ) (s : Kˣ) :
    markedScaledPoint n κ s ≫ grossToFourierParameter n κ = descendedPoint (F := (LaurentTower.Constants n)) n s := by
  let φ := algebraMap (LaurentTower.Constants n) K
  let τ := Units.map φ.toMonoidHom (-κ) * s ^ (q n - 1)
  let ev := LaurentPolynomial.eval₂ φ τ
  have hconst (u : Kˣ) :
      (LaurentPolynomial.eval₂ φ u).comp LaurentPolynomial.C = φ :=
    RingHom.ext fun x => LaurentPolynomial.eval₂_C _ _ x
  have hc : Units.map ev.toMonoidHom (unitLaurentConstant (-κ⁻¹)) =
      (Units.map φ.toMonoidHom (-κ))⁻¹ := by
    have h : -κ⁻¹ = (-κ)⁻¹ := by simp
    have hC (u : (LaurentTower.Constants n)ˣ) :
        Units.map ev.toMonoidHom (unitLaurentConstant u) = Units.map φ.toMonoidHom u :=
      Units.ext (LaurentPolynomial.eval₂_C _ _ (u : LaurentTower.Constants n))
    rw [h, hC, map_inv]
  have hv : Units.map ev.toMonoidHom (multiplicativeCoordinate (LaurentTower.Constants n)) = τ :=
    laurentEval_unitVariable φ τ
  have he : ev.comp (unitLaurentScale (-κ⁻¹)) =
      LaurentPolynomial.eval₂ φ (s ^ (q n - 1)) := by
    unfold unitLaurentScale
    rw [laurentEval_postcompose, hconst, map_mul, hc, hv]
    change LaurentPolynomial.eval₂ φ ((Units.map φ.toMonoidHom (-κ))⁻¹ *
      (Units.map φ.toMonoidHom (-κ) * s ^ (q n - 1))) = _
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hg : (ev.comp (unitLaurentScale (-κ⁻¹))).comp (laurentPowerRingHom (LaurentTower.Constants n) (q n)) =
      originalDescendedLocalParameter (F := (LaurentTower.Constants n)) n s := by
    rw [he, laurentPowerRingHom, laurentEval_postcompose, hconst, map_pow, laurentEval_unitVariable,
      ← pow_mul, Nat.mul_comm (q n - 1)]
    rfl
  change Spec.map (CommRingCat.ofHom ev) ≫
      (Spec.map (CommRingCat.ofHom (unitLaurentScale (-κ⁻¹))) ≫
        Spec.map (CommRingCat.ofHom (laurentPowerRingHom (LaurentTower.Constants n) (q n)))) = _
  rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, hg]

end Point

/-- Extending an algebraically closed geometric point to the completed
geometric field preserves the finite étale point action. The specific
commuting square is the extension of the field automorphism. -/
theorem markedFieldExtension_precompose {X : Scheme} {Ω Ω' : Type}
    [Field Ω] [Field Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    (ξ : Spec (.of Ω) ⟶ X) (ξ' : Spec (.of Ω') ⟶ X)
    (ι : CommRingCat.of Ω ⟶ CommRingCat.of Ω') (hξ : Spec.map ι ≫ ξ = ξ')
    (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (σ' : Spec (.of Ω') ≅ Spec (.of Ω'))
    (hσ : σ.hom ≫ ξ = ξ) (hσ' : σ'.hom ≫ ξ' = ξ')
    (h : σ'.hom ≫ Spec.map ι = Spec.map ι ≫ σ.hom) :
    (Aut.autMulEquivOfIso (finiteEtaleFiberExtensionTransport ξ ι ξ' hξ))
      (finiteEtaleFiberPrecompose ξ σ hσ) = finiteEtaleFiberPrecompose ξ' σ' hσ' := by
  let e := finiteEtaleFiberExtensionTransport ξ ι ξ' hξ
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro q
  let p := e.inv.app Y q
  have hp : q = e.hom.app Y p := (e.inv_hom_id_app_apply Y q).symm
  rw [hp]
  change e.hom.app Y ((finiteEtaleFiberPrecompose ξ σ hσ).hom.app Y
        (e.inv.app Y (e.hom.app Y p))) =
    (finiteEtaleFiberPrecompose ξ' σ' hσ').hom.app Y (e.hom.app Y p)
  rw [e.hom_inv_id_app_apply]
  apply Subtype.ext
  change ((e.hom.app Y ((finiteEtaleFiberPrecompose ξ σ hσ).hom.app Y p))).val =
    ((finiteEtaleFiberPrecompose ξ' σ' hσ').hom.app Y (e.hom.app Y p)).val
  rw [show e = finiteEtaleFiberExtensionTransport ξ ι ξ' hξ from rfl,
    finiteEtaleFiberExtensionTransport_apply, finiteEtaleFiberPrecompose_apply,
    finiteEtaleFiberPrecompose_apply, finiteEtaleFiberExtensionTransport_apply,
    ← Category.assoc, ← Category.assoc, h]

end Ree.RationalEquationField
