/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneDiagonalSource
import SuzukiGrossPlaneWeylInvariantSource

/-! The concrete four-dimensional Suzuki matrix group acts on the
standard plane field over its explicit quotient. Projective pullback
on the three generator families extends to all matrices by Bruhat
decomposition and uniqueness on the generic column. -/
noncomputable section
namespace Suzuki.GrossPlane
open Matrix GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (n : ℕ)
local notation "k" => GeometricConstants
local notation "K" => FieldModel n
local notation "Q" => quotientField n
local notation "κ" => SuzukiField n
local notation "GL₄" => GL (Fin 4) κ
local notation "t" => quotientCoordinate n

private theorem fixes_quotient_of_borel (f : K →ₐ[k] K) (h : f (borelCoordinate n) = borelCoordinate n) :
    f t = t := by simp only [quotientCoordinate,map_div₀,map_pow,dicksonNumerator,map_add,map_one,h]

structure QuotientLift (g : GL₄) extends ProjectiveLift n g where
  fixes : hom t = t

namespace QuotientLift
variable {n : ℕ} {g l : GL (Fin 4) (SuzukiField n)}
def mul (a : QuotientLift n g) (b : QuotientLift n l) : QuotientLift n (g*l) where
  toProjectiveLift := a.toProjectiveLift.mul b.toProjectiveLift
  fixes := by change b.hom (a.hom (quotientCoordinate n)) = _; rw [a.fixes,b.fixes]
end QuotientLift

private def unipotentQuotientLift (u v : κ) : QuotientLift n (suzukiUnipotent n u v) where
  toProjectiveLift := unipotentLift n u v
  fixes := fixes_quotient_of_borel n _ (unipotent_borel_fixed n u v)
private def diagonalQuotientLift (η : κˣ) : QuotientLift n (suzukiTorus n η) where
  toProjectiveLift := diagonalLift n η
  fixes := fixes_quotient_of_borel n _ (diagonal_borel_fixed n η⁻¹)
private def weylQuotientLift : QuotientLift n (suzukiWeyl n) where
  toProjectiveLift := weylLift n
  fixes := weyl_quotient_fixed n

private theorem borel_lift_exists {g : GL₄} (hg : g ∈ borelCell n) : Nonempty (QuotientLift n g) := by
  obtain ⟨u,v,η,rfl⟩ := hg
  exact ⟨(unipotentQuotientLift n u v).mul (diagonalQuotientLift n η)⟩

theorem lift_exists (hn : 1 ≤ n) (g : G n) : Nonempty (QuotientLift n g.val) := by
  have hmem : g.val ∈ (SuzukiSimpleGroup n : Set _) := g.property
  rw [(suzukiSimpleGroup_bruhat hn).1] at hmem
  rcases hmem with h | ⟨x,hx,y,hy,he⟩
  · exact borel_lift_exists n h
  · rw [he]
    exact ⟨((borel_lift_exists n hx).some.mul (weylQuotientLift n)).mul (borel_lift_exists n hy).some⟩

variable (hn : 1 ≤ n)

def chosenLift (g : G n) : QuotientLift n g.val := (lift_exists n hn g).some

def matrixPullback (g : G n) : K →ₐ[k] K := (chosenLift n hn g⁻¹).hom

theorem matrixPullback_one : matrixPullback n hn 1 = AlgHom.id k K := by
  change (chosenLift n hn 1⁻¹).hom = _
  rw [inv_one]
  exact (chosenLift n hn 1).toProjectiveLift.hom_unique (ProjectiveLift.one n)

theorem matrixPullback_mul (g l : G n) :
    matrixPullback n hn (g*l) = (matrixPullback n hn g).comp (matrixPullback n hn l) := by
  unfold matrixPullback
  rw [_root_.mul_inv_rev]
  exact (chosenLift n hn (l⁻¹*g⁻¹)).toProjectiveLift.hom_unique
    ((chosenLift n hn l⁻¹).toProjectiveLift.mul (chosenLift n hn g⁻¹).toProjectiveLift)

theorem matrixPullback_base (g : G n) (z : Q) : matrixPullback n hn g (z : K) = z := by
  have he : (matrixPullback n hn g).comp (quotientField n).val = (quotientField n).val := by
    apply quotientHom_ext n
    change matrixPullback n hn g (baseCoordinate n : K) = (baseCoordinate n : K)
    rw [baseCoordinate_val]
    exact (chosenLift n hn g⁻¹).fixes
  exact DFunLike.congr_fun he z

def matrixFieldEquiv (g : G n) : K ≃ₐ[Q] K where
  __ := (matrixPullback n hn g).toRingHom
  invFun := matrixPullback n hn g⁻¹
  left_inv z := by
    change ((matrixPullback n hn g⁻¹).comp (matrixPullback n hn g)) z = z
    rw [←matrixPullback_mul,inv_mul_cancel,matrixPullback_one,AlgHom.id_apply]
  right_inv z := by
    change ((matrixPullback n hn g).comp (matrixPullback n hn g⁻¹)) z = z
    rw [←matrixPullback_mul,mul_inv_cancel,matrixPullback_one,AlgHom.id_apply]
  commutes' := matrixPullback_base n hn g

def matrixFieldAction : G n →* (K ≃ₐ[Q] K) where
  toFun := matrixFieldEquiv n hn
  map_one' := AlgEquiv.ext (fun z => DFunLike.congr_fun (matrixPullback_one n hn) z)
  map_mul' g l := AlgEquiv.ext (fun z => DFunLike.congr_fun (matrixPullback_mul n hn g l) z)

theorem matrixFieldAction_coordinate : MatrixCoordinateAction n (matrixFieldAction n hn) :=
  fun g => (chosenLift n hn g⁻¹).toProjectiveLift.hom_R g⁻¹

theorem matrixFieldAction_injective : Function.Injective (matrixFieldAction n hn) :=
  matrixAction_faithful n hn _ (matrixAction_pole n hn _ (matrixFieldAction_coordinate n hn))

def matrixGaloisEquiv : G n ≃* (K ≃ₐ[Q] K) :=
  MulEquiv.ofBijective _ (planeAction_bijective n _ (matrixFieldAction_injective n hn) hn)

def explicitPublishedSuzukiCover {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra (LaurentSeries k) Ω]
    (v : Valuation Ω NNReal)
    (orbits : CompleteFibreInertiaOrbits («k» := k) (wildInverseCoordinate («k» := k))⁻¹ v) :
    PublishedSuzukiCover n v :=
  publishedSuzukiCoverOfMatrix n hn v _ (matrixFieldAction_coordinate n hn) orbits

end Suzuki.GrossPlane
