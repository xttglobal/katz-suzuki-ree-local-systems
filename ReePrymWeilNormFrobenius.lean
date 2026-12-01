/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilNormKernel
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Frobenius on norm-trivial line bundles, and its conjugacy with the
Frobenius induced on the relative Picard Tate quotient. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Ladic Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable (ℓ : ℕ) [Fact ℓ.Prime] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def normKernelEnd (N : B →+ A) (S : A →+ A) (F : B →+ B) (comm : N.comp F = S.comp N) : N.ker →+ N.ker :=
  (F.comp N.ker.subtype).codRestrict N.ker (fun b => by
    change N (F b) = 0
    rw [show N (F b) = S (N b) from DFunLike.congr_fun comm _,show N b = 0 from b.property,map_zero])

theorem normKernelEnd_inclusion (N : B →+ A) (S : A →+ A) (F : B →+ B) (comm : N.comp F = S.comp N) :
    N.ker.subtype.comp (normKernelEnd N S F comm) = F.comp N.ker.subtype := rfl

theorem normKernelTateEnd_naturality (N : B →+ A) (S : A →+ A) (F : B →+ B) (comm : N.comp F = S.comp N) :
    (rationalTateHom ℓ N.ker.subtype).comp (rationalTateHom ℓ (normKernelEnd N S F comm)) =
      (rationalTateHom ℓ F).comp (rationalTateHom ℓ N.ker.subtype) := by
  rw [← rationalTateHom_comp,← rationalTateHom_comp,normKernelEnd_inclusion]

section
variable {k : Type} [Field k] [Fintype k] {X Y : Scheme.{0}}
variable (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k)) (f : Y ⟶ X) (overBase : f ≫ p = p')
variable (N : NativeGeometricPicard (geometricPicardCurve p') →+ NativeGeometricPicard (geometricPicardCurve p))
variable (d : ℕ) (positive : 0 < d)
variable (ni : N.comp (nativeGeometricPicardPullbackHom (geometricPicardCover p p' f overBase)) =
    d • AddMonoidHom.id (NativeGeometricPicard (geometricPicardCurve p)))
variable (comm : N.comp (nativeGeometricPicardPullbackHom (picardCurveFrobenius p')) =
             (nativeGeometricPicardPullbackHom (picardCurveFrobenius p)).comp N)

abbrev normKernelArithmeticFrobenius := rationalTateHom ℓ (normKernelEnd N
  (nativeGeometricPicardPullbackHom (picardCurveFrobenius p))
  (nativeGeometricPicardPullbackHom (picardCurveFrobenius p')) comm)

theorem normKernelFrobenius_conj :
    (normKernelQuotientEquiv ℓ (nativeGeometricPicardPullbackHom (geometricPicardCover p p' f overBase))
      N d positive ni).conj (normKernelArithmeticFrobenius ℓ p p' N comm) =
    relativePicardFrobenius ℓ p p' f overBase := by
  let e := normKernelQuotientEquiv ℓ (nativeGeometricPicardPullbackHom (geometricPicardCover p p' f overBase))
    N d positive ni
  let U := normKernelArithmeticFrobenius ℓ p p' N comm
  let H := relativePicardFrobenius ℓ p p' f overBase
  let J := rationalTateHom ℓ N.ker.subtype
  let q := (geometricPicardPullback ℓ p p' f overBase).range.mkQ
  have nat : J.comp U = (geometricPicardFrobenius ℓ p').comp J :=
    normKernelTateEnd_naturality ℓ N _ _ comm
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := e.surjective x
  change e (U (e.symm (e w))) = H (e w)
  rw [e.symm_apply_apply]
  change q (J (U w)) = H (q (J w))
  exact congrArg q (LinearMap.congr_fun nat w)

end
end Ree.DefiningField.PrymModel
