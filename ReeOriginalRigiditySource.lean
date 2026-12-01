/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePolynomialRigiditySource
import ReeInertiaRangeRigiditySource

/-! Apply the published polynomial Fourier rigidity theorem to Katz's
original affine sheaf. The finite candidate's continuity, the degree and
character data, and the equality with full inertia at infinity are
checked on the objects.

The external hypothesis is the general published Fourier rigidity
theorem in the continuous-coefficient sheaf model. Its classical proof
uses Fourier preservation of the middle-extension rigidity index and the
projective Euler–Poincaré and duality argument. The local application
here uses the étale invariance for relative Frobenius and surjectivity
for the dense open immersion to descend continuity. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.PolynomialFourier Polynomial Representation
open Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 5000
variable {n : ℕ} (hn : 1≤n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
variable (lisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))
local notation "Ω" => LaurentTower.Constants n
local notation "E" => AlgebraicClosure (primeCoefficientField 3 ℓ)
local instance : Algebra Ω (reeLaurentClosure n) := signedChartLaurentConstants n
local instance : TopologicalSpace (ReeMatrixGroup n) := ⊥
local instance : DiscreteTopology (ReeMatrixGroup n) := ⟨rfl⟩
local instance (m : ℕ) : Fintype (ReeField m) := Fintype.ofFinite _
local instance (m : ℕ) : DecidableEq (ReeField m) := Classical.decEq _

theorem reeKatzAffineOnePunctureRigidity_of_source (hℓ : ℓ≠3)
    (fourier : QuadraticPolynomialPhysicalRigidity) (frob : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity) : reeKatzAffineOnePunctureRigidity hn ℓ std lisse := by
  classical
  let x := reeOriginalKummerPoint hn
  have hx : x ≫ reeMarkedKummerToFree hn=reeFreeGroupPoint n := (reeMarkedKummer_point_exists hn).choose_spec
  let j := reeOriginalFourierPoint x
  let a := realizedOriginalAffine ℓ std lisse x
  let R := scalarExtension E a.basis a.action
  let m := matrixRepresentation (matrixDegreeDRep («E» := E) n)
  have unit : IsUnit (ℓ : Polynomial Ω) := by
    rw [←map_natCast (C : Ω →+* Polynomial Ω)]
    exact ((isUnit_iff_ne_zero).mpr (NeZero.ne (ℓ : Ω))).map C
  let f := katzPoly (k := Ω) n
  have deg : f.natDegree=D n := by
    simpa only [DefiningField.prymPhase,C_0,zero_mul,add_zero,f] using DefiningField.prymPhase_degree n (0 : Ω)
  have big : 3≤D n := by
    rw [D_sub_one]
    have h := q_gt_one n
    have hh := Nat.mul_le_mul (show 2≤q n from h) (show 1≤q n-1 by omega)
    omega
  have prime : ¬3∣D n := by rw [Nat.dvd_iff_mod_eq_zero,D_mod_three]; decide
  have native : reeKatzAffineSheaf (n := n) ℓ=twistedPolynomialSheaf ℓ f := (quadraticFourier_original ℓ n).symm
  intro deck inj hsub gA hg localMap candidate loc
  change Nonempty (Representation.Equiv R (m.comp gA))
  obtain ⟨chart,range⟩ := reeRigidityFullInertiaRange hn x hx deck inj hsub
  have cont := reeRigidCompetitor_continuous hn x hx deck inj hsub gA hg frob openSurj
  apply fourier ℓ hℓ f (D n) deg big prime j _ chart std _ native unit lisse gA cont m
  obtain ⟨e⟩ := loc
  refine ⟨e.toLinearEquiv,?_⟩
  intro s v
  have h := Set.mem_range_self (f := chart.loop) s
  rw [range] at h
  obtain ⟨g,hg'⟩ := h
  rw [←hg']
  exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v

end Ree.RationalEquationField
