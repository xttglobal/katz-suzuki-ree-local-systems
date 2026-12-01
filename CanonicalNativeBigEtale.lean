/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NativeGeometricOpenComparison
import ChartCohomologyCoefficientMaps

/-! The comparison input is the finite constant degree-one case of
Bhatt–Scholze, Proposition 5.2.6, together with big/small étale
cohomology comparison (Stacks Project, Tag 03YX). Its inverse is
natural in open immersions and changes of finite cyclic coefficients. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option Elab.async false
local instance canonicalSiteGrothendieck {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D) : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} D := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
variable (P : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "K(" X ")" => Scheme.etaleTopology.over X
local notation "Cyc(" r ")" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
def bigEtaleToNativeFinite (r : ℕ) : ((constantSheaf K(P) Ab.{1}).obj Cyc(r)).H.{1} 1 →+ ellAdicFiniteHOne P ℓ r :=
  geometricCohomology (ProEt.forget P) (ProEt.topology P) K(P) Cyc(r) 1

def FiniteBigEtaleComparison : Prop := ∀ r : ℕ, Function.Bijective (bigEtaleToNativeFinite P ℓ r)

variable (comparison : FiniteBigEtaleComparison P ℓ)
def canonicalNativeBigEtale (r : ℕ) : ellAdicFiniteHOne P ℓ r ≃+ ((constantSheaf K(P) Ab.{1}).obj Cyc(r)).H.{1} 1 :=
  (AddEquiv.ofBijective (bigEtaleToNativeFinite P ℓ r) (comparison r)).symm

theorem canonicalNativeBigEtale_apply (r : ℕ) (x : ellAdicFiniteHOne P ℓ r) :
    bigEtaleToNativeFinite P ℓ r (canonicalNativeBigEtale P ℓ comparison r x) = x :=
  (canonicalNativeBigEtale P ℓ comparison r).symm_apply_apply x

theorem canonicalNativeBigEtale_open {Q : Scheme.{0}} (j : Q ⟶ P) [IsOpenImmersion j]
    (cq : FiniteBigEtaleComparison Q ℓ) (r : ℕ) (x : ellAdicFiniteHOne P ℓ r) :
    canonicalNativeBigEtale Q ℓ cq r (ellAdicFiniteCohomologyPullback j ℓ r 1 x) =
      geometricCohomology (Over.map j) K(Q) K(P) Cyc(r) 1 (canonicalNativeBigEtale P ℓ comparison r x) := by
  apply (cq r).injective
  rw [canonicalNativeBigEtale_apply]
  change _ = geometricCohomology (ProEt.forget Q) (ProEt.topology Q) K(Q) Cyc(r) 1 _
  rw [bigEtaleToProetale_geometric_naturality,← nativeGeometricOpen_cohomology]
  exact congrArg (ellAdicFiniteCohomologyPullback j ℓ r 1) (canonicalNativeBigEtale_apply P ℓ comparison r x).symm

theorem canonicalNativeBigEtale_coefficients {r s : ℕ} (a : Cyc(r) ⟶ Cyc(s)) (x : ellAdicFiniteHOne P ℓ r) :
    canonicalNativeBigEtale P ℓ comparison s (Sheaf.H.map ((constantSheaf (ProEt.topology P) Ab.{1}).map a) 1 x) =
      Sheaf.H.map ((constantSheaf K(P) Ab.{1}).map a) 1 (canonicalNativeBigEtale P ℓ comparison r x) := by
  apply (comparison s).injective
  rw [canonicalNativeBigEtale_apply]
  let N := geometricCohomologyNat (ProEt.forget P) (ProEt.topology P) K(P) 1
  let y := canonicalNativeBigEtale P ℓ comparison r x
  have h := ConcreteCategory.congr_hom (N.naturality a) y
  change bigEtaleToNativeFinite P ℓ s (Sheaf.H.map ((constantSheaf K(P) Ab.{1}).map a) 1 y) =
    Sheaf.H.map ((constantSheaf (ProEt.topology P) Ab.{1}).map a) 1 (bigEtaleToNativeFinite P ℓ r y) at h
  rw [show bigEtaleToNativeFinite P ℓ r y = x from canonicalNativeBigEtale_apply P ℓ comparison r x] at h
  exact h.symm

end Katz.AnalyticSite
