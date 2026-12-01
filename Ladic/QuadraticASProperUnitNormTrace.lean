/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperChartNorm
import Ladic.ActualFiniteFreeAffineUnitNormDeckTrace

/- Determinant-unit sheaf norms on the two Gaussian quadratic charts.
Their pullback is identity plus the geometric reversal, proved on every
principal structural open. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial AlgebraicGeometry CategoryTheory Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem clearDenominator {A B : Type u} [CommRing A] [CommRing B]
    (N : B →* A) (k : A →+* B) (sigma : B →+* B) (z d x : B)
    (hd : IsUnit d) (hz : z * d = x) (hNx : k (N x) = x * sigma x)
    (hNd : k (N d) = d ^ 2) (hsd : sigma d = d) : k (N z) = z * sigma z := by
  apply (hd.pow 2).mul_right_cancel
  have hN : k (N z) * d ^ 2 = k (N x) := by
    calc
      _ = k (N z) * k (N d) := congrArg (fun a => k (N z) * a) hNd.symm
      _ = k (N (z * d)) := by rw [N.map_mul, map_mul]
      _ = k (N x) := congrArg (fun a => k (N a)) hz
  have hs : sigma z * d = sigma x := by
    simpa only [map_mul, hsd] using congrArg sigma hz
  calc
    _ = x * sigma x := hN.trans hNx
    _ = (z * d) * (sigma z * d) := by rw [hz, hs]
    _ = _ := by ring

private theorem quadraticBasicNorm_trace
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (r : R) (sigma : S →ₐ[R] S)
    (hN : ∀ x : S, algebraMap R S (Algebra.norm R x) = x * sigma x)
    (z : actualFiniteFreeSpecSourceSections R S r) :
    letI := actualFiniteFreeSpecBasicAlgebra R S r
    actualFiniteFreeSpecBasicCoefficientMap R S r
      (Algebra.norm (actualFiniteFreeSpecBaseSections R r) z) =
        z * actualFiniteFreeSpecBasicDeck R S r sigma z := by
  letI := actualFiniteFreeSpecBasicAlgebra R S r
  let B := actualFiniteFreeSpecSourceSections R S r
  let A := actualFiniteFreeSpecBaseSections R r
  let i := algebraMap S B
  let k := actualFiniteFreeSpecBasicCoefficientMap R S r
  let N := Algebra.norm A (S := B)
  let f := actualFiniteFreeSpecBasicDeck R S r sigma
  have hg (x : S) : k (N (i x)) = i (algebraMap R S (Algebra.norm R x)) :=
    (congrArg k (actualFiniteFreeSpecBasicNorm_generator R S r x)).trans
      (DFunLike.congr_fun (actualFiniteFreeSpecBasicCoefficientMap_comp R S r) (Algebra.norm R x))
  have hx (x : S) : k (N (i x)) = i x * f (i x) := by
    calc
      _ = i (algebraMap R S (Algebra.norm R x)) := hg x
      _ = i (x * sigma x) := congrArg i (hN x)
      _ = _ := by rw [map_mul, actualFiniteFreeSpecBasicDeck_generator]
  obtain ⟨x, _, d, hz, _⟩ := IsLocalization.surj₂
    (Submonoid.powers (algebraMap R S r)) B z 0
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp d.property
  have hsd : sigma (d : S) = (d : S) := by rw [← hm, map_pow, sigma.commutes]
  have hfd : f (i d) = i d :=
    (actualFiniteFreeSpecBasicDeck_generator R S r sigma d).trans (congrArg i hsd)
  have hNd : k (N (i d)) = (i d) ^ 2 := by
    calc
      _ = i d * f (i d) := hx d
      _ = (i d) ^ 2 := by rw [hfd]; ring
  exact clearDenominator N k f z (i d) (i x) (IsLocalization.map_units B d) hz (hx x) hNd hfd

private theorem quadraticUnitSheafNorm_trace
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (sigma : S →ₐ[R] S)
    (hN : ∀ x : S, algebraMap R S (Algebra.norm R x) = x * sigma x) :
    actualFiniteFreeAffineUnitSheafNorm R S ≫ actualFiniteFreeAffineUnitBaseChange R S =
      𝟙 (actualFiniteFreeAffineUnitPushforward R S) + actualFiniteFreeAffineDeckUnitEnd R S sigma := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext (actualFiniteFreeAffineUnitPushforward R S).obj
    (actualFiniteFreeAffineUnitPushforward R S) PrimeSpectrum.isBasis_basic_opens
  intro r
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change (actualFiniteFreeAffineUnitBaseChange R S).hom.app (op (PrimeSpectrum.basicOpen r))
      ((actualFiniteFreeAffineUnitSheafNorm R S).hom.app (op (PrimeSpectrum.basicOpen r)) z) =
    z + (actualFiniteFreeAffineDeckUnitEnd R S sigma).hom.app (op (PrimeSpectrum.basicOpen r)) z
  rw [actualFiniteFreeAffineUnitSheafNorm_basicOpen]
  let w : Additive ((actualFiniteFreeSpecSourceSections R S r)ˣ) := z
  let d : Additive ((actualFiniteFreeSpecSourceSections R S r)ˣ) :=
    (actualFiniteFreeAffineDeckUnitEnd R S sigma).hom.app (op (PrimeSpectrum.basicOpen r)) z
  have hs : d = Additive.ofMul
      (Units.map (actualFiniteFreeSpecBasicDeck R S r sigma).toMonoidHom w.toMul) :=
    actualFiniteFreeAffineDeckUnitEnd_basicOpen R S sigma r w.toMul
  change Additive.ofMul (Units.map (actualFiniteFreeSpecBasicCoefficientMap R S r).toMonoidHom
      (actualFiniteFreeSpecBasicUnitNorm R S r w.toMul)) = w + d
  calc
    _ = w + Additive.ofMul
        (Units.map (actualFiniteFreeSpecBasicDeck R S r sigma).toMonoidHom w.toMul) := by
      change Additive.ofMul (Units.map (actualFiniteFreeSpecBasicCoefficientMap R S r).toMonoidHom
          (actualFiniteFreeSpecBasicUnitNorm R S r w.toMul)) =
        Additive.ofMul (w.toMul * Units.map (actualFiniteFreeSpecBasicDeck R S r sigma).toMonoidHom w.toMul)
      apply congrArg Additive.ofMul
      apply Units.ext
      exact quadraticBasicNorm_trace R S r sigma hN w.toMul.val
    _ = _ := congrArg (fun a => w + a) hs.symm

variable {K : Type} [Field K] [CharP K 3]

theorem affineChart_unitSheafNorm_trace :
    actualFiniteFreeAffineUnitSheafNorm K[X] (AffineAlgebra K) ≫
        actualFiniteFreeAffineUnitBaseChange K[X] (AffineAlgebra K) =
      𝟙 (actualFiniteFreeAffineUnitPushforward K[X] (AffineAlgebra K)) +
        actualFiniteFreeAffineDeckUnitEnd K[X] (AffineAlgebra K)
          (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toAlgHom :=
  quadraticUnitSheafNorm_trace K[X] (AffineAlgebra K) _ affineChart_norm_reversal

theorem infinityChart_unitSheafNorm_trace :
    actualFiniteFreeAffineUnitSheafNorm K[X] (InfinityAlgebra K) ≫
        actualFiniteFreeAffineUnitBaseChange K[X] (InfinityAlgebra K) =
      𝟙 (actualFiniteFreeAffineUnitPushforward K[X] (InfinityAlgebra K)) +
        actualFiniteFreeAffineDeckUnitEnd K[X] (InfinityAlgebra K)
          (quadraticKummerDeckEquiv (X - X ^ 3 : K[X]) (-1)).toAlgHom :=
  quadraticUnitSheafNorm_trace K[X] (InfinityAlgebra K) _ infinityChart_norm_reversal

end Ladic.GaussianProper
