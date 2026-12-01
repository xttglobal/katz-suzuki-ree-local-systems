/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeSpecBasicUnitNorm

/-! An original cubic deck-product determinant norm propagates onto
every affine principal-open structural section. Localization constructs
the deck section maps and clears invertible denominators. The generator
identities are proved on the charts. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (r : R)

def actualFiniteFreeSpecBasicDeck (σ : S →ₐ[R] S) :
    actualFiniteFreeSpecSourceSections R S r →+* actualFiniteFreeSpecSourceSections R S r :=
  IsLocalization.map (actualFiniteFreeSpecSourceSections R S r) σ.toRingHom
    (M := Submonoid.powers (algebraMap R S r))
    (T := Submonoid.powers (algebraMap R S r))
    (Submonoid.powers_le.mpr (by
      change σ (algebraMap R S r) ∈ Submonoid.powers (algebraMap R S r)
      rw [σ.commutes]
      exact Submonoid.mem_powers _))

theorem actualFiniteFreeSpecBasicDeck_generator (σ : S →ₐ[R] S) (x : S) :
    actualFiniteFreeSpecBasicDeck R S r σ
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) x) =
      algebraMap S (actualFiniteFreeSpecSourceSections R S r) (σ x) :=
  IsLocalization.map_eq _ x

private theorem deckProduct_clearDenominator
    {A B : Type u} [CommRing A] [CommRing B]
    (N : B →* A) (k : A →+* B) (σ τ : B →+* B)
    (z d x : B) (hd : IsUnit d) (hz : z*d=x)
    (hNx : k (N x) = x*σ x*τ x) (hNd : k (N d) = d^3)
    (hσd : σ d=d) (hτd : τ d=d) :
    k (N z)=z*σ z*τ z := by
  apply (hd.pow 3).mul_right_cancel
  have hN : k (N z) * d^3 = k (N x) := by
    calc
      _ = k (N z) * k (N d) := congrArg (fun a => k (N z)*a) hNd.symm
      _ = k (N (z*d)) := by rw [N.map_mul, map_mul]
      _ = k (N x) := congrArg (fun a => k (N a)) hz
  have hσ : σ z*d=σ x := by
    simpa only [map_mul, hσd] using congrArg σ hz
  have hτ : τ z*d=τ x := by
    simpa only [map_mul, hτd] using congrArg τ hz
  calc
    _ = x*σ x*τ x := hN.trans hNx
    _ = (z*d)*(σ z*d)*(τ z*d) := by rw [hz, hσ, hτ]
    _ = _ := by ring

variable [Module.Free R S] [Module.Finite R S]

theorem actualFiniteFreeSpecBasicNorm_deckProduct
    (σ τ : S →ₐ[R] S)
    (hN : ∀ x : S, algebraMap R S (Algebra.norm R x)=x*σ x*τ x)
    (z : actualFiniteFreeSpecSourceSections R S r) :
    letI := actualFiniteFreeSpecBasicAlgebra R S r
    actualFiniteFreeSpecBasicCoefficientMap R S r
      (Algebra.norm (actualFiniteFreeSpecBaseSections R r) z) =
        z * actualFiniteFreeSpecBasicDeck R S r σ z *
          actualFiniteFreeSpecBasicDeck R S r τ z := by
  letI := actualFiniteFreeSpecBasicAlgebra R S r
  let B := actualFiniteFreeSpecSourceSections R S r
  let A := actualFiniteFreeSpecBaseSections R r
  let i := algebraMap S B
  let k := actualFiniteFreeSpecBasicCoefficientMap R S r
  let N := Algebra.norm A (S := B)
  let f := actualFiniteFreeSpecBasicDeck R S r σ
  let g := actualFiniteFreeSpecBasicDeck R S r τ
  have hg (x : S) : k (N (i x))=i (algebraMap R S (Algebra.norm R x)) :=
    (congrArg k (actualFiniteFreeSpecBasicNorm_generator R S r x)).trans
      (DFunLike.congr_fun (actualFiniteFreeSpecBasicCoefficientMap_comp R S r)
        (Algebra.norm R x))
  have hx (x : S) : k (N (i x))=i x*f (i x)*g (i x) := by
    calc
      _ = i (algebraMap R S (Algebra.norm R x)) := hg x
      _ = i (x*σ x*τ x) := congrArg i (hN x)
      _ = _ := by
        rw [map_mul, map_mul, actualFiniteFreeSpecBasicDeck_generator,
          actualFiniteFreeSpecBasicDeck_generator]
  obtain ⟨x, _, d, hz, _⟩ := IsLocalization.surj₂
    (Submonoid.powers (algebraMap R S r)) B z 0
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp d.property
  have hσd : σ (d:S)=(d:S) := by
    rw [← hm, map_pow, σ.commutes]
  have hτd : τ (d:S)=(d:S) := by
    rw [← hm, map_pow, τ.commutes]
  have hfd : f (i d)=i d :=
    (actualFiniteFreeSpecBasicDeck_generator R S r σ d).trans (congrArg i hσd)
  have hgd : g (i d)=i d :=
    (actualFiniteFreeSpecBasicDeck_generator R S r τ d).trans (congrArg i hτd)
  have hNd : k (N (i d))=(i d)^3 := by
    calc
      _ = i d*f (i d)*g (i d) := hx d
      _ = (i d)^3 := by rw [hfd,hgd]; ring
  exact deckProduct_clearDenominator N k f g z (i d) (i x)
    (IsLocalization.map_units B d) hz (hx x) hNd hfd hgd

end Ladic
