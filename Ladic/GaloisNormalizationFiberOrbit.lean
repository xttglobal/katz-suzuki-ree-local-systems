/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationGlobalFiber
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-! Scheme fibers of an equivariant invariant normalization chart are
single orbits. The inverse ring action retains Spec contravariance. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
open scoped Pointwise
universe u
set_option backward.isDefEq.respectTransparency false

theorem specInverseAction_prime_ideal {B G : Type u}
    [CommRing B] [Group G] [MulSemiringAction G B]
    (g : G) (P : PrimeSpectrum B) :
    ((Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G B g⁻¹))) P).asIdeal =
      g • P.asIdeal := by
  change P.asIdeal.comap (MulSemiringAction.toRingHom G B g⁻¹) = _
  exact (Ideal.pointwise_smul_eq_comap P.asIdeal).symm

theorem normalizationPrimeFiber_exists_action {A B G : Type u}
    [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    {X : Scheme.{u}} (k : Spec (.of B) ⟶ X) (ρ : G →* Aut X)
    (he : ∀ g, Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G B g⁻¹)) ≫ k =
      k ≫ (ρ g).hom)
    (p : Ideal A) (P Q : p.primesOver B) :
    ∃ g : G, (ρ g).hom (k ⟨P.1, P.property.1⟩) = k ⟨Q.1, Q.property.1⟩ := by
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P.1 Q.1 G
  have hp : (Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G B g⁻¹)))
      (⟨P.1, P.property.1⟩ : PrimeSpectrum B) = ⟨Q.1, Q.property.1⟩ := by
    apply PrimeSpectrum.ext
    exact (specInverseAction_prime_ideal g _).trans hg
  refine ⟨g, ?_⟩
  exact (congrArg (fun t : Spec (.of B) ⟶ X => t ⟨P.1, P.property.1⟩) (he g)).symm.trans
    (congrArg k hp)

theorem normalizationChart_same_fiber_exists_action {A B G : Type u}
    [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (k : Spec (.of B) ⟶ X) [IsOpenImmersion k]
    (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hr : ∀ x : X, (∃ q, k q = x) ↔ ∃ v, j v = f x)
    (ρ : G →* Aut X)
    (he : ∀ g, Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G B g⁻¹)) ≫ k =
      k ≫ (ρ g).hom)
    (P : PrimeSpectrum B) (x : X) (hx : f x = f (k P)) :
    ∃ g : G, (ρ g).hom (k P) = x := by
  let p := PrimeSpectrum.comap (algebraMap A B) P
  let E := normalizationFiberEquiv f j k hs hr p
  have hb : j p = f (k P) :=
    (congrArg (fun t : Spec (.of B) ⟶ Y => t P) hs).symm
  let Q := E.symm ⟨x, hx.trans hb.symm⟩
  let P' : p.asIdeal.primesOver B := ⟨P.asIdeal, P.isPrime, Ideal.over_under _⟩
  have hQ : k (⟨Q.1, Q.property.1⟩ : PrimeSpectrum B) = x :=
    congrArg Subtype.val (E.apply_symm_apply ⟨x, hx.trans hb.symm⟩)
  obtain ⟨g, hg⟩ := normalizationPrimeFiber_exists_action k ρ he p.asIdeal P' Q
  exact ⟨g, hg.trans hQ⟩

end Ladic
