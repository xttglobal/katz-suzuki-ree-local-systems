/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleAffineDense
public import Ladic.EtaleFamilyFiniteCover

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A small etale covering sieve contains a jointly surjective family of
spectra of etale algebras. -/
theorem etale_cover_affine_refinement (R : Type u) [CommRing R]
    (U : (Spec (.of R)).Etale) (S : Sieve U)
    (hS : S ∈ smallEtaleTopology _ U) :
    ∃ (K : Type u) (B : K → EtaleAlgebra R)
      (f : ∀ k, (etaleAlgebraSpec R).obj (.op (B k)) ⟶ U),
      (∀ k, S (f k)) ∧ ∀ x : U.left, ∃ k, x ∈ Set.range (f k).left := by
  classical
  obtain ⟨C, hOver, hEt, hle⟩ := (mem_smallGrothendieckTopology U S).mp hS
  letI := hOver
  let V (i : C.I₀) : (Spec (.of R)).Etale := (C.X i).asOverProp _ (hEt i)
  let v (i : C.I₀) : V i ⟶ U := (C.f i).asOverProp _
  let D (i : C.I₀) := (V i).left.affineCover
  haveI (i : C.I₀) : Etale (V i).hom := (V i).prop
  haveI (i : C.I₀) (j : (D i).I₀) : IsOpenImmersion ((D i).f j) :=
    inferInstanceAs (IsOpenImmersion ((V i).left.affineCover.f j))
  let W (i : C.I₀) (j : (D i).I₀) : (Spec (.of R)).Etale :=
    Etale.mk ((D i).f j ≫ (V i).hom)
  let w (i : C.I₀) (j : (D i).I₀) : W i j ⟶ V i :=
    MorphismProperty.Over.homMk ((D i).f j)
  haveI (i : C.I₀) (j : (D i).I₀) : IsAffine (W i j).left :=
    inferInstanceAs (IsAffine ((D i).X j))
  let K := Σ i : C.I₀, (D i).I₀
  choose B he using fun k : K => etale_affine_exists_algebra R (W k.1 k.2)
  let e (k : K) := Classical.choice (he k)
  refine ⟨K, B, fun k => (e k).inv ≫ w k.1 k.2 ≫ v k.1, ?_, ?_⟩
  · intro k
    simpa only [Category.assoc] using
      S.downward_closed (hle _ _ ⟨k.1⟩) ((e k).inv ≫ w k.1 k.2)
  · intro x
    obtain ⟨i, y, hy⟩ := C.exists_eq x
    obtain ⟨j, z, hz⟩ := (D i).exists_eq y
    obtain ⟨t, ht⟩ := (inferInstance : Surjective (e ⟨i, j⟩).inv.left).surj z
    refine ⟨⟨i, j⟩, t, ?_⟩
    change (C.f i) ((D i).f j ((e ⟨i, j⟩).inv.left t)) = x
    rw [ht, hz]
    exact hy

/-- Over the affine base itself, the refinement is finite and retains
membership in the original sieve and joint spectral surjectivity. -/
theorem etale_base_cover_finite_refinement (R : Type u) [CommRing R]
    (S : Sieve (Etale.mk (𝟙 (Spec (.of R)))))
    (hS : S ∈ smallEtaleTopology _ _) :
    ∃ (n : ℕ) (B : Fin n → EtaleAlgebra R)
      (f : ∀ k, (etaleAlgebraSpec R).obj (.op (B k)) ⟶ Etale.mk (𝟙 (Spec (.of R)))),
      (∀ k, S (f k)) ∧ ∀ x : PrimeSpectrum R, ∃ k,
        x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B k).obj)) := by
  obtain ⟨K, B, f, hm, hs⟩ := etale_cover_affine_refinement R _ S hS
  have hs' : ∀ x : PrimeSpectrum R, ∃ k,
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B k).obj)) := by
    intro x
    obtain ⟨k, y, hy⟩ := hs x
    have hw := MorphismProperty.Over.w (f k)
    change (f k).left ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj)) at hw
    rw [Category.comp_id] at hw
    exact ⟨k, y, (congrArg (fun g => g y) hw).symm.trans hy⟩
  obtain ⟨n, i, hi⟩ := etaleFamily_finite_subcover R (fun k => (B k).obj) hs'
  exact ⟨n, fun j => B (i j), fun j => f (i j), fun j => hm (i j), hi⟩

end Ladic
