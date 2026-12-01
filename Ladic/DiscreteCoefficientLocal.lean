/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Ladic.ProetaleCover
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- Constants give continuous coefficient sections on every site object. -/
noncomputable def constantCoefficientMap :
    (Functor.const X.ProEtᵒᵖ).obj (RingCat.of K) ⟶ (coefficientRing X K).obj where
  app U := RingCat.ofHom (ContinuousMap.C : K →+* C(U.unop.left, K))
  naturality U V g := by ext k; rfl

variable [DiscreteTopology K]

def discreteCoefficientFiberOpen (U : X.ProEt) (s : C(U.left, K)) (k : K) : U.left.Opens :=
  ⟨s ⁻¹' {k}, s.continuous.isOpen_preimage _ (isOpen_discrete _)⟩

def discreteCoefficientFiber (U : X.ProEt) (s : C(U.left, K)) (k : K) : X.ProEt := by
  letI : WeaklyEtale U.hom := U.prop
  exact ProEt.mk ((discreteCoefficientFiberOpen X K U s k).ι ≫ U.hom)

def discreteCoefficientFiberInclusion (U : X.ProEt) (s : C(U.left, K)) (k : K) :
    discreteCoefficientFiber X K U s k ⟶ U :=
  MorphismProperty.Over.homMk (discreteCoefficientFiberOpen X K U s k).ι rfl

instance (U : X.ProEt) (s : C(U.left, K)) (k : K) :
    Etale (discreteCoefficientFiberInclusion X K U s k).left :=
  inferInstanceAs (Etale (discreteCoefficientFiberOpen X K U s k).ι)

omit [CommRing K] [IsTopologicalRing K] in
theorem discreteCoefficientFiber_cover (U : X.ProEt) (s : C(U.left, K)) :
    Sieve.ofArrows (discreteCoefficientFiber X K U s)
      (discreteCoefficientFiberInclusion X K U s) ∈ ProEt.topology X U := by
  apply proetale_etale_family_cover
  intro x
  exact ⟨s x, ⟨⟨x, rfl⟩, rfl⟩⟩

theorem constantCoefficientMap_locallySurjective :
    Presheaf.IsLocallySurjective (ProEt.topology X) (constantCoefficientMap X K) where
  imageSieve_mem {U} s := by
    change C(U.left, K) at s
    apply (ProEt.topology X).superset_covering _ (discreteCoefficientFiber_cover X K U s)
    apply (Sieve.generate_le_iff _ _).mpr
    rintro T f ⟨k⟩
    refine ⟨k, ?_⟩
    apply ContinuousMap.ext
    intro x
    exact x.property.symm

omit [DiscreteTopology K] in
theorem constantCoefficientMap_locallyInjective :
    Presheaf.IsLocallyInjective (ProEt.topology X) (constantCoefficientMap X K) where
  equalizerSieve_mem {U} a b h := by
    classical
    by_cases hU : Nonempty U.unop.left
    · have hab : a = b := congrArg
        (fun f : C(U.unop.left, K) => f (Classical.choice hU)) h
      subst b
      simpa only [Presheaf.equalizerSieve_self_eq_top] using (ProEt.topology X).top_mem U.unop
    · letI : IsEmpty U.unop.left := not_nonempty_iff.mp hU
      exact (ProEt.topology X).superset_covering bot_le (ProEt.bot_mem_topology U.unop)

end Ladic
