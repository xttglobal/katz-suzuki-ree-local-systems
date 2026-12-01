/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleModuleCoefficients

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

noncomputable def etaleConstantSectionMap :
    (Functor.const X.Etaleᵒᵖ).obj (RingCat.of K) ⟶
      ((etaleRingPushforward X).obj (coefficientRing X K)).obj where
  app U := RingCat.ofHom (ContinuousMap.C : K →+* C(U.unop.left, K))
  naturality U V g := by ext k; rfl

def etaleDiscreteCoefficientFiberOpen (U : X.Etale) (s : C(U.left, K)) (k : K) : U.left.Opens :=
  ⟨s ⁻¹' {k}, s.continuous.isOpen_preimage _ (isOpen_discrete _)⟩

def etaleDiscreteCoefficientFiber (U : X.Etale) (s : C(U.left, K)) (k : K) : X.Etale := by
  letI : Etale U.hom := U.prop
  exact Etale.mk ((etaleDiscreteCoefficientFiberOpen X K U s k).ι ≫ U.hom)

def etaleDiscreteCoefficientFiberInclusion (U : X.Etale) (s : C(U.left, K)) (k : K) :
    etaleDiscreteCoefficientFiber X K U s k ⟶ U :=
  MorphismProperty.Over.homMk (etaleDiscreteCoefficientFiberOpen X K U s k).ι rfl

theorem etaleDiscreteCoefficientFiber_cover (U : X.Etale) (s : C(U.left, K)) :
    Sieve.ofArrows (etaleDiscreteCoefficientFiber X K U s)
      (etaleDiscreteCoefficientFiberInclusion X K U s) ∈ smallEtaleTopology X U := by
  apply (ofArrows_mem_smallEtaleTopology_iff
    (etaleDiscreteCoefficientFiberInclusion X K U s)).mpr
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨s x, ⟨⟨x, rfl⟩, rfl⟩⟩

theorem etaleConstantSectionMap_locallySurjective :
    Presheaf.IsLocallySurjective (smallEtaleTopology X) (etaleConstantSectionMap X K) where
  imageSieve_mem {U} s := by
    change C(U.left, K) at s
    apply (smallEtaleTopology X).superset_covering _ (etaleDiscreteCoefficientFiber_cover X K U s)
    apply (Sieve.generate_le_iff _ _).mpr
    rintro T f ⟨k⟩
    refine ⟨k, ?_⟩
    apply ContinuousMap.ext
    intro x
    exact x.property.symm

omit [DiscreteTopology K] in
theorem etaleConstantSectionMap_locallyInjective :
    Presheaf.IsLocallyInjective (smallEtaleTopology X) (etaleConstantSectionMap X K) where
  equalizerSieve_mem {U} a b h := by
    classical
    by_cases hU : Nonempty U.unop.left
    · have hab : a = b := congrArg
        (fun f : C(U.unop.left, K) => f (Classical.choice hU)) h
      subst b
      simpa only [Presheaf.equalizerSieve_self_eq_top] using
        (smallEtaleTopology X).top_mem U.unop
    · letI : IsEmpty U.unop.left := not_nonempty_iff.mp hU
      have hc := (ofArrows_mem_smallEtaleTopology_iff
        (f := fun i : Empty => (Empty.elim i : Empty.elim i ⟶ U.unop))).mpr
        (Set.eq_univ_of_forall fun x => isEmptyElim x)
      rw [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty, Sieve.generate_bot] at hc
      exact (smallEtaleTopology X).superset_covering bot_le hc

end Ladic
