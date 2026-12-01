/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafKernel
public import Ladic.KummerLocalRoots
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The nth-power map is locally surjective: the finite etale nth-root
cover is contained in the image sieve of every unit section. -/
theorem proetaleMultiplicativePower_locallySurjective (X : Scheme.{u})
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    Sheaf.IsLocallySurjective (proetaleMultiplicativePower X n) where
  imageSieve_mem {U} a := by
    let a' : Additive Γ(U.left, ⊤)ˣ := a
    have hU : IsUnit (n : Γ(U.left, ⊤)) := by
      simpa only [map_natCast] using hnUnit.map U.hom.appTop.hom
    obtain ⟨V, f, hcover, b, hb⟩ :=
      proetale_exists_unit_root U n hn a'.toMul hU
    have hf : Presheaf.imageSieve (proetaleMultiplicativePower X n).hom a f := by
      refine ⟨Additive.ofMul b, ?_⟩
      change Additive.ofMul (b ^ n) =
        Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom a'.toMul)
      exact congrArg (Additive.ofMul : Γ(V.left, ⊤)ˣ → Additive Γ(V.left, ⊤)ˣ) hb
    apply (ProEt.topology X).superset_covering _ hcover
    intro W g hg
    obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff (fun _ : Unit => V) (fun _ => f) g).mp hg
    exact (Presheaf.imageSieve (proetaleMultiplicativePower X n).hom a).downward_closed hf k

/-- This epimorphism assertion uses separatedness only; it does not
assume small-universe sheafification of the pro-etale site. -/
theorem proetaleMultiplicativePower_epi (X : Scheme.{u})
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    Epi (proetaleMultiplicativePower X n) := by
  letI := proetaleMultiplicativePower_locallySurjective X n hn hnUnit
  infer_instance

/-- Raise the sheaves to the universe in which the small pro-etale site
has the already proved Grothendieck abelian structure. -/
def proetaleAbLift (X : Scheme.{u}) :
    Sheaf (ProEt.topology X) Ab.{u} ⥤ Sheaf (ProEt.topology X) Ab.{u + 1} :=
  sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1, u}

instance proetaleAbLift_additive (X : Scheme.{u}) : (proetaleAbLift X).Additive where
  map_add := by intros; rfl

instance proetaleAbLift_preservesFiniteLimits (X : Scheme.{u}) :
    PreservesFiniteLimits (proetaleAbLift X) where
  preservesFiniteLimits J _ _ := by
    let G := sheafToPresheaf (ProEt.topology X) Ab.{u + 1}
    haveI : PreservesLimitsOfShape J (proetaleAbLift X ⋙ G) := by
      change PreservesLimitsOfShape J
        (sheafToPresheaf (ProEt.topology X) Ab.{u} ⋙
          (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u})
      infer_instance
    exact preservesLimitsOfShape_of_reflects_of_preserves (proetaleAbLift X) G

def largeProetaleMultiplicativeGroup (X : Scheme.{u}) :
    Sheaf (ProEt.topology X) Ab.{u + 1} :=
  (proetaleAbLift X).obj (proetaleMultiplicativeGroup X)

def largeProetaleMultiplicativePower (X : Scheme.{u}) (n : ℕ) :
    largeProetaleMultiplicativeGroup X ⟶ largeProetaleMultiplicativeGroup X :=
  (proetaleAbLift X).map (proetaleMultiplicativePower X n)

def largeProetaleRootsOfUnity (X : Scheme.{u}) (n : ℕ) :
    Sheaf (ProEt.topology X) Ab.{u + 1} :=
  kernel (largeProetaleMultiplicativePower X n)

/-- The large root sheaf is the lift of the small root sheaf: raising
universes preserves the kernel, rather than changing the sheaf. -/
def largeProetaleRootsOfUnityLiftIso (X : Scheme.{u}) (n : ℕ) :
    (proetaleAbLift X).obj (proetaleRootsOfUnity X n) ≅ largeProetaleRootsOfUnity X n :=
  PreservesKernel.iso (proetaleAbLift X) (proetaleMultiplicativePower X n)

theorem largeProetaleMultiplicativePower_locallySurjective (X : Scheme.{u})
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    Sheaf.IsLocallySurjective (largeProetaleMultiplicativePower X n) where
  imageSieve_mem {U} a := by
    have h := proetaleMultiplicativePower_locallySurjective X n hn hnUnit
    have he : Presheaf.imageSieve (largeProetaleMultiplicativePower X n).hom a =
        Presheaf.imageSieve (proetaleMultiplicativePower X n).hom a.down := by
      ext V f
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨b.down, congrArg ULift.down hb⟩
      · rintro ⟨b, hb⟩
        exact ⟨ULift.up b, congrArg ULift.up hb⟩
    rw [he]
    exact h.imageSieve_mem a.down

theorem largeProetaleMultiplicativePower_epi (X : Scheme.{u})
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    Epi (largeProetaleMultiplicativePower X n) := by
  letI := largeProetaleMultiplicativePower_locallySurjective X n hn hnUnit
  infer_instance

/-- The Kummer complex of abelian sheaves. -/
def proetaleKummerSequence (X : Scheme.{u}) (n : ℕ) :
    ShortComplex (Sheaf (ProEt.topology X) Ab.{u + 1}) :=
  ShortComplex.mk (kernel.ι (largeProetaleMultiplicativePower X n))
    (largeProetaleMultiplicativePower X n) (kernel.condition _)

/-- The Kummer sequence is short exact when n is positive and invertible on X.
Local surjectivity comes from the constructed finite etale root cover; the
kernel is the root-of-unity sheaf, with its proved lift comparison. -/
theorem proetaleKummerSequence_shortExact (X : Scheme.{u})
    (n : ℕ) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    (proetaleKummerSequence X n).ShortExact := by
  exact {
    exact := ShortComplex.exact_kernel (largeProetaleMultiplicativePower X n)
    mono_f := by
      change Mono (kernel.ι (largeProetaleMultiplicativePower X n))
      infer_instance
    epi_g := by
      change Epi (largeProetaleMultiplicativePower X n)
      exact largeProetaleMultiplicativePower_epi X n hn hnUnit }

end Ladic
