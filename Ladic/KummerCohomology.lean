/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafExact
public import Ladic.KummerCohomologyAdditive
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
The ordinary pro-etale Kummer cohomology sequence. The cohomology groups
are Mathlib's `Sheaf.H`, not newly defined groups. The connecting map is
Yoneda composition with the extension class of the proved Kummer sequence.
This is the usual long exact sequence attached to the classical Kummer
sequence.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w r
namespace Ladic
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

private theorem ringUnitsPower_eq_nsmul {C : Type w} [Category.{v} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{r}) (n : ℕ) :
    ringUnitsPower R n = n • 𝟙 (ringUnitsSheaf R) := by
  ext U a
  let a' : Additive ((R.obj.obj U)ˣ) := a
  change Additive.ofMul (a'.toMul ^ n) = n • a'
  rfl

private theorem kernel_nsmul_id_of_eq {C : Type w} [Category.{v} C]
    [Preadditive C] [HasKernels C] (M : C) (f : M ⟶ M) (n : ℕ)
    (hf : f = n • 𝟙 M) : n • 𝟙 (kernel f) = 0 := by
  apply (cancel_mono (kernel.ι f)).mp
  rw [zero_comp]
  calc
    (n • 𝟙 _) ≫ kernel.ι f = kernel.ι f ≫ (n • 𝟙 M) := by
      simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
        Category.id_comp, Category.comp_id]
    _ = 0 := by rw [← hf]; exact kernel.condition f

attribute [local irreducible] proetaleStructureRing proetaleAbLift ringUnitsSheaf

/-- In additive notation, the power map on units is multiplication by n.
The assertion holds before taking cohomology. -/
theorem largeProetaleMultiplicativePower_eq_nsmul (X : Scheme.{u}) (n : ℕ) :
    largeProetaleMultiplicativePower X n = n • 𝟙 (largeProetaleMultiplicativeGroup X) := by
  change (proetaleAbLift X).map (ringUnitsPower (proetaleStructureRing X) n) =
    n • 𝟙 ((proetaleAbLift X).obj (ringUnitsSheaf (proetaleStructureRing X)))
  rw [ringUnitsPower_eq_nsmul, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id]

attribute [local irreducible] largeProetaleMultiplicativeGroup largeProetaleMultiplicativePower

/-- The cohomology map of nth power is multiplication by n. -/
theorem proetaleMultiplicativePower_cohomology (X : Scheme.{u}) (n i : ℕ)
    (x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) i) :
    Sheaf.H.map.{u + 1, u + 1} (largeProetaleMultiplicativePower X n) i x = n • x :=
  additiveFunctor_map_eq_nsmul (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    (largeProetaleMultiplicativeGroup X) (largeProetaleMultiplicativePower X n) n
    (largeProetaleMultiplicativePower_eq_nsmul X n) x

/-- The root-of-unity sheaf is annihilated by n, also when n=0. This
uses its kernel inclusion, not a sectionwise replacement sheaf. -/
theorem largeProetaleRootsOfUnity_nsmul_id (X : Scheme.{u}) (n : ℕ) :
    n • 𝟙 (largeProetaleRootsOfUnity X n) = 0 :=
  kernel_nsmul_id_of_eq (largeProetaleMultiplicativeGroup X)
    (largeProetaleMultiplicativePower X n) n (largeProetaleMultiplicativePower_eq_nsmul X n)

/-- Every ordinary cohomology group of the root-of-unity sheaf is
n-torsion. Additivity suffices. -/
theorem proetaleRootsOfUnity_cohomology_nsmul (X : Scheme.{u}) (n i : ℕ)
    (x : Sheaf.H.{u + 1, u + 1} (largeProetaleRootsOfUnity X n) i) : n • x = 0 :=
  additiveFunctor_nsmul_of_nsmul_id (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    (largeProetaleRootsOfUnity X n) n (largeProetaleRootsOfUnity_nsmul_id X n) x

variable (X : Scheme.{u}) (n : ℕ) (hn : 0 < n)
  (hnUnit : IsUnit (n : Γ(X, ⊤)))

include hn hnUnit

/-- The canonical connecting homomorphism of the Kummer sequence. -/
def proetaleKummerBoundary (i : ℕ) :
    Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) i →+
      Sheaf.H.{u + 1, u + 1} (largeProetaleRootsOfUnity X n) (i + 1) :=
  (proetaleKummerSequence_shortExact X n hn hnUnit).extClass.postcomp
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift ℤ))) rfl

/-- Exactness at H^i(Gm): the image of root-of-unity cohomology is the
kernel of the nth-power map. -/
theorem proetaleKummerCohomology_exact_at_multiplicative (i : ℕ) :
    Function.Exact
      (Sheaf.H.map.{u + 1, u + 1} (kernel.ι (largeProetaleMultiplicativePower X n)) i)
      (Sheaf.H.map.{u + 1, u + 1} (largeProetaleMultiplicativePower X n) i) := by
  have h := Ext.covariant_sequence_exact₂'.{u + 1}
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift ℤ)))
    (proetaleKummerSequence_shortExact X n hn hnUnit) i
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact h

/-- Exactness before the connecting map: a Kummer class vanishes exactly
when its source cohomology class is in the image of nth power. -/
theorem proetaleKummerCohomology_exact_before_boundary (i : ℕ) :
    Function.Exact (Sheaf.H.map.{u + 1, u + 1} (largeProetaleMultiplicativePower X n) i)
      (proetaleKummerBoundary X n hn hnUnit i) := by
  have h := Ext.covariant_sequence_exact₃'.{u + 1}
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift ℤ)))
    (proetaleKummerSequence_shortExact X n hn hnUnit) i (i + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact h

/-- Exactness at H^(i+1)(mu_n): the connecting image is the kernel of
the morphism induced by the inclusion of roots into units. -/
theorem proetaleKummerCohomology_exact_after_boundary (i : ℕ) :
    Function.Exact (proetaleKummerBoundary X n hn hnUnit i)
      (Sheaf.H.map.{u + 1, u + 1} (kernel.ι (largeProetaleMultiplicativePower X n)) (i + 1)) := by
  have h := Ext.covariant_sequence_exact₁'.{u + 1}
    ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift ℤ)))
    (proetaleKummerSequence_shortExact X n hn hnUnit) i (i + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact h

/-- The H1 image-kernel statement for the root-of-unity inclusion. -/
theorem proetaleKummerH1_image_eq_power_kernel :
    (Sheaf.H.map.{u + 1, u + 1} (kernel.ι (largeProetaleMultiplicativePower X n)) 1).range =
      (Sheaf.H.map.{u + 1, u + 1} (largeProetaleMultiplicativePower X n) 1).ker :=
  (proetaleKummerCohomology_exact_at_multiplicative X n hn hnUnit 1).addMonoidHom_ker_eq.symm

/-- The H0-to-H1 connecting image is exactly the kernel of the H1
inclusion map. -/
theorem proetaleKummerH1_boundary_image_eq_inclusion_kernel :
    (proetaleKummerBoundary X n hn hnUnit 0).range =
      (Sheaf.H.map.{u + 1, u + 1} (kernel.ι (largeProetaleMultiplicativePower X n)) 1).ker :=
  (proetaleKummerCohomology_exact_after_boundary X n hn hnUnit 0).addMonoidHom_ker_eq.symm

end Ladic
