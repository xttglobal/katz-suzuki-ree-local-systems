/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiTorusFillingSource
import SuzukiKatzOriginalAffineEndpoint
import SuzukiInverseKummerOpen

/-! Gross, *Rigid local systems on Gₘ with finite monodromy*, §1 (the Coxeter torus order
table, row d=4) and the corollary to Theorem 1, parts (c)–(d), give cyclic geometric inertia
of order q−2q₀+1 at τ=0. In our inverse coordinate 1/τ this is infinity. For bᵉ=1/τ it is
the added point b⁻¹=0. The order is odd for every q=2^(2n+1), including q=8, where it is 5.
Abhyankar's lemma supplies the triviality on the upper local inertia. The open normal
subgroup form of the étale inertia criterion then gives a factorization on A¹.

https://people.math.harvard.edu/~gross/preprints/rigid.pdf
https://stacks.math.columbia.edu/tag/0BRM
https://stacks.math.columbia.edu/tag/0BTD
-/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
local notation "k" => GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
    (P : PublishedSuzukiCover n C.value) (subgroup : ConnectedRegularCoverSubgroup)
local notation "Dgm" => closureKummerRigidityDiagram n C K subgroup
local notation "deck" => closureKummerDeck n C K
local notation "gross" => closureGrossQuotient n C P
local notation "iZero" => closureTameInertia n C K
local notation "y" => closureWildPoint n C

theorem closureGrossFilling_of_source (normal : NormalOpenFundamentalSurjectivity)
    (inertia : TorusPowerInertiaGeneration) : closureGrossFilling n C K P subgroup := by
  intro unramified
  letI := closure_extends_laurent n C
  letI : TopologicalSpace (G n) := ⊥
  letI : DiscreteTopology (G n) := ⟨rfl⟩
  have cont : Continuous (gross) := torsorFiberMonodromy_continuous _ P.Y P.action P.p P.regular
  have op : IsOpen (gross).ker.carrier :=
    cont.isOpen_preimage {1} (isOpen_discrete _)
  have inc : (Dgm).cover.range ⊓ (iZero).range ≤ (gross).ker := by
    rintro a ⟨⟨u,hu⟩,⟨s,rfl⟩⟩
    have hk : s ∈ ((deck).comp iZero).ker := by
      change iZero s ∈ (deck).ker
      rw [←hu,←DFunLike.congr_fun (Dgm).overCover u]
      exact ((Dgm).identify u).property
    exact unramified ⟨s,hk⟩
  have kernel := inertia C.value C.dense (e n) (e_pos n) (suzukiKummer_nonzero k n)
    K.point.val y K.point.property K.path (gross).ker inferInstance op inc
  let q := (Dgm).fillKernel
  let g := (gross).comp (deck).ker.subtype
  have surj : Function.Surjective q := (inverseKummerFundamental_onto k normal K.point.val).comp
    (Dgm).identify.symm.surjective
  apply finiteActionExtension q g surj
  intro a ha
  let u := (Dgm).identify.symm a
  have hu : u ∈ (Dgm).fill.ker := ha
  have hg : (gross) ((Dgm).cover u) = 1 := kernel hu
  have he := (DFunLike.congr_fun (Dgm).overCover u).symm
  change (Dgm).cover u = ((Dgm).identify ((Dgm).identify.symm a)).val at he
  rw [MulEquiv.apply_symm_apply] at he
  change (gross) a.val = 1
  rwa [he] at hg

/-- The finite homomorphism on the filled inverse Kummer line. Its
restriction is exactly the marked pullback of the Gross quotient. -/
theorem closureGrossAffineExtension (normal : NormalOpenFundamentalSurjectivity)
    (inertia : TorusPowerInertiaGeneration) (ramification : LaurentKummerRamification) :
    ∃ gA : FiniteEtaleFundamentalGroup (closureKummerAffinePoint n C K) →* G n,
      gA.comp (Dgm).fillKernel = (gross).comp (deck).ker.subtype := by
  letI := closure_extends_laurent n C
  have tame := suzukiKummerBranchInputs («k» := k) C.value C.dense n K.path K.action K.point K.regular
    ramification P.Y P.action P.p P.regular (P.tame K.path)
  apply closureGrossFilling_of_source n C K P subgroup normal inertia
  exact tame.1

end Suzuki.GrossMonodromy
