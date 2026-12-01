/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRamificationBoundary

/-! Any smooth proper compactification of the given affine equation has
the same rational boundary point. The only theorem of curves used here
is uniqueness of the nonsingular proper model of a one-variable function
field (Stacks Project, Theorem 53.2.6, tag 0BY1). -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Polynomial Ladic InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- A dense affine model common to two nonsingular proper curves
extends uniquely. Here the second curve is the normalization of the
projective line in an arbitrary finite separable function field. -/
def SmoothProperCurveModelUniqueness : Prop :=
  ∀ (k L : Type) [Field k] [CharP k 3] [IsAlgClosed k] [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
    {U P : Scheme} (i : U ⟶ compactCurve k L) [IsOpenImmersion i]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k)) [IsProper p] [Smooth p],
    DenseRange i → DenseRange j → i ≫ (cover k L ≫ RationalBase.structureMap) = j ≫ p →
      ∃ a : P ≅ compactCurve k L, j ≫ a.hom = i ∧ a.hom ≫ (cover k L ≫ RationalBase.structureMap) = p

private theorem section_range_transport {U P X B : Scheme} (j : U ⟶ P) (i : U ⟶ X) (a : P ≅ X)
    (openMap : j ≫ a.hom = i) (z : B ⟶ X) (boundary : Set.range z = (Set.range i)ᶜ) :
    Set.range (z ≫ a.inv) = (Set.range j)ᶜ := by
  ext x
  change (∃ t, a.inv (z t) = x) ↔ ¬∃ u, j u = x
  have hzx : (∃ t, z t = a.hom x) ↔ ¬ ∃ u, i u = a.hom x := by
    change a.hom x ∈ Set.range z ↔ _
    rw [boundary]
    rfl
  have cancel (t : X) : a.hom (a.inv t) = t := congrArg (fun h : X ⟶ X => h t) a.inv_hom_id
  have image (u : U) : a.hom (j u) = i u := congrArg (fun h : U ⟶ X => h u) openMap
  constructor
  · rintro ⟨t,ht⟩ ⟨u,hu⟩
    apply hzx.mp ⟨t,(cancel (z t)).symm.trans (congrArg a.hom ht)⟩
    exact ⟨u,(image u).symm.trans (congrArg a.hom hu)⟩
  · intro h
    obtain ⟨t,ht⟩ := hzx.mpr fun ⟨u,hu⟩ => h ⟨u,a.hom.injective ((image u).trans hu)⟩
    exact ⟨t,a.hom.injective ((cancel _).trans ht)⟩

variable {k : Type} [Field k] [CharP k 3] [IsAlgClosed k] (f : k[X]) {U P : Scheme}
  (e : Spec (.of (PrimeASAlgebra 3 f)) ≅ U) (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Spec (.of k)) [IsProper p] [Smooth p]
  (hbase : e.hom ≫ j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (PrimeASAlgebra 3 f))))
  (dense : DenseRange j) (prime : ¬3∣f.natDegree)

include hbase dense prime in
theorem cubic_anyProperModel (models : SmoothProperCurveModelUniqueness) :
    ∃ a : P ≅ compactCurve k (prymCubicField f), a.hom ≫ cubicStructure f = p ∧
      ∃ z : Spec (.of k) ⟶ P, z ≫ p = 𝟙 _ ∧ Set.range z = (Set.range j)ᶜ := by
  have pos : 0 < f.natDegree := by by_contra! h; exact prime (by simp [show f.natDegree = 0 by omega])
  letI := cubicFunctionFieldStructure f pos prime
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField f) :=
    (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  let i := e.inv ≫ affineCubicChart f pos prime
  have ranges : Set.range i = Set.range (affineCubicChart f pos prime) :=
    e.inv.surjective.range_comp (fun z => affineCubicChart f pos prime z)
  have hi : DenseRange i := by
    change Dense (Set.range i)
    rw [ranges]
    exact cubic_affine_dense f pos prime
  have commute : i ≫ cubicStructure f = j ≫ p := by
    change (e.inv ≫ _) ≫ _ = _
    rw [Category.assoc,cubic_affine_over_constants,← hbase,← Category.assoc,e.inv_hom_id,Category.id_comp]
  obtain ⟨a,ha,base⟩ := models k (prymCubicField f) i j p hi dense commute
  obtain ⟨z,hz,hb⟩ := cubic_affine_boundary f pos prime
  refine ⟨a,base,z ≫ a.inv,?_,section_range_transport j i a ha z (hb.trans (congrArg (·ᶜ) ranges.symm))⟩
  rw [← base]
  simpa only [Category.assoc,Iso.inv_hom_id_assoc] using hz

end Ree.DefiningField.PrymModel
