/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedGeometricImage
import Ree.MatrixSimple
import Mathlib.Topology.Algebra.Group.Basic

/-! A semilinear lift determines the arithmetic descent of a centerless
finite geometric quotient. The label is characterized by its conjugation
on the original finite image. -/
noncomputable section
namespace Ree.MarkedArithmetic
open Function
set_option autoImplicit false
variable {G Γ Δ T : Type*} [Group G] [Group Γ] [Group Δ] [Group T]
    [Finite G] [TopologicalSpace Γ]
    (A : Γ →* T) (R : G →* T)

def Implements (γ : Γ) (u : G) : Prop :=
  ∀ z : G, A γ * R z * (A γ)⁻¹ = R (u*z*u⁻¹)

private theorem implements_mul {γ δ : Γ} {u v : G}
    (h : Implements A R γ u) (k : Implements A R δ v) :
    Implements A R (γ*δ) (u*v) := by
  intro z
  calc
    _ = A γ * (A δ * R z * (A δ)⁻¹) * (A γ)⁻¹ := by rw [map_mul]; group
    _ = A γ * R (v*z*v⁻¹) * (A γ)⁻¹ := by rw [k z]
    _ = R (u*(v*z*v⁻¹)*u⁻¹) := h _
    _ = _ := by congr 1; group

private theorem implements_inv {γ : Γ} {u : G} (h : Implements A R γ u) :
    Implements A R γ⁻¹ u⁻¹ := by
  intro z
  have e := h (u⁻¹*z*u)
  have eq : u*(u⁻¹*z*u)*u⁻¹=z := by group
  rw [eq] at e
  rw [map_inv,inv_inv,← e]
  group

private theorem implements_one : Implements A R 1 1 := by intro z; simp

private theorem implements_unique (inj : Injective R) (center : Function.Injective (MulAut.conj : G →* MulAut G))
    {γ : Γ} {u v : G} (h : Implements A R γ u) (k : Implements A R γ v) : u=v := by
  apply center
  ext z
  exact inj ((h z).symm.trans (k z))

private def labelled : Subgroup Γ where
  carrier := {γ | ∃ u, Implements A R γ u}
  one_mem' := ⟨1,implements_one A R⟩
  mul_mem' := by rintro _ _ ⟨u,h⟩ ⟨v,k⟩; exact ⟨u*v,implements_mul A R h k⟩
  inv_mem' := by rintro _ ⟨u,h⟩; exact ⟨u⁻¹,implements_inv A R h⟩

/-- The finite union over all deck labels is closed as soon as the
individual conjugation comparisons are closed. -/
theorem exists_arithmetic_labels (inj : Injective R) (center : Injective (MulAut.conj : G →* MulAut G))
    (j : Δ →* Γ) (μ : Δ →* G) (base : ∀ z, A (j z) = R (μ z))
    (F : Γ) (u : G) (atF : Implements A R F u)
    (dense : Dense (Subgroup.closure ((j.range : Set Γ) ∪ {F}) : Set Γ))
    (closed : ∀ a : G, IsClosed {γ | Implements A R γ a}) :
    ∃ B : Γ →* G, B.comp j=μ ∧ B F=u ∧ ∀ γ, Implements A R γ (B γ) := by
  classical
  have geom (z : Δ) : Implements A R (j z) (μ z) := by
    intro k
    rw [base]
    simp only [map_mul,map_inv]
  have hclosed : IsClosed (labelled A R : Set Γ) := by
    change IsClosed {γ | ∃ u, Implements A R γ u}
    rw [show {γ | ∃ u, Implements A R γ u} = ⋃ u : G, {γ | Implements A R γ u} by
      ext; simp]
    exact isClosed_iUnion_of_finite closed
  have small : Subgroup.closure ((j.range : Set Γ) ∪ {F}) ≤ labelled A R := by
    apply (Subgroup.closure_le _).mpr
    rintro γ (⟨z,rfl⟩ | rfl)
    · exact ⟨μ z,geom z⟩
    · exact ⟨u,atF⟩
  have all (γ : Γ) : ∃ a, Implements A R γ a :=
    closure_minimal small hclosed (dense γ)
  let B : Γ →* G := {
    toFun := fun γ => (all γ).choose
    map_one' := implements_unique A R inj center (all 1).choose_spec (implements_one A R)
    map_mul' := fun γ δ => implements_unique A R inj center (all (γ*δ)).choose_spec
      (implements_mul A R (all γ).choose_spec (all δ).choose_spec) }
  exact ⟨B,MonoidHom.ext (fun z => implements_unique A R inj center (all (j z)).choose_spec (geom z)),
    implements_unique A R inj center (all F).choose_spec atF,fun z => (all z).choose_spec⟩

/-- Entrywise continuity can be used on any faithful ambient topological
monoid, including a matrix ring. Only multiplication by constants occurs. -/
theorem implements_closed {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] (v : T →* M) (inj : Injective v)
    (cont : Continuous (fun γ => v (A γ))) (u : G) :
    IsClosed {γ | Implements A R γ u} := by
  have eq : {γ | Implements A R γ u} =
      ⋂ z : G, {γ | v (A γ)*v (R z)=v (R (u*z*u⁻¹))*v (A γ)} := by
    ext γ
    simp only [Set.mem_setOf_eq,Set.mem_iInter, Implements, ← map_mul, inj.eq_iff]
    exact forall_congr' fun z => mul_inv_eq_iff_eq_mul
  rw [eq]
  exact isClosed_iInter fun z => isClosed_eq (cont.mul continuous_const) (continuous_const.mul cont)

/-- The fibers of the deck-label map are closed. A finite target then
gives continuity for its discrete topology. -/
theorem labels_continuous [TopologicalSpace G] (B : Γ →* G) (inj : Injective R)
    (center : Injective (MulAut.conj : G →* MulAut G))
    (labels : ∀ γ, Implements A R γ (B γ))
    (closed : ∀ a : G, IsClosed {γ | Implements A R γ a}) : Continuous B := by
  apply continuous_iff_isClosed.mpr
  intro S _
  have he : (B ⁻¹' S) = ⋃ a : S, {γ | Implements A R γ a.val} := by
    ext γ
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨B γ,h⟩,labels γ⟩
    · rintro ⟨a,h⟩
      exact (implements_unique A R inj center (labels γ) h).symm ▸ a.property
  rw [he]
  exact isClosed_iUnion_of_finite fun a => closed a.val

theorem ree_conj_injective {n : ℕ} (hn : 1≤n) :
    Injective (MulAut.conj : ReeMatrixGroup n →* MulAut (ReeMatrixGroup n)) := by
  letI := matrixGroup_isSimple n hn
  have center : Subgroup.center (ReeMatrixGroup n) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (ReeMatrixGroup n)) inferInstance with h|h
    · exact h
    · have h' := (commutator_eq_bot_iff_center_eq_top (G := ReeMatrixGroup n)).mpr h
      rw [matrixGroup_perfect n hn] at h'
      exact False.elim (top_ne_bot h')
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  rw [← center,Subgroup.mem_center_iff]
  intro z
  have he := DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) z
  change x*z*x⁻¹=z at he
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

end Ree.MarkedArithmetic
