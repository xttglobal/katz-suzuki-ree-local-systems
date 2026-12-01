/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.SuzukiPerfect

@[expose] public section

/-! **`Sz(q)` is a simple group.**

The proof is the classical one, but arranged so that it uses only the Bruhat
decomposition (`Suzuki.suzukiSimpleGroup_eq_bruhatCell`), the perfectness proved
in `Suzuki.SuzukiPerfect`, and the solvable chain `Z ≤ P ≤ B`.

Let `N` be a normal subgroup of `G = Sz(q)`.

* If `N ≤ B` then conjugating by `w` forces every element of `N` to lie in the
  torus, and conjugating a torus element by `S(1,0)` produces a unipotent element
  of `N`, which must therefore be trivial;  so `N = ⊥`.
* Otherwise `N ⊔ B = ⊤`, because `B` is maximal: a subgroup containing `B` and one
  element of the big cell contains `w`, hence all of `G = ⟨P, w⟩`.  Then in
  `G ⧸ N` the image of `B` is everything, so
  `⊤ = ⁅⊤, ⊤⁆ = ⁅B, B⁆ ≤ P`, then `⊤ = ⁅P, P⁆ ≤ Z`, then `⊤ = ⁅Z, Z⁆ = ⊥`
  (using that `G` is perfect at each step), so `N = ⊤`.
-/

namespace Suzuki

open Matrix

open scoped commutatorElement

variable {n : ℕ}

/-! ### The chain `Z ≤ P ≤ B` of subgroups -/

theorem zero_pow_suzukiTheta : (0 : SuzukiField n) ^ suzukiTheta n = 0 := by
  refine zero_pow ?_
  rw [suzukiTheta_eq]
  exact (Nat.two_pow_pos (n + 1)).ne'

theorem zero_pow_suzukiTheta_succ : (0 : SuzukiField n) ^ (suzukiTheta n + 1) = 0 :=
  zero_pow (Nat.succ_ne_zero _)

theorem suzukiTorus_one : suzukiTorus n 1 = 1 := Units.ext suzukiTorusMatrix_one

/-- The centre `Z = { S(0,b) }` of the unipotent subgroup. -/
noncomputable def centreCell (n : ℕ) : Set (GL (Fin 4) (SuzukiField n)) :=
  Set.range (fun b : SuzukiField n => suzukiUnipotent n 0 b)

theorem centreCell_subset_unipotentCell : centreCell n ⊆ unipotentCell n := by
  rintro _ ⟨b, rfl⟩
  exact ⟨(0, b), rfl⟩

theorem centreCell_mul {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ centreCell n) (hy : y ∈ centreCell n) : x * y ∈ centreCell n := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  refine ⟨b + d, ?_⟩
  rw [unipotent_mul, zero_add, zero_mul, add_zero]

theorem centreCell_inv {x : GL (Fin 4) (SuzukiField n)} (hx : x ∈ centreCell n) :
    x⁻¹ ∈ centreCell n := by
  obtain ⟨b, rfl⟩ := hx
  exact ⟨b, by rw [unipotent_inv, zero_pow_suzukiTheta_succ, add_zero]⟩

/-- The Borel subgroup `B = { S(a,b) M(t) }`. -/
noncomputable def borelSubgroup (n : ℕ) : Subgroup (GL (Fin 4) (SuzukiField n)) where
  carrier := borelCell n
  mul_mem' := borelCell_mul
  one_mem' := one_mem_borelCell
  inv_mem' := borelCell_inv

/-- The unipotent (Sylow `2`-) subgroup `P = { S(a,b) }`. -/
noncomputable def unipotentSubgroup (n : ℕ) : Subgroup (GL (Fin 4) (SuzukiField n)) where
  carrier := unipotentCell n
  mul_mem' := unipotentCell_mul
  one_mem' := one_mem_unipotentCell
  inv_mem' := unipotentCell_inv

/-- The centre `Z` of `P`. -/
noncomputable def centreSubgroup (n : ℕ) : Subgroup (GL (Fin 4) (SuzukiField n)) where
  carrier := centreCell n
  mul_mem' := centreCell_mul
  one_mem' := ⟨0, Units.ext (suzukiUnipotentMatrix_zero n)⟩
  inv_mem' := centreCell_inv

theorem borelSubgroup_le_suzuki : borelSubgroup n ≤ SuzukiSimpleGroup n := by
  rintro x ⟨a, b, t, rfl⟩
  exact Subgroup.mul_mem _ (suzukiUnipotent_mem a b) (suzukiTorus_mem t)

theorem unipotentSubgroup_le_borel : unipotentSubgroup n ≤ borelSubgroup n :=
  unipotentCell_subset_borelCell

theorem centreSubgroup_le_unipotent : centreSubgroup n ≤ unipotentSubgroup n :=
  centreCell_subset_unipotentCell

/-! ### The derived chain -/

/-- The normal form of a product of two Borel elements: the torus parts multiply. -/
theorem borelCell_mul_normal (a b : SuzukiField n) (t : (SuzukiField n)ˣ)
    (c d : SuzukiField n) (s : (SuzukiField n)ˣ) :
    ∃ A B : SuzukiField n,
      suzukiUnipotent n a b * suzukiTorus n t * (suzukiUnipotent n c d * suzukiTorus n s)
        = suzukiUnipotent n A B * suzukiTorus n (t * s) := by
  have key : suzukiUnipotent n a b * suzukiTorus n t *
        (suzukiUnipotent n c d * suzukiTorus n s)
      = suzukiUnipotent n a b *
          (suzukiTorus n t * suzukiUnipotent n c d * (suzukiTorus n t)⁻¹) *
          (suzukiTorus n t * suzukiTorus n s) := by
    group
  rw [key, torus_conj_unipotent, unipotent_mul, torus_mul]
  exact ⟨_, _, rfl⟩

/-- The normal form of the inverse of a Borel element. -/
theorem borelCell_inv_normal (a b : SuzukiField n) (t : (SuzukiField n)ˣ) :
    ∃ A B : SuzukiField n, (suzukiUnipotent n a b * suzukiTorus n t)⁻¹
      = suzukiUnipotent n A B * suzukiTorus n t⁻¹ := by
  have key : (suzukiUnipotent n a b * suzukiTorus n t)⁻¹
      = ((suzukiTorus n t)⁻¹ * (suzukiUnipotent n a b)⁻¹ * ((suzukiTorus n t)⁻¹)⁻¹) *
        (suzukiTorus n t)⁻¹ := by
    group
  rw [key, torus_inv, unipotent_inv, torus_conj_unipotent]
  exact ⟨_, _, rfl⟩

/-- **`⁅B, B⁆ ≤ P`.**  The torus part of a commutator of Borel elements is
`t s t⁻¹ s⁻¹ = 1`. -/
theorem borelCell_commutator_mem_unipotentCell {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ borelCell n) (hy : y ∈ borelCell n) :
    x * y * x⁻¹ * y⁻¹ ∈ unipotentCell n := by
  obtain ⟨a, b, t, rfl⟩ := hx
  obtain ⟨c, d, s, rfl⟩ := hy
  obtain ⟨A₁, B₁, h₁⟩ := borelCell_mul_normal a b t c d s
  obtain ⟨A₂, B₂, h₂⟩ := borelCell_inv_normal a b t
  obtain ⟨A₃, B₃, h₃⟩ := borelCell_inv_normal c d s
  obtain ⟨A₄, B₄, h₄⟩ := borelCell_mul_normal A₂ B₂ t⁻¹ A₃ B₃ s⁻¹
  obtain ⟨A₅, B₅, h₅⟩ := borelCell_mul_normal A₁ B₁ (t * s) A₄ B₄ (t⁻¹ * s⁻¹)
  have hcomm : suzukiUnipotent n a b * suzukiTorus n t *
        (suzukiUnipotent n c d * suzukiTorus n s) *
        (suzukiUnipotent n a b * suzukiTorus n t)⁻¹ *
        (suzukiUnipotent n c d * suzukiTorus n s)⁻¹
      = (suzukiUnipotent n A₁ B₁ * suzukiTorus n (t * s)) *
        (suzukiUnipotent n A₄ B₄ * suzukiTorus n (t⁻¹ * s⁻¹)) := by
    rw [← h₁, ← h₄, ← h₂, ← h₃]
    group
  have hts : t * s * (t⁻¹ * s⁻¹) = 1 := by
    rw [mul_comm t⁻¹ s⁻¹, ← _root_.mul_inv_rev, mul_inv_cancel]
  rw [hcomm, h₅, hts, suzukiTorus_one, mul_one]
  exact ⟨(A₅, B₅), rfl⟩

/-- **`⁅P, P⁆ ≤ Z`.**  `[S(a,b), S(c,d)] = S(0, a^θ c + a c^θ)`. -/
theorem unipotent_commutator (a b c d : SuzukiField n) :
    suzukiUnipotent n a b * suzukiUnipotent n c d * (suzukiUnipotent n a b)⁻¹ *
        (suzukiUnipotent n c d)⁻¹
      = suzukiUnipotent n 0 (a ^ suzukiTheta n * c + a * c ^ suzukiTheta n) := by
  have h2 : (2 : SuzukiField n) = 0 := CharTwo.two_eq_zero
  rw [unipotent_mul, unipotent_inv, unipotent_inv, unipotent_mul, unipotent_mul]
  have e1 : a + c + a + c = (0 : SuzukiField n) := by
    linear_combination (a + c) * h2
  have e2 : b + d + a * c ^ suzukiTheta n + (b + a ^ (suzukiTheta n + 1)) +
        (a + c) * a ^ suzukiTheta n + (d + c ^ (suzukiTheta n + 1)) +
        (a + c + a) * c ^ suzukiTheta n
      = a ^ suzukiTheta n * c + a * c ^ suzukiTheta n := by
    linear_combination (b + d + a ^ (suzukiTheta n + 1) + c ^ (suzukiTheta n + 1) +
      a * c ^ suzukiTheta n) * h2
  rw [e1, e2]

theorem unipotentCell_commutator_mem_centreCell {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ unipotentCell n) (hy : y ∈ unipotentCell n) :
    x * y * x⁻¹ * y⁻¹ ∈ centreCell n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hx
  obtain ⟨⟨c, d⟩, rfl⟩ := hy
  exact ⟨_, (unipotent_commutator a b c d).symm⟩

/-- **`Z` is abelian.** -/
theorem centreCell_commutator_eq_one {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ centreCell n) (hy : y ∈ centreCell n) : x * y * x⁻¹ * y⁻¹ = 1 := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  rw [unipotent_commutator, zero_pow_suzukiTheta]
  simp only [zero_mul, add_zero]
  exact Units.ext (suzukiUnipotentMatrix_zero n)

theorem suzukiUnipotent_zero_zero : suzukiUnipotent n (0 : SuzukiField n) 0 = 1 :=
  Units.ext (suzukiUnipotentMatrix_zero n)

/-- A unipotent element that is also a torus element has trivial first
parameter (and is in fact trivial). -/
theorem fst_eq_zero_of_unipotent_eq_torus {A B : SuzukiField n} {s : (SuzukiField n)ˣ}
    (h : suzukiUnipotent n A B = suzukiTorus n s) : A = 0 := by
  have hpar : (A, B, (1 : (SuzukiField n)ˣ)) = ((0 : SuzukiField n), (0 : SuzukiField n), s) := by
    refine borelCell_param_injective n ?_
    show suzukiUnipotent n A B * suzukiTorus n 1 = suzukiUnipotent n 0 0 * suzukiTorus n s
    rw [suzukiTorus_one, mul_one, suzukiUnipotent_zero_zero, one_mul]
    exact h
  exact congrArg Prod.fst hpar

/-! ### `B` is a maximal subgroup -/

/-- **Maximality of `B`.**  A subgroup of `Sz(q)` containing `B` and one element
outside `B` is all of `Sz(q)`: the Bruhat decomposition writes that element as
`u w v` with `u, v ∈ B`, so the subgroup contains `w`, and `Sz(q) = ⟨P, w⟩`. -/
theorem eq_suzuki_of_borel_lt (hn : 1 ≤ n) {K : Subgroup (GL (Fin 4) (SuzukiField n))}
    (hKle : K ≤ SuzukiSimpleGroup n) (hBK : borelSubgroup n ≤ K)
    {x : GL (Fin 4) (SuzukiField n)} (hxK : x ∈ K) (hxB : x ∉ borelCell n) :
    K = SuzukiSimpleGroup n := by
  refine le_antisymm hKle ?_
  have hxG : x ∈ (SuzukiSimpleGroup n : Set (GL (Fin 4) (SuzukiField n))) := hKle hxK
  rw [suzukiSimpleGroup_eq_bruhatCell hn] at hxG
  rcases hxG with h | ⟨u, hu, v, hv, rfl⟩
  · exact absurd h hxB
  · have hw : suzukiWeyl n ∈ K := by
      have e : suzukiWeyl n = u⁻¹ * (u * suzukiWeyl n * v) * v⁻¹ := by group
      rw [e]
      exact K.mul_mem (K.mul_mem (K.inv_mem (hBK hu)) hxK) (K.inv_mem (hBK hv))
    rw [suzukiSimpleGroup_eq_closure hn]
    refine (Subgroup.closure_le _).2 ?_
    rintro y (⟨p, rfl⟩ | rfl)
    · exact hBK (unipotentCell_subset_borelCell ⟨p, rfl⟩)
    · exact hw

/-! ### A normal subgroup contained in `B` is trivial -/

/-- If `N ⊴ Sz(q)` is contained in `B`, then conjugating by `w` shows that every
element of `N` is a torus element. -/
theorem mem_torus_of_normal_le_borel (hn : 1 ≤ n)
    {N : Subgroup (GL (Fin 4) (SuzukiField n))}
    (hconj : ∀ g ∈ SuzukiSimpleGroup n, ∀ y ∈ N, g * y * g⁻¹ ∈ N)
    (hle : N ≤ borelSubgroup n) {y : GL (Fin 4) (SuzukiField n)} (hy : y ∈ N) :
    ∃ t : (SuzukiField n)ˣ, y = suzukiTorus n t := by
  obtain ⟨a, b, t, rfl⟩ := hle hy
  refine ⟨t, ?_⟩
  have hw2 : suzukiWeyl n * suzukiWeyl n = 1 := Units.ext suzukiWeylMatrix_mul_self
  have hwy : suzukiWeyl n * (suzukiUnipotent n a b * suzukiTorus n t) * (suzukiWeyl n)⁻¹ ∈ N :=
    hconj _ suzukiWeyl_mem _ hy
  rw [weyl_inv] at hwy
  have hmem : suzukiWeyl n * (suzukiUnipotent n a b * suzukiTorus n t) * suzukiWeyl n
      ∈ borelCell n := hle hwy
  have hsplit : suzukiWeyl n * (suzukiUnipotent n a b * suzukiTorus n t) * suzukiWeyl n
      = (suzukiWeyl n * suzukiUnipotent n a b * suzukiWeyl n) *
        (suzukiWeyl n * suzukiTorus n t * suzukiWeyl n) := by
    calc suzukiWeyl n * (suzukiUnipotent n a b * suzukiTorus n t) * suzukiWeyl n
        = suzukiWeyl n * suzukiUnipotent n a b * (suzukiWeyl n * suzukiWeyl n) *
            suzukiTorus n t * suzukiWeyl n := by rw [hw2, mul_one]; group
      _ = _ := by group
  rw [hsplit, weyl_conj_torus_gl] at hmem
  have hconjS : suzukiWeyl n * suzukiUnipotent n a b * suzukiWeyl n ∈ borelCell n := by
    have h1 : suzukiWeyl n * suzukiUnipotent n a b * suzukiWeyl n * suzukiTorus n t⁻¹ *
        (suzukiTorus n t⁻¹)⁻¹ ∈ borelCell n :=
      (borelSubgroup n).mul_mem hmem ((borelSubgroup n).inv_mem (torus_mem_borelCell t⁻¹))
    simpa using h1
  have hxu : suzukiUnipotent n a b ∈ unipotentCell n := ⟨(a, b), rfl⟩
  have hone := (weyl_conj_unipotentCell_mem_iff hn hxu).mp hconjS
  rw [hone, one_mul]

/-- **A normal subgroup of `Sz(q)` contained in `B` is trivial.** -/
theorem eq_one_of_normal_le_borel (hn : 1 ≤ n)
    {N : Subgroup (GL (Fin 4) (SuzukiField n))}
    (hconj : ∀ g ∈ SuzukiSimpleGroup n, ∀ y ∈ N, g * y * g⁻¹ ∈ N)
    (hle : N ≤ borelSubgroup n) {x : GL (Fin 4) (SuzukiField n)} (hx : x ∈ N) : x = 1 := by
  obtain ⟨t, rfl⟩ := mem_torus_of_normal_le_borel hn hconj hle hx
  have hz : suzukiUnipotent n 1 0 * suzukiTorus n t * (suzukiUnipotent n 1 0)⁻¹ *
      (suzukiTorus n t)⁻¹ ∈ N :=
    N.mul_mem (hconj _ (suzukiUnipotent_mem 1 0) _ hx) (N.inv_mem hx)
  obtain ⟨s, hs⟩ := mem_torus_of_normal_le_borel hn hconj hle hz
  have key : suzukiUnipotent n 1 0 * suzukiTorus n t * (suzukiUnipotent n 1 0)⁻¹ *
      (suzukiTorus n t)⁻¹
      = suzukiUnipotent n 1 0 *
        (suzukiTorus n t * (suzukiUnipotent n 1 0)⁻¹ * (suzukiTorus n t)⁻¹) := by
    group
  rw [key, unipotent_inv, torus_conj_unipotent, unipotent_mul] at hs
  have hA : (1 : SuzukiField n) + ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) * 1 = 0 :=
    fst_eq_zero_of_unipotent_eq_torus hs
  have hu : (1 : SuzukiField n) = ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) := by
    rw [mul_one] at hA
    exact CharTwo.add_eq_zero.mp hA
  have ht : t = 1 := by
    have : (t⁻¹ : (SuzukiField n)ˣ) = 1 := Units.ext hu.symm
    simpa using congrArg (fun u : (SuzukiField n)ˣ => u⁻¹) this
  rw [ht, suzukiTorus_one]

/-! ### Simplicity -/

/-- `B`, `P`, `Z` as subgroups of `Sz(q)` itself. -/
noncomputable def borelSub (n : ℕ) : Subgroup ↥(SuzukiSimpleGroup n) :=
  (borelSubgroup n).subgroupOf (SuzukiSimpleGroup n)

noncomputable def unipotentSub (n : ℕ) : Subgroup ↥(SuzukiSimpleGroup n) :=
  (unipotentSubgroup n).subgroupOf (SuzukiSimpleGroup n)

noncomputable def centreSub (n : ℕ) : Subgroup ↥(SuzukiSimpleGroup n) :=
  (centreSubgroup n).subgroupOf (SuzukiSimpleGroup n)

theorem coe_commutatorElement (g₁ g₂ : ↥(SuzukiSimpleGroup n)) :
    ((⁅g₁, g₂⁆ : ↥(SuzukiSimpleGroup n)) : GL (Fin 4) (SuzukiField n))
      = (g₁ : GL (Fin 4) (SuzukiField n)) * (g₂ : GL (Fin 4) (SuzukiField n)) *
        ((g₁ : GL (Fin 4) (SuzukiField n))⁻¹) * ((g₂ : GL (Fin 4) (SuzukiField n))⁻¹) := by
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]

theorem commutator_borelSub_le : ⁅borelSub n, borelSub n⁆ ≤ unipotentSub n := by
  rw [Subgroup.commutator_le]
  intro g₁ h₁ g₂ h₂
  rw [borelSub, Subgroup.mem_subgroupOf] at h₁ h₂
  rw [unipotentSub, Subgroup.mem_subgroupOf, coe_commutatorElement]
  exact borelCell_commutator_mem_unipotentCell h₁ h₂

theorem commutator_unipotentSub_le : ⁅unipotentSub n, unipotentSub n⁆ ≤ centreSub n := by
  rw [Subgroup.commutator_le]
  intro g₁ h₁ g₂ h₂
  rw [unipotentSub, Subgroup.mem_subgroupOf] at h₁ h₂
  rw [centreSub, Subgroup.mem_subgroupOf, coe_commutatorElement]
  exact unipotentCell_commutator_mem_centreCell h₁ h₂

theorem commutator_centreSub : ⁅centreSub n, centreSub n⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro g₁ h₁ g₂ h₂
  rw [centreSub, Subgroup.mem_subgroupOf] at h₁ h₂
  rw [Subgroup.mem_bot]
  refine Subtype.ext ?_
  rw [coe_commutatorElement]
  exact centreCell_commutator_eq_one h₁ h₂

theorem suzukiWeyl_ne_one : suzukiWeyl n ≠ 1 := fun hone =>
  weyl_not_mem_borelCell (by rw [hone]; exact one_mem_borelCell)

instance suzukiSimpleGroup_nontrivial : Nontrivial ↥(SuzukiSimpleGroup n) :=
  ⟨⟨⟨suzukiWeyl n, suzukiWeyl_mem⟩, 1, fun hcon => suzukiWeyl_ne_one (congrArg Subtype.val hcon)⟩⟩

/-- **`Sz(q)` is a simple group** for `q = 2^(2n+1)` with `n ≥ 1`. -/
theorem suzukiSimpleGroup_isSimple (hn : 1 ≤ n) :
    IsSimpleGroup ↥(SuzukiSimpleGroup n) := by
  apply IsSimpleGroup.mk
  intro N hN
  have hconj : ∀ g ∈ SuzukiSimpleGroup n,
      ∀ y ∈ N.map (SuzukiSimpleGroup n).subtype,
      g * y * g⁻¹ ∈ N.map (SuzukiSimpleGroup n).subtype := by
    intro g hg y hy
    rw [Subgroup.mem_map] at hy ⊢
    obtain ⟨z, hz, rfl⟩ := hy
    set gg : ↥(SuzukiSimpleGroup n) := ⟨g, hg⟩ with hgg
    exact ⟨gg * z * gg⁻¹, hN.conj_mem z hz gg, rfl⟩
  by_cases hb : N ≤ borelSub n
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    refine Subtype.ext ?_
    have hxmem : (x : GL (Fin 4) (SuzukiField n)) ∈ N.map (SuzukiSimpleGroup n).subtype :=
      Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    refine eq_one_of_normal_le_borel hn hconj ?_ hxmem
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    exact (Subgroup.mem_subgroupOf (H := borelSubgroup n)).mp (hb hz)
  · right
    obtain ⟨x, hxN, hxB⟩ : ∃ x ∈ N, x ∉ borelSub n := by
      by_contra hcon
      refine hb fun y hy => ?_
      by_contra hy2
      exact hcon ⟨y, hy, hy2⟩
    have hKtop : (N ⊔ borelSub n).map (SuzukiSimpleGroup n).subtype = SuzukiSimpleGroup n := by
      have hxK : (x : GL (Fin 4) (SuzukiField n)) ∈
          (N ⊔ borelSub n).map (SuzukiSimpleGroup n).subtype :=
        Subgroup.mem_map.mpr ⟨x, Subgroup.mem_sup_left hxN, rfl⟩
      have hBK : borelSubgroup n ≤ (N ⊔ borelSub n).map (SuzukiSimpleGroup n).subtype := by
        intro y hy
        exact Subgroup.mem_map.mpr ⟨⟨y, borelSubgroup_le_suzuki hy⟩,
          Subgroup.mem_sup_right ((Subgroup.mem_subgroupOf (H := borelSubgroup n)).mpr hy), rfl⟩
      refine eq_suzuki_of_borel_lt hn (Subgroup.map_subtype_le _) hBK hxK ?_
      exact fun hcon => hxB ((Subgroup.mem_subgroupOf (H := borelSubgroup n)).mpr hcon)
    have htop : N ⊔ borelSub n = ⊤ := by
      refine Subgroup.map_injective (SuzukiSimpleGroup n).subtype_injective ?_
      rw [hKtop, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    set π := QuotientGroup.mk' N with hπ
    have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
    have hmaptop : Subgroup.map π (⊤ : Subgroup ↥(SuzukiSimpleGroup n)) = ⊤ := by
      rw [← MonoidHom.range_eq_map]
      exact MonoidHom.range_eq_top.mpr hπsurj
    have hmapB : Subgroup.map π (borelSub n) = ⊤ := by
      have h1 : Subgroup.map π (N ⊔ borelSub n) = ⊤ := by rw [htop, hmaptop]
      rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq] at h1
    have hperfect : commutator (↥(SuzukiSimpleGroup n) ⧸ N) = ⊤ :=
      calc commutator (↥(SuzukiSimpleGroup n) ⧸ N)
          = ⁅(⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N)), ⊤⁆ := _root_.commutator_def _
        _ = ⁅Subgroup.map π (⊤ : Subgroup ↥(SuzukiSimpleGroup n)),
              Subgroup.map π (⊤ : Subgroup ↥(SuzukiSimpleGroup n))⁆ := by rw [hmaptop]
        _ = Subgroup.map π ⁅(⊤ : Subgroup ↥(SuzukiSimpleGroup n)), ⊤⁆ :=
              (Subgroup.map_commutator _ _ π).symm
        _ = Subgroup.map π (commutator ↥(SuzukiSimpleGroup n)) := by rw [_root_.commutator_def]
        _ = Subgroup.map π ⊤ := by rw [suzukiSimpleGroup_perfect hn]
        _ = ⊤ := hmaptop
    have hmapU : Subgroup.map π (unipotentSub n) = ⊤ := by
      refine top_le_iff.mp ?_
      calc (⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N))
          = commutator (↥(SuzukiSimpleGroup n) ⧸ N) := hperfect.symm
        _ = ⁅(⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N)), ⊤⁆ := _root_.commutator_def _
        _ = ⁅Subgroup.map π (borelSub n), Subgroup.map π (borelSub n)⁆ := by rw [hmapB]
        _ = Subgroup.map π ⁅borelSub n, borelSub n⁆ := (Subgroup.map_commutator _ _ π).symm
        _ ≤ Subgroup.map π (unipotentSub n) := Subgroup.map_mono commutator_borelSub_le
    have hmapZ : Subgroup.map π (centreSub n) = ⊤ := by
      refine top_le_iff.mp ?_
      calc (⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N))
          = commutator (↥(SuzukiSimpleGroup n) ⧸ N) := hperfect.symm
        _ = ⁅(⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N)), ⊤⁆ := _root_.commutator_def _
        _ = ⁅Subgroup.map π (unipotentSub n), Subgroup.map π (unipotentSub n)⁆ := by rw [hmapU]
        _ = Subgroup.map π ⁅unipotentSub n, unipotentSub n⁆ := (Subgroup.map_commutator _ _ π).symm
        _ ≤ Subgroup.map π (centreSub n) := Subgroup.map_mono commutator_unipotentSub_le
    have hbot : (⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N)) = ⊥ :=
      calc (⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N))
          = commutator (↥(SuzukiSimpleGroup n) ⧸ N) := hperfect.symm
        _ = ⁅(⊤ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N)), ⊤⁆ := _root_.commutator_def _
        _ = ⁅Subgroup.map π (centreSub n), Subgroup.map π (centreSub n)⁆ := by rw [hmapZ]
        _ = Subgroup.map π ⁅centreSub n, centreSub n⁆ := (Subgroup.map_commutator _ _ π).symm
        _ = Subgroup.map π ⊥ := by rw [commutator_centreSub]
        _ = ⊥ := Subgroup.map_bot _
    rw [Subgroup.eq_top_iff']
    intro y
    have hy : π y ∈ (⊥ : Subgroup (↥(SuzukiSimpleGroup n) ⧸ N)) := hbot ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot] at hy
    exact (QuotientGroup.eq_one_iff y).mp hy

end Suzuki
