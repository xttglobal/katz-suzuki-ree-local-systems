/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.SuzukiBruhat
public import Suzuki.BorelSuzukiEmbedding
public import Suzuki.BorelCentre

@[expose] public section

/-! **The Bruhat decomposition of `Sz(q)`.**

`B = { S(a,b) M(t) }` is a subgroup, and `B ∪ B w B` is closed under
multiplication -- the only nontrivial case is `w S(a,b) w`, which is `M(t⁻¹)`
type when `S(a,b) = 1` and lands in `B w B` otherwise by `suzuki_bruhat`.
Since it contains the generators and is contained in the group,

  `Sz(q) = B ⊔ B w B`,

and the two cells are disjoint because every element of `B` has `(0,3)` entry
`0` while every element of `B w B` has `(0,3)` entry `1`.
-/

set_option linter.unusedSimpArgs false

namespace Suzuki

open Matrix

variable {n : ℕ}

/-- The Borel cell `{ S(a,b) M(t) }`. -/
def borelCell (n : ℕ) : Set (GL (Fin 4) (SuzukiField n)) :=
  {g | ∃ (a b : SuzukiField n) (u : (SuzukiField n)ˣ),
        g = suzukiUnipotent n a b * suzukiTorus n u}

/-- The big cell `B w B`. -/
def bigCell (n : ℕ) : Set (GL (Fin 4) (SuzukiField n)) :=
  {g | ∃ x ∈ borelCell n, ∃ y ∈ borelCell n, g = x * suzukiWeyl n * y}

/-- The Bruhat cell `B ∪ B w B`. -/
def bruhatCell (n : ℕ) : Set (GL (Fin 4) (SuzukiField n)) := borelCell n ∪ bigCell n

theorem torus_inv (t : (SuzukiField n)ˣ) : (suzukiTorus n t)⁻¹ = suzukiTorus n t⁻¹ :=
  Units.ext rfl

theorem unipotent_inv (a b : SuzukiField n) :
    (suzukiUnipotent n a b)⁻¹ = suzukiUnipotent n a (b + a ^ (suzukiTheta n + 1)) :=
  Units.ext rfl

theorem weyl_inv : (suzukiWeyl n)⁻¹ = suzukiWeyl n := Units.ext rfl

theorem unipotent_mul (a b c d : SuzukiField n) :
    suzukiUnipotent n a b * suzukiUnipotent n c d
      = suzukiUnipotent n (a + c) (b + d + a * c ^ suzukiTheta n) :=
  Units.ext (suzukiUnipotentMatrix_mul a b c d)

theorem torus_mul (t u : (SuzukiField n)ˣ) :
    suzukiTorus n t * suzukiTorus n u = suzukiTorus n (t * u) :=
  Units.ext (suzukiTorusMatrix_mul t u)

theorem torus_conj_unipotent (t : (SuzukiField n)ˣ) (a b : SuzukiField n) :
    suzukiTorus n t * suzukiUnipotent n a b * (suzukiTorus n t)⁻¹
      = suzukiUnipotent n ((t⁻¹ : (SuzukiField n)ˣ) * a)
          (((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (suzukiTheta n + 1) * b) :=
  Units.ext (suzukiTorusMatrix_conj t a b)

theorem weyl_conj_torus_gl (t : (SuzukiField n)ˣ) :
    suzukiWeyl n * suzukiTorus n t * suzukiWeyl n = suzukiTorus n t⁻¹ :=
  Units.ext (weyl_conj_torus t)

theorem one_mem_borelCell : (1 : GL (Fin 4) (SuzukiField n)) ∈ borelCell n := by
  refine ⟨0, 0, 1, ?_⟩
  refine Units.ext ?_
  show (1 : Matrix (Fin 4) (Fin 4) (SuzukiField n))
      = suzukiUnipotentMatrix n 0 0 * suzukiTorusMatrix n 1
  rw [suzukiUnipotentMatrix_zero, suzukiTorusMatrix_one, mul_one]

theorem unipotent_mem_borelCell (a b : SuzukiField n) :
    suzukiUnipotent n a b ∈ borelCell n := by
  refine ⟨a, b, 1, ?_⟩
  rw [show suzukiTorus n 1 = 1 from Units.ext (suzukiTorusMatrix_one), mul_one]

theorem torus_mem_borelCell (t : (SuzukiField n)ˣ) : suzukiTorus n t ∈ borelCell n :=
  ⟨0, 0, t, by
    rw [show suzukiUnipotent n 0 0 = 1 from Units.ext (suzukiUnipotentMatrix_zero n), one_mul]⟩

theorem borelCell_mul {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ borelCell n) (hy : y ∈ borelCell n) : x * y ∈ borelCell n := by
  obtain ⟨a, b, t, rfl⟩ := hx
  obtain ⟨c, d, u, rfl⟩ := hy
  refine ⟨a + ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) * c,
    b + ((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (suzukiTheta n + 1) * d
      + a * (((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) * c) ^ suzukiTheta n, t * u, ?_⟩
  have hconj : suzukiTorus n t * suzukiUnipotent n c d
      = suzukiUnipotent n ((t⁻¹ : (SuzukiField n)ˣ) * c)
          (((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (suzukiTheta n + 1) * d)
        * suzukiTorus n t := by
    have := torus_conj_unipotent t c d
    rw [torus_inv] at this
    calc suzukiTorus n t * suzukiUnipotent n c d
        = (suzukiTorus n t * suzukiUnipotent n c d * suzukiTorus n t⁻¹) * suzukiTorus n t := by
          rw [mul_assoc, torus_mul, inv_mul_cancel,
            show suzukiTorus n 1 = 1 from Units.ext (suzukiTorusMatrix_one), mul_one]
      _ = _ := by rw [this]
  calc suzukiUnipotent n a b * suzukiTorus n t * (suzukiUnipotent n c d * suzukiTorus n u)
      = suzukiUnipotent n a b * (suzukiTorus n t * suzukiUnipotent n c d) * suzukiTorus n u := by
        simp only [mul_assoc]
    _ = suzukiUnipotent n a b *
          (suzukiUnipotent n ((t⁻¹ : (SuzukiField n)ˣ) * c)
            (((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (suzukiTheta n + 1) * d)
              * suzukiTorus n t) * suzukiTorus n u := by rw [hconj]
    _ = (suzukiUnipotent n a b * suzukiUnipotent n ((t⁻¹ : (SuzukiField n)ˣ) * c)
            (((t⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (suzukiTheta n + 1) * d))
          * (suzukiTorus n t * suzukiTorus n u) := by simp only [mul_assoc]
    _ = _ := by rw [unipotent_mul, torus_mul]

theorem borelCell_inv {x : GL (Fin 4) (SuzukiField n)} (hx : x ∈ borelCell n) :
    x⁻¹ ∈ borelCell n := by
  obtain ⟨a, b, t, rfl⟩ := hx
  rw [_root_.mul_inv_rev, torus_inv, unipotent_inv]
  have h1 : suzukiTorus n t⁻¹ * suzukiUnipotent n a (b + a ^ (suzukiTheta n + 1))
      ∈ borelCell n := by
    refine borelCell_mul (torus_mem_borelCell _) (unipotent_mem_borelCell _ _)
  exact h1

theorem borelCell_mul_bigCell {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ borelCell n) (hy : y ∈ bigCell n) : x * y ∈ bigCell n := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hy
  exact ⟨x * u, borelCell_mul hx hu, v, hv, by simp only [mul_assoc]⟩

theorem bigCell_mul_borelCell {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ bigCell n) (hy : y ∈ borelCell n) : x * y ∈ bigCell n := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  exact ⟨u, hu, v * y, borelCell_mul hv hy, by simp only [mul_assoc]⟩

/-- **The key step.**  `w S(a,b) w` lies in the big cell when `S(a,b) ≠ 1`. -/
theorem weyl_conj_unipotent_mem (hn : 1 ≤ n) {a b : SuzukiField n}
    (hab : ¬(a = 0 ∧ b = 0)) :
    suzukiWeyl n * suzukiUnipotent n a b * suzukiWeyl n ∈ bigCell n := by
  obtain ⟨t₀, ht₀, ht⟩ := exists_tame_pow (n := n) hn (suzukiNorm n a b)
    (suzukiNorm_ne_zero hab)
  refine ⟨suzukiUnipotent n ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b)
      (a / suzukiNorm n a b
        + ((a ^ (suzukiTheta n + 1) + b) / suzukiNorm n a b) ^ (suzukiTheta n + 1))
      * suzukiTorus n (Units.mk0 t₀ ht₀), ?_,
    suzukiUnipotent n (b / suzukiNorm n a b) (a / suzukiNorm n a b),
    unipotent_mem_borelCell _ _, ?_⟩
  · exact ⟨_, _, _, rfl⟩
  · refine Units.ext ?_
    exact suzuki_bruhat a b hab (Units.mk0 t₀ ht₀) ht

theorem weyl_conj_borelCell_mem (hn : 1 ≤ n) {x : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ borelCell n) : suzukiWeyl n * x * suzukiWeyl n ∈ bruhatCell n := by
  obtain ⟨a, b, t, rfl⟩ := hx
  have hsplit : suzukiWeyl n * (suzukiUnipotent n a b * suzukiTorus n t) * suzukiWeyl n
      = (suzukiWeyl n * suzukiUnipotent n a b * suzukiWeyl n) *
        (suzukiWeyl n * suzukiTorus n t * suzukiWeyl n) := by
    have hw : suzukiWeyl n * suzukiWeyl n = 1 := Units.ext suzukiWeylMatrix_mul_self
    calc suzukiWeyl n * (suzukiUnipotent n a b * suzukiTorus n t) * suzukiWeyl n
        = suzukiWeyl n * suzukiUnipotent n a b * (suzukiWeyl n * suzukiWeyl n) *
            suzukiTorus n t * suzukiWeyl n := by rw [hw, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  rw [hsplit, weyl_conj_torus_gl]
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have h1 : suzukiUnipotent n (0 : SuzukiField n) 0 = 1 :=
      Units.ext (suzukiUnipotentMatrix_zero n)
    have hw : suzukiWeyl n * suzukiWeyl n = 1 := Units.ext suzukiWeylMatrix_mul_self
    rw [h1, mul_one, hw, one_mul]
    exact Or.inl (torus_mem_borelCell _)
  · exact Or.inr (bigCell_mul_borelCell (weyl_conj_unipotent_mem hn hab)
      (torus_mem_borelCell _))

theorem bruhatCell_mul (hn : 1 ≤ n) {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ bruhatCell n) (hy : y ∈ bruhatCell n) : x * y ∈ bruhatCell n := by
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact Or.inl (borelCell_mul hx hy)
    · exact Or.inr (borelCell_mul_bigCell hx hy)
  · rcases hy with hy | hy
    · exact Or.inr (bigCell_mul_borelCell hx hy)
    · obtain ⟨u, hu, v, hv, rfl⟩ := hx
      obtain ⟨u', hu', v', hv', rfl⟩ := hy
      have hmid : suzukiWeyl n * (v * u') * suzukiWeyl n ∈ bruhatCell n :=
        weyl_conj_borelCell_mem hn (borelCell_mul hv hu')
      have hre : u * suzukiWeyl n * v * (u' * suzukiWeyl n * v')
          = u * (suzukiWeyl n * (v * u') * suzukiWeyl n) * v' := by
        simp only [mul_assoc]
      rw [hre]
      rcases hmid with hmid | hmid
      · exact Or.inl (borelCell_mul (borelCell_mul hu hmid) hv')
      · exact Or.inr (bigCell_mul_borelCell (borelCell_mul_bigCell hu hmid) hv')

theorem bruhatCell_inv {x : GL (Fin 4) (SuzukiField n)} (hx : x ∈ bruhatCell n) :
    x⁻¹ ∈ bruhatCell n := by
  rcases hx with hx | hx
  · exact Or.inl (borelCell_inv hx)
  · obtain ⟨u, hu, v, hv, rfl⟩ := hx
    refine Or.inr ⟨v⁻¹, borelCell_inv hv, u⁻¹, borelCell_inv hu, ?_⟩
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, weyl_inv]
    simp only [mul_assoc]

/-- `B ∪ B w B` as a subgroup. -/
noncomputable def bruhatSubgroup (hn : 1 ≤ n) : Subgroup (GL (Fin 4) (SuzukiField n)) where
  carrier := bruhatCell n
  mul_mem' hx hy := bruhatCell_mul hn hx hy
  one_mem' := Or.inl one_mem_borelCell
  inv_mem' hx := bruhatCell_inv hx

theorem bruhatCell_subset_suzuki : bruhatCell n ⊆ (SuzukiSimpleGroup n : Set _) := by
  rintro x (⟨a, b, t, rfl⟩ | ⟨u, ⟨a, b, t, rfl⟩, v, ⟨c, d, s, rfl⟩, rfl⟩)
  · exact Subgroup.mul_mem _ (suzukiUnipotent_mem a b) (suzukiTorus_mem t)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (suzukiUnipotent_mem a b) (suzukiTorus_mem t)) suzukiWeyl_mem)
      (Subgroup.mul_mem _ (suzukiUnipotent_mem c d) (suzukiTorus_mem s))

/-- **The Bruhat decomposition.**  `Sz(q) = B ∪ B w B`. -/
theorem suzukiSimpleGroup_eq_bruhatCell (hn : 1 ≤ n) :
    (SuzukiSimpleGroup n : Set (GL (Fin 4) (SuzukiField n))) = bruhatCell n := by
  refine Set.Subset.antisymm ?_ bruhatCell_subset_suzuki
  have hle : SuzukiSimpleGroup n ≤ bruhatSubgroup hn := by
    refine Subgroup.closure_le _ |>.2 ?_
    rintro x (⟨⟨p, rfl⟩ | ⟨t, rfl⟩⟩ | rfl)
    · exact Or.inl (unipotent_mem_borelCell _ _)
    · exact Or.inl (torus_mem_borelCell _)
    · exact Or.inr ⟨1, one_mem_borelCell, 1, one_mem_borelCell, by
        rw [one_mul, mul_one]⟩
  exact hle

/-- Every element of the Borel cell is lower triangular: its `(0,3)` entry
vanishes. -/
theorem borelCell_entry {g : GL (Fin 4) (SuzukiField n)} (hg : g ∈ borelCell n) :
    ((g : Matrix (Fin 4) (Fin 4) (SuzukiField n)) 0 3) = 0 := by
  obtain ⟨a, b, t, rfl⟩ := hg
  show (suzukiUnipotentMatrix n a b * suzukiTorusMatrix n t) 0 3 = 0
  simp [suzukiUnipotentMatrix, suzukiTorusMatrix, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

/-- Every element of the big cell has nonzero `(0,3)` entry. -/
theorem bigCell_entry {g : GL (Fin 4) (SuzukiField n)} (hg : g ∈ bigCell n) :
    ((g : Matrix (Fin 4) (Fin 4) (SuzukiField n)) 0 3) ≠ 0 := by
  obtain ⟨x, ⟨a, b, t, rfl⟩, y, ⟨c, d, u, rfl⟩, rfl⟩ := hg
  show (suzukiUnipotentMatrix n a b * suzukiTorusMatrix n t * suzukiWeylMatrix (SuzukiField n) *
      (suzukiUnipotentMatrix n c d * suzukiTorusMatrix n u)) 0 3 ≠ 0
  have hval : (suzukiUnipotentMatrix n a b * suzukiTorusMatrix n t *
      suzukiWeylMatrix (SuzukiField n) *
      (suzukiUnipotentMatrix n c d * suzukiTorusMatrix n u)) 0 3
      = (t : SuzukiField n) ^ (h n + 1) *
        ((u⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (h n + 1) := by
    simp [suzukiUnipotentMatrix, suzukiTorusMatrix, suzukiWeylMatrix, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]
  rw [hval]
  exact mul_ne_zero (pow_ne_zero _ t.ne_zero) (pow_ne_zero _ (Units.ne_zero _))

/-- **The two cells are disjoint.** -/
theorem borelCell_disjoint_bigCell : Disjoint (borelCell n) (bigCell n) := by
  rw [Set.disjoint_left]
  intro g hg hg'
  exact bigCell_entry hg' (borelCell_entry hg)

/-- **The Bruhat decomposition is a partition**: `Sz(q) = B ⊔ B w B`. -/
theorem suzukiSimpleGroup_bruhat (hn : 1 ≤ n) :
    (SuzukiSimpleGroup n : Set (GL (Fin 4) (SuzukiField n))) = borelCell n ∪ bigCell n
      ∧ Disjoint (borelCell n) (bigCell n) :=
  ⟨suzukiSimpleGroup_eq_bruhatCell hn, borelCell_disjoint_bigCell⟩

/-- The Weyl element is not in the Borel cell. -/
theorem weyl_not_mem_borelCell : suzukiWeyl n ∉ borelCell n := by
  intro hw
  have h1 : ((suzukiWeyl n : GL (Fin 4) (SuzukiField n)) :
      Matrix (Fin 4) (Fin 4) (SuzukiField n)) 0 3 = 0 := borelCell_entry hw
  have h2 : ((suzukiWeyl n : GL (Fin 4) (SuzukiField n)) :
      Matrix (Fin 4) (Fin 4) (SuzukiField n)) 0 3 = 1 := by
    show suzukiWeylMatrix (SuzukiField n) 0 3 = 1
    simp [suzukiWeylMatrix]
  rw [h2] at h1
  exact one_ne_zero h1

/-! ### The order of `Sz(q)` -/

/-- The unipotent cell `P = { S(a,b) }`. -/
def unipotentCell (n : ℕ) : Set (GL (Fin 4) (SuzukiField n)) :=
  Set.range (fun p : SuzukiField n × SuzukiField n => suzukiUnipotent n p.1 p.2)

theorem unipotentCell_subset_borelCell : unipotentCell n ⊆ borelCell n := by
  rintro _ ⟨p, rfl⟩
  exact unipotent_mem_borelCell _ _

theorem unipotentCell_mul {x y : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ unipotentCell n) (hy : y ∈ unipotentCell n) : x * y ∈ unipotentCell n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hx
  obtain ⟨⟨c, d⟩, rfl⟩ := hy
  exact ⟨(a + c, b + d + a * c ^ suzukiTheta n), (unipotent_mul a b c d).symm⟩

theorem unipotentCell_inv {x : GL (Fin 4) (SuzukiField n)} (hx : x ∈ unipotentCell n) :
    x⁻¹ ∈ unipotentCell n := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hx
  exact ⟨(a, b + a ^ (suzukiTheta n + 1)), (unipotent_inv a b).symm⟩

theorem one_mem_unipotentCell : (1 : GL (Fin 4) (SuzukiField n)) ∈ unipotentCell n :=
  ⟨(0, 0), Units.ext (suzukiUnipotentMatrix_zero n)⟩

/-- `w u w ∈ B` for `u` unipotent exactly when `u = 1`. -/
theorem weyl_conj_unipotentCell_mem_iff (hn : 1 ≤ n) {x : GL (Fin 4) (SuzukiField n)}
    (hx : x ∈ unipotentCell n) :
    suzukiWeyl n * x * suzukiWeyl n ∈ borelCell n ↔ x = 1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hx
  constructor
  · intro hmem
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      exact Units.ext (suzukiUnipotentMatrix_zero n)
    · exact absurd (weyl_conj_unipotent_mem hn hab)
        (Set.disjoint_left.mp borelCell_disjoint_bigCell hmem)
  · intro hone
    rw [hone, mul_one]
    have hw : suzukiWeyl n * suzukiWeyl n = 1 := Units.ext suzukiWeylMatrix_mul_self
    rw [hw]
    exact one_mem_borelCell

/-- The big cell is parametrised bijectively by `P × B`. -/
theorem bigCell_eq_image :
    bigCell n = (fun p : GL (Fin 4) (SuzukiField n) × GL (Fin 4) (SuzukiField n) =>
        p.1 * suzukiWeyl n * p.2) '' (unipotentCell n ×ˢ borelCell n) := by
  ext g
  constructor
  · rintro ⟨x, ⟨a, b, t, rfl⟩, y, hy, rfl⟩
    refine ⟨(suzukiUnipotent n a b, suzukiTorus n t⁻¹ * y),
      ⟨⟨(a, b), rfl⟩, borelCell_mul (torus_mem_borelCell _) hy⟩, ?_⟩
    have hconj : suzukiTorus n t * suzukiWeyl n
        = suzukiWeyl n * suzukiTorus n t⁻¹ := by
      have h := weyl_conj_torus_gl (n := n) t
      have hw : suzukiWeyl n * suzukiWeyl n = 1 := Units.ext suzukiWeylMatrix_mul_self
      calc suzukiTorus n t * suzukiWeyl n
          = (suzukiWeyl n * suzukiWeyl n) * suzukiTorus n t * suzukiWeyl n := by
            rw [hw, one_mul]
        _ = suzukiWeyl n * (suzukiWeyl n * suzukiTorus n t * suzukiWeyl n) := by
            simp only [mul_assoc]
        _ = suzukiWeyl n * suzukiTorus n t⁻¹ := by rw [h]
    show suzukiUnipotent n a b * suzukiWeyl n * (suzukiTorus n t⁻¹ * y)
      = suzukiUnipotent n a b * suzukiTorus n t * suzukiWeyl n * y
    calc suzukiUnipotent n a b * suzukiWeyl n * (suzukiTorus n t⁻¹ * y)
        = suzukiUnipotent n a b * (suzukiWeyl n * suzukiTorus n t⁻¹) * y := by
          simp only [mul_assoc]
      _ = suzukiUnipotent n a b * (suzukiTorus n t * suzukiWeyl n) * y := by rw [hconj]
      _ = _ := by simp only [mul_assoc]
  · rintro ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩
    exact ⟨u, unipotentCell_subset_borelCell hu, y, hy, rfl⟩

theorem bigCell_injOn (hn : 1 ≤ n) :
    Set.InjOn (fun p : GL (Fin 4) (SuzukiField n) × GL (Fin 4) (SuzukiField n) =>
        p.1 * suzukiWeyl n * p.2) (unipotentCell n ×ˢ borelCell n) := by
  rintro ⟨u, y⟩ ⟨hu, hy⟩ ⟨u', y'⟩ ⟨hu', hy'⟩ heq
  simp only at heq
  have hw : suzukiWeyl n * suzukiWeyl n = 1 := Units.ext suzukiWeylMatrix_mul_self
  have hconj : suzukiWeyl n * (u'⁻¹ * u) * suzukiWeyl n = y' * y⁻¹ := by
    have h1 : u'⁻¹ * (u * suzukiWeyl n * y) * y⁻¹ = u'⁻¹ * (u' * suzukiWeyl n * y') * y⁻¹ := by
      rw [heq]
    have h2 : u'⁻¹ * (u * suzukiWeyl n * y) * y⁻¹ = u'⁻¹ * u * suzukiWeyl n := by
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    have h3 : u'⁻¹ * (u' * suzukiWeyl n * y') * y⁻¹ = suzukiWeyl n * (y' * y⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [h2, h3] at h1
    calc suzukiWeyl n * (u'⁻¹ * u) * suzukiWeyl n
        = suzukiWeyl n * (u'⁻¹ * u * suzukiWeyl n) := by simp only [mul_assoc]
      _ = suzukiWeyl n * (suzukiWeyl n * (y' * y⁻¹)) := by rw [h1]
      _ = (suzukiWeyl n * suzukiWeyl n) * (y' * y⁻¹) := by simp only [mul_assoc]
      _ = y' * y⁻¹ := by rw [hw, one_mul]
  have hmem : suzukiWeyl n * (u'⁻¹ * u) * suzukiWeyl n ∈ borelCell n := by
    rw [hconj]
    exact borelCell_mul hy' (borelCell_inv hy)
  have huu : u'⁻¹ * u = 1 :=
    (weyl_conj_unipotentCell_mem_iff hn (unipotentCell_mul (unipotentCell_inv hu') hu)).1 hmem
  have hu2 : u = u' := by
    have := congrArg (fun z => u' * z) huu
    simpa [mul_inv_cancel_left] using this
  subst hu2
  have hy2 : y = y' := by
    have h4 : u * suzukiWeyl n * y = u * suzukiWeyl n * y' := heq
    exact mul_left_cancel h4
  rw [hy2]

theorem borelCell_param_injective (n : ℕ) :
    Function.Injective (fun p : SuzukiField n × SuzukiField n × (SuzukiField n)ˣ =>
      suzukiUnipotent n p.1 p.2.1 * suzukiTorus n p.2.2) := by
  rintro ⟨a, b, t⟩ ⟨c, d, u⟩ hp
  have hm : suzukiUnipotentMatrix n a b * suzukiTorusMatrix n t
      = suzukiUnipotentMatrix n c d * suzukiTorusMatrix n u := congrArg Units.val hp
  have e00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 0 0) hm
  have e11 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 1 1) hm
  have e10 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 1 0) hm
  have e31 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (SuzukiField n) => M 3 1) hm
  simp only [suzukiUnipotentMatrix, suzukiTorusMatrix, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.diagonal, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail] at e00 e11 e10 e31
  have ht0 : (t : SuzukiField n) ≠ 0 := t.ne_zero
  have hu0 : (u : SuzukiField n) ≠ 0 := u.ne_zero
  have htu : (t : SuzukiField n) = (u : SuzukiField n) := by
    have h1 : (t : SuzukiField n) ^ (h n + 1) = (u : SuzukiField n) ^ (h n + 1) := by
      simpa using e00
    have h2 : (t : SuzukiField n) ^ h n = (u : SuzukiField n) ^ h n := by simpa using e11
    have h3 : (t : SuzukiField n) ^ h n * (t : SuzukiField n)
        = (u : SuzukiField n) ^ h n * (u : SuzukiField n) := by
      rw [← pow_succ, ← pow_succ]; exact h1
    rw [h2] at h3
    exact mul_left_cancel₀ (pow_ne_zero _ hu0) h3
  have htu' : t = u := Units.ext htu
  subst htu'
  have hpow : (t : SuzukiField n) ^ (h n + 1) ≠ 0 := pow_ne_zero _ ht0
  have hpowh : (t : SuzukiField n) ^ h n ≠ 0 := pow_ne_zero _ ht0
  have hac : a = c := by
    have h1 : a * (t : SuzukiField n) ^ (h n + 1) = c * (t : SuzukiField n) ^ (h n + 1) := by
      simpa using e10
    exact mul_right_cancel₀ hpow h1
  have hbd : b = d := by
    have h1 : b * (t : SuzukiField n) ^ h n = d * (t : SuzukiField n) ^ h n := by simpa using e31
    exact mul_right_cancel₀ hpowh h1
  simp [hac, hbd]

theorem unipotent_injective (n : ℕ) :
    Function.Injective (fun p : SuzukiField n × SuzukiField n => suzukiUnipotent n p.1 p.2) := by
  intro p r hpr
  have h1 : ((p.1, p.2, (1 : (SuzukiField n)ˣ)) : SuzukiField n × SuzukiField n × (SuzukiField n)ˣ)
      = (r.1, r.2, 1) := by
    refine borelCell_param_injective n ?_
    simpa using congrArg (fun g => g * suzukiTorus n 1) hpr
  have h2 : p.1 = r.1 :=
    congrArg (fun x : SuzukiField n × SuzukiField n × (SuzukiField n)ˣ => x.1) h1
  have h3 : p.2 = r.2 :=
    congrArg (fun x : SuzukiField n × SuzukiField n × (SuzukiField n)ˣ => x.2.1) h1
  exact Prod.ext h2 h3

theorem borelCell_eq_range (n : ℕ) :
    borelCell n = Set.range (fun p : SuzukiField n × SuzukiField n × (SuzukiField n)ˣ =>
      suzukiUnipotent n p.1 p.2.1 * suzukiTorus n p.2.2) := by
  ext g
  constructor
  · rintro ⟨a, b, t, rfl⟩; exact ⟨(a, b, t), rfl⟩
  · rintro ⟨⟨a, b, t⟩, rfl⟩; exact ⟨a, b, t, rfl⟩

theorem card_suzukiField_fintype (n : ℕ) :
    letI := Fintype.ofFinite (SuzukiField n)
    Fintype.card (SuzukiField n) = q n := by
  letI := Fintype.ofFinite (SuzukiField n)
  rw [← Nat.card_eq_fintype_card]
  exact field_card n

theorem card_units_suzukiField (n : ℕ) : Nat.card ((SuzukiField n)ˣ) = q n - 1 := by
  classical
  letI := Fintype.ofFinite (SuzukiField n)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card_suzukiField_fintype]

theorem borelCell_card (n : ℕ) :
    Nat.card (borelCell n) = q n ^ 2 * (q n - 1) := by
  rw [borelCell_eq_range, Nat.card_range_of_injective (borelCell_param_injective n),
    Nat.card_prod, Nat.card_prod, field_card, card_units_suzukiField]
  ring

theorem unipotentCell_card (n : ℕ) : Nat.card (unipotentCell n) = q n ^ 2 := by
  rw [unipotentCell, Nat.card_range_of_injective (unipotent_injective n), Nat.card_prod,
    field_card]
  ring

instance suzukiGL_finite (n : ℕ) : Finite (GL (Fin 4) (SuzukiField n)) :=
  Finite.of_injective (fun u : GL (Fin 4) (SuzukiField n) =>
    (u : Matrix (Fin 4) (Fin 4) (SuzukiField n))) (fun _ _ h => Units.ext h)

theorem bigCell_card (hn : 1 ≤ n) :
    (bigCell n).ncard = q n ^ 2 * (q n ^ 2 * (q n - 1)) := by
  rw [bigCell_eq_image, Set.InjOn.ncard_image (bigCell_injOn hn), Set.ncard_prod,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, unipotentCell_card, borelCell_card]

/-- **The order of `Sz(q)`.** -/
theorem suzukiSimpleGroup_card (hn : 1 ≤ n) :
    Nat.card (SuzukiSimpleGroup n) = q n ^ 2 * (q n ^ 2 + 1) * (q n - 1) := by
  have hcast : Nat.card (SuzukiSimpleGroup n)
      = ((SuzukiSimpleGroup n : Set (GL (Fin 4) (SuzukiField n)))).ncard := rfl
  rw [hcast, suzukiSimpleGroup_eq_bruhatCell hn, bruhatCell,
    Set.ncard_union_eq borelCell_disjoint_bigCell (Set.toFinite _) (Set.toFinite _),
    ← Nat.card_coe_set_eq, borelCell_card, bigCell_card hn]
  ring

end Suzuki
