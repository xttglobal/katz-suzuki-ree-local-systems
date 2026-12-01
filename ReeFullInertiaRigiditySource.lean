/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeLocalFieldRigiditySource

/-! The full inertia in the original affine parameter after the purely
inseparable q-power is the same group as the full local stabilizer in
the Kummer cover. This field calculation retains the tame inertia. -/
noncomputable section
namespace Ree.RigidityLaurent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem fixed_chart (j : LaurentSeries k →ₐ[k] L) (m : ℕ) (hm : 0<m) (s : L ≃+* L)
    (hT : s (j (parameter k))=j (parameter k))
    (hbase : ∀ y,s (j (powerChart k m hm y))=j (powerChart k m hm y)) :
    ∀ y,s (j y)=j y := by
  intro y
  obtain ⟨u,hu⟩ := powerChart_expansion k m hm y
  rw [hu,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [map_mul,map_pow,hT,hbase]

private theorem fixed_coeff (j : LaurentSeries k →ₐ[k] L) (s : L ≃+* L)
    (h : ∀ y,s (j y)=j y) (c : k) : s (algebraMap k L c)=algebraMap k L c := by
  simpa only [AlgHom.commutes] using h (algebraMap k (LaurentSeries k) c)

/-- Algebraicity passes to a larger embedded base field. -/
theorem algebraic_larger {B : Type} [Field B] [Algebra B L] [Algebra.IsAlgebraic B L]
    (F : Subfield L) (incl : ∀ x : B,algebraMap B L x∈F) : Algebra.IsAlgebraic F L := by
  let f : B →+* F := (algebraMap B L).codRestrict F incl
  letI : Algebra B F := f.toAlgebra
  letI : IsScalarTower B F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.IsAlgebraic.tower_top (K := B) (L := F) (A := L)

private theorem chart_algebraic_range (j b : LaurentSeries k →ₐ[k] L)
    (hb : Algebra.IsAlgebraic b.fieldRange L) (m : ℕ) (hm : 0<m)
    (hj : ∀ y,j (powerChart k m hm y)=b y) (r : ℕ) (hr : 0<r) :
    Algebra.IsAlgebraic (j.comp (powerChart k r hr)).fieldRange L := by
  let v := j.comp (powerChart k r hr)
  let S := v.fieldRange
  let A := algebraicClosure S L
  have full : A.toSubfield.comap j.toRingHom=⊤ := by
    apply powerChart_generates k r hr
    · intro y
      exact A.algebraMap_mem (v.equivFieldRange y)
    · change j (parameter k)∈algebraicClosure S L
      apply mem_algebraicClosure_iff'.mpr
      refine ⟨Polynomial.X^r-Polynomial.C (v.equivFieldRange (parameter k)),Polynomial.monic_X_pow_sub_C _ hr.ne',?_⟩
      change Polynomial.aeval (j (parameter k)) (Polynomial.X^r-Polynomial.C (v.equivFieldRange (parameter k)))=0
      simp only [map_sub,map_pow,Polynomial.aeval_X]
      apply sub_eq_zero.mpr
      rw [Polynomial.aeval_C]
      change _=j (powerChart k r hr (parameter k))
      rw [powerChart_parameter,map_pow]
  letI := hb
  letI : Algebra.IsAlgebraic A L := algebraic_larger (B := b.fieldRange) A.toSubfield (by
    intro t
    obtain ⟨y,hy⟩ := t.property
    have h : powerChart k m hm y∈A.toSubfield.comap j.toRingHom := by rw [full]; trivial
    change j (powerChart k m hm y)∈A.toSubfield at h
    change b y=(t : L) at hy
    rw [hj,hy] at h
    exact h)
  exact Algebra.IsAlgebraic.trans S A L

/-- A Laurent chart in the reciprocal affine parameter and its exact
pointwise stabilizer. The scalar c only changes the choice of uniformizer. -/
theorem full_chart [IsAlgClosed k] [IsAlgClosed L] [CharP L 3]
    (m : ℕ) (hm : 0<m) (d : ℕ) (b : LaurentSeries k →ₐ[k] L) {a : L}
    (ha : a^m=b (parameter k)) (hbAlg : Algebra.IsAlgebraic b.fieldRange L) :
    ∃ (v : LaurentSeries k →ₐ[k] L) (c : kˣ),
      Algebra.IsAlgebraic v.fieldRange L ∧ a^(3^d)=algebraMap k L (c : k)*v (parameter k) ∧
      ∀ s : L ≃+* L,(∀ y,s (v y)=v y) ↔ (∀ y,s (b y)=b y) ∧ s a=a := by
  obtain ⟨j,c,hj,hc⟩ := root_eq_constant_parameter m hm b ha
  have hp : 0<3^d := pow_pos (by decide) _
  let v := j.comp (powerChart k (3^d) hp)
  have hval : v (parameter k)=j (parameter k)^(3^d) := by
    change j (powerChart k (3^d) hp (parameter k))=_
    rw [powerChart_parameter,map_pow]
  refine ⟨v,c^(3^d),chart_algebraic_range j b hbAlg m hm hj _ hp,?_,?_⟩
  · rw [hc,mul_pow,hval,Units.val_pow_eq_pow_val,map_pow]
  · intro s
    constructor
    · intro hv
      have ht : s (j (parameter k))=j (parameter k) := by
        apply iterateFrobenius_inj L 3 d
        change s (j (parameter k))^(3^d)=j (parameter k)^(3^d)
        rw [←map_pow,←hval,hv]
      have hfix := fixed_chart j (3^d) hp s ht hv
      have hb (y : LaurentSeries k) : s (b y)=b y := by rw [←hj,hfix]
      exact ⟨hb,by rw [hc,map_mul,fixed_coeff b s hb,hfix]⟩
    · rintro ⟨hb,hsa⟩
      have ht : s (j (parameter k))=j (parameter k) := by
        rw [hc,map_mul,fixed_coeff b s hb] at hsa
        exact mul_left_cancel₀ ((map_ne_zero _).mpr c.ne_zero) hsa
      have hfix := fixed_chart j m hm s ht (by intro y; rw [hj,hb])
      exact fun y => hfix _

end Ree.RigidityLaurent
