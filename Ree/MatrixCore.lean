/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixBorelMaximal

@[expose] public noncomputable section

/-! # A normal subgroup of the Ree matrix group contained in its Borel is trivial -/

namespace Ree

open Matrix ThreeGroup

theorem matrixNormal_mem_tame (n : ℕ)
    {N : Subgroup (GL (Fin 7) (ReeField n))}
    (hconj : ∀ g ∈ ReeMatrixGroup n, ∀ y ∈ N, g*y*g⁻¹ ∈ N)
    (hle : N ≤ (klmBorelGL n).range)
    {y : GL (Fin 7) (ReeField n)} (hy : y ∈ N) :
    ∃ t : (ReeField n)ˣ, y = klmTameGL n t := by
  obtain ⟨b,rfl⟩ := hle hy
  have hh := hle (hconj _ (reeWeyl_mem n) _ hy)
  rw [reeWeylGL_inv, klmBorelGL_apply] at hh
  have hs : reeWeylGL n * (klmWildGL n b.left * klmTameGL n b.right) * reeWeylGL n =
      (reeWeylGL n * klmWildGL n b.left * reeWeylGL n) * klmTameGL n b.right⁻¹ := by
    calc
      _ = reeWeylGL n * klmWildGL n b.left * (klmTameGL n b.right * reeWeylGL n) := by
        simp only [mul_assoc]
      _ = _ := by rw [klmTame_weyl]; simp only [mul_assoc]
  rw [hs] at hh
  have ht : klmTameGL n b.right⁻¹ ∈ (klmBorelGL n).range :=
    ⟨borelTame n b.right⁻¹,klmBorelGL_tame n _⟩
  have hu := (klmBorelGL n).range.mul_mem hh ((klmBorelGL n).range.inv_mem ht)
  simp only [mul_assoc, mul_inv_cancel, mul_one] at hu
  have hp := (reeWeyl_wild_mem_borel_iff n b.left).mp (by simpa only [mul_assoc] using hu)
  exact ⟨b.right,by rw [klmBorelGL_apply,hp,map_one,one_mul]⟩

theorem matrixNormal_le_borel_trivial (n : ℕ)
    {N : Subgroup (GL (Fin 7) (ReeField n))}
    (hconj : ∀ g ∈ ReeMatrixGroup n, ∀ y ∈ N, g*y*g⁻¹ ∈ N)
    (hle : N ≤ (klmBorelGL n).range)
    {x : GL (Fin 7) (ReeField n)} (hx : x ∈ N) : x = 1 := by
  obtain ⟨t,rfl⟩ := matrixNormal_mem_tame n hconj hle hx
  let p : ThreeGroup n (ReeField n) := ⟨1,0,0⟩
  have hp : klmWildGL n p ∈ ReeMatrixGroup n := by
    simpa only [klmBorelGL_wild] using klmBorel_mem_matrixGroup n (borelWild n p)
  have hc := N.mul_mem (hconj _ hp _ hx) (N.inv_mem hx)
  obtain ⟨s,hs⟩ := matrixNormal_mem_tame n hconj hle hc
  have he : klmWildGL n p * klmTameGL n t * (klmWildGL n p)⁻¹ * (klmTameGL n t)⁻¹ =
      klmWildGL n (p * scaleAut t p⁻¹) := by
    rw [← map_inv (klmWildGL n)]
    calc
      _ = klmWildGL n p * (klmTameGL n t * klmWildGL n p⁻¹) * (klmTameGL n t)⁻¹ := by
        simp only [mul_assoc]
      _ = _ := by rw [klmTame_covariance]; simp only [mul_assoc, mul_inv_cancel, mul_one, map_mul]
  rw [he] at hs
  have hb : borelWild n (p * scaleAut t p⁻¹) = borelTame n s :=
    klmBorelGL_injective n (by simpa only [klmBorelGL_wild,klmBorelGL_tame] using hs)
  have hl := congrArg (fun g : BorelGroup n => g.left.A) hb
  have ht : (t : ReeField n) = 1 := by
    simp [borelWild,borelTame,scaleAut,scale,p] at hl
    linear_combination -hl
  have htu : t = 1 := Units.ext ht
  rw [htu,map_one]

end Ree
