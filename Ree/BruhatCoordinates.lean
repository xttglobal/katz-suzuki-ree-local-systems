/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixGenerators

@[expose] public noncomputable section

/-! # Explicit Borel coset coordinates on the concrete Ree matrix group -/

namespace Ree

open Matrix

abbrev MatrixCosetIndex (n : ℕ) := Option (ThreeGroup n (ReeField n))

instance (n : ℕ) : Finite (MatrixCosetIndex n) := by
  letI : Finite (ThreeGroup n (ReeField n)) :=
    Finite.of_equiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm
  infer_instance

noncomputable def matrixCosetRep (n : ℕ) : MatrixCosetIndex n → ReeMatrixGroup n
  | none => 1
  | some p => matrixGroupWild n p * matrixGroupWeyl n

noncomputable def matrixBruhatParam (n : ℕ)
    (x : MatrixCosetIndex n × BorelGroup n) : ReeMatrixGroup n :=
  matrixCosetRep n x.1 * matrixGroupBorel n x.2

@[simp] theorem matrixBruhatParam_none (n : ℕ) (b : BorelGroup n) :
    matrixBruhatParam n (none,b) = matrixGroupBorel n b := one_mul _

theorem matrixBruhatParam_some_val (n : ℕ) (p : ThreeGroup n (ReeField n))
    (b : BorelGroup n) :
    (matrixBruhatParam n (some p,b) : GL (Fin 7) (ReeField n)) = matrixBigParam n (p,b) := by
  simp only [matrixBruhatParam,matrixCosetRep,Subgroup.coe_mul,
    matrixGroupWild_val,matrixGroupWeyl_val]
  rfl

theorem matrixBruhatParam_none_ne_some (n : ℕ) (b c : BorelGroup n)
    (p : ThreeGroup n (ReeField n)) :
    matrixBruhatParam n (none,b) ≠ matrixBruhatParam n (some p,c) := by
  intro h
  have hh := congrArg Subtype.val h
  rw [matrixBruhatParam_none,matrixBruhatParam_some_val] at hh
  exact Set.disjoint_left.mp (matrixBorelCell_disjoint_bigCell n)
    (show klmBorelGL n b ∈ matrixBorelCell n from ⟨b,rfl⟩)
    ⟨(p,c),hh.symm⟩

theorem matrixBruhatParam_injective (n : ℕ) : Function.Injective (matrixBruhatParam n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases a with
  | none =>
    cases c with
    | none =>
      have hb := matrixGroupBorel_injective n (by simpa only [matrixBruhatParam_none] using h)
      exact Prod.ext rfl hb
    | some p => exact False.elim (matrixBruhatParam_none_ne_some n b d p h)
  | some p =>
    cases c with
    | none => exact False.elim (matrixBruhatParam_none_ne_some n d b p h.symm)
    | some r =>
      have hv := congrArg Subtype.val h
      simp only [matrixBruhatParam_some_val] at hv
      have hp := matrixBigParam_injective n hv
      have hpr : p = r := congrArg Prod.fst hp
      have hbd : b = d := congrArg Prod.snd hp
      exact Prod.ext (congrArg some hpr) hbd

theorem matrixBruhatParam_surjective (n : ℕ) : Function.Surjective (matrixBruhatParam n) := by
  intro g
  have hg := g.property
  change (g : GL (Fin 7) (ReeField n)) ∈ (ReeMatrixGroup n : Set _) at hg
  rw [matrixGroup_eq_bruhatCells] at hg
  rcases hg with ⟨b,hb⟩ | ⟨⟨p,b⟩,hb⟩
  · refine ⟨(none,b),?_⟩
    rw [matrixBruhatParam_none]
    apply Subtype.ext
    exact hb
  · exact ⟨(some p,b),Subtype.ext ((matrixBruhatParam_some_val n p b).trans hb)⟩

noncomputable def matrixBruhatEquiv (n : ℕ) :
    MatrixCosetIndex n × BorelGroup n ≃ ReeMatrixGroup n :=
  Equiv.ofBijective (matrixBruhatParam n)
    ⟨matrixBruhatParam_injective n,matrixBruhatParam_surjective n⟩

@[simp] theorem matrixBruhatEquiv_apply (n : ℕ) (a : MatrixCosetIndex n) (b : BorelGroup n) :
    matrixBruhatEquiv n (a,b) = matrixCosetRep n a * matrixGroupBorel n b := rfl

/-- Inversion turns the proved right factorization into coordinates suitable
for mathlib's left-covariant coinduced functions. -/
noncomputable def matrixLeftBruhatEquiv (n : ℕ) :
    BorelGroup n × MatrixCosetIndex n ≃ ReeMatrixGroup n :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
      ((matrixBruhatEquiv n).trans (Equiv.inv _)))

@[simp] theorem matrixLeftBruhatEquiv_apply (n : ℕ) (b : BorelGroup n) (a : MatrixCosetIndex n) :
    matrixLeftBruhatEquiv n (b,a) = matrixGroupBorel n b * (matrixCosetRep n a)⁻¹ := by
  simp [matrixLeftBruhatEquiv,_root_.mul_inv_rev]

theorem matrixCosetIndex_card (n : ℕ) : Nat.card (MatrixCosetIndex n) = q n^3+1 := by
  letI := Fintype.ofFinite (ReeField n)
  letI : Fintype (ThreeGroup n (ReeField n)) :=
    Fintype.ofEquiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm
  change Nat.card (Option (ThreeGroup n (ReeField n))) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,threeGroup_card]

end Ree
