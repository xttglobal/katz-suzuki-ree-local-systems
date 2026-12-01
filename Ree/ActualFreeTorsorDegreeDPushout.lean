/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFreeTorsorMonodromySurjective
public import Ree.MatrixDegreeDExists

/-! The degree-D pushout of the free finite-étale Ree torsor on its
geometric fiber-functor group. Its monodromy image and global
irreducibility follow from the torsor surjection and the finite-group
degree-D representation. This does not identify the object with the
normalized Katz Fourier sheaf or Gross's Deligne-Lusztig torsor. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory Suzuki Matrix
variable (n : ℕ) {E : Type} [Field E] [CharZero E] [IsAlgClosed E]

def reeFreeDegreeDMonodromyRep :
    reeFreeGeometricFundamentalGroup n →* GL (Fin (D n)) E := by
  letI := Fintype.ofFinite (ReeField n)
  exact (matrixDegreeDRep (E := E) n).comp (reeFreeGeometricMonodromy n)

theorem reeFreeDegreeDMonodromy_onto :
    (reeFreeDegreeDMonodromyRep (E := E) n).range = (show ReeMatrixGroup n →* GL (Fin (D n)) E from by
      letI := Fintype.ofFinite (ReeField n)
      exact matrixDegreeDRep (E := E) n).range := by
  letI := Fintype.ofFinite (ReeField n)
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨reeFreeGeometricMonodromy n g, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨γ, rfl⟩ := reeFreeGeometricMonodromy_surjective n g
    exact ⟨γ, rfl⟩

theorem reeFreeDegreeDMonodromy_irreducible (hn : 1 ≤ n) :
    IsIrreducibleMatrixRep (reeFreeDegreeDMonodromyRep (E := E) n) := by
  letI := Fintype.ofFinite (ReeField n)
  intro W hW
  apply matrixDegreeDRep_isIrreducible (E := E) n hn W
  intro g v hv
  obtain ⟨γ, rfl⟩ := reeFreeGeometricMonodromy_surjective n g
  exact hW γ v hv

def reeFreeDegreeDMonodromyGroupEquiv (hn : 1 ≤ n) :
    ↥((reeFreeDegreeDMonodromyRep (E := E) n).range) ≃* ReeMatrixGroup n := by
  letI := Fintype.ofFinite (ReeField n)
  exact (MulEquiv.subgroupCongr (reeFreeDegreeDMonodromy_onto (E := E) n)).trans
    (MonoidHom.ofInjective (matrixDegreeDRep_injective (E := E) n hn)).symm

end Ree.RationalEquationField
