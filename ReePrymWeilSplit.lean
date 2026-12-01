/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic

/-! Frobenius on the quotient by an equivariantly split injection. The
factorization of characteristic polynomials and the scalar-power
criterion are elementary linear algebra over the coefficient field. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Module Polynomial
set_option backward.isDefEq.respectTransparency false
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]
variable (i : U →ₗ[K] V) (r : V →ₗ[K] U) (ri : r.comp i = LinearMap.id)
local notation "Q" => V ⧸ i.range
local notation "quotMap" => i.range.mkQ

def picardSplitQuotient : V ≃ₗ[K] U × Q := by
  let h := r.prod quotMap
  apply LinearEquiv.ofBijective h
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have a : r x = 0 := congrArg Prod.fst hx
    have b : Submodule.Quotient.mk x = (0 : Q) := congrArg Prod.snd hx
    obtain ⟨u,rfl⟩ := (Submodule.Quotient.mk_eq_zero i.range).mp b
    have hu := LinearMap.congr_fun ri u
    change r (i u) = u at hu
    rw [← hu,a,map_zero]
  · rintro ⟨u,q⟩
    obtain ⟨v,rfl⟩ := i.range.mkQ_surjective q
    refine ⟨v + i (u-r v), Prod.ext ?_ ?_⟩
    · change r (v + i (u-r v)) = u
      rw [map_add,show r (i (u-r v)) = u-r v from LinearMap.congr_fun ri _]
      abel
    · change quotMap (v + i (u-r v)) = quotMap v
      rw [map_add,show quotMap (i (u-r v)) = 0 from (Submodule.Quotient.mk_eq_zero i.range).mpr ⟨_,rfl⟩,add_zero]

include ri in
theorem picardSplitQuotient_charpoly [FiniteDimensional K U] [FiniteDimensional K V]
    (F : End K U) (G : End K V) (H : End K Q)
    (rF : r.comp G = F.comp r) (qF : (quotMap).comp G = H.comp quotMap) :
    G.charpoly = F.charpoly * H.charpoly := by
  let e := picardSplitQuotient i r ri
  have eq : e.conj G = F.prodMap H := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    change e (G (e.symm (e w))) = _
    rw [e.symm_apply_apply]
    exact Prod.ext (LinearMap.congr_fun rF w) (LinearMap.congr_fun qF w)
  rw [← e.charpoly_conj G,eq,LinearMap.charpoly_prodMap]

/-- A quotient of a semisimple endomorphism inherits the asserted scalar
power whenever each eigenvalue surviving in the quotient has that power. -/
theorem scalar_power_on_quotient [IsAlgClosed K] [FiniteDimensional K V]
    (G : End K V) (H : End K Q) (ss : G.IsSemisimple)
    (qF : (quotMap).comp G = H.comp quotMap) (d : ℕ) (c : K)
    (roots : ∀ α ∈ H.charpoly.roots, α^d = c) : H^d = c • (1 : End K Q) := by
  let A : V →ₗ[K] Q := ((H^d - c • (1 : End K Q))).comp quotMap
  have top : (⊤ : Submodule K V) ≤ A.ker := by
    rw [← ss.iSup_eigenspace_eq_top]
    apply iSup_le
    intro μ w hw
    have hw' := End.mem_eigenspace_iff.mp hw
    have hx : H (quotMap w) = μ • quotMap w := by
      calc
        _ = quotMap (G w) := (LinearMap.congr_fun qF w).symm
        _ = _ := by rw [hw',map_smul]
    by_cases nz : quotMap w = 0
    · change (H^d) (quotMap w) - c • quotMap w = 0
      rw [nz,map_zero,smul_zero,sub_self]
    · have he : H.HasEigenvector μ (quotMap w) := ⟨End.mem_eigenspace_iff.mpr hx,nz⟩
      have isRoot := (End.hasEigenvalue_iff_isRoot_charpoly H μ).mp (End.HasUnifEigenvector.hasUnifEigenvalue he)
      have present := (Polynomial.mem_roots (LinearMap.charpoly_monic H).ne_zero).mpr isRoot
      change (H^d) (quotMap w) - c • quotMap w = 0
      rw [End.HasEigenvector.pow_apply he,roots μ present,sub_self]
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := i.range.mkQ_surjective w
  exact sub_eq_zero.mp (show (H^d) (quotMap v) - c • quotMap v = 0 from top Submodule.mem_top)

end Ree.DefiningField.PrymModel
