/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTameBaseSource
import SuzukiGrossPlanePlaceSource

/-! The Borel base and the two global plane coordinates generate the
entire second Laurent tower. -/
noncomputable section
namespace Suzuki.GrossPlane
open IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
private theorem mem_of_generation {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E]
    (i : E →+* L) (S : Subfield L) (x : E) (hx : i x ∈ S)
    (base : ∀ a : k, i (algebraMap k E a) ∈ S) (gen : adjoin k {x} = ⊤) (y : E) : i y ∈ S := by
  have hy : y ∈ adjoin k {x} := by rw [gen]; trivial
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz => simpa only [Set.mem_singleton_iff.mp hz] using hx
  | algebraMap a => exact base a
  | add z u _ _ hz hu => rw [map_add]; exact S.add_mem hz hu
  | mul z u _ _ hz hu => rw [map_mul]; exact S.mul_mem hz hu
  | inv z _ hz => rw [map_inv₀]; exact S.inv_mem hz

local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ)
local notation "M" => SecondExtension k n
local notation "B" => TameBaseField k n (geometricFiniteEmbedding n)

theorem tower_generates (S : Subfield M)
    (base : ∀ a : B, algebraMap B M a ∈ S)
    (hR : secondR k n ∈ S) (hZ : secondZ k n ∈ S) : S = ⊤ := by
  have hs : secondS k n ∈ S := secondR_equation k n ▸ S.add_mem (S.pow_mem hR _) hR
  have hF : S.comap (algebraMap F M) = ⊤ := by
    apply Ree.RigidityLaurent.powerChart_generates k (q n - 1) (by have := q_gt_one n; omega)
    · intro y
      let b : B := ⟨tamePowerEmbedding k n y,tamePower_fixed k n (geometricFiniteEmbedding n) y⟩
      exact base b
    · change algebraMap F M (HahnSeries.single 1 1) ∈ S
      have hh : (algebraMap F M (localParameter k)) = (secondS k n)⁻¹ := by
        change _ = (algebraMap F M (localParameter k)⁻¹)⁻¹
        rw [map_inv₀,inv_inv]
      exact (congrArg (fun x : F => algebraMap F M x ∈ S) (localParameter_eq_single k)) ▸ (hh ▸ S.inv_mem hs)
  have h₀ (a : F) : algebraMap F M a ∈ S := by
    change a ∈ S.comap (algebraMap F M)
    rw [hF]
    trivial
  have h₁ (a : FirstExtension k n) : algebraMap (FirstExtension k n) M a ∈ S :=
    mem_of_generation _ S _ hR h₀ (firstR_adjoin_eq_top k n) a
  apply top_unique
  intro y _
  exact mem_of_generation (RingHom.id M) S _ hZ h₁ (secondZ_adjoin k n (geometricFiniteEmbedding n)) y

end Suzuki.GrossPlane
