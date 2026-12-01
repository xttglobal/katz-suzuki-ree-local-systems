/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerWildRowAuxiliaries

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

omit [CharP K 3] in
theorem fixed_coordinates_solution (n : ℕ) (r u v : K)
    (hr : r ^ q n = r) (hu : u ^ q n = u) (hv : v ^ q n = v) :
    IsSolution n 0 (Coordinates.mk r u v) := by
  simp only [IsSolution, lang, hr, hu, hv, sub_self, mul_zero, and_self]

theorem wild_V_cube (n : ℕ) (r u v : K) (x : Coordinates K) :
    (wild n r u v x).V ^ 3 = x.V ^ 3 +
      2 * r ^ (3 * h n) * x.U ^ 3 + (r ^ (3 * h n)) ^ 2 * x.R ^ 3 + v ^ 3 := by
  have hp (a b : K) : (a + b) ^ 3 = a ^ 3 + b ^ 3 :=
    (frobenius K 3).map_add a b
  have htwo : (2 : K) ^ 3 = 2 := map_ofNat (frobenius K 3) 2
  simp only [wild, hp, mul_pow, htwo, ← pow_mul]
  rw [show h n * 3 = 3 * h n by omega,
    show (2 * h n) * 3 = (3 * h n) * 2 by omega]

theorem auxiliary₆_wild (n : ℕ) (S r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) (hu : u ^ q n = u) (hv : v ^ q n = v)
    (hx : IsSolution n S x) :
    auxiliary₆ n (wild n r u v x) = auxiliary₆ n x - r ^ (3 * h n) * auxiliary₃ n x +
      auxiliary₁ n (Coordinates.mk r u v) * auxiliary₂ n x +
      (auxiliary₂ n (Coordinates.mk r u v) - r * auxiliary₁ n (Coordinates.mk r u v)) *
        auxiliary₁ n x +
      (r ^ (3 * h n) * auxiliary₂ n (Coordinates.mk r u v) -
        auxiliary₁ n (Coordinates.mk r u v) * u ^ (3 * h n)) * x.R +
      auxiliary₆ n (Coordinates.mk r u v) := by
  rw [auxiliary₆_polynomial n S _ (wild_solution n S r u v x hr hu hv hx),
    auxiliary₆_polynomial n S x hx,
    auxiliary₆_polynomial n 0 _ (fixed_coordinates_solution n r u v hr hu hv),
    wild_V_cube, auxiliary₁_wild n r u v x hr, auxiliary₂_wild n r u v x hr,
    ← auxiliary_cubic_identity n S x hx]
  change _ - (x.R + r) * _ = _
  rw [show auxiliary₁ n (Coordinates.mk r u v) = r ^ (3 * h n) * r - u ^ (3 * h n)
    from rfl]
  apply sub_eq_zero.mp
  ring_nf
  reduce_mod_char!

theorem auxiliary₈_wild (n : ℕ) (S r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) (hu : u ^ q n = u) (hv : v ^ q n = v)
    (hx : IsSolution n S x) :
    auxiliary₈ n (wild n r u v x) = auxiliary₈ n x - r * auxiliary₆ n x +
      u ^ (3 * h n) * auxiliary₃ n x - auxiliary₂ n (Coordinates.mk r u v) * auxiliary₂ n x +
      (r * auxiliary₂ n (Coordinates.mk r u v) - auxiliary₃ n (Coordinates.mk r u v)) *
        auxiliary₁ n x +
      (u ^ (3 * h n) * auxiliary₂ n (Coordinates.mk r u v) -
        auxiliary₆ n (Coordinates.mk r u v) -
        r ^ (3 * h n) * auxiliary₃ n (Coordinates.mk r u v)) * x.R +
      auxiliary₈ n (Coordinates.mk r u v) := by
  rw [auxiliary₈_quadratic n S _ (wild_solution n S r u v x hr hu hv hx),
    auxiliary₈_quadratic n S x hx,
    auxiliary₈_quadratic n 0 _ (fixed_coordinates_solution n r u v hr hu hv),
    auxiliary₆_wild n S r u v x hr hu hv hx, auxiliary₁_wild n r u v x hr,
    auxiliary₂_wild n r u v x hr, auxiliary₃_wild n r u v x hr]
  change _ - (x.R + r) * _ - _ = _
  rw [show auxiliary₁ n (Coordinates.mk r u v) = r ^ (3 * h n) * r - u ^ (3 * h n)
    from rfl,
    show auxiliary₂ n (Coordinates.mk r u v) = r * u ^ (3 * h n) - v ^ (3 * h n)
    from rfl]
  apply sub_eq_zero.mp
  ring_nf
  reduce_mod_char!

end Ree.CoordinateChange
