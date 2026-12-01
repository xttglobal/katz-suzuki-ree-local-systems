/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerWildRowHigher
public import Ree.TowerInvolutionRow

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

/-- The row-action coefficients. -/
def wildRowMatrix (n : ℕ) (r u v : K) : Matrix (Fin 7) (Fin 7) K :=
  let z := Coordinates.mk r u v
  let F := r ^ (3 * h n)
  let s := u ^ (3 * h n)
  let t := v ^ (3 * h n)
  let p := auxiliary₁ n z
  let b := auxiliary₂ n z
  let c := auxiliary₃ n z
  let a := auxiliary₆ n z
  let d := auxiliary₈ n z
  !![1,-r,p,-b,-c,a,-d;
     0,1,-F,s,t,p*s-F*b,s*b-a-F*c;
     0,0,1,-r,-r^2,b-r*p,c-r*b;
     0,0,0,1,-r,-p,-b;
     0,0,0,0,1,F,s;
     0,0,0,0,0,1,r;
     0,0,0,0,0,0,1]

theorem involutionRow_wild (n : ℕ) (S r u v : K) (x : Coordinates K)
    (hr : r ^ q n = r) (hu : u ^ q n = u) (hv : v ^ q n = v)
    (hx : IsSolution n S x) :
    involutionRow n (wild n r u v x) =
      Matrix.vecMul (involutionRow n x) (wildRowMatrix n r u v) := by
  unfold involutionRow
  rw [auxiliary₁_wild n r u v x hr, auxiliary₂_wild n r u v x hr,
    auxiliary₃_wild n r u v x hr, auxiliary₆_wild n S r u v x hr hu hv hx,
    auxiliary₈_wild n S r u v x hr hu hv hx]
  funext i
  fin_cases i <;>
    simp [wildRowMatrix, wild, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring

end Ree.CoordinateChange
