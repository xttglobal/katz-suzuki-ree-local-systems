/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePowerCoverGroups
import SuzukiInverseKummerOpen

/-!
# Surjectivity for `G_m ⊂ A¹` from the Suzuki-side normal dense-open surjectivity

`Katz.AffineOpenFundamentalSurjectivity` is the instance `R = k[X]` (an integrally closed domain),
`S = k[T, T⁻¹]` (a domain), `j = Ree.multiplicativeLineInclusion k` (an open immersion, by the
library instance `Ree.multiplicativeLineInclusion_isOpenImmersion`) of
`Suzuki.GrossMonodromy.NormalOpenFundamentalSurjectivity`.
-/

noncomputable section
namespace Katz.FullFundamental
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false

/-- `Katz.AffineOpenFundamentalSurjectivity` follows from
`Suzuki.GrossMonodromy.NormalOpenFundamentalSurjectivity`. -/
theorem affineOpenFundamentalSurjectivity_of_normalOpen
    (normal : Suzuki.GrossMonodromy.NormalOpenFundamentalSurjectivity) :
    AffineOpenFundamentalSurjectivity := by
  intro k Ω _ _ _ x
  exact normal (R := k[X]) (S := LaurentPolynomial k) (Ree.multiplicativeLineInclusion k) x

end Katz.FullFundamental

#print axioms Katz.FullFundamental.affineOpenFundamentalSurjectivity_of_normalOpen
