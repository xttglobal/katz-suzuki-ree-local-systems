/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FlatDiagonalAlgebraTransfer
public import Ladic.PureIdealsReducedLocal
public import Ladic.WeaklyEtaleField
public import Ladic.LocalizationIndEtale

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (K B : Type u) [Field K] [CommRing B] [Algebra K B]
  [Algebra.WeaklyEtale K B]
include K

/-- Every quotient of a weakly étale algebra over a field is flat over
the algebra. The target algebra need not be a field or finitely generated. -/
theorem weaklyEtaleFieldAlgebra_pure (I : Ideal B) : I.Pure :=
  flat_algebra_of_flat_diagonal K B (B ⧸ I)
    (Algebra.WeaklyEtale.flat_lmul' K B)

/-- Weakly étale algebras over fields are absolutely flat: every module
over the algebra is flat, without a finite-generation assumption. -/
theorem weaklyEtaleFieldAlgebra_flat (M : Type*) [AddCommGroup M] [Module B M] :
    Module.Flat B M :=
  flat_of_pure_ideals B M (weaklyEtaleFieldAlgebra_pure K B)

/-- Weakly étale algebras over fields are reduced. -/
theorem weaklyEtaleFieldAlgebra_isReduced : IsReduced B :=
  isReduced_of_pure_ideals B (weaklyEtaleFieldAlgebra_pure K B)

/-- Every local weakly étale algebra over a field is itself a field. -/
theorem weaklyEtaleFieldAlgebra_local_isField [IsLocalRing B] : IsField B := by
  haveI := weaklyEtaleFieldAlgebra_pure K B (IsLocalRing.maximalIdeal B)
  exact isField_of_pure_maximalIdeal B

/-- Olivier's conclusion over a separably closed base field, for an
arbitrary local weakly étale algebra, without an ind-étale hypothesis. -/
theorem sepClosed_weaklyEtaleLocal_bijective [IsSepClosed K] [IsLocalRing B] :
    Function.Bijective (algebraMap K B) := by
  letI := (weaklyEtaleFieldAlgebra_local_isField K B).toField
  exact sepClosed_weaklyEtaleField_bijective K B

/-- Every prime localization of a weakly étale algebra over a field is a field. -/
theorem weaklyEtaleFieldAlgebra_atPrime_isField (p : Ideal B) [p.IsPrime] :
    IsField (Localization.AtPrime p) := by
  haveI : Algebra.WeaklyEtale B (Localization.AtPrime p) :=
    indEtale_weaklyEtale B _ (localization_isIndEtale p.primeCompl)
  haveI : Algebra.WeaklyEtale K (Localization.AtPrime p) :=
    Algebra.WeaklyEtale.trans K B _
  exact weaklyEtaleFieldAlgebra_local_isField K (Localization.AtPrime p)

end Ladic
