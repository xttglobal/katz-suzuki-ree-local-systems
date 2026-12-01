/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteSubfieldDiagram
public import Ladic.IndEtale
public import Mathlib.RingTheory.Etale.Field

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (F K : Type u) [Field F] [Field K] [Algebra F K] [Algebra.IsSeparable F K]

/-- Every finitely generated subfield of a separable algebraic extension
is finite étale over the base field. -/
instance finiteSubfieldDiagram_etale (s : Finset K) :
    Algebra.Etale F ((finiteSubfieldDiagram F K).obj s) := by
  let E := IntermediateField.adjoin F (s : Set K)
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsSeparable.isSeparable F x).isIntegral)
  haveI : Algebra.IsSeparable F E :=
    Algebra.IsSeparable.of_algHom F K (IntermediateField.val E)
  haveI : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  haveI : Algebra.FinitePresentation F E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  change Algebra.Etale F E
  exact ⟨inferInstance, inferInstance⟩

/-- A separable algebraic field extension has a small filtered étale
presentation, not just the infinitesimal lifting property. -/
theorem separableField_isIndEtale : IsIndEtale F K := by
  classical
  refine ⟨Finset K, inferInstance, inferInstance, finiteSubfieldDiagram F K,
    fun _ => inferInstance, ?_⟩
  exact ⟨(colimit.isColimit _).coconePointUniqueUpToIso
    (finiteSubfieldCocone_isColimit F K)⟩

end Ladic
