/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalEquationField
public import Ree.LaurentComplete
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.UniformSpace.AbstractCompletion

@[expose] public section

/-! The constructed Laurent field is a completion of its rational equation
subfield for the uniformity induced by the already constructed valuation.
This is the geometric constant field model, not an identification with the
Gross curve or a descent to F_q. -/

namespace Ree.RationalEquationField

theorem embeddedField_dense (n : ℕ) :
    Dense (embeddedField n : Set (LaurentTower.Extension n)) := by
  let C := (embeddedField n).toSubfield.topologicalClosure
  have hbase (a : LaurentTower.Base n) :
      algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) a ∈ C := by
    have hd : DenseRange (algebraMap (Base n) (LaurentTower.Base n)) :=
      LaurentSeries.coe_range_dense
    have hc : IsClosed {b : LaurentTower.Base n |
        algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) b ∈ C} :=
      (embeddedField n).toSubfield.isClosed_topologicalClosure.preimage
        (LaurentTower.algebraMap_continuous n)
    apply closure_minimal (t := {b : LaurentTower.Base n |
      algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) b ∈ C}) ?_ hc (hd a)
    rintro _ ⟨b, rfl⟩
    change algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
      (algebraMap (Base n) (LaurentTower.Base n) b) ∈ C
    rw [← IsScalarTower.algebraMap_apply (Base n) (LaurentTower.Base n)
      (LaurentTower.Extension n)]
    exact (embeddedField n).toSubfield.le_topologicalClosure
      ((embeddedField n).algebraMap_mem b)
  let L : IntermediateField (LaurentTower.Base n) (LaurentTower.Extension n) :=
    { C with algebraMap_mem' := hbase }
  have hL : L = ⊤ := by
    apply top_unique
    rw [← generates_laurent_extension n]
    apply IntermediateField.adjoin_le_iff.mpr
    exact (embeddedField n).toSubfield.le_topologicalClosure
  intro x
  have hx : x ∈ L := by rw [hL]; trivial
  exact hx

theorem embedding_denseRange (n : ℕ) :
    DenseRange ((↑) : embeddedField n → LaurentTower.Extension n) :=
  (embeddedField_dense n).denseRange_val

/-- The complete valued Laurent extension is a uniform completion of the
rational equation field with its induced uniformity. -/
noncomputable def completion (n : ℕ) : AbstractCompletion (embeddedField n) where
  space := LaurentTower.Extension n
  coe := Subtype.val
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := isUniformEmbedding_subtype_val.isUniformInducing
  dense := embedding_denseRange n

end Ree.RationalEquationField
