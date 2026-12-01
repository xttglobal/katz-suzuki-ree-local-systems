/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! Isomorphisms of module sheaves transport local bases while retaining
their index types. In particular singleton bases remain rank one. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) Ab.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective Ab.{u}]
  {M N : SheafOfModules.{u} R} (e : M ≅ N)

/-- Transport the generating sections, preserving their cover and their
local generator sets. -/
def localGeneratorsData_isoTransport (q : M.LocalGeneratorsData.{t}) :
    N.LocalGeneratorsData.{t} where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  generators i := (q.generators i).ofEpi
    ((SheafOfModules.overFunctor R (q.X i)).map e.hom)

/-- The local basis map after transport is the original basis map followed
by the restricted module isomorphism. -/
theorem localGeneratorsData_isoTransport_π (q : M.LocalGeneratorsData.{t}) (i : q.I) :
    ((localGeneratorsData_isoTransport e q).generators i).π =
      (q.generators i).π ≫ (SheafOfModules.overFunctor R (q.X i)).map e.hom :=
  SheafOfModules.GeneratingSections.ofEpi_π _ _

theorem localGeneratorsData_isoTransport_isLocallyFreeData
    (q : M.LocalGeneratorsData.{t}) [q.IsLocallyFreeData] :
    (localGeneratorsData_isoTransport e q).IsLocallyFreeData where
  isIso i := by
    rw [localGeneratorsData_isoTransport_π]
    infer_instance

/-- No shrink or reindexing is performed on the local basis. -/
theorem localGeneratorsData_isoTransport_generatorIndex
    (q : M.LocalGeneratorsData.{t}) (i : q.I) :
    ((localGeneratorsData_isoTransport e q).generators i).I = (q.generators i).I := rfl

include e

/-- Mathlib local freeness is preserved by a module-sheaf isomorphism,
through its transported generators. -/
theorem moduleSheaf_isLocallyFree_of_iso [hM : M.IsLocallyFree] : N.IsLocallyFree := by
  obtain ⟨q, hq⟩ := hM.exists_isLocallyFreeData
  letI : q.IsLocallyFreeData := hq
  letI := localGeneratorsData_isoTransport_isLocallyFreeData e q
  exact (localGeneratorsData_isoTransport e q).isLocallyFree

/-- A specified singleton local basis stays a singleton local basis under
the isomorphism. This retains the rank-one content beyond local freeness. -/
theorem moduleSheaf_rankOneLocalGenerators_of_iso
    (hM : ∃ q : M.LocalGeneratorsData.{t}, q.IsLocallyFreeData ∧
      ∀ i, (q.generators i).I = PUnit.{u + 1}) :
    ∃ q : N.LocalGeneratorsData.{t}, q.IsLocallyFreeData ∧
      ∀ i, (q.generators i).I = PUnit.{u + 1} := by
  obtain ⟨q, hq, hI⟩ := hM
  letI : q.IsLocallyFreeData := hq
  exact ⟨localGeneratorsData_isoTransport e q,
    localGeneratorsData_isoTransport_isLocallyFreeData e q, hI⟩

end Ladic
