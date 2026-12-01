/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianCompactCharacter
import ReeGeometrySelectedInterface

/-! Coordinates of the selected cohomology of the whole Ree chart union,
including the origin. Both eigenspace conditions use the explicit residual
deck transformations of the original product cover. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic AlgebraicGeometry CategoryTheory Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]
  (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
  (compare : FiniteCompactCoproductCoordinates E)
  (laws : GaussianDeckPullbackLaws (k := k) E)
local notation "j" => GaussianProper.affineInclusion (K := k)
local notation "I" => ReeGaussianLabels n
local notation "H" => CompactHOne E (reeResidueOpen n k)
local notation "V" => CompactHOne E j
local notation "Q" => ReeTransitionData.compactPair (k := k) (originalReeDeckResidue n true 0)
local notation "C" => ReeTransitionData.compactPair (k := k) (originalReeDeckResidue n false 1)
local notation "B" => gaussianGenerator (k := k) E

def reeGaussianEvaluation : H ≃ₗ[E] (I → V) := (reeCompactCoordinates_action n k E compare).choose
local notation "ev" => reeGaussianEvaluation n k E compare

theorem reeGaussianEvaluation_natural (d : ReeTransitionData n) (x : H) (i : I) :
    ev (compactHOneAction E (d.compactPair (k := k)) x) i =
      compactHOneAction E (reeGaussianCompactPair (d.gaussianSign i) (d.gaussianCubic i))
        (ev x (d.gaussianPerm i)) :=
  (reeCompactCoordinates_action n k E compare).choose_spec _ _ _ x i

def GaussianReflectionNeg (k : Type) [Field k] [CharP k 3]
    (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] : Prop :=
  ∀ z : CompactHOne E (GaussianProper.affineInclusion (K := k)),
    compactHOneAction E (reeGaussianCompactPair (k := k) true 1) z = -z

variable (negative : GaussianReflectionNeg k E)

include laws negative in
theorem reeGaussianEvaluation_quadratic (x : H) :
    ev (compactHOneAction E Q x) = GaussianCharacter.flip (ev x) := by
  funext i
  rw [reeGaussianEvaluation_natural]
  rcases i with _ | ⟨i,b⟩
  · exact negative _
  · cases b <;> exact laws.identity _

theorem reeGaussianEvaluation_cubic (x : H) (i : I) :
    ev (compactHOneAction E C x) i = B (ev x i) := by
  rw [reeGaussianEvaluation_natural]
  rcases i with _ | ⟨i,b⟩
  · rfl
  · cases b <;> rfl

local notation "GQ" => compactHOneAction E Q
local notation "GC" => compactHOneAction E C
variable (ψ : E)

def reeSelectedCoordinates :
    reeResidueCharacter n E ψ Q C ≃ₗ[E] (Option (ReeCriticalLabel n) → Module.End.eigenspace B ψ) :=
  GaussianCharacter.coordinates ev GQ GC B ψ
    (reeGaussianEvaluation_quadratic n k E compare laws negative) (reeGaussianEvaluation_cubic n k E compare)

include compare laws negative in
theorem reeSelectedCoordinates_rank [FiniteDimensional E V]
    (rank : Module.finrank E (reeResidueCharacter n E ψ Q C) = Fintype.card (Option (ReeCriticalLabel n))) :
    Module.finrank E (Module.End.eigenspace B ψ) = 1 :=
  GaussianCharacter.gaussianLine_rank ev GQ GC B ψ
    (reeGaussianEvaluation_quadratic n k E compare laws negative) (reeGaussianEvaluation_cubic n k E compare) rank

local notation "Rχ" => reeResidueCharacter n E ψ Q C
local notation "T" => reeSelectedCoordinates n k E compare laws negative ψ

include laws negative in
private theorem selected_component (x : Rχ) (i : I) : B (ev x.val i) = ψ • ev x.val i :=
  GaussianCharacter.cubic_on_selected ev GQ GC B ψ
    (reeGaussianEvaluation_quadratic n k E compare laws negative)
    (reeGaussianEvaluation_cubic n k E compare) x i

theorem reeSelectedCoordinates_origin (d : ReeTransitionData n) (x y : Rχ)
    (action : y.val = compactHOneAction E (d.compactPair (k := k)) x.val) :
    (T y none : V) = ψ ^ d.originShift.val • GaussianCharacter.reflect d.originSign (T x none : V) := by
  change ev y.val none = _ • GaussianCharacter.reflect _ (ev x.val none)
  rw [action, reeGaussianEvaluation_natural]
  exact gaussianCompact_scalar E laws negative ψ _ (selected_component n k E compare laws negative ψ x none) _ _

theorem reeSelectedCoordinates_critical (d : ReeTransitionData n) (x y : Rχ)
    (action : y.val = compactHOneAction E (d.compactPair (k := k)) x.val) (i : ReeCriticalLabel n) :
    (T y (some i) : V) = ψ ^ (d.cubicShift i).val •
      GaussianCharacter.reflect ((d.transverseSign i).xor (d.sheetSign i)) (T x (some (d.criticalPerm i)) : V) := by
  apply GaussianCharacter.critical_action ev GQ GC B ψ
    (reeGaussianEvaluation_quadratic n k E compare laws negative) (reeGaussianEvaluation_cubic n k E compare)
  rw [action, reeGaussianEvaluation_natural]
  have perm : d.gaussianPerm (some (i,false)) = some (d.criticalPerm i,d.sheetSign i) := by
    change some (d.criticalPerm i, if d.sheetSign i then !false else false) = _
    cases d.sheetSign i <;> rfl
  rw [perm]
  exact gaussianCompact_scalar E laws negative ψ _
    (selected_component n k E compare laws negative ψ x _) _ _

end Ree.LaurentTower
