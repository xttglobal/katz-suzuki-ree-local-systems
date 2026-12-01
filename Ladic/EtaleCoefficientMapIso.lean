/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleDiscreteCoefficientConstant

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem constantSheafAdj_homEquiv_sections
    {C A : Type*} [Category* C] [Category* A]
    (J : GrothendieckTopology C) [HasWeakSheafify J A]
    {T : C} (hT : IsTerminal T) (R : A) (M : Sheaf J A)
    (f : (constantSheaf J A).obj R ⟶ M) :
    (constantSheafAdj J A hT).homEquiv R M f =
      (toSheafify J ((Functor.const Cᵒᵖ).obj R) ≫ f.hom).app (Opposite.op T) := by
  rw [constantSheafAdj, Adjunction.comp_homEquiv]
  change 𝟙 R ≫ (toSheafify J ((Functor.const Cᵒᵖ).obj R) ≫ f.hom).app (Opposite.op T) = _
  exact Category.id_comp _

variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

/-- The coefficient map used for module inverse image is the canonical
classical constant-section isomorphism, not merely isomorphic to one. -/
theorem etaleCoefficientMap_eq_constantIso :
    etaleCoefficientMap X K = (etaleDiscreteConstantIso X K).hom := by
  let a := constantSheafAdj (smallEtaleTopology X) RingCat.{u + 1}
    (terminalIsTerminal (C := X.Etale))
  let b := etaleRingAdjunction X
  let c := constantSheafAdj (ProEt.topology X) RingCat.{u + 1}
    (isLimitOfHasTerminalOfPreservesLimit (etaleToProetale X))
  let d := discreteCoefficientConstantIso X K
  apply (a.homEquiv _ _).injective
  calc
    a.homEquiv _ _ (etaleCoefficientMap X K) =
        (a.comp b).homEquiv _ _ ((etalePullbackConstantIso X).hom.app (RingCat.of K) ≫ d.hom) := by
      rw [Adjunction.comp_homEquiv]
      rfl
    _ = c.unit.app (RingCat.of K) ≫
        d.hom.hom.app (Opposite.op ((etaleToProetale X).obj (⊤_ X.Etale))) := by
      rw [Adjunction.homEquiv_naturality_right]
      rw [show (a.comp b).homEquiv _ _ ((etalePullbackConstantIso X).hom.app (RingCat.of K)) =
        c.unit.app (RingCat.of K) from
          Adjunction.homEquiv_leftAdjointUniq_hom_app (a.comp b) c (RingCat.of K)]
      rfl
    _ = c.homEquiv _ _ d.hom := (Adjunction.homEquiv_unit c _ _ d.hom).symm
    _ = a.homEquiv _ _ (etaleDiscreteConstantIso X K).hom := by
      rw [constantSheafAdj_homEquiv_sections, constantSheafAdj_homEquiv_sections]
      rw [discreteCoefficientConstantIso_unit, etaleDiscreteConstantIso_unit]
      rfl

instance etaleCoefficientMap_isIso : IsIso (etaleCoefficientMap X K) := by
  rw [etaleCoefficientMap_eq_constantIso]
  infer_instance

end Ladic
