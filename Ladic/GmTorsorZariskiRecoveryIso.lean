/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiRealizationRecovery
public import Ladic.ProetaleZariskiModuleCounit

/-! Recovery of the original structural pro-etale line from its scheme
module. The canonical recovery morphism is invertible because its site
counit is invertible on the proved Zariski trivializing cover. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Adjunction
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {K : E ⥤ D}

/-- Composing with a coefficient equivalence retains an invertible counit. -/
theorem realizationAdjunction_compCounit_isIso
    (a : F ⊣ G) (b : H ⊣ K) (N : E)
    [IsIso (a.counit.app (K.obj N))] [IsIso (b.counit.app N)] :
    IsIso ((a.comp b).counit.app N) := by
  rw [Adjunction.comp_counit_app]
  infer_instance

/-- An isomorphism of restricted modules has invertible adjunct whenever
the counit at its target is invertible. -/
theorem realizationAdjunction_isoAdjunct_isIso
    (a : F ⊣ G) {M : C} {N : D} (e : M ≅ G.obj N)
    [IsIso (a.counit.app N)] : IsIso ((a.homEquiv M N).symm e.hom) := by
  rw [Adjunction.homEquiv_counit]
  infer_instance
end Adjunction

variable (X : Scheme.{u})
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- The native-coefficient adjunction counit recovers the original
associated line. Its only local input is the proved Zariski section cover. -/
theorem proetaleNativeModuleCounit_associatedLine_isIso :
    IsIso ((proetaleNativeModuleAdjunction X).counit.app
      (proetaleTorsorAssociatedLine X P)) := by
  let N := proetaleTorsorAssociatedLine X P
  let e := proetaleZariskiCoefficientEquivalence X
  let a := SheafOfModules.pullbackPushforwardAdjunction
    (F := opensToProetale X) (proetaleZariskiRingMap X)
  letI : IsIso (a.counit.app N) :=
    proetaleZariskiCounit_associatedLine_isIso X P
  letI : IsIso (e.toAdjunction.counit.app
      ((SheafOfModules.pushforward (F := opensToProetale X)
        (proetaleZariskiRingMap X)).obj N)) := by
    change IsIso (e.counitIso.hom.app _)
    infer_instance
  exact realizationAdjunction_compCounit_isIso e.toAdjunction a N

/-- The canonical global recovery map is an isomorphism of structural
module sheaves, not only a local or objectwise comparison. -/
theorem gmTorsorZariskiRecoveryMap_isIso : IsIso (gmTorsorZariskiRecoveryMap X P) := by
  letI := proetaleNativeModuleCounit_associatedLine_isIso X P
  exact realizationAdjunction_isoAdjunct_isIso
    (proetaleNativeModuleAdjunction X) (gmTorsorZariskiLiftIso X P)

/-- Ringed-site realization of the constructed scheme module recovers the
original associated pro-etale line for every structural torsor. -/
def gmTorsorZariskiRecoveryIso :
    (schemeModuleProetaleRealization X).obj (gmTorsorZariskiModule X P) ≅
      proetaleTorsorAssociatedLine X P :=
  letI := gmTorsorZariskiRecoveryMap_isIso X P
  asIso (gmTorsorZariskiRecoveryMap X P)

end Ladic
