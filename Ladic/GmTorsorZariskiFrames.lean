/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiModule
public import Ladic.ModuleFrameTrivializations
public import Ladic.SchemeRankOneLocalTrivializations

/-! A torsor point on an open gives a Zariski frame. The construction
preserves the section comparison and scalar action. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A bijective change of scalars and a compatible section equivalence
reflect rank-one bases, including different carrier universes. -/
theorem isModuleFrame_of_equiv
    {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (a : R → S) (ha : Function.Bijective a) (e : M ≃ N)
    (he : ∀ r x, e (r • x) = a r • e x) (x : M)
    (hx : IsModuleFrame (R := S) (e x)) : IsModuleFrame (R := R) x := by
  constructor
  · intro r s h
    apply ha.1
    apply hx.1
    exact (he r x).symm.trans ((congrArg e h).trans (he s x))
  · intro y
    obtain ⟨b, hb⟩ := hx.2 (e y)
    obtain ⟨r, hr⟩ := ha.2 b
    refine ⟨r, e.injective ?_⟩
    exact (he r x).trans ((congrArg (fun c => c • e x) hr).trans hb)

/-- Coefficients act by the map into the structural ring. -/
theorem proetaleZariskiNativeRestriction_smul (X : Scheme.{u})
    (N : SheafOfModules.{u+1} (frameCoefficientRing (largeProetaleStructureRing X)))
    (U : X.Opens) (r : Γ(X, U))
    (x : ((proetaleZariskiNativeModuleRestriction X).obj N).val.obj (op U)) :
    (r • x : ((proetaleZariskiNativeModuleRestriction X).obj N).val.obj (op U)) =
      (let y : N.val.obj (op (ProEt.mk U.ι)) := x
       let a : (largeProetaleStructureRing X).obj.obj (op (ProEt.mk U.ι)) :=
         (proetaleZariskiNativeCoefficientMap X).app (op U) r
       a • y) := rfl

theorem proetaleZariskiNativeCoefficient_bijective (X : Scheme.{u}) (U : X.Opens) :
    Function.Bijective ((proetaleZariskiNativeCoefficientMap X).app (op U)) :=
  (ULift.ringEquiv : ULift.{u+1} Γ(U.toScheme, ⊤) ≃+* Γ(U.toScheme, ⊤)).symm.bijective.comp
    (ConcreteCategory.bijective_of_isIso U.topIso.inv)

variable (X : Scheme.{u})
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- Reflect a structural frame through the proved section comparison. -/
theorem gmTorsorZariskiSection_isFrame (U : X.Opens)
    (x : (gmTorsorZariskiModule X P).val.obj (op U))
    (hx : IsModuleFrame (R := (largeProetaleStructureRing X).obj.obj (op (ProEt.mk U.ι)))
      (M := (proetaleTorsorAssociatedLine X P).val.obj (op (ProEt.mk U.ι)))
      (gmTorsorZariskiSectionEquiv X P U x)) :
    IsModuleFrame (R := Γ(X, U)) x :=
  isModuleFrame_of_equiv (R := Γ(X, U))
    (S := (largeProetaleStructureRing X).obj.obj (op (ProEt.mk U.ι)))
    (M := (gmTorsorZariskiModule X P).val.obj (op U))
    (N := (proetaleTorsorAssociatedLine X P).val.obj (op (ProEt.mk U.ι)))
    ((proetaleZariskiNativeCoefficientMap X).app (op U))
    (proetaleZariskiNativeCoefficient_bijective X U)
    (gmTorsorZariskiSectionEquiv X P U).toEquiv
    (fun r y => ((gmTorsorZariskiSectionEquiv X P U).map_smul r y).trans
      (proetaleZariskiNativeRestriction_smul X (proetaleTorsorAssociatedLine X P) U r _))
    x hx

/-- A point of the original torsor gives a frame of the scheme module, valid
on every Zariski refinement of the given open. -/
def gmTorsorZariskiFrame (U : X.Opens)
    (p : P.carrier.obj.obj (op (ProEt.mk U.ι))) :
    (moduleLineFrameSheaf X.sheaf (gmTorsorZariskiModule X P)).obj.obj (op U) := by
  let z := torsorAssociatedLineFrame.{u+1,u} (largeProetaleStructureRing X)
    (proetaleStructureUnitsTorsor X P) p
  let e := gmTorsorZariskiSectionEquiv X P U
  refine ⟨e.symm z.1, ?_⟩
  intro V f
  apply gmTorsorZariskiSection_isFrame X P V.unop
  have hn := gmTorsorZariskiSectionEquiv_naturality X P f.unop (e.symm z.1)
  have hx := hn.trans (congrArg
    (fun y => (proetaleTorsorAssociatedLine X P).val.map
      ((opensToProetale X).map f.unop).op y) (e.apply_symm_apply z.1))
  exact (congrArg
    (fun y : (proetaleTorsorAssociatedLine X P).val.obj
        (op (ProEt.mk (Scheme.Opens.ι (X := X) V.unop))) =>
      IsModuleFrame (R := (largeProetaleStructureRing X).obj.obj
        (op (ProEt.mk (Scheme.Opens.ι (X := X) V.unop)))) y)
    hx).mpr (z.2 ((opensToProetale X).map f.unop).op)

/-- The frame supplies a structural-unit trivialization on the open
subscheme, with no geometric comparison assumed. -/
def gmTorsorZariskiOpenUnitIso (U : X.Opens)
    (p : P.carrier.obj.obj (op (ProEt.mk U.ι))) :
    (gmTorsorZariskiModule X P).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv (X := X) U).app (gmTorsorZariskiModule X P)).symm ≪≫
    (Scheme.Modules.overEquiv (X := X) U).functor.mapIso
      (moduleFrameTrivialization X.sheaf (gmTorsorZariskiModule X P) U
        (gmTorsorZariskiFrame X P U p)).symm ≪≫
      TopologicalSpace.Opens.sheafOfModulesEquivOverUnit (X := X.toTopCat) U X.ringCatSheaf

end Ladic
