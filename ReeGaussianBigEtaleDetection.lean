/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianBigEtaleTorsor
import ReeGaussianTorsorChart
import ReeGaussianResidueHOne

/-! The native and big étale first cohomology theories detect triviality
on the same open families. The bridge is the torsor on each étale chart,
independent of cohomology coordinates. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite Katz.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000

private theorem nonemptyIsoChart {C : Type*} [Category* C] {T U : C} (A : Cᵒᵖ ⥤ Type 1) (e : T ≅ U) :
    Nonempty (A.obj (op T)) ↔ Nonempty (A.obj (op U)) :=
  ⟨Nonempty.map (A.map e.inv.op),Nonempty.map (A.map e.hom.op)⟩

theorem globalZero_iff_section {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    [EnoughInjectives (Sheaf J Ab.{1})] [HasExt.{1} (Sheaf J Ab.{1})] {T : C} (ht : IsTerminal T)
    (F : Sheaf J Ab.{1}) (x : F.H.{1} 1) :
    x = 0 ↔ Nonempty ((sheafH1FiberTorsor F x).carrier.obj.obj (op T)) := by
  rw [sheafH1FiberTorsor_zero_iff_section]
  let A := (sheafH1FiberTorsor F x).carrier
  constructor
  · rintro ⟨p,_⟩; exact ⟨p (op T)⟩
  · rintro ⟨p⟩
    refine ⟨fun U => A.obj.map (ht.from U.unop).op p,?_⟩
    intro U V f
    rw [show A.obj.map f (A.obj.map (ht.from U.unop).op p) = A.obj.map ((ht.from U.unop).op ≫ f) p from
      (ConcreteCategory.congr_hom (A.obj.map_comp _ _) p).symm]
    exact congrArg (fun m => A.obj.map m.op p) (ht.hom_ext (f.unop ≫ ht.from U.unop) (ht.from V.unop))

variable {X Y : Scheme.{0}} (j : Y ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
local notation "K(" P ")" => Scheme.etaleTopology.over P
local notation "F" => (ellAdicFiniteConstantSystem X ℓ).obj (op r)
local instance bigDetectionGrothendieck (P : Scheme.{0}) : IsGrothendieckAbelian.{1} (Sheaf K(P) Ab.{1}) := by
  have : EssentiallySmall.{1} (Over P) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

theorem bigOpen_zero_iff_section (x : ((constantSheaf K(X) Ab.{1}).obj Λ).H.{1} 1) :
    geometricCohomology (Over.map j) K(Y) K(X) Λ 1 x = 0 ↔
    Nonempty ((sheafH1FiberTorsor _ x).carrier.obj.obj (op (Over.mk j))) := by
  rw [geometricTorsionLiteral_zero_iff]
  let e : (Over.map j).obj (Over.mk (𝟙 Y)) ≅ Over.mk j := Over.isoMk (Iso.refl _) (by simp)
  exact (literalRestriction_zero_iff_torsor_section (Over.map j) K(Y) K(X) Over.mkIdTerminal _ x).trans
    (nonemptyIsoChart _ e)

theorem nativeOpen_zero_iff_section [IsOpenImmersion j] (x : (F).H.{1} 1) :
    ellAdicFiniteCohomologyPullback j ℓ r 1 x = 0 ↔
    Nonempty ((sheafH1FiberTorsor _ x).carrier.obj.obj (op (ProEt.mk j))) := by
  let u := proetaleCompose j
  let J := ProEt.topology Y
  let K := ProEt.topology X
  letI : u.IsContinuous J K := proetaleCompose_continuous j
  letI : u.IsCocontinuous J K := proetaleCompose_cocontinuous j
  let R := u.sheafPushforwardContinuous Ab.{1} J K
  letI : R.IsLeftAdjoint := (u.sheafAdjunctionCocontinuous Ab.{1} J K).isLeftAdjoint
  letI : R.IsRightAdjoint := (u.sheafAdjunctionContinuous Ab.{1} J K).isRightAdjoint
  letI : R.Additive := {map_add := by intros; rfl}
  let e : proetaleAbInverseImage j ≅ R := nativeProetaleRestrictionInverseImageIso j
  let V := ProEt.mk (𝟙 Y)
  let t : u.obj V ≅ ProEt.mk j := MorphismProperty.Over.isoMk (Iso.refl _) (by change 𝟙 Y ≫ j = 𝟙 Y ≫ j; rfl)
  have h := ext_mapExactFunctor_higher_naturality (proetaleAbInverseImage j) R e.hom 1 x
  rw [finiteOpen_exact_zero_iff]
  have h' : (x.mapExactFunctor (proetaleAbInverseImage j) : Ext.{1} _ _ 1) = 0 ↔
      (x.mapExactFunctor R : Ext.{1} _ _ 1) = 0 := by
    rw [← preIso_ext_zero_iff (e.hom.app _) 1,← h,postIso_ext_zero_iff]
  exact h'.trans ((literalRestriction_zero_iff_torsor_section u J K (proetaleIdentityIsTerminal Y) F x).trans
    (nonemptyIsoChart _ t))

variable {I : Type} (U : I → Scheme.{0}) (j' : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (j' i)]

theorem bigOpenFamily_joint_zero_of_native
    (native : ∀ x : (F).H 1, (∀ i, ellAdicFiniteCohomologyPullback (j' i) ℓ r 1 x = 0) → x = 0)
    (y : ((constantSheaf K(X) Ab.{1}).obj Λ).H.{1} 1)
    (hy : ∀ i, geometricCohomology (Over.map (j' i)) K(U i) K(X) Λ 1 y = 0) : y = 0 := by
  let P := sheafH1FiberTorsor _ y
  obtain ⟨x,⟨e⟩⟩ := bigTorsor_native_representative X ℓ r P
  let Q := sheafH1FiberTorsor F x
  have compare {S : Scheme.{0}} (f : S ⟶ X) [IsOpenImmersion f] :
      Nonempty (Q.carrier.obj.obj (op (ProEt.mk f))) ↔ Nonempty (P.carrier.obj.obj (op (Over.mk f))) :=
    ⟨Nonempty.map (e.hom.hom.app (op (Etale.mk f))),Nonempty.map (e.inv.hom.app (op (Etale.mk f)))⟩
  have xx : x = 0 := native x (fun i => (nativeOpen_zero_iff_section (j' i) ℓ r x).mpr
    ((compare (j' i)).mpr ((bigOpen_zero_iff_section (j' i) ℓ r y).mp (hy i))))
  exact (globalZero_iff_section Over.mkIdTerminal _ y).mpr
    ((compare (𝟙 X)).mp ((globalZero_iff_section (proetaleIdentityIsTerminal X) F x).mp xx))

end Katz.AnalyticSite
