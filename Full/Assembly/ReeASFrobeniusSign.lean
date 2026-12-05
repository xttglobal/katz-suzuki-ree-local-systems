/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointTransportSource
import Ladic.PrimeASCharacterSheaf
import Ladic.CharacterLocal
import Ladic.FiniteEtaleKrullFieldFundamentalGroup
import ReeDefiningFieldCoefficientTrace
import Mathlib.FieldTheory.Finite.Trace

noncomputable section
namespace ReeASFrobeniusSign
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Opposite
open Suzuki.PointCoherence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable (L : Type) [Field L] [TopologicalSpace L] [IsTopologicalRing L]

/-- The section of the base change `P ×_S V → P` given by a lift `β` of `b`. -/
def sect {P S : Scheme.{0}} (b : P ⟶ S) (V : S.ProEt) (β : P ⟶ V.left)
    (hβ : β ≫ V.hom = b) : Scheme.ProEt.mk (𝟙 P) ⟶ siteObj b V :=
  MorphismProperty.Over.homMk (pullback.lift β (𝟙 P) (by rw [hβ]; exact (Category.id_comp b).symm))
    (pullback.lift_snd _ _ _) trivial

/-- Evaluation of a section over `V` at the geometric point `b`, through the lift `β`:
the adjunction unit at `V`, followed by restriction along the section given by `β`. -/
def evalAt {P S : Scheme.{0}} (b : P ⟶ S) (M : SheafOfModules.{1} (largeCoefficientRing S L))
    (V : S.ProEt) (β : P ⟶ V.left) (hβ : β ≫ V.hom = b) (s : M.val.obj (op V)) :
    (largeCoefficientGlobalSections L P).obj ((largeCoefficientPullback L b).obj M) :=
  ((largeCoefficientPullback L b).obj M).val.map (sect b V β hβ).op
    (((largeCoefficientPullbackAdjunction L b).unit.app M).val.app (op V) s)

theorem sect_map {P S : Scheme.{0}} (b : P ⟶ S) {V' V : S.ProEt} (h : V' ⟶ V)
    (β' : P ⟶ V'.left) (hβ' : β' ≫ V'.hom = b) (hβ : (β' ≫ h.left) ≫ V.hom = b) :
    sect b V' β' hβ' ≫ (proetaleBaseChange b).map h = sect b V (β' ≫ h.left) hβ := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (pullback.lift β' (𝟙 P) _ ≫ pullback.lift (pullback.fst V'.hom b ≫ h.left)
      (pullback.snd V'.hom b) _) ≫ pullback.fst V.hom b = pullback.lift (β' ≫ h.left) (𝟙 P) _ ≫ _
    simp
  · change (pullback.lift β' (𝟙 P) _ ≫ pullback.lift (pullback.fst V'.hom b ≫ h.left)
      (pullback.snd V'.hom b) _) ≫ pullback.snd V.hom b = pullback.lift (β' ≫ h.left) (𝟙 P) _ ≫ _
    simp

theorem evalAt_map {P S : Scheme.{0}} (b : P ⟶ S)
    (M : SheafOfModules.{1} (largeCoefficientRing S L)) {V' V : S.ProEt} (h : V' ⟶ V)
    (β' : P ⟶ V'.left) (hβ' : β' ≫ V'.hom = b) (hβ : (β' ≫ h.left) ≫ V.hom = b)
    (s : M.val.obj (op V)) :
    evalAt L b M V' β' hβ' (M.val.map h.op s) = evalAt L b M V (β' ≫ h.left) hβ s := by
  let N := (largeCoefficientPullback L b).obj M
  let u := (largeCoefficientPullbackAdjunction L b).unit.app M
  have hu : u.val.app (op V') (M.val.map h.op s) =
      N.val.map ((proetaleBaseChange b).map h).op (u.val.app (op V) s) :=
    ConcreteCategory.congr_hom (u.val.naturality h.op) s
  refine (congrArg (N.val.map (sect b V' β' hβ').op) hu).trans ?_
  change N.val.presheaf.map (sect b V' β' hβ').op
      (N.val.presheaf.map ((proetaleBaseChange b).map h).op (u.val.app (op V) s)) =
    N.val.presheaf.map (sect b V (β' ≫ h.left) hβ).op (u.val.app (op V) s)
  rw [← Functor.map_comp_apply, ← op_comp, sect_map]

local notation "Γc" => largeCoefficientGlobalSections L
local notation "Pb" => largeCoefficientPullback L

theorem sect_comp {X Y S : Scheme.{0}} (f : X ⟶ Y) (b : Y ⟶ S) (V : S.ProEt)
    (β : Y ⟶ V.left) (hβ : β ≫ V.hom = b) (hfβ : (f ≫ β) ≫ V.hom = f ≫ b)
    (m : Scheme.ProEt.mk (𝟙 X) ⟶ siteObj f (Scheme.ProEt.mk (𝟙 Y))) :
    m ≫ (proetaleBaseChange f).map (sect b V β hβ) =
      sect (f ≫ b) V (f ≫ β) hfβ ≫ siteComp f b (f ≫ b) rfl V := by
  have hw : m.left ≫ pullback.snd (𝟙 Y) f = 𝟙 X := by
    have := MorphismProperty.Over.w m
    exact this
  have hfst : m.left ≫ pullback.fst (𝟙 Y) f = f := by
    have h := pullback.condition (f := (𝟙 Y)) (g := f)
    rw [Category.comp_id] at h
    rw [h, ← Category.assoc, hw]
    exact Category.id_comp f
  have hsc : (siteComp f b (f ≫ b) rfl V).left ≫ pullback.snd (siteObj b V).hom f =
      pullback.snd V.hom (f ≫ b) := MorphismProperty.Over.w (siteComp f b (f ≫ b) rfl V)
  apply MorphismProperty.Over.Hom.ext
  change m.left ≫ ((proetaleBaseChange f).map (sect b V β hβ)).left =
    (sect (f ≫ b) V (f ≫ β) hfβ).left ≫ (siteComp f b (f ≫ b) rfl V).left
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have h1 := siteComp_first f b (f ≫ b) rfl V
      simp only [first] at h1
      simp only [Category.assoc]
      rw [h1]
      change m.left ≫ pullback.lift (pullback.fst _ f ≫ (sect b V β hβ).left) (pullback.snd _ f) _ ≫
        pullback.fst _ f ≫ pullback.fst V.hom b = pullback.lift (f ≫ β) (𝟙 X) _ ≫ pullback.fst V.hom (f ≫ b)
      simp only [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
      change m.left ≫ pullback.fst (𝟙 Y) f ≫ pullback.lift β (𝟙 Y) _ ≫ pullback.fst V.hom b = _
      rw [pullback.lift_fst, reassoc_of% hfst]
    · simp only [Category.assoc]
      rw [show pullback.fst (siteObj b V).hom f ≫ pullback.snd V.hom b =
        pullback.snd (siteObj b V).hom f ≫ f from pullback.condition]
      rw [reassoc_of% hsc]
      change m.left ≫ pullback.lift (pullback.fst _ f ≫ (sect b V β hβ).left) (pullback.snd _ f) _ ≫
        pullback.snd _ f ≫ f = pullback.lift (f ≫ β) (𝟙 X) _ ≫ pullback.snd V.hom (f ≫ b) ≫ f
      simp only [pullback.lift_snd_assoc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hw).trans (Category.id_comp f))
  · simp only [Category.assoc]
    rw [hsc]
    change m.left ≫ pullback.lift (pullback.fst _ f ≫ (sect b V β hβ).left) (pullback.snd _ f) _ ≫
        pullback.snd _ f = pullback.lift (f ≫ β) (𝟙 X) _ ≫ pullback.snd V.hom (f ≫ b)
    simp only [pullback.lift_snd]
    exact hw

theorem evalAt_pull_rfl {X Y S : Scheme.{0}} (f : X ⟶ Y) (b : Y ⟶ S)
    (M : SheafOfModules.{1} (largeCoefficientRing S L)) (V : S.ProEt)
    (β : Y ⟶ V.left) (hβ : β ≫ V.hom = b) (hfβ : (f ≫ β) ≫ V.hom = f ≫ b)
    (s : M.val.obj (op V)) :
    ((Γc X).map ((pullComp L f b (f ≫ b) rfl).hom.app M)).hom
      (((pullSections L f).app ((Pb b).obj M)).hom (evalAt L b M V β hβ s)) =
      evalAt L (f ≫ b) M V (f ≫ β) hfβ s := by
  let N := (Pb b).obj M
  let Nf := (Pb f).obj N
  let Q := (Pb (f ≫ b)).obj M
  let ν : Nf ⟶ Q := (largeCoefficientPullbackCompIso L f b).hom.app M
  let uf := (largeCoefficientPullbackAdjunction L f).unit.app N
  let ub := (largeCoefficientPullbackAdjunction L b).unit.app M
  let ufb := (largeCoefficientPullbackAdjunction L (f ≫ b)).unit.app M
  obtain ⟨m, hm⟩ : ∃ m : Scheme.ProEt.mk (𝟙 X) ⟶ siteObj f (Scheme.ProEt.mk (𝟙 Y)),
      ∀ x, ((pullSections L f).app N).hom x =
        Nf.val.presheaf.map m.op (uf.val.app (op (Scheme.ProEt.mk (𝟙 Y))) x) := ⟨_, fun _ => rfl⟩
  have hν : ∀ x, ((Γc X).map ((pullComp L f b (f ≫ b) rfl).hom.app M)).hom x =
      ν.val.app (op (Scheme.ProEt.mk (𝟙 X))) x := fun _ => rfl
  have hunit := largeCoefficientPullbackAdjunction_unit_comp L f b M
  have hV := ConcreteCategory.congr_hom (congrArg (fun φ => φ.val.app (op V)) hunit) s
  change ν.val.app (op (siteObj (f ≫ b) V)) (Nf.val.presheaf.map (siteComp f b (f ≫ b) rfl V).op
    (uf.val.app (op (siteObj b V)) (ub.val.app (op V) s))) = ufb.val.app (op V) s at hV
  let sb := sect b V β hβ
  let sfb := sect (f ≫ b) V (f ≫ β) hfβ
  let y := ub.val.app (op V) s
  have h2 : uf.val.app (op (Scheme.ProEt.mk (𝟙 Y))) (N.val.presheaf.map sb.op y) =
      Nf.val.presheaf.map ((proetaleBaseChange f).map sb).op (uf.val.app (op (siteObj b V)) y) :=
    ConcreteCategory.congr_hom (uf.val.naturality sb.op) y
  have h4 (w : Nf.val.obj (op (siteObj (f ≫ b) V))) :
      ν.val.app (op (Scheme.ProEt.mk (𝟙 X))) (Nf.val.presheaf.map sfb.op w) =
        Q.val.presheaf.map sfb.op (ν.val.app (op (siteObj (f ≫ b) V)) w) :=
    ConcreteCategory.congr_hom (ν.val.naturality sfb.op) w
  rw [hm, hν]
  change ν.val.app (op (Scheme.ProEt.mk (𝟙 X))) (Nf.val.presheaf.map m.op
    (uf.val.app (op (Scheme.ProEt.mk (𝟙 Y))) (N.val.presheaf.map sb.op y))) =
      Q.val.presheaf.map sfb.op (ufb.val.app (op V) s)
  rw [h2, ← Functor.map_comp_apply, ← op_comp, sect_comp f b V β hβ hfβ m, op_comp,
    Functor.map_comp_apply, h4, hV]

theorem evalAt_pull {X Y S : Scheme.{0}} (f : X ⟶ Y) (b : Y ⟶ S) (k : X ⟶ S) (h : f ≫ b = k)
    (M : SheafOfModules.{1} (largeCoefficientRing S L)) (V : S.ProEt)
    (β : Y ⟶ V.left) (hβ : β ≫ V.hom = b) (hfβ : (f ≫ β) ≫ V.hom = k)
    (s : M.val.obj (op V)) :
    ((Γc X).map ((pullComp L f b k h).hom.app M)).hom
      (((pullSections L f).app ((Pb b).obj M)).hom (evalAt L b M V β hβ s)) =
      evalAt L k M V (f ≫ β) hfβ s := by
  subst h
  exact evalAt_pull_rfl L f b M V β hβ hfβ s

/-- The stalk operator of a geometric-point automorphism `g` sends the evaluation through
the lift `β` to the evaluation through the lift `g ≫ β`. -/
theorem pointSectionsAction_evalAt {P S : Scheme.{0}} (b : P ⟶ S) (g : P ⟶ P) (hg : g ≫ b = b)
    (M : SheafOfModules.{1} (largeCoefficientRing S L)) (V : S.ProEt)
    (β : P ⟶ V.left) (hβ : β ≫ V.hom = b) (hgβ : (g ≫ β) ≫ V.hom = b)
    (s : M.val.obj (op V)) :
    ((Suzuki.pointSectionsAction L b g hg).app M).hom (evalAt L b M V β hβ s) =
      evalAt L b M V (g ≫ β) hgβ s := by
  rw [pointAction_app]
  exact evalAt_pull L g b b hg M V β hβ hgβ s

/-- Evaluation at a geometric point is linear over constant coefficients. -/
theorem evalAt_const_smul {P S : Scheme.{0}} (b : P ⟶ S)
    (M : SheafOfModules.{1} (largeCoefficientRing S L)) (V : S.ProEt)
    (β : P ⟶ V.left) (hβ : β ≫ V.hom = b) (c : L) (s : M.val.obj (op V)) :
    evalAt L b M V β hβ (largeCoefficientConstantMap L V c • s) =
      c • evalAt L b M V β hβ s := by
  let N := (Pb b).obj M
  let u := (largeCoefficientPullbackAdjunction L b).unit.app M
  have h1 : u.val.app (op V) (largeCoefficientConstantMap L V c • s) =
      largeCoefficientConstantMap L V c • u.val.app (op V) s :=
    (u.val.app (op V)).hom.map_smul _ s
  unfold evalAt
  change N.val.map (sect b V β hβ).op (u.val.app (op V) (largeCoefficientConstantMap L V c • s)) = _
  rw [h1]
  exact N.val.map_smul (sect b V β hβ).op _ _

end ReeASFrobeniusSign

/-! ## The Artin–Schreier character sheaf -/

namespace ReeASFrobeniusSign
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
universe u w

section CharacterSheaf
variable {X : Scheme.{u}} {U : X.ProEt} {G : Type w} [Group G] [Finite G]
  {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ : G →* Kˣ)

theorem characterSection_map {V V' : X.ProEt} (φ : V' ⟶ V)
    (t : (characterSheaf a χ).val.obj (op V)) :
    characterSection a χ V' ((characterSheaf a χ).val.map φ.op t) =
      (characterSection a χ V t).comp (prod.map (𝟙 U) φ).left.base.hom :=
  ConcreteCategory.congr_hom ((characterSheafι a χ).val.naturality φ.op) t

/-- A section over the torsor whose value on the diagonal is `1`. -/
theorem exists_diagonal_one_section [IsIso (proetaleDeckMap a)] :
    ∃ s : (characterSheaf a χ).val.obj (op U),
      (characterSection a χ U s).comp (prod.lift (𝟙 U) (𝟙 U)).left.base.hom = 1 :=
  (characterEvaluation_bijective a χ (op (Over.mk (𝟙 U)))).2 (1 : C(U.left, K))

/-- Restriction along the deck automorphism `(a γ).hom` multiplies the diagonal-one
section by `χ γ⁻¹`. -/
theorem characterSheaf_map_deck [IsIso (proetaleDeckMap a)]
    (s : (characterSheaf a χ).val.obj (op U))
    (hs : (characterSection a χ U s).comp (prod.lift (𝟙 U) (𝟙 U)).left.base.hom = 1) (γ : G) :
    (characterSheaf a χ).val.map (a γ).hom.op s =
      (ContinuousMap.const U.left ((χ γ)⁻¹ : Kˣ) : C(U.left, K)) • s := by
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  apply (characterEvaluation_bijective a χ W).1
  rw [map_smul]
  change (characterSection a χ U ((characterSheaf a χ).val.map (a γ).hom.op s)).comp
      (prod.lift (𝟙 U) (𝟙 U)).left.base.hom = _ • (characterSection a χ U s).comp
      (prod.lift (𝟙 U) (𝟙 U)).left.base.hom
  rw [hs, characterSection_map]
  have hg : prod.lift (𝟙 U) (𝟙 U) ≫ prod.map (𝟙 U) (a γ).hom =
      (a γ).hom ≫ localDeckGraph a (𝟙 U) γ⁻¹ := by
    apply prod.hom_ext
    · simp [localDeckGraph, map_inv]
      exact (a γ).hom_inv_id.symm
    · simp [localDeckGraph]
  have he := equivariant_function_on_graph a χ (𝟙 U) (characterSection a χ U s)
    (characterSection_equivariance_map a χ U s) γ⁻¹
  ext x
  have hx := congrArg (fun z => z.left x) hg
  change (prod.map (𝟙 U) (a γ).hom).left ((prod.lift (𝟙 U) (𝟙 U)).left x) =
    (localDeckGraph a (𝟙 U) γ⁻¹).left ((a γ).hom.left x) at hx
  have hv := congrArg (fun z : C(_, K) => z ((a γ).hom.left x)) he
  have h1 := congrArg (fun z : C(_, K) => z ((a γ).hom.left x)) hs
  rw [localDeckGraph_one] at hv
  simp only [ContinuousMap.comp_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply] at hv h1
  change characterSection a χ U s ((prod.map (𝟙 U) (a γ).hom).left
    ((prod.lift (𝟙 U) (𝟙 U)).left x)) = _
  rw [hx]
  erw [hv, h1]
  simp

end CharacterSheaf

/-! ## Frobenius on an Artin–Schreier root -/

section Root
variable {k Ω : Type} [Field k] [Fintype k] [CharP k 3] [Algebra (ZMod 3) k]
  [Field Ω] [Algebra k Ω]

omit [Fintype k] [Algebra (ZMod 3) k] in
theorem pow_three_pow_root (c : k) (y : Ω) (hy : y ^ 3 - y = algebraMap k Ω c) (i : ℕ) :
    y ^ (3 ^ i) = y + ∑ j ∈ Finset.range i, (algebraMap k Ω c) ^ (3 ^ j) := by
  haveI : CharP Ω 3 := charP_of_injective_algebraMap (algebraMap k Ω).injective 3
  induction i with
  | zero => simp
  | succ i ih =>
    have h3 : y ^ 3 = y + algebraMap k Ω c := by rw [← hy]; ring
    rw [pow_succ, pow_mul, ih, add_pow_char, Finset.sum_range_succ', sum_pow_char, h3]
    simp only [← pow_mul, ← pow_succ, pow_zero, pow_one]
    ring

/-- The inverse of the arithmetic Frobenius moves a root of `Y^3 - Y - c` by `-Tr c`. -/
theorem frobenius_symm_root (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, σ z = z ^ Fintype.card k) (c : k) (y : Ω)
    (hy : y ^ 3 - y = algebraMap k Ω c) :
    σ.symm y = y + algebraMap k Ω (primeASConstant 3 (-(Algebra.trace (ZMod 3) k c))) := by
  have hcard : Fintype.card k = 3 ^ Module.finrank (ZMod 3) k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := k), ZMod.card]
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) k c
  rw [Nat.card_zmod] at htr
  have hconst : primeASConstant 3 (A := k) = algebraMap (ZMod 3) k := Subsingleton.elim _ _
  have hy' : σ y = y + algebraMap k Ω (algebraMap (ZMod 3) k (Algebra.trace (ZMod 3) k c)) := by
    rw [hσ, hcard, pow_three_pow_root c y hy, htr, map_sum]
    simp [map_pow]
  rw [hconst, map_neg, map_neg]
  apply σ.injective
  rw [AlgEquiv.apply_symm_apply, map_add, map_neg, AlgEquiv.commutes, hy']
  ring

end Root

theorem evalAt_congr {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L]
    {P S : Scheme.{0}} (b : P ⟶ S)
    (M : SheafOfModules.{1} (largeCoefficientRing S L)) (V : S.ProEt)
    {β β' : P ⟶ V.left} (e : β = β') (hβ : β ≫ V.hom = b) (hβ' : β' ≫ V.hom = b)
    (s : M.val.obj (op V)) : evalAt L b M V β hβ s = evalAt L b M V β' hβ' s := by
  subst e
  rfl

/-- Generic form: for a character sheaf of a finite torsor `U`, a geometric point `b` with a
lift `β` to `U`, and an automorphism `g` of the point with `g ≫ β = β ≫ (a γ).hom.left`,
the stalk operator of `g` multiplies the image of the diagonal-one section by `χ γ⁻¹`. -/
theorem characterStalk_deck_eigen {S : Scheme.{0}} {U : S.ProEt} {G : Type} [Group G] [Finite G]
    {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (χ : G →* Kˣ) {P : Scheme.{0}}
    (b : P ⟶ S) (g : P ⟶ P) (hg : g ≫ b = b) (β : P ⟶ U.left) (hβ : β ≫ U.hom = b) (γ : G)
    (hgβ : g ≫ β = β ≫ (a γ).hom.left)
    (s₁ : (characterSheaf a χ).val.obj (op U))
    (hs₁ : (characterSection a χ U s₁).comp (prod.lift (𝟙 U) (𝟙 U)).left.base.hom = 1) :
    ((Suzuki.pointSectionsAction K b g hg).app (liftCoefficientModule (characterSheaf a χ))).hom
      (evalAt K b (liftCoefficientModule (characterSheaf a χ)) U β hβ (ULift.up s₁)) =
    (((χ γ)⁻¹ : Kˣ) : K) •
      evalAt K b (liftCoefficientModule (characterSheaf a χ)) U β hβ (ULift.up s₁) := by
  let M := liftCoefficientModule (characterSheaf a χ)
  let h : U ⟶ U := (a γ).hom
  have hgβ' : (g ≫ β) ≫ U.hom = b := by rw [Category.assoc, hβ, hg]
  have hhβ : (β ≫ h.left) ≫ U.hom = b := by rw [← hgβ]; exact hgβ'
  rw [pointSectionsAction_evalAt K b g hg M U β hβ hgβ',
    evalAt_congr b M U hgβ hgβ' hhβ, ← evalAt_map K b M h β hβ hhβ]
  have hdeck := characterSheaf_map_deck a χ s₁ hs₁ γ
  have hM : M.val.map h.op (ULift.up s₁) =
      largeCoefficientConstantMap K U (((χ γ)⁻¹ : Kˣ) : K) • (show M.val.obj (op U) from ULift.up s₁) := by
    change ULift.up ((characterSheaf a χ).val.map h.op s₁) = _
    erw [hdeck]
    rfl
  rw [hM, evalAt_const_smul]

/-- Linear algebra: on a one-dimensional space, an eigenvalue of a nonzero vector is the trace. -/
theorem trace_eq_of_eigen {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hdim : Module.finrank F V = 1) {f : V →ₗ[F] V} {x : V} (hx : x ≠ 0) {lam : F}
    (hfx : f x = lam • x) : LinearMap.trace F V f = lam := by
  haveI : Module.Finite F V := Module.finite_of_finrank_eq_succ hdim
  have hf : f = lam • LinearMap.id := by
    apply LinearMap.ext
    intro v
    obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hdim v
    rw [map_smul, hfx, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  rw [hf, map_smul, LinearMap.trace_id, hdim]
  simp

/-! ## The stalk Frobenius on the Artin–Schreier sheaf -/

section Main
variable {k Ω : Type} [Field k] [Fintype k] [CharP k 3] [Algebra (ZMod 3) k]
  [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (ℓ : ℕ) [Fact ℓ.Prime] (c : k)
local notation "T" => primeCoefficientField 3 ℓ

/-- The geometric point `Spec Ω → Spec k`. -/
abbrev geomPoint : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))

theorem geomPoint_fixed (σ : Ω ≃ₐ[k] Ω) :
    (krullFieldSpecIso σ).inv ≫ geomPoint (k := k) (Ω := Ω) = geomPoint :=
  ((krullFieldSpecIso σ).inv_comp_eq).mpr (krullFieldSpecIso_base σ).symm

/-- The geometric point of the Artin–Schreier torsor given by a root of `Y^3 - Y - c`. -/
def liftPoint (φ : PrimeASAlgebra 3 c →ₐ[k] Ω) :
    Spec (.of Ω) ⟶ (primeASProetaleObject 3 c).left :=
  Spec.map (CommRingCat.ofHom φ.toRingHom)

theorem liftPoint_over (φ : PrimeASAlgebra 3 c →ₐ[k] Ω) :
    liftPoint c φ ≫ (primeASProetaleObject 3 c).hom = geomPoint := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (PrimeASAlgebra 3 c))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact φ.comp_algebraMap

/-- Frobenius moves the root by the deck transformation `(a (ofAdd (Tr c))).hom`, which is
translation of the generator by `-Tr c`. -/
theorem frobenius_liftPoint (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, σ z = z ^ Fintype.card k)
    (φ : PrimeASAlgebra 3 c →ₐ[k] Ω) :
    (krullFieldSpecIso σ).inv ≫ liftPoint c φ = liftPoint c φ ≫
      ((primeASProetaleAction 3 c) (Multiplicative.ofAdd (Algebra.trace (ZMod 3) k c))).hom.left := by
  change Spec.map (CommRingCat.ofHom σ.symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ.toRingHom) =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom
      (primeASDeckAction 3 c (Multiplicative.ofAdd (Algebra.trace (ZMod 3) k c))⁻¹).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  have h : (σ.symm.toAlgHom.comp φ) = φ.comp
      (primeASDeckAction 3 c (Multiplicative.ofAdd (Algebra.trace (ZMod 3) k c))⁻¹).toAlgHom := by
    apply primeASAlgebra_hom_ext 3 c
    change σ.symm (φ (primeASGenerator 3 c)) =
      φ (primeASDeckEquiv 3 c (-(Algebra.trace (ZMod 3) k c)) (primeASGenerator 3 c))
    rw [primeASDeckEquiv_generator, map_add, AlgHom.commutes]
    apply frobenius_symm_root σ hσ c
    rw [← map_pow, ← map_sub, primeASGenerator_equation, AlgHom.commutes]
  exact congrArg AlgHom.toRingHom h

/-- **Sign of the Artin–Schreier stalk Frobenius.** Let `M` be the Artin–Schreier sheaf
`primeASLadicSheaf 3 ℓ c` (in the coefficient universe used by `pointSections`), `s₁` its
section over the torsor whose value on the diagonal is `1`, and `x = evalAt … s₁` its image in
the geometric stalk at `Spec Ω → Spec k` through the root `φ`. The stalk operator of
`(krullFieldSpecIso σ).inv`, `σ` the arithmetic Frobenius, multiplies `x` by
`definingAdditiveValue ℓ (Tr c) = ψ(Tr c)`. -/
theorem stalkFrobenius_evalAt (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, σ z = z ^ Fintype.card k)
    (s₁ : (primeASLadicSheaf 3 ℓ c).val.obj (op (primeASProetaleObject 3 c)))
    (hs₁ : (characterSection (primeASProetaleAction 3 c) (primeCoefficientCharacter 3 ℓ)
      (primeASProetaleObject 3 c) s₁).comp
        (prod.lift (𝟙 (primeASProetaleObject 3 c)) (𝟙 _)).left.base.hom = 1)
    (φ : PrimeASAlgebra 3 c →ₐ[k] Ω) :
    ((Suzuki.pointSectionsAction T geomPoint (krullFieldSpecIso σ).inv (geomPoint_fixed σ)).app
        (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))).hom
      (evalAt T geomPoint (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))
        (primeASProetaleObject 3 c) (liftPoint c φ) (liftPoint_over c φ) (ULift.up s₁)) =
    Ree.RationalEquationField.definingAdditiveValue ℓ (Algebra.trace (ZMod 3) k c) •
      evalAt T geomPoint (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))
        (primeASProetaleObject 3 c) (liftPoint c φ) (liftPoint_over c φ) (ULift.up s₁) := by
  have hv : ((primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (Algebra.trace (ZMod 3) k c)))⁻¹ :
      (primeCoefficientField 3 ℓ)ˣ) =
      Ree.RationalEquationField.definingAdditiveValue ℓ (Algebra.trace (ZMod 3) k c) := by
    rw [← map_inv]
    rfl
  rw [← hv]
  exact characterStalk_deck_eigen (primeASProetaleAction 3 c) (primeCoefficientCharacter 3 ℓ)
    geomPoint (krullFieldSpecIso σ).inv (geomPoint_fixed σ) (liftPoint c φ) (liftPoint_over c φ)
    _ (frobenius_liftPoint c σ hσ φ) s₁ hs₁

/-- The hypotheses of `stalkFrobenius_evalAt` are satisfiable: a diagonal-one section exists. -/
theorem exists_primeAS_diagonal_one_section :
    ∃ s₁ : (primeASLadicSheaf 3 ℓ c).val.obj (op (primeASProetaleObject 3 c)),
      (characterSection (primeASProetaleAction 3 c) (primeCoefficientCharacter 3 ℓ)
        (primeASProetaleObject 3 c) s₁).comp
          (prod.lift (𝟙 (primeASProetaleObject 3 c)) (𝟙 _)).left.base.hom = 1 :=
  exists_diagonal_one_section _ _

/-- A root `φ` of `Y^3 - Y - c` in `Ω` exists, as `stalkFrobenius_evalAt` requires. -/
theorem nonempty_liftPoint : Nonempty (PrimeASAlgebra 3 c →ₐ[k] Ω) := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (primeASPolynomial 3 (algebraMap k Ω c)) (by
    rw [Polynomial.degree_eq_natDegree (primeASPolynomial_monic 3 _).ne_zero,
      primeASPolynomial_natDegree]
    decide)
  have hy' : y ^ 3 - y = algebraMap k Ω c := by
    have := hy
    rw [Polynomial.IsRoot, ← Polynomial.eval₂_id, primeASPolynomial_eval₂] at this
    exact sub_eq_zero.mp this
  exact ⟨primeASLift 3 c y hy'⟩

/-- Trace form, in exactly the shape of `polynomialStalkTrace`: if the geometric stalk is
one-dimensional and the image `x` of the diagonal-one section is nonzero, the Frobenius trace
is `definingAdditiveValue ℓ (Tr c)`. -/
theorem stalkFrobenius_trace (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, σ z = z ^ Fintype.card k)
    (s₁ : (primeASLadicSheaf 3 ℓ c).val.obj (op (primeASProetaleObject 3 c)))
    (hs₁ : (characterSection (primeASProetaleAction 3 c) (primeCoefficientCharacter 3 ℓ)
      (primeASProetaleObject 3 c) s₁).comp
        (prod.lift (𝟙 (primeASProetaleObject 3 c)) (𝟙 _)).left.base.hom = 1)
    (φ : PrimeASAlgebra 3 c →ₐ[k] Ω)
    (hdim : Module.finrank T ((Suzuki.pointSections T (geomPoint (k := k) (Ω := Ω))).obj
      (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))) = 1)
    (hx : evalAt T geomPoint (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))
        (primeASProetaleObject 3 c) (liftPoint c φ) (liftPoint_over c φ) (ULift.up s₁) ≠ 0) :
    LinearMap.trace T _ (((Suzuki.pointSectionsAction T geomPoint (krullFieldSpecIso σ).inv
        (geomPoint_fixed σ)).app (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))).hom) =
      Ree.RationalEquationField.definingAdditiveValue ℓ (Algebra.trace (ZMod 3) k c) := by
  exact trace_eq_of_eigen hdim hx (stalkFrobenius_evalAt ℓ c σ hσ s₁ hs₁ φ)

end Main

end ReeASFrobeniusSign

/-! ## Nonvanishing: the fibre functor at the geometric point -/

namespace ReeASFrobeniusSign
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
open Suzuki.PointCoherence
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

section Fibre
variable {S P : Scheme.{0}} {U : S.ProEt} {G : Type} [Group G] [Finite G]
  {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) (χ : G →* Kˣ) (b : P ⟶ S) (β : P ⟶ U.left) (hβ : β ≫ U.hom = b)

/-- The map `P ×_S V → U ×_S V` given by `β × id`. -/
def fibreMap (V : S.ProEt) : (siteObj b V).left ⟶ (U ⨯ V).left :=
  pullback.lift (pullback.snd V.hom b ≫ β) (pullback.fst V.hom b)
    (by rw [Category.assoc, hβ, pullback.condition]) ≫ (proetaleProdIsoPullback U V).inv

theorem fibreMap_fst (V : S.ProEt) :
    fibreMap b β hβ V ≫ (prod.fst : U ⨯ V ⟶ U).left = pullback.snd V.hom b ≫ β := by
  rw [fibreMap, Category.assoc, ← proetaleProdIsoPullback_hom_fst, Iso.inv_hom_id_assoc,
    pullback.lift_fst]

theorem fibreMap_snd (V : S.ProEt) :
    fibreMap b β hβ V ≫ (prod.snd : U ⨯ V ⟶ V).left = pullback.fst V.hom b := by
  rw [fibreMap, Category.assoc, ← proetaleProdIsoPullback_hom_snd, Iso.inv_hom_id_assoc,
    pullback.lift_snd]

theorem prod_left_ext {V : S.ProEt} {Z : Scheme.{0}} (x y : Z ⟶ (U ⨯ V).left)
    (h1 : x ≫ (prod.fst : U ⨯ V ⟶ U).left = y ≫ (prod.fst : U ⨯ V ⟶ U).left)
    (h2 : x ≫ (prod.snd : U ⨯ V ⟶ V).left = y ≫ (prod.snd : U ⨯ V ⟶ V).left) : x = y := by
  rw [← cancel_mono (proetaleProdIsoPullback U V).hom]
  apply pullback.hom_ext
  · simpa using h1
  · simpa using h2

theorem characterSection_smul (V : S.ProEt) (r : C(V.left, K))
    (t : (characterSheaf a χ).val.obj (op V)) :
    characterSection a χ V (r • t) =
      (r.comp (prod.snd : U ⨯ V ⟶ V).left.base.hom) * characterSection a χ V t := by
  rw [characterSection, map_smul]
  rfl

theorem fibreMap_natural {W V : S.ProEt} (φ : W ⟶ V) :
    fibreMap b β hβ W ≫ (prod.map (𝟙 U) φ).left =
      ((proetaleBaseChange b).map φ).left ≫ fibreMap b β hβ V := by
  have e1 : (prod.map (𝟙 U) φ).left ≫ (prod.fst : U ⨯ V ⟶ U).left =
      (prod.fst : U ⨯ W ⟶ U).left := by
    rw [← MorphismProperty.Comma.comp_left, prod.map_fst, Category.comp_id]
  have e2 : (prod.map (𝟙 U) φ).left ≫ (prod.snd : U ⨯ V ⟶ V).left =
      (prod.snd : U ⨯ W ⟶ W).left ≫ φ.left := by
    rw [← MorphismProperty.Comma.comp_left, prod.map_snd, MorphismProperty.Comma.comp_left]
  have b1 : ((proetaleBaseChange b).map φ).left ≫ pullback.snd V.hom b = pullback.snd W.hom b :=
    pullback.lift_snd _ _ _
  have b2 : ((proetaleBaseChange b).map φ).left ≫ pullback.fst V.hom b =
      pullback.fst W.hom b ≫ φ.left :=
    pullback.lift_fst _ _ _
  apply prod_left_ext
  · rw [Category.assoc, e1, fibreMap_fst, Category.assoc, fibreMap_fst, reassoc_of% b1]
  · rw [Category.assoc, e2, reassoc_of% (fibreMap_snd b β hβ W), Category.assoc, fibreMap_snd, b2]

/-- The fibre functor of the torsor at the geometric point `β`, as a morphism of module sheaves
into the direct image of the coefficient line. -/
def fibreHom : liftCoefficientModule (characterSheaf a χ) ⟶
    (largeCoefficientPushforward K b).obj (SheafOfModules.unit (largeCoefficientRing P K)) where
  val.app V := ModuleCat.ofHom
    (X := (liftCoefficientModule (characterSheaf a χ)).val.obj V)
    (Y := ((largeCoefficientPushforward K b).obj
      (SheafOfModules.unit (largeCoefficientRing P K))).val.obj V)
    { toFun := fun x => (show C((siteObj b V.unop).left, ULift.{1} K) from
        (ContinuousMap.mk ULift.up continuous_uliftUp).comp
          ((characterSection a χ V.unop x.down).comp (fibreMap b β hβ V.unop).base.hom))
      map_add' := by
        intro x y
        apply ContinuousMap.ext
        intro z
        apply ULift.ext
        change characterSection a χ V.unop (x.down + y.down) _ =
          characterSection a χ V.unop x.down _ + characterSection a χ V.unop y.down _
        rw [characterSection, map_add]
        rfl
      map_smul' := by
        intro r x
        apply ContinuousMap.ext
        intro z
        apply ULift.ext
        have hm := characterSection_smul a χ V.unop (continuousCoefficientLiftEquiv r) x.down
        change characterSection a χ V.unop (continuousCoefficientLiftEquiv r • x.down) _ = _
        rw [hm]
        have hs : (prod.snd : U ⨯ V.unop ⟶ V.unop).left.base.hom ((fibreMap b β hβ V.unop).base.hom z) =
            (pullback.fst V.unop.hom b).base.hom z :=
          congrArg (fun φ => φ.base.hom z) (fibreMap_snd b β hβ V.unop)
        change (r ((prod.snd : U ⨯ V.unop ⟶ V.unop).left.base.hom
            ((fibreMap b β hβ V.unop).base.hom z))).down *
              characterSection a χ V.unop x.down ((fibreMap b β hβ V.unop).base.hom z) =
          (r ((pullback.fst V.unop.hom b).base.hom z)).down *
              characterSection a χ V.unop x.down ((fibreMap b β hβ V.unop).base.hom z)
        rw [hs] }
  val.naturality := by
    intro V W f
    ext x
    apply ContinuousMap.ext
    intro z
    apply ULift.ext
    change characterSection a χ W.unop ((characterSheaf a χ).val.map f x.down)
        ((fibreMap b β hβ W.unop).base.hom z) =
      characterSection a χ V.unop x.down ((fibreMap b β hβ V.unop).base.hom
        (((proetaleBaseChange b).map f.unop).left.base.hom z))
    rw [show f = f.unop.op from rfl, characterSection_map]
    exact congrArg (fun φ => characterSection a χ V.unop x.down (φ.base.hom z))
      (fibreMap_natural b β hβ f.unop)

theorem fibreMap_sect :
    (sect b U β hβ).left ≫ fibreMap b β hβ U = β ≫ (prod.lift (𝟙 U) (𝟙 U)).left := by
  have hs1 : (sect b U β hβ).left ≫ pullback.fst U.hom b = β := pullback.lift_fst _ _ _
  have hs2 : (sect b U β hβ).left ≫ pullback.snd U.hom b = 𝟙 P := pullback.lift_snd _ _ _
  apply prod_left_ext
  · rw [Category.assoc, fibreMap_fst, reassoc_of% hs2, Category.assoc,
      ← MorphismProperty.Comma.comp_left, prod.lift_fst]
    exact (Category.id_comp β).trans (Category.comp_id β).symm
  · rw [Category.assoc, fibreMap_snd, hs1, Category.assoc,
      ← MorphismProperty.Comma.comp_left, prod.lift_snd]
    exact (Category.comp_id β).symm

/-- The image of the diagonal-one section in the geometric stalk is nonzero. -/
theorem evalAt_ne_zero [Nonempty P] (s₁ : (characterSheaf a χ).val.obj (op U))
    (hs₁ : (characterSection a χ U s₁).comp (prod.lift (𝟙 U) (𝟙 U)).left.base.hom = 1) :
    evalAt K b (liftCoefficientModule (characterSheaf a χ)) U β hβ (ULift.up s₁) ≠ 0 := by
  intro h0
  let M := liftCoefficientModule (characterSheaf a χ)
  let O := SheafOfModules.unit (largeCoefficientRing P K)
  let A := largeCoefficientPullbackAdjunction K b
  let N := (largeCoefficientPullback K b).obj M
  let ρ := fibreHom a χ b β hβ
  let ρf : N ⟶ O := (A.homEquiv M O).symm ρ
  have hρ : A.unit.app M ≫ (largeCoefficientPushforward K b).map ρf = ρ := by
    exact (A.homEquiv_unit M O ρf).symm.trans (Equiv.apply_symm_apply _ _)
  let u := A.unit.app M
  let x : M.val.obj (op U) := ULift.up s₁
  have hU : ρf.val.app (op (siteObj b U)) (u.val.app (op U) x) = ρ.val.app (op U) x :=
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.val.app (op U)) hρ) x
  have hnat : ρf.val.app (op (Scheme.ProEt.mk (𝟙 P)))
      (N.val.map (sect b U β hβ).op (u.val.app (op U) x)) =
      O.val.map (sect b U β hβ).op (ρf.val.app (op (siteObj b U)) (u.val.app (op U) x)) :=
    ConcreteCategory.congr_hom (ρf.val.naturality (sect b U β hβ).op) _
  have hz : ρf.val.app (op (Scheme.ProEt.mk (𝟙 P)))
      (N.val.map (sect b U β hβ).op (u.val.app (op U) x)) = 0 := by
    change ρf.val.app _ (evalAt K b M U β hβ x) = 0
    rw [h0]
    exact map_zero _
  rw [hnat, hU] at hz
  obtain ⟨p⟩ := ‹Nonempty P›
  have hp := congrArg (fun f : C(P, ULift.{1} K) => (f p).down) hz
  change characterSection a χ U s₁ ((fibreMap b β hβ U).base.hom
    ((sect b U β hβ).left.base.hom p)) = 0 at hp
  have h1 := congrArg (fun f : C(_, K) => f (β.base.hom p)) hs₁
  have hm := congrArg (fun φ => φ.base.hom p) (fibreMap_sect b β hβ)
  change (fibreMap b β hβ U).base.hom ((sect b U β hβ).left.base.hom p) =
    (prod.lift (𝟙 U) (𝟙 U)).left.base.hom (β.base.hom p) at hm
  rw [hm] at hp
  change characterSection a χ U s₁ ((prod.lift (𝟙 U) (𝟙 U)).left.base.hom (β.base.hom p)) = 1 at h1
  rw [h1] at hp
  exact one_ne_zero hp

end Fibre
end ReeASFrobeniusSign

namespace ReeASFrobeniusSign
open CategoryTheory AlgebraicGeometry Ladic Opposite
variable {k Ω : Type} [Field k] [Fintype k] [CharP k 3] [Algebra (ZMod 3) k]
  [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (ℓ : ℕ) [Fact ℓ.Prime] (c : k)

/-- **Unconditional sign.** The geometric stalk of the Artin–Schreier sheaf contains a nonzero
vector on which the stalk operator of `(krullFieldSpecIso σ).inv` (`σ` the arithmetic
Frobenius) acts by `definingAdditiveValue ℓ (Tr c)`. -/
theorem stalkFrobenius_eigenvector (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, σ z = z ^ Fintype.card k) :
    ∃ v : (Suzuki.pointSections (primeCoefficientField 3 ℓ) (geomPoint (k := k) (Ω := Ω))).obj
        (liftCoefficientModule (primeASLadicSheaf 3 ℓ c)),
      v ≠ 0 ∧
      ((Suzuki.pointSectionsAction (primeCoefficientField 3 ℓ) geomPoint (krullFieldSpecIso σ).inv
          (geomPoint_fixed σ)).app (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))).hom v =
        Ree.RationalEquationField.definingAdditiveValue ℓ (Algebra.trace (ZMod 3) k c) • v := by
  obtain ⟨s₁, hs₁⟩ := exists_primeAS_diagonal_one_section ℓ c
  obtain ⟨φ⟩ := nonempty_liftPoint (k := k) (Ω := Ω) c
  haveI : Nonempty (Spec (.of Ω)) := inferInstance
  exact ⟨_, evalAt_ne_zero (primeASProetaleAction 3 c) (primeCoefficientCharacter 3 ℓ)
    geomPoint (liftPoint c φ) (liftPoint_over c φ) s₁ hs₁,
    stalkFrobenius_evalAt ℓ c σ hσ s₁ hs₁ φ⟩

end ReeASFrobeniusSign

/-! ## The geometric stalk is one-dimensional; unconditional trace -/

namespace ReeASFrobeniusSign
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
open Suzuki.PointCoherence
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

section Rank
variable {S P : Scheme.{0}} {U : S.ProEt} {G : Type} [Group G] [Finite G]
  {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (χ : G →* Kˣ) (b : P ⟶ S) (β : P ⟶ U.left)
  (hβ : β ≫ U.hom = b)

/-- The evaluation of a geometric-stalk element through the local trivialization of the
pulled-back character sheaf at the section given by `β`, at a point `p`. -/
def stalkCoord (p : P) :
    (largeCoefficientGlobalSections K P).obj
      ((largeCoefficientPullback K b).obj (liftCoefficientModule (characterSheaf a χ))) →ₗ[K] K where
  toFun x :=
    ((show C(P, ULift.{1} K) from
      ((pullbackLiftedCoefficientModuleLocalLineIso K b U (characterSheaf a χ)
        (characterTrivialization a χ)).hom.val.app (op (Over.mk (sect b U β hβ))) x)) p).down
  map_add' x y := by
    rw [map_add]
    rfl
  map_smul' c x := by
    change ((show C(P, ULift.{1} K) from
      ((pullbackLiftedCoefficientModuleLocalLineIso K b U (characterSheaf a χ)
        (characterTrivialization a χ)).hom.val.app (op (Over.mk (sect b U β hβ)))
          (show ((largeCoefficientPullback K b).obj (liftCoefficientModule (characterSheaf a χ))).val.obj
            (op (Scheme.ProEt.mk (𝟙 P))) from largeCoefficientConstantMap K (Scheme.ProEt.mk (𝟙 P)) c •
            (show ((largeCoefficientPullback K b).obj (liftCoefficientModule (characterSheaf a χ))).val.obj
              (op (Scheme.ProEt.mk (𝟙 P))) from x)))) p).down = _
    rw [map_smul]
    rfl

theorem stalkCoord_bijective [Unique P] :
    Function.Bijective (stalkCoord a χ b β hβ default) := by
  let e := pullbackLiftedCoefficientModuleLocalLineIso K b U (characterSheaf a χ)
    (characterTrivialization a χ)
  let W : (Over (siteObj b U))ᵒᵖ := op (Over.mk (sect b U β hβ))
  have hi (x : _) : e.inv.val.app W (e.hom.val.app W x) = x :=
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.val.app W) e.hom_inv_id) x
  have hh (y : _) : e.hom.val.app W (e.inv.val.app W y) = y :=
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.val.app W) e.inv_hom_id) y
  constructor
  · intro x y hxy
    rw [← hi x, ← hi y]
    congr 1
    have : (show C(P, ULift.{1} K) from e.hom.val.app W x) =
        (show C(P, ULift.{1} K) from e.hom.val.app W y) :=
      ContinuousMap.ext fun p => by rw [Subsingleton.elim p default]; exact ULift.ext _ _ hxy
    exact this
  · intro t
    refine ⟨e.inv.val.app W (show C(P, ULift.{1} K) from ContinuousMap.const P (ULift.up t)), ?_⟩
    change ((show C(P, ULift.{1} K) from e.hom.val.app W (e.inv.val.app W _)) default).down = t
    rw [hh]
    rfl

include β hβ in
theorem pointSections_finrank_one [Unique P] :
    Module.finrank K ((largeCoefficientGlobalSections K P).obj
      ((largeCoefficientPullback K b).obj (liftCoefficientModule (characterSheaf a χ)))) = 1 := by
  rw [(LinearEquiv.ofBijective _ (stalkCoord_bijective a χ b β hβ)).finrank_eq,
    Module.finrank_self]

end Rank
end ReeASFrobeniusSign

namespace ReeASFrobeniusSign
open CategoryTheory AlgebraicGeometry Ladic Opposite
variable {k Ω : Type} [Field k] [Fintype k] [CharP k 3] [Algebra (ZMod 3) k]
  [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (ℓ : ℕ) [Fact ℓ.Prime] (c : k)

/-- The geometric stalk of the Artin–Schreier sheaf is one-dimensional. -/
theorem primeAS_pointSections_finrank :
    Module.finrank (primeCoefficientField 3 ℓ)
      ((Suzuki.pointSections (primeCoefficientField 3 ℓ) (geomPoint (k := k) (Ω := Ω))).obj
        (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))) = 1 := by
  obtain ⟨φ⟩ := nonempty_liftPoint (k := k) (Ω := Ω) c
  exact pointSections_finrank_one (primeASProetaleAction 3 c) (primeCoefficientCharacter 3 ℓ)
    geomPoint (liftPoint c φ) (liftPoint_over c φ)

/-- **Unconditional trace**, in the exact shape of `polynomialStalkTrace`. -/
theorem stalkFrobenius_trace_eq (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, σ z = z ^ Fintype.card k) :
    LinearMap.trace (primeCoefficientField 3 ℓ) _
      (((Suzuki.pointSectionsAction (primeCoefficientField 3 ℓ) geomPoint (krullFieldSpecIso σ).inv
        (geomPoint_fixed σ)).app (liftCoefficientModule (primeASLadicSheaf 3 ℓ c))).hom) =
      Ree.RationalEquationField.definingAdditiveValue ℓ (Algebra.trace (ZMod 3) k c) := by
  obtain ⟨s₁, hs₁⟩ := exists_primeAS_diagonal_one_section ℓ c
  obtain ⟨φ⟩ := nonempty_liftPoint (k := k) (Ω := Ω) c
  exact stalkFrobenius_trace ℓ c σ hσ s₁ hs₁ φ (primeAS_pointSections_finrank ℓ c)
    (evalAt_ne_zero (primeASProetaleAction 3 c) (primeCoefficientCharacter 3 ℓ)
      geomPoint (liftPoint c φ) (liftPoint_over c φ) s₁ hs₁)

end ReeASFrobeniusSign

#print axioms ReeASFrobeniusSign.stalkFrobenius_evalAt
#print axioms ReeASFrobeniusSign.stalkFrobenius_trace
#print axioms ReeASFrobeniusSign.nonempty_liftPoint
#print axioms ReeASFrobeniusSign.exists_primeAS_diagonal_one_section
#print axioms ReeASFrobeniusSign.evalAt_ne_zero
#print axioms ReeASFrobeniusSign.stalkFrobenius_eigenvector
#print axioms ReeASFrobeniusSign.primeAS_pointSections_finrank
#print axioms ReeASFrobeniusSign.stalkFrobenius_trace_eq
