/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KummerRigidity
import ReeLocalComparison
import Ree.ActualLaurentDegreeDLocalEnd
import Ree.ActualFreeTorsorDegreeDPushout
import Ree.BorelRestriction

/-! The global endpoint on the free Ree torsor. The finite-group comparison
uses the two geometric chart pieces. Physical rigidity is applied on the
tame Kummer pullback, using its inertia subgroup. -/

noncomputable section
namespace Ree.RationalEquationField
open Representation Module

private def restrictEquiv {I G E V W : Type*} [Group I] [Group G] [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {ρ : Representation E G V} {σ : Representation E G W} (f : ρ.Equiv σ) (i : I →* G) :
    Representation.Equiv (ρ.comp i) (σ.comp i) :=
  Representation.Equiv.mk f.toLinearEquiv fun g => f.toIntertwiningMap.isIntertwining' (i g)

private theorem conj_one {E V W : Type} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (e : V ≃ₗ[E] W) : e.conj (1 : End E V) = 1 := by
  ext x
  simp [LinearEquiv.conj_apply_apply]

variable (n : ℕ)

abbrev reeCoverInertiaUp {C : Type} [CommGroup C]
    (deck : reeFreeGeometricFundamentalGroup n →* C) :
    (deck.comp (reeLaurentInertiaToGlobalFundamentalGroup n)).ker →* deck.ker where
  toFun i := ⟨reeLaurentInertiaToGlobalFundamentalGroup n i, i.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

variable {E V : Type} [Field E] [CharZero E] [IsAlgClosed E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

local instance : Fintype (ReeField n) := Fintype.ofFinite _
local instance : Fintype (BorelGroup n) := Fintype.ofFinite _

private abbrev GrossMatrix : Representation E (ReeMatrixGroup n) (Fin (D n) → E) :=
  Ladic.matrixRepresentation (matrixDegreeDRep (E := E) n)

/-- The two chart pieces recover the restriction of the equation-cover
pushout at its Laurent point. The quadratic line is the origin and the
critical module is detected by its dimension and central action. -/
def reeFourierInertiaMatch (hn : 1 ≤ n) {W : Type}
    [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (ρ : Representation E (reeFreeGeometricFundamentalGroup n) V)
    (critical : Representation E (BorelGroup n) W)
    (criticalRank : finrank E W = q n * (q n - 1))
    (central : ∃ c v, critical (borelWild n (ThreeGroup.central c)) v ≠ v)
    (fromCharts : Representation.Equiv (ρ.comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      (((borelQuadraticLine (E := E) n).prod critical).comp (reeLaurentInertiaQuotient n))) :
    Representation.Equiv (ρ.comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp
        (reeLaurentInertiaToGlobalFundamentalGroup n)) := by
  let g := GrossMatrix (E := E) n
  let e := (criticalPair_quadraticLine_matches_Gross hn critical criticalRank central g
    (Ladic.matrixRepresentation_injective (matrixDegreeDRep_injective n hn)) (by simp)).some
  have matchGross := fromCharts.trans (restrictEquiv e (reeLaurentInertiaQuotient n))
  rw [← reeActualLaurentDegreeDLinearRepresentation_borel] at matchGross
  exact matchGross

/-- Apply physical rigidity only to the finite étale Gross pushout on the
Kummer line. Its lisse extension at zero follows from killing the tame
Coxeter inertia. Katz's theorem applies to two lisse representations. -/
def ReeCoverPhysicalRigidity {C Z : Type} [CommGroup C] [Group Z]
    (deck : reeFreeGeometricFundamentalGroup n →* C)
    (zeroInertia : Z →* deck.ker)
    (ρ : Representation E (reeFreeGeometricFundamentalGroup n) V) : Prop :=
  let σ := (reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp deck.ker.subtype;
    (∀ z, σ (zeroInertia z) = 1) →
    Nonempty (Representation.Equiv ((ρ.comp deck.ker.subtype).comp (reeCoverInertiaUp n deck))
      (σ.comp (reeCoverInertiaUp n deck))) → Nonempty (Representation.Equiv (ρ.comp deck.ker.subtype) σ)

/-- The physical-rigidity consequence when the Gross Kummer pullback is
lisse on the same affine line. The last proof uses the local equivalence
restricted along the subgroup at infinity of the Kummer cover. -/
def reeFourierGrossUpstairs {C Z : Type} [CommGroup C] [Group Z]
    (deck : reeFreeGeometricFundamentalGroup n →* C)
    (zeroInertia : Z →* deck.ker)
    (coxeterKilled : ∀ z, reeFreeGeometricMonodromy n (zeroInertia z : deck.ker) = 1)
    (ρ : Representation E (reeFreeGeometricFundamentalGroup n) V)
    (rigidity : ReeCoverPhysicalRigidity n deck zeroInertia ρ)
    (matched : Representation.Equiv (ρ.comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp
        (reeLaurentInertiaToGlobalFundamentalGroup n))) :
    Representation.Equiv (ρ.comp deck.ker.subtype)
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp deck.ker.subtype) := by
  refine (rigidity ?_ ⟨Representation.Equiv.mk matched.toLinearEquiv (fun z => ?_)⟩).some
  · intro z
    change GrossMatrix (E := E) n (reeFreeGeometricMonodromy n (zeroInertia z : deck.ker)) = 1
    rw [coxeterKilled z, map_one]
  · exact matched.toIntertwiningMap.isIntertwining' z.val

/-- Descent from the tame Kummer pullback uses the Laurent inertia map
and coprimality of the Coxeter and Borel orders. -/
def reeFourierGrossDownstairs {C : Type} [CommGroup C] [Fintype C]
    (deck : reeFreeGeometricFundamentalGroup n →* C) (deckOrder : Fintype.card C = e n)
    (inertiaSurjective : Function.Surjective (deck.comp (reeLaurentInertiaToGlobalFundamentalGroup n)))
    (ρ : Representation E (reeFreeGeometricFundamentalGroup n) V)
    (matched : Representation.Equiv (ρ.comp (reeLaurentInertiaToGlobalFundamentalGroup n))
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp
        (reeLaurentInertiaToGlobalFundamentalGroup n)))
    (f : Representation.Equiv (ρ.comp deck.ker.subtype)
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp deck.ker.subtype)) :
    ρ.Equiv (reeActualGlobalDegreeDLinearRepresentation (E := E) n) := by
  let i := reeLaurentInertiaToGlobalFundamentalGroup n
  let b := reeLaurentInertiaQuotient n
  let G := reeActualGlobalDegreeDLinearRepresentation (E := E) n
  have orders : (Fintype.card C).Coprime (Fintype.card (BorelGroup n)) := by
    rw [deckOrder, Fintype.card_eq_nat_card, borelGroup_card]
    exact Katz.KummerRigidity.reeCoprime n
  refine Representation.Equiv.mk f.toLinearEquiv fun x => ?_
  obtain ⟨s, hs, hx⟩ := Katz.KummerRigidity.inertiaKernel_surjects i deck b inertiaSurjective orders (deck x)
  let u : deck.ker := ⟨(i s)⁻¹ * x, by simp [hx]⟩
  have hu : x = i s * u := by simp [u]
  have hG : G (i s) = 1 := by
    change reeActualLaurentDegreeDLinearRepresentation (E := E) n s = 1
    rw [reeActualLaurentDegreeDLinearRepresentation_borel]
    change GrossMatrix (E := E) n (matrixGroupBorel n (b s)) = 1
    rw [hs, map_one, map_one]
  have hρ : ρ (i s) = 1 := by
    apply matched.conj.injective
    rw [conj_one]
    exact (matched.conj_apply_self s).trans hG
  have hρx : ρ x = ρ (u : reeFreeGeometricFundamentalGroup n) := by
    rw [hu, map_mul, hρ, one_mul]
  have hGx : G x = G (u : reeFreeGeometricFundamentalGroup n) := by
    rw [hu, map_mul, hG, one_mul]
  change f.toLinearMap ∘ₗ ρ x = G x ∘ₗ f.toLinearMap
  rw [hρx, hGx]
  exact f.toIntertwiningMap.isIntertwining' u

theorem grossMonodromyUpstairs_surjective (hn : 1 ≤ n) {C : Type} [CommGroup C]
    (deck : reeFreeGeometricFundamentalGroup n →* C) :
    Function.Surjective ((reeFreeGeometricMonodromy n).comp deck.ker.subtype) := by
  letI : IsSimpleGroup (ReeMatrixGroup n) := matrixGroup_isSimple n hn
  obtain ⟨a, b, hab⟩ := borel_noncommutative n
  apply Katz.KummerRigidity.simpleImage_surjects_on_ker deck _ (reeFreeGeometricMonodromy_surjective n)
  refine ⟨matrixGroupBorel n a, matrixGroupBorel n b, ?_⟩
  intro h
  apply hab
  exact matrixGroupBorel_injective n (by simpa only [map_mul] using h)

/-- The image on the Kummer subgroup is the full Ree group. The kernel
comparison uses the representation equivalence, so the image is the
image of the given Fourier representation. -/
def reeFourierGrossImage (hn : 1 ≤ n) {C : Type} [CommGroup C]
    (deck : reeFreeGeometricFundamentalGroup n →* C)
    (ρ : Representation E (reeFreeGeometricFundamentalGroup n) V)
    (f : Representation.Equiv (ρ.comp deck.ker.subtype)
      ((reeActualGlobalDegreeDLinearRepresentation (E := E) n).comp deck.ker.subtype)) :
    (Representation.asGroupHom (ρ.comp deck.ker.subtype)).range ≃* ReeMatrixGroup n := by
  let θ := Representation.asGroupHom (ρ.comp deck.ker.subtype)
  let π := (reeFreeGeometricMonodromy n).comp deck.ker.subtype
  let g := GrossMatrix (E := E) n
  have hg : Function.Injective g := Ladic.matrixRepresentation_injective (matrixDegreeDRep_injective n hn)
  have hk : θ.ker = π.ker := by
    ext x
    change θ x = 1 ↔ π x = 1
    have h : f.conj (ρ x) = g (π x) := f.conj_apply_self x
    constructor
    · intro hx
      apply hg
      have hx' : ρ x = 1 := congrArg Units.val hx
      rw [hx', conj_one] at h
      exact h.symm.trans (map_one g).symm
    · intro hx
      apply Units.ext
      change ρ x = 1
      apply f.conj.injective
      rw [h, hx, conj_one, map_one]
  have hmap : θ.ker.map (MulEquiv.refl _).toMonoidHom = π.ker := by
    change θ.ker.map (MonoidHom.id _) = π.ker
    rw [Subgroup.map_id, hk]
  exact (QuotientGroup.quotientKerEquivRange θ).symm.trans
    ((QuotientGroup.congr _ _ (MulEquiv.refl _) hmap).trans
      (QuotientGroup.quotientKerEquivOfSurjective π (grossMonodromyUpstairs_surjective n hn deck)))

end Ree.RationalEquationField
