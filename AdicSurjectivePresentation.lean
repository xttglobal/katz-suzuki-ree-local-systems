/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AdicLevelEquivalence
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! Completion of a surjective algebra presentation, with the ideal of
definition and its image tracked through every quotient. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open AdicCompletion
set_option backward.isDefEq.respectTransparency false
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (image : I.map f = J)
local notation "Rhat" => AdicCompletion I R
local notation "Shat" => AdicCompletion J S

def adicQuotientMap (n : ℕ) : R ⧸ I^n →+* S ⧸ J^n := Ideal.quotientMap (J^n) f
  (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow,image]))

theorem adicQuotientMap_natural {m n : ℕ} (h : m ≤ n) (x : R ⧸ I^n) :
    Ideal.Quotient.factorPow J h (adicQuotientMap f I J image n x) =
      adicQuotientMap f I J image m (Ideal.Quotient.factorPow I h x) := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

def adicPresentationMap : Rhat →+* Shat := liftLevels I J (adicQuotientMap f I J image)
  (fun h x => adicQuotientMap_natural f I J image h x)

theorem adicPresentationMap_of (x : R) :
    adicPresentationMap f I J image (algebraMap R Rhat x) = algebraMap S Shat (f x) := by
  apply ext_evalₐ
  intro n
  change evalₐ J n (liftLevels I J _ _ (of I R x)) = evalₐ J n (of J S (f x))
  rw [eval_liftLevels,evalₐ_of,evalₐ_of]
  rfl

theorem adicPresentationMap_surjective (finite : I.FG) (surj : Function.Surjective f) :
    Function.Surjective (adicPresentationMap f I J image) := by
  let g := adicPresentationMap f I J image
  let I' := I.map (algebraMap R Rhat)
  let J' := J.map (algebraMap S Shat)
  have square : g.comp (algebraMap R Rhat) = (algebraMap S Shat).comp f := RingHom.ext (adicPresentationMap_of f I J image)
  have mapped : I'.map g = J' := by
    change (I.map _).map _ = _
    rw [Ideal.map_map,square,← Ideal.map_map,image]
  letI : IsAdicComplete I' Rhat := (IsAdicComplete.map_algebraMap_iff I Rhat).mpr (AdicCompletion.isAdicComplete finite)
  have finiteJ : J.FG := image ▸ finite.map f
  letI : IsAdicComplete J' Shat := (IsAdicComplete.map_algebraMap_iff J Shat).mpr (AdicCompletion.isAdicComplete finiteJ)
  letI : IsHausdorff (I'.map g) Shat := mapped ▸ inferInstanceAs (IsHausdorff J' Shat)
  apply surjective_of_mk_map_comp_surjective (I := I') g
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (evalOneₐ J z)
  obtain ⟨a,rfl⟩ := surj b
  refine ⟨algebraMap R Rhat a,?_⟩
  change Ideal.Quotient.mk _ (g (algebraMap R Rhat a)) = Ideal.Quotient.mk _ z
  rw [adicPresentationMap_of,Ideal.Quotient.eq,mapped]
  have eq : evalOneₐ J (algebraMap S Shat (f a) - z) = 0 := by
    rw [map_sub,show evalOneₐ J (algebraMap S Shat (f a)) = Ideal.Quotient.mk _ (f a) from
      RingHom.congr_fun (evalOneₐ_comp_algebraMap_eq_mk J) _,hb,sub_self]
  change _ ∈ J.map (algebraMap S Shat)
  rw [← AdicCompletion.ker_evalOneₐ_eq_map J finiteJ]
  exact eq

end Katz.GaussChartSpecialization
