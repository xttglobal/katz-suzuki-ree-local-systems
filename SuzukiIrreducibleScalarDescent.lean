/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyCoefficients
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Absolute irreducibility of the inertia action implies irreducibility
of the same stalk over its coefficient field. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Representation Module
open scoped TensorProduct
variable {T F V W Γ : Type*} [Field T] [Field F] [Algebra T F] [Group Γ]
  [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W]

theorem irreducibleFromEquiv {r : Representation T Γ V} {s : Representation T Γ W}
    (e : r.Equiv s) [s.IsIrreducible] [Nontrivial V] : r.IsIrreducible := by
  letI : Nontrivial (Subrepresentation r) :=
    ⟨⟨⊥, ⊤, fun h => absurd (congrArg Subrepresentation.toSubmodule h) bot_ne_top⟩⟩
  refine ⟨fun U => ?_⟩
  let U' : Subrepresentation s := ⟨U.toSubmodule.map e.toLinearEquiv.toLinearMap, by
    rintro g v ⟨x, hx, rfl⟩
    exact ⟨r g x, U.apply_mem_toSubmodule g hx, IntertwiningMap.isIntertwining r s e.toIntertwiningMap g x⟩⟩
  rcases eq_bot_or_eq_top U' with h | h
  · apply Or.inl
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.map_eq_bot_iff.mp (congrArg Subrepresentation.toSubmodule h)
  · apply Or.inr
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.map_eq_top_iff.mp (congrArg Subrepresentation.toSubmodule h)

theorem irreducibleFromSmallerImage {H J : Type*} [Group H] [Group J]
    (r : Representation T Γ V) (i : H →* Γ) (j : J →* Γ) (le : i.range ≤ j.range)
    [Representation.IsIrreducible (r.comp i)] [Nontrivial V] :
    Representation.IsIrreducible (r.comp j) := by
  letI : Nontrivial (Subrepresentation (r.comp j)) :=
    ⟨⟨⊥, ⊤, fun h => absurd (congrArg Subrepresentation.toSubmodule h) bot_ne_top⟩⟩
  refine ⟨fun U => ?_⟩
  let V' : Subrepresentation (r.comp i) := ⟨U.toSubmodule, fun g x hx => by
    obtain ⟨h, hh⟩ := le (show i g ∈ i.range from ⟨g,rfl⟩)
    change r (i g) x ∈ _
    rw [← hh]
    exact U.apply_mem_toSubmodule h hx⟩
  rcases eq_bot_or_eq_top V' with h | h
  · exact .inl (Subrepresentation.toSubmodule_injective (congrArg (fun U : Subrepresentation (r.comp i) => U.toSubmodule) h))
  · exact .inr (Subrepresentation.toSubmodule_injective (congrArg (fun U : Subrepresentation (r.comp i) => U.toSubmodule) h))

theorem irreducibleFromRestriction {H : Type*} [Group H] (r : Representation T Γ V) (i : H →* Γ)
    [Representation.IsIrreducible (r.comp i)] [Nontrivial V] : r.IsIrreducible :=
  irreducibleFromSmallerImage r i (MonoidHom.id _) (fun g _ => ⟨g, rfl⟩)

theorem irreducibleFromMatchedRestriction {H J : Type*} [Group H] [Group J]
    {r : Representation T Γ V} {t : Representation T J V} {i : H →* Γ} {j : H →* J}
    (eq : r.comp i = t.comp j) (h : Representation.IsIrreducible (r.comp i)) (nt : Nontrivial V) :
    t.IsIrreducible := by
  letI := nt
  letI : Representation.IsIrreducible (t.comp j) := (congrArg Representation.IsIrreducible eq).mp h
  exact irreducibleFromRestriction t j

private abbrev tensorRep (F : Type*) [Field F] [Algebra T F] (r : Representation T Γ V) : Representation F Γ (F ⊗[T] V) :=
  (Module.End.baseChangeHom T F V).toMonoidHom.comp r

private def tensorSubrepresentation (r : Representation T Γ V) (U : Subrepresentation r) :
    Subrepresentation (tensorRep F r) := ⟨U.toSubmodule.baseChange F, by
  intro g
  change U.toSubmodule.baseChange F ≤ (U.toSubmodule.baseChange F).comap ((r g).baseChange F)
  rw [Submodule.baseChange_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  change (1 : F) ⊗ₜ[T] (r g v) ∈ Submodule.span F (U.toSubmodule.map (TensorProduct.mk T F V 1))
  rw [← Submodule.baseChange_eq_span]
  exact Submodule.tmul_mem_baseChange_of_mem _ (U.apply_mem_toSubmodule g hv)⟩

theorem irreducibleFromTensor (r : Representation T Γ V) [(tensorRep F r).IsIrreducible]
    [Nontrivial V] : r.IsIrreducible := by
  letI : Nontrivial (Subrepresentation r) :=
    ⟨⟨⊥, ⊤, fun h => absurd (congrArg Subrepresentation.toSubmodule h) bot_ne_top⟩⟩
  refine ⟨fun U => ?_⟩
  rcases eq_bot_or_eq_top (tensorSubrepresentation (F := F) r U) with h | h
  · apply Or.inl
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.baseChange_injective (A := F)
    change U.toSubmodule.baseChange F = (⊥ : Submodule T V).baseChange F
    rw [Submodule.baseChange_bot]
    exact congrArg Subrepresentation.toSubmodule h
  · apply Or.inr
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.baseChange_injective (A := F)
    change U.toSubmodule.baseChange F = (⊤ : Submodule T V).baseChange F
    rw [Submodule.baseChange_top]
    exact congrArg Subrepresentation.toSubmodule h

theorem irreducibleFromScalarExtension {d : ℕ} (b : Basis (Fin d) T V) (r : Representation T Γ V)
    [(scalarExtension F b r).IsIrreducible] [Nontrivial V] : r.IsIrreducible := by
  letI : Nontrivial (F ⊗[T] V) := inferInstance
  letI : (tensorRep F r).IsIrreducible := irreducibleFromEquiv (scalarExtensionEquiv F b r)
  exact irreducibleFromTensor (F := F) r

end Suzuki.GrossMonodromy
