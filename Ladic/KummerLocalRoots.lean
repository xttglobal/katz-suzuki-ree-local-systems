/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootCover
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

/-- An invertible global function acquires an invertible nth root on a
finite etale surjective cover. Pulling the affine Kummer cover back
along U → Spec Γ(U) avoids a separate affine gluing construction. -/
theorem exists_etale_surjective_unit_root (U : Scheme.{u})
    (n : ℕ) (hn : 0 < n) (a : Γ(U, ⊤)ˣ)
    (hnUnit : IsUnit (n : Γ(U, ⊤))) :
    ∃ (V : Scheme.{u}) (f : V ⟶ U),
      IsFinite f ∧ Etale f ∧ Surjective f ∧
        ∃ b : Γ(V, ⊤)ˣ, b ^ n = Units.map f.appTop.hom a := by
  let q := kummerRootCoverMap n a
  letI : IsFinite q := kummerRootCover_finite n hn a
  letI : Etale q := kummerRootCover_etale n hn a hnUnit
  letI : Surjective q := kummerRootCover_surjective n hn a
  let V := pullback U.toSpecΓ q
  let f : V ⟶ U := pullback.fst U.toSpecΓ q
  let g : V ⟶ kummerRootCover n a := pullback.snd U.toSpecΓ q
  let b : Γ(V, ⊤)ˣ := Units.map g.appTop.hom (kummerRootCoverSection n hn a)
  refine ⟨V, f, inferInstance, inferInstance, inferInstance, b, ?_⟩
  have heq : f ≫ U.toSpecΓ = g ≫ q := pullback.condition
  have hc := ConcreteCategory.congr_hom
    (congrArg (fun h : V ⟶ Spec Γ(U, ⊤) => h.appTop) heq)
      ((ΓSpecIso Γ(U, ⊤)).inv (a : Γ(U, ⊤)))
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    Scheme.toSpecΓ_appTop, Iso.inv_hom_id_apply] at hc
  have hr := congrArg (fun c : Γ(kummerRootCover n a, ⊤)ˣ =>
    g.appTop (c : Γ(kummerRootCover n a, ⊤)))
      (kummerRootCoverSection_pow n hn a)
  apply Units.ext
  change (g.appTop (kummerRootCoverSection n hn a : Γ(kummerRootCover n a, ⊤))) ^ n =
    f.appTop (a : Γ(U, ⊤))
  rw [← map_pow]
  exact hr.trans hc.symm

/-- Every unit section on an object of the pro-etale site lifts through
nth power after a single etale surjective covering refinement. -/
theorem proetale_exists_unit_root {X : Scheme.{u}} (U : X.ProEt)
    (n : ℕ) (hn : 0 < n) (a : Γ(U.left, ⊤)ˣ)
    (hnUnit : IsUnit (n : Γ(U.left, ⊤))) :
    ∃ (V : X.ProEt) (f : V ⟶ U),
      Sieve.ofArrows (fun _ : Unit => V) (fun _ => f) ∈ ProEt.topology X U ∧
        ∃ b : Γ(V.left, ⊤)ˣ, b ^ n = Units.map f.left.appTop.hom a := by
  obtain ⟨Y, q, hfin, het, hsurj, b, hb⟩ :=
    exists_etale_surjective_unit_root U.left n hn a hnUnit
  letI : Etale q := het
  letI : Surjective q := hsurj
  letI : WeaklyEtale U.hom := U.prop
  have hcomp : WeaklyEtale (q ≫ U.hom) :=
    MorphismProperty.comp_mem _ q U.hom (etale_le_weaklyEtale _ _ q het) U.prop
  let V : X.ProEt := MorphismProperty.Over.mk _ (q ≫ U.hom) hcomp
  let f : V ⟶ U := MorphismProperty.Over.homMk q rfl
  haveI : Etale f.left := het
  refine ⟨V, f, ?_, b, hb⟩
  exact proetale_etale_family_cover (fun _ : Unit => f)
    (fun x => ⟨(), q.surjective x⟩)

end Ladic
