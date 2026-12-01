/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFiniteHOneTorsors
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! A section of a finite cover over a relatively integrally closed
overring descends to the original ring. A split special fibre therefore
detects cohomology classes whose restriction to the generic ring is zero. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory AlgebraicGeometry Ladic Opposite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem finiteAlgebraPoint_descends {D B T C : Type} [CommRing D] [CommRing B]
    [CommRing T] [CommRing C] (s : D →+* B) (g : B →+* T) (q : B →+* D)
    (split : q.comp s = RingHom.id D) (inj : Function.Injective g)
    (closed : ∀ x : T, g.IsIntegralElem x → ∃ b : B, g b = x)
    (a : D →+* C) (fin : a.Finite) (f : C →+* T) (sq : f.comp a = g.comp s) :
    ∃ z : C →+* D, z.comp a = RingHom.id D := by
  letI := a.toAlgebra
  letI := g.toAlgebra
  let e : B ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun x y h => inj (congrArg Subtype.val h),g.rangeRestrict_surjective⟩
  let c := f.codRestrict g.range fun x => closed _ (IsIntegral.map_of_comp_eq s f sq.symm (fin.to_isIntegral x))
  let d := e.symm.toRingHom.comp c
  have gd (x : C) : g (d x) = f x := congrArg Subtype.val (e.apply_symm_apply (c x))
  refine ⟨q.comp d,RingHom.ext fun x => ?_⟩
  have eq : d (a x) = s x := inj ((gd (a x)).trans (RingHom.congr_fun sq x))
  exact (congrArg q eq).trans (RingHom.congr_fun split x)

private theorem finiteSchemePoint_descends {D B T : Type} [CommRing D] [CommRing B] [CommRing T]
    (s : D →+* B) (g : B →+* T) (q : B →+* D) (split : q.comp s = RingHom.id D)
    (inj : Function.Injective g) (closed : ∀ x : T, g.IsIntegralElem x → ∃ b : B, g b = x)
    {Q : Scheme.{0}} (f : Q ⟶ Spec (.of D)) [IsFinite f] (p : Spec (.of T) ⟶ Q)
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (g.comp s))) :
    ∃ z : Spec (.of D) ⟶ Q, z ≫ f = 𝟙 _ := by
  letI : IsAffine Q := isAffine_of_isAffineHom f
  let e := Q.isoSpec
  let a := Spec.preimage (e.inv ≫ f)
  let t := Spec.preimage (p ≫ e.hom)
  have ha : a.hom.Finite := (IsFinite.SpecMap_iff a).mp (by rw [Spec.map_preimage]; infer_instance)
  have eq : t.hom.comp a.hom = g.comp s := by
    have h : (p ≫ e.hom) ≫ (e.inv ≫ f) = Spec.map (CommRingCat.ofHom (g.comp s)) := by simpa only [Category.assoc,Iso.hom_inv_id_assoc] using hp
    have h' := congrArg Spec.preimage h
    simp only [Spec.preimage_comp,Spec.preimage_map] at h'
    exact congrArg CommRingCat.Hom.hom h'
  obtain ⟨z,hz⟩ := finiteAlgebraPoint_descends s g q split inj closed a.hom ha t.hom eq
  refine ⟨Spec.map (CommRingCat.ofHom z) ≫ e.inv,?_⟩
  rw [Category.assoc,← Spec.map_preimage (e.inv ≫ f),← Spec.map_comp,← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext hz)

theorem finiteHOne_injective_of_closed_split_chart {D B T : Type} [CommRing D] [CommRing B]
    [CommRing T] (s : D →+* B) (g : B →+* T) (q : B →+* D) (split : q.comp s = RingHom.id D)
    (inj : Function.Injective g) (closed : ∀ x : T, g.IsIntegralElem x → ∃ b : B, g b = x)
    {ℓ : ℕ} [Fact ℓ.Prime] (torsors : FiniteHOneTorsorRepresentation ℓ) (r : ℕ) :
    Function.Injective (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom (g.comp s))) ℓ r 1) := by
  intro x y eq
  apply sub_eq_zero.mp
  let h := Spec.map (CommRingCat.ofHom (g.comp s))
  obtain ⟨Q,f,hfin,_,st,base⟩ := torsors (Spec (.of D)) r (x-y)
  letI := hfin
  obtain ⟨p,hp⟩ := (base _ h).mp ((map_sub _ x y).trans (sub_eq_zero.mpr eq))
  exact st.mpr (finiteSchemePoint_descends s g q split inj closed f p hp)

end Katz.FiniteCoefficients
