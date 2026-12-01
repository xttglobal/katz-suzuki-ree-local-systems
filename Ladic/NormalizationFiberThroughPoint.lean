/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationGlobalFiber

/-! The original whole scheme fiber through a normalization-chart point
is the prime fiber over its contracted prime. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
  (k : Spec (.of B) ⟶ X) [IsOpenImmersion k]
  (hs : k ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
  (hr : ∀ x : X, (∃ q, k q = x) ↔ ∃ v, j v = f x)

include hs in
theorem normalizationChartPoint_image (q : PrimeSpectrum B) :
    j (PrimeSpectrum.comap (algebraMap A B) q) = f (k q) :=
  (congrArg (fun t : Spec (.of B) ⟶ Y => t q) hs).symm

def normalizationFiberThroughPointEquiv (q : PrimeSpectrum B) :
    (q.asIdeal.under A).primesOver B ≃ {x : X // f x = f (k q)} :=
  (normalizationFiberEquiv f j k hs hr (PrimeSpectrum.comap (algebraMap A B) q)).trans
    (Equiv.subtypeEquivRight (fun x => by rw [normalizationChartPoint_image f j k hs q]))

theorem normalizationFiberThroughPointEquiv_apply (q : PrimeSpectrum B)
    (Q : (q.asIdeal.under A).primesOver B) :
    (normalizationFiberThroughPointEquiv f j k hs hr q Q).val =
      k ⟨Q.val, Q.property.1⟩ := rfl

end Ladic
