/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeSpecBasicNormNaturality

/-! Extending an original determinant norm diagram to every
principal-open section ring. All maps on sections are structural comaps.
The raw norm diagram is applied only on original constants; localization
proves the full section and unit squares. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- Structural comap, retaining an explicitly equal target principal open. -/
def actualSpecPrincipalComap (f : R →+* S) (r : R) (q : S) (hq : f r = q) :
    actualFiniteFreeSpecBaseSections R r →+* actualFiniteFreeSpecBaseSections S q :=
  StructureSheaf.comap f (PrimeSpectrum.basicOpen r) (PrimeSpectrum.basicOpen q)
    (by rw [← hq]; exact (PrimeSpectrum.comap_basicOpen f r).le)

theorem actualSpecPrincipalComap_generator (f : R →+* S) (r : R) (q : S)
    (hq : f r = q) (z : R) :
    actualSpecPrincipalComap f r q hq
        (algebraMap R (actualFiniteFreeSpecBaseSections R r) z) =
      algebraMap S (actualFiniteFreeSpecBaseSections S q) (f z) := by
  subst q
  rw [actualSpecPrincipalComap, StructureSheaf.comap_basicOpen]
  exact IsLocalization.map_eq
    (S := actualFiniteFreeSpecBaseSections R r)
    (Q := actualFiniteFreeSpecBaseSections S (f r))
    (M := Submonoid.powers r) (T := Submonoid.powers (f r))
    (g := f) (Submonoid.powers_le.mpr (Submonoid.mem_powers _)) z

variable [Algebra R S] [Algebra T U]
variable [Module.Free R S] [Module.Finite R S] [Module.Free T U] [Module.Finite T U]
variable (a : R →+* T) (b : S →+* U)
  (hc : b.comp (algebraMap R S) = (algebraMap T U).comp a)

def actualSpecPrincipalNormSourceComap (r : R) :
    actualFiniteFreeSpecSourceSections R S r →+*
      actualFiniteFreeSpecSourceSections T U (a r) :=
  actualSpecPrincipalComap b (algebraMap R S r) (algebraMap T U (a r))
    (RingHom.congr_fun hc r)

theorem actualSpecPrincipalNormSourceComap_generator (r : R) (z : S) :
    actualSpecPrincipalNormSourceComap a b hc r
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) z) =
      algebraMap U (actualFiniteFreeSpecSourceSections T U (a r)) (b z) :=
  actualSpecPrincipalComap_generator b (algebraMap R S r) (algebraMap T U (a r))
    (RingHom.congr_fun hc r) z

theorem actualSpecPrincipalNormDiagram (r : R)
    (hN : ∀ z : S, Algebra.norm T (b z) = a (Algebra.norm R z)) :
    (actualFiniteFreeSpecBasicNormMonoidHom T U (a r)).comp
        (actualSpecPrincipalNormSourceComap a b hc r).toMonoidHom =
      (actualSpecPrincipalComap a r (a r) rfl).toMonoidHom.comp
        (actualFiniteFreeSpecBasicNormMonoidHom R S r) := by
  apply IsLocalization.monoidHom_ext (Submonoid.powers (algebraMap R S r))
  apply MonoidHom.ext
  intro z
  change actualFiniteFreeSpecBasicNormMonoidHom T U (a r)
      (actualSpecPrincipalNormSourceComap a b hc r
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) z)) =
    actualSpecPrincipalComap a r (a r) rfl
      (actualFiniteFreeSpecBasicNormMonoidHom R S r
        (algebraMap S (actualFiniteFreeSpecSourceSections R S r) z))
  rw [actualSpecPrincipalNormSourceComap_generator,
    actualFiniteFreeSpecBasicNormMonoidHom_generator,
    actualFiniteFreeSpecBasicNormMonoidHom_generator,
    actualSpecPrincipalComap_generator, hN]

theorem actualSpecPrincipalUnitNormDiagram (r : R)
    (hN : ∀ z : S, Algebra.norm T (b z) = a (Algebra.norm R z))
    (z : (actualFiniteFreeSpecSourceSections R S r)ˣ) :
    actualFiniteFreeSpecBasicUnitNorm T U (a r)
        (Units.map (actualSpecPrincipalNormSourceComap a b hc r).toMonoidHom z) =
      Units.map (actualSpecPrincipalComap a r (a r) rfl).toMonoidHom
        (actualFiniteFreeSpecBasicUnitNorm R S r z) := by
  apply Units.ext
  exact congrArg (fun F => F z.val) (actualSpecPrincipalNormDiagram a b hc r hN)

end Ladic
