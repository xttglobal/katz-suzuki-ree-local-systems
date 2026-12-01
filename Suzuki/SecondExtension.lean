/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.AdditiveFieldDegree
import Suzuki.FirstCentralCharacter

/-! The second tower field. Its relative degree q follows from the
proved nontriviality of every central Artin–Schreier character; the
degree of the full tower is q².
-/

namespace Suzuki

variable (k : Type*) [Field k] (n : ℕ)

noncomputable def secondParameter : FirstExtension k n :=
  firstR k n ^ h n * algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)

noncomputable abbrev SecondExtension := AdditiveSplittingField (FirstExtension k n) n (secondParameter k n)

instance secondExtension_finiteDimensional : FiniteDimensional (LaurentSeries k) (SecondExtension k n) :=
  FiniteDimensional.trans (LaurentSeries k) (FirstExtension k n) (SecondExtension k n)

variable [CharP k 2]

theorem secondExtension_relative_finrank (c : SuzukiField n →+* k) :
    Module.finrank (FirstExtension k n) (SecondExtension k n) = q n :=
  additiveSplitting_finrank (FirstExtension k n) n (secondParameter k n) (firstConstants k n c)
    (fun z hz => first_central_character_nontrivial k n c z hz)

theorem secondExtension_finrank (c : SuzukiField n →+* k) :
    Module.finrank (LaurentSeries k) (SecondExtension k n) = q n ^ 2 := by
  rw [← Module.finrank_mul_finrank (LaurentSeries k) (FirstExtension k n) (SecondExtension k n),
    firstExtension_finrank, secondExtension_relative_finrank k n c, pow_two]

noncomputable def secondR : SecondExtension k n := algebraMap (FirstExtension k n) (SecondExtension k n) (firstR k n)

noncomputable def secondZ : SecondExtension k n := additiveSplittingRoot (FirstExtension k n) n (secondParameter k n)

noncomputable def secondS : SecondExtension k n := algebraMap (LaurentSeries k) (SecondExtension k n) (localS k)

theorem secondR_equation : secondR k n ^ q n + secondR k n = secondS k n := by
  rw [secondR, ← map_pow, ← map_add, firstR_equation]
  rfl

theorem secondZ_equation : secondZ k n ^ q n + secondZ k n = secondR k n ^ h n * secondS k n := by
  rw [secondZ, additiveSplittingRoot_equation]
  change algebraMap (FirstExtension k n) (SecondExtension k n)
    (firstR k n ^ h n * algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) = _
  rw [map_mul, map_pow]
  rfl

noncomputable def secondTowerPoint : TowerPoint n (SecondExtension k n) (secondS k n) :=
  ⟨secondR k n, secondZ k n, secondR_equation k n, secondZ_equation k n⟩

theorem secondZ_adjoin (c : SuzukiField n →+* k) :
    IntermediateField.adjoin (FirstExtension k n) {secondZ k n} = ⊤ :=
  additiveSplittingRoot_adjoin (FirstExtension k n) n (secondParameter k n) (firstConstants k n c)

theorem geometric_secondExtension_finrank :
    Module.finrank GeometricLocalField (SecondExtension GeometricConstants n) = q n ^ 2 :=
  secondExtension_finrank GeometricConstants n (geometricFiniteEmbedding n)

end Suzuki
