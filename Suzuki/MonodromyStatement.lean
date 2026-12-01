/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.SuzukiMatrixGroup

@[expose] public noncomputable section

/-! **The statement of the Suzuki monodromy theorem.**

For every `n ≥ 1`, with `h = 2^n`, `q = 2h²`, `e = q+1-2h`, `D = h(q-1)`, Katz's
Airy sheaf `F_q` on `A^1/F_2` with traces

    T_m(a) = -β^(-m) Σ_(x ∈ F_(2^m)) ψ₂ Tr_(W₂)(Q_n(x^e) + [0, a x])

has geometric monodromy group `G_geom(F_q) = Sz(q)` in one of the two
irreducible representations of degree `D`.

This module fixes the shape of that conclusion: it says what it means for an
abstract group, such as `G_geom(F_q)`, to satisfy it. The sheaf, its
cohomology and the comparison with Gross's torsor are treated in the rest of
the library.

Source: Theorem 1 of the paper; [Alpöge-Katz-Navarro-O'Brien-Tiep,
Theorem 9.14].
-/

namespace Suzuki

open Matrix

/-- A matrix representation is irreducible when the only subspaces of the
standard module stable under every `ρ g` are `⊥` and `⊤`. -/
def IsIrreducibleMatrixRep {E G : Type*} [Field E] [Group G] {d : ℕ}
    (ρ : G →* GL (Fin d) E) : Prop :=
  ∀ W : Submodule E (Fin d → E),
    (∀ g : G, ∀ v ∈ W, (ρ g : Matrix (Fin d) (Fin d) E).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- `G` has a faithful irreducible representation of degree `D = h(q-1)`
over `E`. -/
def HasDegreeDRep (n : ℕ) (E : Type) [Field E] (G : Type) [Group G] : Prop :=
  ∃ ρ : G →* GL (Fin (D n)) E, Function.Injective ρ ∧ IsIrreducibleMatrixRep ρ

/-- **The Suzuki conclusion.** The group `G` is the Suzuki group `Sz(q)`
acting in a faithful irreducible representation of degree `D = h(q-1)` over
the coefficient field `E`. -/
def NMR1 (n : ℕ) (E : Type) [Field E] (G : Type) [Group G] : Prop :=
  Nonempty (G ≃* SuzukiSimpleGroup n) ∧ HasDegreeDRep n E G

theorem isIrreducibleMatrixRep_comp {E G G' : Type} [Field E] [Group G] [Group G']
    {d : ℕ} (φ : G ≃* G') (ρ : G' →* GL (Fin d) E) (hρ : IsIrreducibleMatrixRep ρ) :
    IsIrreducibleMatrixRep (ρ.comp φ.toMonoidHom) := by
  intro W hW
  refine hρ W ?_
  intro g v hv
  have := hW (φ.symm g) v hv
  simpa using this

/-- A degree-`D` faithful irreducible representation transports along an
isomorphism of groups. -/
theorem HasDegreeDRep.of_mulEquiv {n : ℕ} {E : Type} [Field E] {G G' : Type}
    [Group G] [Group G'] (φ : G ≃* G') (H : HasDegreeDRep n E G') :
    HasDegreeDRep n E G := by
  obtain ⟨ρ, hinj, hirr⟩ := H
  refine ⟨ρ.comp φ.toMonoidHom, ?_, isIrreducibleMatrixRep_comp φ ρ hirr⟩
  intro x y hxy
  exact φ.injective (hinj hxy)

/-- The Suzuki conclusion transports along an isomorphism of groups. -/
theorem NMR1.of_mulEquiv {n : ℕ} {E : Type} [Field E] {G G' : Type} [Group G] [Group G']
    (φ : G ≃* G') (H : NMR1 n E G') : NMR1 n E G :=
  ⟨⟨φ.trans H.1.some⟩, HasDegreeDRep.of_mulEquiv φ H.2⟩

end Suzuki
