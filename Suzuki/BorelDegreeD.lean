/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.MatrixRepresentation
public import Suzuki.CentreEigenspaces

@[expose] public section

/-! **A degree-`D` Borel module with nontrivial centre is irreducible.**

Let `V` be an `E[B]`-module of dimension `D = h(q-1)` on which the centre `Z` of
the wild part acts nontrivially, `E` algebraically closed of characteristic
zero.  Then `V` is irreducible.

The proof combines `Suzuki.MatrixRepresentation` and `Suzuki.CentreEigenspaces`.
Decompose `V = ⊕_c V_c` under `Z` (`CentreEigenspaces`). The wild part `P`
preserves each `V_c` and the tame torus permutes the `V_c` with `c ≠ 0`
transitively, so those all have the same dimension `m`; and `V_1` is a
`P`-module with the trace central character, so `m ≥ h` by
`h_le_finrank_of_traceCentralChar`. Since `dim V_0 + (q-1) m = D = (q-1) h`,
this forces `V_0 = 0` and `m = h`. Finally a nonzero submodule meets some `V_c`,
hence `V_1`, hence contains it (again by the lower bound), hence contains every
`V_c`, hence is `V`.
-/

namespace Suzuki

open Representation Module Finset

variable {n : ℕ} {E : Type} [Field E] [CharZero E]
variable {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- Restriction of a representation to an invariant submodule. -/
def restrictRep {G : Type} [Group G] (σ : Representation E G V) (U : Submodule E V)
    (hU : ∀ (g : G) (v : V), v ∈ U → σ g v ∈ U) : Representation E G U where
  toFun g := LinearMap.restrict (σ g) (hU g)
  map_one' := by ext v; simp
  map_mul' g g' := by ext v; simp

omit [CharZero E] [FiniteDimensional E V] in
@[simp] theorem restrictRep_apply {G : Type} [Group G] (σ : Representation E G V)
    (U : Submodule E V) (hU) (g : G) (v : U) :
    ((restrictRep σ U hU g v : V)) = σ g (v : V) := rfl

variable (σ : Representation E (BorelGroup n) V)

omit [CharZero E] [FiniteDimensional E V] in
theorem centreOp_eq (b : SuzukiField n) :
    centreOp σ b = σ (borelCentre n (Multiplicative.ofAdd b)) := rfl

omit [CharZero E] [FiniteDimensional E V] in
/-- The wild part preserves each eigenspace of the centre. -/
theorem centreEigen_inl_mem (c : SuzukiField n) (x : TwoGroup n (SuzukiField n))
    {v : V} (hv : v ∈ centreEigen σ c) :
    σ (SemidirectProduct.inl x) v ∈ centreEigen σ c := by
  intro b
  have hcomm : borelCentre n (Multiplicative.ofAdd b) * SemidirectProduct.inl x
      = SemidirectProduct.inl x * borelCentre n (Multiplicative.ofAdd b) := by
    show SemidirectProduct.inl (TwoGroup.central b) * SemidirectProduct.inl x
      = SemidirectProduct.inl x * SemidirectProduct.inl (TwoGroup.central b)
    rw [← map_mul, ← map_mul, TwoGroup.central_commutes]
  have : centreOp σ b (σ (SemidirectProduct.inl x) v)
      = σ (SemidirectProduct.inl x) (centreOp σ b v) := by
    rw [centreOp_eq, ← Module.End.mul_apply, ← map_mul, hcomm, map_mul,
      Module.End.mul_apply]
  rw [this, hv b, map_smul]

/-- The label by which conjugation by `g` scales the centre. -/
noncomputable def borelShift (g : BorelGroup n) : SuzukiField n :=
  ((g.right⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) ^ (h n + 1)

theorem borelShift_ne_zero (g : BorelGroup n) : borelShift g ≠ 0 :=
  pow_ne_zero _ (Units.ne_zero _)

omit [CharZero E] [FiniteDimensional E V] in
/-- The group moves the `λ_c`-eigenspace to the `λ_(c·shift g)`-eigenspace. -/
theorem centreEigen_map_mem (c : SuzukiField n) (g : BorelGroup n)
    {v : V} (hv : v ∈ centreEigen σ c) :
    σ g v ∈ centreEigen σ (c * borelShift g) := by
  intro b
  have hconj : g⁻¹ * borelCentre n (Multiplicative.ofAdd b) * g
      = borelCentre n (Multiplicative.ofAdd (borelShift g * b)) := by
    have := borelCentre_conj (g⁻¹) (Multiplicative.ofAdd b)
    rw [inv_inv] at this
    rw [this]
    rfl
  have hmove : borelCentre n (Multiplicative.ofAdd b) * g
      = g * borelCentre n (Multiplicative.ofAdd (borelShift g * b)) := by
    rw [← hconj]
    group
  have : centreOp σ b (σ g v) = σ g (centreOp σ (borelShift g * b) v) := by
    rw [centreOp_eq, ← Module.End.mul_apply, ← map_mul, hmove, map_mul,
      Module.End.mul_apply]
    rfl
  rw [this, hv (borelShift g * b), map_smul]
  congr 2
  ring

theorem borelShift_mul_inv (g : BorelGroup n) : borelShift g * borelShift g⁻¹ = 1 := by
  unfold borelShift
  rw [← mul_pow]
  have : ((g⁻¹).right⁻¹ : (SuzukiField n)ˣ) = g.right := by
    rw [SemidirectProduct.inv_right, inv_inv]
  rw [this]
  have : ((g.right⁻¹ : (SuzukiField n)ˣ) : SuzukiField n) * ((g.right : (SuzukiField n)ˣ) : SuzukiField n) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [this, one_pow]

theorem exists_borelShift (hn : 1 ≤ n) {s : SuzukiField n} (hs : s ≠ 0) :
    ∃ g : BorelGroup n, borelShift g = s := by
  obtain ⟨u, hu0, hu⟩ := exists_tame_pow (n := n) hn s hs
  refine ⟨SemidirectProduct.inr (Units.mk0 u hu0)⁻¹, ?_⟩
  unfold borelShift
  have hr : ((SemidirectProduct.inr (Units.mk0 u hu0)⁻¹ : BorelGroup n).right)⁻¹
      = Units.mk0 u hu0 := by
    simp
  rw [hr]
  simpa using hu

omit [CharZero E] [FiniteDimensional E V] in
theorem sigma_injective (g : BorelGroup n) : Function.Injective (σ g) := by
  intro u v huv
  have h1 : σ g⁻¹ (σ g u) = σ g⁻¹ (σ g v) := by rw [huv]
  rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply, Module.End.one_apply] at h1

omit [CharZero E] in
theorem finrank_centreEigen_le (c : SuzukiField n) (g : BorelGroup n) :
    Module.finrank E (centreEigen σ c) ≤ Module.finrank E (centreEigen σ (c * borelShift g)) := by
  have hmap : (centreEigen σ c).map (σ g) ≤ centreEigen σ (c * borelShift g) := by
    rintro _ ⟨v, hv, rfl⟩
    exact centreEigen_map_mem σ c g hv
  have heq : Module.finrank E (centreEigen σ c)
      = Module.finrank E ((centreEigen σ c).map (σ g)) :=
    (Submodule.equivMapOfInjective (σ g) (sigma_injective σ g) _).finrank_eq
  rw [heq]
  exact Submodule.finrank_mono hmap

omit [CharZero E] in
theorem finrank_centreEigen_eq (c : SuzukiField n) (g : BorelGroup n) :
    Module.finrank E (centreEigen σ c) = Module.finrank E (centreEigen σ (c * borelShift g)) := by
  refine le_antisymm (finrank_centreEigen_le σ c g) ?_
  have h1 := finrank_centreEigen_le σ (c * borelShift g) g⁻¹
  rwa [mul_assoc, borelShift_mul_inv, mul_one] at h1

omit [CharZero E] in
/-- Every eigenspace for a nonzero label has the same dimension. -/
theorem finrank_centreEigen_const (hn : 1 ≤ n) {c c' : SuzukiField n}
    (hc : c ≠ 0) (hc' : c' ≠ 0) :
    Module.finrank E (centreEigen σ c) = Module.finrank E (centreEigen σ c') := by
  obtain ⟨g, hg⟩ := exists_borelShift (n := n) hn (s := c' * c⁻¹)
    (mul_ne_zero hc' (inv_ne_zero hc))
  have := finrank_centreEigen_eq σ c g
  rw [hg] at this
  rwa [show c * (c' * c⁻¹) = c' by field_simp] at this

/-- The lower bound `h ≤ dim` for an invariant subspace inside the
`λ_1`-eigenspace. -/
theorem h_le_finrank_sub (U : Submodule E V)
    (hU : ∀ (x : TwoGroup n (SuzukiField n)) (v : V), v ∈ U → σ (SemidirectProduct.inl x) v ∈ U)
    (hchar : ∀ (b : SuzukiField n) (v : V), v ∈ U → centreOp σ b v = traceSign n E b • v)
    (hne : Module.finrank E U ≠ 0) : h n ≤ Module.finrank E U := by
  refine h_le_finrank_of_traceCentralChar
    (restrictRep (σ.comp SemidirectProduct.inl) U (fun x v hv => hU x v hv)) ?_ hne
  intro b w
  apply Subtype.ext
  show σ (SemidirectProduct.inl (TwoGroup.central b)) (w : V) = (traceSign n E b • w : U)
  have : σ (SemidirectProduct.inl (TwoGroup.central b)) (w : V) = centreOp σ b (w : V) := rfl
  rw [this, hchar b w w.2]
  rfl

omit [CharZero E] [FiniteDimensional E V] in
theorem centreProj_mem_of_mem (U : Submodule E V)
    (hU : ∀ (g : BorelGroup n) (v : V), v ∈ U → σ g v ∈ U) (c : SuzukiField n) {v : V}
    (hv : v ∈ U) : centreProj σ c v ∈ U := by
  classical
  unfold centreProj
  simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_)
  intro b _
  exact Submodule.smul_mem _ _ (hU _ v hv)

omit [FiniteDimensional E V] in
theorem sum_centreProj_apply (v : V) : ∑ c : SuzukiField n, centreProj σ c v = v := by
  have h2 := congrArg (fun f : V →ₗ[E] V => f v) (sum_centreProj σ)
  simpa using h2

omit [CharZero E] [FiniteDimensional E V] in
theorem centreEigen_one_char (b : SuzukiField n) {v : V} (hv : v ∈ centreEigen σ 1) :
    centreOp σ b v = traceSign n E b • v := by
  have := hv b
  rwa [one_mul] at this

/-- **The dimension bookkeeping.**  For a degree-`D` module with nontrivial
centre, the invariants of the centre vanish and every nonzero eigenspace has
dimension exactly `h`. -/
theorem finrank_centreEigen (hn : 1 ≤ n) (hd : Module.finrank E V = D n)
    (hZ : ∃ b : SuzukiField n, centreOp σ b ≠ 1) :
    Module.finrank E (centreEigen σ 0) = 0 ∧ Module.finrank E (centreEigen σ 1) = h n := by
  classical
  set m := Module.finrank E (centreEigen σ 1) with hm
  set f0 := Module.finrank E (centreEigen σ 0) with hf0
  have hqpos : 0 < q n - 1 := by have := q_ge_eight hn; omega
  have hsplit : f0 + (q n - 1) * m = h n * (q n - 1) := by
    have hs := sum_finrank_centreEigen σ
    rw [Fintype.sum_eq_add_sum_compl (0 : SuzukiField n)] at hs
    have hconst : ∀ c ∈ ({0} : Finset (SuzukiField n))ᶜ,
        Module.finrank E (centreEigen σ c) = m := by
      intro c hc
      have hc0 : c ≠ 0 := by simpa using hc
      exact finrank_centreEigen_const σ hn hc0 one_ne_zero
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_compl,
      Finset.card_singleton, ← Nat.card_eq_fintype_card, field_card,
      smul_eq_mul, hd, D] at hs
    exact hs
  have hmne : m ≠ 0 := by
    intro hm0
    obtain ⟨b₀, hb₀⟩ := hZ
    apply hb₀
    ext v
    have hall : ∀ c : SuzukiField n, c ≠ 0 → centreProj σ c v = 0 := by
      intro c hc
      have hdim : Module.finrank E (centreEigen σ c) = 0 := by
        rw [finrank_centreEigen_const σ hn hc one_ne_zero, ← hm, hm0]
      have hbot : centreEigen σ c = ⊥ := Submodule.finrank_eq_zero.mp hdim
      have hmem : centreProj σ c v ∈ centreEigen σ c := (centreProj_isProj σ c).1 v
      rw [hbot] at hmem
      simpa using hmem
    have hv0 : v = centreProj σ 0 v := by
      have := sum_centreProj_apply σ v
      rw [Fintype.sum_eq_add_sum_compl (0 : SuzukiField n)] at this
      rw [Finset.sum_congr rfl (fun c hc => hall c (by simpa using hc)),
        Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hmem0 : centreProj σ 0 v ∈ centreEigen σ 0 := (centreProj_isProj σ 0).1 v
    have := hmem0 b₀
    rw [zero_mul, traceSign_zero, one_smul, ← hv0] at this
    simpa using this
  have hmh : h n ≤ m := by
    refine h_le_finrank_sub σ (centreEigen σ 1) (fun x v hv => centreEigen_inl_mem σ 1 x hv)
      (fun b v hv => centreEigen_one_char σ b hv) hmne
  have hle : (q n - 1) * h n ≤ (q n - 1) * m := Nat.mul_le_mul_left _ hmh
  have hcomm : h n * (q n - 1) = (q n - 1) * h n := Nat.mul_comm _ _
  have hf00 : f0 = 0 := by omega
  refine ⟨hf00, ?_⟩
  have : (q n - 1) * m = (q n - 1) * h n := by omega
  exact Nat.eq_of_mul_eq_mul_left hqpos this

/-- **The main theorem.**  A module of the Borel group of dimension `D` on which
the centre acts nontrivially has no proper nonzero invariant subspace. -/
theorem eq_bot_or_eq_top_of_finrank_eq_D (hn : 1 ≤ n) (hd : Module.finrank E V = D n)
    (hZ : ∃ b : SuzukiField n, centreOp σ b ≠ 1)
    (U : Submodule E V) (hU : ∀ (g : BorelGroup n) (v : V), v ∈ U → σ g v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  classical
  obtain ⟨hf0, hm⟩ := finrank_centreEigen σ hn hd hZ
  have hV0 : centreEigen σ 0 = ⊥ := Submodule.finrank_eq_zero.mp hf0
  by_cases hUbot : U = ⊥
  · exact Or.inl hUbot
  refine Or.inr ?_
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
  obtain ⟨c, hc⟩ : ∃ c : SuzukiField n, centreProj σ c u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hu0 ?_
    rw [← sum_centreProj_apply σ u, Finset.sum_congr rfl (fun c _ => hcon c),
      Finset.sum_const_zero]
  have hc0 : c ≠ 0 := by
    intro hzero
    subst hzero
    have hmem := (centreProj_isProj σ 0).1 u
    rw [hV0] at hmem
    exact hc (by simpa using hmem)
  -- the intersections with the eigenspaces
  set W : SuzukiField n → Submodule E V := fun c => U ⊓ centreEigen σ c with hW
  have hWmap : ∀ (c' : SuzukiField n) (g : BorelGroup n),
      (W c').map (σ g) ≤ W (c' * borelShift g) := by
    rintro c' g _ ⟨v, hv, rfl⟩
    exact ⟨hU g v hv.1, centreEigen_map_mem σ c' g hv.2⟩
  have hWne : W c ≠ ⊥ := by
    intro hbot
    refine hc ?_
    have : centreProj σ c u ∈ W c := ⟨centreProj_mem_of_mem σ U hU c huU,
      (centreProj_isProj σ c).1 u⟩
    rw [hbot] at this
    simpa using this
  -- transport to the eigenvalue `1`
  have hW1 : W 1 ≠ ⊥ := by
    obtain ⟨g, hg⟩ := exists_borelShift (n := n) hn (s := c⁻¹) (inv_ne_zero hc0)
    intro hbot
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    have hmap : σ g w ∈ W (c * borelShift g) :=
      hWmap c g ⟨w, hwW, rfl⟩
    rw [hg, mul_inv_cancel₀ hc0, hbot] at hmap
    exact hw0 (sigma_injective σ g (by simpa using hmap))
  have hW1le : W 1 ≤ centreEigen σ 1 := inf_le_right
  have hW1dim : h n ≤ Module.finrank E (W 1) := by
    refine h_le_finrank_sub σ (W 1) (fun x v hv => ⟨hU _ v hv.1, centreEigen_inl_mem σ 1 x hv.2⟩)
      (fun b v hv => centreEigen_one_char σ b hv.2) ?_
    intro hzero
    exact hW1 (Submodule.finrank_eq_zero.mp hzero)
  have hW1eq : W 1 = centreEigen σ 1 :=
    Submodule.eq_of_le_of_finrank_le hW1le (by rw [hm]; exact hW1dim)
  have hV1le : centreEigen σ 1 ≤ U := by
    rw [← hW1eq]
    exact inf_le_left
  -- every eigenspace lies in `U`
  have hVcle : ∀ c' : SuzukiField n, c' ≠ 0 → centreEigen σ c' ≤ U := by
    intro c' hc'
    obtain ⟨g, hg⟩ := exists_borelShift (n := n) hn (s := c') hc'
    have hmap : (centreEigen σ 1).map (σ g) ≤ centreEigen σ c' := by
      rintro _ ⟨v, hv, rfl⟩
      have := centreEigen_map_mem σ 1 g hv
      rwa [one_mul, hg] at this
    have hdim : Module.finrank E ((centreEigen σ 1).map (σ g))
        = Module.finrank E (centreEigen σ c') := by
      rw [← (Submodule.equivMapOfInjective (σ g) (sigma_injective σ g) _).finrank_eq]
      exact finrank_centreEigen_const σ hn one_ne_zero hc'
    have heq : (centreEigen σ 1).map (σ g) = centreEigen σ c' :=
      Submodule.eq_of_le_of_finrank_le hmap (le_of_eq hdim.symm)
    rw [← heq]
    rintro _ ⟨v, hv, rfl⟩
    exact hU g v (hV1le hv)
  -- conclude
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  have hdecomp := sum_centreProj_apply σ v
  rw [Fintype.sum_eq_add_sum_compl (0 : SuzukiField n)] at hdecomp
  have hzero : centreProj σ 0 v = 0 := by
    have hmem := (centreProj_isProj σ 0).1 v
    rw [hV0] at hmem
    simpa using hmem
  rw [hzero, zero_add] at hdecomp
  rw [← hdecomp]
  refine Submodule.sum_mem _ fun c' hc' => ?_
  have hc'0 : c' ≠ 0 := by simpa using hc'
  exact hVcle c' hc'0 ((centreProj_isProj σ c').1 v)

/-- **Irreducibility from the centre, for representations.**  A `B`-module of
dimension `D` whose centre acts nontrivially is irreducible.  This is the
converse of `centreActsNontrivially_of_dim`, so for rank-`D` modules of the
Borel group "irreducible" and "the centre acts nontrivially" are equivalent, and
the latter is the weaker thing to assume. -/
theorem isIrreducible_of_centreActsNontrivially (hn : 1 ≤ n) [Nontrivial V]
    (hd : Module.finrank E V = D n) (hZ : CentreActsNontrivially σ) : σ.IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation σ) :=
    ⟨⟨⊥, ⊤, fun hc => absurd (congrArg Subrepresentation.toSubmodule hc) bot_ne_top⟩⟩
  obtain ⟨b, hb⟩ := hZ
  refine ⟨fun W => ?_⟩
  rcases eq_bot_or_eq_top_of_finrank_eq_D σ hn hd ⟨Multiplicative.toAdd b, by simpa [centreOp] using hb⟩
      W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) with hbot | htop
  · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
  · exact Or.inr (Subrepresentation.toSubmodule_injective htop)

/-- **Row 17's irreducibility, from the centre.**  A rank-`D` monodromy
representation of the Borel group whose centre acts nontrivially is
automatically irreducible. -/
theorem isIrreducibleMatrixRep_of_centreActsNontrivially (hn : 1 ≤ n)
    (ρ : MonodromyRep (BorelGroup n) E (D n)) (hZ : CentreActsNontrivially ρ.toRep) :
    IsIrreducibleMatrixRep ρ := by
  intro W hW
  obtain ⟨b, hb⟩ := hZ
  refine eq_bot_or_eq_top_of_finrank_eq_D ρ.toRep hn (finrank_stdModule _)
    ⟨Multiplicative.toAdd b, ?_⟩ W ?_
  · simpa [centreOp] using hb
  · intro g v hv
    have := hW g v hv
    rwa [← Matrix.toLin'_apply, ← MonodromyRep.toRep_eq] at this

end Suzuki
