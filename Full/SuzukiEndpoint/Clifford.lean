/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiSummandDimension

/-! # Fixed vectors modulo a kernel

The outer-space input of `Suzuki.CoverInclusion.fixed_by_dimension` asks for a
`2D`-dimensional subspace of the ambient compact cohomology that is fixed
pointwise by the geometric automorphisms. This file replaces it by the weaker
input "fixed modulo a kernel": stable subspaces `K ≤ V` of the ambient space
with `dim V - dim K ≥ 2D` on whose quotient the automorphisms act trivially.

The extra ingredient is Clifford's observation that the restriction of an
irreducible finite-dimensional representation to a normal subgroup is
semisimple. It is proved here in complement form (`exists_stable_complement`)
by the usual argument: the translates of one minimal stable subspace span. -/
noncomputable section
namespace Suzuki.SuzukiEndpoint
open Module
set_option autoImplicit false

section Clifford

variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]
  (ρ : Representation E G V) (N : Subgroup G)

/-- A subspace stable under every element of `N`. -/
def NStable (S : Submodule E V) : Prop := ∀ g : N, ∀ v ∈ S, ρ g.val v ∈ S

variable {ρ N}

theorem rho_mul_apply (a b : G) (v : V) : ρ (a * b) v = ρ a (ρ b v) := by
  rw [map_mul, Module.End.mul_apply]

theorem rho_inv_apply_apply (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← rho_mul_apply, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rho_apply_inv_apply (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← rho_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]

theorem map_map_inv (g : G) (S : Submodule E V) : (S.map (ρ g)).map (ρ g⁻¹) = S := by
  ext v
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rwa [rho_inv_apply_apply]
  · intro hv
    exact ⟨ρ g v, ⟨v, hv, rfl⟩, rho_inv_apply_apply g v⟩

theorem map_map_inv' (g : G) (S : Submodule E V) : (S.map (ρ g⁻¹)).map (ρ g) = S := by
  have h := map_map_inv (ρ := ρ) g⁻¹ S
  rwa [inv_inv] at h

theorem NStable.map [N.Normal] {S : Submodule E V} (hS : NStable ρ N S) (g : G) :
    NStable ρ N (S.map (ρ g)) := by
  intro n v hv
  obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hv
  have hmem : g⁻¹ * n.val * g ∈ N := by
    have := Subgroup.Normal.conj_mem (inferInstance : N.Normal) n.val n.2 g⁻¹
    simpa only [inv_inv] using this
  have key : ρ n.val (ρ g s) = ρ g (ρ (g⁻¹ * n.val * g) s) := by
    rw [← rho_mul_apply, ← rho_mul_apply]
    congr 2
    group
  rw [key]
  exact Submodule.mem_map_of_mem (hS ⟨_, hmem⟩ s hs)

theorem NStable.sup {S T : Submodule E V} (hS : NStable ρ N S) (hT : NStable ρ N T) :
    NStable ρ N (S ⊔ T) := by
  intro n v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (hS n s hs) (hT n t ht)

theorem NStable.inf {S T : Submodule E V} (hS : NStable ρ N S) (hT : NStable ρ N T) :
    NStable ρ N (S ⊓ T) :=
  fun n v hv => ⟨hS n v hv.1, hT n v hv.2⟩

variable (ρ N) in
/-- A minimal nonzero `N`-stable subspace. -/
def NMinimal (W : Submodule E V) : Prop :=
  W ≠ ⊥ ∧ NStable ρ N W ∧ ∀ S : Submodule E V, NStable ρ N S → S ≤ W → S = ⊥ ∨ S = W

theorem NMinimal.map [N.Normal] {W : Submodule E V} (hW : NMinimal ρ N W) (g : G) :
    NMinimal ρ N (W.map (ρ g)) := by
  obtain ⟨hne, hst, hmin⟩ := hW
  refine ⟨?_, hst.map g, ?_⟩
  · intro h
    apply hne
    rw [← map_map_inv (ρ := ρ) g W, h, Submodule.map_bot]
  · intro S hS hle
    have hle' : S.map (ρ g⁻¹) ≤ W := by
      rw [← map_map_inv (ρ := ρ) g W]
      exact Submodule.map_mono hle
    rcases hmin _ (hS.map g⁻¹) hle' with h | h
    · left
      rw [← map_map_inv' (ρ := ρ) g S, h, Submodule.map_bot]
    · right
      rw [← map_map_inv' (ρ := ρ) g S, h]

variable [FiniteDimensional E V]

/-- Clifford, complement form: for an irreducible finite-dimensional
representation and a normal subgroup, every subspace stable under the normal
subgroup has a stable complement. -/
theorem exists_stable_complement [ρ.IsIrreducible] [N.Normal] (Y : Submodule E V)
    (hY : NStable ρ N Y) : ∃ Z : Submodule E V, NStable ρ N Z ∧ IsCompl Y Z := by
  classical
  -- The ambient space is nonzero.
  have htop : (⊤ : Submodule E V) ≠ ⊥ := by
    intro h
    have hb : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
    apply hb
    exact Subrepresentation.ext h.symm
  -- A minimal nonzero stable subspace.
  obtain ⟨W, ⟨hWne, hWst⟩, hWmin⟩ := (wellFounded_lt (α := Submodule E V)).has_min
    {S | S ≠ ⊥ ∧ NStable ρ N S} ⟨⊤, htop, fun _ _ _ => Submodule.mem_top⟩
  have hW : NMinimal ρ N W := by
    refine ⟨hWne, hWst, fun S hS hle => ?_⟩
    by_cases hb : S = ⊥
    · exact Or.inl hb
    · right
      by_contra hne
      exact hWmin S ⟨hb, hS⟩ (lt_of_le_of_ne hle hne)
  -- Its translates span.
  let T : Submodule E V := ⨆ g : G, W.map (ρ g)
  have hT : T = ⊤ := by
    have stable : ∀ (h : G) ⦃v : V⦄, v ∈ T → ρ h v ∈ T := by
      intro h v hv
      have hle : T.map (ρ h) ≤ T := by
        rw [Submodule.map_iSup]
        refine iSup_le fun g => ?_
        rw [← Submodule.map_comp]
        have : (ρ h).comp (ρ g) = ρ (h * g) := by
          ext w
          exact (rho_mul_apply h g w).symm
        rw [this]
        exact le_iSup (fun g => W.map (ρ g)) (h * g)
      exact hle (Submodule.mem_map_of_mem hv)
    rcases eq_bot_or_eq_top (⟨T, stable⟩ : Subrepresentation ρ) with h | h
    · exfalso
      have hTb : T = ⊥ := congrArg Subrepresentation.toSubmodule h
      apply hWne
      have h1 : W.map (ρ 1) ≤ T := le_iSup (fun g => W.map (ρ g)) 1
      rw [map_one, Module.End.one_eq_id, Submodule.map_id, hTb] at h1
      exact le_bot_iff.mp h1
    · exact congrArg Subrepresentation.toSubmodule h
  -- A maximal stable subspace disjoint from `Y`.
  obtain ⟨Z, ⟨hZst, hZd⟩, hZmax⟩ := (wellFounded_gt (α := Submodule E V)).has_min
    {Z | NStable ρ N Z ∧ Disjoint Y Z}
    ⟨⊥, fun _ _ hv => by rw [(Submodule.mem_bot E).mp hv, map_zero]; exact Submodule.zero_mem _,
      disjoint_bot_right⟩
  refine ⟨Z, hZst, ⟨hZd, codisjoint_iff.mpr ?_⟩⟩
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g : G, ¬ W.map (ρ g) ≤ Y ⊔ Z := by
    by_contra hall
    push Not at hall
    apply hne
    apply top_le_iff.mp
    rw [← hT]
    exact iSup_le hall
  have hWg := hW.map g
  have hdis : Disjoint (Y ⊔ Z) (W.map (ρ g)) := by
    rcases hWg.2.2 _ (hWg.2.1.inf (hY.sup hZst)) inf_le_left with h | h
    · rw [disjoint_iff, inf_comm, h]
    · exact absurd (h ▸ inf_le_right) hg
  apply hZmax (Z ⊔ W.map (ρ g)) ⟨hZst.sup hWg.2.1, hZd.disjoint_sup_right_of_disjoint_sup_left hdis⟩
  refine lt_of_le_of_ne le_sup_left fun h => hWg.1 ?_
  have hle : W.map (ρ g) ≤ Z := h ▸ le_sup_right
  exact (hdis.mono_left le_sup_right).eq_bot_of_ge hle

/-- A nonzero trivial subquotient for a normal subgroup forces the normal
subgroup to act trivially on an irreducible representation. -/
theorem fixed_of_trivial_subquotient [ρ.IsIrreducible] [N.Normal] (X Y : Submodule E V)
    (hY : NStable ρ N Y) (triv : ∀ g : N, ∀ x ∈ X, ρ g.val x - x ∈ Y)
    (x₀ : V) (hx₀ : x₀ ∈ X) (hx₀Y : x₀ ∉ Y) :
    ∀ (g : N) (v : V), ρ g.val v = v := by
  obtain ⟨Z, hZ, hc⟩ := exists_stable_complement Y hY
  have hmem : x₀ ∈ Y ⊔ Z := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [add_zero] at hyz
    exact hx₀Y (hyz ▸ hy)
  have fixed : ∀ g : N, ρ g.val z = z := by
    intro g
    have h1 : ρ g.val z - z ∈ Y := by
      have e : ρ g.val z - z = (ρ g.val x₀ - x₀) - (ρ g.val y - y) := by
        rw [← hyz, map_add]
        abel
      rw [e]
      exact Y.sub_mem (triv g x₀ hx₀) (Y.sub_mem (hY g y hy) hy)
    have h2 : ρ g.val z - z ∈ Z := Z.sub_mem (hZ g z hz) hz
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hc.disjoint) _ h1 h2)
  let S : Subrepresentation ρ :=
    ⟨Representation.invariants (ρ.comp N.subtype),
      fun g _ hx => Representation.le_comap_invariants ρ N g hx⟩
  have hzS : z ∈ S := fun g => fixed g
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left (fun h =>
    hz0 ((Submodule.mem_bot E).mp (show z ∈ (⊥ : Subrepresentation ρ) from h ▸ hzS)))
  intro g v
  have hv : v ∈ S := hS ▸ (show v ∈ (⊤ : Subrepresentation ρ) from trivial)
  exact hv g

end Clifford

section Consumer

variable {E G V H : Type*} [Field E] [Group G]
  [AddCommGroup V] [Module E V] [AddCommGroup H] [Module E H]

/-- The dimension count with a kernel: if `K ≤ W` are stable under the
normal subgroup, the normal subgroup acts trivially on `W ⧸ K`, and
`dim W - dim K` exceeds the codimension of an equivariant embedding of an
irreducible representation, then the normal subgroup acts trivially. -/
theorem fixed_of_codimension_modKernel [FiniteDimensional E H]
    (ρ : Representation E G V) [ρ.IsIrreducible] (N : Subgroup G) [N.Normal]
    (T : N → Module.End E H) (i : V →ₗ[E] H) (hi : Function.Injective i)
    (Wsp Ksp : Submodule E H) (hKW : Ksp ≤ Wsp)
    (equivariant : ∀ g : N, ∀ x, i (ρ g.val x) = T g (i x))
    (stable : ∀ g : N, ∀ y ∈ Wsp, T g y - y ∈ Ksp)
    (large : Module.finrank E H + Module.finrank E Ksp <
      Module.finrank E V + Module.finrank E Wsp) :
    ∀ (g : N) (x : V), ρ g.val x = x := by
  letI : FiniteDimensional E V := FiniteDimensional.of_injective i hi
  let X := Wsp.comap i
  let Y := Ksp.comap i
  have hY : NStable ρ N Y := by
    intro g x hx
    change i (ρ g.val x) ∈ Ksp
    rw [equivariant]
    have h := stable g (i x) (hKW hx)
    have e : T g (i x) = (T g (i x) - i x) + i x := by abel
    rw [e]
    exact Ksp.add_mem h hx
  have triv : ∀ g : N, ∀ x ∈ X, ρ g.val x - x ∈ Y := by
    intro g x hx
    change i (ρ g.val x - x) ∈ Ksp
    rw [map_sub, equivariant]
    exact stable g (i x) hx
  obtain ⟨x₀, hx₀, hx₀Y⟩ : ∃ x₀ ∈ X, x₀ ∉ Y := by
    by_contra hall
    push Not at hall
    have hle : LinearMap.range i ⊓ Wsp ≤ Ksp := by
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      exact hall x hx
    have d := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range i) Wsp
    rw [LinearMap.finrank_range_of_inj hi] at d
    have b1 := Submodule.finrank_mono hle
    have b2 := Submodule.finrank_le (LinearMap.range i ⊔ Wsp)
    omega
  exact fixed_of_trivial_subquotient X Y hY triv x₀ hx₀ hx₀Y

/-- The Suzuki ranks: the kernel-modified outer space detects the
representation as soon as `dim W - dim K ≥ 2D`. -/
theorem fixed_of_restricted_embeddings_modKernel {ι : Type*} (n : ℕ) (hn : 1 ≤ n)
    (ρ : Representation E G V) [ρ.IsIrreducible] (N : Subgroup G) [N.Normal]
    (index : N → ι) (S : ι → Module.End E V) (T : ι → Module.End E H)
    (pointAction : ∀ g : N, ρ g.val = S (index g))
    (embeds : ∃ i : V →ₗ[E] H, Function.Injective i ∧ ∀ a x, i (S a x) = T a (i x))
    (outer : ∃ Wsp Ksp : Submodule E H, Ksp ≤ Wsp ∧
      2 * D n + Module.finrank E Ksp ≤ Module.finrank E Wsp ∧
      ∀ g : N, ∀ y ∈ Wsp, T (index g) y - y ∈ Ksp)
    (fourierRank : Module.finrank E V = D n)
    (ambient : FiniteDimensional E H ∧ Module.finrank E H = 2 * D n + (e n - 1)) :
    ∀ (g : N) (x : V), ρ g.val x = x := by
  letI : FiniteDimensional E H := ambient.1
  obtain ⟨i, hi, he⟩ := embeds
  obtain ⟨Wsp, Ksp, hKW, hdim, hfix⟩ := outer
  apply fixed_of_codimension_modKernel ρ N (T ∘ index) i hi Wsp Ksp hKW
    (fun g x => by rw [pointAction]; exact he _ x) hfix
  rw [fourierRank, ambient.2]
  have := outer_codimension_lt n hn
  omega

end Consumer

section Geometric

open CategoryTheory AlgebraicGeometry Ladic Polynomial

variable {k : Type} [Field k] [CharP k 2] {Y : Scheme}
  (f : W₂ k[X][X]) (ℓ : ℕ) [Fact ℓ.Prime] (b : Y ⟶ Spec (.of k[X]))
local notation "E" => (fourthCoefficientField ℓ : Type)

/-- `Suzuki.CoverInclusion.fixed_by_dimension` with the outer input
weakened to "fixed modulo a kernel". -/
theorem fixed_by_dimension_modKernel (n : ℕ) (hn : 1 ≤ n)
    {G : Type*} [Group G] (ρ : Representation E G (CoverInclusion.geomV f ℓ b)) [ρ.IsIrreducible]
    (N : Subgroup G) [N.Normal] {ι : Type*} (index : N → ι)
    (g : ι → (Y ⟶ Y)) (hg : ∀ s, g s ≫ b = b)
    {H : Type*} [AddCommGroup H] [Module E H] (T : ι → Module.End E H)
    (onPoint : ∀ a : N, ρ a.val = CoverInclusion.geometricEnd f ℓ b (g (index a)) (hg (index a)))
    (embed : CoverInclusion.Embeds f ℓ b g hg T)
    (rank : Module.finrank E (CoverInclusion.geomV f ℓ b) = D n)
    (ambient : FiniteDimensional E H ∧ Module.finrank E H = 2 * D n + (e n - 1))
    (geometric : ι → Prop) (lifts : ∀ a : N, geometric (index a))
    (outer : ∃ Wsp Ksp : Submodule E H, Ksp ≤ Wsp ∧
      2 * D n + Module.finrank E Ksp ≤ Module.finrank E Wsp ∧
      ∀ i, geometric i → ∀ y ∈ Wsp, T i y - y ∈ Ksp) :
    ∀ (a : N) (x : CoverInclusion.geomV f ℓ b), ρ a.val x = x := by
  obtain ⟨Wsp, Ksp, hKW, hdim, fixed⟩ := outer
  exact fixed_of_restricted_embeddings_modKernel n hn ρ N index
    (fun a => CoverInclusion.geometricEnd f ℓ b (g a) (hg a)) T onPoint embed
    ⟨Wsp, Ksp, hKW, hdim, fun a => fixed _ (lifts a)⟩ rank ambient

end Geometric

end Suzuki.SuzukiEndpoint
