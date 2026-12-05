/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Henselian.Core

/-!
# Algebra maps out of a finite étale algebra, modulo an ideal in the Jacobson radical

Uniqueness (`algHom_eq_of_quotient`) and existence given idempotent lifting
(`exists_algHom_lift`) of lifts of `C →ₐ[B] E ⧸ I E` to `C →ₐ[B] E`.
-/

open TensorProduct

namespace Katz.Henselian

variable {B C E : Type*} [CommRing B] [CommRing C] [CommRing E] [Algebra B C] [Algebra B E]

/-- The diagonal element of a formally unramified algebra of essentially finite type is
idempotent. -/
theorem diagonal_idempotent [Algebra.EssFiniteType B C] [Algebra.FormallyUnramified B C] :
    ∃ t : C ⊗[B] C, (∀ s, ((1 : C) ⊗ₜ[B] s - s ⊗ₜ[B] (1 : C)) * t = 0) ∧
      Algebra.TensorProduct.lmul' B t = 1 ∧ t * t = t := by
  obtain ⟨t, ht₁, ht₂⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := B)
    (S := C)).mp inferInstance
  refine ⟨t, ht₁, ht₂, ?_⟩
  have hmem : (1 : C ⊗[B] C) - t ∈ KaehlerDifferential.ideal B C := by
    simp only [KaehlerDifferential.ideal, RingHom.mem_ker, map_sub, map_one]
    rw [sub_eq_zero]; exact ht₂.symm
  rw [← KaehlerDifferential.span_range_eq_ideal] at hmem
  have key : ∀ x ∈ Ideal.span (Set.range fun s : C => (1 : C) ⊗ₜ[B] s - s ⊗ₜ[B] (1 : C)),
      x * t = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact ht₁ s
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc, hx, mul_zero]
  have := key _ hmem
  rw [sub_mul, one_mul, sub_eq_zero] at this
  exact this.symm

/-- Two `B`-algebra maps out of a formally unramified algebra of essentially finite type
into a finite `B`-algebra `E` that agree modulo `I E`, with `I ≤ jacobson ⊥`, are equal. -/
theorem algHom_eq_of_quotient [Algebra.EssFiniteType B C] [Algebra.FormallyUnramified B C]
    [Module.Finite B E] {I : Ideal B} (hI : I ≤ Ideal.jacobson ⊥) (f g : C →ₐ[B] E)
    (h : (Ideal.Quotient.mkₐ B (I.map (algebraMap B E))).comp f =
      (Ideal.Quotient.mkₐ B (I.map (algebraMap B E))).comp g) : f = g := by
  obtain ⟨t, ht₁, ht₂, -⟩ := diagonal_idempotent (B := B) (C := C)
  set J := I.map (algebraMap B E)
  let P := Algebra.TensorProduct.productMap f g
  set u := P t
  have hmk : ∀ x : C ⊗[B] C, Ideal.Quotient.mk J (P x) =
      Ideal.Quotient.mk J (f (Algebra.TensorProduct.lmul' B x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
    | tmul a b =>
      have hb := congrArg (fun φ : C →ₐ[B] E ⧸ J => φ b) h
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hb
      simp [P, Algebra.TensorProduct.productMap_apply_tmul, hb]
  have hu : IsUnit u := by
    apply isUnit_of_sub_one_mem_map (B := B) hI
    rw [← Ideal.Quotient.eq, hmk, ht₂, map_one]
  ext s
  have h0 := congrArg P (ht₁ s)
  rw [map_mul, map_zero, map_sub] at h0
  simp only [P, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one] at h0
  have := (hu.mul_left_eq_zero).mp h0
  exact (sub_eq_zero.mp this).symm

/-- The `E`-action on `E ⊗[B] C` is multiplication by `y ⊗ 1`. -/
theorem smul_eq_tmul_one_mul (y : E) (f : E ⊗[B] C) : y • f = (y ⊗ₜ[B] (1 : C)) * f := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => rw [smul_add, mul_add, hx, hz]
  | tmul a c => simp [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]

/-- **Lifting along `E → E ⧸ I E`.** Let `C` be finite étale and `E` finite over `B`, with
`I ≤ jacobson ⊥`. If idempotents of `E ⊗[B] C` lift modulo `I`, every `B`-algebra map
`C → E ⧸ I E` lifts to a `B`-algebra map `C → E`.

Proof: the diagonal idempotent of `C`, pushed along a linear lift of the given map, is an
idempotent modulo `I` of `F = E ⊗[B] C`; lift it to `ε`. Nakayama over `B` gives
`ε F = E • ε`, and projectivity of `F` over `E` with the unit criterion gives that
`y ↦ y • ε` is injective. The lift sends `c` to the unique `y` with `y • ε = ε (1 ⊗ c)`. -/
theorem exists_algHom_lift [Algebra.Etale B C] [Module.Finite B C] [Module.Finite B E]
    {I : Ideal B} (hI : I ≤ Ideal.jacobson ⊥) {J : Ideal E} (hJ : J = I.map (algebraMap B E))
    {IF : Ideal (E ⊗[B] C)} (hIF : IF = I.map (algebraMap B (E ⊗[B] C)))
    (lift : IdempotentsLift (E ⊗[B] C) IF) (φb : C →ₐ[B] E ⧸ J) :
    ∃ φ : C →ₐ[B] E, (Ideal.Quotient.mkₐ B J).comp φ = φb := by
  classical
  haveI : Module.FinitePresentation B C :=
    Module.FinitePresentation.of_finite_of_finitePresentation B C
  haveI : Module.Projective B C := Module.Flat.projective_of_finitePresentation
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := diagonal_idempotent (B := B) (C := C)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ B J).toLinearMap
    φb.toLinearMap (Ideal.Quotient.mkₐ_surjective B J)
  have hσc : ∀ c, Ideal.Quotient.mk J (σ c) = φb c := fun c => by
    simpa using LinearMap.congr_fun hσ c
  let e : E ⊗[B] C := TensorProduct.map σ LinearMap.id t
  let ρ : E ⊗[B] C →ₐ[B] (E ⧸ J) ⊗[B] C :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ B J) (AlgHom.id B C)
  let Φ : C ⊗[B] C →ₐ[B] (E ⧸ J) ⊗[B] C := Algebra.TensorProduct.map φb (AlgHom.id B C)
  have hρe : ∀ x : C ⊗[B] C, ρ (TensorProduct.map σ LinearMap.id x) = Φ x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul a b => simp [ρ, Φ, hσc]
  have hker : ∀ x, ρ x = 0 ↔ x ∈ IF := by
    intro x
    have hk := Algebra.TensorProduct.rTensor_ker (R := B) (C := C) (Ideal.Quotient.mkₐ B J)
      (Ideal.Quotient.mkₐ_surjective B J)
    have hkJ : RingHom.ker (Ideal.Quotient.mkₐ B J) = J := by
      ext y; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    have hmap : Ideal.map (Algebra.TensorProduct.includeLeft : E →ₐ[B] E ⊗[B] C)
        (I.map (algebraMap B E)) = I.map (algebraMap B (E ⊗[B] C)) := by
      change Ideal.map (Algebra.TensorProduct.includeLeft : E →ₐ[B] E ⊗[B] C).toRingHom _ = _
      rw [Ideal.map_map]
      congr 1
    rw [← RingHom.mem_ker, hk, hkJ, hJ, hmap, hIF]
  have he2 : e * e - e ∈ IF := by
    rw [← hker, map_sub, map_mul, hρe, ← map_mul, ht₃, sub_self]
  obtain ⟨ε, hε, hεe⟩ := lift e he2
  have hρε : ρ ε = Φ t := by
    have := (hker _).mpr hεe
    rw [map_sub, sub_eq_zero] at this
    rw [this]; exact hρe t
  let m : (E ⧸ J) ⊗[B] C →ₐ[B] E ⧸ J := Algebra.TensorProduct.productMap (AlgHom.id B _) φb
  let θ : E ⊗[B] C →ₐ[B] E ⧸ J := m.comp ρ
  have hmΦ : ∀ x : C ⊗[B] C, m (Φ x) = φb (Algebra.TensorProduct.lmul' B x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul a b => simp [m, Φ]
  have hθε : θ ε = 1 := by
    change m (ρ ε) = 1
    rw [hρε, hmΦ, ht₂, map_one]
  have hθtmul : ∀ (a : E) (c : C), θ (a ⊗ₜ c) = Ideal.Quotient.mk J a * φb c := by
    intro a c; simp [θ, m, ρ]
  have hθsmul : ∀ (y : E) (f : E ⊗[B] C), θ (y • f) = Ideal.Quotient.mk J y * θ f := by
    intro y f
    rw [smul_eq_tmul_one_mul, map_mul, hθtmul, map_one, mul_one]
  have hcong : ∀ c : C, ε * ((1 : E) ⊗ₜ c) - ε * (σ c ⊗ₜ (1 : C)) ∈ IF := by
    intro c
    rw [← hker, map_sub, map_mul, map_mul, hρε]
    have h1 : ρ ((1 : E) ⊗ₜ c) = Φ ((1 : C) ⊗ₜ c) := by simp [ρ, Φ]
    have h2 : ρ (σ c ⊗ₜ (1 : C)) = Φ (c ⊗ₜ (1 : C)) := by simp [ρ, Φ, hσc]
    rw [h1, h2, ← map_mul, ← map_mul, ← map_sub]
    rw [show t * ((1 : C) ⊗ₜ[B] c) - t * (c ⊗ₜ[B] (1 : C)) =
      ((1 : C) ⊗ₜ[B] c - c ⊗ₜ[B] (1 : C)) * t by ring, ht₁, map_zero]
  -- Nakayama over `B`: `ε F ≤ E • ε`.
  let Nε : Submodule B (E ⊗[B] C) := LinearMap.range (LinearMap.mulLeft B ε)
  let N : Submodule B (E ⊗[B] C) := LinearMap.range ((LinearMap.mulRight B ε).comp
    (Algebra.TensorProduct.includeLeft : E →ₐ[B] E ⊗[B] C).toLinearMap)
  have hfg : Nε.FG := by
    show (LinearMap.range (LinearMap.mulLeft B ε)).FG
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map _
  have hIFε : ∀ z ∈ IF, ε * z ∈ I • Nε := by
    intro z hz
    have hz' : z ∈ I • (⊤ : Submodule B (E ⊗[B] C)) := by
      rw [Ideal.smul_top_eq_map, ← hIF]; exact hz
    have := Submodule.mem_map_of_mem (f := LinearMap.mulLeft B ε) hz'
    rwa [Submodule.map_smul'', Submodule.map_top] at this
  have hle : Nε ≤ N ⊔ I • Nε := by
    rintro _ ⟨f, rfl⟩
    change ε * f ∈ _
    induction f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | tmul x c =>
      have a1 : (x ⊗ₜ[B] (1 : C)) * ((1 : E) ⊗ₜ c) = x ⊗ₜ c := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have a2 : (x ⊗ₜ[B] (1 : C)) * (σ c ⊗ₜ (1 : C)) = (x * σ c) ⊗ₜ (1 : C) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hsplit : ε * (x ⊗ₜ c) = (x * σ c) ⊗ₜ (1 : C) * ε +
          ε * ((x ⊗ₜ[B] (1 : C)) * (ε * ((1 : E) ⊗ₜ c) - ε * (σ c ⊗ₜ (1 : C)))) := by
        rw [← a1, ← a2]
        have hε' : ε * ε = ε := hε
        linear_combination (-((x ⊗ₜ[B] (1 : C)) * ((1 : E) ⊗ₜ c) -
          (x ⊗ₜ[B] (1 : C)) * (σ c ⊗ₜ (1 : C)))) * hε'
      rw [hsplit]
      apply Submodule.add_mem
      · exact Submodule.mem_sup_left ⟨x * σ c, by simp⟩
      · exact Submodule.mem_sup_right (hIFε _ (IF.mul_mem_left _ (hcong c)))
  have hNak : Nε ≤ N := Submodule.le_of_le_smul_of_le_jacobson_bot hfg hI hle
  have hsurj : ∀ f : E ⊗[B] C, ∃ y : E, y • ε = ε * f := by
    intro f
    obtain ⟨y, hy⟩ := hNak ⟨f, rfl⟩
    refine ⟨y, ?_⟩
    rw [smul_eq_tmul_one_mul]
    simpa using hy
  -- Injectivity of `y ↦ y • ε`, by projectivity over `E`.
  let q : E →ₗ[E] E ⊗[B] C := LinearMap.toSpanSingleton E _ ε
  let g : E ⊗[B] C →ₗ[E] E ⊗[B] C := LinearMap.mulLeft E ε
  have hg : ∀ f, g f ∈ LinearMap.range q := fun f => by
    obtain ⟨y, hy⟩ := hsurj f
    exact ⟨y, by simpa [q, g] using hy⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property q.rangeRestrict
    (g.codRestrict (LinearMap.range q) hg) (LinearMap.surjective_rangeRestrict q)
  have hh' : ∀ f, h f • ε = ε * f := fun f => by
    have := congrArg Subtype.val (LinearMap.congr_fun hh f)
    simpa [q, g] using this
  have hu1 : h ε • ε = ε := by rw [hh']; exact hε
  have hunit : IsUnit (h ε) := by
    apply isUnit_of_sub_one_mem_map (B := B) hI
    rw [← hJ, ← Ideal.Quotient.eq]
    have := congrArg θ hu1
    rw [hθsmul, hθε, mul_one] at this
    rw [this, map_one]
  have hinj : ∀ y : E, y • ε = 0 → y = 0 := by
    intro y hy
    have h0 : y * h ε = 0 := by
      have := h.map_smul y ε
      rw [hy, map_zero, smul_eq_mul] at this
      exact this.symm
    exact hunit.mul_left_eq_zero.mp h0
  have huniq : ∀ y y' : E, y • ε = y' • ε → y = y' := fun y y' hyy =>
    sub_eq_zero.mp (hinj _ (by rw [sub_smul, hyy, sub_self]))
  choose φf hφf using fun c : C => hsurj ((1 : E) ⊗ₜ[B] c)
  let φ : C →ₐ[B] E :=
    { toFun := φf
      map_one' := huniq _ _ (by
        rw [hφf, one_smul, ← Algebra.TensorProduct.one_def, mul_one])
      map_mul' := fun c c' => huniq _ _ (by
        rw [hφf, mul_smul, hφf, ← smul_mul_assoc, hφf, mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul])
      map_zero' := huniq _ _ (by rw [hφf, zero_smul, TensorProduct.tmul_zero, mul_zero])
      map_add' := fun c c' => huniq _ _ (by
        rw [hφf, add_smul, hφf, hφf, TensorProduct.tmul_add, mul_add])
      commutes' := fun b => huniq _ _ (by
        rw [hφf, algebraMap_smul, ← Algebra.TensorProduct.algebraMap_apply',
          Algebra.smul_def, mul_comm]) }
  refine ⟨φ, ?_⟩
  ext c
  have := congrArg θ (hφf c)
  rw [hθsmul, hθε, mul_one, map_mul, hθε, one_mul, hθtmul, map_one, one_mul] at this
  simpa [φ] using this

end Katz.Henselian
