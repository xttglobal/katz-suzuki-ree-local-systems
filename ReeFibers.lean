/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.Parameters
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! The value distribution of y ↦ y² + σy for a square root of cubic
Frobenius. Ordered collisions will be counted without enumerating the field. -/

namespace Ree.DefiningField
open Finset
variable {K : Type*} [Field K] [CharP K 3]
variable (σ : K →+* K)

def fiberMap (x : K) : K := x ^ 2 + σ x

section Tits
variable (hs : ∀ x, σ (σ x) = x ^ 3)

include hs in
omit [CharP K 3] in
private theorem fixed_iff (x : K) : σ x = x ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have he : x * (x-1) * (x+1) = 0 := by linear_combination -(hs x) + (congrArg σ hx) + hx
    simpa [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc] using he
  · rintro (rfl|rfl|rfl) <;> simp

/-- The inverse of d ↦ σd/d² on nonzero elements is v ↦ 1/(σv*v²). -/
def slope (d : K) := σ d / d ^ 2
def invSlope (v : K) := (σ v * v ^ 2)⁻¹

include hs in
omit [CharP K 3] in
theorem invSlope_slope {d : K} (hd : d ≠ 0) :
    invSlope σ (slope σ d) = d := by
  simp only [slope, invSlope, map_div₀, map_pow, hs]
  have hn := (map_ne_zero σ).mpr hd
  field_simp

include hs in
omit [CharP K 3] in
theorem slope_invSlope {v : K} (hv : v ≠ 0) :
    slope σ (invSlope σ v) = v := by
  simp only [slope, invSlope, map_inv₀, map_mul, map_pow, hs]
  have hn := (map_ne_zero σ).mpr hv
  field_simp

def anchor (d : K) := d + σ d / d

theorem collision {d x : K} (hd : d ≠ 0) :
    fiberMap σ (x+d) = fiberMap σ x ↔ x = anchor σ d := by
  have h3 := CharP.cast_eq_zero K 3
  have he : (3:K) = 0 := by exact_mod_cast h3
  simp only [fiberMap, anchor, map_add]
  field_simp
  constructor <;> intro h
  · linear_combination -h + x*d*he
  · linear_combination -h + x*d*he

omit [CharP K 3] in
private theorem ratio_condition {d k : K} (hd : d ≠ 0) (hk : k ≠ 0) :
    anchor σ d = anchor σ (k*d) ↔ (k-σ k)*slope σ d = k*(k-1) := by
  unfold anchor slope
  rw [map_mul]
  constructor <;> intro he
  · field_simp at he ⊢
    linear_combination he
  · field_simp at he ⊢
    linear_combination he

include hs in
/-- Exactly the ratios outside the prime field occur in ordered distinct triples.
Each such ratio determines its two differences and its initial point. -/
theorem triple_ratio (k : K) (hk : k ≠ 0) (hk1 : k ≠ 1) :
    (∃! d : K, d ≠ 0 ∧ anchor σ d = anchor σ (k*d)) ↔ k ≠ -1 := by
  constructor
  · rintro ⟨d, ⟨hd, ha⟩, _⟩ rfl
    have he := (ratio_condition σ hd hk).mp ha
    exfalso
    have := (mul_ne_zero hk (sub_ne_zero.mpr hk1))
    exact this (by simpa using he.symm)
  · intro hkn
    have hdiff : k-σ k ≠ 0 := sub_ne_zero.mpr fun H =>
      ((fixed_iff σ hs k).mp H.symm).elim hk (fun v => v.elim hk1 hkn)
    let v := k*(k-1)/(k-σ k)
    have hv : v ≠ 0 := div_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr hk1)) hdiff
    have hd : invSlope σ v ≠ 0 := inv_ne_zero (mul_ne_zero ((map_ne_zero σ).mpr hv) (pow_ne_zero _ hv))
    refine ⟨invSlope σ v, ⟨hd, (ratio_condition σ hd hk).mpr ?_⟩, ?_⟩
    · rw [slope_invSlope σ hs hv, mul_comm, div_mul_cancel₀ _ hdiff]
    · rintro d ⟨hd', ha⟩
      rw [← invSlope_slope σ hs hd']
      congr 1
      exact (eq_div_iff hdiff).mpr (by simpa [mul_comm] using (ratio_condition σ hd' hk).mp ha)

private def quartic (t x : K) := x^4 + x^3 + t*x^2 + t^2 - σ t

include hs in
private theorem quartic_zero {t x : K} (hx : fiberMap σ x = t) : quartic σ t x = 0 := by
  have he : σ x = t-x^2 := by dsimp [fiberMap] at hx; linear_combination hx
  have h := congrArg σ he
  rw [hs, map_sub, map_pow, he] at h
  unfold quartic
  have h3 : (3:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  linear_combination h + (t*x^2)*h3

private def divided (t x y : K) :=
  x^3+x^2*y+x*y^2+y^3+x^2+x*y+y^2+t*(x+y)

include hs in
private theorem divided_zero {t x y : K} (hx : fiberMap σ x = t) (hy : fiberMap σ y = t)
    (hxy : x ≠ y) : divided t x y = 0 := by
  apply (mul_eq_zero.mp (show (x-y)*divided t x y = 0 by
    unfold divided
    linear_combination (norm := (unfold quartic; ring)) quartic_zero σ hs hx - quartic_zero σ hs hy)).resolve_left (sub_ne_zero.mpr hxy)

include hs in
/-- Three distinct points in a fiber force a fourth, with sum of all four equal to -1. -/
theorem fourth_point {t x y z : K} (hx : fiberMap σ x = t) (hy : fiberMap σ y = t)
    (hz : fiberMap σ z = t) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let w := -1-x-y-z
    fiberMap σ w = t ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  let w := -1-x-y-z
  have h3 : (3:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h2 : x^2+y^2+z^2+x*y+x*z+y*z+x+y+z+t = 0 := by
    apply (mul_eq_zero.mp (show (y-z)*(x^2+y^2+z^2+x*y+x*z+y*z+x+y+z+t)=0 by
      linear_combination (norm := (unfold divided; ring)) divided_zero σ hs hx hy hxy - divided_zero σ hs hx hz hxz)).resolve_left
      (sub_ne_zero.mpr hyz)
  have hw : fiberMap σ w = t := by
    simp only [fiberMap, w, map_sub, map_neg, map_one]
    unfold fiberMap at hx hy hz
    linear_combination 2*h2 - hx - hy - hz - 2*t*h3
  have sep (a b c : K) (ha : fiberMap σ a = t) (hb : fiberMap σ b = t)
      (hc : fiberMap σ c = t) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (H : a^2+b^2+c^2+a*b+a*c+b*c+a+b+c+t = 0) : -1-a-b-c ≠ a := by
    intro eq
    have deriv : (a-b)*(a-c)*(a-(-1-a-b-c)) = a^3-t*a := by
      linear_combination (norm := (unfold divided; grind)) (a+b+c)*H - divided_zero σ hs hb hc hbc
    rw [eq, sub_self, mul_zero] at deriv
    have haz : a*σ a = 0 := by unfold fiberMap at ha; linear_combination deriv + a*ha
    have ha0 : a = 0 := (mul_eq_zero.mp haz).elim id (fun v => (map_eq_zero σ).mp v)
    subst a
    have ht : t = 0 := by simpa [fiberMap] using ha.symm
    rw [ht] at hb hc
    have sl (u : K) (hu : u ≠ 0) (hf : fiberMap σ u = 0) : slope σ u = -1 := by
      unfold fiberMap at hf
      exact (div_eq_iff (pow_ne_zero 2 hu)).mpr (by linear_combination hf)
    exact hbc (by rw [← invSlope_slope σ hs (Ne.symm hab), ← invSlope_slope σ hs (Ne.symm hac),
      sl b (Ne.symm hab) hb, sl c (Ne.symm hac) hc])
  refine ⟨hw, sep x y z hx hy hz hxy hxz hyz h2, ?_, ?_⟩
  · have H := sep y x z hy hx hz hxy.symm hyz hxz (by linear_combination h2)
    change -1-x-y-z ≠ _
    rwa [show -1-x-y-z = -1-y-x-z by ring]
  · have H := sep z x y hz hx hy hxz.symm hyz.symm hxy (by linear_combination h2)
    change -1-x-y-z ≠ _
    rwa [show -1-x-y-z = -1-z-x-y by ring]

end Tits

section Counting
variable [Fintype K] [DecidableEq K]

def fiber (t : K) : Finset K := univ.filter (fun x => fiberMap σ x = t)

@[simp] theorem mem_fiber {x t : K} : x ∈ fiber σ t ↔ fiberMap σ x = t := by simp [fiber]

variable (hs : ∀ x, σ (σ x) = x^3)

include hs in
theorem fiber_sizes (t : K) :
    (fiber σ t).card = 0 ∨ (fiber σ t).card = 1 ∨
    (fiber σ t).card = 2 ∨ (fiber σ t).card = 4 := by
  classical
  let P : Polynomial K := .X^4 + .X^3 + .C t * .X^2 + .C (t^2-σ t)
  have deg : P.natDegree = 4 := by dsimp [P]; compute_degree!
  have hn : P ≠ 0 := fun eq => by simp [eq] at deg
  have bound : (fiber σ t).card ≤ 4 := by
    rw [← deg]
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    apply (Polynomial.mem_roots hn).mpr
    simpa [P, Polynomial.IsRoot, quartic,add_sub_assoc] using quartic_zero σ hs ((mem_fiber σ).mp hx)
  have skip : (fiber σ t).card ≠ 3 := by
    intro he
    obtain ⟨x,y,z,hxy,hxz,hyz,eq⟩ := Finset.card_eq_three.mp he
    have hm : ∀ u, fiberMap σ u = t ↔ u=x ∨ u=y ∨ u=z := by
      intro u; rw [← mem_fiber, eq]; simp
    obtain ⟨hw,a,b,c⟩ := fourth_point σ hs ((hm x).mpr (by simp))
      ((hm y).mpr (by simp)) ((hm z).mpr (by simp)) hxy hxz hyz
    grind
  omega

private abbrev Tuples (i : ℕ) := Σ t : K, Fin i ↪ ↥(fiber σ t)

private def pairEmb {t x y : K} (hx : x ∈ fiber σ t) (hy : y ∈ fiber σ t) (hxy : x ≠ y) :
    Fin 2 ↪ ↥(fiber σ t) :=
  ⟨![⟨x,hx⟩, ⟨y,hy⟩], by intro i j he; fin_cases i <;> fin_cases j <;> simp_all⟩

private def tripleEmb {t x y z : K} (hx : x ∈ fiber σ t) (hy : y ∈ fiber σ t)
    (hz : z ∈ fiber σ t) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Fin 3 ↪ ↥(fiber σ t) :=
  ⟨![⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩], by intro i j he; fin_cases i <;> fin_cases j <;> simp_all⟩

private def pairParam (p : Tuples σ 2) : K := (p.2 1 : K) - p.2 0

private theorem pairParam_spec (p : Tuples σ 2) :
    pairParam σ p ≠ 0 ∧ (p.2 0 : K) = anchor σ (pairParam σ p) := by
  have hd : pairParam σ p ≠ 0 := sub_ne_zero.mpr fun H =>
    (by decide : (1 : Fin 2) ≠ 0) (p.2.injective (Subtype.ext H))
  refine ⟨hd, (collision σ hd).mp ?_⟩
  simp only [pairParam, add_sub_cancel]
  exact ((mem_fiber σ).mp (p.2 1).2).trans ((mem_fiber σ).mp (p.2 0).2).symm

private theorem pairParam_bij : Function.Bijective
    (fun p : Tuples σ 2 => (⟨pairParam σ p,(pairParam_spec σ p).1⟩ : {d : K // d ≠ 0})) := by
  constructor
  · rintro ⟨t,f⟩ ⟨u,g⟩ he
    have H := congrArg Subtype.val he
    have h0 := (pairParam_spec σ ⟨t,f⟩).2.trans ((congrArg (anchor σ) H).trans
      (pairParam_spec σ ⟨u,g⟩).2.symm)
    change (f 0 : K) = g 0 at h0
    change (f 1 : K) - f 0 = (g 1 : K) - g 0 at H
    have ht := ((mem_fiber σ).mp (f 0).2).symm.trans ((congrArg (fiberMap σ) h0).trans
      ((mem_fiber σ).mp (g 0).2))
    subst u
    congr 1
    ext i
    fin_cases i <;> simp_all
  · rintro ⟨d,hd⟩
    let x := anchor σ d
    have hy := (collision σ (x:=x) hd).mpr rfl
    refine ⟨⟨fiberMap σ x, pairEmb σ ((mem_fiber σ).mpr rfl) ((mem_fiber σ).mpr hy) (by simp [hd])⟩, ?_⟩
    apply Subtype.ext
    simp [pairParam,pairEmb]

private def ratioSet : Finset K := univ \ {0,1,-1}

private def ratio (p : Tuples σ 3) := ((p.2 2 : K) - p.2 0) / ((p.2 1 : K) - p.2 0)

private theorem ratio_spec (p : Tuples σ 3) :
    let d := (p.2 1 : K) - p.2 0
    let k := ratio σ p
    d ≠ 0 ∧ k ≠ 0 ∧ k ≠ 1 ∧ (p.2 0 : K) = anchor σ d ∧
      (p.2 2 : K) = (p.2 0 : K)+k*d ∧ anchor σ d = anchor σ (k*d) := by
  let x : K := p.2 0
  let d : K := (p.2 1 : K)-x
  let v : K := (p.2 2 : K)-x
  have ne (i j : Fin 3) (hij : i ≠ j) : (p.2 i : K) ≠ p.2 j :=
    fun he => hij (p.2.injective (Subtype.ext he))
  have hd : d ≠ 0 := sub_ne_zero.mpr (ne 1 0 (by decide))
  have hv : v ≠ 0 := sub_ne_zero.mpr (ne 2 0 (by decide))
  have hvd : v ≠ d := fun he => ne 2 1 (by decide) (sub_left_inj.mp he)
  have hkd : ratio σ p * d = v := div_mul_cancel₀ _ hd
  have same (i : Fin 3) : fiberMap σ (p.2 i) = fiberMap σ x :=
    ((mem_fiber σ).mp (p.2 i).2).trans ((mem_fiber σ).mp (p.2 0).2).symm
  have ha : x = anchor σ d := (collision σ hd).mp (by simpa [d] using same 1)
  have hb : x = anchor σ v := (collision σ hv).mp (by simpa [v] using same 2)
  exact ⟨hd, div_ne_zero hv hd, fun H => hvd (by simpa [H] using hkd.symm), ha,
    by change _ = x+ratio σ p*d; simp [hkd,v], by change anchor σ d = anchor σ (ratio σ p*d); rw [hkd,←ha,←hb]⟩

include hs in
private theorem ratio_mem (p : Tuples σ 3) : ratio σ p ∈ (ratioSet : Finset K) := by
  obtain ⟨hd,hk,hk1,_,_,ha⟩ := ratio_spec σ p
  have hn : ratio σ p ≠ -1 := by
    intro H
    have he := (ratio_condition σ hd hk).mp ha
    have nz := mul_ne_zero hk (sub_ne_zero.mpr hk1)
    apply nz
    rw [← he, H]
    simp
  simp [ratioSet, hk,hk1,hn]

include hs in
private theorem ratio_bij : Function.Bijective
    (fun p : Tuples σ 3 => (⟨ratio σ p,ratio_mem σ hs p⟩ : ↥(ratioSet : Finset K))) := by
  constructor
  · rintro ⟨t,f⟩ ⟨u,g⟩ he
    have H := congrArg Subtype.val he
    change ratio σ ⟨t,f⟩ = ratio σ ⟨u,g⟩ at H
    obtain ⟨hd,hk,hk1,h0,h2,ha⟩ := ratio_spec σ ⟨t,f⟩
    obtain ⟨hd',_,_,h0',h2',ha'⟩ := ratio_spec σ ⟨u,g⟩
    rw [←H] at h2' ha'
    have hm := ratio_mem σ hs ⟨t,f⟩
    have hn : ratio σ ⟨t,f⟩ ≠ -1 := by simpa [ratioSet,hk,hk1] using hm
    have hu := (triple_ratio σ hs _ hk hk1).mpr hn
    have heq := hu.unique ⟨hd,ha⟩ ⟨hd',ha'⟩
    dsimp only at h0 h0' h2 h2' heq
    rw [←heq] at h0' h2'
    have hzero := h0.trans h0'.symm
    have ht := ((mem_fiber σ).mp (f 0).2).symm.trans ((congrArg (fiberMap σ) hzero).trans
      ((mem_fiber σ).mp (g 0).2))
    subst u
    congr 1
    ext i
    fin_cases i
    · exact hzero
    · change (f 1 : K) = g 1
      linear_combination heq + hzero
    · exact h2.trans ((congrArg (fun z : K => z + ratio σ ⟨t,f⟩ * ((f 1 : K) - f 0)) hzero).trans h2'.symm)
  · rintro ⟨k,hk⟩
    have ⟨h0,h1,hm⟩ : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 := by simpa [ratioSet,not_or] using hk
    obtain ⟨d,⟨hd,ha⟩,_⟩ := (triple_ratio σ hs k h0 h1).mpr hm
    let x := anchor σ d
    have hy := (collision σ (x:=x) hd).mpr rfl
    have hz := (collision σ (x:=x) (mul_ne_zero h0 hd)).mpr ha
    have hdz : d ≠ k*d := fun H => h1 (mul_right_cancel₀ hd (by simpa using H.symm : k*d = 1*d))
    refine ⟨⟨fiberMap σ x, tripleEmb σ ((mem_fiber σ).mpr rfl) ((mem_fiber σ).mpr hy)
      ((mem_fiber σ).mpr hz) (by simp [hd]) (by simp [h0,hd]) (by simpa using hdz)⟩, ?_⟩
    apply Subtype.ext
    simp [ratio,tripleEmb,hd]

private theorem tuple_card (i : ℕ) : Fintype.card (Tuples σ i) =
    ∑ t : K, (fiber σ t).card.descFactorial i := by
  classical
  simp only [Tuples,Fintype.card_sigma,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]

def frequency (i : ℕ) := (univ.filter fun t : K => (fiber σ t).card = i).card

include hs in
private theorem group_counts (g : ℕ → ℕ) :
    (∑ t : K, g (fiber σ t).card) =
    frequency σ 0 * g 0 + frequency σ 1 * g 1 + frequency σ 2 * g 2 + frequency σ 4 * g 4 := by
  classical
  have hi (i) : frequency σ i * g i =
      ∑ t : K, if (fiber σ t).card = i then g i else 0 := by
    simp [frequency, ←Finset.sum_filter]
  rw [hi,hi,hi,hi,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rcases fiber_sizes σ hs t with h|h|h|h <;> simp [h]

include hs in
/-- The four exact multiplicities, valid for any finite field with a Tits endomorphism in characteristic 3. -/
theorem histogram :
    8 * frequency σ 0 + 1 = 3 * Fintype.card K ∧
    3 * frequency σ 1 = Fintype.card K ∧
    4 * frequency σ 2 = Fintype.card K + 1 ∧
    24 * frequency σ 4 + 3 = Fintype.card K := by
  classical
  have zero := group_counts σ hs (fun _ => 1)
  have one := group_counts σ hs id
  have oneSum : (∑ t : K, (fiber σ t).card) = Fintype.card K := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise (s:= (univ : Finset K))
      (t:=univ) (f:=fiberMap σ) (fun _ _ => mem_univ _)).symm
  have pair := Fintype.card_congr (Equiv.ofBijective _ (pairParam_bij σ))
  have triple := Fintype.card_congr (Equiv.ofBijective _ (ratio_bij σ hs))
  have pairCard : Fintype.card {d : K // d ≠ 0} = Fintype.card K - 1 := by
    simpa using (Fintype.card_subtype_compl (fun d : K => d = 0))
  have hn : (1 : K) ≠ -1 := by
    intro he
    have h3 : (3:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 3
    apply one_ne_zero (α:=K)
    linear_combination h3 - he
  have ratioCard : (ratioSet : Finset K).card = Fintype.card K - 3 := by
    rw [ratioSet, card_sdiff_of_subset (subset_univ _)]
    simp [hn]
  have hge : 3 ≤ Fintype.card K := by
    simpa [hn] using (card_le_univ ({0,1,-1} : Finset K))
  rw [tuple_card, group_counts σ hs (fun j => j.descFactorial 2), pairCard] at pair
  rw [tuple_card, group_counts σ hs (fun j => j.descFactorial 3), Fintype.card_coe, ratioCard] at triple
  simp [oneSum] at one
  simp at zero
  norm_num [Nat.descFactorial] at pair triple
  omega

/-- The field automorphism for the parameters of Katz's Ree family. -/
def tits (n : ℕ) := iterateFrobenius K 3 (n+1)

theorem tits_square (n : ℕ) (hq : Fintype.card K = q n) (x : K) :
    tits (K:=K) n (tits (K:=K) n x) = x^3 := by
  change (x ^ 3^(n+1)) ^ 3^(n+1) = _
  rw [← pow_mul, ← pow_add, show n+1+(n+1) = (2*n+1)+1 by omega, pow_succ, pow_mul]
  rw [← show Fintype.card K = 3^(2*n+1) from hq, FiniteField.pow_card]

/-- Fiber census on every defining field of a Ree group. -/
theorem ree_histogram (n : ℕ) (hq : Fintype.card K = q n) :
    let σ := tits (K:=K) n
    8 * frequency σ 0 + 1 = 3 * q n ∧ 3 * frequency σ 1 = q n ∧
    4 * frequency σ 2 = q n + 1 ∧ 24 * frequency σ 4 + 3 = q n := by
  simpa [hq] using histogram (tits (K:=K) n) (tits_square n hq)

end Counting

end Ree.DefiningField
