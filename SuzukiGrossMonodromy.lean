/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KummerRigidity
import Suzuki.BorelDegreeD
import Suzuki.BorelSuzukiEmbedding
import Suzuki.SuzukiSimple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RepresentationTheory.Character

/-! From the finite inertia quotient to the global Gross comparison. The
finite character-table inputs concern only finite groups. The geometric
rigidity input is the physical rigidity of the original Airy sheaf on the
Kummer line, where it has only one missing point. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Representation Module

abbrev B (n : ℕ) := BorelGroup n
abbrev G (n : ℕ) := ↥(SuzukiSimpleGroup n)
abbrev W (n : ℕ) (E : Type) := Fin (D n) → E

variable (n : ℕ) (E : Type) [Field E] [CharZero E] [IsAlgClosed E]

/-- Suzuki's Borel character table has just two characters of degree
`D`. Express the upper bound without choosing coordinates for modules. -/
def BorelDegreeBound : Prop :=
  ∀ {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    [AddCommGroup V₃] [Module E V₃] [FiniteDimensional E V₃]
    (ρ₁ : Representation E (B n) V₁) (ρ₂ : Representation E (B n) V₂)
    (ρ₃ : Representation E (B n) V₃) [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] [ρ₃.IsIrreducible],
    finrank E V₁ = D n → finrank E V₂ = D n → finrank E V₃ = D n →
    Nonempty (ρ₁.Equiv ρ₂) ∨ Nonempty (ρ₁.Equiv ρ₃) ∨ Nonempty (ρ₂.Equiv ρ₃)

/-- The two degree-`D` characters of Suzuki and their distinct values on a
common element of the Borel subgroup. These are the two ordinary finite table
values, over a characteristic-zero splitting field. -/
structure ExceptionalCharacters where
  plus : Representation E (G n) (W n E)
  minus : Representation E (G n) (W n E)
  [plusIrreducible : plus.IsIrreducible]
  [minusIrreducible : minus.IsIrreducible]
  distinguish : ∃ b : B n, plus.character (borelToSuzuki n b) ≠
    minus.character (borelToSuzuki n b)

attribute [instance] ExceptionalCharacters.plusIrreducible ExceptionalCharacters.minusIrreducible

section FiniteTable
variable {n E}

private theorem faithful_of_degree (hn : 1 ≤ n) (r : Representation E (G n) (W n E))
    [r.IsIrreducible] : Function.Injective r := by
  letI : IsSimpleGroup (G n) := suzukiSimpleGroup_isSimple hn
  let f := r.toHomUnits
  rcases (MonoidHom.normal_ker f).eq_bot_or_eq_top with ht | ht
  · intro a b hab
    exact (f.ker_eq_bot_iff.mp ht) (Units.ext hab)
  · exfalso
    have htriv (g : G n) : r g = 1 := by
      have hg : g ∈ f.ker := ht ▸ Subgroup.mem_top g
      exact congrArg Units.val hg
    have hgt : 1 < D n := by
      have hq := q_gt_one n
      have hh := h_ge_two hn
      rw [D]
      have hm := Nat.mul_le_mul hh (show 1 ≤ q n - 1 by omega)
      omega
    let v : W n E := Pi.single ⟨0, by omega⟩ 1
    let w : W n E := Pi.single ⟨1, hgt⟩ 1
    let S : Subrepresentation r := ⟨E ∙ v, fun g x hx => by
      rwa [htriv, Module.End.one_apply]⟩
    rcases eq_bot_or_eq_top S with hz | hf
    · have hv : v ∈ S := Submodule.mem_span_singleton_self v
      have hv₀ : v ∈ (⊥ : Subrepresentation r) := hz ▸ hv
      have h0 : v = 0 := (Submodule.mem_bot E).mp
        (show v ∈ (⊥ : Submodule E (W n E)) from hv₀)
      have h := congrFun h0 (⟨0, by omega⟩ : Fin (D n))
      exact (one_ne_zero : (1 : E) ≠ 0) (by simpa [v] using h)
    · have hw : w ∈ S := hf ▸ (show w ∈ (⊤ : Subrepresentation r) from trivial)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show w ∈ E ∙ v from hw)
      have h := congrFun hc (⟨1, hgt⟩ : Fin (D n))
      exact (zero_ne_one : (0 : E) ≠ 1) (by simpa [v, w, Pi.smul_apply] using h)

private theorem restricted_irreducible (hn : 1 ≤ n)
    (r : Representation E (G n) (W n E)) [r.IsIrreducible] :
    Representation.IsIrreducible (r.comp (borelToSuzuki n)) := by
  have hdim : finrank E (W n E) = D n := by simp [W]
  have hpos : 0 < finrank E (W n E) := by
    rw [hdim, D]
    exact Nat.mul_pos (h_pos n) (by have := q_gt_one n; omega)
  letI : Nontrivial (W n E) := Module.nontrivial_of_finrank_pos hpos
  apply isIrreducible_of_centreActsNontrivially _ hn hdim
  let b : Multiplicative (SuzukiField n) := Multiplicative.ofAdd 1
  refine ⟨b, fun he => ?_⟩
  have hi := faithful_of_degree hn r
  have hg : borelToSuzuki n (borelCentre n b) = 1 := hi (he.trans (map_one r).symm)
  have hb : borelCentre n b = 1 :=
    borelToSuzuki_injective n (hg.trans (map_one (borelToSuzuki n)).symm)
  have h1 : b = 1 := borelCentre_injective (hb.trans (map_one (borelCentre n)).symm)
  have hz : (1 : SuzukiField n) = 0 := by
    simpa [b] using congrArg (fun x : Multiplicative (SuzukiField n) => Multiplicative.toAdd x) h1
  exact one_ne_zero hz

/-- Match the irreducible quotient by the degree and the ordinary finite table. -/
theorem exceptional_match (hn : 1 ≤ n) (table : BorelDegreeBound n E)
    (ex : ExceptionalCharacters n E)
    {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (r : Representation E (B n) V) [r.IsIrreducible] (rank : finrank E V = D n) :
    ∃ t : Representation E (G n) (W n E), Function.Injective t ∧
      Representation.IsIrreducible (t.comp (borelToSuzuki n)) ∧
      Nonempty (r.Equiv (t.comp (borelToSuzuki n))) := by
  let p := ex.plus.comp (borelToSuzuki n)
  let m := ex.minus.comp (borelToSuzuki n)
  letI : Representation.IsIrreducible p := restricted_irreducible hn ex.plus
  letI : Representation.IsIrreducible m := restricted_irreducible hn ex.minus
  have hdim : finrank E (W n E) = D n := by simp [W]
  rcases table p m r hdim hdim rank with h | h | h
  · obtain ⟨e⟩ := h
    obtain ⟨b, hb⟩ := ex.distinguish
    exact (hb (congrFun (Representation.char_iso e) b)).elim
  · obtain ⟨e⟩ := h
    exact ⟨ex.plus, faithful_of_degree hn ex.plus, inferInstance, ⟨e.symm⟩⟩
  · obtain ⟨e⟩ := h
    exact ⟨ex.minus, faithful_of_degree hn ex.minus, inferInstance, ⟨e.symm⟩⟩

end FiniteTable

section GroupTools
variable {n E} {Γ : Type*} {J : Type*} [Group Γ] [Group J]
  {V : Type*} {W' : Type*} [AddCommGroup V] [Module E V] [AddCommGroup W'] [Module E W']

private theorem irred_comp_of_surj (r : Representation E Γ V) [r.IsIrreducible]
    (f : J →* Γ) (hf : Function.Surjective f) [Nontrivial V] : Representation.IsIrreducible (r.comp f) := by
  letI : Nontrivial (Subrepresentation (r.comp f)) :=
    ⟨⟨⊥, ⊤, fun h => absurd (congrArg Subrepresentation.toSubmodule h) bot_ne_top⟩⟩
  refine ⟨fun U => ?_⟩
  let U' : Subrepresentation r := ⟨U.toSubmodule, fun g x hx => by
    obtain ⟨a, rfl⟩ := hf g
    exact U.apply_mem_toSubmodule a hx⟩
  rcases eq_bot_or_eq_top U' with h | h
  · have hs : U.toSubmodule = (⊥ : Submodule E V) :=
      congrArg (fun W : Subrepresentation r => W.toSubmodule) h
    exact .inl (Subrepresentation.toSubmodule_injective hs)
  · have hs : U.toSubmodule = (⊤ : Submodule E V) :=
      congrArg (fun W : Subrepresentation r => W.toSubmodule) h
    exact .inr (Subrepresentation.toSubmodule_injective hs)

private theorem irred_of_comp (r : Representation E Γ V)
    (f : J →* Γ) [Representation.IsIrreducible (r.comp f)] [Nontrivial V] : r.IsIrreducible := by
  letI : Nontrivial (Subrepresentation r) :=
    ⟨⟨⊥, ⊤, fun h => absurd (congrArg Subrepresentation.toSubmodule h) bot_ne_top⟩⟩
  refine ⟨fun U => ?_⟩
  let U' : Subrepresentation (r.comp f) := ⟨U.toSubmodule,
    fun g x hx => U.apply_mem_toSubmodule (f g) hx⟩
  rcases eq_bot_or_eq_top U' with h | h
  · have hs : U.toSubmodule = (⊥ : Submodule E V) :=
      congrArg (fun W : Subrepresentation (r.comp f) => W.toSubmodule) h
    exact .inl (Subrepresentation.toSubmodule_injective hs)
  · have hs : U.toSubmodule = (⊤ : Submodule E V) :=
      congrArg (fun W : Subrepresentation (r.comp f) => W.toSubmodule) h
    exact .inr (Subrepresentation.toSubmodule_injective hs)

theorem equiv_ker (r : Representation E Γ V) (s : Representation E Γ W')
    (e : r.Equiv s) : r.toHomUnits.ker = s.toHomUnits.ker := by
  ext g
  constructor
  · intro hg
    apply Units.ext
    change s g = 1
    have hr : r g = 1 := congrArg Units.val hg
    ext y
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
    have h := DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
    simpa [hr] using h.symm
  · intro hg
    apply Units.ext
    change r g = 1
    have hs : s g = 1 := congrArg Units.val hg
    ext x
    apply e.toLinearEquiv.injective
    exact (DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' g) x).trans
      (by simp [hs])

end GroupTools

section Kummer
variable {n E} {Γ : Type*} {I0 : Type*} {Iinf : Type*} {C : Type*} [Group Γ] [Group I0] [Group Iinf] [Group C] [Fintype C]
  {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (iZero : I0 →* Γ) (iInf : Iinf →* Γ) (deck : Γ →* C)

/-- The action of the inertia of the Kummer line inside the original one. -/
def kummerInertia {I : Type*} [Group I] (i : I →* Γ) :
    (deck.comp i).ker →* deck.ker where
  toFun a := ⟨i a.val, a.property⟩
  map_one' := Subtype.ext (map_one i)
  map_mul' a b := Subtype.ext (map_mul i a.val b.val)

/-- Katz physical rigidity on the original affine line. A comparison system
which is lisse at zero upstairs and irreducible with the same infinity action
is equivalent to the pulled-back Katz system. The lisse-at-zero criterion
is the usual inertia criterion for extension on a smooth curve. -/
def AiryPhysicalRigidity (r : Representation E Γ V) (g : Γ →* G n) : Prop :=
  ∀ (t : Representation E (G n) (W n E)),
    let s := t.comp g
    Representation.IsIrreducible (s.comp deck.ker.subtype) →
    (∀ a : (deck.comp iZero).ker, s (iZero a.val) = 1) →
    Nonempty (Representation.Equiv (r.comp (iInf.comp ((deck.comp iInf).ker.subtype)))
      (s.comp (iInf.comp ((deck.comp iInf).ker.subtype)))) →
    Nonempty (Representation.Equiv (r.comp deck.ker.subtype) (s.comp deck.ker.subtype))

/-- The local factor and the matched characteristic-zero Gross torsor give
the geometric image of the descended Katz system. It is obtained from the
finite character table after restriction to the common Borel quotient. -/
theorem geometricImage (hn : 1 ≤ n) (table : BorelDegreeBound n E)
    (ex : ExceptionalCharacters n E)
    (r : Representation E Γ V) (b : Iinf →* B n) (bSurj : Function.Surjective b)
    (rB : Representation E (B n) V) [rB.IsIrreducible] (rank : finrank E V = D n)
    (localKatz : ∀ x, r (iInf x) = rB (b x))
    (g : Γ →* G n) (gSurj : Function.Surjective g)
    (localGross : ∀ x, g (iInf x) = borelToSuzuki n (b x))
    (zeroGross : ∀ a : (deck.comp iZero).ker, g (iZero a.val) = 1)
    (deckInfSurj : Function.Surjective (deck.comp iInf))
    (degree : Fintype.card C = e n)
    (rigid : AiryPhysicalRigidity (n := n) iZero iInf deck r g) :
    Nonempty (r.toHomUnits.range ≃* G n) := by
  classical
  letI : Fintype (B n) := Fintype.ofFinite (B n)
  have bc : Fintype.card (B n) = q n ^ 2 * (q n - 1) := by
    rw [← Nat.card_eq_fintype_card, borelGroup_card]
  have cp : (Fintype.card C).Coprime (Fintype.card (B n)) := by
    rw [degree, bc]
    exact Katz.KummerRigidity.suzukiCoprime n
  obtain ⟨t, tf, ti, ⟨localEquiv⟩⟩ := exceptional_match hn table ex rB rank
  let s := t.comp g
  have sapp (a : Iinf) : s (iInf a) = (t.comp (borelToSuzuki n)) (b a) :=
    congrArg t (localGross a)
  have upInf : Function.Surjective (b.comp ((deck.comp iInf).ker.subtype)) := by
    intro u
    obtain ⟨a, ha, hu⟩ := Katz.KummerRigidity.inertiaKernel_surjects
      (MonoidHom.id Iinf) b (deck.comp iInf) bSurj cp.symm u
    exact ⟨⟨a, ha⟩, hu⟩
  have hdim : finrank E (W n E) = D n := by simp [W]
  have hpos : 0 < finrank E (W n E) := by
    rw [hdim, D]
    exact Nat.mul_pos (h_pos n) (by have := q_gt_one n; omega)
  letI : Nontrivial (W n E) := Module.nontrivial_of_finrank_pos hpos
  have sq : (s.comp deck.ker.subtype).comp (kummerInertia deck iInf) =
      (t.comp (borelToSuzuki n)).comp (b.comp ((deck.comp iInf).ker.subtype)) := by
    apply MonoidHom.ext
    intro a
    exact sapp a.val
  have subIrred : Representation.IsIrreducible ((s.comp deck.ker.subtype).comp (kummerInertia deck iInf)) := by
    rw [sq]
    letI := ti
    exact irred_comp_of_surj _ _ upInf
  letI := subIrred
  have sIrred := irred_of_comp (s.comp deck.ker.subtype) (kummerInertia deck iInf)
  have zero : ∀ a : (deck.comp iZero).ker, s (iZero a.val) = 1 := by
    intro a
    change t (g (iZero a.val)) = 1
    rw [zeroGross a, map_one]
  have inf : Nonempty (Representation.Equiv (r.comp (iInf.comp ((deck.comp iInf).ker.subtype)))
      (s.comp (iInf.comp ((deck.comp iInf).ker.subtype)))) := by
    refine ⟨Representation.Equiv.mk localEquiv.toLinearEquiv (fun a => ?_)⟩
    change localEquiv.toLinearEquiv ∘ₗ r (iInf a.val) = s (iInf a.val) ∘ₗ localEquiv.toLinearEquiv
    rw [localKatz, sapp]
    exact localEquiv.toIntertwiningMap.isIntertwining' (b a.val)
  obtain ⟨upstairs⟩ := rigid t sIrred zero inf
  let equiv := Katz.KummerRigidity.descendEquiv iInf deck b deckInfSurj cp r s
    rB (t.comp (borelToSuzuki n)) localKatz sapp upstairs
  have he := equiv_ker r s equiv
  have hg : s.toHomUnits.ker = g.ker := by
    ext a
    constructor
    · intro h
      exact tf ((congrArg Units.val h).trans (map_one t).symm)
    · intro h
      apply Units.ext
      change t (g a) = 1
      rw [show g a = 1 from h, map_one]
  exact ⟨(QuotientGroup.quotientKerEquivRange r.toHomUnits).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (he.trans hg)).trans
      (QuotientGroup.quotientKerEquivOfSurjective g gSurj))⟩

/-- Equality of the embedded splitting fields suffices. The two geometric
quotient maps may use different labels for the same finite Borel. -/
theorem geometricImage_of_matchedField
    (hn : 1 ≤ n) (table : BorelDegreeBound n E) (ex : ExceptionalCharacters n E)
    (r : Representation E Γ V) [Representation.IsIrreducible (r.comp iInf)]
    (rank : finrank E V = D n)
    (b : Iinf →* B n) (trivialOnKernel : b.ker ≤ (r.comp iInf).ker)
    (g : Γ →* G n) (gSurj : Function.Surjective g)
    (sameFieldKernel : b.ker = (g.comp iInf).ker)
    (grossBorel : (g.comp iInf).range = (borelToSuzuki n).range)
    (zeroGross : ∀ a : (deck.comp iZero).ker, g (iZero a.val) = 1)
    (deckInfSurj : Function.Surjective (deck.comp iInf))
    (degree : Fintype.card C = e n)
    (rigid : AiryPhysicalRigidity (n := n) iZero iInf deck r g) :
    Nonempty (r.toHomUnits.range ≃* G n) := by
  let gi := g.comp iInf
  let emb := MonoidHom.ofInjective (borelToSuzuki_injective n)
  let eB : gi.range ≃* B n := (MulEquiv.subgroupCongr grossBorel).trans emb.symm
  let b' : Iinf →* B n := eB.toMonoidHom.comp gi.rangeRestrict
  have b'Surj : Function.Surjective b' := eB.surjective.comp gi.rangeRestrict_surjective
  have label (x : Iinf) : g (iInf x) = borelToSuzuki n (b' x) := by
    change (gi.rangeRestrict x).val = (emb (emb.symm ((MulEquiv.subgroupCongr grossBorel)
      (gi.rangeRestrict x)))).val
    rw [emb.apply_symm_apply]
    rfl
  have hker : b'.ker ≤ (r.comp iInf).ker := by
    intro x hx
    apply trivialOnKernel
    rw [sameFieldKernel]
    change g (iInf x) = 1
    rw [label x, show b' x = 1 from hx, map_one]
  let qB := QuotientGroup.quotientKerEquivOfSurjective b' b'Surj
  let rB : Representation E (B n) V :=
    (QuotientGroup.lift b'.ker (r.comp iInf) hker).comp qB.symm.toMonoidHom
  have hl (x : Iinf) : r (iInf x) = rB (b' x) := by
    change r (iInf x) = (QuotientGroup.lift b'.ker (r.comp iInf) hker) (qB.symm (b' x))
    rw [show b' x = qB (QuotientGroup.mk x) from rfl, qB.symm_apply_apply]
    rfl
  have hcomp : rB.comp b' = r.comp iInf := MonoidHom.ext (fun x => (hl x).symm)
  have hpos : 0 < finrank E V := by
    rw [rank, D]
    exact Nat.mul_pos (h_pos n) (by have := q_gt_one n; omega)
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  haveI : Representation.IsIrreducible (rB.comp b') := hcomp.symm ▸ inferInstance
  haveI : rB.IsIrreducible := irred_of_comp rB b'
  exact geometricImage iZero iInf deck hn table ex r b' b'Surj rB rank hl g gSurj
    label zeroGross deckInfSurj degree rigid

end Kummer
end Suzuki.GrossMonodromy
