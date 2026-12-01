/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteBoundaryCharacter
import ReeFourierGrossStalk

/-! Deduce the comparison on the filled curve from finite-cover base change
on the Cartesian open and the compact-support localization sequence. -/
noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory Limits AlgebraicGeometry Ladic Katz.GaussChartSpecialization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private def restrictPair {V₀ V P : Scheme} (i : V₀ ⟶ V) (j : V ⟶ P)
    (a₀ : V₀ ≅ V₀) (a : CompactPairAut j)
    (h : a₀.hom ≫ i = i ≫ a.affine.hom) : CompactPairAut (i ≫ j) where
  affine := a₀
  proper := a.proper
  square := by rw [← Category.assoc, h, Category.assoc, a.square, Category.assoc]

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E]

/-- Geometric-point base change for compact supports and a finite deck
character. All actions compared here are on the Cartesian open. The two
deck transformations fix its projection to the geometric point. Their
pullbacks commute since their canonical lifts come from an abelian deck
group. See SGA 4 XVII §5, Stacks 0GK0, and Bhatt–Scholze §6. -/
structure OpenCoverCharacterBaseChange : Prop where
  compare :
    ∀ {K F R : Type} [Field K] [IsAlgClosed K] [NeZero (ℓ : K)]
      [Field F] [NeZero (ℓ : F)] [CommRing R] [Algebra F R] [Algebra.FiniteType F R]
      {X Xplus : Scheme} (j : X ⟶ Xplus) [IsOpenImmersion j] (p : Xplus ⟶ Spec (.of R))
      (c : ProetaleCompactification p) (U : X.ProEt) [IsFinite U.hom] [Etale U.hom]
      (deck : OriginalFourierCoverGroup →* Aut U) (χ : OriginalFourierCoverGroup →* Eˣ),
      (↑(χ sign) : E) = -1 →
      (b : Spec (.of K) ⟶ Spec (.of R)) → {W P : Scheme} →
      (u : W ⟶ U.left) → (j₀ : W ⟶ P) → [IsOpenImmersion j₀] →
      (p₀ : P ⟶ Spec (.of K)) → [IsProper p₀] →
      IsPullback u (j₀ ≫ p₀) (U.hom ≫ j ≫ p) b →
      (r t : CompactPairAut j₀) →
      r.affine.hom ≫ u = u ≫ (deck sign).inv.left →
      t.affine.hom ≫ u = u ≫ (deck cubic).inv.left →
      r.affine.hom ≫ j₀ ≫ p₀ = j₀ ≫ p₀ → t.affine.hom ≫ j₀ ≫ p₀ = j₀ ≫ p₀ →
      let C := relativeCharacter E j p c deck χ
      let S := Suzuki.pointSections E b
      (∀ x, compactHOneAction E r (compactHOneAction E t x) =
        compactHOneAction E t (compactHOneAction E r x)) ∧
      ∃ e : S.obj C ≃ₗ[E] pairCharacter E j₀ r t (↑(χ cubic)⁻¹ : E),
        ∀ (σ : Spec (.of K) ≅ Spec (.of K)) (hb : σ.hom ≫ b = b) (a : CompactPairAut j₀),
          a.affine.hom ≫ u = u → a.proper.hom ≫ p₀ = p₀ ≫ σ.hom → ∀ x,
          (e (((Suzuki.pointSectionsAction E b σ.hom hb).app C) x) : CompactHOne E j₀) =
            compactHOneAction E a (e x : CompactHOne E j₀)

/-- The open/closed compact-support exact sequence for a finite complement
over an algebraically closed field. Its boundary term in degree zero is
the functions on the geometric points and its degree-one term vanishes.
The maps commute with pair automorphisms. An automorphism fixing the
boundary acts identically on its functions. -/
structure FiniteBoundaryLocalization : Prop where
  exactSequence :
    ∀ {K : Type} [Field K] [IsAlgClosed K] [NeZero (ℓ : K)]
      {W V P Z : Scheme} (i : W ⟶ V) [IsOpenImmersion i] (j : V ⟶ P)
      [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
      (z : Z ⟶ V) [IsClosedImmersion z], IsFinite (z ≫ j ≫ p) →
      Set.range z = (Set.range i)ᶜ →
      ∃ (δ : (Z → E) →ₗ[E] CompactHOne E (i ≫ j))
        (f : CompactHOne E (i ≫ j) →ₗ[E] CompactHOne E j),
        LinearMap.range δ = LinearMap.ker f ∧ Function.Surjective f ∧
        ∀ (a₀ : W ≅ W) (a : CompactPairAut j) (h : a₀.hom ≫ i = i ≫ a.affine.hom),
          (∀ x, f (compactHOneAction E (restrictPair i j a₀ a h) x) = compactHOneAction E a (f x)) ∧
          (z ≫ a.affine.hom = z → ∀ y, compactHOneAction E (restrictPair i j a₀ a h) (δ y) = δ y)

theorem relativeProductCompactBaseChange (bc : OpenCoverCharacterBaseChange ℓ E)
    (loc : FiniteBoundaryLocalization ℓ E) : RelativeProductCompactBaseChange ℓ E where
  compare := by
    letI : CharZero E := ⟨fun a b hab => Nat.cast_injective (R := ℚ_[ℓ]) ((algebraMap ℚ_[ℓ] E).injective (by simpa using hab))⟩
    intro K F R _ _ _ _ _ _ _ _ X Xplus j _ p c U _ _ deck χ hs b W V P Z u i _ jv _ pv _
      cart z _ finite complement r₀ t₀ r t hr ht du dt br bt fixed
    let jr := restrictPair i jv r₀ r hr
    let jt := restrictPair i jv t₀ t ht
    have cart' : IsPullback u ((i ≫ jv) ≫ pv) (U.hom ≫ j ≫ p) b := by
      simpa only [Category.assoc] using cart
    obtain ⟨comm, ⟨e, equivar⟩⟩ := bc.compare (F := F) j p c U deck χ hs b u (i ≫ jv) pv cart' jr jt
      du dt (by simpa only [jr, restrictPair, Category.assoc] using br) (by simpa only [jt, restrictPair, Category.assoc] using bt)
    obtain ⟨δ,f,exactAtOpen,onto,natural⟩ := loc.exactSequence i jv pv z finite complement
    obtain ⟨fs, fixes⟩ := natural r₀ r hr
    obtain ⟨ft, _⟩ := natural t₀ t ht
    obtain ⟨fill, hfill⟩ := Katz.FiniteBoundary.fillingEquiv δ f exactAtOpen onto
      (compactHOneAction E jr) (compactHOneAction E jt) (compactHOneAction E r)
      (compactHOneAction E t) (fixes fixed) fs ft comm (↑(χ cubic)⁻¹ : E)
    refine ⟨e.trans fill, ?_⟩
    intro σ hb a₀ a h hu hp x
    change (fill (e _) : CompactHOne E jv) = compactHOneAction E a (fill (e x))
    rw [hfill, hfill, equivar σ hb (restrictPair i jv a₀ a h) hu hp]
    exact (natural a₀ a h).1 _

end Ree.FourierGrossStalk
