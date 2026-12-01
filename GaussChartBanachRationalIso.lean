/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidEtaleSite

/-! Changing the target by an isomorphism of complete Tate pairs
preserves the rational-map condition, including the integral subring. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open CategoryTheory ValuationSpectrum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def pairIsoRingEquiv {A B : TatePair} (e : A ≅ B) : A.ring ≃+* B.ring :=
  RingEquiv.ofRingHom e.hom.map e.inv.map (congrArg Hom.map e.inv_hom_id) (congrArg Hom.map e.hom_inv_id)

theorem pairIso_map_plus {A B : TatePair} (e : A ≅ B) : A.plus.map e.hom.map = B.plus := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact e.hom.integral _ hx
  · intro x hx
    exact ⟨e.inv.map x,e.inv.integral _ hx,RingHom.congr_fun (congrArg Hom.map e.inv_hom_id) x⟩

theorem rationalMap_comp_iso {A B C : TatePair} {f : A ⟶ B} (hf : RationalMap f) (e : B ≅ C) :
    RationalMap (f ≫ e.hom) := by
  obtain ⟨d,t,ct,ct',sq,hplus⟩ := hf
  refine ⟨d,t.trans (pairIsoRingEquiv e),e.hom.cont.comp ct,ct'.comp e.inv.cont,?_,?_⟩
  · exact congrArg e.hom.map.comp sq
  · change (rationalPlus A d).map (e.hom.map.comp t.toRingHom) = C.plus
    rw [← Subring.map_map,hplus,pairIso_map_plus]

end Katz.Affinoid.TatePair
