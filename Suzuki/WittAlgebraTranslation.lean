/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebraLift

/-! Adding a polynomial AS-Witt coboundary to a phase gives an algebra
isomorphism. Both inverse maps are constructed from universal Witt
solutions, so the change respects the full Witt carry.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittTranslationForward (f b : W₂ A) :
    WittAlgebra (f + W₂.artinSchreier b) →ₐ[A] WittAlgebra f :=
  wittLift (f + W₂.artinSchreier b)
    (wittUniversal f + W₂.map (algebraMap A (WittAlgebra f)) b)
    (by rw [map_add, wittUniversal_equation, ← W₂.map_artinSchreier, ← map_add])

noncomputable def wittTranslationBackward (f b : W₂ A) :
    WittAlgebra f →ₐ[A] WittAlgebra (f + W₂.artinSchreier b) :=
  wittLift f
    (wittUniversal (f + W₂.artinSchreier b) -
      W₂.map (algebraMap A (WittAlgebra (f + W₂.artinSchreier b))) b)
    (by rw [map_sub, wittUniversal_equation, ← W₂.map_artinSchreier, map_add, add_sub_cancel_right])

theorem wittTranslationForward_universal (f b : W₂ A) :
    W₂.map (wittTranslationForward f b).toRingHom (wittUniversal (f + W₂.artinSchreier b)) =
      wittUniversal f + W₂.map (algebraMap A (WittAlgebra f)) b :=
  wittLift_universal _ _ _

theorem wittTranslationBackward_universal (f b : W₂ A) :
    W₂.map (wittTranslationBackward f b).toRingHom (wittUniversal f) =
      wittUniversal (f + W₂.artinSchreier b) -
        W₂.map (algebraMap A (WittAlgebra (f + W₂.artinSchreier b))) b :=
  wittLift_universal _ _ _

noncomputable def wittTranslationEquiv (f b : W₂ A) :
    WittAlgebra (f + W₂.artinSchreier b) ≃ₐ[A] WittAlgebra f := by
  refine AlgEquiv.ofAlgHom (wittTranslationForward f b) (wittTranslationBackward f b) ?_ ?_
  · apply wittAlgebra_hom_ext_universal f
    change W₂.map ((wittTranslationForward f b).toRingHom.comp (wittTranslationBackward f b).toRingHom)
      (wittUniversal f) = W₂.map (RingHom.id _) (wittUniversal f)
    rw [← W₂.map_comp, W₂.map_id, wittTranslationBackward_universal, map_sub,
      wittTranslationForward_universal, W₂.map_algebraMap, add_sub_cancel_right]
  · apply wittAlgebra_hom_ext_universal (f + W₂.artinSchreier b)
    change W₂.map ((wittTranslationBackward f b).toRingHom.comp (wittTranslationForward f b).toRingHom)
      (wittUniversal (f + W₂.artinSchreier b)) = W₂.map (RingHom.id _) (wittUniversal (f + W₂.artinSchreier b))
    rw [← W₂.map_comp, W₂.map_id, wittTranslationForward_universal, map_add,
      wittTranslationBackward_universal, W₂.map_algebraMap, sub_add_cancel]

theorem wittTranslationEquiv_universal (f b : W₂ A) :
    W₂.map (wittTranslationEquiv f b).toRingHom (wittUniversal (f + W₂.artinSchreier b)) =
      wittUniversal f + W₂.map (algebraMap A (WittAlgebra f)) b :=
  wittTranslationForward_universal f b

noncomputable def wittCoboundaryForward (f g b : W₂ A) (h : f = g + W₂.artinSchreier b) :
    WittAlgebra f →ₐ[A] WittAlgebra g :=
  wittLift f (wittUniversal g + W₂.map (algebraMap A (WittAlgebra g)) b)
    (by rw [map_add, wittUniversal_equation, ← W₂.map_artinSchreier, ← map_add, ← h])

noncomputable def wittCoboundaryBackward (f g b : W₂ A) (h : f = g + W₂.artinSchreier b) :
    WittAlgebra g →ₐ[A] WittAlgebra f :=
  wittLift g (wittUniversal f - W₂.map (algebraMap A (WittAlgebra f)) b)
    (by
      rw [map_sub, wittUniversal_equation, ← W₂.map_artinSchreier, ← map_sub,
        show f - W₂.artinSchreier b = g by rw [h, add_sub_cancel_right]])

theorem wittCoboundaryForward_universal (f g b : W₂ A) (h : f = g + W₂.artinSchreier b) :
    W₂.map (wittCoboundaryForward f g b h).toRingHom (wittUniversal f) =
      wittUniversal g + W₂.map (algebraMap A (WittAlgebra g)) b := wittLift_universal _ _ _

theorem wittCoboundaryBackward_universal (f g b : W₂ A) (h : f = g + W₂.artinSchreier b) :
    W₂.map (wittCoboundaryBackward f g b h).toRingHom (wittUniversal g) =
      wittUniversal f - W₂.map (algebraMap A (WittAlgebra f)) b := wittLift_universal _ _ _

noncomputable def wittCoboundaryEquiv (f g b : W₂ A) (h : f = g + W₂.artinSchreier b) :
    WittAlgebra f ≃ₐ[A] WittAlgebra g := by
  refine AlgEquiv.ofAlgHom (wittCoboundaryForward f g b h) (wittCoboundaryBackward f g b h) ?_ ?_
  · apply wittAlgebra_hom_ext_universal g
    change W₂.map ((wittCoboundaryForward f g b h).toRingHom.comp (wittCoboundaryBackward f g b h).toRingHom)
      (wittUniversal g) = W₂.map (RingHom.id _) (wittUniversal g)
    rw [← W₂.map_comp, W₂.map_id, wittCoboundaryBackward_universal, map_sub,
      wittCoboundaryForward_universal, W₂.map_algebraMap, add_sub_cancel_right]
  · apply wittAlgebra_hom_ext_universal f
    change W₂.map ((wittCoboundaryBackward f g b h).toRingHom.comp (wittCoboundaryForward f g b h).toRingHom)
      (wittUniversal f) = W₂.map (RingHom.id _) (wittUniversal f)
    rw [← W₂.map_comp, W₂.map_id, wittCoboundaryForward_universal, map_add,
      wittCoboundaryBackward_universal, W₂.map_algebraMap, sub_add_cancel]

end Suzuki
