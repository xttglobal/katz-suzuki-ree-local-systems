/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Algebra.UniformRing

/-! Two dense uniform ring embeddings of isomorphic source rings
determine a ring equivalence of their complete targets. The extension
retains the original embeddings on every source element. -/
noncomputable section
namespace Ladic
open Topology
set_option autoImplicit false
universe u v w z
variable {R : Type u} {S : Type v} {C : Type w} {D : Type z}
  [CommRing R] [CommRing S] [CommRing C] [CommRing D]
  [UniformSpace R] [UniformSpace S] [UniformSpace C] [UniformSpace D]
  [IsTopologicalRing C] [IsTopologicalRing D]
  [CompleteSpace C] [CompleteSpace D] [T2Space C] [T2Space D]
  (f : R →+* C) (g : S →+* D)
  (hf : IsUniformInducing f) (hg : IsUniformInducing g)
  (hd : DenseRange f) (he : DenseRange g)
  (e : R ≃+* S) (hu : UniformContinuous e) (hv : UniformContinuous e.symm)

def denseUniformRingForward : C →+* D :=
  IsDenseInducing.extendRingHom (i := f) (f := g.comp e.toRingHom)
    hf hd (hg.uniformContinuous.comp hu)

theorem denseUniformRingForward_source (r : R) :
    denseUniformRingForward f g hf hg hd e hu (f r) = g (e r) :=
  IsDenseInducing.extend_eq (hf.isDenseInducing hd)
    (hg.uniformContinuous.comp hu).continuous r

def denseUniformRingCompletionEquiv : C ≃+* D := by
  let F : C →+* D := denseUniformRingForward f g hf hg hd e hu
  let G : D →+* C := denseUniformRingForward g f hg hf he e.symm hv
  have hF : Continuous F :=
    (uniformContinuous_uniformly_extend hf hd (hg.uniformContinuous.comp hu)).continuous
  have hG : Continuous G :=
    (uniformContinuous_uniformly_extend hg he (hf.uniformContinuous.comp hv)).continuous
  have hGF : G.comp F = RingHom.id C := by
    apply RingHom.ext
    intro x
    refine hd.induction_on x (isClosed_eq (hG.comp hF) continuous_id) (fun r => ?_)
    change G (F (f r)) = f r
    rw [denseUniformRingForward_source f g hf hg hd e hu,
      denseUniformRingForward_source g f hg hf he e.symm hv, e.symm_apply_apply]
  have hFG : F.comp G = RingHom.id D := by
    apply RingHom.ext
    intro x
    refine he.induction_on x (isClosed_eq (hF.comp hG) continuous_id) (fun s => ?_)
    change F (G (g s)) = g s
    rw [denseUniformRingForward_source g f hg hf he e.symm hv,
      denseUniformRingForward_source f g hf hg hd e hu, e.apply_symm_apply]
  exact RingEquiv.ofRingHom F G hFG hGF

theorem denseUniformRingCompletionEquiv_source (r : R) :
    denseUniformRingCompletionEquiv f g hf hg hd he e hu hv (f r) = g (e r) :=
  denseUniformRingForward_source f g hf hg hd e hu r

end Ladic
