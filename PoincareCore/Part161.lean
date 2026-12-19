/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part155
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function IsManifold
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem qts
    {f : S1 -> S2} (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f)
    (hfi : Injective f) (hfd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) f q)) :
    ∃ e₀ e₁ : OpenPartialHomeomorph E2 S2,
      closedBall 0 1 ⊆ e₀.source ∧ closedBall 0 1 ⊆ e₁.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e₀ e₀.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e₀.symm e₀.target ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e₁ e₁.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e₁.symm e₁.target ∧
      e₀ '' sphere (0 : E2) 1 = range f ∧
      e₁ '' sphere (0 : E2) 1 = range f ∧
      e₁ '' closedBall 0 1 = (e₀ '' ball 0 1)ᶜ ∧
      Disjoint (e₀ '' ball 0 1) (e₁ '' ball 0 1) ∧
      e₀ '' closedBall 0 1 ∪ e₁ '' closedBall 0 1 = univ ∧
      e₀ '' closedBall 0 1 ∩ e₁ '' closedBall 0 1 = range f := by
  obtain ⟨p, hp⟩ := zHt hf
  obtain ⟨A, fq⟩ := fqG
    (stereographic' 2 p ∘ f)
    (zHu hf hfi hfd hp)
  obtain ⟨e₀, e₁, _, a5d⟩ :=
    zHa hp A fq
  exact ⟨e₀, e₁, a5d⟩
end Poincare.Manifold.kG
end
end
