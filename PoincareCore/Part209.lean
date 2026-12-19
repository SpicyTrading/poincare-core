/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part201
import PoincareCore.Part205
local notation:max "Qa" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zTD
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {v : E3} (hv : ‖v‖ = 1) (ju : ∀ p, inner Real v (f p) = h p)
    (c : Real) (hc : ∀ p, h p = c -> mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (hne : (h ⁻¹' {c}).Nonempty) {R : Real} (hR : 0 < R) :
    ∃ p : S2, h p = c ∧ ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ x, inner Real v (D x) = inner Real v x) ∧
      (∀ x, inner Real v x = c -> D x = x) ∧
      (∃ K : Set E3, IsCompact K ∧ K ⊆ {x | |inner Real v x - c| ≤ R} ∧
        ∀ x ∉ K, D x = x) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p => D (f p)) ∧
      ∃ ε : Real, 0 < ε ∧ ε < R ∧
        ∃ T : OpenPartialHomeomorph (S1 × Real) S2,
          T.source = univ ×ˢ Ioo (-ε) ε ∧
          Qa Iprod (𝓡 2) ∞ T T.source ∧
          Qa (𝓡 2) Iprod ∞ T.symm T.target ∧
          range (fun q : S1 => T (q, 0)) = connectedComponentIn (h ⁻¹' {c}) p ∧
          ∃ γ : S1 -> Hemisphere.Plane v,
            _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ ∧
            (∀ q t, t ∈ Ioo (-ε) ε ->
              D (f (T (q, t))) = (c + t) • v + (γ q : E3)) ∧
            ∃ A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
              (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
              A '' sphere (0 : Hemisphere.Plane v) 1 = range γ ∧
              ((fun x : Hemisphere.Plane v => c • v + (A x : E3)) '' closedBall 0 1) ∩
                range (fun p => D (f p)) =
                  (fun p => D (f p)) '' range (fun q : S1 => T (q, 0)) ∧
              ∃ a : Real, 0 < a ∧ a < ε / 4 ∧ a < R / 4 ∧
                ∃ s : Real, ∃ hs : 0 < s, s < a / 8 ∧
                ∃ ap9 apw : OpenPartialHomeomorph E2 S2,
                  closedBall 0 1 ⊆ ap9.source ∧ closedBall 0 1 ⊆ apw.source ∧
                  Qa (𝓡 2) (𝓡 2) ∞ ap9 ap9.source ∧
                  Qa (𝓡 2) (𝓡 2) ∞ ap9.symm ap9.target ∧
                  Qa (𝓡 2) (𝓡 2) ∞ apw apw.source ∧
                  Qa (𝓡 2) (𝓡 2) ∞ apw.symm apw.target ∧
                  Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1) ∧
                  ap9 '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, -a)) ∧
                  apw '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, a)) ∧
                  ap9 '' closedBall 0 1 ∪ T '' (univ ×ˢ Icc (-a) a) ∪
                    apw '' closedBall 0 1 = univ ∧
                  T '' (univ ×ˢ Icc (-a) a) =
                    (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ ∧
                  ∃ aWH aWI : OpenPartialHomeomorph E2 S2,
                    closedBall 0 1 ⊆ aWH.source ∧ closedBall 0 1 ⊆ aWI.source ∧
                    Qa (𝓡 2) (𝓡 2) ∞ aWH aWH.source ∧
                    Qa (𝓡 2) (𝓡 2) ∞ aWH.symm aWH.target ∧
                    Qa (𝓡 2) (𝓡 2) ∞ aWI aWI.source ∧
                    Qa (𝓡 2) (𝓡 2) ∞ aWI.symm aWI.target ∧
                    aWH '' closedBall 0 1 = (ap9 '' ball 0 1)ᶜ ∧
                    aWH '' ball 0 1 = (ap9 '' closedBall 0 1)ᶜ ∧
                    aWI '' closedBall 0 1 = (apw '' ball 0 1)ᶜ ∧
                    aWI '' ball 0 1 = (apw '' closedBall 0 1)ᶜ ∧
                    ∃ aKt aKs : E2 -> E3,
                      ContDiff Real ∞ aKt ∧ ContDiff Real ∞ aKs ∧
                      Injective aKt ∧ Injective aKs ∧
                      (∀ x, Injective (fderiv Real aKt x)) ∧
                      (∀ x, Injective (fderiv Real aKs x)) ∧
                      (∀ x, |inner Real v (aKt x) - (c - a)| < a / 2) ∧
                      (∀ x, |inner Real v (aKs x) - (c + a)| < a / 2) ∧
                      aKt '' closedBall (0 : E2) 1 =
                        Poincare.Geometry.Euclidean.agE hv (c - a) s hs.ne' A ''
                          ((fun p : S2 => aKu v p • (p : E3)) ''
                            {p : S2 | 0 ≤ inner Real v (p : E3)}) ∧
                      aKs '' closedBall (0 : E2) 1 =
                        Poincare.Geometry.Euclidean.agE hv (c + a) (-s)
                          (neg_ne_zero.mpr hs.ne') A ''
                          ((fun p : S2 => aKu v p • (p : E3)) ''
                            {p : S2 | 0 ≤ inner Real v (p : E3)}) ∧
                      ∃ ayM ay8 : S2 -> E3,
                        _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ayM ∧
                        _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ay8 ∧
                        Disjoint (range ayM) (range ay8) ∧
                        (∀ x ∈ closedBall 0 1, ayM (aWH x) = aKt x) ∧
                        (∀ x ∈ closedBall 0 1, ay8 (aWI x) = aKs x) ∧
                        (∀ y ∈ ap9 '' closedBall 0 1, ayM y = D (f y)) ∧
                        (∀ y ∈ apw '' closedBall 0 1, ay8 y = D (f y)) ∧
                        range ayM = aKt '' closedBall 0 1 ∪
                          (fun p => D (f p)) '' (ap9 '' closedBall 0 1) ∧
                        range ay8 = aKs '' closedBall 0 1 ∪
                          (fun p => D (f p)) '' (apw '' closedBall 0 1) ∧
                        (∀ t ∈ Icc (-(2 * a)) (2 * a),
                          ((fun x : Hemisphere.Plane v => (c + t) • v + (A x : E3)) ''
                            closedBall 0 1) ∩ range (fun p => D (f p)) =
                              (fun p => D (f p)) '' range (fun q : S1 => T (q, t))) := by
  obtain ⟨p, hp, D, axY, eYR, mv8, hDf,
    ε, hε, hεR, T, hsource, hT, hTi, hcenter,
    γ, hγ, a6w, A, fq, a8f⟩ :=
    zTh hf hh hv ju c hc hne hR
  obtain ⟨a, ha, haε, bd8⟩ := zSB
    hDf hv c hε T hT hTi hsource γ hγ a6w A fq a8f
  exact ⟨p, hp, D, axY, eYR, mv8, hDf,
    ε, hε, hεR, T, hsource, hT, hTi, hcenter,
    γ, hγ, a6w, A, fq, a8f, a, ha, haε, by linarith, bd8⟩
end Poincare.Manifold.kG
end
end
