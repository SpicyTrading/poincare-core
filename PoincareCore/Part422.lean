/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part418
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}}
private local instance (G : ab9 V (acV ⊤)) :
    TopologicalSpace G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance (G : ab9 V (acV ⊤)) :
    ChartedSpace E3 G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance (G : ab9 V (acV ⊤)) :
    IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQf
    (P : alX.{u}) (S : afB.{u})
    (G : ab9 V (acV ⊤))
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {kappa : ℝ} (aaS : 0 < kappa)
    (hnc : cCy G.limit kappa) :
    letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
    let K : oz 3 G.limit.rS.carrier :=
      (exB P.m04 G.limit kappa aaS hnc).certificate.solution
    ∀ _N : gCy K 0 S.setup.epsilon,
      ∀ᶠ k in atTop,
        ∃ ht : (V.base (G.subsequence k)).1 ∈ (V.flow (G.subsequence k)).interval,
          ajR (F (G.subsequence k))
            (V.base (G.subsequence k)).1
            ((R (G.subsequence k)).forward _ ht (V.base (G.subsequence k)).2)
            S.setup.epsilon S.setup.C := by
  letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  dsimp only
  intro N
  letI : TopologicalSpace N.reference := N.imx
  letI : ChartedSpace E3 N.reference := N.imy
  letI : IsManifold (𝓡 3) ∞ N.reference := N.imA
  letI : CompactSpace N.reference := isCompact_univ_iff.mp N.lCm
  let C : r6 3 N.reference 2 :=
    fun y v => N.scale * (G.limit.flow.metric 0).inner (N.identification y)
      (mfderiv (𝓡 3) (𝓡 3) N.identification y (v 0))
      (mfderiv (𝓡 3) (𝓡 3) N.identification y (v 1))
  have hC : vX C :=
    (rH.fUG
      (G.limit.flow.metric 0) N.identification.contMDiff).const_mul N.scale
  have hold : ∃ b : ℝ, b < S.setup.epsilon ^ 2 ∧ ∀ x : N.reference,
      aYV N.dS2 N.fjN C
        (Nat.floor S.setup.epsilon⁻¹) x ≤ b := by
    obtain ⟨b, hb, hbound⟩ := N.comparison
    refine ⟨b, hb, ?_⟩
    intro x
    rw [xQg N.fjN hC]
    exact hbound x
  obtain ⟨bound, hbound, acM⟩ := xQh P G N.compact
    N.dS2 N.fjN N.identification.contMDiff
    N.scale (Nat.floor S.setup.epsilon⁻¹) hold
  filter_upwards [acM, jVs G N.compact]
    with k hk kL
  have hzero : 0 ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have ht : (V.base (G.subsequence k)).1 ∈ (V.flow (G.subsequence k)).interval :=
    ((V.flow (G.subsequence k)).aXf _).mp
      ⟨by simpa only [zero_div, add_zero] using
        (G.embedding k).forward 0 hzero G.limit.base⟩
  have ht0 : (V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k) ∈
      (V.flow (G.subsequence k)).interval := by
    simpa only [zero_div, add_zero] using ht
  let f := cCx (G.embedding k) (G.exhaustion.ak0 k)
    (R (G.subsequence k)) 0 hzero ht0
  have hsource : f.source = univ :=
    (ddH (G.embedding k) (G.exhaustion.ak0 k)
      (R (G.subsequence k)) 0 hzero ht0).trans kL
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    contMDiffOn_univ.mp (hsource ▸ f.contMDiffOn_toFun)
  have bb3 : fYH (G.embedding k) N.identification 0 hzero
      N.scale = (fun y v => (N.scale * V.scale (G.subsequence k)) *
        bax
          ((F (G.subsequence k)).metric
            ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
          (f ∘ N.identification) y v) := by
    funext y v
    unfold fYH bax
    rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (N.identification.contMDiff.mdifferentiableAt (by simp))]
    rw [mul_assoc]
    exact congrArg (N.scale * ·)
      (jU4 (G.embedding k) (G.exhaustion.ak0 k)
        (R (G.subsequence k)) 0 hzero ht0 (kL ▸ mem_univ (N.identification y))
        (mfderiv (𝓡 3) (𝓡 3) N.identification y (v 0))
        (mfderiv (𝓡 3) (𝓡 3) N.identification y (v 1))).symm
  let fnL := xQi N
    ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    f hsource G.limit.base (V.scale (G.subsequence k))
    (V.aez (G.subsequence k)) ⟨bound, hbound, fun x => by
      rw [← bb3]
      exact hk x⟩
  have c2S : ajR (F (G.subsequence k))
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))
      (f G.limit.base) S.setup.epsilon S.setup.C :=
    ajR.round fnL (f.map_source (hsource ▸ mem_univ G.limit.base))
  have hbase : (G.embedding k).aaF 0 hzero G.limit.base = V.base (G.subsequence k) := by
    simpa only [abI.aaF, zero_div, add_zero] using
      G.ay7 k hzero
  have hpoint := gIG (G.embedding k)
    (G.exhaustion.ak0 k) (R (G.subsequence k)) 0 hzero ht0 G.limit.base
    (V.base (G.subsequence k)) ht hbase
  have a85 := congrArg
    (fun p : (t : ℝ) × ((F (G.subsequence k)).slice t).carrier =>
      ajR (F (G.subsequence k)) p.1 p.2 S.setup.epsilon S.setup.C) hpoint
  exact ⟨ht, a85.mp c2S⟩
end PoincareMT.je
end
