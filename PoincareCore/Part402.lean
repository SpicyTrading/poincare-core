/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import PoincareCore.Part394
import PoincareCore.Part396
import PoincareCore.Part397
import PoincareCore.Part395
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => IsCompact
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => DecidableEq
local notation:max "Qm" => PartialDiffeomorph
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => BorelSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
theorem vGb
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) (W : G.Horizontal x)
    {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt τ)) (V : G.Horizontal (P.adZ.curve s)) :
    bAC G P.adZ (bTq jo j5 P W)
      s V = 0 := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qd (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let S := Real.sqrt τ
  have hS : 0 < S := Real.sqrt_pos.mpr P.path.ad4
  have hC : nU 0 τ = Icc 0 S := by
    simp only [nU, Real.sqrt_zero, S]
  have hbase : G.e9.rW x = T := by
    simpa only [ald.rW, sub_zero] using P.path.a0H
  have akt : (Z, S) ∈ aXj G T x := by
    refine Or.inr ⟨hS, y, ?_⟩
    rw [show S ^ 2 = τ from Real.sq_sqrt P.path.ad4.le]
    exact ⟨P⟩
  obtain ⟨U, hU, hZU, ajU, hsm⟩ :=
    gAo jo j5 hbase hS akt
  obtain ⟨b, N, hN, hZN, hNU, l, r, h0l, hls, hsr, hrS, iJ, β, hβ, hrec, lB⟩ :=
    vFS hU hZU hs.1 hs.2.le
      (fun z : G.Horizontal x × ℝ => aNV G T x z.1 z.2) hsm
  have hsr' : s < r := lv8 hs.1.le hs.2 iJ
  have hlr : l < r := hls.trans hsr'
  have hsub : Icc l r ⊆ Icc 0 S := Icc_subset_Icc h0l.le hrS
  have bPB : Icc l r ⊆ nU 0 τ := by rwa [hC]
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  let F := Classical.choice (cmy b v8)
  let x₀ := (β (Z, s)).2
  have fQA (A : G.Horizontal x) (hA : A ∈ N) :
      Qj (𝓘(ℝ, ℝ)) (gI n) ∞ (fun t => β (A, t)) (Icc l r) :=
    hβ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ ht => ⟨hA, ht⟩)
  have hcl (A : G.Horizontal x) (hA : A ∈ N) (t : ℝ) (ht : t ∈ Icc l r) :
      (β (A, t)).1.val = T - t ^ 2 :=
    (lB (A, t) ⟨hA, ht⟩).trans (gAp hbase (ajU ⟨hNU hA, hsub ht⟩))
  have dCy (t : ℝ) (ht : t ∈ Icc l r) :
      (G.jN.cylinder b).tol9 (β (Z, t)) = P.adZ.curve t :=
    (hrec (Z, t) ⟨hZN, ht⟩).trans (doD jo j5 P (bPB ht))
  let f : ℝ × G.Horizontal x → Qc ℝ (Fin n) := fun z => (β (z.2, z.1)).2.val
  have hf : ContDiffOn ℝ ∞ f (Icc l r ×ˢ N) := by
    have hval : ContMDiff (𝓡 n) (𝓡 n) ∞
        (Subtype.val : G.jN.wA b → Qc ℝ (Fin n)) :=
      contMDiff_subtype_val
    have hq := hval.comp_contMDiffOn (fun z hz => (hβ z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hq
    exact hq.contDiffOn.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun _ hz => ⟨hz.2, hz.1⟩)
  have htarget (t : ℝ) (_ht : t ∈ Icc l r) (A : G.Horizontal x) (_hA : A ∈ N) :
      f (t, A) ∈ (extChartAt (𝓡 n) x₀).target := by
    have heq : extChartAt (𝓡 n) x₀ (β (A, t)).2 = f (t, A) := by
      rw [extChartAt_coe]
      rfl
    rw [← heq]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  let Y : ℝ → Qc ℝ (Fin n) := fun t => fderiv ℝ (fun A => f (t, A)) Z W
  have aaL (t : ℝ) (ht : t ∈ Icc l r) :
      HEq ((bTq jo j5 P W).field t)
        ((G.jN.metric b).abS (β (Z, t)).1 (β (Z, t)).2 (Y t)) := by
    have hp : Qj (𝓘(ℝ, G.Horizontal x)) (gI n) ∞
        (fun A => β (A, t)) N :=
      hβ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hA => ⟨hA, ht⟩)
    have hg : (fun A => aNV G T x A t) =ᶠ[𝓝 Z]
        (fun A => (G.jN.cylinder b).tol9 (β (A, t))) := by
      filter_upwards [hN.mem_nhds hZN] with A hA
      exact (hrec (A, t) ⟨hA, ht⟩).symm
    have hd := gz9 b
      ((hp.contMDiffAt (hN.mem_nhds hZN)).mdifferentiableAt (by simp)) hg W
    exact (ijm jo j5 P W (bPB ht)).trans hd
  obtain ⟨w, hw⟩ := fQd b (β := fun t => β (Z, t))
    (s := s) (dCy s ⟨hls.le, hsr'.le⟩) V
  rw [vDv P.adZ b v8 hscalar F jo x₀
    hlr bPB (fQA Z hZN) dCy (hcl Z hZN)
    (bTq jo j5 P W) Y aaL ⟨hls.le, hsr'.le⟩ w hw]
  apply vDw F.flow T x₀ jo (uniqueDiffOn_Icc hlr)
    (fun t ht => by rw [← hcl Z hZN t ht]; exact (β (Z, t)).1.property)
    hN f hf htarget ⟨hls.le, hsr'.le⟩ (Icc_mem_nhds hls hsr') hZN W _ w
  intro A hA
  exact vF1 jo j5 hS
    (ajU ⟨hNU hA, hS.le, le_rfl⟩) b F x₀ hlr hsub (fQA A hA)
    (fun t ht => hrec (A, t) ⟨hA, ht⟩) (hcl A hA) ⟨hls, hsr'⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M04 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qg E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qi (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
theorem xQW
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (a : ℝ) (hsec : ∀ x : G.limit.rS.carrier,
      ∀ u v : TangentSpace (𝓡 3) x,
        aO.afl (G.limit.flow.metric 0) x u v →
          a < (G.limit.flow.connection 0).oH x u v)
    {eta : ℝ} (jh : 0 < eta) (q : G.limit.rS.carrier) :
    ∃ W : Set G.limit.rS.carrier, W ∈ 𝓝 q ∧ ∀ᶠ k in atTop,
      let f := bll G F R k
      let g := M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      let D := M13.aol
        ((F (G.subsequence k)).connection
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      ∀ x ∈ W,
        (∀ u v : TangentSpace (𝓡 3) (f x),
          a * aj1 g (f x) u v ≤ D.jW (f x) u v u v) ∧
        6 * a ≤ D.aF (f x) ∧
        |D.aF (f x) - (G.limit.flow.connection 0).aF x| < eta := by
  let c := jVm q
  let f := bll G F R
  let g (k : ℕ) : RiemannianMetric 3
      ((F (G.subsequence k)).slice
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).carrier :=
    M13.ado ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
      (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let D (k : ℕ) : aO (g k) := M13.aol
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let h := fun k => c.symm.trans (f k)
  have hqc : c q ∈ c.target := mem_extChartAt_target q
  obtain ⟨K, hK, hqK, hKc⟩ := exists_compact_subset c.open_target hqc
  have himage : IsCompact (c.symm '' K) := hK.image_of_continuousOn
    (c.toOpenPartialHomeomorph.continuousOn_invFun.mono hKc)
  obtain ⟨j, hj⟩ := G.aoZ himage
  have hsource : ∀ᶠ k in atTop, K ⊆ (h k).source := by
    filter_upwards [eventually_ge_atTop j] with k hk x hx
    refine ⟨hKc hx, ?_⟩
    change c.symm x ∈ (bll G F R k).source
    rw [bll, ddH]
    exact G.exhaustion.avu hk (hj (mem_image_of_mem c.symm hx))
  have nQ (m : ℕ) : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (h k)))
      (iteratedFDeriv ℝ m ((G.limit.flow.metric 0).c7 c.symm)) atTop K :=
    pOF G P F R q m hK hKc
  have c15 := xQX D
    (G.limit.flow.connection 0) h c.symm hK hKc hsource (fun m _ => nQ m)
    a (fun x _ => hsec (c.symm x))
  have hscalar := jS7 D
    (G.limit.flow.connection 0) h c.symm hK hKc hsource (fun m _ => nQ m) jh
  let W := c.source ∩ c ⁻¹' K
  have hW : W ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds q)
    ((continuousAt_extChartAt q).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hqK))
  refine ⟨W, hW, ?_⟩
  filter_upwards [c15, hscalar] with k hk hs
  change ∀ x ∈ W,
    (∀ u v : TangentSpace (𝓡 3) (f k x),
      a * aj1 (g k) (f k x) u v ≤ (D k).jW (f k x) u v u v) ∧
    6 * a ≤ (D k).aF (f k x) ∧
    |(D k).aF (f k x) - (G.limit.flow.connection 0).aF x| < eta
  intro x hx
  have hpoint : h k (c x) = f k x := congrArg (f k) (c.toPartialEquiv.left_inv hx.1)
  have hp := hk (c x) hx.2
  have he := hs (c x) hx.2
  rw [hpoint] at hp he
  change |(D k).aF (f k x) -
    (G.limit.flow.connection 0).aF (c.toPartialEquiv.symm (c x))| < eta at he
  rw [c.toPartialEquiv.left_inv hx.1] at he
  exact ⟨hp.1, hp.2.2, he⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
noncomputable local instance afjZ : Qd (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afj0 : Qh ℝ (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afj1 : Qd Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afj2 : Qh ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
variable {X : Type v} [Qa X] [Qg E3 X]
  [Qi (𝓡 3) ∞ X]
noncomputable def fYH
    {H : uO.{u}} {C : l5.{u}}
    {origin Q : ℝ} {J : Set ℝ} {W : Set C.carrier}
    (e : abI H C origin Q J W)
    (i : X → C.carrier) (s : ℝ) (hs : s ∈ J) (c : ℝ) :
    r6 3 X 2 :=
  fun x v => c * e.abL s hs (i x)
    (mfderiv (𝓡 3) (𝓡 3) i x (v 0)) (mfderiv (𝓡 3) (𝓡 3) i x (v 1))
omit [Qi (𝓡 3) ∞ X] in
theorem xQY
    {H : uO.{u}} {C : l5.{u}}
    {origin Q : ℝ} {J : Set ℝ} {W : Set C.carrier}
    (e : abI H C origin Q J W) (hW : W = univ)
    {i : X → C.carrier} (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (s : ℝ) (hs : s ∈ J) (c : ℝ) :
    fYH e i s hs c =
      (fun x v => (c * Q) * (H.metric (origin + s / Q)).inner
        ((e.forward s hs ∘ i) x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ i) x (v 0))
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ i) x (v 1))) := by
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ (e.forward s hs) :=
    contMDiffOn_univ.mp (hW ▸ e.aa6 s hs)
  funext x v
  rw [mfderiv_comp x (he.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))]
  change c * (Q * _) = (c * Q) * _
  rw [mul_assoc]
  rfl
theorem pOB
    {H : uO.{u}} {C : l5.{u}}
    {origin Q : ℝ} {J : Set ℝ} {W : Set C.carrier}
    (e : abI H C origin Q J W) (hW : W = univ)
    {i : X → C.carrier} (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (s : ℝ) (hs : s ∈ J) (c : ℝ) :
    vX (fYH e i s hs c) := by
  rw [xQY e hW hi]
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ (e.forward s hs) :=
    contMDiffOn_univ.mp (hW ▸ e.aa6 s hs)
  exact (rH.fUG
    (H.metric (origin + s / Q)) (he.comp hi)).const_mul (c * Q)
omit [Qi (𝓡 3) ∞ X] in
theorem xQZ
    {J : Set ℝ} {L : akC.{u} J} {H : uO.{u}}
    {origin Q : ℝ} {I : Set ℝ} {W : Set L.rS.carrier}
    (e : abI H L.rS origin Q I W)
    (q : L.rS.carrier) (s c : ℝ) (hs : s ∈ I)
    {i : X → L.rS.carrier} {f : E3 → X} {x : E3}
    (hi : MDifferentiableAt (𝓡 3) (𝓡 3) i (f x))
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x)
    (hq : i (f x) ∈ (extChartAt (𝓡 3) q).source) (v : Fin 2 → E3) :
    iyh e q s c (i ∘ f) x (v 0) (v 1) =
      fYH e i s hs c (f x)
        (fun a => mfderiv (𝓡 3) (𝓡 3) f x (v a)) := by
  rw [pOA e q s c hs (hi.comp x hf) hq]
  rw [mfderiv_comp x hi hf]
  rfl
theorem xQ0
    {J : Set ℝ} {L : akC.{u} J} {H : uO.{u}}
    {origin Q : ℝ} {I : Set ℝ} {W : Set L.rS.carrier}
    (e : abI H L.rS origin Q I W) (hW : W = univ)
    (q : L.rS.carrier) (s c : ℝ) (hs : s ∈ I)
    {phi : E3 → L.rS.carrier} {U : Set E3} (hU : IsOpen U)
    (jw : Qj (𝓡 3) (𝓡 3) ∞ phi U)
    (hq : MapsTo phi U (extChartAt (𝓡 3) q).source) :
    ContDiffOn ℝ ∞ (iyh e q s c phi) U := by
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ (e.forward s hs) :=
    contMDiffOn_univ.mp (hW ▸ e.aa6 s hs)
  have hcomp : Qj (𝓡 3) (𝓡 3) ∞ (e.forward s hs ∘ phi) U :=
    he.comp_contMDiffOn jw
  have hg : ContDiffOn ℝ ∞ (fun x => (c * Q) •
      (H.metric (origin + s / Q)).c7 (e.forward s hs ∘ phi) x) U := by
    apply (ContinuousLinearMap.lsmul ℝ ℝ (E := Bilin) (c * Q)).contDiff.comp_contDiffOn
    intro x hx
    exact ((H.metric (origin + s / Q)).aii
      ((hcomp x hx).contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  apply hg.congr
  intro x hx
  ext v w
  have c9o := ((jw x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [pOA e q s c hs c9o (hq hx)]
  change c * (Q * _) = (c * Q) *
    (H.metric (origin + s / Q)).inner _
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ phi) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ phi) x w)
  rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) c9o, mul_assoc]
  rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private noncomputable def xPY
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier) (q : U) :
    Qm (𝓡 3) (𝓡 3) U C.carrier ∞ := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨q⟩
  have hi : Qj (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target x).mp
    apply contMDiffWithinAt_id.congr_of_mem _ hx
    intro y hy
    exact e.right_inv hy
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hi }
private noncomputable def xPZ
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier)
    (Φ : Qm (𝓡 3) (𝓡 3) E U ∞) (R : ℝ) :
    Qm (𝓡 3) (𝓡 3) E U ∞ := by
  let e := Φ.toOpenPartialHomeomorph.restrOpen (Metric.ball 0 R) Metric.isOpen_ball
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
    contMDiffOn_invFun := Φ.symm.contMDiffOn.mono inter_subset_left }
theorem xNX
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier) (q : U) :
    ∃ R : ℝ, 0 < R ∧ ∃ Φ : Qm (𝓡 3) (𝓡 3) E U ∞,
      Φ.source = Metric.ball 0 R ∧ Φ 0 = q ∧
      (∀ z ∈ Metric.ball 0 R,
        (Φ z).val = (extChartAt (𝓡 3) q.val).symm
          ((extChartAt (𝓡 3) q.val) q.val + z)) ∧
      ∀ z ∈ Metric.closedBall 0 R,
        (extChartAt (𝓡 3) q.val) q.val + z ∈ (extChartAt (𝓡 3) q.val).target ∧
          (extChartAt (𝓡 3) q.val).symm
            ((extChartAt (𝓡 3) q.val) q.val + z) ∈ U := by
  let c := jVm q.val
  let z0 : E := c q.val
  let i := xPY U q
  let raw := nD.fVL (c.symm.trans i.symm) z0
  have pOv : i.target = (U : Set C.carrier) :=
    U.openPartialHomeomorphSubtypeCoe_target ⟨q⟩
  have adx : (c.symm.trans i.symm).source =
      c.target ∩ c.symm ⁻¹' (U : Set C.carrier) := by
    change (c.symm.toOpenPartialHomeomorph.trans i.symm.toOpenPartialHomeomorph).source = _
    rw [OpenPartialHomeomorph.trans_source]
    change c.target ∩ c.symm ⁻¹' i.target = _
    rw [pOv]
  have hzero : (0 : E) ∈ raw.source := by
    rw [nD.lPL]
    rw [adx, add_zero]
    refine ⟨c.map_source (mem_extChartAt_source q.val), ?_⟩
    change c.symm (c q.val) ∈ U
    exact (c.left_inv (mem_extChartAt_source q.val)).symm ▸ q.property
  obtain ⟨R, hR, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (raw.open_source.mem_nhds hzero)
  let Φ := xPZ U raw R
  have hsource : Φ.source = Metric.ball 0 R :=
    inter_eq_right.mpr (Metric.ball_subset_closedBall.trans hclosed)
  have adr (z : E) (hz : z ∈ Metric.closedBall 0 R) :
      z0 + z ∈ c.target ∧ c.symm (z0 + z) ∈ U := by
    have h := (nD.lPL (c.symm.trans i.symm) z0 z).mp (hclosed hz)
    rwa [adx] at h
  have hmap (z : E) (hz : z ∈ Metric.ball 0 R) :
      (Φ z).val = c.symm (z0 + z) := by
    have hy : c.symm (z0 + z) ∈ i.target := by
      rw [pOv]
      exact (adr z (Metric.ball_subset_closedBall hz)).2
    exact i.right_inv hy
  refine ⟨R, hR, Φ, hsource, ?_, hmap, adr⟩
  apply Subtype.ext
  rw [hmap 0 (Metric.mem_ball_self hR)]
  change (extChartAt (𝓡 3) q.val).symm ((extChartAt (𝓡 3) q.val) q.val + 0) = q.val
  rw [add_zero]
  exact (extChartAt (𝓡 3) q.val).left_inv (mem_extChartAt_source q.val)
theorem xPX
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier) (q : U)
    {R : ℝ} (Φ : Qm (𝓡 3) (𝓡 3) E U ∞)
    (hsource : Φ.source = Metric.ball 0 R)
    (hmap : ∀ z ∈ Metric.ball 0 R,
      (Φ z).val = (extChartAt (𝓡 3) q.val).symm
        ((extChartAt (𝓡 3) q.val) q.val + z))
    {z : E} (hz : z ∈ Metric.ball 0 R)
    (htarget : (extChartAt (𝓡 3) q.val) q.val + z ∈ (extChartAt (𝓡 3) q.val).target) :
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (Φ z)).comp
        (mfderiv (𝓡 3) (𝓡 3) Φ z) =
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q.val).symm
        ((extChartAt (𝓡 3) q.val) q.val + z) := by
  let c := extChartAt (𝓡 3) q.val
  let a := nD.eT2 (𝕜 := ℝ) (c q.val)
  have heq : (fun y => (Φ y).val) =ᶠ[𝓝 z] (c.symm ∘ a) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact hmap y hy
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q.val).contMDiffAt
    ((isOpen_extChartAt_target q.val).mem_nhds htarget)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    (Φ.mdifferentiableAt (by simp) (hsource.symm ▸ hz))
  have ha := mfderiv_comp z hc (a.contMDiff.mdifferentiable (by simp) z)
  have bWy := nD.lOY (𝕜 := ℝ) (c q.val) z
  change mfderiv (𝓡 3) (𝓡 3) (fun y : E => c q.val + y) z =
    ContinuousLinearMap.id ℝ E at bWy
  rw [bWy] at ha
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun B => B v) (hd.symm.trans (heq.mfderiv_eq.trans ha))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance afhR : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afhS : Qg E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afhT : Qi (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xOW
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (t : ℝ) (ht : t ∈ J) (q : G.limit.rS.carrier) (m : ℕ)
    {K : Set E} (hK : Qe K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) :
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((ac3 ((F (G.subsequence k)).metric (cTw G t k))
          (V.scale (G.subsequence k)) (V.aez (G.subsequence k))).c7
            (exD G F R t k ∘ (extChartAt (𝓡 3) q).symm)))
      (iteratedFDeriv ℝ m ((G.limit.flow.metric t).c7
        (extChartAt (𝓡 3) q).symm)) atTop K := by
  let c := extChartAt (𝓡 3) q
  have hconv := (ix5 P G q t ht).aX1
    m K hK hKc
  have himage : Qe (c.symm '' K) := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm q).mono hKc)
  obtain ⟨j, hj⟩ := G.aoZ himage
  apply hconv.congr
  filter_upwards [eventually_ge_atTop j, pOj G t ht]
    with k hk hkeq x hx
  have oD : c.symm '' K ⊆ G.exhaustion.space k :=
    hj.trans (G.exhaustion.avu hk)
  let W := c.target ∩ c.symm ⁻¹' G.exhaustion.space k
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) (G.exhaustion.ak0 k)
  have hxW : x ∈ W := ⟨hKc hx, oD (mem_image_of_mem c.symm hx)⟩
  have heq : (fun y => ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ)
      (fun a b : Fin 3 => azQ (G.embedding k) q a b (t, y)))
      =ᶠ[𝓝 x] (ac3
        ((F (G.subsequence k)).metric (cTw G t k))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))).c7
          (exD G F R t k ∘ c.symm) := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    have yA := pOk (G.embedding k)
      (G.exhaustion.ak0 k) (R (G.subsequence k)) (dFl G t k)
      (fnK G t k) (iyd G t k)
      q y hy.1 hy.2
    have hcoeff : (ac3
        ((F (G.subsequence k)).metric (cTw G t k))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))).c7
          (exD G F R t k ∘ c.symm) y =
        fYy (G.embedding k) q (dFl G t k)
          (fnK G t k) y := by
      convert yA using 1
      ext v w
      rfl
    have xPc := l2g (G.embedding k)
      (G.exhaustion.ak0 k) q (dFl G t k)
      (fnK G t k) y hy.1 hy.2
    simpa only [hkeq] using xPc.trans hcoeff.symm
  exact (heq.iteratedFDeriv ℝ m).self_of_nhds
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {S : aew.{u}} {J : Set ℝ}
  (G : ab9 S J)
private local instance : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qg E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qi (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem l1X
    (P : alX.{u}) (t : ℝ) (ht : t ∈ J)
    (x : G.limit.rS.carrier) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ k : ℕ in atTop,
      t ∈ Icc (-G.exhaustion.time k) 0 ∧ x ∈ G.exhaustion.space k ∧
      ∀ hs : t ∈ Icc (-G.exhaustion.time k) 0,
        |(S.flow (G.subsequence k)).scalar ((G.embedding k).aaF t hs x) /
          S.scale (G.subsequence k) - (G.limit.flow.connection t).aF x| <
            epsilon := by
  classical
  let c := extChartAt (𝓡 3) x
  let p : E := c x
  have hp : p ∈ c.target := mem_extChartAt_target x
  have hpx : c.symm p = x := extChartAt_to_inv x
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := x))
  have hdomain : ∀ᶠ k in atTop,
      t ∈ Icc (-G.exhaustion.time k) 0 ∧ x ∈ G.exhaustion.space k := by
    filter_upwards [G.exhaustion.bJr {t} isCompact_singleton
      (singleton_subset_iff.mpr ht), eventually_ge_atTop j] with k hk hjk
    exact ⟨hk (mem_singleton t), G.exhaustion.avu hjk (hj (mem_singleton x))⟩
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ :=
    G.limit.carrier.bDa (G.limit.flow.metric t) x t p hp
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hreal : ∀ᶠ k in atTop,
      ∃ gd : Σ g : RiemannianMetric 3 E, aO g,
        ∀ᶠ y in 𝓝 p, ∀ a b : Fin 3,
          gd.1.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) =
            azQ (G.embedding k) x a b (t, y) := by
    filter_upwards [hdomain] with k hk
    obtain ⟨gk, Dk, Vk, dcz, eSE, _, heqk⟩ :=
      (G.embedding k).bDa (G.exhaustion.ak0 k)
        x hk.1 p ⟨hp, hpx.symm ▸ hk.2⟩
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds eSE) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have qO (r : ℕ) (_hr : r ≤ 2) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (gd k).1.inner y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)
        atTop (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)) := by
    erw [G.limit.carrier.bXw
      x _ t p g hg r a b]
    apply (pNF G P x isCompact_singleton
      (singleton_subset_iff.mpr ht) tendsto_id (fun _ => mem_singleton t)
      (mem_singleton t) hp (tendsto_const_nhds (x := (t, p))) r a b).congr'
    filter_upwards [hgd] with k hk
    have he : (fun y => (gd k).1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p]
          (fun y => azQ (G.embedding k) x a b (t, y)) :=
      hk.mono (fun y hy => hy a b)
    exact (he.iteratedFDeriv ℝ r).self_of_nhds.symm
  have hscalar := aO.wRJ
    (fun k => (gd k).2) D p (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis qO
  rw [G.limit.carrier.prX
    (G.limit.flow.metric t) (G.limit.flow.connection t) x t p hp g D hg, hpx] at hscalar
  have yJ := (Metric.tendsto_atTop.mp hscalar) epsilon hepsilon
  obtain ⟨N, hN⟩ := yJ
  filter_upwards [hdomain, hgd, eventually_ge_atTop N] with k hk hkg hkN
  refine ⟨hk.1, hk.2, ?_⟩
  intro hs
  have yA := ((G.embedding k).lMX
    (G.exhaustion.ak0 k) x hs p ⟨hp, hpx.symm ▸ hk.2⟩
    (gd k).1 (gd k).2 hkg).1
  rw [hpx] at yA
  rw [← yA]
  exact hN k hkN
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
variable {S : aew.{u}} {H : ENNReal}
  (G : ab9 S (acV H))
local instance : Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
local instance : Qg (Qc ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
local instance : Qi (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
local instance : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
local instance : SecondCountableTopology G.limit.carrier.carrier := G.limit.carrier.abd
theorem pNt
    (P : alX.{u})
    {aYd : Set ℝ} (bMF : Qe aYd) (hKJ : aYd ⊆ acV H)
    {dUW : Set G.limit.rS.carrier} (btX : Qe dUW)
    {B : ℝ} (hB : ∀ s ∈ aYd, ∀ x ∈ dUW,
      (G.limit.flow.connection s).iQ x < B) :
    ∀ᶠ k : ℕ in atTop,
      aYd ⊆ Icc (-G.exhaustion.time k) 0 ∧
      dUW ⊆ G.exhaustion.space k ∧
      ∀ s ∈ aYd, ∀ hs : s ∈ Icc (-G.exhaustion.time k) 0, ∀ x ∈ dUW,
        (S.flow (G.subsequence k)).aPX ((G.embedding k).aaF s hs x) /
          S.scale (G.subsequence k) < B := by
  classical
  obtain ⟨j, hj⟩ := G.aoZ btX
  have aR7 : ∀ᶠ k in atTop,
      aYd ⊆ Icc (-G.exhaustion.time k) 0 ∧ dUW ⊆ G.exhaustion.space k := by
    filter_upwards [G.exhaustion.bJr aYd bMF hKJ, eventually_ge_atTop j]
      with k htime hjk
    exact ⟨htime, hj.trans (G.exhaustion.avu hjk)⟩
  suffices hb : ∀ᶠ k : ℕ in atTop,
      ∀ s ∈ aYd, ∀ hs : s ∈ Icc (-G.exhaustion.time k) 0, ∀ x ∈ dUW,
        (S.flow (G.subsequence k)).aPX ((G.embedding k).aaF s hs x) /
          S.scale (G.subsequence k) < B by
    filter_upwards [aR7, hb] with k hc hk
    exact ⟨hc.1, hc.2, hk⟩
  by_contra hnot
  have hbad : ∀ N : ℕ, ∃ k ≥ N, ∃ s ∈ aYd,
      ∃ hs : s ∈ Icc (-G.exhaustion.time k) 0, ∃ x ∈ dUW,
        B ≤ (S.flow (G.subsequence k)).aPX
          ((G.embedding k).aaF s hs x) / S.scale (G.subsequence k) := by
    simpa only [eventually_atTop, not_exists, not_forall, Classical.not_imp, not_lt,
      exists_prop] using hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp aR7
  choose k hk s hs hvalid x hx aKA using fun m => hbad (max m N)
  have hindex : Tendsto k atTop atTop := tendsto_atTop_atTop.mpr (fun b =>
    ⟨b, fun m hm => hm.trans ((le_max_left m N).trans (hk m))⟩)
  have aeG (m : ℕ) : aYd ⊆ Icc (-G.exhaustion.time (k m)) 0 ∧
      dUW ⊆ G.exhaustion.space (k m) := hN (k m) ((le_max_right m N).trans (hk m))
  obtain ⟨p, hp, f, hf, hconv⟩ := (bMF.prod btX).tendsto_subseq
    (fun m => (show (s m, x m) ∈ aYd ×ˢ dUW from ⟨hs m, hx m⟩))
  let c := extChartAt (𝓡 3) p.2
  have ewL : c p.2 ∈ c.target := c.map_source (mem_extChartAt_source p.2)
  have hz : Tendsto (fun m => (s (f m), c (x (f m)))) atTop (𝓝 (p.1, c p.2)) :=
    (continuousAt_fst.prodMk ((continuousAt_extChartAt (I := 𝓡 3) p.2).comp
      continuousAt_snd)).tendsto.comp hconv
  have hn := xMK G P p.2 bMF hKJ
    (hindex.comp hf.tendsto_atTop) (fun m => hs (f m)) hp.1
    (fun m => (aeG (f m)).1 (hs (f m))) ewL hz
  rw [c.left_inv (mem_extChartAt_source p.2)] at hn
  have lC := (continuousAt_snd.tendsto.comp hconv).eventually
    (extChartAt_source_mem_nhds (I := 𝓡 3) p.2)
  obtain ⟨m, hm, hcm⟩ := ((hn.eventually (Iio_mem_nhds (hB p.1 hp.1 p.2 hp.2))).and
    lC).exists
  change (S.flow (G.subsequence (k (f m)))).aPX
    ((G.embedding (k (f m))).aaF (s (f m)) _ (c.symm (c (x (f m))))) /
      S.scale (G.subsequence (k (f m))) < B at hm
  change x (f m) ∈ c.source at hcm
  rw [c.left_inv hcm] at hm
  exact (not_lt_of_ge (aKA (f m))) hm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xJS
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO cutoff : ℝ} {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {origin c H B : ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hc : c ≤ 0) (acR : 0 ≤ origin + c)
    (horigin : origin ∈ abg O)
    (hH : 0 < H) (oW : nO⁻¹ ^ 2 ≤ H)
    (hB : bcJ S ≤ B) (cQ : (Real.sqrt H)⁻¹ ≤ 1 / 200)
    (hbase : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (q : (F.slice origin).carrier) (xO : U ⊆ connectedComponent q)
    (ahL : ¬ auT F origin q ∨
      ∃ hT : origin ∈ F.lG,
        ∀ [Nonempty (F.slice origin).carrier],
          ∃ i : Fin (F.event origin hT).w6,
            (connectedComponent q ∩ ((F.event origin hT).caps i).carrier).Nonempty)
    (z5 : ∀ x ∈ U, (F.connection origin).aF x ≤ 2 * H)
    (tO : 64 * B * H * (-c) ≤ 1) :
    ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).aF (e.forward s hs x) ≤ 4 * H ∧
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ 52 * H := by
  let ell := (Real.sqrt H)⁻¹
  have hell : 0 < ell := inv_pos.mpr (Real.sqrt_pos.mpr hH)
  have fnA : ell⁻¹ ^ 2 = H := by
    dsimp only [ell]
    rw [inv_inv, Real.sq_sqrt hH.le]
  have am1 : 0 < B := (exy S).trans_le hB
  have hC : F.parameters.C = S.setup.C := by rw [inputs.old.C_eq, hp.ayk]
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  have w8 (x : (F.slice origin).carrier) (hx : x ∈ U) :
      ∀ s ∈ Icc c 0, aUQ e x s ≤ 4 * H := by
    have hzero : (0 : ℝ) ∈ Icc c 0 := ⟨hc, le_rfl⟩
    have hstart : aUQ e x 0 ≤ 2 * ell⁻¹ ^ 2 := by
      rw [byR e x 0 hzero, fnA]
      have hpoint : (⟨origin + 0 / 1, e.forward 0 hzero x⟩ :
          (t : ℝ) × (F.slice t).carrier) = ⟨origin, x⟩ :=
        Sigma.ext (by simp) (hbase hzero x hx)
      have heq := congrArg (fun z : (t : ℝ) × (F.slice t).carrier =>
        (F.connection z.1).aF z.2) hpoint
      exact heq ▸ z5 x hx
    have apU : ∀ s ∈ Ioo c 0, origin + s / 1 ∉ F.lG →
        ell⁻¹ ^ 2 ≤ aUQ e x s →
          |cvb e x s| ≤ B * aUQ e x s ^ 2 := by
      intro s hs _hregular tW
      have hsO : origin + s / 1 ∈ abg O := by
        change 0 ≤ origin + s / 1 ∧ origin + s / 1 < O.H
        simp only [div_one]
        constructor <;> linarith only [acR, hs.1, hs.2, horigin.2]
      have hR : H ≤ (F.connection (origin + s / 1)).aF
          (e.forward s (Ioo_subset_Icc_self hs) x) := by
        simpa only [fnA, byR e x s (Ioo_subset_Icc_self hs)] using tW
      have ae8 := inputs.canonical (origin + s / 1) hsO (O.adn hsO)
        (e.forward s (Ioo_subset_Icc_self hs) x) (oW.trans hR)
      rw [hC] at ae8
      have fYu := fYs P inputs.a6U e hc
        horigin hbase q xO ahL s (Ioo_subset_Icc_self hs) hs.2 x hx
      have aVy := jUY S F (origin + s / 1)
        (e.forward s (Ioo_subset_Icc_self hs) x) ae8 fYu
      classical
      simpa only [aUQ, cvb, dif_pos (Ioo_subset_Icc_self hs)] using
        aVy.2.2.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
    have h := gH2 P44 inputs.amQ e hx hc am1 hell
      hstart apU (by simpa only [fnA] using tO)
    simpa only [fnA] using h
  intro s hs x hx
  have hscalar : (F.connection (origin + s / 1)).aF
      (e.forward s hs x) ≤ 4 * H := by
    simpa only [byR e x s hs] using w8 x hx s hs
  refine ⟨hscalar, ?_⟩
  have h := ixw P.towI
    (inputs.amQ _ (e.afN (mem_image_of_mem _ hs))) hell cQ
    (e.forward s hs x) (by simpa only [fnA] using hscalar)
  simpa only [fnA] using h
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKe
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {H B d r : ℝ} (hH : 0 < H)
    (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H)
    (hB : wI.bcJ S ≤ B) (hd : 0 < d) (hr : 0 < r)
    (ecG : 64 * B * H * d ≤ 1)
    (dEY : 6 * (13 * max (4 * H) (Real.exp 4)) * d ≤ 1 / 2)
    (ecs : r ≤ 1) (b61 : r ≤ p.setup.epsilon)
    (affy : (r / 4) ^ 2 ≤ d / 2)
    (xKf : 13 * max (4 * H) (Real.exp 4) ≤ (r / 4)⁻¹ ^ 2)
    (xKg : 2 * H * r ^ 2 ≤ 1)
    (l08 : 3 * r ≤ (Real.sqrt (4 * H))⁻¹ / (8 * B)) :
    ∃ k : ℝ, 0 < k ∧ ∀ (F : kW.{u}) (O : adG F),
      apF p F O → ai7 F →
      aIo F (abg O) →
      ∀ origin ∈ abg O ∩ cu7 p,
        ∀ q : (F.slice origin).carrier,
          (∀ y ∈ (F.metric origin).ball q (2 * r),
            (F.connection origin).aF y ≤ 2 * H) →
          (∀ y ∈ connectedComponent q, ∀ v : Qf (𝓡 3) y,
            0 ≤ (F.connection origin).e4 y v v) →
          (¬ auT F origin q ∨
            ∃ hT : origin ∈ F.lG,
              ∀ [Nonempty (F.slice origin).carrier],
                ∃ i : Fin (F.event origin hT).w6,
                  (connectedComponent q ∩ ((F.event origin hT).caps i).carrier).Nonempty) →
          ENNReal.ofReal (k * (r / 2) ^ 3) ≤
            m7 (F.metric origin) ((F.metric origin).ball q (r / 2)) := by
  have xKh : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ 4 * H := by linarith
  obtain ⟨eVn, b5e, xKi⟩ :=
    xxJ P S p compatible xKh hr hB l08
  let gIq := a3R.toReal / 2
  let l09 := gIr p.setup.n5
  let k := min l09 (min (eVn / 64) (min (gIq / 64) (p.kappa (Fin.last p.i) / 64)))
  have affz : 0 < gIq := pMN
  have xKj : 0 < l09 := xKk _
  have hk : 0 < k := lt_min xKj (lt_min (by positivity) (lt_min (by positivity)
    (div_pos (p.aqS _) (by norm_num))))
  have xKl : k ≤ l09 := min_le_left _ _
  have l1a : k ≤ eVn / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have pMO : k ≤ gIq / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have dFc : k ≤ p.kappa (Fin.last p.i) / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨k, hk, ?_⟩
  intro F O old ab5 a5O origin horigin q hscalar m5 ahL
  let : CompactSpace (F.slice origin).carrier :=
    isCompact_univ_iff.mp (F.aLV origin (O.adn horigin.1))
  have cTt : 0 < r / 2 := by positivity
  have fYt : 0 < r / 4 := by positivity
  have jUZ : q ∈ (F.metric origin).ball q r := by
    change (F.metric origin).edist q q < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have hcompact : Qe (closure ((F.metric origin).ball q (r / 2))) :=
    isClosed_closure.isCompact
  have adr : closure ((F.metric origin).ball q (r / 2)) ⊆ (F.metric origin).ball q r :=
    M04.dA9 (F.metric origin) q hr
  have bvo : 0 ≤ origin := horigin.1.1
  by_cases hzero : origin = 0
  · subst origin
    have hki : k ≤ gIq := pMO.trans (by linarith)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hki
      (pow_nonneg cTt.le 3))).trans
        (l1b F q cTt (by linarith))
  have jUy : 0 < origin := lt_of_le_of_ne bvo (Ne.symm hzero)
  let a := max (-origin) (-d)
  have ha : a < 0 := max_lt (neg_neg_of_pos jUy) (neg_neg_of_pos hd)
  have affA : -origin ≤ a := le_max_left _ _
  have affB : -d ≤ a := le_max_right _ _
  have hJ : Icc (origin + a) origin ⊆ F.vO := by
    intro t ht
    apply O.adn
    exact ⟨by linarith [ht.1], ht.2.trans_lt horigin.1.2⟩
  let U := (F.metric origin).ball q r
  have hU : IsOpen U := isOpen_Iio.preimage ((M36.cnk
    (F.metric origin)).comp (continuous_const.prodMk continuous_id))
  obtain ⟨c, hc, e, hbase, hstop⟩ := jTV F ha.le hJ U hU ⟨q, jUZ⟩
  let K := 13 * max (4 * H) (Real.exp 4)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have am1 : 0 < B := (wI.exy S).trans_le hB
  have tO : 64 * B * H * (-c) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity)).trans ecG
  have eVo : 6 * K * (-c) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity)).trans dEY
  have hbounds := xKd P S p compatible old ab5 a5O e hc.2
    (by linarith [hc.1]) horigin hH oW hB hbase q
    (wI.ecu (F.metric origin) q r) ahL
    (fun x hx => hscalar x (hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))) tO
  have hRm : ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ K :=
    fun s hs x hx => (hbounds s hs x hx).2
  have pMP (s : ℝ) (hs : s ∈ Icc c 0) :
      origin + s / 1 ∈ abg O ∩ cu7 p := by
    change (0 ≤ origin + s / 1 ∧ origin + s / 1 < O.H) ∧
      (0 ≤ origin + s / 1 ∧ origin + s / 1 < wO p.i)
    simp only [div_one]
    constructor
    · exact ⟨by linarith [hc.1, hs.1], by linarith [horigin.1.2, hs.2]⟩
    · exact ⟨by linarith [hc.1, hs.1], by linarith [horigin.2.2, hs.2]⟩
  have aE3 (s : ℝ) (hs : s ∈ Icc c 0) (v : ℝ) (hkv : k ≤ v / 64)
      (hv : ENNReal.ofReal (v * (r / 4) ^ 3) ≤
        m7 (F.metric (origin + s / 1))
          ((F.metric (origin + s / 1)).ball (e.forward s hs q) (r / 4))) :
      ENNReal.ofReal (k * (r / 2) ^ 3) ≤
        m7 (F.metric origin) ((F.metric origin).ball q (r / 2)) := by
    apply (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hkv (pow_nonneg cTt.le 3))).trans
    apply l00 P ab5 e hU hK hbase hRm eVo
      q cTt hcompact adr s hs
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hv
  rcases hstop with pMD | ⟨hT, hcap⟩
  · subst c
    by_cases affC : origin ≤ d
    · have fnf : a = -origin := max_eq_left (by linarith)
      have ht : origin + a / 1 = 0 := by rw [fnf]; simp
      apply aE3 a ⟨le_rfl, ha.le⟩ gIq pMO
      have initial (t : ℝ) (ht : t = 0) (x : (F.slice t).carrier) :
          ENNReal.ofReal (gIq * (r / 4) ^ 3) ≤
            m7 (F.metric t) ((F.metric t).ball x (r / 4)) := by
        subst t
        exact l1b F x fYt (by linarith)
      exact initial _ ht _
    · have fnf : a = -d := max_eq_right (by linarith)
      have hs : a / 2 ∈ Icc a 0 := ⟨by linarith, by linarith⟩
      apply aE3 (a / 2) hs (p.kappa (Fin.last p.i)) dFc
      apply xKm P old ab5 e hU hK hbase hRm eVo
        q cTt fYt hcompact adr hs ?_ ?_ ?_ xKf (pMP _ hs)
      · exact fYs P a5O e ha.le horigin.1 hbase q
          (wI.ecu (F.metric origin) q r) ahL
          (a / 2) hs (by linarith) q jUZ
      · rw [fnf]
        linarith
      · linarith
      · linarith
  · let : Nonempty (F.slice (origin + c / 1)).carrier := ⟨e.forward c ⟨le_rfl, hc.2⟩ q⟩
    obtain ⟨i, z, ⟨x, hx, hxz⟩, hz⟩ := hcap
    by_cases kYV : c = 0
    · subst c
      have eVp (t : ℝ) (ht : t = origin)
          (f : (F.slice origin).carrier → (F.slice t).carrier)
          (hf : ∀ y ∈ U, HEq (f y) y) (hT : t ∈ F.lG)
          [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
          (x : (F.slice origin).carrier) (hx : x ∈ U)
          (hz : f x ∈ ((F.event t hT).caps i).carrier) :
          ENNReal.ofReal (k * (r / 2) ^ 3) ≤
            m7 (F.metric origin) ((F.metric origin).ball q (r / 2)) := by
        subst t
        rw [eq_of_heq (hf x hx)] at hz
        have hvol := xKn (F.event origin hT) (F.connection origin)
          i q x hr (by positivity : 0 < 2 * H) xKg hz hx hscalar m5 cTt (by linarith)
        rw [old.alW] at hvol
        exact (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right xKl (pow_nonneg cTt.le 3))).trans hvol
      apply eVp (origin + 0 / 1) (by simp) (e.forward 0 ⟨le_rfl, hc.2⟩)
        (hbase _) hT i x hx
      rwa [hxz]
    · have l1c : c < 0 := lt_of_le_of_ne hc.2 kYV
      have hs : c ∈ Icc c 0 := ⟨le_rfl, hc.2⟩
      apply aE3 c hs eVn l1a
      apply xKi F O old _ (pMP c hs) hT i (e.forward c hs q) z hz
      · exact fYs P a5O e hc.2 horigin.1 hbase q
          (wI.ecu (F.metric origin) q r) ahL
          c hs l1c q jUZ
      · exact (hbounds c hs q jUZ).1
      · rw [← hxz]
        exact (hbounds c hs x hx).1
      · let chart := rH.aWD e hU c hs
        have mK := ixz P ab5 e hU hK hbase hRm
          eVo c hs
        have j4 : ∀ y ∈ chart.source, ∀ v : Qf (𝓡 3) y,
            (F.metric (origin + c / 1)).inner (chart y)
              (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y v) ≤
                4 * (F.metric origin).inner y v v := by
          intro y hy v
          have aKe : 0 ≤ (F.metric origin).inner y v v := by
            by_cases hv : v = 0
            · simp [hv]
            · exact ((F.metric origin).pos y v hv).le
          have h := (mK y hy v).2
          change (F.metric (origin + c / 1)).inner (e.forward c hs y)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward c hs) y v)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward c hs) y v) ≤
              4 * (F.metric origin).inner y v v
          nlinarith
        exact iwG (F.metric origin) (F.metric (origin + c / 1))
          chart j4 q (Subset.refl U) ⟨x, hx, hxz⟩
      · exact fYt
      · linarith
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set VectorField
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open bY.Splitting
theorem xoF
    {epsilon A H : ℝ} (cQ : epsilon ≤ 1 / 200)
    {M : Type u} [Qa M] [T3Space M] [ConnectedSpace M]
    [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hC : kD.{u}) (hcomplete : mC g)
    (yZ : ∀ x, D.aaO x) (cover : eSl D)
    (hrank : ∀ x, at3 D x = 1)
    (c2M : ∀ p : auR D,
      ∃ (U : Set M) (V : (y : M) → Qf (𝓡 3) y),
        IsOpen U ∧ p.val.proj ∈ U ∧
        Qj (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧ V p.val.proj = p.val.snd ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
          (∀ w, D.e4 y (V y) w = 0) ∧ ∀ w, D.connection V y w = 0)
    (a0E : ∀ x, H ≤ D.aF x →
      (∃ N : d9 g, N.connection = D ∧ N.epsilon = epsilon ∧
        D.aF x ≤ A * D.aF N.center) ∨ Qe (univ : Set M)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  classical
  by_cases tW : ∃ x, H ≤ D.aF x
  · obtain ⟨x, hx⟩ := tW
    rcases a0E x hx with ⟨N, _, he, _⟩ | hc
    · have hsec : D.ahW := fun y =>
        D.aLF y (yZ y)
      exact xoG D hC hcomplete hsec cover
        hrank c2M N (he ▸ cQ)
    · exact pFf D hc
  · refine ⟨max 1 H, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro x
    have hx : D.aF x < H := lt_of_not_ge (fun hx => tW ⟨x, hx⟩)
    exact (D.cq0 (hC.acO 3 M g D)
      x (yZ x)).trans (hx.le.trans (le_max_right _ _))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
theorem xpC
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {F₀ : kW.{u}} (O : adG F₀)
    {W : al9 F₀} (H : apc W)
    {C₀ : l5.{u}} {base Q tau nO R L adu : ℝ}
    (U : TopologicalSpace.Opens C₀.carrier)
    (e : abI H.generalized C₀ base Q (Icc (-tau) 0) U)
    (F : bY 3 U (Icc (-tau) 0))
    (C : bm7 (F.metric 0) R)
    (aMv : cCj S B p O H U e F
      (L := L) (eta := adu) (nO := nO) C)
    (d7 : ∀ (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : U),
      ∀ v w : Qf (𝓡 3) x,
        (F.metric s).inner x v w = e.abL s hs x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C₀.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C₀.carrier) x w))
    {eta : ℝ} (jh : 0 < eta)
    (jg : bP8 (4 * L / 3) eta ≤ Q) :
    ∀ s ∈ Icc (-tau) 0, ∀ (x : U) (v w : Qf (𝓡 3) x),
      -eta ≤ (F.connection s).oH x v w := by
  intro s hs x v w
  let f := fun y : U => e.forward s hs y.val
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
    intro y
    exact ((e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val y)
  have hm : ∀ y ∈ (univ : Set U), ∀ a b : Qf (𝓡 3) y,
      (F.metric s).inner y a b = Q * (H.generalized.metric (base + s / Q)).inner
        (f y) (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b) := by
    intro y _ a b
    have hd := mfderiv_comp y
      (((e.aa6 s hs y.val y.property).contMDiffAt
        (U.isOpen.mem_nhds y.property)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) f y = _ at hd
    rw [d7 s hs y a b, hd]
    rfl
  have z8 := pFF S B p O
    aMv.awR aMv.aPY aMv.hC aMv.hBase aMv.lWo
    aMv.aN1 aMv.aAE aMv.aCi aMv.awX aMv.auz
    aMv.aGp P H e x.property aMv.hL (aMv.bGm x.val x.property)
    aMv.bCI jh jg s hs
  have abH : (H.generalized.connection (base + s / Q)).agn
      (f x) ≤ eta * Q := by
    simpa only [abI.aaF, f] using z8.2
  exact pFr
    (F.connection s) (H.generalized.connection (base + s / Q)) e.iO
    isOpen_univ hf.contMDiffOn hm (mem_univ x) abH v w
theorem xpD
    {α : Type v} (l : Filter α)
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {tau R L adu : ℝ}
    (F₀ : α → kW.{u}) (O : ∀ k, adG (F₀ k))
    (W : ∀ k, al9 (F₀ k))
    (H : ∀ k, apc (W k))
    (C₀ : α → l5.{u}) (base Q nO : α → ℝ)
    (U : ∀ k, TopologicalSpace.Opens (C₀ k).carrier)
    (e : ∀ k, abI (H k).generalized (C₀ k)
      (base k) (Q k) (Icc (-tau) 0) (U k))
    (F : ∀ k, bY 3 (U k) (Icc (-tau) 0))
    (C : ∀ k, bm7 ((F k).metric 0) R)
    (aMv : ∀ᶠ k in l, cCj S B p (O k) (H k)
      (U k) (e k) (F k) (L := L) (eta := adu) (nO := nO k) (C k))
    (d7 : ∀ k (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : U k),
      ∀ v w : Qf (𝓡 3) x,
        ((F k).metric s).inner x v w = (e k).abL s hs x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U k → (C₀ k).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U k → (C₀ k).carrier) x w))
    (hQ : Tendsto Q l atTop) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ k in l, ∀ s ∈ Icc (-tau) 0,
      ∀ (x : U k) (v w : Qf (𝓡 3) x),
        -eta ≤ ((F k).connection s).oH x v w := by
  intro eta jh
  filter_upwards [aMv, hQ.eventually
    (eventually_ge_atTop (bP8 (4 * L / 3) eta))] with k hk jg
  exact xpC S B p P (O k) (H k)
    (U k) (e k) (F k) (C k) hk (d7 k) jh jg
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem xsI
    {α : Type v} (l : Filter α)
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants)
    (P : aBn.{u})
    {τ R L eta ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      ((13 * max (4 * L / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L / 3) 1) * s ^ 2)) ≤ 3)
    (F₀ : α → kW.{u})
    (O : ∀ k, adG (F₀ k))
    (W : ∀ k, al9 (F₀ k))
    (H : ∀ k, apc (W k))
    (C₀ : α → l5.{u})
    (base Q nO : α → ℝ)
    (U : ∀ k, TopologicalSpace.Opens (C₀ k).carrier)
    (e : ∀ k, abI (H k).generalized (C₀ k)
      (base k) (Q k) (Icc (-τ) 0) (U k : Set (C₀ k).carrier))
    (F : ∀ k, bY 3 (U k) (Icc (-τ) 0))
    (C : ∀ k, bm7 ((F k).metric 0) R)
    (aMv : ∀ᶠ k in l,
      cCj S B p (O k) (H k) (U k) (e k) (F k)
        (τ := τ) (base := base k) (Q := Q k) (nO := nO k)
        (R := R) (L := L) (eta := eta) (C k))
    (b2p : α → ℝ × E → V)
    (adD : ∀ᶠ k in l, EqOn (b2p k)
      (fun q : ℝ × E => ((F k).metric q.1).c7 (C k).chart q.2)
      (Ioo (-τ) 0 ×ˢ Metric.ball 0 R))
    {K : Set E} (hK : K ⊆ Metric.closedBall 0 ρ) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in l,
      ∀ t ∈ Ioo (-(τ / 2)) 0, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (b2p k) (t, x)‖ ≤ D := by
  have hG4 := lWN l S B p P hτ F₀ O W H C₀
    base Q nO U e F C aMv
  have hH : 0 < 13 * max (4 * L / 3) 1 :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact xsp l (fun k => (U k : Type u)) P.m04
    hτ hH hρ hρR cQ F C hG4 b2p adD hK m
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} {N : Type v} [Qa M] [Qa N]
  [Qg E M] [Qg E N]
  [Qi (𝓡 3) ∞ M] [Qi (𝓡 3) ∞ N] [T3Space M] [T3Space N]
theorem xra
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (j : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞) (hsource : j.source = univ)
    (d7 : ∀ x (v w : TangentSpace (𝓡 3) x),
      g.inner x v w = h.inner (j x)
        (mfderiv (𝓡 3) (𝓡 3) j x v) (mfderiv (𝓡 3) (𝓡 3) j x w))
    (p0 : M) {A byS R rho : ℝ} {m : ℕ}
    (cover : ewZ g p0 A R rho m)
    (hA : 0 < A) (hAR : A ≤ byS) (hRR : R ≤ byS)
    (jD : 0 < rho) (atx : 2 * rho < R)
    (hcover : h.ball (j p0) (6 * byS) ⊆ j.target)
    (hbound : ∀ i, ∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 (cover.chart i).chart x v v ∧
        g.c7 (cover.chart i).chart x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) :
    let W := aYc rho
    let C := Poincare.atD E (j p0)
    let p : C := ⟨j p0, mem_connectedComponent⟩
    letI := bT2 h (j p0)
    ∃ e : Fin (m + 1) → W → C,
      (∀ i x, (e i x).val = j ((cover.chart i).chart x.val)) ∧
      e 0 (bDq jD) = p ∧
      (∀ i, Topology.IsOpenEmbedding (e i) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i)) ∧
      (∀ i x y, (1 / 2 : ℝ) * dist x y ≤ dist (e i x) (e i y) ∧
        dist (e i x) (e i y) ≤ (3 / 2 : ℝ) * dist x y) ∧
      (∀ i x, dist p (e i x) ≤ A + R) ∧
      (∀ i (x : W) (v w : TangentSpace (𝓡 3) x),
        (h.aFF (j p0)).inner (e i x)
          (mfderiv (𝓡 3) (𝓡 3) (e i) x v) (mfderiv (𝓡 3) (𝓡 3) (e i) x w) =
        g.inner ((cover.chart i).chart x.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : W => (cover.chart i).chart y.val) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : W => (cover.chart i).chart y.val) x w)) ∧
      ∃ core : Set W, IsCompact core ∧
        (∀ x : W, x ∈ core ↔ x.val ∈ Metric.closedBall (0 : E) (rho / 4)) ∧
        Metric.ball p A ⊆ ⋃ i, e i '' core := by
  let W := aYc rho
  let C := Poincare.atD E (j p0)
  let p : C := ⟨j p0, mem_connectedComponent⟩
  let : MetricSpace C := bT2 h (j p0)
  let phi := fun (i : Fin (m + 1)) (x : W) => (cover.chart i).chart x.val
  let f := fun (i : Fin (m + 1)) (x : W) => j (phi i x)
  have c2x (i : Fin (m + 1)) (x : W) : x.val ∈ (cover.chart i).chart.source := by
    rw [(cover.chart i).source]
    exact Metric.ball_subset_ball (by linarith : rho / 2 ≤ R) x.property
  have jw (i : Fin (m + 1)) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (phi i) := by
    intro x
    exact (Poincare.auM (𝓡 3) W x).comp (𝓡 3) M
      ((cover.chart i).chart.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c2x i x))
  have hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j := by
    intro x
    exact j.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hsource.symm ▸ mem_univ x)
  have hf (i : Fin (m + 1)) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f i) := by
    intro x
    exact (jw i x).comp (𝓡 3) N (hj (phi i x))
  have xtd (i : Fin (m + 1)) : Topology.IsOpenEmbedding (f i) := by
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hf i).contMDiff.continuous _ (hf i).isOpenMap
    intro x y hxy
    apply Subtype.ext
    exact (cover.chart i).chart.injOn (c2x i x) (c2x i y)
      (j.injOn (hsource.symm ▸ mem_univ _) (hsource.symm ▸ mem_univ _) hxy)
  have hball (i : Fin (m + 1)) (x : W) : f i x ∈ h.ball (j p0) (A + R) := by
    apply (pGD g h j hsource d7 p0
      (cover.chart i) hA hAR hRR jD atx (cover.cRo i) hcover).1
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) x.property)
  let e := fun i => ew1 h (j p0) (f i) (hball i)
  refine ⟨e, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change j ((cover.chart 0).chart 0) = j p0
    rw [(cover.chart 0).zero, cover.dRd]
  · intro i
    exact pF0 h (j p0) (f i) (hball i) (xtd i) (hf i)
  · intro i x y
    rw [(xs8 h (j p0) (f i) (hball i) x y).2]
    exact xs3 g h j hsource d7 p0
      (cover.chart i) hA hAR hRR jD atx (cover.cRo i) hcover
      (hbound i) x.property y.property
  · intro i x
    rw [(pGx h (j p0) p (e i x)).2]
    exact (ENNReal.toReal_lt_of_lt_ofReal (hball i x)).le
  · intro i x v w
    rw [pF1 h (j p0) (f i) (hball i) (hf i)]
    have hchain := mfderiv_comp x (hj.mdifferentiable (by simp) (phi i x))
      ((jw i).mdifferentiable (by simp) x)
    change mfderiv (𝓡 3) (𝓡 3) (f i) x =
      (mfderiv (𝓡 3) (𝓡 3) j (phi i x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (phi i) x) at hchain
    rw [hchain]
    exact (d7 (phi i x) (mfderiv (𝓡 3) (𝓡 3) (phi i) x v)
      (mfderiv (𝓡 3) (𝓡 3) (phi i) x w)).symm
  · let core : Set W := (Subtype.val : W → E) ⁻¹' Metric.closedBall 0 (rho / 4)
    have jTq : Metric.closedBall (0 : E) (rho / 4) ⊆ Metric.ball 0 (rho / 2) :=
      Metric.closedBall_subset_ball (by linarith)
    have hcompact : IsCompact core :=
      W.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_preimage'
        (isCompact_closedBall (0 : E) (rho / 4))
        (fun z hz => ⟨⟨z, jTq hz⟩, rfl⟩)
    refine ⟨core, hcompact, fun _ => Iff.rfl, ?_⟩
    intro y hy
    have a5u : y.val ∈ h.ball (j p0) A := by
      have himage : y.val ∈ (Subtype.val : C → N) '' Metric.ball p A := ⟨y, hy, rfl⟩
      rwa [(fXc h (j p0) p A).2.1] at himage
    have xte : h.ball (j p0) A ⊆ j.target := by
      intro z hz
      exact hcover (hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    rw [← lWS g h j hsource d7 p0 A xte] at a5u
    obtain ⟨z, hz, hzy⟩ := a5u
    obtain ⟨i, w, hw, hwz⟩ := mem_iUnion.mp (cover.cover hz)
    let x : W := ⟨w, jTq hw⟩
    refine mem_iUnion.mpr ⟨i, x, hw, ?_⟩
    apply Subtype.ext
    exact (congrArg j hwz).trans hzy
end PoincareMT.je
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M N : Type*} [Qa M] [Qa N]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qg (Qc ℝ (Fin 3)) N]
  [Qi (𝓡 3) ∞ M] [Qi (𝓡 3) ∞ N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
theorem yeR
    (D : aO g) (Dh : aO h)
    {f : N → M} {U : Set N} {c : ℝ} (hc : 0 < c)
    (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qf (𝓡 3) y,
      h.inner y u v = c * g.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v))
    {x : N} (hx : x ∈ U)
    (hpos : ∀ u v : Qf (𝓡 3) x,
      LinearIndependent ℝ ![u, v] → 0 < Dh.jW x u v u v)
    (v w : Qf (𝓡 3) (f x))
    (hpair : afl g (f x) v w) :
    0 < D.oH (f x) v w := by
  let G := ac3 g c hc
  let DG := asA g D c hc
  have hlocal : ∀ y ∈ U, ∀ u v : Qf (𝓡 3) y,
      h.inner y u v = G.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v) := d7
  have hsurj := (h.aXJ G x
    (fun a b => (hlocal x hx a b).symm)).2
  obtain ⟨u, rfl⟩ := hsurj v
  obtain ⟨z, rfl⟩ := hsurj w
  have hlin : LinearIndependent ℝ ![u, z] := by
    apply LinearIndependent.of_comp (mfderiv (𝓡 3) (𝓡 3) f x).toLinearMap
    apply linearIndependent_fin2.mpr
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ContinuousLinearMap.coe_coe]
    constructor
    · intro hz
      have hbad := hpair.2.1
      simp only [hz, map_zero] at hbad
      exact zero_ne_one hbad
    · intro a ha
      have hzero := congrArg (fun q => g.inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x u) q) ha
      simp only [map_smul, smul_eq_mul, hpair.2.2, hpair.1, mul_zero] at hzero
      norm_num at hzero
  have hp := hpos u z hlin
  rw [Dh.bdj DG hU hf hlocal hx] at hp
  change 0 < (asA g D c hc).jW (f x)
    (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x z)
    (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x z) at hp
  rw [c7x] at hp
  have hK := (mul_pos_iff_of_pos_left hc).mp hp
  simpa only [oH, hpair.1, hpair.2.1, hpair.2.2,
    one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] using hK
end PoincareMT.aO
namespace PoincareMT.amn
variable {M : Type*} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
theorem yeS
    (D : aO g)
    (e : Qb (Qc ℝ (Fin 3)) N.model.carrier)
    {h : RiemannianMetric 3 (Qc ℝ (Fin 3))} (Dh : aO h)
    {U : Set (Qc ℝ (Fin 3))} (hU : IsOpen U) (h0 : (0 : Qc ℝ (Fin 3)) ∈ U)
    (he : Qj (𝓡 3) (𝓡 3) ∞ e U)
    (hh : ∀ y ∈ U, ∀ u v : Qf (𝓡 3) y,
      h.inner y u v = N.aOH.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y u) (mfderiv (𝓡 3) (𝓡 3) e y v))
    (hpos : ∀ u v : Qf (𝓡 3) (0 : Qc ℝ (Fin 3)),
      LinearIndependent ℝ ![u, v] → 0 < Dh.jW 0 u v u v)
    (v w : Qf (𝓡 3) (N.forward (e 0)))
    (hpair : aO.afl g (N.forward (e 0)) v w) :
    0 < D.oH (N.forward (e 0)) v w := by
  apply D.yeR Dh N.iO hU
    (N.aa6.comp_contMDiffOn he) (f := N.forward ∘ e) ?_ h0 hpos v w hpair
  intro y hy u v
  rw [hh y hy, N.x2C]
  rw [mfderiv_comp y (N.aa6.mdifferentiable (by simp) (e y))
    (((he y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
  rfl
end PoincareMT.amn
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.amn
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
theorem yeE (p : N.model.carrier) :
    ∃ (e : Qb (Qc ℝ (Fin 3)) N.model.carrier)
      (g₀ h : RiemannianMetric 3 (Qc ℝ (Fin 3)))
      (_D₀ : aO g₀) (_Dh : aO h)
      (U : Set (Qc ℝ (Fin 3))),
      IsOpen U ∧ (0 : Qc ℝ (Fin 3)) ∈ U ∧ U ⊆ e.source ∧ e 0 = p ∧
      Qj (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qj (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible) ∧
      (∀ y ∈ U, g₀.jd y = N.afY.c7 e y) ∧
      (∀ y ∈ U, h.jd y = N.aOH.c7 e y) ∧
      g₀.jd 0 = innerSL ℝ ∧
      abq.aaZ g₀.jd 0 = 0 := by
  obtain ⟨e, he0, hep, he, hei, _hgauss, hzero, hΓ⟩ :=
    N.afY.jjD p
  have hd : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have realize (k : RiemannianMetric 3 N.model.carrier) :
      ∃ (k' : RiemannianMetric 3 (Qc ℝ (Fin 3))) (_D : aO k')
        (V : Set (Qc ℝ (Fin 3))),
        IsOpen V ∧ (0 : Qc ℝ (Fin 3)) ∈ V ∧ V ⊆ e.source ∧
          ∀ y ∈ V, k'.jd y = k.c7 e y := by
    apply RiemannianMetric.aIZ e.open_source he0
      (k.c7 e)
    · exact fun y hy => (k.aii
        (he.contMDiffAt (e.open_source.mem_nhds hy))).contDiffWithinAt
    · exact fun y _ v w => k.symm (e y) _ _
    · intro y hy v hv
      apply k.pos (e y)
      intro hz
      apply hv
      apply hd.mfderiv_injective hy
      rw [map_zero]
      convert! hz using 1
  obtain ⟨g₀, D₀, U₀, hU₀, l8l, pXr, hg₀⟩ := realize N.afY
  obtain ⟨h, Dh, Uh, hUh, yeG, hUhe, hh⟩ := realize N.aOH
  refine ⟨e, g₀, h, D₀, Dh, U₀ ∩ Uh, hU₀.inter hUh, ⟨l8l, yeG⟩,
    fun _ hy => pXr hy.1, hep, he, hei, ?_,
    fun y hy => hg₀ y hy.1, fun y hy => hh y hy.2,
    (hg₀ 0 l8l).trans hzero, ?_⟩
  · intro y hy
    exact ⟨hd.mfderiv (pXr hy.1), rfl⟩
  · have heq : g₀.jd =ᶠ[𝓝 0] N.afY.c7 e :=
      Filter.eventually_of_mem (hU₀.mem_nhds l8l) hg₀
    unfold abq.aaZ at hΓ ⊢
    rw [heq.self_of_nhds, heq.fderiv_eq]
    exact hΓ
end PoincareMT.amn
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : ℕ}
  (Q : a0S S N C F0 k)
theorem lKl (n m : ℕ) (t : ℝ)
    (hn : t ∈ (Q.flow n).vO) (hm : t ∈ (Q.flow m).vO)
    (x : ((Q.flow n).slice t).carrier) :
    Q.a3h m t hm (Q.compare n m t hn hm x) = Q.a3h n t hn x := by
  let q := max n m
  have hnq : n ≤ q := le_max_left _ _
  have hmq : m ≤ q := le_max_right _ _
  calc
    _ = Q.a3h q t (Q.eTq m q hmq hm)
        (Q.bk4 m q hmq t hm (Q.compare n m t hn hm x)) :=
      (Q.gEr m q hmq t hm _).symm
    _ = Q.a3h q t (Q.eTq n q hnq hn)
        (Q.bk4 n q hnq t hn x) :=
      congrArg (Q.a3h q t (Q.eTq n q hnq hn))
        (Q.eTr n m q hnq hmq t hn hm x)
    _ = _ := Q.gEr n q hnq t hn x
theorem wDu (n : ℕ) (T : ℝ)
    (hT : T ∈ (Q.flow n).lG) (hT' : T ∈ Q.a1U)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty (Q.aMG T).carrier] :
    (Q.brc T hT').kQ = ((Q.flow n).event T hT).kQ := by
  let := Q.evV T hT'
  exact Q.wDJ n (Q.aBG T) T hT (Q.cnc T hT')
theorem wDy
    (m13 : avd.{u} 3) (n : ℕ) (T : ℝ)
    (hT : T ∈ (Q.flow n).lG) (hT' : T ∈ Q.a1U)
    [IsEmpty ((Q.flow n).slice T).carrier] [IsEmpty (Q.aMG T).carrier] :
    (Q.dTM m13 T hT').kQ =
      ((Q.flow n).aPe T hT).kQ := by
  let := Q.gEo T hT'
  exact Q.wDK n (Q.aBG T) T hT
    (Q.cnc T hT')
theorem wDv (n : ℕ) (T : ℝ)
    (hT : T ∈ (Q.flow n).lG) (hT' : T ∈ Q.a1U)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty (Q.aMG T).carrier] :
    Q.a3h n T ((Q.flow n).aiI hT) ''
      ((Q.flow n).event T hT).at5 = (Q.brc T hT').at5 := by
  let := Q.evV T hT'
  rw [Q.wCY]
  have acM := Q.wDL n (Q.aBG T) T hT
    (Q.cnc T hT')
  calc
    _ = Q.dD7 T hT' ''
        (Q.compare n (Q.aBG T) T ((Q.flow n).aiI hT)
          (Q.eTp T hT') '' ((Q.flow n).event T hT).at5) := by
      rw [Set.image_image]
      congr 1
      funext x
      exact (Q.lKl n (Q.aBG T) T
        ((Q.flow n).aiI hT) (Q.eTp T hT') x).symm
    _ = _ := congrArg (fun A => Q.dD7 T hT' '' A) acM
private theorem pnE (n : ℕ) (T : ℝ)
    (hT : T ∈ (Q.flow n).lG) (hT' : T ∈ Q.a1U)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty (Q.aMG T).carrier]
    [Nonempty ((Q.flow (Q.aBG T)).slice T).carrier]
    (t : Ico ((Q.flow n).event T hT).kQ T) (ht : t.1 ∈ (Q.flow n).vO)
    (ht' : t.1 ∈ Ico (Q.brc T hT').kQ T)
    (x : ((Q.flow n).slice ((Q.flow n).event T hT).kQ).carrier) :
    ((Q.brc T hT').abr ⟨t.1, ht'⟩).symm
        (Q.a3h n t.1 ht (((Q.flow n).event T hT).abr t x)) =
      Q.cJx T hT'
        (Q.dTN n (Q.aBG T) T hT
          (Q.cnc T hT') t ht ht' x) := by
  let y := Q.dTN n (Q.aBG T) T hT
    (Q.cnc T hT') t ht ht' x
  let v := Q.compare n (Q.aBG T) t.1 ht
    (Q.gEp T hT' ⟨t.1, ht'⟩) (((Q.flow n).event T hT).abr t x)
  have hs : (Q.bm2 T hT').abr ⟨t.1, ht'⟩ y = v :=
    ((Q.bm2 T hT').abr ⟨t.1, ht'⟩).apply_symm_apply v
  have hpoint : (Q.brc T hT').abr ⟨t.1, ht'⟩
      (Q.cJx T hT' y) =
      Q.a3h n t.1 ht (((Q.flow n).event T hT).abr t x) := by
    calc
      _ = Q.ea5 T hT' ⟨t.1, ht'⟩
          ((Q.bm2 T hT').abr ⟨t.1, ht'⟩
            ((Q.cJx T hT').symm (Q.cJx T hT' y))) :=
        Q.jNs T hT' ⟨t.1, ht'⟩ _
      _ = Q.ea5 T hT' ⟨t.1, ht'⟩
          ((Q.bm2 T hT').abr ⟨t.1, ht'⟩ y) :=
        congrArg (fun z => Q.ea5 T hT' ⟨t.1, ht'⟩
          ((Q.bm2 T hT').abr ⟨t.1, ht'⟩ z))
            ((Q.cJx T hT').symm_apply_apply y)
      _ = Q.ea5 T hT' ⟨t.1, ht'⟩ v :=
        congrArg (Q.ea5 T hT' ⟨t.1, ht'⟩) hs
      _ = _ := Q.lKl n (Q.aBG T) t.1 ht
        (Q.gEp T hT' ⟨t.1, ht'⟩) _
  exact (congrArg ((Q.brc T hT').abr ⟨t.1, ht'⟩).symm hpoint).symm.trans
    (((Q.brc T hT').abr ⟨t.1, ht'⟩).symm_apply_apply _)
theorem wDw (n : ℕ) (T : ℝ)
    (hT : T ∈ (Q.flow n).lG) (hT' : T ∈ Q.a1U)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty (Q.aMG T).carrier]
    (t : Ico ((Q.flow n).event T hT).kQ T) (ht : t.1 ∈ (Q.flow n).vO)
    (ht' : t.1 ∈ Ico (Q.brc T hT').kQ T) :
    (fun x => ((Q.brc T hT').abr ⟨t.1, ht'⟩).symm
      (Q.a3h n t.1 ht (((Q.flow n).event T hT).abr t x))) ''
        ((Q.flow n).event T hT).acu = (Q.brc T hT').acu := by
  let := Q.evV T hT'
  rw [Q.pnv]
  calc
    _ = (fun x => Q.cJx T hT'
        (Q.dTN n (Q.aBG T) T hT
          (Q.cnc T hT') t ht ht' x)) ''
        ((Q.flow n).event T hT).acu := by
      congr 1
      funext x
      exact Q.pnE n T hT hT' t ht ht' x
    _ = Q.cJx T hT' ''
        (Q.dTN n (Q.aBG T) T hT
          (Q.cnc T hT') t ht ht' ''
            ((Q.flow n).event T hT).acu) := (Set.image_image _ _ _).symm
    _ = _ := congrArg (fun A => Q.cJx T hT' '' A)
      (Q.pnF n (Q.aBG T) T hT
        (Q.cnc T hT') t ht ht')
theorem wDx (n : ℕ) (T : ℝ)
    (hT : T ∈ (Q.flow n).lG) (hT' : T ∈ Q.a1U)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty (Q.aMG T).carrier]
    (t : Ico ((Q.flow n).event T hT).kQ T) (ht : t.1 ∈ (Q.flow n).vO)
    (ht' : t.1 ∈ Ico (Q.brc T hT').kQ T)
    (x : ((Q.flow n).slice ((Q.flow n).event T hT).kQ).carrier)
    (hx : x ∈ ((Q.flow n).event T hT).acu) :
    Q.a3h n T ((Q.flow n).aiI hT)
      (((Q.flow n).event T hT).abT.map x) =
        (Q.brc T hT').abT.map
          (((Q.brc T hT').abr ⟨t.1, ht'⟩).symm
            (Q.a3h n t.1 ht (((Q.flow n).event T hT).abr t x))) := by
  let := Q.evV T hT'
  rw [Q.pnE, Q.wCX,
    Diffeomorph.symm_apply_apply]
  calc
    _ = Q.dD7 T hT'
        (Q.compare n (Q.aBG T) T ((Q.flow n).aiI hT)
          (Q.eTp T hT') (((Q.flow n).event T hT).abT.map x)) :=
      (Q.lKl n (Q.aBG T) T
        ((Q.flow n).aiI hT) (Q.eTp T hT') _).symm
    _ = _ := congrArg (Q.dD7 T hT')
      (Q.wDM n (Q.aBG T) T hT
        (Q.cnc T hT') t ht ht' x hx)
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : ℕ}
  (Q : a0S S N C F0 k)
private theorem pnG
    (n : ℕ) (r T : ℝ) (hpre : Ico r T ⊆ (Q.flow n).vO)
    (J : ∀ t : Ico r T, ((Q.flow n).slice r).carrier →
      ((Q.flow n).slice t.1).carrier)
    (lV : ∀ a b hab hK hfree,
      ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
      ∀ hs' : s ∈ Ico r T, ∀ ht' : t ∈ Ico r T, ∀ x,
        ((Q.flow n).am3 a b hab hK hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
          (J ⟨s, hs'⟩ x) = J ⟨t, ht'⟩ x)
    (a b : ℝ) (hab : a < b) (hK : Icc a b ⊆ Ici 0)
    (hfree : Disjoint Q.a1U (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico r T) (ht' : t ∈ Ico r T)
    (x : ((Q.flow n).slice r).carrier) :
    (Q.fk3 a b hab hK hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      (Q.a3h n s (hpre hs') (J ⟨s, hs'⟩ x)) =
        Q.a3h n t (hpre ht') (J ⟨t, ht'⟩ x) := by
  by_cases hst : s = t
  · subst t
    simp only [az4.transport, Diffeomorph.apply_symm_apply]
  · have hcd : min s t < max s t := by
      rcases lt_or_gt_of_ne hst with h | h
      · simpa only [min_eq_left h.le, max_eq_right h.le] using h
      · simpa only [min_eq_right h.le, max_eq_left h.le] using h
    have hsK : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
    have htK : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
    have bn8 : Icc (min s t) (max s t) ⊆ (Q.flow n).vO := by
      intro u hu
      exact hpre ⟨(le_min hs'.1 ht'.1).trans hu.1,
        hu.2.trans_lt (max_lt_iff.mpr ⟨hs'.2, ht'.2⟩)⟩
    have hsub : Ioc (min s t) (max s t) ⊆ Ioc a b := by
      intro u hu
      exact ⟨(le_min hs.1 ht.1).trans_lt hu.1, hu.2.trans (max_le hs.2 ht.2)⟩
    have wDN : Disjoint Q.a1U (Ioc (min s t) (max s t)) :=
      hfree.mono_right hsub
    have lKm := Q.ipW n wDN
    calc
      _ = Q.a3h n t (bn8 htK)
          (((Q.flow n).am3 (min s t) (max s t) hcd bn8
            lKm).transport ⟨s, hsK⟩ ⟨t, htK⟩ (J ⟨s, hs'⟩ x)) :=
        Q.pnB a b hab hK hfree n (min s t) (max s t) hcd
          bn8 lKm s t hs ht hsK htK (J ⟨s, hs'⟩ x)
      _ = _ := congrArg (Q.a3h n t (bn8 htK))
        (lV (min s t) (max s t) hcd bn8 lKm s t hsK htK hs' ht' x)
theorem wDa
    (T : ℝ) (hT : T ∈ Q.a1U) [Nonempty (Q.aMG T).carrier]
    (a b : ℝ) (hab : a < b) (hK : Icc a b ⊆ Ici 0)
    (hfree : Disjoint Q.a1U (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico (Q.brc T hT).kQ T)
    (ht' : t ∈ Ico (Q.brc T hT).kQ T)
    (x : (Q.aMG (Q.brc T hT).kQ).carrier) :
    (Q.fk3 a b hab hK hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      ((Q.brc T hT).abr ⟨s, hs'⟩ x) =
        (Q.brc T hT).abr ⟨t, ht'⟩ x := by
  rw [Q.jNs, Q.jNs]
  let := Q.evV T hT
  exact Q.pnG (Q.aBG T)
    (Q.bm2 T hT).kQ T
    (fun u hu => Q.gEp T hT ⟨u, hu⟩)
    (fun t => (Q.bm2 T hT).abr t)
    ((Q.flow (Q.aBG T)).cH5 T
      (Q.cnc T hT))
    a b hab hK hfree s t hs ht hs' ht' ((Q.cJx T hT).symm x)
theorem wDb
    (m13 : avd.{u} 3)
    (T : ℝ) (hT : T ∈ Q.a1U) [IsEmpty (Q.aMG T).carrier]
    (a b : ℝ) (hab : a < b) (hK : Icc a b ⊆ Ici 0)
    (hfree : Disjoint Q.a1U (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico (Q.dTM m13 T hT).kQ T)
    (ht' : t ∈ Ico (Q.dTM m13 T hT).kQ T)
    (x : (Q.aMG (Q.dTM m13 T hT).kQ).carrier) :
    (Q.fk3 a b hab hK hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      ((Q.dTM m13 T hT).abr ⟨s, hs'⟩ x) =
        (Q.dTM m13 T hT).abr ⟨t, ht'⟩ x := by
  rw [Q.pnA, Q.pnA]
  let := Q.gEo T hT
  exact Q.pnG (Q.aBG T)
    (Q.cSR T hT).kQ T
    (fun u hu => Q.jNu T hT ⟨u, hu⟩)
    (fun t => (Q.cSR T hT).abr t)
    ((Q.flow (Q.aBG T)).eTd T
      (Q.cnc T hT))
    a b hab hK hfree s t hs ht hs' ht' ((Q.ipT T hT).symm x)
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (gKo)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem yoC (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point)
    (kN : Qj (𝓘(ℝ, ℝ)) (gI 3) ∞ gamma (Icc 0 (Real.sqrt tau)))
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau)) :
    ∃ p : zH G T 0 tau (gamma 0) (gamma (Real.sqrt tau)),
      p.curve = (fun s => gamma (Real.sqrt s)) ∧ ag5 G p = R.action := by
  have hsub (i : Fin R.count) : Icc (R.node i.castSucc) (R.node i.succ) ⊆ Icc 0 (Real.sqrt tau) :=
    (R.bem i).trans (R.eWj i)
  have hsrc (i : Fin R.count) : MapsTo gamma
      (Icc (R.node i.castSucc) (R.node i.succ)) (R.gauge i).source :=
    fun _ hs => R.source i (R.bem i hs)
  let theta (i : Fin R.count) (s : ℝ) := ((R.gauge i).lift (gamma s)).1
  let alpha (i : Fin R.count) (s : ℝ) := ((R.gauge i).lift (gamma s)).2
  have hlift (i : Fin R.count) := ((R.gauge i).smooth.comp (kN.mono (hsub i)) (hsrc i))
  have hv (i : Fin R.count) :
      (R.velocity i : ℝ → Qc ℝ (Fin 3))
        =ᵐ[volume.restrict (Icc (R.node i.castSucc) (R.node i.succ))]
          deriv (fun s => (alpha i s).val) := by
    filter_upwards [M08.gKo (R.monotone (Fin.castSucc_le_succ i))
      (fun s => (alpha i s).val) (R.velocity i) (R.primitive i)] with s hs
    exact hs.deriv.symm
  obtain ⟨p, hp, afT⟩ := l95 j5 kB R.node R.monotone R.first R.last
    gamma kN lB rfl rfl (fun i => (R.gauge i).index) theta alpha
    (fun i => (contMDiff_fst.comp_contMDiffOn (hlift i)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (fun i => (contMDiff_snd.comp_contMDiffOn (hlift i)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (fun i s hs => ((R.gauge i).right_inv (gamma s) (hsrc i hs)).symm) R.velocity hv
  refine ⟨p, hp, afT.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact l99 (R.gauge i) gamma (hsrc i)
    (R.monotone (Fin.castSucc_le_succ i)) (R.velocity i)
theorem yoD (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (p : ℕ → zH G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (hfinite : btD G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn (fun k r => (p k).curve (r ^ 2)) gamma atTop (Icc 0 (Real.sqrt tau)))
    {D : ℝ} (zQ : ∀ k,
      IntervalIntegrable (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
      (∫ r in 0..Real.sqrt tau, k6.aFz (p k) r) ≤ D)
    (afT : Tendsto (fun k => ag5 G (p k)) atTop
      (𝓝 (aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau))))) :
    ltG G T 0 tau (gamma 0) (gamma (Real.sqrt tau)) := by
  have hS : 0 < Real.sqrt tau := Real.sqrt_pos.mpr kB
  have hreg := yop j5 kB gamma kN lB p hfinite hlim zQ afT
  obtain ⟨R, hR, _⟩ := mag j5
    (show Real.sqrt tau / 2 ∈ Ioo 0 (Real.sqrt tau) from ⟨half_pos hS, half_lt_self hS⟩)
    p gamma kN hlim zQ afT
  obtain ⟨q, _, hq⟩ := yoC j5 kB gamma hreg lB R
  refine ⟨q, (k6.o1E hfinite q).mpr ?_⟩
  exact hq.trans (ynT j5 kB gamma kN lB R hfinite hR)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem ykr
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c theta A eta nO : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (lX : 0 < theta) (chP : theta < 1)
    (hA : S.n5.s9.radius + 5 < A) (jh : 0 < eta)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (hbound : ∀ (F : kW.{u}) (_hinitial : F.n5 = S.n5)
      (model : anL F.n5),
      HEq model S.apM.agW.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A),
      atT F model A eta e initial.chart →
      0 < F.parameters.h t → ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x))) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      cutoff ≤ bwj p.setup.epsilon c nO ∧
      (∀ (F : kW.{u}) (O : adG F)
        (inputs : a4C p nO cutoff F O),
        cCv p O inputs.old A eta theta ∧
        ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
          t ∈ abg O → wO (p.i - 1) ≤ t →
          ∀ i : Fin (F.event t hT).w6,
          ∀ x ∈ ((F.event t hT).caps i).carrier,
            c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF x) ∧
      foT.{u} p nO cutoff (cCw B nO) := by
  obtain ⟨pZK, l05, hlast, yl9, lGj⟩ :=
    ylM P P44 S p hp hB baZ hc
      lX chP hA jh hr akr hbound
  let cutoff := min pZK (bwj p.setup.epsilon c nO)
  have aix : 0 < cutoff :=
    lt_min l05 (gIh p.setup.epsilon_pos hc hr)
  have cQ : cutoff ≤ pZK := min_le_left _ _
  have hfloor : cutoff ≤ bwj p.setup.epsilon c nO := min_le_right _ _
  refine ⟨cutoff, aix, cQ.trans hlast, hfloor, ?_, lGj.cb3 cQ⟩
  intro F O inputs
  have adh : cCv p O inputs.old A eta theta :=
    yl9 F O (inputs.cb3 cQ)
  refine ⟨adh, ?_⟩
  intro t hT hn ht hstart i
  have z5 : F.n5 = S.n5 := by
    rw [inputs.old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS inputs.old.alW).anT
      S.apM.agW.flow :=
    (b2q O inputs.old.alW).trans bjw
  have hAF : F.n5.s9.radius + 5 < A := by
    rw [z5]
    exact hA
  apply fm5
    (O.aUS inputs.old.alW) hT i lX hAF ht.2
    (fun J U e initial comparison => hbound F z5 _ oq t hT hn i
      J U e initial comparison
        (F.parameters.h_pos t (F.ao7 (F.aiI hT))))
  exact adh t hT ht hstart i
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT.Proofs.wI
theorem yks
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c nO cutoff rho A eta theta : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (aix : cutoff ≤ bwj p.setup.epsilon c nO)
    (ahL : ∀ (F : kW.{u}) (O : adG F),
      a4C p nO cutoff F O →
      ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      t ∈ abg O → wO (p.i - 1) ≤ t →
      ∀ i : Fin (F.event t hT).w6,
      ∀ x ∈ ((F.event t hT).caps i).carrier,
        c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF x)
    (avoid : l9f.{u} p nO cutoff rho A eta theta)
    (minimize : pZd.{u} p nO cutoff rho)
    (caps : ∀ (F : kW.{u}) (O : adG F)
      (inputs : a4C p nO cutoff F O),
      cCv p O inputs.old A eta theta) :
    l9A.{u} p nO cutoff rho (wO (p.i + 1))
      (aPZ p / (4 * p.setup.epsilon))
      (p.kappa (Fin.last p.i) * bJB B (p.r (Fin.last p.i)) ^ 3 / 8) := by
  intro F O inputs D hnew _hlow abo
  obtain ⟨H⟩ := yko P D
  obtain ⟨C, avZ⟩ := avoid F O inputs D H hnew abo (caps F O inputs)
  obtain ⟨M⟩ := minimize F O inputs D H hnew abo C avZ
  exact ⟨H, yl4 P P44 S p hp hB baZ hc
    hr akr aix inputs H hnew C avZ M (ykQ H)
      (ahL F O inputs)⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
open aaH
theorem lSG
    {M : Type u} [Qa M]
    [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (x : M) :
    aje g D x = Real.sqrt (aOX g D.aF x) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qf (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  have hsup : aje g D x = ‖mvfderiv (𝓡 3) D.aF x‖ := by
    rw [← ContinuousLinearMap.sSup_sphere_eq_norm]
    apply congrArg sSup
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v.1, ?_, Real.norm_eq_abs _⟩
      rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner]
      change Real.sqrt (g.inner x v.1 v.1) = 1
      rw [v.2, Real.sqrt_one]
    · rintro ⟨v, hv, rfl⟩
      have hv' : g.inner x v v = 1 := by
        change inner ℝ v v = 1
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv]
        norm_num
      exact ⟨⟨v, hv'⟩, (Real.norm_eq_abs _).symm⟩
  have ays : InnerProductSpace.toDual ℝ (Qf (𝓡 3) x)
      (D.gradient D.aF x) = mvfderiv (𝓡 3) D.aF x := by
    ext v
    exact D.aha D.aF x v
  rw [hsup, ← ays, LinearIsometryEquiv.norm_map, norm_eq_sqrt_real_inner]
  exact congrArg Real.sqrt (D.d3p D.aF x)
namespace aaH
theorem x3s
    {n : ℕ} {M : Type u} [Qa M]
    [Qg (Qc ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {J : Set ℝ} (G : bY n M J) {U : Set M}
    {q : ℝ × M → ℝ} (hU : IsOpen U)
    (hq : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ q (J ×ˢ U)) :
    Qn (fun p : ℝ × M =>
      aOX (G.metric p.1) (fun y => q (p.1, y)) p.2) (J ×ˢ U) := by
  classical
  let B : (p : ℝ × M) → MultilinearMap ℝ (fun _ : Fin 2 => Qf (𝓡 n) p.2) ℝ :=
    fun p => MultilinearMap.mk' (R := ℝ)
      (fun v => mvfderiv (𝓡 n) (fun y => q (p.1, y)) p.2 (v 0) *
        mvfderiv (𝓡 n) (fun y => q (p.1, y)) p.2 (v 1))
      (by
        intro v i a b
        fin_cases i <;> simp [Function.update, map_add, add_mul, mul_add])
      (by
        intro v i c a
        fin_cases i <;> simp [Function.update, map_smul, smul_eq_mul, mul_assoc, mul_left_comm])
  have htrace := gwr G hU B (by
    intro V hV hVU X Y hX hY
    exact ((cf2 hV
      (hq.mono (prod_mono subset_rfl hVU)) hX).mul
      (cf2 hV
        (hq.mono (prod_mono subset_rfl hVU)) hY)).continuousOn)
  simpa only [aOX, B, MultilinearMap.mk'_apply, pow_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using htrace
end aaH
namespace bY
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {J : Set ℝ}
theorem x3t (G : bY 3 M J) :
    Qn (fun p : ℝ × M =>
      aje (G.metric p.1) (G.connection p.1) p.2) (J ×ˢ univ) := by
  have h := (aaH.x3s G
    isOpen_univ G.bAa).sqrt
  simpa only [lSG] using h
theorem x3u (G : bY 3 M J)
    {T : ℝ} (hT : T ∈ J) {A : Set M} (hA : Qe A) :
    TendstoUniformlyOn
      (fun t x => aje (G.metric t) (G.connection t) x)
      (fun x => aje (G.metric T) (G.connection T) x) (𝓝[J] T) A := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨V, hV, hbound⟩ := hA.mem_uniformity_of_prod
    (f := fun t x => aje (G.metric t) (G.connection t) x)
    (G.x3t.mono (prod_mono subset_rfl (subset_univ A)))
    hT (Metric.dist_mem_uniformity hε)
  filter_upwards [hV] with t ht x hx
  have hb : dist (aje (G.metric t) (G.connection t) x)
      (aje (G.metric T) (G.connection T) x) < ε := hbound t ht x hx
  rwa [dist_comm] at hb
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
theorem pSR {X : Type*} [Nonempty X] (f g : X → ℝ)
    (hg : BddAbove (range g)) (ε : ℝ) (hfg : ∀ x, |f x - g x| ≤ ε) :
    |sSup (range f) - sSup (range g)| ≤ ε := by
  have hfg' (x : X) : f x ≤ g x + ε := by
    have := (abs_sub_le_iff.mp (hfg x)).1
    linarith
  have hgf' (x : X) : g x ≤ f x + ε := by
    have := (abs_sub_le_iff.mp (hfg x)).2
    linarith
  have hf : BddAbove (range f) := by
    refine ⟨sSup (range g) + ε, ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith [hfg' x, le_csSup hg (mem_range_self x)]
  have afkI : sSup (range f) ≤ sSup (range g) + ε := by
    apply csSup_le (range_nonempty f)
    rintro _ ⟨x, rfl⟩
    linarith [hfg' x, le_csSup hg (mem_range_self x)]
  have afkJ : sSup (range g) ≤ sSup (range f) + ε := by
    apply csSup_le (range_nonempty g)
    rintro _ ⟨x, rfl⟩
    linarith [hgf' x, le_csSup hf (mem_range_self x)]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
end PoincareMT.aho
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem l5k
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qe A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ S : Set (H.aej g9), S.Nonempty → S ⊆ A →
      |sSup (range (fun x : S => H.reference.scalar t (x : H.aej g9))) -
        aem (H.awp g9) (H.agV g9) S| < ε := by
  have hcont := (g9.acO 3 (H.aej g9) (H.awp g9)
    (H.agV g9)).atH.continuous
  have hbounded := (hA.image hcont).bddAbove
  have huniform := Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) (ε / 2) (by positivity)
  filter_upwards [huniform] with t ht
  intro S hS hSA
  let _ : Nonempty S := nonempty_subtype.mpr hS
  have x2W : BddAbove (range (fun x : S =>
      (H.agV g9).aF (x : H.aej g9))) := by
    apply hbounded.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, hSA x.property, rfl⟩
  have h := aho.pSR
    (fun x : S => H.reference.scalar t (x : H.aej g9))
    (fun x : S => (H.agV g9).aF (x : H.aej g9))
    x2W (ε / 2) (fun x => by
      simpa only [Real.dist_eq, abs_sub_comm] using (ht x (hSA x.property)).le)
  exact h.trans_lt (by linarith)
end PoincareMT.zX
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aho
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
theorem pS1 (U : Opens M) (g : RiemannianMetric 3 M)
    (gU : RiemannianMetric 3 U)
    (d7 : ∀ (x : U) (v w : Qf (𝓡 3) x),
      g.inner (x : M) (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w) = gU.inner x v w)
    {γ : ℝ → U} (hγ : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1)) :
    g.pathELength (Subtype.val ∘ γ) 0 1 = gU.pathELength γ 0 1 :=
  adY.pDQ gU g
    (U := univ) (fun _ _ => contMDiff_subtype_val.contMDiffAt)
    (fun x _ v w => d7 x v w) hγ (subset_univ _)
private theorem x2o (g : RiemannianMetric 3 M)
    {γ δ : ℝ → M} (h : EqOn γ δ (Icc (0 : ℝ) 1)) :
    g.pathELength γ 0 1 = g.pathELength δ 0 1 := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_congr h
theorem pS2 (U : Opens M) (g : RiemannianMetric 3 M)
    (gU : RiemannianMetric 3 U)
    (d7 : ∀ (x : U) (v w : Qf (𝓡 3) x),
      g.inner (x : M) (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w) = gU.inner x v w)
    (K : Set M) (hKU : K ⊆ U) (x y : U) :
    adk gU ((Subtype.val : U → M) ⁻¹' K) x y =
      adk g K (x : M) (y : M) := by
  unfold adk
  congr 1
  ext L
  constructor
  · rintro ⟨γ, hγ, h0, h1, hK, rfl⟩
    refine ⟨Subtype.val ∘ γ,
      contMDiff_subtype_val.comp_contMDiffOn hγ,
      by simp [h0], by simp [h1], ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hK ⟨t, ht, rfl⟩
    · exact (pS1 U g gU d7 hγ).symm
  · rintro ⟨γ, hγ, h0, h1, hK, rfl⟩
    let δ : ℝ → U := chX U x ∘ γ
    have gJc : EqOn (Subtype.val ∘ δ) γ (Icc (0 : ℝ) 1) := by
      intro t ht
      exact exY U x (hKU (hK ⟨t, ht, rfl⟩))
    have hδ : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 δ (Icc (0 : ℝ) 1) := by
      apply adY.pDP (U := U) _ hγ
        (fun z hz => hKU (hK hz))
      intro z hz
      have hk : ContMDiffWithinAt (𝓡 3) (𝓡 3) ∞ (chX U x) U z := by
        rw [← ContMDiffWithinAt.subtypeVal_comp_iff U]
        exact contMDiffWithinAt_id.congr_of_mem
          (fun w hw => exY U x hw) hz
      exact hk.contMDiffAt (U.isOpen.mem_nhds hz)
    refine ⟨δ, hδ, ?_, ?_, ?_, ?_⟩
    · apply Subtype.ext
      exact (gJc (by norm_num)).trans h0
    · apply Subtype.ext
      exact (gJc (by norm_num)).trans h1
    · rintro _ ⟨t, ht, rfl⟩
      change (Subtype.val ∘ δ) t ∈ K
      rw [gJc ht]
      exact hK ⟨t, ht, rfl⟩
    · exact (x2o g gJc).symm.trans
        (pS1 U g gU d7 hδ)
theorem pS0 (U : Opens M) (g : RiemannianMetric 3 M)
    (gU : RiemannianMetric 3 U)
    (d7 : ∀ (x : U) (v w : Qf (𝓡 3) x),
      g.inner (x : M) (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w) = gU.inner x v w)
    (K : Set M) (hKU : K ⊆ U) :
    aog gU ((Subtype.val : U → M) ⁻¹' K) = aog g K := by
  unfold aog
  congr 1
  ext L
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(⟨x.val.val, x.property⟩, ⟨y.val.val, y.property⟩),
      (pS2 U g gU d7 K hKU x.val y.val).symm⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨(⟨⟨x.val, hKU x.property⟩, x.property⟩,
      ⟨⟨y.val, hKU y.property⟩, y.property⟩), ?_⟩
    exact pS2 U g gU d7 K hKU
      ⟨x.val, hKU x.property⟩ ⟨y.val, hKU y.property⟩
end PoincareMT.aho
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.amn
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [Qa M] [Qg E M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ}
def c27 (N : amn g epsilon) (h : RiemannianMetric 3 M) :
    RiemannianMetric 3 N.model.carrier :=
  RiemannianMetric.Induced.aOU (ac3 h N.scale N.iO)
    N.forward N.aa6 N.flH
@[simp] theorem x1D (N : amn g epsilon) :
    N.c27 g = N.aOH := rfl
theorem x1E
    (N : amn g epsilon) (h : RiemannianMetric 3 M)
    {f : E → N.model.carrier} {U : Set E} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U) {x : E} (hx : x ∈ U) :
    (N.c27 h).c7 f x =
      N.scale • h.c7 (N.forward ∘ f) x := by
  ext v w
  change N.scale * h.inner (N.forward (f x))
    (mfderiv (𝓡 3) (𝓡 3) N.forward (f x) (mfderiv (𝓡 3) (𝓡 3) f x v))
    (mfderiv (𝓡 3) (𝓡 3) N.forward (f x) (mfderiv (𝓡 3) (𝓡 3) f x w)) =
    N.scale * h.inner (N.forward (f x))
      (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) x v)
      (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) x w)
  rw [mfderiv_comp x ((N.aa6 (f x)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
  rfl
theorem pSM
    (N : amn g epsilon) (h : RiemannianMetric 3 M)
    {f : E → N.model.carrier} {U : Set E} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U) {x : E} (hx : x ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j ((N.c27 h).c7 f) x =
      N.scale • iteratedFDeriv ℝ j (h.c7 (N.forward ∘ f)) x := by
  have heq : (N.c27 h).c7 f =ᶠ[𝓝 x]
      (fun y => N.scale • h.c7 (N.forward ∘ f) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact N.x1E h hU hf hy
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  apply iteratedFDeriv_const_smul_apply'
  exact (h.aii
    ((N.aa6 (f x)).comp x (hf.contMDiffAt (hU.mem_nhds hx)))).of_le
    (by exact_mod_cast le_top)
theorem x1F
    (N : amn g epsilon) (h₁ h₂ : RiemannianMetric 3 M)
    {f : E → N.model.carrier} {U : Set E} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U) {x : E} (hx : x ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j ((N.c27 h₁).c7 f -
      (N.c27 h₂).c7 f) x =
      N.scale • (iteratedFDeriv ℝ j (h₁.c7 (N.forward ∘ f)) x -
        iteratedFDeriv ℝ j (h₂.c7 (N.forward ∘ f)) x) := by
  change iteratedFDeriv ℝ j (fun y => (N.c27 h₁).c7 f y -
    (N.c27 h₂).c7 f y) x = _
  have hfy := hf.contMDiffAt (hU.mem_nhds hx)
  rw [fun_iteratedFDeriv_sub_apply
    (((N.c27 h₁).aii hfy).of_le
      (by exact_mod_cast le_top))
    (((N.c27 h₂).aii hfy).of_le
      (by exact_mod_cast le_top)),
    N.pSM h₁ hU hf hx,
    N.pSM h₂ hU hf hx, smul_sub]
end PoincareMT.amn
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.amn
open aho.byV
variable {M : Type*} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ}
theorem x1J (N : amn g epsilon)
    (D : aO g) (hepsilon : epsilon ≤ c28)
    {x : M} (hx : x ∈ N.carrier) :
    D.aF x / 7 < N.scale ∧ N.scale < D.aF x / 5 := by
  have h := N.l44 D hepsilon (N.inverse x)
  rw [N.z7 hx, inv_mul_eq_div] at h
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hl' : 5 * N.scale < D.aF x :=
    (lt_div_iff₀ N.iO).mp (by linarith)
  have hu' : D.aF x < 7 * N.scale :=
    (div_lt_iff₀ N.iO).mp (by linarith)
  constructor <;> linarith
end PoincareMT.amn
namespace PoincareMT.zX
open aho.byV
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pSO
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28) (x : H.aej g9)
    (hpos : 0 < (H.agV g9).aF x) :
    ∀ᶠ t in 𝓝[<] T,
      ∀ N : amn ((H.am8 g9).metric t) H.epsilon,
        x ∈ N.carrier →
        (H.agV g9).aF x / 14 < N.scale ∧
        N.scale < 2 * (H.agV g9).aF x / 5 := by
  have hscalar := H.cTE g9 x
  have nW : ∀ᶠ t in 𝓝[<] T,
      (H.agV g9).aF x / 2 < H.reference.scalar t x :=
    hscalar.eventually (eventually_gt_nhds (by linarith :
      (H.agV g9).aF x / 2 <
        (H.agV g9).aF x))
  have apz : ∀ᶠ t in 𝓝[<] T,
      H.reference.scalar t x < 2 * (H.agV g9).aF x :=
    hscalar.eventually (eventually_lt_nhds (by linarith :
      (H.agV g9).aF x <
        2 * (H.agV g9).aF x))
  filter_upwards [nW, apz, self_mem_nhdsWithin] with t nW apz ht
  intro N hx
  obtain ⟨jg, bvy⟩ := N.x1J
    ((H.am8 g9).connection t) hepsilon hx
  rw [H.dVb g9 ht.ne] at jg bvy
  constructor <;> linarith
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x0O
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qe A) :
    ∃ s K : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 < K ∧
      ∀ t ∈ Ico s T, ∀ x ∈ A,
        (H.reference.flow.connection t).iQ x ≤ K := by
  obtain ⟨B, hB⟩ := hA.bddAbove_image
    (H.agV g9).ayr.continuousOn
  have lZ := Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) 1 zero_lt_one
  obtain ⟨a, haT, lZ⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp lZ
  obtain ⟨s, hs, hsT⟩ := exists_between (max_lt haT H.reference.ag9)
  have bcL := (le_max_right a H.reference.kQ).trans_lt hs
  refine ⟨s, 13 * max (B + 1) (Real.exp 4), bcL, hsT, by positivity, ?_⟩
  intro t ht x hx
  apply H.pRQ g9 ⟨bcL.le.trans ht.1, ht.2⟩
  have hdist := lZ ⟨(le_max_left a H.reference.kQ).trans_lt (hs.trans_le ht.1),
    ht.2⟩ x hx
  have j4 := hB ⟨x, hx, rfl⟩
  rw [Real.dist_eq] at hdist
  have := (abs_sub_lt_iff.mp hdist).2
  linarith
theorem pSt
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qe A) :
    ∃ s K : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 < K ∧
      ∀ t ∈ Ico s T, ∀ x ∈ A, ∀ v : Qf (𝓡 3) x,
        (H.awp g9).inner x v v ≤
          Real.exp (6 * K * (T - t)) * ((H.am8 g9).metric t).inner x v v ∧
        ((H.am8 g9).metric t).inner x v v ≤
          Real.exp (6 * K * (T - t)) * (H.awp g9).inner x v v := by
  obtain ⟨s, K, bcL, hsT, hK, hbound⟩ := H.x0O g9 hA
  refine ⟨s, K, bcL, hsT, hK, ?_⟩
  intro t ht x hx v
  have hb := H.xZV g9 x.property
    (bcL.le.trans ht.1) ht.2 hK.le
    (fun u hu => hbound u ⟨ht.1.trans hu.1, hu.2⟩ x hx) v
  have hold : ((H.am8 g9).metric t).inner x v v =
      (H.reference.flow.metric t).inner (x : M) v v :=
    H.dqZ g9 ht.2.ne x v v
  rw [hold, H.x0P]
  constructor
  · simpa only [show 2 * (3 : ℝ) = 6 by norm_num] using hb.2
  · have hmul := mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos (6 * K * (T - t))).le
    have hexp : Real.exp (6 * K * (T - t)) * Real.exp (-2 * (3 : ℝ) * K * (T - t)) = 1 := by
      rw [← Real.exp_add]
      have he : 6 * K * (T - t) + -2 * (3 : ℝ) * K * (T - t) = 0 := by ring
      rw [he, Real.exp_zero]
    simpa only [← mul_assoc, hexp, one_mul] using hmul
theorem izr
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qe A) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝[<] T, ∀ x ∈ A, ∀ v : Qf (𝓡 3) x,
      (H.awp g9).cV x v ≤
        c * ((H.am8 g9).metric t).cV x v ∧
      ((H.am8 g9).metric t).cV x v ≤
        c * (H.awp g9).cV x v := by
  obtain ⟨s, K, _, hsT, _, hbound⟩ :=
    H.pSt g9 hA
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hexp : Tendsto (fun t : ℝ => Real.exp (6 * K * (T - t))) (𝓝[<] T) (𝓝 1) := by
    have hd : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝 (T - T)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [Function.comp_def, sub_self, mul_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto (6 * K * (T - T))).comp (hd.const_mul (6 * K))
  have cQ := hexp.eventually_lt_const (show 1 < c ^ 2 by nlinarith)
  filter_upwards [Ico_mem_nhdsLT hsT, cQ] with t ht hc' x hx v
  obtain ⟨h1, h2⟩ := hbound t ht x hx v
  have hg : 0 ≤ ((H.am8 g9).metric t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (((H.am8 g9).metric t).pos x v hv).le
  have hTg : 0 ≤ (H.awp g9).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((H.awp g9).pos x v hv).le
  have yT (a b : ℝ) (hb : 0 ≤ b) (hab : a ≤ Real.exp (6 * K * (T - t)) * b) :
      Real.sqrt a ≤ c * Real.sqrt b := by
    have hh := Real.sqrt_le_sqrt (hab.trans (mul_le_mul_of_nonneg_right hc'.le hb))
    rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hcpos.le] at hh
  exact ⟨yT _ _ hg h1, yT _ _ hTg h2⟩
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pSw
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qe A)
    (hpos : ∀ x ∈ A, 0 < (H.agV g9).aF x) (p : ℝ) :
    TendstoUniformlyOn (fun t (x : H.aej g9) => (H.reference.scalar t x) ^ p)
      (fun x => ((H.agV g9).aF x) ^ p) (𝓝[<] T) A := by
  obtain ⟨a, ha, jG⟩ := hA.exists_forall_le'
    (H.agV g9).ayr.continuousOn hpos
  let δ : ℝ := a / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let G := H.am8 g9
  have afe : Qn
      (fun z : ℝ × H.aej g9 =>
        (max δ ((G.connection z.1).aF z.2)) ^ p)
      (Ioc H.reference.kQ T ×ˢ A) := by
    apply (continuousOn_const.sup
      (G.bAa.continuousOn.mono
        (prod_mono subset_rfl (subset_univ A)))).rpow_const
    intro z hz
    exact Or.inl (hδ.trans_le (le_max_left _ _)).ne'
  have huniform : TendstoUniformlyOn
      (fun t (x : H.aej g9) => (max δ ((G.connection t).aF x)) ^ p)
      (fun x => (max δ ((G.connection T).aF x)) ^ p)
      (𝓝[Ioc H.reference.kQ T] T) A := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨V, hV, hbound⟩ := hA.mem_uniformity_of_prod
      (f := fun t x => (max δ ((G.connection t).aF x)) ^ p)
      afe ⟨H.reference.ag9, le_rfl⟩ (Metric.dist_mem_uniformity hε)
    filter_upwards [hV] with t ht x hx
    have hb : dist ((max δ ((G.connection t).aF x)) ^ p)
        ((max δ ((G.connection T).aF x)) ^ p) < ε := hbound t ht x hx
    rwa [dist_comm] at hb
  have hfilter : 𝓝[<] T ≤ 𝓝[Ioc H.reference.kQ T] T :=
    nhdsWithin_le_of_mem (Ioc_mem_nhdsLT H.reference.ag9)
  have lZ := Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) δ hδ
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hfilter (Metric.tendstoUniformlyOn_iff.mp huniform ε hε), lZ,
    self_mem_nhdsWithin] with t ht lZ htT x hx
  have hT : δ ≤ (G.connection T).aF x := by
    rw [H.ec6 g9]
    exact (show δ ≤ a by dsimp [δ]; linarith).trans (jG x hx)
  have ht' : δ ≤ (G.connection t).aF x := by
    rw [H.dVb g9 htT.ne]
    have h := lZ x hx
    rw [Real.dist_eq] at h
    have h' := (abs_sub_lt_iff.mp h).1
    have hl := jG x hx
    dsimp [δ] at hδ h' ⊢
    linarith
  have h := ht x hx
  rw [max_eq_right hT, max_eq_right ht', H.ec6 g9,
    H.dVb g9 htT.ne] at h
  exact h
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def c3c (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty)
    (b : F.alS ⊕ PUnit.{u + 1}) :
    c0H
      (fun t => (H.aYf g9 t).slice)
      (fun t => (H.aYf g9 t).metric)
      (H.cTH g9) :=
  match b with
  | .inl b => H.fon g9 b
  | .inr _ => H.cnX g9 hΩ
theorem pUe (H : zX F T M)
    (g9 : kD.{u}) (b : F.alS)
    (p : (F.box b).interval × (F.box b).carrier.carrier) :
    (⟨p.1, (H.fon g9 b).forward p.1 p.1.property p.2⟩ : H.bQe g9) =
      H.bQd g9 ⟨p.1, (F.box b).forward p.1 p.1.property p.2⟩ := rfl
theorem x7G (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty)
    (b : F.alS ⊕ PUnit.{u + 1}) :
    letI := H.dVd g9
    Topology.IsOpenEmbedding (fun p : (H.c3c g9 hΩ b).interval ×
      (H.c3c g9 hΩ b).carrier.carrier =>
        (⟨p.1, (H.c3c g9 hΩ b).forward p.1 p.1.property p.2⟩ :
          H.bQe g9)) := by
  let := H.dVd g9
  cases b with
  | inl b =>
      exact (H.l6a g9).comp (F.ctu b)
  | inr b =>
      have heq : (fun p : Ioc H.reference.kQ T × H.aej g9 =>
          (⟨p.1, (H.cnX g9 hΩ).forward p.1 p.1.property p.2⟩ :
            H.bQe g9)) = H.bQg g9 :=
        funext (H.jWW g9 hΩ)
      change Topology.IsOpenEmbedding (fun p : Ioc H.reference.kQ T ×
        H.aej g9 =>
          (⟨p.1, (H.cnX g9 hΩ).forward p.1 p.1.property p.2⟩ :
            H.bQe g9))
      rw [heq]
      exact H.l6c g9
theorem x7H (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty)
    (t : ℝ) (x : (H.aYf g9 t).slice.carrier) :
    ∃ b, ∃ ht : t ∈ (H.c3c g9 hΩ b).interval,
      ∃ y, (H.c3c g9 hΩ b).forward t ht y = x := by
  by_cases ht : t = T
  · subst t
    refine ⟨.inr PUnit.unit, ⟨H.reference.ag9, le_rfl⟩,
      H.aQH g9 x, ?_⟩
    change (H.cnX g9 hΩ).forward T _ (H.aQH g9 x) = x
    rw [H.l5R g9]
    exact (H.aQH g9).symm_apply_apply x
  · obtain ⟨b, hb, y, hy⟩ := F.bIK t ((H.bA7 g9 ht).symm x)
    refine ⟨.inl b, hb, y, ?_⟩
    change H.bA7 g9 ht ((F.box b).forward t hb y) = x
    rw [hy, Homeomorph.apply_symm_apply]
theorem pUf
    (H : zX F T M) (g9 : kD.{u})
    (hΩ : H.reference.anV.Nonempty) (b : F.alS)
    (t : ℝ) (ht : t ∈ (F.box b).interval) (hc : t ∈ Ioc H.reference.kQ T)
    (x : (F.box b).carrier.carrier) (y : H.aej g9)
    (heq : (H.fon g9 b).forward t ht x = (H.cnX g9 hΩ).forward t hc y)
    (s : ℝ) (hs : s ∈ (F.box b).interval) (hs' : s ∈ Ioc H.reference.kQ T) :
    (H.fon g9 b).forward s hs x = (H.cnX g9 hΩ).forward s hs' y := by
  have hsig := congrArg (fun z : (H.aYf g9 t).slice.carrier =>
    (⟨t, z⟩ : H.bQe g9)) heq
  change (⟨t, (H.fon g9 b).forward t ht x⟩ : H.bQe g9) = _ at hsig
  rw [H.pUe g9 b (⟨t, ht⟩, x),
    H.jWW g9 hΩ (⟨t, hc⟩, y)] at hsig
  have hnew := H.x7I g9 b x y hc ht hsig.symm hs' hs
  rw [← H.pUe g9 b (⟨s, hs⟩, x),
    ← H.jWW g9 hΩ (⟨s, hs'⟩, y)] at hnew
  exact (eq_of_heq (Sigma.mk.inj_iff.mp hnew).2).symm
theorem x7J
    (H : zX F T M) (g9 : kD.{u})
    (hΩ : H.reference.anV.Nonempty) (b c : F.alS ⊕ PUnit.{u + 1})
    (t : ℝ) (ht : t ∈ (H.c3c g9 hΩ b).interval)
    (hc : t ∈ (H.c3c g9 hΩ c).interval)
    (x : (H.c3c g9 hΩ b).carrier.carrier)
    (y : (H.c3c g9 hΩ c).carrier.carrier)
    (heq : (H.c3c g9 hΩ b).forward t ht x =
      (H.c3c g9 hΩ c).forward t hc y)
    (s : ℝ) (hs : s ∈ (H.c3c g9 hΩ b).interval)
    (hs' : s ∈ (H.c3c g9 hΩ c).interval) :
    (H.c3c g9 hΩ b).forward s hs x =
      (H.c3c g9 hΩ c).forward s hs' y := by
  cases b with
  | inl b =>
      cases c with
      | inl c =>
          have hbase := (H.bA7 g9 (H.eV1 b ht)).injective heq
          exact congrArg (H.bA7 g9 (H.eV1 b hs))
            (F.aAZ b c t ht hc x y hbase s hs hs')
      | inr c => exact H.pUf g9 hΩ b t ht hc x y heq s hs hs'
  | inr b =>
      cases c with
      | inl c =>
          exact (H.pUf g9 hΩ c t hc ht y x heq.symm s hs' hs).symm
      | inr c =>
          have hxy := ((H.cnX g9 hΩ).az5 t ht).injective heq
          exact congrArg ((H.cnX g9 hΩ).forward s hs) hxy
def x7K (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty) :
    uO.{u} where
  slice t := (H.aYf g9 t).slice
  interval := H.cTH g9
  aJd := H.x7L g9
  cAw := H.x7M g9
  aXf := H.x7N g9
  metric t := (H.aYf g9 t).metric
  connection t := (H.aYf g9 t).connection
  esJ := H.dVd g9
  dni := H.x7D g9
  gxd := H.x7C g9
  cf8 := H.x7B g9
  dBs := H.x7E g9
  alS := F.alS ⊕ PUnit.{u + 1}
  box := H.c3c g9 hΩ
  ctu := H.x7G g9 hΩ
  bIK := H.x7H g9 hΩ
  aAZ := H.x7J g9 hΩ
def bA6 (H : zX F T M)
    (g9 : kD.{u}) (hΩ : H.reference.anV.Nonempty) :
    awo F T where
  extended := H.x7K g9 hΩ
  eVy := H.l56 g9
  bhC := H.jWY g9
  forward t ht := H.bA7 g9 (fun heq => H.eVx (heq ▸ ht))
  inverse t ht := (H.bA7 g9 (fun heq => H.eVx (heq ▸ ht))).symm
  aa6 t ht := H.izW g9 _
  yF t ht := H.l53 g9 _
  tA t ht := (H.bA7 g9 _).symm_apply_apply
  z7 t ht := (H.bA7 g9 _).apply_symm_apply
  amg t ht := H.l54 g9 _
  aBH t ht := H.x7O g9 _
  btZ := H.bQd g9
  fnO := H.pUc g9
  cKa t ht x := rfl
  iyo := H.l6a g9
  iyn := H.x7P g9
  aAZ b t ht x := by
    refine ⟨.inl b, x, 1, by norm_num, ?_⟩
    intro s hs _
    exact ⟨hs, rfl⟩
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff Bundle
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
def fol :
    Ioc H.reference.kQ T × (H.aYf g9 T).slice.carrier →
      H.bQe g9 :=
  H.bQg g9 ∘ Prod.map id (H.aQH g9)
@[simp] theorem x7c
    (p : Ioc H.reference.kQ T × (H.aYf g9 T).slice.carrier) :
    (H.fol g9 p).1 = (p.1 : ℝ) :=
  H.jW0 g9 _
theorem x7d (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T)
    (hlt : t < T) (x : (H.aYf g9 T).slice.carrier) :
    H.fol g9 (⟨t, ht⟩, x) = H.bQd g9
      (⟨t, H.reference.forward t ⟨le_of_lt ht.1, hlt⟩ (H.eVZ g9 x)⟩ : F.point) :=
  H.fZq g9 t ht hlt (H.aQH g9 x)
@[simp] theorem x7g
    (x : (H.aYf g9 T).slice.carrier) :
    H.fol g9 (⟨T, ⟨H.reference.ag9, le_rfl⟩⟩, x) =
      (⟨T, x⟩ : H.bQe g9) := by
  change H.bQg g9
    (⟨T, ⟨H.reference.ag9, le_rfl⟩⟩, H.aQH g9 x) = _
  rw [H.gJt g9, Homeomorph.symm_apply_apply]
theorem x7h :
    @IsOpenEmbedding
      (Ioc H.reference.kQ T × (H.aYf g9 T).slice.carrier)
      (H.bQe g9) _ (H.dVd g9) (H.fol g9) := by
  let _ := H.dVd g9
  exact (H.l6c g9).comp
    (IsOpenEmbedding.id.prodMap (H.aQH g9).isOpenEmbedding)
theorem x7Q :
    range (H.fol g9) = range (H.bQg g9) := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, H.aQH g9 p.2), rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨(p.1, (H.aQH g9).symm p.2), ?_⟩
    change H.bQg g9
      (p.1, H.aQH g9 ((H.aQH g9).symm p.2)) = _
    rw [Homeomorph.apply_symm_apply]
theorem x7i :
    range (H.bQd g9) ∪ range (H.fol g9) = univ := by
  rw [H.x7Q g9]
  exact H.x7R g9
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem axp.adgB :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qg (Qc ℝ (Fin 3)) M]
      [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ (K : Set M), Qe K → K ⊆ H.X →
      ∃ B : ℕ, ∀ (m : ℕ) (N : Fin m → d9 g),
        (∀ i, (N i).epsilon = H.epsilon) →
        (∀ i, (N i).center ∈ K) →
        (∀ i j, i < j → (N j).center ∉ (N i).carrier) →
        m ≤ B := by
  obtain ⟨oB, hpos, hcap, jg⟩ :=
    d9.b1i.{u} (α := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H cQ K hK hKX
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  by_cases rSs : K = ∅
  · refine ⟨0, ?_⟩
    intro m N _hepsilon akf _hhistory
    cases m with
    | zero => exact le_rfl
    | succ m =>
      have hx := akf (0 : Fin (m + 1))
      rw [rSs] at hx
      exact False.elim hx
  have hcover : K ⊆ ⋃ R ∈ H.vP, R.carrier := by
    intro x hx
    obtain ⟨R, hR, hcenter⟩ := H.bCK x (hKX hx)
    refine mem_iUnion₂.mpr ⟨R, hR, ?_⟩
    rw [← hcenter]
    exact R.abQ R.aay
  obtain ⟨F, gPa, gxX, c14⟩ :=
    hK.elim_finite_subcover_image
      (b := H.vP) (c := fun R : d9 g => R.carrier)
      (fun R _ => R.rO) hcover
  have adgC : F.Nonempty := by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr rSs
    obtain ⟨R, hR, _⟩ := mem_iUnion₂.mp (c14 hx)
    exact ⟨R, hR⟩
  obtain ⟨R0, _, ai4⟩ :=
    Set.exists_min_image F (fun R : d9 g => R.scale) gxX adgC
  let r : ℝ := R0.scale / 2
  have hr : 0 < r := half_pos R0.iO
  have jG (N : d9 g) (hepsilon : N.epsilon = H.epsilon)
      (hcenter : N.center ∈ K) : r < N.scale := by
    obtain ⟨R, hR, hRN⟩ := mem_iUnion₂.mp (c14 hcenter)
    have a2H : R.epsilon ≤ oB := by
      rw [H.aR8 R (gPa hR)]
      exact cQ
    have aY0 : N.epsilon ≤ oB := by
      rw [hepsilon]
      exact cQ
    have hinter : (R.carrier ∩ N.carrier).Nonempty :=
      ⟨N.center, hRN, N.abQ N.aay⟩
    have hratio := (jg R N a2H aY0 hinter).2
    have kF : (1 / 2 : ℝ) < N.scale / R.scale := by
      linarith [(abs_lt.mp hratio).1]
    have ad7 := (lt_div_iff₀ R.iO).mp kF
    have afCn : R0.scale ≤ R.scale := ai4 R hR
    dsimp only [r]
    linarith
  let L : ℝ := H.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  have d8G : H.epsilon ≤ 1 / 200 := cQ.trans hcap
  have yT : 0 < Real.sqrt (1 - H.epsilon) :=
    Real.sqrt_pos.mpr (by linarith)
  let d : ℝ := r * Real.sqrt (1 - H.epsilon) * L
  have hd : 0 < d := mul_pos (mul_pos hr yT) hL
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qc ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have aao : 0 < ENNReal.ofReal (d / 3) :=
    ENNReal.ofReal_pos.mpr (div_pos hd (by norm_num))
  obtain ⟨T, adgD, bdn⟩ :=
    EMetric.totallyBounded_iff.mp hK.totallyBounded (ENNReal.ofReal (d / 3)) aao
  let : Fintype T := adgD.fintype
  refine ⟨Fintype.card T, ?_⟩
  intro m N hepsilon akf ddr
  have rSt (i j : Fin m) (hij : i < j) :
      ENNReal.ofReal d ≤ edist (N i).center (N j).center := by
    have hc := ((N i).aDr (N i).center).mp
      (N i).aay
    have adgE : (N i).aDE (N i).center = L := by
      simp only [d9.aDE, if_pos hc.1, hc.2, abs_zero, sub_zero,
        hepsilon i, L]
    have adgF : (N i).aDE (N j).center = 0 := by
      simp only [d9.aDE, if_neg (ddr i j hij)]
    have ahb := (N i).ctK (N i).center (N j).center
    rw [adgE, adgF, sub_zero, abs_of_pos hL, hepsilon i] at ahb
    have hreal : d ≤ (N i).scale * Real.sqrt (1 - H.epsilon) * L :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (jG (N i) (hepsilon i) (akf i)).le yT.le)
        hL.le
    change ENNReal.ofReal d ≤ g.edist (N i).center (N j).center
    exact (ENNReal.ofReal_le_ofReal hreal).trans ahb
  have bCO (i j : Fin m) (hij : i ≠ j) :
      ENNReal.ofReal d ≤ edist (N i).center (N j).center := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact rSt i j hlt
    · simpa only [edist_comm] using rSt j i hgt
  have hball (i : Fin m) :
      ∃ y : T, edist (N i).center (y : M) < ENNReal.ofReal (d / 3) := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (bdn (akf i))
    exact ⟨⟨y, hy⟩, Metric.mem_eball.mp hxy⟩
  let p : Fin m → T := fun i => Classical.choose (hball i)
  have hp (i : Fin m) : edist (N i).center (p i : M) < ENNReal.ofReal (d / 3) :=
    Classical.choose_spec (hball i)
  have eMr : Function.Injective p := by
    intro i j hpij
    by_contra hij
    have hpj : edist (N j).center (p i : M) < ENNReal.ofReal (d / 3) := by
      rw [hpij]
      exact hp j
    have tO : edist (N i).center (N j).center < ENNReal.ofReal d := by
      calc
        _ ≤ edist (N i).center (p i : M) + edist (N j).center (p i : M) :=
          edist_triangle_right _ _ _
        _ < ENNReal.ofReal (d / 3) + ENNReal.ofReal (d / 3) :=
          ENNReal.add_lt_add (hp i) hpj
        _ = ENNReal.ofReal (d / 3 + d / 3) :=
          (ENNReal.ofReal_add (div_nonneg hd.le (by norm_num))
            (div_nonneg hd.le (by norm_num))).symm
        _ < ENNReal.ofReal d := (ENNReal.ofReal_lt_ofReal_iff hd).mpr (by linarith)
    exact (not_lt_of_ge (bCO i j hij)) tO
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective p eMr
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qk M] [Qo M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem nJ.ekD (C : nJ g) :
    IsConnected C.carrier := by
  refine ⟨C.aA1.mono C.cdJ, isPreconnected_of_forall_pair ?_⟩
  intro x hx y hy
  have hle : adk g C.carrier x y ≤ aog g C.carrier :=
    le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have hdist : adk g C.carrier x y < ⊤ :=
    hle.trans_lt (lt_trans C.aPT ENNReal.ofReal_lt_top)
  obtain ⟨L, ⟨γ, hγ, h0, h1, hsub, _⟩, _⟩ := sInf_lt_iff.mp hdist
  refine ⟨γ '' Icc (0 : ℝ) 1, hsub, ?_, ?_,
    isPreconnected_Icc.image γ hγ.continuousOn⟩
  · exact ⟨0, by norm_num, h0⟩
  · exact ⟨1, by norm_num, h1⟩
theorem nJ.g0T (C : nJ g) :
    closure C.core = C.vQ := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have hclosed : IsClosed C.vQ := C.aCB.isClosed
  have fq : C.aa4 ⊆ closure C.core := by
    intro x hx
    obtain ⟨V, f, hV, hxV, _, hK, hfx, hf, d, _, hd⟩ :=
      C.bdR x hx
    let c := extChartAt (𝓡 3) x
    let F := f ∘ c.symm
    have cmI := hf.contMDiffAt (hV.mem_nhds hxV)
    have hfd := cmI.mdifferentiableAt (by simp)
    have hF : ContDiffAt ℝ ∞ F (c x) := by
      simpa [F, c, mfld_simps, contDiffWithinAt_univ] using (contMDiffAt_iff.mp cmI).2
    have hdF : fderiv ℝ F (c x) d ≠ 0 := by
      change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x d ≠ 0 at hd
      rw [mfderiv, if_pos hfd] at hd
      rw [modelWithCornersSelf_coe, range_id] at hd
      change fderivWithin ℝ F univ (c x) d ≠ 0 at hd
      simpa only [fderivWithin_univ] using hd
    have hsurj : Function.Surjective (fderiv ℝ F (c x)) := by
      intro r
      refine ⟨(r / fderiv ℝ F (c x) d) • d, ?_⟩
      simp only [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ r hdF
    have hmap : Filter.map F (𝓝 (c x)) = 𝓝 (F (c x)) :=
      (hF.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
        (LinearMap.range_eq_top.mpr hsurj)
    have avB : F (c x) = 0 := by
      simp only [F, Function.comp_apply, c, extChartAt_to_inv, hfx]
    have nom : IsOpen (V ∩ f ⁻¹' Iio 0) :=
      hf.continuousOn.isOpen_inter_preimage hV isOpen_Iio
    have adaf : V ∩ f ⁻¹' Iio 0 ⊆ C.core := by
      rw [C.ar6]
      exact interior_maximal (fun y hy => (hK y hy.1).mpr hy.2.le) nom
    apply mem_closure_iff.mpr
    intro O hO xQ
    let B := c.symm ⁻¹' (V ∩ O)
    have hB : B ∈ 𝓝 (c x) := by
      apply (continuousAt_extChartAt_symm (I := 𝓡 3) x).preimage_mem_nhds
      simpa only [c, extChartAt_to_inv] using (hV.inter hO).mem_nhds ⟨hxV, xQ⟩
    have himage : F '' B ∈ 𝓝 (0 : ℝ) := by
      have h := Filter.image_mem_map (m := F) hB
      rwa [hmap, avB] at h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp himage
    have abH : (-r / 2 : ℝ) ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    obtain ⟨z, hz, hFz⟩ := hball abH
    refine ⟨c.symm z, hz.2, adaf ⟨hz.1, ?_⟩⟩
    change F z < 0
    rw [hFz]
    linarith
  apply le_antisymm
  · apply closure_minimal _ hclosed
    rw [C.ar6]
    exact interior_subset
  · intro x hx
    by_cases hi : x ∈ interior C.vQ
    · apply subset_closure
      rwa [C.ar6]
    · apply fq
      rw [← C.aFw]
      exact ⟨subset_closure hx, hi⟩
theorem nJ.rP0 (C : nJ g)
    {x : M} {B : ℝ} (hx : x ∈ C.carrier) (hB : C.aan ≤ B) :
    (B * C.connection.aF x) ^ (-1 / 2 : ℝ) ≤ C.j9.scale := by
  have hcenter : C.j9.center ∈ C.carrier :=
    C.aoh (C.j9.abQ C.j9.aay)
  obtain ⟨b, hb, hratio⟩ := C.aKj
  have hscalar : C.j9.connection.aF C.j9.center ≤
      B * C.connection.aF x := by
    rw [C.baK]
    exact (hratio x hx _ hcenter).trans
      (mul_le_mul_of_nonneg_right (hb.le.trans hB) (C.ahx x hx).le)
  rw [C.j9.aye]
  exact Real.rpow_le_rpow_of_nonpos C.j9.aiy hscalar (by norm_num)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d.af4
open Poincare.Geometry.Euclidean akl.Terminal.Reflection
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zNn (e : Qb E2 S2) :
    bGL (bGL e) = e := by
  apply OpenPartialHomeomorph.ext
  · intro x
    exact congrArg e (eYZ x)
  · intro q
    change a5V.symm (a5V.symm (e.symm q)) = e.symm q
    apply a5V.injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact a5V.injective (by
      simp only [ContinuousLinearEquiv.apply_symm_apply, eYZ])
  · ext x
    change (x ∈ univ ∧ a5V x ∈ univ ∧
      a5V (a5V x) ∈ e.source) ↔ x ∈ e.source
    simp only [mem_univ, true_and, eYZ]
variable {f : S2 → E3} (M : ama f) {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (p : S2) (e : Qb E2 S2)
    (d : a8d.alJ M P p e)
    (R : ama M.bjG) (hv : R.v = M.v)
    (Q : amr (R.v : E3) (fun q => R.D (M.bjG q))
      (arS (mem_sphere_zero_iff_norm.mp M.v.property) ∘ g))
    (A : adw.axt (R.v : E3)
      (arS (mem_sphere_zero_iff_norm.mp M.v.property) ∘ g)
      ((fun q => inner Real (R.v : E3) (R.D (M.bjG q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (R.v : E3) (R.D (M.bjG y))) q = 0}) Q.core)
    (hl : A.adT = -d.ends.adM) (hu : A.adM = -d.ends.adT)
    (L : d.ends.a67 ≃ A.a67)
def j7R :
    a8d.alJ R Q p (bGL e) := by
  let J := arS (mem_sphere_zero_iff_norm.mp M.v.property)
  have hball (x : E2) (hx : x ∈ closedBall 0 d.aPi) :
      a5V x ∈ closedBall 0 d.aPi := by simpa using hx
  refine {
    D := (J.trans d.D).trans J
    frame := (J.trans d.frame).trans Rz
    bjF := ?_
    ezG := qwA.comp (d.ezG.comp (qwB _))
    ezH := ?_
    r := d.r
    delta := d.delta
    r_pos := d.r_pos
    dGM := ?_
    avI := d.avI
    eYz := d.eYz
    brz := ?_
    strips := d.strips
    a := d.a
    b := d.b
    blB := fun i t => d.blB i (-t)
    blC := fun i t => d.blC i (-t)
    eeL := ?_
    model := d.model.trans Rz
    aqJ := ?_
    transport := (Rz.trans d.transport).trans J
    scale := d.scale
    iO := d.iO
    ap8 := bGL d.ap8
    c3Q := (iHR _ d.c3Q).1
    c3P := (iHQ _ d.c3P d.dsb).1
    dsb := (iHQ _ d.c3P d.dsb).2
    aPi := d.aPi
    cKT := d.cKT
    eeR := fun x hx => ⟨mem_univ _, d.eeR (hball x hx)⟩
    dsa := ?_
    bUz := ?_
    matching := ?_
    ends := A
    eta := d.eta
    aIP := d.aIP
    dWi := d.dWi
    bYi := ?_
    bYj := ?_
    labels := d.labels.trans L
    aZa := d.aZa
    dGP := ?_ }
  · intro y
    change -(d.frame (J y) 2) = _
    rw [d.bjF, hv]
    simp [J]
  · change Rz (d.frame (J 0)) = 0
    rw [show J 0 = 0 from qwC _, d.ezH]
    ext i
    fin_cases i <;> simp
  · intro x hx
    exact ⟨mem_univ _, d.dGM ((iIZ x d.r).mpr hx)⟩
  · intro y
    change inner Real (R.v : E3) (J (d.D (J y))) = _
    rw [hv, aWU, d.brz, aWU, neg_neg]
  · simp only [hv]
    apply qwz (mem_sphere_zero_iff_norm.mp M.v.property)
      (J ∘ g) p (bGL e) d.D d.r d.delta d.strips d.a d.b
      d.blB d.blC
    simpa only [J, zNn, comp_apply, comp_def,
      cF9] using d.eeL
  · rcases d.aqJ with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl (congrArg (fun F => F.trans Rz) h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg (fun F => F.trans Rz) h)))
    · left
      rw [h]
      ext x i
      exact congrArg (fun y : E3 => y i) (cvY _)
    · right; left
      rw [h]
      ext x i
      exact congrArg (fun y : E3 => y i) (cvY _)
  · intro x hx
    refine ⟨mem_univ _, ?_⟩
    change a5V (Real.sqrt d.scale • x) ∈ e.source
    rw [map_smul]
    exact d.dsa _ (hball x hx)
  · intro y
    change inner Real (R.v : E3) (J (d.transport (Rz y))) =
      inner Real (R.v : E3) (J (g p)) + d.scale *
        (y 2 - Rz (d.model (bGL d.ap8 0)) 2)
    rw [hv, aWU, aWU, d.bUz]
    rw [(iHR _ d.c3Q).2]
    simp only [j7J]
    ring
  · intro x hx
    change J (d.transport (Rz (Rz (d.model (d.ap8 (a5V x)))))) = _
    rw [cvY, d.matching _ (hball x hx)]
    change J (g (e (Real.sqrt d.scale • a5V x))) =
      J (g (e (a5V (Real.sqrt d.scale • x))))
    rw [map_smul]
  · rw [hl, d.bYj, hv]
    change _ = inner Real (M.v : E3) (J (g p)) - _
    rw [aWU]
    ring
  · rw [hu, d.bYi, hv]
    change _ = inner Real (M.v : E3) (J (g p)) + _
    rw [aWU]
    ring
  · intro i hmem
    apply d.dGP i
    change inner Real (R.v : E3) (J (d.transport (Rz (Rz (d.model (d.aZa i)))))) ∈
      Icc A.adT A.adM at hmem
    rw [cvY, hl, hu] at hmem
    simp only [hv, J, aWU, mem_Icc] at hmem
    exact ⟨neg_le_neg_iff.mp hmem.2, neg_le_neg_iff.mp hmem.1⟩
end Poincare.Manifold.kG.ahp.a8d.af4
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aa3I
    (U : TopologicalSpace.Opens V3) (hU : Nonempty U) {R : Set U}
    (he : j3 (fun _ : Unit ↦ U.openPartialHomeomorphSubtypeCoe hU) R)
    {S : Set V3} (hS : S ⊆ frontier ((Subtype.val : U → V3) '' R))
    (gamma : Q2 ≃ₜ S) (kN : gamma.f8)
    (f : C(D2, R))
    (fq : ∀ x : Q2,
      ((f ⟨x, sphere_subset_closedBall x.property⟩ : U) : V3) = (gamma x : V3)) :
    ∃ (D : Set V3) (b : D2 ≃ₜ D),
      Qe D ∧ D ⊆ (Subtype.val : U → V3) '' R ∧ b.f8 ∧
      (∀ x : Q2, (b ⟨x, sphere_subset_closedBall x.property⟩ : V3) = (gamma x : V3)) ∧
      ∀ x : D2, (b x : V3) ∈ frontier ((Subtype.val : U → V3) '' R) ↔
        (x : V2) ∈ Q2 := by
  let A : Set U := range (fun x : D2 ↦ (f x : U))
  have hA : Qe A := isCompact_range (continuous_subtype_val.comp f.continuous)
  have hAR : A ⊆ R := by
    rintro x ⟨y, rfl⟩
    exact (f y).property
  obtain ⟨K, V, hK, aRw, hAK, hKR, _, hAV, _, _, cW⟩ :=
    aa3J U hU he hA hAR isOpen_univ
      (subset_univ _)
  have hSA : S ⊆ (Subtype.val : U → V3) '' A := by
    intro z hz
    let x := gamma.symm ⟨z, hz⟩
    refine ⟨f ⟨x, sphere_subset_closedBall x.property⟩, ?_, ?_⟩
    · exact ⟨⟨x, sphere_subset_closedBall x.property⟩, rfl⟩
    · exact (fq x).trans (congrArg Subtype.val (gamma.apply_symm_apply ⟨z, hz⟩))
  have hSK : S ⊆ frontier K := by
    intro z hz
    exact (cW.symm.subset ⟨hS hz, hAV (hSA hz)⟩).1
  let fK : C(D2, K) :=
    ⟨fun x ↦ ⟨((f x : U) : V3), hAK ⟨f x, ⟨x, rfl⟩, rfl⟩⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _⟩
  obtain ⟨D, b, hD, hDK, hb, gTT, f8J⟩ :=
    q1x hK aRw hSK gamma kN fK fq
  have khL : K ⊆ (Subtype.val : U → V3) '' R := hKR.trans inter_subset_left
  refine ⟨D, b, hD, hDK.trans khL, hb, gTT, ?_⟩
  intro x
  constructor
  · intro hx
    apply (f8J x).mp
    refine ⟨hK.isClosed.closure_eq.symm ▸ hDK (b x).property, ?_⟩
    intro aga
    exact hx.2 (interior_mono khL aga)
  · intro hx
    have hvalue := gTT ⟨x, hx⟩
    change (b x : V3) = (gamma ⟨x, hx⟩ : V3) at hvalue
    rw [hvalue]
    exact hS (gamma ⟨x, hx⟩).property
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
theorem aaZS
    (L : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology L] {α : Type*}
    (e : α → Qb (lY (Fin 1) (Fin 2) L) (Fin 3 → ℝ)) :
    mOA L e := by
  intro he h hsource N hN fq hPL ana
  obtain ⟨retained⟩ := ana
  obtain ⟨k, hk, hki, aOh, hkb, bbt⟩ :=
    dO.afx.aa0F L retained he hsource hN fq hPL
  obtain ⟨T, _, _⟩ := dO.afx.aa0t
    L e he h retained k hk hki aOh hkb bbt
  exact ⟨T, dO.afx.mOp
    L T he h hsource fq hPL retained⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem aanM
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R B : Set X} {j : V2 → X}
    (P : uY e R j) (hB : IsConnected B) (hBR : B ⊆ R)
    (sW : P.map '' (Rim ×ˢ J) ⊆ B) {a : X} (ha : a ∈ P.adB false) :
    B ⊆ connectedComponentIn R a := by
  let M := P.map '' (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hM : IsConnected M :=
    ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod
      (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))).image _ P.polyhedral.continuousOn
  have hMR : M ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact P.inside hz
  have haM : a ∈ M := image_mono (b7z false) ha
  have hMC := hM.isPreconnected.subset_connectedComponentIn haM hMR
  obtain ⟨z, hz⟩ := (isConnected_sphere (by simp) (0 : V2) zero_le_one).nonempty
  have mDE : P.map (z, 0) ∈ B := sW ⟨(z, 0), ⟨hz, by norm_num⟩, rfl⟩
  have aanN : P.map (z, 0) ∈ connectedComponentIn R a :=
    hMC ⟨(z, 0), ⟨sphere_subset_closedBall hz, by norm_num⟩, rfl⟩
  rw [connectedComponentIn_eq aanN]
  exact hB.isPreconnected.subset_connectedComponentIn mDE hBR
theorem aanO
    {X ι κ : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j)
    (S : κ → Set X) (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier R = ⋃ i, S i) (i : κ)
    (sW : P.map '' (Rim ×ˢ J) ⊆ S i)
    (ret : Bool → Set X)
    (hret : S i \ P.acw = ret false ∪ ret true)
    (cDl : Disjoint (ret false ∪ P.adB false) (ret true ∪ P.adB true))
    (bUH : frontier P.vY = (frontier R \ P.acw) ∪ P.agy) :
    let T : {j : κ // j ≠ i} ⊕ Bool → Set X :=
      Sum.elim (fun j => S j) (fun b => ret b ∪ P.adB b)
    (∀ j, j ≠ i → Disjoint (S j) P.wR) ∧
      Pairwise (fun j k => Disjoint (T j) (T k)) ∧
      frontier P.vY = ⋃ j, T j := by
  classical
  let T : {j : κ // j ≠ i} ⊕ Bool → Set X :=
    Sum.elim (fun j => S j) (fun b => ret b ∪ P.adB b)
  have abZ (l : κ) (hli : l ≠ i) : Disjoint (S l) P.wR := by
    apply disjoint_left.mpr
    rintro x hx ⟨z, hz, hzx⟩
    have aP5 : z ∈ closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have ag8 : x ∈ frontier R := cW.symm.subset (mem_iUnion.mpr ⟨l, hx⟩)
    have brL : z.1 ∈ Rim := (P.proper z aP5).mp (hzx.symm ▸ ag8)
    exact disjoint_left.mp (aP4 hli) hx (sW ⟨z, ⟨brL, hz.2⟩, hzx⟩)
  have aanP (b : Bool) : ret b ⊆ S i := by
    intro x hx
    apply (hret.symm.subset ?_).1
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have aanQ (b : Bool) : P.adB b ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have mD (l : {j : κ // j ≠ i}) (b : Bool) :
      Disjoint (S l) (ret b ∪ P.adB b) :=
    ((aP4 l.property).mono_right (aanP b)).union_right
      ((abZ l l.property).mono_right (aanQ b))
  refine ⟨abZ, ?_, ?_⟩
  · intro l m hlm
    cases l with
    | inl l =>
      cases m with
      | inl m => exact aP4 (fun h => hlm (congrArg Sum.inl (Subtype.ext h)))
      | inr b => exact mD l b
    | inr b =>
      cases m with
      | inl l => exact (mD l b).symm
      | inr c =>
        cases b <;> cases c
        · exact False.elim (hlm rfl)
        · exact cDl
        · exact cDl.symm
        · exact False.elim (hlm rfl)
  · rw [bUH, cW, P.aZb]
    apply Subset.antisymm
    · rintro x (⟨hx, hxo⟩ | hx | hx)
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hx
        by_cases hli : l = i
        · rcases hret.subset ⟨hli ▸ hl, hxo⟩ with h | h
          · exact mem_iUnion.mpr ⟨Sum.inr false, Or.inl h⟩
          · exact mem_iUnion.mpr ⟨Sum.inr true, Or.inl h⟩
        · exact mem_iUnion.mpr ⟨Sum.inl ⟨l, hli⟩, hl⟩
      · exact mem_iUnion.mpr ⟨Sum.inr false, Or.inr hx⟩
      · exact mem_iUnion.mpr ⟨Sum.inr true, Or.inr hx⟩
    · intro x hx
      obtain ⟨l, hl⟩ := mem_iUnion.mp hx
      cases l with
      | inl l =>
        exact Or.inl ⟨mem_iUnion.mpr ⟨l, hl⟩, fun ho =>
          disjoint_left.mp (abZ l l.property) hl
            (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) ho)⟩
      | inr b =>
        rcases hl with hr | hc
        · have hr' : x ∈ S i \ P.acw := hret.symm.subset (by
            cases b
            · exact Or.inl hr
            · exact Or.inr hr)
          exact Or.inl ⟨mem_iUnion.mpr ⟨i, hr'.1⟩, hr'.2⟩
        · apply Or.inr
          cases b
          · exact Or.inl hc
          · exact Or.inr hc
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
noncomputable def aA6.image
    {X ι κ : Type*} [Qa X]
    {e : ι → Qb X V3} {R : Set X}
    (c : aA6 e R κ) (F : X ≃ₜ X) (hFR : F '' R = R)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) : aA6 e R κ := by
  classical
  have hFi : F '' interior R = interior R := by rw [F.image_interior,hFR]
  have bDQ : F '' frontier R = frontier R := by rw [F.image_frontier,hFR]
  have o7 : F '' c.carrier = R \ ⋃ i, F '' c.collar i := by
    rw [aA6.carrier,image_sdiff F.injective,image_iUnion,hFR]
  let W (i) : ((F '' c.spheres i) × unitInterval) ≃ₜ closure (F '' c.collar i) :=
    ((F.image (c.spheres i)).symm.prodCongr (Homeomorph.refl unitInterval)).trans
      ((c.product i).trans ((F.image (closure (c.collar i))).trans
        (Homeomorph.setCongr (F.image_closure _))))
  let B (b : κ × Bool) : (F '' c.spheres b.1) ≃ₜ (F '' c.ports b) :=
    (F.image (c.spheres b.1)).symm.trans ((c.dHF b).trans (F.image (c.ports b)))
  refine {
    spheres := fun i => F '' c.spheres i
    dHG := fun i => Classical.choice ((c.dHG i).cDU F c.b2Y.cover hF)
    fsC := ?_
    fsB := ?_
    collar := fun i => F '' c.collar i
    product := W
    dXo := fun i => F.isOpenMap _ (c.dXo i)
    cwh := ?_
    dXn := ?_
    dfU := ?_
    dXp := ?_
    dsZ := ?_
    ports := fun b => F '' c.ports b
    dHF := B
    bDP := fun b => Classical.choice ((c.bDP b).cDU F c.b2Y.cover hF)
    cU3 := ?_
    ciG := ?_
    dHH := ?_
    endpoints := ?_
    center := ?_
    dfT := o7 ▸ c.dfT.image F.continuous
    b2Y := o7 ▸ c.b2Y.gQJ F hF
    cLv := ?_ }
  · intro i
    rw [←hFi]
    exact image_mono (c.fsC i)
  · intro i j hij
    exact (c.fsB hij).image F.injective.injOn (subset_univ _) (subset_univ _)
  · intro i
    rw [←F.image_closure,←hFi]
    exact image_mono (c.cwh i)
  · intro i j hij
    rw [←F.image_closure,←F.image_closure]
    exact (c.dXn hij).image F.injective.injOn (subset_univ _) (subset_univ _)
  · intro i z
    change F (c.product i ((F.image (c.spheres i)).symm z.1,z.2)) ∈ F '' c.collar i ↔ _
    rw [F.injective.mem_set_image]
    exact c.dfU i _
  · intro i z
    change F (c.product i ((F.image (c.spheres i)).symm z.1,z.2)) ∈ F '' c.spheres i ↔ _
    rw [F.injective.mem_set_image]
    exact c.dXp i _
  · intro i
    rw [←F.image_closure]
    exact image_mono (c.dsZ i)
  · intro i j hij
    exact (c.cU3 hij).image F.injective.injOn (subset_univ _) (subset_univ _)
  · intro b
    rw [←F.image_closure]
    exact image_mono (c.ciG b)
  · intro i
    rw [←o7,←F.image_closure,←image_inter F.injective,aA6.carrier,
      c.dHH,image_union]
  · intro i x
    exact ⟨congrArg F (c.endpoints i ((F.image (c.spheres i)).symm x)).1,
      congrArg F (c.endpoints i ((F.image (c.spheres i)).symm x)).2⟩
  · intro i x
    change F (c.product i ((F.image (c.spheres i)).symm x,⟨1/2,by norm_num⟩)) = x
    rw [c.center]
    exact congrArg Subtype.val ((F.image (c.spheres i)).apply_symm_apply x)
  · rw [←o7,←F.image_frontier,aA6.carrier,c.cLv,
      image_union,image_iUnion,bDQ]
theorem aA6.aamj
    {X ι κ : Type*} [Qa X]
    {e : ι → Qb X V3} {R : Set X}
    (c : aA6 e R κ) (F : X ≃ₜ X) (hFR : F '' R = R)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) : (c.image F hFR hF).carrier = F '' c.carrier := by
  change R \ ⋃ i, F '' c.collar i = F '' (R \ ⋃ i,c.collar i)
  rw [image_sdiff F.injective,image_iUnion,hFR]
theorem aA6.aamk
    {X E ι κ : Type*} [Qa X] [T2Space X]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E} {R : Set X}
    (c : aA6 e R κ)
    (hno : ank e f c.carrier)
    (F : X ≃ₜ X) (hFR : F '' R = R)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ank e f (c.image F hFR hF).carrier := by
  rw [c.aamj]
  apply hno.gQJ F c.b2Y.cover hf hF L g hg hgi
  intro x hx
  apply hreal
  rcases hx with hx | hx
  · exact hx.1
  · exact hFR.subset (image_mono (show c.carrier ⊆ R from inter_subset_left) hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.aanF
    {X E ι κ : Type*} [Qa X] [T2Space X] [Finite κ]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E} {R : Set X}
    (c d : aA6 e R κ) (hs : d.spheres = c.spheres)
    (o7 : c.carrier ⊆ d.carrier) (hR : IsClosed R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (hno : ank e f c.carrier) :
    ank e f d.carrier := by
  let cuts : Bool → aA6 e R κ := fun b => if b then d else c
  let A (i : κ) : c.spheres i ≃ₜ d.spheres i := Homeomorph.setCongr (congrFun hs i).symm
  let W : ∀ b i, (c.spheres i × unitInterval) ≃ₜ closure ((cuts b).collar i) :=
    fun b i => by
      cases b
      · exact c.product i
      · exact (Homeomorph.prodCongr (A i) (Homeomorph.refl unitInterval)).trans (d.product i)
  have hQ (b : Bool) : (cuts b).carrier = R \ ⋃ i, (cuts b).collar i := rfl
  have hO (b : Bool) (i : κ) (z : c.spheres i × unitInterval) :
      (W b i z : X) ∈ (cuts b).collar i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1 := by
    cases b
    · exact c.dfU i z
    · exact d.dfU i (A i z.1, z.2)
  have hS (b : Bool) (i : κ) (z : c.spheres i × unitInterval) :
      (W b i z : X) ∈ c.spheres i ↔ (z.2 : ℝ) = 1/2 := by
    cases b
    · exact c.dXp i z
    · exact ((Set.ext_iff.mp (congrFun hs i) _).symm).trans
        (d.dXp i (A i z.1, z.2))
  have hSC (b : Bool) (i : κ) : c.spheres i ⊆ closure ((cuts b).collar i) := by
    cases b
    · exact c.dsZ i
    · exact (congrFun hs i).symm.subset.trans (d.dsZ i)
  exact hno.mC9 R hR
    (fun b => (cuts b).carrier) (fun b => (cuts b).collar) c.spheres W hQ
    (fun b => (cuts b).dfT) (fun b => (cuts b).b2Y)
    (fun b => (cuts b).cwh) (fun b => (cuts b).dXn)
    hO hS hSC (fun b => (cuts b).ports) (fun b => (cuts b).bDP)
    (fun b => (cuts b).cU3) (fun b => (cuts b).ciG)
    (fun b => (cuts b).cLv) o7 K g hg hgi hreal
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Set
theorem aank
    {X : Type*} [Qa X] {U V : Set X}
    (hU : IsClosed U) (hV : IsClosed V) (eVN : closure (interior V) = V)
    (hdis : Disjoint U (interior V)) :
    frontier U = (frontier (U ∪ V) ∩ U) ∪ (U ∩ V) := by
  have aKY : Disjoint (interior U) V := by
    rw [← eVN]
    exact (hdis.mono_left interior_subset).closure_right isOpen_interior
  have hlocal : interior (U ∪ V) ∩ Vᶜ ⊆ interior U := by
    apply (isOpen_interior.inter hV.isOpen_compl).subset_interior_iff.mpr
    rintro x ⟨hx, hxV⟩
    exact (interior_subset hx).resolve_right hxV
  rw [hU.frontier_eq, (hU.union hV).frontier_eq]
  apply Subset.antisymm
  · intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inr ⟨hx.1, hxV⟩
    · exact Or.inl ⟨⟨Or.inl hx.1, fun hi => hx.2 (hlocal ⟨hi, hxV⟩)⟩, hx.1⟩
  · rintro x (⟨⟨_, aga⟩, hxU⟩ | ⟨hxU, hxV⟩)
    · exact ⟨hxU, fun hi => aga (interior_mono subset_union_left hi)⟩
    · exact ⟨hxU, fun hi => disjoint_left.mp aKY hi hxV⟩
end Set
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem kbX
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : IsCompact R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (hdis : Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true))) :
    let D := fun b => connectedComponentIn P.vY (a b)
    let C := connectedComponentIn R (a false)
    ∀ b, (D b ∪ P.wR) ∩ D (!b) = P.adB (!b) ∧
      IsCompact (D b ∪ P.wR) ∧
      frontier (D b ∪ P.wR) =
        (frontier C ∩ (D b ∪ P.wR)) ∪ P.adB (!b) := by
  let D := fun b => connectedComponentIn P.vY (a b)
  let C := connectedComponentIn R (a false)
  obtain ⟨hQ, _, hQf, aph, _, _⟩ := P.a9y hR hopen
  have byT (b : Bool) : P.adB b ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have ds5 (b : Bool) := byT b (ha b)
  have hDc (b : Bool) : IsCompact (D b) := bnk hQ (ds5 b)
  have bjI (b : Bool) : j3 e (D b) := hPL.connectedComponentIn hQ (ds5 b)
  have dXz (b : Bool) : P.adB b ⊆ D b :=
    (P.bYy b).isPreconnected.subset_connectedComponentIn (ha b) (byT b)
  have coM (b : Bool) : P.adB b ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hDf (b : Bool) : frontier (D b) = D b ∩ frontier P.vY := by
    let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
    obtain ⟨U, hU, hDU⟩ := b2Z
      (connectedComponentIn_subset P.vY (a b))
      (bNc (ds5 b))
    exact b20 hQ.isClosed (hDc b).isClosed hU hDU
  have aanl (b : Bool) : P.adB b ⊆ frontier (D b) := by
    rw [hDf, hQf]
    intro x hx
    refine ⟨dXz b hx, Or.inr ?_⟩
    rw [P.aZb]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have bbj (b : Bool) : Disjoint (D b) (D (!b)) := by
    cases b
    · exact hdis
    · exact hdis.symm
  have aanm (b : Bool) : P.wR ∩ D b = P.adB b := by
    apply Subset.antisymm
    · rintro x ⟨biw, hxD⟩
      have j6 := aph.subset ⟨biw, connectedComponentIn_subset _ _ hxD⟩
      rw [P.aZb] at j6
      cases b
      · exact j6.resolve_right (fun hc => disjoint_left.mp hdis hxD (dXz true hc))
      · exact j6.resolve_left (fun hc => disjoint_left.mp hdis (dXz false hc) hxD)
    · intro x hx
      exact ⟨coM b hx, dXz b hx⟩
  have hrec : C = (D false ∪ D true) ∪ P.wR :=
    (P.fsF hR hopen hPL (ha false) (ha true)).1
  change ∀ b, (D b ∪ P.wR) ∩ D (!b) = P.adB (!b) ∧
    IsCompact (D b ∪ P.wR) ∧ frontier (D b ∪ P.wR) =
      (frontier C ∩ (D b ∪ P.wR)) ∪ P.adB (!b)
  intro b
  have kS : (D b ∪ P.wR) ∩ D (!b) = P.adB (!b) := by
    rw [union_inter_distrib_right, (bbj b).inter_eq, empty_union, aanm]
  have hUc : IsCompact (D b ∪ P.wR) :=
    (hDc b).union (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hcover : (D b ∪ P.wR) ∪ D (!b) = C := by
    rw [hrec]
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> ext x <;>
      simp only [mem_union] <;> tauto
  have aann : Disjoint (D b ∪ P.wR) (interior (D (!b))) := by
    apply disjoint_left.mpr
    intro x hxU aga
    have aLX := kS.subset ⟨hxU, interior_subset aga⟩
    exact (aanl (!b) aLX).2 aga
  refine ⟨kS, hUc, ?_⟩
  rw [aank hUc.isClosed (hDc (!b)).isClosed
    (bjI (!b)).aJn aann, hcover, kS]
theorem aamB
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : IsCompact R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (hdis : Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true))) :
    let D := fun b => connectedComponentIn P.vY (a b)
    ∀ b, D b ∩ P.wR = P.adB b ∧
      frontier (D b ∪ P.wR) =
        (frontier (D b) \ (P.adB b \ P.aw0 b)) ∪
        (frontier P.wR \ (P.adB b \ P.aw0 b)) := by
  let D := fun b => connectedComponentIn P.vY (a b)
  let C := connectedComponentIn R (a false)
  let rE := P.map '' (sphere (0 : V2) 1 ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2))
  obtain ⟨hQ, _, hQf, aph, _, _⟩ := P.a9y hR hopen
  have byT (b : Bool) : P.adB b ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have ds5 (b : Bool) := byT b (ha b)
  have dXz (b : Bool) : P.adB b ⊆ D b :=
    (P.bYy b).isPreconnected.subset_connectedComponentIn (ha b) (byT b)
  have bbj (b : Bool) : Disjoint (D b) (D (!b)) := by
    cases b
    · exact hdis
    · exact hdis.symm
  have coM (b : Bool) : P.adB b ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have haR : a false ∈ R := sdiff_subset (ds5 false)
  have hCc : IsCompact C := bnk hR haR
  have hCf : frontier C = C ∩ frontier R := by
    let : LocallyPathConnectedSpace R := he.locallyPathConnectedSpace
    obtain ⟨U, hU, hCU⟩ := b2Z
      (connectedComponentIn_subset R (a false)) (bNc haR)
    exact b20 hR.isClosed hCc.isClosed hU hCU
  have hrec : C = (D false ∪ D true) ∪ P.wR :=
    (P.fsF hR hopen hPL (ha false) (ha true)).1
  have hDf (b : Bool) : frontier (D b) = (D b ∩ frontier R) ∪ P.adB b := by
    let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
    obtain ⟨U, hU, hDU⟩ := b2Z
      (connectedComponentIn_subset P.vY (a b))
      (bNc (ds5 b))
    have hf : frontier (D b) = D b ∩ frontier P.vY :=
      b20 hQ.isClosed
        (bnk hQ (ds5 b)).isClosed hU hDU
    rw [hf, hQf, P.aZb]
    ext x
    have aano : x ∈ D b → x ∉ P.acw :=
      fun hx => (connectedComponentIn_subset _ _ hx).2
    have bO9 : x ∈ P.adB b → x ∈ D b := fun hx => dXz b hx
    have abZ : x ∈ D b → x ∉ P.adB (!b) :=
      fun hx hc => disjoint_left.mp (bbj b) hx (dXz (!b) hc)
    cases b <;>
      simp only [Bool.not_false, Bool.not_true, mem_inter_iff, mem_union, mem_sdiff] at * <;> tauto
  change ∀ b, D b ∩ P.wR = P.adB b ∧ _
  intro b
  have hmain := P.kbX hR hopen hPL a ha hdis b
  have kS : D b ∩ P.wR = P.adB b := by
    have h := (P.kbX hR hopen hPL a ha hdis (!b)).1
    simp only [Bool.not_not] at h
    change (D (!b) ∪ P.wR) ∩ D b = P.adB b at h
    have hdb : Disjoint (D (!b)) (D b) := by
      simpa only [Bool.not_not] using bbj (!b)
    rw [union_inter_distrib_right, hdb.inter_eq, empty_union] at h
    exact (inter_comm _ _).trans h
  have hUcC : D b ∪ P.wR ⊆ C := by
    rw [hrec]
    apply union_subset _ subset_union_right
    cases b
    · exact subset_union_of_subset_left subset_union_left _
    · exact subset_union_of_subset_left subset_union_right _
  have hUf : frontier (D b ∪ P.wR) =
      ((D b ∩ frontier R) ∪ rE) ∪ P.adB (!b) := by
    rw [hmain.2.2, hCf]
    have hbi : rE = P.wR ∩ frontier R := P.f5J.symm
    rw [hbi]
    ext x
    have hu : x ∈ D b ∪ P.wR → x ∈ C := fun hx => hUcC hx
    simp only [mem_union, mem_inter_iff] at *
    tauto
  have hSf : frontier P.wR = rE ∪ (P.adB b ∪ P.adB (!b)) := by
    rw [P.kbV, P.aZb]
    cases b <;> simp [rE, union_comm]
  refine ⟨kS, ?_⟩
  rw [hUf, hDf, hSf]
  ext x
  have hold : x ∈ frontier R → x ∈ P.adB b → x ∈ P.aw0 b :=
    fun hf hc => (P.f5I b).subset ⟨hc, hf⟩
  have afxF : x ∈ rE → x ∈ frontier R :=
    fun hx => (P.f5J.symm.subset hx).2
  have mDr : x ∈ P.aw0 b → x ∈ rE := by
    intro hx
    have h := (P.f5I b).symm.subset hx
    exact P.f5J.subset ⟨coM b h.1, h.2⟩
  have cU8 : x ∈ P.adB (!b) → x ∉ P.adB b :=
    fun abZ bO9 => disjoint_left.mp (P.dXq b) bO9 abZ
  simp only [mem_union, mem_inter_iff, mem_sdiff] at *
  tauto
theorem aamI
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : Qe R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (hdis : Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true))) (b : Bool) :
    frontier (connectedComponentIn R (a false)) =
      (frontier (connectedComponentIn P.vY (a b) ∪ P.wR) \
        (P.adB (!b) \ P.aw0 (!b))) ∪
      (frontier (connectedComponentIn P.vY (a (!b))) \
        (P.adB (!b) \ P.aw0 (!b))) := by
  let D := fun b => connectedComponentIn P.vY (a b)
  let C := connectedComponentIn R (a false)
  let U := D b ∪ P.wR
  obtain ⟨hQ, _, hQf, aph, _, _⟩ := P.a9y hR hopen
  have byT (d : Bool) : P.adB d ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases d
    · exact Or.inl hx
    · exact Or.inr hx
  have ds5 (d : Bool) := byT d (ha d)
  have dXz (d : Bool) : P.adB d ⊆ D d :=
    (P.bYy d).isPreconnected.subset_connectedComponentIn (ha d) (byT d)
  have hrec : C = (D false ∪ D true) ∪ P.wR :=
    (P.fsF hR hopen hPL (ha false) (ha true)).1
  have hcover : U ∪ D (!b) = C := by
    dsimp only [U]
    rw [hrec]
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> ext x <;>
      simp only [mem_union] <;> tauto
  have hDC : D (!b) ⊆ C := subset_union_right.trans hcover.subset
  have haR : a false ∈ R := sdiff_subset (ds5 false)
  have hCc : Qe C := bnk hR haR
  have hCf : frontier C = C ∩ frontier R := by
    let : LocallyPathConnectedSpace R := he.locallyPathConnectedSpace
    obtain ⟨O, hO, hCO⟩ := b2Z
      (connectedComponentIn_subset R (a false)) (bNc haR)
    exact b20 hR.isClosed hCc.isClosed hO hCO
  have hDf : frontier (D (!b)) = (frontier C ∩ D (!b)) ∪ P.adB (!b) := by
    let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
    obtain ⟨O, hO, hDO⟩ := b2Z
      (connectedComponentIn_subset P.vY (a (!b)))
      (bNc (ds5 (!b)))
    have hf : frontier (D (!b)) = D (!b) ∩ frontier P.vY :=
      b20 hQ.isClosed
        (bnk hQ (ds5 (!b))).isClosed hO hDO
    rw [hf, hQf, P.aZb, hCf]
    ext x
    have aano : x ∈ D (!b) → x ∉ P.acw :=
      fun hx => (connectedComponentIn_subset _ _ hx).2
    have bO9 : x ∈ P.adB (!b) → x ∈ D (!b) := fun hx => dXz (!b) hx
    have d77 : x ∈ D (!b) → x ∈ C := fun hx => hDC hx
    have abZ : x ∈ D (!b) → x ∉ P.adB b := by
      intro hx hc
      cases b
      · exact disjoint_left.mp hdis (dXz false hc) hx
      · exact disjoint_left.mp hdis hx (dXz true hc)
    cases b <;>
      simp only [Bool.not_false, Bool.not_true, mem_inter_iff, mem_union, mem_sdiff] at * <;> tauto
  have hUf : frontier U = (frontier C ∩ U) ∪ P.adB (!b) :=
    (P.kbX hR hopen hPL a ha hdis b).2.2
  have daI : P.adB (!b) ∩ frontier C = P.aw0 (!b) := by
    rw [hCf]
    have hsub := (dXz (!b)).trans hDC
    calc
      P.adB (!b) ∩ (C ∩ frontier R) = P.adB (!b) ∩ frontier R := by
        ext x
        have hx : x ∈ P.adB (!b) → x ∈ C := fun h => hsub h
        simp only [mem_inter_iff]
        tauto
      _ = P.aw0 (!b) := P.f5I (!b)
  change frontier C = (frontier U \ _) ∪ (frontier (D (!b)) \ _)
  rw [hUf, hDf]
  ext x
  have afxG : x ∈ frontier C → x ∈ U ∨ x ∈ D (!b) :=
    fun hx => hcover.symm.subset (hCc.isClosed.frontier_subset hx)
  have lW : x ∈ P.aw0 (!b) ↔ x ∈ P.adB (!b) ∧ x ∈ frontier C :=
    (Set.ext_iff.mp daI x).symm
  simp only [mem_union, mem_inter_iff, mem_sdiff] at *
  tauto
end PoincareMT.aY.uY
end
section
open Set Geometry Geometry.aSp
namespace PoincareMT.aY.aE2
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem qLC
    {X E ι : Type*} [Qa X] [T2Space X]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E}
    (R : Bool → Set X) (hR : ∀ b, Qe (R b))
    (hm : ∀ b, aE2 e f (R b))
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R false ∪ R true, f x ∈ K.space ∧ g (f x) = x)
    (B T : Bool → Set X) (hB : ∀ b, IsConnected (B b))
    (hBc : ∀ b, IsClosed (B b)) (hTc : ∀ b, IsClosed (T b))
    (hBT : ∀ b, Disjoint (B b) (T b))
    (fq : ∀ b, frontier (R b) = B b ∪ T b)
    {d q : Set X} (hqd : q ⊆ d)
    (hd : c8 (ℝ × ℝ) (f '' d) (f '' q))
    (kS : R false ∩ R true = d)
    (hdB : ∀ b, d ⊆ B b) (hout : ∀ b, (B b \ d).Nonempty)
    (cW : frontier (R false ∪ R true) =
      ((B false \ (d \ q)) ∪ (B true \ (d \ q))) ∪ (T false ∪ T true)) :
    aE2 e f (R false ∪ R true) := by
  classical
  choose n A r M G C hA aSX hG hC hmark using fun b => (hm b).2
  have hRU (b : Bool) : R b ⊆ R false ∪ R true := by
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hMK (b : Bool) : M b ⊆ K.space := by
    intro y hy
    let x := (G b).symm ⟨y, hy⟩
    have hval : f x = y := (hG b x).symm.trans
      (congrArg Subtype.val ((G b).apply_symm_apply _))
    exact hval ▸ (hreal x (hRU b x.property)).1
  have hginv (b : Bool) (x : R b) : g (G b x) = (x : X) := by
    rw [hG]
    exact (hreal x (hRU b x.property)).2
  have ae0 (b : Bool) := kbL
    (hR b).isClosed K g hg hgi (hMK b) (G b) (hginv b)
    (A b) (r b) (fun i => (hA b i).1) (fun i => (hA b i).2.1)
    (aSX b) (C b) (hC b) (hmark b)
  choose S sS dlQ hSR aP4 hSf dfZ dbh using ae0
  have aeG (b : Bool) := (hB b).mCU
    (hBc b) (hTc b) (hBT b) (S b) (fun i => (sS b i).isConnected)
    (fun i => (sS b i).isCompact.isClosed) (aP4 b)
    ((fq b).symm.trans (hSf b))
  choose i hi abZ hT using aeG
  have hfi : InjOn f (R false ∪ R true) := by
    intro x hx y hy hxy
    exact (hreal x hx).2.symm.trans ((congrArg g hxy).trans (hreal y hy).2)
  have bza (b : Bool) (x : R b) (hx : (x : X) ∈ d) :
      (C b (G b x) : V4) ∈ r b (i b) := by
    apply (dfZ b (i b) x).mp
    rw [hi]
    exact hdB b hx
  have abY (b : Bool) : ∃ x : R b,
      (C b (G b x) : V4) ∈ r b (i b) ∧ (x : X) ∉ d := by
    obtain ⟨x, hxB, hxd⟩ := hout b
    have hxR : x ∈ R b := (hR b).isClosed.frontier_subset
      ((fq b).symm.subset (Or.inl hxB))
    refine ⟨⟨x, hxR⟩, ?_, hxd⟩
    exact (dfZ b (i b) ⟨x, hxR⟩).mp ((hi b).symm ▸ hxB)
  have hset (b : Bool) (j : Fin (n b)) :
      (Subtype.val : R b → X) ''
        ((fun x : R b => (C b (G b x) : V4)) ⁻¹' r b j) = S b j := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (dfZ b j x).mpr hx
    · intro x hx
      exact ⟨⟨x, hSR b j hx⟩, (dfZ b j ⟨x, hSR b j hx⟩).mp hx, rfl⟩
  apply aalU R hR (hm false).1 hfi
    A r (fun b j => (hA b j).1) (fun b j => (hA b j).2.1)
    (fun b j => (hA b j).2.2) aSX i M G hG C hC
    hqd hd kS bza abY
  dsimp only
  simp only [hset, hi]
  rw [cW]
  congr 1
  rw [hT false, hT true]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨false, j, hj⟩
    · exact ⟨true, j, hj⟩
  · rintro ⟨b, j, hj⟩
    cases b
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨j, hj⟩
end PoincareMT.aY.aE2
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
theorem aamR
    {X E ι κ η : Type*} [Qa X] [T2Space X]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Finite κ] [Finite η]
    {e : ι → Qb X V3} {R : Set X} {M : Set E}
    (hR : IsClosed R) (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hMK : M ⊆ K.space) (G : R ≃ₜ M) (hginv : ∀ x : R, g (G x) = (x : X))
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ Sphere)
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)) (hC : C.f8)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r i)
    (P : η → Set X) (sP : ∀ j, oG e (P j))
    (aLv : Pairwise fun j k => Disjoint (P j) (P k))
    (cW : frontier R = ⋃ j, P j) :
    ∃ l : η ≃ κ, (∀ j, P j ⊆ R) ∧
      (∀ j (x : R), (x : X) ∈ P j ↔ (C (G x) : V4) ∈ r (l j)) ∧
      ∀ j, (fun x : R => (C (G x) : V4)) ''
        ((Subtype.val : R → X) ⁻¹' P j) = r (l j) := by
  classical
  obtain ⟨S, sS, _, hSR, aP4, b24, dfZ, aamS⟩ :=
    kbL hR K g hg hgi hMK G hginv
      A r hA hAS aSX C hC hmark
  have hPS : (⋃ j, P j) = ⋃ i, S i := cW.symm.trans b24
  have hto (j : η) : ∃ i, P j ⊆ S i :=
    ((sP j).isConnected.cDW S
      (fun i => (sS i).isCompact.isClosed) aP4
      ((subset_iUnion P j).trans hPS.subset)).exists
  have c3y (i : κ) : ∃ j, S i ⊆ P j :=
    ((sS i).isConnected.cDW P
      (fun j => (sP j).isCompact.isClosed) aLv
      ((subset_iUnion S i).trans hPS.symm.subset)).exists
  choose label hto using hto
  choose reverse c3y using c3y
  have hleft (j : η) : reverse (label j) = j := by
    by_contra hne
    obtain ⟨x, hx⟩ := (sP j).isConnected.nonempty
    exact disjoint_left.mp (aLv hne) (c3y (label j) (hto j hx)) hx
  have hright (i : κ) : label (reverse i) = i := by
    by_contra hne
    obtain ⟨x, hx⟩ := (sS i).isConnected.nonempty
    exact disjoint_left.mp (aP4 hne) (hto (reverse i) (c3y i hx)) hx
  let l : η ≃ κ := ⟨label, reverse, hleft, hright⟩
  have agN (j : η) : S (l j) = P j := by
    apply Subset.antisymm
    · simpa only [l, Equiv.coe_fn_mk, hleft] using c3y (label j)
    · exact hto j
  refine ⟨l, ?_, ?_, ?_⟩
  · intro j
    rw [← agN j]
    exact hSR (l j)
  · intro j x
    rw [← agN j]
    exact dfZ (l j) x
  · intro j
    rw [← agN j]
    exact aamS (l j)
theorem aE2.aamT
    {X E ι η : Type*} [Qa X] [T2Space X]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E] [Finite η]
    {e : ι → Qb X V3} {R : Set X} {f : X → E}
    (hm : aE2 e f R) (hR : IsClosed R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (P : η → Set X) (sP : ∀ j, oG e (P j))
    (aLv : Pairwise fun j k => Disjoint (P j) (P k))
    (cW : frontier R = ⋃ j, P j) :
    ∃ (A r : η → Set V4) (M : Set E) (G : R ≃ₜ M)
      (C : M ≃ₜ (Sphere \ ⋃ j, A j \ r j : Set V4)),
      (∀ j, c8 V3 (A j) (r j) ∧ A j ⊆ Sphere ∧
        IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A j \ r j))) ∧
      Pairwise (fun j k => Disjoint (A j) (A k)) ∧
      (∀ x : R, (G x : E) = f x) ∧ C.f8 ∧ (∀ j, P j ⊆ R) ∧
      (∀ j (x : R), (x : X) ∈ P j ↔ (C (G x) : V4) ∈ r j) ∧
      ∀ j, (fun x : R => (C (G x) : V4)) ''
        ((Subtype.val : R → X) ⁻¹' P j) = r j := by
  obtain ⟨_, n, A, r, M, G, C, hA, aSX, hG, hC, hmark⟩ := hm
  have hMK : M ⊆ K.space := by
    intro y hy
    let x := G.symm ⟨y, hy⟩
    have hval : f x = y := (hG x).symm.trans
      (congrArg Subtype.val (G.apply_symm_apply _))
    exact hval ▸ (hreal x x.property).1
  have hginv (x : R) : g (G x) = (x : X) := by
    rw [hG x]
    exact (hreal x x.property).2
  obtain ⟨l, hPR, eZ9, f5L⟩ := aamR
    hR K g hg hgi hMK G hginv A r (fun i => (hA i).1) (fun i => (hA i).2.1)
    aSX C hC hmark P sP aLv cW
  have eoQ : (⋃ j, A (l j) \ r (l j)) = ⋃ i, A i \ r i := by
    apply Subset.antisymm
    · exact iUnion_subset fun j => subset_iUnion (fun i => A i \ r i) (l j)
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨l.symm i, by simpa only [l.apply_symm_apply] using hi⟩
  have htarget : (Sphere \ ⋃ i, A i \ r i : Set V4) =
      Sphere \ ⋃ j, A (l j) \ r (l j) := by rw [eoQ]
  let C' := (Homeomorph.setCongr (rfl : M = M)).trans
    (C.trans (Homeomorph.setCongr htarget))
  refine ⟨A ∘ l, r ∘ l, M, G, C', (fun j => hA (l j)),
    (fun j k hjk => aSX (l.injective.ne hjk)), hG,
    hC.setCongr rfl htarget, hPR, ?_, ?_⟩
  · exact eZ9
  · exact f5L
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aE2
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem aalj
    {X E ι ν : Type*} [Qa X] [T2Space X] [Finite ν]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E} {R Q B T : Set X}
    (hm : aE2 e f R) (hR : IsClosed R)
    (hQ : Qe Q) (hPL : j3 e Q) (hQR : Q ⊆ R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (hB : IsConnected B) (hBc : IsClosed B) (hTc : IsClosed T)
    (hBT : Disjoint B T) (hRf : frontier R = B ∪ T)
    (N : ν → Set X) (sN : ∀ i, oG e (N i))
    (coO : Pairwise fun i j => Disjoint (N i) (N j))
    (hNT : ∀ i, Disjoint (N i) T) (hQf : frontier Q = T ∪ ⋃ i, N i) :
    ∀ x ∈ Q, aE2 e f (connectedComponentIn Q x) := by
  classical
  obtain ⟨hf, n, A, r, M, G, C, hA, aSX, hG, hC, hmark⟩ := hm
  have hMK : M ⊆ K.space := by
    intro y hy
    let x := G.symm ⟨y, hy⟩
    have hval : f x = y := (hG x).symm.trans (congrArg Subtype.val (G.apply_symm_apply _))
    exact hval ▸ (hreal x x.property).1
  have hginv (x : R) : g (G x) = (x : X) := by
    rw [hG]
    exact (hreal x x.property).2
  obtain ⟨S, sS, _, _, aP4, hSf, _, _⟩ := kbL
    hR K g hg hgi hMK G hginv A r (fun i => (hA i).1) (fun i => (hA i).2.1)
    aSX C hC hmark
  obtain ⟨i, _, _, hT⟩ := hB.mCU hBc hTc hBT S
    (fun j => (sS j).isConnected) (fun j => (sS j).isCompact.isClosed) aP4
    (hRf.symm.trans hSf)
  let F : {j : Fin n // j ≠ i} ⊕ ν → Set X := Sum.elim (fun j => S j) N
  let sF : ∀ j, oG e (F j) := fun j => by
    cases j with
    | inl j => exact sS j
    | inr j => exact sN j
  have hST (j : {j : Fin n // j ≠ i}) : S j ⊆ T :=
    (subset_iUnion (fun j : {j : Fin n // j ≠ i} => S j) j).trans hT.symm.subset
  have bt9 : Pairwise fun j k => Disjoint (F j) (F k) := by
    intro j k hjk
    cases j with
    | inl j =>
      cases k with
      | inl k => exact aP4 (fun h => hjk (congrArg Sum.inl (Subtype.ext h)))
      | inr k => exact (hNT k).symm.mono_left (hST j)
    | inr j =>
      cases k with
      | inl k => exact (hNT j).mono_right (hST k)
      | inr k => exact coO (fun h => hjk (congrArg Sum.inr h))
  have hFf : frontier Q = ⋃ j, F j := by
    rw [hQf, hT]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨Sum.inl j, hj⟩
      · exact ⟨Sum.inr j, hj⟩
    · rintro ⟨j, hj⟩
      cases j with
      | inl j => exact Or.inl ⟨j, hj⟩
      | inr j => exact Or.inr ⟨j, hj⟩
  intro x hx
  obtain ⟨A', hA', mCV, u, H, hH, hu, _, _, fq⟩ :=
    hPL.mCW hQ hQR
      A r (fun j => (hA j).1) (fun j => (hA j).2.1) aSX (fun j => (hA j).2.2)
      f hf G hG C hC hmark F sF bt9 hFf hx
  exact aE2.f5z A' _
    (fun j => (hA' j).1) (fun j => (hA' j).2.1) mCV (fun j => (hA' j).2.2)
    hf u hu H hH fq
end PoincareMT.aY.aE2
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.qNx
    {ι κ α ν E : Type*} [Fintype ι] [Fintype κ] [Finite ν]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {e : α → Qb (lY ι κ L) V3}
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hindex : Fintype.card ι ≤ 2)
    {f : lY ι κ L → E}
    (c : aA6 e (p7 ι κ L) ν)
    (K : SimplicialComplex ℝ E) (g : E → lY ι κ L)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ p7 ι κ L, f x ∈ K.space ∧ g (f x) = x)
    {x : lY ι κ L} (hx : x ∈ c.carrier)
    (hm : aE2 e f (connectedComponentIn c.carrier x)) :
    Qe (connectedComponentIn c.carrier x) ∧
      j3 e (connectedComponentIn c.carrier x) ∧
      IsConnected (connectedComponentIn c.carrier x) ∧
      Disjoint (connectedComponentIn c.carrier x) (frontier (p7 ι κ L)) ∧
      frontier (connectedComponentIn c.carrier x) =
        ⋃ j : {j : ν × Bool // c.ports j ⊆ connectedComponentIn c.carrier x}, c.ports j := by
  exact c.mC6
    (fun _ s => s.aaqJ L he hdim hindex)
    K g hg hgi hreal hx hm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNt
    {ι κ α ν : Type*} [Fintype ι] [Fintype κ] [Finite ν]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D)
    (c : aA6 e (closure (p7 ι κ L \ D)) ν)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let R := closure (p7 ι κ L \ D)
    ∃ (Q : ν × Bool → Set (lY ι κ L)) (t : Finset (ν × Bool)),
      (∀ i, IsCompact (Q i) ∧ frontier (Q i) = c.ports i ∧
        aPk V3 (Q i) (c.ports i) ∧ Q i ⊆ interior R) ∧
      Pairwise (fun i j : t => Disjoint (Q i) (Q j)) ∧
      let A := R \ ⋃ i : t, interior (Q i)
      IsCompact A ∧ IsConnected A ∧ j3 e A ∧
      frontier A = frontier R ∪ ⋃ i : t, c.ports i ∧ frontier R ⊆ A ∧
      A ⊆ c.carrier ∧ (∀ x ∈ A, connectedComponentIn c.carrier x = A) ∧
      (∀ i : t, A ∩ Q i = c.ports i) ∧
      (∀ i, (c.ports i ∩ A).Nonempty ↔ i ∈ t) ∧
      A ∪ ⋃ i : t, Q i = R := by
  classical
  let R := closure (p7 ι κ L \ D)
  obtain ⟨hR,hsub,_,_,hint,_,_⟩ := bD.bQQ he hdim hi
  have heR := bD.dX2 he hdim hi
  have hRc := bD.mKj he hdim hi
  obtain ⟨Q,hQ,cW,hball,_,lU,_,t,cD7,_,_,_,cD8⟩ :=
    qNK L c.ports c.bDP he hdim
      (fun i => ((c.ciG i).trans (c.cwh i.1)).trans (interior_mono hsub)) c.cU3
  have auI := bD.qNN (by omega) Q
    (fun i => (hQ i).isClosed) lU (fun i => by
      rw [cW i]
      apply disjoint_left.mpr
      intro x hxD hxS
      have hxE := c.cwh i.1 (c.ciG i hxS)
      rw [hint] at hxE
      exact hxE.2 hxD)
  have kfF (i : ν × Bool) : Q i ⊆ interior R := by
    intro x hx
    change x ∈ interior (closure (p7 ι κ L \ D))
    rw [hint]
    exact ⟨lU i hx, fun hxD =>
      auI.2 (Or.inl hxD) (mem_iUnion.mpr ⟨i,hx⟩)⟩
  let A := R \ ⋃ i : t, interior (Q i)
  obtain ⟨hA,hAc,heA,hAf,hRA⟩ := qNP heR hR hRc
    (Finset.univ : Finset t) (fun i => Q i) (fun i => c.ports i)
    (fun i _ => hQ i) (fun i _ => c.bDP i) (fun i _ => cW i)
    (fun i _ => hball i) (fun i _ => kfF i) (fun _ _ _ _ hij => cD7 hij)
  simp only [Finset.mem_univ,iUnion_true] at hA hAc heA hAf hRA
  have lP : A ⊆ c.carrier ∧ ∀ x ∈ A, connectedComponentIn c.carrier x = A :=
    c.qNQ Q t cW cD8 hAf heA hAc hRA
      (bD.keB he hdim hi).nonempty
  obtain ⟨hAC,xO⟩ := lP
  have kS (i : t) : A ∩ Q i = c.ports i := by
    rw [←cW i,(hQ i).isClosed.frontier_eq]
    apply Subset.antisymm
    · rintro x ⟨hxA,hxQ⟩
      exact ⟨hxQ,fun hx => hxA.2 (mem_iUnion.mpr ⟨i,hx⟩)⟩
    · rintro x ⟨hxQ,aga⟩
      refine ⟨⟨interior_subset (kfF i hxQ),?_⟩,hxQ⟩
      intro hx
      obtain ⟨j,hxj⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact aga (hij.symm ▸ hxj)
      · exact disjoint_left.mp (cD7 hij) hxQ (interior_subset hxj)
  refine ⟨Q,t,fun i => ⟨hQ i,cW i,hball i,kfF i⟩,cD7,
    hA,hAc,heA,hAf,hRA,hAC,xO,kS,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨x,hxi,hxA⟩
      by_contra hi
      obtain ⟨j,hj⟩ := cD8 i hi
      exact hxA.2 (mem_iUnion.mpr ⟨j,hj ((hball i).1 hxi)⟩)
    · intro hi
      obtain ⟨x,hx⟩ := (c.bDP i).isConnected.nonempty
      exact ⟨x,hx,((kS ⟨i,hi⟩).symm.subset hx).1⟩
  · apply Subset.antisymm
    · exact union_subset sdiff_subset (iUnion_subset fun i => (kfF i).trans interior_subset)
    · intro x hx
      by_cases hh : x ∈ ⋃ i : t, Q i
      · exact Or.inr hh
      · exact Or.inl ⟨hx,fun hint => hh (iUnion_mono (fun _ => interior_subset) hint)⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aiV.aaJ1
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (e' : β → OpenPartialHomeomorph (lY ι κ L) V3)
    (he' : j3 e' (closure (p7 ι κ L \ D))) :
    let E := closure (p7 ι κ L \ D)
    ∃ (j : V2 → lY ι κ L) (rim : C(Q2, frontier E)),
      e5 e' j D2 ∧ Topology.IsEmbedding (fun x : D2 => j x) ∧
      MapsTo j D2 E ∧ (∀ x : Q2, j x = (rim x : lY ι κ L)) ∧
      (∀ x : D2, j x ∈ frontier E ↔ x.val ∈ Q2) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 ∧
      ¬ ∃ F : C(D2, frontier E),
        ∀ x : Q2, F ⟨x, sphere_subset_closedBall x.property⟩ = rim x := by
  dsimp only
  let E := closure (p7 ι κ L \ D)
  obtain ⟨j₀, kfD, hj₀, hji₀, hjE₀, cL5, kfE, afyK⟩ :=
    b.qVp he hdim hi
  let f : C(D2, E) :=
    ⟨fun x => ⟨j₀ x, hjE₀ x.property⟩, hji₀.continuous.subtype_mk _⟩
  let u : C(frontier E, frontier E) := ContinuousMap.id _
  have anv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((dO.acZ.map kfD.continuous).map u.continuous)) ≠ 1 := by
    have hid : (dO.acZ.map kfD.continuous).map u.continuous =
        dO.acZ.map kfD.continuous := by apply Path.ext; rfl
    rwa [hid]
  obtain ⟨j, rim, hj, hji, hjE, lW, kZ, himage⟩ :=
    dO.f7w e' E he'
      (frontier E) subset_rfl
      (by simpa only [Subtype.coe_preimage_self] using
        (isOpen_univ : IsOpen (univ : Set (frontier E))))
      f kfD cL5 u anv
  have aze : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 := by
    have hid : (dO.acZ.map rim.continuous).map u.continuous =
        dO.acZ.map rim.continuous := by apply Path.ext; rfl
    rwa [hid] at himage
  refine ⟨j, rim, hj, hji, hjE, lW, kZ, aze, ?_⟩
  rintro ⟨F, hF⟩
  exact aze (dO.qUt rim F hF)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
noncomputable local instance afyw : Ql P2 :=
  fun _ _ => Classical.propDecidable _
open Classical in
theorem oG.aaGB
    {X α : Type*} [MetricSpace X]
    {e : α → Qb X V3} {S E : Set X}
    (s : oG e S) (he : j3 e E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    {B J : Set P2}
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E)
    (kZ : ∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qb X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i, (e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0)
    {f : P2 → X} (C : aIt J K.space f p B)
    (awT : ∀ i, c8 ℝ (C.pieces i) (C.pieces i ∩ B))
    (i : C.right.lJ.pZ.ConnectedComponent)
    {D U : Set P2} (hD : c8 P2 D (U ∪ C.pieces i))
    (hU : c8 ℝ U (U ∩ C.pieces i))
    (hDK : D ⊆ K.space) (hDB : D ∩ B = U) :
    ∃ j, ∃ A V T : Set P2,
      c8 P2 A (V ∪ C.pieces j) ∧
      c8 ℝ V (V ∩ C.pieces j) ∧
      A ⊆ K.space ∧ A ∩ B = V ∧
      A ∩ (⋃ k, C.pieces k) = C.pieces j ∧
      Qe T ∧ A ∪ T = K.space ∧ A ∩ T = C.pieces j := by
  let := C.dtC
  have hsub : ∀ j, C.pieces j ⊆ K.space := fun j x hx =>
    (C.bcY.subset (C.cover.symm.subset (mem_iUnion.mpr ⟨j,hx⟩))).1
  choose a b hab rP using fun j => (awT j).brT
  have hball : ∀ j, c8 ℝ (C.pieces j) {a j,b j} :=
    fun j => rP j ▸ awT j
  have haB : ∀ j, a j ∈ B := fun j =>
    ((rP j).symm.subset (Or.inl rfl)).2
  have hbB : ∀ j, b j ∈ B := fun j =>
    ((rP j).symm.subset (Or.inr rfl)).2
  have aaIN : ∀ j, C.pieces j \ {a j,b j} ⊆ K.space \ B :=
    fun j x hx => ⟨hsub j hx.1,fun hxB => hx.2 ((rP j).subset ⟨hx.1,hxB⟩)⟩
  have aaIO : U ∩ C.pieces i = {a i,b i} := by
    rw [←rP i]
    ext x
    constructor
    · exact fun hx => ⟨hx.2,(hDB.symm.subset hx.1).2⟩
    · exact fun hx => ⟨hDB.subset ⟨hD.1 (Or.inr hx.1),hx.2⟩,hx.1⟩
  obtain ⟨T,hT,hcover,hDT⟩ := s.qT1 he K hK p hp hpi
    hps kZ mD hD hDK (fun x hx => (hDB.symm.subset hx).2)
    (C.topology i).1.isClosed
  obtain ⟨j,A,V,hA,hV,hAD,hAB,hVW,kS,_⟩ :=
    aaDQ C.pieces a b hball hab C.disjoint hsub
      haB hbB aaIN i hD (aaIO ▸ hU) hDB hT.isClosed
      hcover.symm.subset hDT
  have hAK := hAD.trans hDK
  obtain ⟨T',hT',asK,hAT'⟩ := s.qT1 he K hK p hp hpi
    hps kZ mD hA hAK (fun x hx => (hAB.symm.subset hx).2)
    (C.topology j).1.isClosed
  exact ⟨j,A,V,T',hA,hVW.symm ▸ hV,hAK,hAB,kS,hT',asK,hAT'⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
set_option quotPrecheck false
local notation "P2" => (ℝ × ℝ)
local notation "Rect" => (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
local notation "Ends" => (({0,1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)
local notation "Corners" => (({0,1} : Set ℝ) ×ˢ ({-1,1} : Set ℝ))
local notation "Sides" => (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ))
theorem aaGY
    {X α I : Type*} [Qa X] [T2Space X] [Finite I]
    {e : α → Qb X V3} {R D S S' F : Set X}
    (he : j3 e R)
    (s' : oG e S') (hSR' : S' ⊆ interior R)
    (hn' : ¬∃ B,B ⊆ R ∧ Nonempty (adW e B S'))
    (Q : Qb X V3) (hDQ : D ⊆ Q.source)
    (hQ : ∀ a,(e a).symm.trans Q ∈ jz V3)
    {A : Set P2} (p : P2 → X) (hp : e5 e p A)
    (hpi : InjOn p A) (hpD : p '' A ⊆ D)
    (n : I → ℕ) (P : ∀ k,Polygon P2 (n k+3))
    (hP : ∀ k,Function.Injective (P k) ∧ (P k).vH)
    (hPA : ∀ k,(P k).boundary ℝ ⊆ A)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    (axW : p '' (⋃ k,(P k).boundary ℝ) = S ∩ F)
    (G : SimplicialComplex ℝ V3) (hG : G.space = Q '' (S ∩ F))
    (i j : I) (hij : i ≠ j) (r : P2 → X)
    (hr : e5 e r Rect) (hri : InjOn r Rect)
    (hrD : r '' Rect ⊆ D)
    (htrace : r '' Rect ∩ (S ∩ F) = r '' Ends)
    (hleft : r (0,0) ∈ p '' (P i).boundary ℝ)
    (hright : r (1,0) ∈ p '' (P j).boundary ℝ)
    (hnew : S' ∩ F = ((S ∩ F) \ (r '' Ends \ r '' Corners)) ∪ r '' Sides)
    (mD : ∀ x ∈ S' ∩ F,∃ H : Qb X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ a,(e a).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S' ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ F ↔ H y 0 = 0)
    (hmin : ∀ d : Set X × Qb X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬∃ B,B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a,(e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ F ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ F) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces,a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space,∀ O : Set V3,IsOpen O → w ∈ O →
          ∃ C : Qb V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source,d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ y ∈ C.source,d.2.1.symm y ∈ d.1 ↔ (C y).2 = 0) ∧
            ∀ y ∈ C.source,d.2.1.symm y ∈ F ↔ (C y).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space)) : False := by
  classical
  have hpQ : MapsTo p A Q.source := fun x hx => hDQ (hpD ⟨x,hx,rfl⟩)
  have hrQ : MapsTo r Rect Q.source := fun x hx => hDQ (hrD ⟨x,hx,rfl⟩)
  obtain ⟨G',hG',hGs,hpres,q7,hdegree,_,hlt⟩ :=
    aaFA Q hQ p hp hpi hpQ n P hP hPA hdis
      axW G hG i j hij r hr hri hrQ htrace hleft hright hnew
  have hCQ : S' ∩ F ⊆ Q.source := by
    intro x hx
    rcases hnew.subset hx with hx | ⟨z,hz,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := axW.symm.subset hx.1
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      exact hpQ (hPA k hk)
    · apply hrQ
      refine ⟨hz.1,?_⟩
      rcases hz.2 with h | h
      · norm_num [h]
      · have h' : z.2 = 1 := h
        norm_num [h']
  have jU := aaHN he hSR' Q hQ hCQ mD
  apply (Nat.not_le_of_gt hlt)
  apply hmin (S',Q,G')
  exact ⟨⟨s'⟩,hSR',hn',hDQ,hQ,hCQ,hG',hGs,hpres,q7,hdegree,
    fun w hw => jU w (hGs.subset hw)⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Rect" => Set.prod (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1)
theorem uY.aaKc
    {X α F : Type*} [Qa X] [T2Space X]
    [Qd F] [Qh ℝ F] [FiniteDimensional ℝ F]
    {e : α → Qb X V3} {R E W S : Set X} {j : V2 → X}
    (P : uY e (E ∩ W) j)
    (bDX : frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S))
    (hPO : MapsTo P.map (Disk ×ˢ I) (interior R))
    {d U C : Set F} {a b : F} (hd : c8 P2 d (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hab : a ≠ b) (hUC : U ∩ C = {a,b})
    (H : Disk ≃ₜ d) (hH : H.f8)
    (aRy : ∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : F) ∈ U ∪ C)
    {f : F → X} (hj : ∀ z : Disk, j z = f (H z))
    (hjU : ∀ z : Disk, j z ∈ frontier E ↔ (H z : F) ∈ U)
    (hjC : ∀ z : Disk, j z ∈ S ↔ (H z : F) ∈ C)
    (hmark : ∀ z ∈ Rim, ∀ t ∈ I,
      (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
      (P.map (z,t) ∈ S ↔ j z ∈ S)) :
    ∃ (k : F × ℝ → X) (B T : Set X) (r : P2 → X),
      e5 e k (d ×ˢ I) ∧ InjOn k (d ×ˢ I) ∧
      (∀ x ∈ d,k (x,0) = f x) ∧
      B = k '' (d ×ˢ I) ∧ T = k '' (((U ∪ C) ×ˢ I) ∪ (d ×ˢ ({-1,1} : Set ℝ))) ∧
      Nonempty (adW e B T) ∧ B ⊆ E ∩ W ∧ B ⊆ interior R ∧
      (∀ z ∈ d ×ˢ I,k z ∈ frontier E ↔ z.1 ∈ U) ∧
      (∀ z ∈ d ×ˢ I,k z ∈ S ↔ z.1 ∈ C) ∧
      B ∩ S = k '' (C ×ˢ I) ∧
      e5 e r Rect ∧ InjOn r Rect ∧ r '' Rect = k '' (U ×ˢ I) ∧
      r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) = k '' (U ×ˢ ({-1,1} : Set ℝ)) ∧
      B ∩ frontier E = r '' Rect ∧ T ∩ frontier E = r '' Rect ∧
      (T \ r '' Rect).Nonempty ∧ MapsTo r Rect ((frontier E ∩ W) ∩ interior R) ∧
      (∀ t ∈ I,r (0,t) = k (a,t)) ∧ (∀ t ∈ I,r (1,t) = k (b,t)) ∧
      (∀ z ∈ Rect,r z ∈ S ↔ z.1 = 0 ∨ z.1 = 1) ∧
      (∀ z (hz : z ∈ d ×ˢ I),k z = P.map (H.symm ⟨z.1,hz.1⟩,z.2)) := by
  obtain ⟨k,hk,hki,hkP,hk0,hkN,hball,hkU,hkC,hBU,hBC,_,hTU,bpp⟩ :=
    P.qSz bDX hPO hd H hH aRy hj hjU hjC hmark
  obtain ⟨r,hr,hri,aNN,dIa,hr0,hr1,hrS,_⟩ :=
    qT0 hU hab (subset_union_left.trans hd.1) hUC hk hki hkC
  let B := k '' (d ×ˢ I)
  let T := k '' (((U ∪ C) ×ˢ I) ∪ (d ×ˢ ({-1,1} : Set ℝ)))
  have hBE : B ⊆ E ∩ W := by rintro _ ⟨z,hz,rfl⟩; exact (hkN hz).1
  have hBR : B ⊆ interior R := by rintro _ ⟨z,hz,rfl⟩; exact (hkN hz).2
  have qUy : B ∩ frontier E = r '' Rect := hBU.trans aNN.symm
  refine ⟨k,B,T,r,hk,hki,hk0,rfl,rfl,hball,hBE,hBR,hkU,hkC,hBC,
    hr,hri,aNN,dIa,qUy,hTU.trans aNN.symm,aNN.symm ▸ bpp,?_,hr0,hr1,hrS,hkP⟩
  intro z hz
  have hzB := qUy.symm.subset ⟨z,hz,rfl⟩
  exact ⟨⟨hzB.2,(hBE hzB.1).2⟩,hBR hzB.1⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Rect" => Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
local notation "Minus" => Set.prod (Set.prod (Icc (-1 : ℝ) 0) I) (Icc (0 : ℝ) 1)
local notation "Corners" => Set.prod ({0,1} : Set ℝ) ({-1,1} : Set ℝ)
theorem uY.aaHf
    {X ι V : Type*} [Qa X] [T2Space X]
    [Qd V] [Qh ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qb X V3} {E W S R : Set X} {j : V2 → X}
    (P : uY e (E ∩ W) j)
    (bDX : frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S))
    (hPO : MapsTo P.map (Disk ×ˢ I) (interior R))
    {d U C : Set V} {a₀ a₁ : V}
    (hd : c8 P2 d (U ∪ C))
    (hU : c8 ℝ U {a₀,a₁})
    (hC : c8 ℝ C {a₀,a₁})
    (hab : a₀ ≠ a₁) (hUC : U ∩ C = {a₀,a₁})
    (H : Disk ≃ₜ d) (hH : H.f8)
    (aRy : ∀ z : Disk,(z : V2) ∈ Rim ↔ (H z : V) ∈ U ∪ C)
    {f : V → X} (hj : ∀ z : Disk,j z = f (H z))
    (hjU : ∀ z : Disk,j z ∈ frontier E ↔ (H z : V) ∈ U)
    (hjC : ∀ z : Disk,j z ∈ S ↔ (H z : V) ∈ C)
    (hmark : ∀ z ∈ Rim,∀ t ∈ I,
      (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
      (P.map (z,t) ∈ S ↔ j z ∈ S))
    {k : V × ℝ → X}
    (hk : ∀ z (hz : z ∈ d ×ˢ I),k z = P.map (H.symm ⟨z.1,hz.1⟩,z.2 / 2))
    {r : P2 → X}
    (hr₀ : ∀ t ∈ I,r (0,t) = k (a₀,t))
    (hr₁ : ∀ t ∈ I,r (1,t) = k (a₁,t))
    {x : X} (hx : x ∈ r '' Corners) :
    ∃ a ∈ ({a₀,a₁} : Set V), ∃ (positive : Bool)
      (ftR : V × ℝ → X) (q : P2 → V) (u : C3 → X),
      (∀ z (hz : z ∈ d ×ˢ I),ftR z = P.map (H.symm ⟨z.1,hz.1⟩,z.2)) ∧
      fF q Rect ∧ InjOn q Rect ∧ MapsTo q Rect d ∧ q 0 = a ∧
      e5 e u Minus ∧ InjOn u Minus ∧
      (∀ z,u z = ftR (q (z.2,-z.1.1),
        if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4))) ∧
      u 0 = x ∧ u '' Minus ⊆ (E ∩ W) ∩ interior R ∧
      (∀ z ∈ Minus,u z ∈ frontier E ↔ z.1.1 = 0) ∧
      (∀ z ∈ Minus,u z ∈ S ↔ z.2 = 0) ∧
      ∀ z ∈ Minus,u z ∈ P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) ↔ z.1.2 ≤ 0 := by
  have aij (a b : V) (ha : a ∈ ({a₀,a₁} : Set V))
      (hU' : c8 ℝ U {a,b})
      (hC' : c8 ℝ C {a,b})
      (hab' : a ≠ b) (hUC' : U ∩ C = {a,b})
      (t : ℝ) (ht : t ∈ ({-1,1} : Set ℝ)) :
      ∃ endpoint ∈ ({a₀,a₁} : Set V), ∃ (positive : Bool)
        (ftR : V × ℝ → X) (q : P2 → V) (u : C3 → X),
        (∀ z (hz : z ∈ d ×ˢ I),ftR z = P.map (H.symm ⟨z.1,hz.1⟩,z.2)) ∧
        fF q Rect ∧ InjOn q Rect ∧ MapsTo q Rect d ∧ q 0 = endpoint ∧
        e5 e u Minus ∧ InjOn u Minus ∧
        (∀ z,u z = ftR (q (z.2,-z.1.1),
          if positive then 1/2+z.1.2/4 else -(1/2+z.1.2/4))) ∧
        u 0 = k (a,t) ∧ u '' Minus ⊆ (E ∩ W) ∩ interior R ∧
        (∀ z ∈ Minus,u z ∈ frontier E ↔ z.1.1 = 0) ∧
        (∀ z ∈ Minus,u z ∈ S ↔ z.2 = 0) ∧
        ∀ z ∈ Minus,u z ∈ P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) ↔ z.1.2 ≤ 0 := by
    obtain ⟨positive,a2E⟩ : ∃ positive : Bool,t = if positive then (1 : ℝ) else -1 := by
      rcases ht with ht | ht
      · exact ⟨false,ht⟩
      · exact ⟨true,ht⟩
    obtain ⟨ftR,q,u,hw,hq,hqi,hqd,hq0,hu,hui,aw6,hu0,huN,huF,huS,huB⟩ :=
      P.aaE3 bDX hd hU' hC' hab' hUC'
        H hH aRy hj hjU hjC hmark positive
    have haD : a ∈ d := hq0 ▸ hqd (by
      change ((0 : ℝ) ∈ Icc 0 1) ∧ ((0 : ℝ) ∈ Icc 0 1)
      norm_num)
    have htI : t ∈ I := by rw [a2E]; cases positive <;> norm_num
    have hsI : (if positive then (1/2 : ℝ) else -1/2) ∈ I := by
      cases positive <;> norm_num
    have hzero : u 0 = k (a,t) := by
      rw [hu0,hw _ ⟨haD,hsI⟩,hk _ ⟨haD,htI⟩]
      change P.map (H.symm ⟨a,haD⟩,if positive then (1/2 : ℝ) else -1/2) =
        P.map (H.symm ⟨a,haD⟩,t/2)
      rw [a2E]
      cases positive <;> norm_num
    have huR : u '' Minus ⊆ interior R := by
      rintro _ ⟨z,hz,rfl⟩
      have hzq : (z.2,-z.1.1) ∈ Rect :=
        ⟨hz.2,⟨by linarith [hz.1.1.2],by linarith [hz.1.1.1]⟩⟩
      have hzt : (if positive then (1/2 : ℝ)+z.1.2/4 else -(1/2+z.1.2/4)) ∈ I := by
        change (-1 ≤ (if positive then (1/2 : ℝ)+z.1.2/4 else -(1/2+z.1.2/4))) ∧
          (if positive then (1/2 : ℝ)+z.1.2/4 else -(1/2+z.1.2/4)) ≤ 1
        split <;> constructor <;> linarith [hz.1.2.1,hz.1.2.2]
      rw [aw6,hw _ ⟨hqd hzq,hzt⟩]
      exact hPO ⟨(H.symm ⟨q (z.2,-z.1.1),hqd hzq⟩).property,hzt⟩
    exact ⟨a,ha,positive,ftR,q,u,hw,hq,hqi,hqd,hq0,hu,hui,aw6,hzero,
      fun y hy => ⟨huN hy,huR hy⟩,huF,huS,huB⟩
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩ := hx
  have htI : t ∈ I := by
    have ht' : t = -1 ∨ t = 1 := by simpa only [mem_insert_iff,mem_singleton_iff] using ht
    rcases ht' with rfl | rfl <;> norm_num
  rcases hs with hs | hs
  · change s = 0 at hs
    subst s
    rw [hr₀ t htI]
    exact aij a₀ a₁ (by simp) hU hC hab hUC t ht
  · change s = 1 at hs
    subst s
    rw [hr₁ t htI]
    exact aij a₁ a₀ (by simp) (by simpa only [pair_comm] using hU)
      (by simpa only [pair_comm] using hC) hab.symm
      (hUC.trans (Set.pair_comm _ _)) t ht
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option quotPrecheck false
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Rect" => (J ×ˢ I)
local notation "RectRim" => ((({0,1} : Set ℝ) ×ˢ I) ∪ (J ×ˢ ({-1,1} : Set ℝ)))
theorem aaKj
    {X α : Type*} [Qa X] [T2Space X]
    {e : α → Qb X V3} {D W O R E S : Set X}
    (H : Disk ≃ₜ Rect) (hH : H.f8)
    (v : V2 → P2) (atL : ∀ z : Disk,(H z : P2) = v z)
    (r : P2 → X) (c : V2 × ℝ → X)
    (hc : e5 e c (Disk ×ˢ J)) (hci : InjOn c (Disk ×ˢ J))
    (mKN : MapsTo c (Disk ×ˢ J) (D ∩ W))
    (hcO : MapsTo c (Disk ×ˢ J) (O ∩ interior R))
    (hc0 : ∀ z ∈ Disk,c (z,0) = r (v z))
    (hcE : ∀ z ∈ Disk ×ˢ J,c z ∈ E ↔ z.2 = 0)
    (hcS : ∀ z ∈ Disk ×ˢ J,c z ∈ S ↔ r (v z.1) ∈ S) :
    ∃ (u : P2 → V2) (k : P2 × ℝ → X),
      fF u Rect ∧ (∀ z : Rect,(H.symm z : V2) = u z) ∧
      (∀ z,k z = c (u z.1,z.2)) ∧ k '' (Rect ×ˢ J) = c '' (Disk ×ˢ J) ∧
      e5 e k (Rect ×ˢ J) ∧ InjOn k (Rect ×ˢ J) ∧
      MapsTo k (Rect ×ˢ J) (D ∩ W) ∧ MapsTo k (Rect ×ˢ J) (O ∩ interior R) ∧
      (∀ z ∈ Rect,k (z,0) = r z) ∧
      (∀ z ∈ Rect ×ˢ J,k z ∈ E ↔ z.2 = 0) ∧
      (∀ z ∈ Rect ×ˢ J,k z ∈ S ↔ r z.1 ∈ S) ∧
      k '' (Rect ×ˢ J) ∩ E = r '' Rect ∧
      Nonempty (adW e (k '' (Rect ×ˢ J))
        (k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ))))) := by
  obtain ⟨u,hu,aw6⟩ := hH.symm
  have azI : MapsTo u Rect Disk := by
    intro z hz
    rw [←aw6 ⟨z,hz⟩]
    exact (H.symm ⟨z,hz⟩).property
  have aBr : MapsTo v Disk Rect := by
    intro z hz
    rw [←atL ⟨z,hz⟩]
    exact (H ⟨z,hz⟩).property
  have hvu : LeftInvOn v u Rect := by
    intro z hz
    rw [←aw6 ⟨z,hz⟩,←atL,H.apply_symm_apply]
  have huv : LeftInvOn u v Disk := by
    intro z hz
    rw [←atL ⟨z,hz⟩,←aw6,H.symm_apply_apply]
  obtain ⟨K,_,hK,hKs,_,_⟩ :=
    (aa2 (by norm_num : (0 : ℝ) < 1)).aN8
  have hid : fF (id : ℝ → ℝ) J :=
    ⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let g := Prod.map u (id : ℝ → ℝ)
  have hg : fF g (Rect ×ˢ J) := hu.prodMap hid
  have aQG : MapsTo g (Rect ×ˢ J) (Disk ×ˢ J) := fun z hz => ⟨azI hz.1,hz.2⟩
  have hgi : InjOn g (Rect ×ˢ J) := by
    intro z hz w hw heq
    exact Prod.ext (hvu.injOn hz.1 hw.1 (congrArg Prod.fst heq))
      (show z.2 = w.2 from congrArg (fun z : V2 × ℝ => z.2) heq)
  let k := c ∘ g
  have hk : e5 e k (Rect ×ˢ J) := by
    obtain ⟨K,hK,hKs,hKf⟩ := hg
    rw [←hKs]
    exact hc.afH K hK ⟨K,hK,rfl,hKf⟩
      (fun z hz => aQG (hKs.subset hz))
  have hki : InjOn k (Rect ×ˢ J) := hci.comp hgi aQG
  have hk0 (z : P2) (hz : z ∈ Rect) : k (z,0) = r z := by
    change c (u z,0) = r z
    rw [hc0 (u z) (azI hz),hvu hz]
  have hkE (z : P2 × ℝ) (hz : z ∈ Rect ×ˢ J) : k z ∈ E ↔ z.2 = 0 :=
    hcE (g z) (aQG hz)
  refine ⟨u,k,hu,aw6,fun _ => rfl,?_,hk,hki,
    fun z hz => mKN (aQG hz),fun z hz => hcO (aQG hz),hk0,hkE,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨g z,aQG hz,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      refine ⟨(v z.1,z.2),⟨aBr hz.1,hz.2⟩,?_⟩
      change c (u (v z.1),z.2) = c z
      rw [huv hz.1]
  · intro z hz
    have h := hcS (g z) (aQG hz)
    change k z ∈ S ↔ r (v (u z.1)) ∈ S at h
    simpa only [hvu hz.1] using h
  · ext x
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hx⟩
      have ht := (hkE z hz).mp hx
      rw [show z = (z.1,0) from Prod.ext rfl ht,hk0 z.1 hz.1]
      exact ⟨z.1,hz.1,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hzero : (z,0) ∈ Rect ×ˢ J := ⟨hz,by norm_num⟩
      exact ⟨⟨(z,0),hzero,hk0 z hz⟩,(hk0 z hz) ▸ (hkE (z,0) hzero).mpr rfl⟩
  · have iOI : c8 P2 Rect RectRim :=
      (aa2 (by norm_num : (0 : ℝ) < 1)).prod
        (aa2 (by norm_num : (-1 : ℝ) < 1))
    exact bUI
      (iOI.prod (aa2 (by norm_num : (0 : ℝ) < 1)))
      (ContinuousLinearEquiv.ofFinrankEq (by simp)) hk subset_rfl hki
theorem aiV.aaJE
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S W : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hW : j3 e W) (hWS : frontier W = S)
    (hSR : S ⊆ interior (p7 ι κ L)) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (_hcross : ∀ x ∈ S ∩ frontier E,∃ H : OpenPartialHomeomorph X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0)
      {r : P2 → X} (_hr : e5 e r Rect)
      (_hri : InjOn r Rect) (_hrF : MapsTo r Rect (frontier E))
      (_hrW : MapsTo r Rect W) (_hrR : MapsTo r Rect (interior R))
      {O : Set X} (_hO : IsOpen O) (_hrO : r '' Rect ⊆ O),
    ∃ k : P2 × ℝ → X,
      e5 e k (Rect ×ˢ J) ∧ InjOn k (Rect ×ˢ J) ∧
      MapsTo k (Rect ×ˢ J) (D ∩ W) ∧ MapsTo k (Rect ×ˢ J) (O ∩ interior R) ∧
      (∀ z ∈ Rect,k (z,0) = r z) ∧
      (∀ z ∈ Rect ×ˢ J,k z ∈ E ↔ z.2 = 0) ∧
      (∀ z ∈ Rect ×ˢ J,k z ∈ S ↔ r z.1 ∈ S) ∧
      k '' (Rect ×ˢ J) ∩ E = r '' Rect ∧
      Nonempty (adW e (k '' (Rect ×ˢ J))
        (k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ))))) ∧
      ∃ (H : Disk ≃ₜ Rect) (v : V2 → P2) (c : V2 × ℝ → X) (u : P2 → V2),
        H.f8 ∧ fF v Disk ∧
        (∀ z : Disk,(H z : P2) = v z) ∧
        e5 e c (Disk ×ˢ J) ∧ InjOn c (Disk ×ˢ J) ∧
        fF u Rect ∧ (∀ z : Rect,(H.symm z : V2) = u z) ∧
        (∀ z,k z = c (u z.1,z.2)) ∧ k '' (Rect ×ˢ J) = c '' (Disk ×ˢ J) ∧
        ∃ (K : Set X) (s : Finset (D ∪ K : Set X))
          (P : c4N e D W (O ∩ interior R) (r ∘ v) K s),
          P.map = c ∧ ∀ z ∈ Rect ×ˢ J,
            P.dtF (P.graph (k z)) = (P.graph (r z.1),P.delta * z.2) := by
  intro X R E mD r hr hri hrF hrW hrR O hO hrO
  have iOI : c8 P2 Rect RectRim :=
    (aa2 (by norm_num : (0 : ℝ) < 1)).prod
      (aa2 (by norm_num : (-1 : ℝ) < 1))
  have aSZ : c8 P2 Disk Rim :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨H,hH,_hHrim⟩ := aSZ.buh iOI
  have cVx := hH
  obtain ⟨v,hv,atL⟩ := cVx
  have aBr : MapsTo v Disk Rect := by
    intro z hz
    rw [←atL ⟨z,hz⟩]
    exact (H ⟨z,hz⟩).property
  have hvi : InjOn v Disk := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((atL ⟨x,hx⟩).trans (hxy.trans (atL ⟨y,hy⟩).symm))))
  let j := r ∘ v
  have hj : e5 e j Disk := by
    obtain ⟨K,hK,hKs,hKf⟩ := hv
    rw [←hKs]
    exact hr.afH K hK ⟨K,hK,rfl,hKf⟩
      (fun z hz => aBr (hKs.subset hz))
  have hji : InjOn j Disk := hri.comp hvi aBr
  have hjF : MapsTo j Disk (frontier E) := fun z hz => hrF (aBr hz)
  have hjW : MapsTo j Disk W := fun z hz => hrW (aBr hz)
  have hjR : MapsTo j Disk (interior R) := fun z hz => hrR (aBr hz)
  have hjO : j '' Disk ⊆ O := by
    rintro x ⟨z,hz,rfl⟩
    exact hrO ⟨v z,aBr hz,rfl⟩
  obtain ⟨c,hc,hci,mKN,hcO,hc0,hcE,hcS,_hcbase,_hcball,ana⟩ :=
    b.aaGn he hdim hi hW hWS hSR mD
      hj hji hjF hjW hjR hO hjO
  obtain ⟨u,k,hu,aw6,hkeq,himage,hk,hki,gSi,hkO,hk0,hkE,hkS,hbase,hball⟩ :=
    aaKj H hH v atL r c hc hci mKN hcO hc0 hcE hcS
  obtain ⟨K,s,P,hPc⟩ := ana
  refine ⟨k,hk,hki,gSi,hkO,hk0,hkE,hkS,hbase,hball,
    H,v,c,u,hH,hv,atL,hc,hci,hu,aw6,hkeq,himage,K,s,P,hPc,?_⟩
  intro z hz
  have aaKk : u z.1 ∈ Disk := by
    rw [←aw6 ⟨z.1,hz.1⟩]
    exact (H.symm ⟨z.1,hz.1⟩).property
  have hbase : v (u z.1) = z.1 := by
    rw [←aw6 ⟨z.1,hz.1⟩,←atL,H.apply_symm_apply]
  have h := P.mJK (u z.1,z.2) ⟨aaKk,hz.2⟩
  rw [hPc] at h
  rw [hkeq]
  simpa only [j,Function.comp_apply,hbase] using h
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1200000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
private theorem aaI6
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {U B T N : Set X}
    (u : adW e U T) (b : adW e B N)
    (kS : U ∩ N ⊆ frontier U) :
    U ⊆ B ∨ U ∩ B = U ∩ N := by
  have hdis : Disjoint (interior U) (frontier B) := by
    rw [b.frontier_eq]
    exact disjoint_left.mpr (fun x hx hn =>
      (kS ⟨interior_subset hx,hn⟩).2 hx)
  rcases e1f
    b.isCompact.isClosed u.cDZ.isPreconnected hdis with hin | hout
  · left
    rw [← u.aJn]
    exact closure_minimal (hin.trans interior_subset) b.isCompact.isClosed
  · right
    have aaI7 : U ⊆ (interior B)ᶜ := by
      rw [← u.aJn]
      exact closure_minimal (fun x hx hb => hout hx (interior_subset hb))
        isOpen_interior.isClosed_compl
    apply Subset.antisymm
    · intro x hx
      refine ⟨hx.1,?_⟩
      rw [← b.frontier_eq]
      exact ⟨subset_closure hx.2,aaI7 hx.1⟩
    · exact inter_subset_inter_right U b.aoY
private theorem aaI8
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {U T S : Set X}
    (u : adW e U T) (B N C : Bool → Set X)
    (balls : ∀ i, adW e (B i) (N i))
    (spheres : ∀ i, oG e (N i))
    (hdis : Disjoint (N false) (N true))
    (kS : ∀ i, U ∩ N i = C i)
    (hcap : ∀ i, C i ⊆ frontier U) (mKl : ∀ i, (C i).Nonempty)
    (hcover : S ⊆ (N false ∪ N true) ∪ U) :
    (∃ i, S ⊆ B i) ∨
      (Disjoint (B false) (B true) ∧ ∀ i, U ∩ B i = C i) := by
  classical
  have aKY (i : Bool) : Disjoint (N i) (N (!i)) := by
    cases i
    · exact hdis
    · exact hdis.symm
  have hCU (i : Bool) : C i ⊆ U := (kS i).symm.subset.trans inter_subset_left
  have hCN (i : Bool) : C i ⊆ N i := (kS i).symm.subset.trans inter_subset_right
  have hcases (i : Bool) : U ⊆ B i ∨ U ∩ B i = C i := by
    simpa only [kS i] using aaI6 u (balls i)
      ((kS i).subset.trans (hcap i))
  by_cases lU : ∃ i, U ⊆ B i
  · obtain ⟨i,hi⟩ := lU
    have aaI9 : Disjoint (N (!i)) (frontier (B i)) := by
      rw [(balls i).frontier_eq]
      exact (aKY i).symm
    have abZ : N (!i) ⊆ B i := by
      rcases e1f
        (balls i).isCompact.isClosed (spheres (!i)).isConnected.isPreconnected aaI9 with h | h
      · exact h.trans interior_subset
      · obtain ⟨x,hx⟩ := mKl (!i)
        exact (h (hCN (!i) hx) (hi (hCU (!i) hx))).elim
    left
    refine ⟨i,hcover.trans (union_subset ?_ hi)⟩
    cases i
    · exact union_subset (balls false).aoY abZ
    · exact union_subset abZ (balls true).aoY
  · have nZ (i : Bool) : U ∩ B i = C i := (hcases i).resolve_left
      (fun hi => lU ⟨i,hi⟩)
    have iO6 (i : Bool) : N i ⊆ (B (!i))ᶜ := by
      have hav : Disjoint (N i) (frontier (B (!i))) := by
        rw [(balls (!i)).frontier_eq]
        exact aKY i
      rcases e1f
        (balls (!i)).isCompact.isClosed (spheres i).isConnected.isPreconnected hav with h | h
      · obtain ⟨x,hx⟩ := mKl i
        have bcD : x ∈ C (!i) := (nZ (!i)).subset
          ⟨hCU i hx,interior_subset (h (hCN i hx))⟩
        exact (disjoint_left.mp (aKY i) (hCN i hx) (hCN (!i) bcD)).elim
      · exact h
    have cDu : IsConnected (B false) := by
      rw [← (balls false).aJn]
      exact (balls false).cDZ.closure
    have hav : Disjoint (B false) (frontier (B true)) := by
      rw [(balls true).frontier_eq]
      exact disjoint_left.mpr (fun x hx hn => iO6 true hn hx)
    have hout : B false ⊆ (B true)ᶜ := by
      rcases e1f
        (balls true).isCompact.isClosed cDu.isPreconnected hav with h | h
      · obtain ⟨x,hx⟩ := mKl false
        exact (iO6 false (hCN false hx)
          (interior_subset (h ((balls false).aoY (hCN false hx))))).elim
      · exact h
    exact Or.inr ⟨disjoint_left.mpr (fun x hx hy => hout hx hy),nZ⟩
theorem oG.qRS
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R B N S : Set X}
    (he : j3 e R) (hR : Qe R)
    (b : adW e B N) (hBR : B ⊆ interior R)
    (s : oG e S) (hSB : S ⊆ B) :
    ∃ A, A ⊆ R ∧ Nonempty (adW e A S) := by
  obtain ⟨Q,hBQ,hQR,hQt,hQ⟩ := b.kcC hR he hBR
    isOpen_univ (subset_univ _)
  obtain ⟨A,hAQ,hA⟩ := s.aaCS Q
    (fun x _ => he.cover x) hQ (hSB.trans hBQ) hQt
  exact ⟨A,hAQ.trans ((hQR.trans inter_subset_right).trans interior_subset),hA⟩
theorem uY.qRY
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R W S : Set X} {j : V2 → X}
    (P : uY e W j) (he : j3 e R) (hR : Qe R)
    (s : oG e S) (hSR : S ⊆ interior R)
    (hUR : P.wR ⊆ interior R) (ret : Bool → Set X)
    (bDT : ∀ i, ret i ⊆ S)
    (coN : ∀ i, ret i ∩ P.wR = P.aw0 i)
    (cLw : ∀ i, (ret i \ P.adB i).Nonempty)
    (hcover : (ret false ∪ ret true) ∪ P.map '' (Rim ×ˢ J) = S)
    (spheres : ∀ i, oG e (ret i ∪ P.adB i))
    (hdis : Disjoint (ret false ∪ P.adB false) (ret true ∪ P.adB true))
    (aAc : ∀ i, ∃ B, B ⊆ R ∧ Nonempty (adW e B (ret i ∪ P.adB i))) :
    ∃ B, B ⊆ R ∧ Nonempty (adW e B S) := by
  classical
  choose B hBR hb using fun i => aAc i
  let balls (i : Bool) : adW e (B i) (ret i ∪ P.adB i) := Classical.choice (hb i)
  let U := P.wR
  let rE := P.map '' (Rim ×ˢ J)
  let N := fun i => ret i ∪ P.adB i
  have cv1 (i : Bool) : P.adB i ⊆ U := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have eBO : rE ⊆ U := image_mono (prod_mono sphere_subset_closedBall subset_rfl)
  have cW : frontier U = rE ∪ (P.adB false ∪ P.adB true) := by
    rw [P.kbV,P.aZb]
  have cQ4 (i : Bool) : P.adB i ⊆ frontier U := by
    rw [cW]
    cases i
    · exact subset_union_of_subset_right subset_union_left _
    · exact subset_union_of_subset_right subset_union_right _
  obtain ⟨u0⟩ := P.gQL
  have hu0 : (rE ∪ P.agy) = frontier U := by
    rw [cW,P.aZb]
  let u : adW e U (frontier U) := hu0 ▸ u0
  have kS (i : Bool) : U ∩ N i = P.adB i := by
    apply Subset.antisymm
    · rintro x ⟨hxU,hxr | hxc⟩
      · exact P.cwi i ((coN i).subset ⟨hxr,hxU⟩)
      · exact hxc
    · intro x hx
      exact ⟨cv1 i hx,Or.inr hx⟩
  have asK : S ⊆ (N false ∪ N true) ∪ U := by
    rw [← hcover]
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inr (eBO hx)
  rcases aaI8 u B N P.adB balls spheres hdis kS
    cQ4 (fun i => (P.bYy i).nonempty) asK with lU | ⟨avM,nZ⟩
  · obtain ⟨i,hSi⟩ := lU
    have hNR : N i ⊆ interior R := union_subset ((bDT i).trans hSR) ((cv1 i).trans hUR)
    exact s.qRS he hR (balls i)
      ((balls i).subset_interior (hBR i) hNR) hSi
  · have gQK (i : Bool) : P.aw0 i ⊆ ret i :=
      (coN i).symm.subset.trans inter_subset_left
    have qT3 (i : Bool) : P.adB i ∩ rE = P.aw0 i := by
      apply Subset.antisymm
      · intro x hx
        exact (P.f5I i).subset
          ⟨hx.1,(P.f5J.symm.subset hx.2).2⟩
      · intro x hx
        have hh := (P.f5I i).symm.subset hx
        exact ⟨hh.1,P.f5J.subset ⟨cv1 i hh.1,hh.2⟩⟩
    have hd : c8 P2 Disk Rim :=
      (arl (ι := Fin 2)).blH
        (ContinuousLinearEquiv.ofFinrankEq (by simp) : V2 ≃L[ℝ] P2)
    have hci (i : Bool) : InjOn (P.b7B i) Disk := by
      intro x hx y hy hxy
      exact congrArg Subtype.val ((P.kb5 i).injective
        (show (fun z : Disk => P.b7B i z) ⟨x,hx⟩ =
          (fun z : Disk => P.b7B i z) ⟨y,hy⟩ from hxy))
    have iO6 (i : Bool) : (N i \ P.adB i).Nonempty := by
      obtain ⟨x,hxr,hxc⟩ := cLw i
      exact ⟨x,Or.inl hxr,hxc⟩
    have dHR : (frontier U \ P.adB false).Nonempty := by
      obtain ⟨x,hx⟩ := (P.bYy true).nonempty
      exact ⟨x,cQ4 true hx,fun h => disjoint_left.mp (P.dXq false) h hx⟩
    have b5c := (balls false).kej he hR u
      (hBR false) (hUR.trans interior_subset) hd (P.b7B false)
      (P.f5N false) (hci false)
      (by rw [P.cDX]; exact subset_union_right)
      (by rw [P.cDX]; exact cQ4 false)
      (by simpa only [P.cDX] using iO6 false)
      (by simpa only [P.cDX] using dHR)
      (by rw [P.cDX,inter_comm]; exact nZ false)
    rw [P.cDX,P.iMh] at b5c
    have kbW :
        (N false \ (P.adB false \ P.aw0 false)) ∪
          (frontier U \ (P.adB false \ P.aw0 false)) =
        (ret false ∪ rE) ∪ P.adB true := by
      rw [cW]
      ext x
      have hr : x ∈ P.aw0 false → x ∈ ret false := fun h => gQK false h
      have hb : x ∈ rE → x ∈ P.adB false → x ∈ P.aw0 false :=
        fun hb hc => (qT3 false).subset ⟨hc,hb⟩
      have ht : x ∈ ret false → x ∈ P.adB false → x ∈ P.aw0 false :=
        fun hr hc => (coN false).subset ⟨hr,cv1 false hc⟩
      have hd' : ¬ (x ∈ P.adB false ∧ x ∈ P.adB true) :=
        fun h => disjoint_left.mp (P.dXq false) h.1 h.2
      change (((x ∈ ret false ∨ x ∈ P.adB false) ∧
          ¬(x ∈ P.adB false ∧ x ∉ P.aw0 false)) ∨
        ((x ∈ rE ∨ x ∈ P.adB false ∨ x ∈ P.adB true) ∧
          ¬(x ∈ P.adB false ∧ x ∉ P.aw0 false))) ↔
        ((x ∈ ret false ∨ x ∈ rE) ∨ x ∈ P.adB true)
      tauto
    rw [kbW] at b5c
    obtain ⟨first⟩ := b5c
    have jMT : B false ∪ U ⊆ R := union_subset (hBR false) (hUR.trans interior_subset)
    have aaJa : (((ret false ∪ rE) ∪ P.adB true) \ P.adB true).Nonempty := by
      obtain ⟨x,hxr,_⟩ := cLw false
      exact ⟨x,Or.inl (Or.inl hxr),fun h => disjoint_left.mp hdis (Or.inl hxr) (Or.inr h)⟩
    have grF := first.kej he hR (balls true)
      jMT (hBR true) hd (P.b7B true) (P.f5N true) (hci true)
      (by rw [P.cDX]; exact subset_union_right)
      (by rw [P.cDX]; exact subset_union_right)
      (by simpa only [P.cDX] using aaJa)
      (by simpa only [P.cDX] using iO6 true)
      (by
        rw [P.cDX]
        apply Subset.antisymm
        · rintro x ⟨hx | hx,hy⟩
          · exact (disjoint_left.mp avM hx hy).elim
          · exact (nZ true).subset ⟨hx,hy⟩
        · intro x hx
          have h := (nZ true).symm.subset hx
          exact ⟨Or.inr h.1,h.2⟩)
    rw [P.cDX,P.iMh] at grF
    have mDs :
        (((ret false ∪ rE) ∪ P.adB true) \ (P.adB true \ P.aw0 true)) ∪
          (N true \ (P.adB true \ P.aw0 true)) = S := by
      rw [← hcover]
      ext x
      have hr : x ∈ P.aw0 true → x ∈ ret true := fun h => gQK true h
      have hb : x ∈ rE → x ∈ P.adB true → x ∈ P.aw0 true :=
        fun hb hc => (qT3 true).subset ⟨hc,hb⟩
      have ht : x ∈ ret true → x ∈ P.adB true → x ∈ P.aw0 true :=
        fun hr hc => (coN true).subset ⟨hr,cv1 true hc⟩
      have hd' : ¬ (x ∈ ret false ∧ x ∈ P.adB true) :=
        fun h => disjoint_left.mp hdis (Or.inl h.1) (Or.inr h.2)
      change ((((x ∈ ret false ∨ x ∈ rE) ∨ x ∈ P.adB true) ∧
          ¬(x ∈ P.adB true ∧ x ∉ P.aw0 true)) ∨
        ((x ∈ ret true ∨ x ∈ P.adB true) ∧
          ¬(x ∈ P.adB true ∧ x ∉ P.aw0 true))) ↔
        ((x ∈ ret false ∨ x ∈ ret true) ∨ x ∈ rE)
      tauto
    rw [mDs] at grF
    exact ⟨(B false ∪ U) ∪ B true,union_subset jMT (hBR true),grF⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
theorem qRT
    {κ : Type*} [Fintype κ] (hk : Fintype.card κ = 2)
    {r : ℝ} (hr : 0 < r)
    (v : C(sphere (0 : Fin 2 → ℝ) 1,κ → ℝ))
    (hi : Function.Injective v) (hn : ∀ y, ‖v y‖ = r) :
    range v = sphere (0 : κ → ℝ) r := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] (κ → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hk])
  let H := PoincareMT.Proofs.M02.Topology.b8J e
  let w : C(sphere (0 : Fin 2 → ℝ) 1,sphere (0 : κ → ℝ) 1) :=
    ⟨fun y => ⟨r⁻¹ • v y,by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,hn]
      exact inv_mul_cancel₀ hr.ne'⟩,
      by fun_prop⟩
  have hwi : Function.Injective w := by
    intro x y h
    apply hi
    exact (smul_right_injective (κ → ℝ) (inv_ne_zero hr.ne')) (congrArg Subtype.val h)
  let C := afP.av8
  let f := C.symm ∘ H.symm ∘ w ∘ C
  have hfc : Continuous f := C.symm.continuous.comp
    (H.symm.continuous.comp (w.continuous.comp C.continuous))
  have hfi : Function.Injective f := C.symm.injective.comp
    (H.symm.injective.comp (hwi.comp C.injective))
  let : Fact (0 < 4 * (2 : ℝ)) := ⟨by norm_num⟩
  have hfs := AddCircle.qRU hfc hfi
  apply Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (hn y)
  · intro z hz
    let z' : sphere (0 : κ → ℝ) 1 := ⟨r⁻¹ • z,by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp hz]
      exact inv_mul_cancel₀ hr.ne'⟩
    obtain ⟨y,hy⟩ := hfs (C.symm (H.symm z'))
    have hw : w (C y) = z' := H.symm.injective (C.symm.injective hy)
    refine ⟨C y,?_⟩
    exact (smul_right_injective (κ → ℝ) (inv_ne_zero hr.ne')) (congrArg Subtype.val hw)
theorem aaDp
    {κ Y : Type*} [Fintype κ] [Qa Y]
    {r : ℝ} (hr : 0 < r) (v : C(Y,κ → ℝ))
    (hv : range v = sphere (0 : κ → ℝ) r) :
    range (fun z : Y × Set.Icc (0 : ℝ) 1 => (1 - (z.2 : ℝ) / 2) • v z.1) =
      {x : κ → ℝ | r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ r} := by
  have hn (y : Y) : ‖v y‖ = r := mem_sphere_zero_iff_norm.mp (hv ▸ mem_range_self y)
  apply Subset.antisymm
  · rintro _ ⟨⟨y,t⟩,rfl⟩
    change r / 2 ≤ ‖(1 - (t : ℝ) / 2) • v y‖ ∧ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [t.property.2]),hn]
    constructor <;> nlinarith [t.property.1,t.property.2]
  · intro x hx
    have hnpos : 0 < ‖x‖ := lt_of_lt_of_le (by linarith : 0 < r / 2) hx.1
    have aLw : (r / ‖x‖) • x ∈ sphere (0 : κ → ℝ) r := by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hnpos)]
      exact div_mul_cancel₀ r hnpos.ne'
    obtain ⟨y,hy⟩ := hv.symm ▸ aLw
    let t : Set.Icc (0 : ℝ) 1 := ⟨2 - 2 * ‖x‖ / r,by
      constructor
      · have hh : 2 * ‖x‖ / r ≤ 2 := (div_le_iff₀ hr).mpr (by nlinarith [hx.2])
        linarith
      · have hh : 1 ≤ 2 * ‖x‖ / r := (le_div_iff₀ hr).mpr (by nlinarith [hx.1])
        linarith⟩
    refine ⟨(y,t),?_⟩
    change (1 - (2 - 2 * ‖x‖ / r) / 2) • v y = x
    rw [hy,smul_smul]
    have heq : (1 - (2 - 2 * ‖x‖ / r) / 2) * (r / ‖x‖) = 1 := by
      field_simp
      ring
    rw [heq,one_smul]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
local notation "J" => Icc (-1 : ℝ) 1
theorem qRZ
    {X Y Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    {A T F : Set X} (hA : IsClosed A) (W : (Y × J) ≃ₜ T)
    (hcover : A ∪ T = F)
    (rP : ∀ z, (W z : X) ∈ A ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1)
    (p : C(X,Z)) (a : Bool → Z) (hai : Function.Injective a)
    (hpa : ∀ x ∈ A, p x = a false ∨ p x = a true)
    (agN : ∀ side y,
      p (W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩)) = a side) :
    let B := fun side : Bool => (fun z => (W z : X)) ''
      {z : Y × J | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0}
    let End := fun side : Bool => (A ∩ p ⁻¹' {a side}) ∪ B side
    (∀ side, IsClosed (End side)) ∧ End false ∪ End true = F ∧
      End false ∩ End true = (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0} := by
  classical
  intro B End
  have bGO (side : Bool) : IsClosed (B side) := by
    apply IsCompact.isClosed
    apply IsCompact.image _ (continuous_subtype_val.comp W.continuous)
    apply IsClosed.isCompact
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have aaIQ (side : Bool) : IsClosed (End side) :=
    (hA.inter (isClosed_singleton.preimage p.continuous)).union (bGO side)
  have hBT (side : Bool) : B side ⊆ T := fun x hx => by
    obtain ⟨z,_,rfl⟩ := hx
    exact (W z).property
  have dfV : B false ∪ B true = T := by
    apply Subset.antisymm (union_subset (hBT false) (hBT true))
    intro x hx
    obtain ⟨z,hz⟩ := W.surjective ⟨x,hx⟩
    by_cases h : (z.2 : ℝ) ≤ 0
    · exact Or.inl ⟨z,h,congrArg Subtype.val hz⟩
    · exact Or.inr ⟨z,(lt_of_not_ge h).le,congrArg Subtype.val hz⟩
  have a1g : End false ∪ End true = F := by
    rw [←hcover]
    apply Subset.antisymm
    · rintro x ((hx|hx)|(hx|hx))
      · exact Or.inl hx.1
      · exact Or.inr (hBT false hx)
      · exact Or.inl hx.1
      · exact Or.inr (hBT true hx)
    · rintro x (hx|hx)
      · rcases hpa x hx with h|h
        · exact Or.inl (Or.inl ⟨hx,h⟩)
        · exact Or.inr (Or.inl ⟨hx,h⟩)
      · rcases dfV.symm.subset hx with h|h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  have hne : a false ≠ a true := fun h => Bool.false_ne_true (hai h)
  have mKh : Disjoint (A ∩ p ⁻¹' {a false}) (B true) := by
    apply disjoint_left.mpr
    rintro x ⟨hxA,hxp⟩ ⟨z,hz,rfl⟩
    rcases (rP z).mp hxA with hm|hp
    · change 0 ≤ (z.2 : ℝ) at hz
      linarith
    · have heq : z = (z.1,⟨1,by norm_num⟩) := Prod.ext rfl (Subtype.ext hp)
      have hh : p (W z) = a true := by rw [heq]; exact agN true z.1
      apply hne
      exact hxp.symm.trans hh
  have f6x : Disjoint (B false) (A ∩ p ⁻¹' {a true}) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ ⟨hxA,hxp⟩
    rcases (rP z).mp hxA with hm|hp
    · have heq : z = (z.1,⟨-1,by norm_num⟩) := Prod.ext rfl (Subtype.ext hm)
      have hh : p (W z) = a false := by rw [heq]; exact agN false z.1
      apply hne
      exact hh.symm.trans hxp
    · change (z.2 : ℝ) ≤ 0 at hz
      linarith
  refine ⟨aaIQ,a1g,?_⟩
  apply Subset.antisymm
  · rintro x ⟨hx|hx,hy|hy⟩
    · exact (hne (hx.2.symm.trans hy.2)).elim
    · exact (disjoint_left.mp mKh hx hy).elim
    · exact (disjoint_left.mp f6x hx hy).elim
    · obtain ⟨z,hz,hzx⟩ := hx
      obtain ⟨w,hw,hwx⟩ := hy
      have hzw := W.injective (Subtype.ext (hzx.trans hwx.symm))
      change (z.2 : ℝ) ≤ 0 at hz
      change 0 ≤ (w.2 : ℝ) at hw
      refine ⟨z,?_,hzx⟩
      change (z.2 : ℝ) = 0
      rw [←hzw] at hw
      linarith
  · rintro x ⟨z,hz,rfl⟩
    exact ⟨Or.inr ⟨z,show (z.2 : ℝ) ≤ 0 by rw [hz],rfl⟩,
      Or.inr ⟨z,show 0 ≤ (z.2 : ℝ) by rw [hz],rfl⟩⟩
theorem mJg
    {X : Type*} [Qa X] {A B C : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (agh : A ∩ B = C)
    {U q : Set (ℝ × ℝ)} (hU : c8 ℝ U q)
    {f : (ℝ × ℝ) → X} (hf : Qn f U)
    (hcover : MapsTo f U (A ∪ B)) (hfree : Disjoint (f '' (U \ q)) C) :
    f '' U ⊆ A ∨ f '' U ⊆ B := by
  have hconn := hU.bnp.isPreconnected.image f (hf.mono sdiff_subset)
  have hsub : f '' (U \ q) ⊆ A ∪ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact hcover hx.1
  have extend {T : Set X} (hT : IsClosed T) (hFT : f '' (U \ q) ⊆ T) : f '' U ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    have an3 : x ∈ closure (U \ q) := hU.closure_sdiff.symm ▸ hx
    have hh := ((hf x hx).mono sdiff_subset).mem_closure an3
      (fun y hy => hFT (mem_image_of_mem f hy))
    exact hT.closure_eq ▸ hh
  rcases dO.bUP hconn hA hB hsub agh hfree with h|h
  · exact Or.inl (extend hA h)
  · exact Or.inr (extend hB h)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem aiV.qSv
    {ι κ α Y : Type*} [Fintype ι] [Fintype κ]
    [TopologicalSpace Y] [ConnectedSpace Y] [Nonempty Y]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (W : (Y × J) ≃ₜ ↥(E ∩ D))
      (_hends : ∀ z, (W z : X) ∈ frontier R ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1),
      ∃ a : Bool → sphere (0 : ι → ℝ) 1, Function.Bijective a ∧
        ∀ side y, (W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩) : X).1 = a side := by
  classical
  intro X R E W rP
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hu
  let : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let S := sphere (0 : ι → ℝ) 1
  have hSf : S.Finite := by
    apply ((Set.finite_singleton (fun _ : ι => (-1 : ℝ))).insert (fun _ : ι => (1 : ℝ))).subset
    intro x hx
    have hc : x = (fun _ => x default) := funext (fun i => congrArg x (Subsingleton.elim i default))
    have hn : |x default| = 1 := by
      have hh := mem_sphere_zero_iff_norm.mp hx
      rwa [hc,pi_norm_const,Real.norm_eq_abs] at hh
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with hn | hn
    · exact Or.inl (hc.trans (by rw [hn]))
    · exact Or.inr (hc.trans (by rw [hn]))
  let : Finite S := hSf.to_subtype
  let : DiscreteTopology S := inferInstance
  let t (side : Bool) : J := ⟨if side then 1 else -1,by cases side <;> norm_num⟩
  have cW (side : Bool) (y : Y) : (W (y,t side) : X) ∈ frontier R := by
    apply (rP _).mpr
    cases side <;> simp [t]
  have fO (side : Bool) (y : Y) : (W (y,t side) : X).1 ∈ S := by
    have hh := cW side y
    change (W (y,t side) : X) ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
      (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))) at hh
    rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero] at hh
    exact hh.1
  let first (side : Bool) : C(Y,S) := ⟨fun y => ⟨(W (y,t side) : X).1,fO side y⟩,
    (continuous_fst.comp (continuous_subtype_val.comp
      (W.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk _⟩
  let a (side : Bool) : S := first side (Classical.choice ‹Nonempty Y›)
  have ha (side : Bool) (y : Y) : first side y = a side :=
    (isPreconnected_range (first side).continuous).subsingleton (mem_range_self y)
      (mem_range_self (Classical.choice ‹Nonempty Y›))
  have hmark : D ∩ frontier R = aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have kS := b.iOz he hdim hi
  have hsur : Function.Surjective a := by
    intro v
    let z : κ → ℝ := fun _ => 3/2
    have hz : z ∈ sphere (0 : κ → ℝ) (3/2) := by simp [z,pi_norm_const]
    let x : X := (v,(QuotientAddGroup.mk z : (κ → ℝ) ⧸ L.toAddSubgroup))
    have lW : x ∈ awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3/2)) :=
      ⟨(v,z),⟨v.property,hz⟩,rfl⟩
    have dtz := image_mono (prod_mono subset_rfl sphere_subset_closedBall) lW
    have hxD := (hmark.symm.subset dtz).1
    have hxf := (hmark.symm.subset dtz).2
    have ag8 := ((b.ball.ftK b.a0c).symm.subset
      ⟨hxD,hxf⟩).1
    have hxT : x ∈ E ∩ D := kS.symm.subset ⟨ag8,fun h => h.2 lW⟩
    obtain ⟨w,hw⟩ := W.surjective ⟨x,hxT⟩
    have aaEW : (W w : X) ∈ frontier R := (congrArg Subtype.val hw).symm ▸ hxf
    rcases (rP w).mp aaEW with hwm | hwp
    · have hwt : w = (w.1,t false) := Prod.ext rfl (Subtype.ext hwm)
      refine ⟨false,?_⟩
      apply Subtype.ext
      have hh := congrArg Subtype.val (ha false w.1)
      change (W (w.1,t false) : X).1 = (a false : ι → ℝ) at hh
      exact hh.symm.trans (congrArg (fun u : ↥(E ∩ D) => (u : X).1) (hwt ▸ hw))
    · have hwt : w = (w.1,t true) := Prod.ext rfl (Subtype.ext hwp)
      refine ⟨true,?_⟩
      apply Subtype.ext
      have hh := congrArg Subtype.val (ha true w.1)
      change (W (w.1,t true) : X).1 = (a true : ι → ℝ) at hh
      exact hh.symm.trans (congrArg (fun u : ↥(E ∩ D) => (u : X).1) (hwt ▸ hw))
  have hne : a false ≠ a true := by
    intro h
    have heq (v : S) : v = a false := by
      obtain ⟨side,rfl⟩ := hsur v
      cases side
      · rfl
      · exact h.symm
    let qSw : S := ⟨fun _ => -1,by simp [S,pi_norm_const]⟩
    let qSx : S := ⟨fun _ => 1,by simp [S,pi_norm_const]⟩
    have hh := congrArg (fun v : S => (v : ι → ℝ) default)
      ((heq qSw).trans (heq qSx).symm)
    norm_num [qSw,qSx] at hh
  refine ⟨a,⟨?_,hsur⟩,fun side y => congrArg Subtype.val (ha side y)⟩
  intro side dmN h
  cases side <;> cases dmN <;> simp_all
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aaIb
    {X Y : Type*} [Qa X] [Qa Y]
    {T B : Set X} (W : (Y × J) ≃ₜ T) (H : (Y × I) ≃ₜ B) (side : Bool)
    (aae : ∀ z, ∃ w, w.1 = z.1 ∧
      (w.2 : ℝ) = (if side then 1 - (z.2 : ℝ) else (z.2 : ℝ) - 1) ∧
      (H z : X) = W w) :
    B = (fun z => (W z : X)) ''
      {z : Y × J | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0} := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z,hz⟩ := H.surjective ⟨x,hx⟩
    obtain ⟨w,_,hw,hval⟩ := aae z
    refine ⟨w,?_,hval.symm.trans (congrArg Subtype.val hz)⟩
    change (if side then 0 ≤ (w.2 : ℝ) else (w.2 : ℝ) ≤ 0)
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hw ⊢ <;>
      linarith [z.2.property.1,z.2.property.2]
  · rintro x ⟨w,hw,rfl⟩
    let t : I := ⟨if side then 1 - (w.2 : ℝ) else (w.2 : ℝ) + 1,by
      change (if side then 0 ≤ (w.2 : ℝ) else (w.2 : ℝ) ≤ 0) at hw
      cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hw ⊢ <;>
        constructor <;> linarith [w.2.property.1,w.2.property.2]⟩
    obtain ⟨v,hv1,hv2,hval⟩ := aae (w.1,t)
    have hvw : v = w := by
      apply Prod.ext hv1
      apply Subtype.ext
      cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,t] at hv2 <;>
        linarith
    rw [hvw] at hval
    change (W w : X) ∈ B
    rw [←hval]
    exact (H (w.1,t)).property
theorem aaIc
    {X Y : Type*} [Qa X] [Qa Y]
    {T B : Set X} (W : (Y × J) ≃ₜ T) (H : (Y × I) ≃ₜ B) (side : Bool)
    (aae : ∀ z, ∃ w, w.1 = z.1 ∧
      (w.2 : ℝ) = (if side then 1 - (z.2 : ℝ) else (z.2 : ℝ) - 1) ∧
      (H z : X) = W w) (y : Y) :
    (H (y,0) : X) = W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩) := by
  obtain ⟨w,hw1,hw2,hval⟩ := aae (y,0)
  have hw : w = (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩) := by
    apply Prod.ext hw1
    apply Subtype.ext
    cases side <;> simpa using hw2
  exact hval.trans (congrArg (fun z => (W z : X)) hw)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aasf
    {X E ι κ : Type*} [MetricSpace X] [Finite κ]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E}
    {R Q₀ U : Set X} (O₀ S : κ → Set X)
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qe Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : Qe R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (H : ∀ b, S b.1 ≃ₜ B b)
      (_sB : ∀ b, oG e (B b)) (O : κ → Set X)
      (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i)),
      Q₀ ⊆ Q ∧ ank e f Q ∧
      Q = R \ ⋃ i, O i ∧ Qe Q ∧ j3 e Q ∧
      (∀ i, IsOpen (O i) ∧ Qe (closure (O i)) ∧
        IsConnected (closure (O i)) ∧ closure (O i) ⊆ U ∩ interior R) ∧
      Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) ∧
      (∀ i, closure (O i) ∩ Q = B (i,false) ∪ B (i,true)) ∧
      Pairwise (fun b d => Disjoint (B b) (B d)) ∧
      (∀ b, B b ⊆ closure (O b.1)) ∧
      frontier Q = frontier R ∪ ⋃ b, B b ∧
      (∀ i x, (W i (x,0) : X) = H (i,false) x ∧
        (W i (x,1) : X) = H (i,true) x) ∧
      (∀ i x, (W i (x,⟨(1/2 : ℝ),by norm_num⟩) : X) = x) ∧
      (∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ i, S i ⊆ closure (O i)) ∧
      (∀ x ∈ Q, connectedComponentIn Q x = connectedComponentIn (R \ ⋃ i, S i) x ∩ Q) ∧
      ∀ x ∈ R \ ⋃ i, S i, (connectedComponentIn (R \ ⋃ i, S i) x ∩ Q).Nonempty := by
  have dXG (i : κ) : S i ⊆ O₀ i := by
    intro x hx
    let z := (W₀ i).symm ⟨x,aQz i hx⟩
    have hz : (W₀ i z : X) = x := congrArg Subtype.val ((W₀ i).apply_symm_apply _)
    have ht := (aKi i z).mp (hz.symm ▸ hx)
    exact hz ▸ (aEU i z).mpr (by rw [ht]; norm_num)
  let V := U ∩ ⋃ i, O₀ i
  have hV : IsOpen V := hU.inter (isOpen_iUnion hO₀)
  have hSV (i : κ) : S i ⊆ V := fun x hx => ⟨hSU i hx,mem_iUnion.mpr ⟨i,dXG i hx⟩⟩
  obtain ⟨Q,B,H,sB,O,W,r,aoW,hQ,akn,hO,hCC,hinc,hBB,cW,hW,hcenter,
      hopen,hS,hSC,_,hrQ,_,cQy,hcomp,_⟩ :=
    qLK S sS hdis hR he hSR hV hSV
  have ake : Q₀ ⊆ Q := by
    intro x hx
    have hx' := a7a.subset hx
    apply aoW.symm.subset
    refine ⟨hx'.1,?_⟩
    intro xQ
    obtain ⟨i,hi⟩ := mem_iUnion.mp xQ
    exact hx'.2 ((hO i).2.2.2 (subset_closure hi)).1.2
  have hBsub (b : κ × Bool) : B b ⊆ closure (O b.1) := by
    intro x hx
    have hh : x ∈ B (b.1,false) ∪ B (b.1,true) := by
      rcases b with ⟨i,b⟩
      cases b
      · exact Or.inl hx
      · exact Or.inr hx
    exact ((hinc b.1).symm.subset hh).1
  let Qs : Bool → Set X := fun b => if b then Q else Q₀
  let Os : Bool → κ → Set X := fun b => if b then O else O₀
  let Bs : Bool → κ × Bool → Set X := fun b => if b then B else B₀
  let Ws : ∀ b i, (S i × unitInterval) ≃ₜ closure (Os b i) := fun b => by
    cases b
    · exact W₀
    · exact W
  have hnew : ank e f Q := by
    apply ank.mC9
      R hR.isClosed Qs Os S Ws
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      (by
        intro b i
        cases b
        · exact aYm i
        · exact (hO i).2.2.2.trans inter_subset_right)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      Bs (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption)
      (by intro b; cases b <;> assumption) ake L g hg hgi hreal hno
  refine ⟨Q,B,H,sB,O,W,ake,hnew,aoW,hQ,akn,?_,hCC,hinc,hBB,hBsub,cW,
    hW,hcenter,hopen,hS,hSC,hcomp,?_⟩
  · intro i
    exact ⟨(hO i).1,(hO i).2.1,(hO i).2.2.1,
      fun x hx => ⟨((hO i).2.2.2 hx).1.1,((hO i).2.2.2 hx).2⟩⟩
  · intro x hx
    exact ⟨r x,cQy x hx,hrQ hx⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem mEw
    {X V : Type*} [Qa X] [Qa V]
    {A : Set V} {D : Set X} {c : V × ℝ → X} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : Qn c (A ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (A ×ˢ Icc (-1 : ℝ) 1))
    (hopen : IsOpen (c '' (A ×ˢ Ioo (-ε) ε)))
    (hcenter : c '' (A ×ˢ ({0} : Set ℝ)) = frontier D)
    (hne : (frontier D).Nonempty) (l7 : closure (interior D) = D) :
    ∃ b : Bool, (c '' (A ×ˢ ({if b then ε else -ε} : Set ℝ)) ∩ interior D).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  have hyD : y ∈ closure (interior D) := by
    rw [l7]
    have hclosed : IsClosed D := l7 ▸ isClosed_closure
    exact hclosed.frontier_subset hy
  have hyO : y ∈ c '' (A ×ˢ Ioo (-ε) ε) := by
    rw [←hcenter] at hy
    obtain ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩ := hy
    have ht0 : t = 0 := ht
    subst t
    exact ⟨(z,0),⟨hz,by constructor <;> linarith⟩,rfl⟩
  obtain ⟨w, hwO, hwD⟩ := mem_closure_iff.mp hyD _ hopen hyO
  obtain ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩ := hwO
  have ht0 : t ≠ 0 := by
    intro ht0
    have cW : c (z,t) ∈ frontier D := by
      rw [←hcenter]
      exact ⟨(z,t),⟨hz,ht0⟩,rfl⟩
    exact cW.2 hwD
  have hcont : Qn (fun u : ℝ => c (z,u)) (Icc (-1 : ℝ) 1) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu => ⟨hz,hu⟩)
  have kO (I : Set ℝ) (hI : I ⊆ Icc (-1 : ℝ) 1) (hI0 : 0 ∉ I) :
      Disjoint ((fun u : ℝ => c (z,u)) '' I) (frontier D) := by
    apply disjoint_left.mpr
    intro w hw cW
    obtain ⟨u,hu,cyu⟩ := hw
    rw [←cyu,←hcenter] at cW
    obtain ⟨⟨z',v⟩,⟨hz',hv⟩,heq⟩ := cW
    have hv0 : v = 0 := hv
    have hpair : (z',v) = (z,u) := hci
      (show (z',v) ∈ A ×ˢ Icc (-1 : ℝ) 1 from ⟨hz',by subst v; norm_num⟩)
      (show (z,u) ∈ A ×ˢ Icc (-1 : ℝ) 1 from ⟨hz,hI hu⟩) heq
    have hu0 : u = 0 := (congrArg Prod.snd hpair).symm.trans hv0
    exact hI0 (hu0 ▸ hu)
  rcases lt_or_gt_of_ne ht0 with aOw | htpos
  · have hI : Ico (-ε) 0 ⊆ Icc (-1 : ℝ) 1 := by
      intro u hu
      constructor <;> linarith [hu.1,hu.2]
    have kH : (fun u : ℝ => c (z,u)) '' Ico (-ε) 0 ⊆ interior D :=
      ((isConnected_Ico (by linarith : -ε < 0)).image _ (hcont.mono hI)).isPreconnected.eBI
        (kO _ hI (by simp))
          ⟨c (z,t),⟨t,⟨ht.1.le,aOw⟩,rfl⟩,hwD⟩
    refine ⟨false,c (z,-ε),⟨(z,-ε),⟨hz,by simp⟩,rfl⟩,?_⟩
    exact kH ⟨-ε,⟨le_rfl,by linarith⟩,rfl⟩
  · have hI : Ioc 0 ε ⊆ Icc (-1 : ℝ) 1 := by
      intro u hu
      constructor <;> linarith [hu.1,hu.2]
    have kH : (fun u : ℝ => c (z,u)) '' Ioc 0 ε ⊆ interior D :=
      ((isConnected_Ioc hε).image _ (hcont.mono hI)).isPreconnected.eBI
        (kO _ hI (by simp))
          ⟨c (z,t),⟨t,⟨htpos,ht.2.le⟩,rfl⟩,hwD⟩
    refine ⟨true,c (z,ε),⟨(z,ε),⟨hz,by simp⟩,rfl⟩,?_⟩
    exact kH ⟨ε,⟨hε,le_rfl⟩,rfl⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aauE
    {X E ι ν μ : Type*} [Qa X] [T2Space X] [Finite ν] [Finite μ]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {f : X → E} {R Q Q' T Z : Set X}
    (hno : ank e f Q)
    (hQ : Qe Q) (hPL : j3 e Q)
    (hQ' : Qe Q') (c4s : j3 e Q')
    (hZ : IsClosed Z)
    (B : ν → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (hZB : Disjoint Z (⋃ i, B i)) (cW : frontier Q = Z ∪ ⋃ i, B i)
    (B' : μ → Set X) (sB' : ∀ i, oG e (B' i))
    (hZB' : Disjoint Z (⋃ i, B' i)) (arA : frontier Q' = Z ∪ ⋃ i, B' i)
    (F : X ≃ₜ X)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hfix : EqOn F id Tᶜ) (hTR : T ⊆ R) (iiM : EqOn F id Z)
    (hQR : Q ⊆ R) (hQ'R : Q' ⊆ R)
    (hsub : F '' Q ⊆ Q')
    (nZ : ∀ x ∈ Q', ∃ y ∈ Q, F y ∈ connectedComponentIn Q' x)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ank e f Q' := by
  classical
  have c31 := hno.qPe F hPL.cover hf hF
    hQR hTR hfix L g hg hgi hreal
  have hZF : F '' Z = Z := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      simpa only [iiM hz,id_eq] using hz
    · intro z hz
      exact ⟨z,hz,iiM hz⟩
  let Bm : ν → Set X := fun i => F '' B i
  let sBm : ∀ i, oG e (Bm i) :=
    fun i => ((sB i).cDU F hPL.cover hF).some
  have aauI : Pairwise fun i j => Disjoint (Bm i) (Bm j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact disjoint_left.mp (avM hij) hx (F.injective hyx ▸ hy)
  have hZBm : Disjoint Z (⋃ i, Bm i) := by
    apply disjoint_left.mpr
    intro z hz hzm
    obtain ⟨i,y,hy,hyz⟩ := mem_iUnion.mp hzm
    have heq : y = z := F.injective (hyz.trans (iiM hz).symm)
    exact disjoint_left.mp hZB hz (mem_iUnion.mpr ⟨i,heq ▸ hy⟩)
  have aauK : frontier (F '' Q) = Z ∪ ⋃ i, Bm i := by
    rw [←F.image_frontier,cW,image_union,hZF,image_iUnion]
  intro x hx hm
  obtain ⟨y,hy,hyC⟩ := nZ x hx
  exact c31 (F y) (mem_image_of_mem F hy)
    (hm.mFm (hQ.image F.continuous)
      (hPL.gQJ F hF) hQ' c4s hsub hZ
      Bm sBm aauI hZBm aauK B' sB' hZB' arA
      L g hg hgi (fun z hz => hreal z (hQ'R hz)) hx (mem_image_of_mem F hy) hyC)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aati
    {X E A₀ A₁ ι : Type*} [Qa X] [T2Space X]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Qa A₀] [Qa A₁]
    {e : ι → Qb X V3} {f : X → E}
    (R S O₀ O₁ : Set X)
    (W₀ : (A₀ × unitInterval) ≃ₜ closure O₀)
    (W₁ : (A₁ × unitInterval) ≃ₜ closure O₁)
    (hQ₀ : Qe (R \ O₀)) (aVX : j3 e (R \ O₀))
    (hQ₁ : Qe (R \ O₁)) (aatj : j3 e (R \ O₁))
    (aYm : closure O₀ ⊆ interior R) (fsT : closure O₁ ⊆ interior R)
    (hO₀ : ∀ z, (W₀ z : X) ∈ O₀ ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hO₁ : ∀ z, (W₁ z : X) ∈ O₁ ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS₀ : ∀ z, (W₀ z : X) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (hS₁ : ∀ z, (W₁ z : X) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (aQz : S ⊆ closure O₀) (etv : S ⊆ closure O₁) (ake : O₁ ⊆ O₀)
    (B₀ B₁ : Bool → Set X)
    (sB₀ : ∀ i, oG e (B₀ i)) (sB₁ : ∀ i, oG e (B₁ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure O₀) (aatk : ∀ i, B₁ i ⊆ closure O₁)
    (aJg : frontier (R \ O₀) = frontier R ∪ ⋃ i, B₀ i)
    (ctT : frontier (R \ O₁) = frontier R ∪ ⋃ i, B₁ i)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (hno : ank e f (R \ O₀)) :
    ank e f (R \ O₁) := by
  have hdis (O : Set X) : Pairwise fun (_i _j : Unit) => Disjoint (closure O) (closure O) := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim _ _))
  obtain ⟨r,_,hrQ,_,cQy,_⟩ := f5B
    R (R \ O₀) (fun (_ : Unit) => O₀) (fun (_ : Unit) => S) (fun _ => W₀)
    (congrArg (fun T => R \ T) (iUnion_const (ι := Unit) O₀).symm)
    hQ₀.isClosed (fun _ => aYm.trans interior_subset) (hdis O₀)
    (fun _ => hO₀) (fun _ => hS₀) (fun _ => aQz)
  obtain ⟨_,_,_,_,_,hcomp,_⟩ := f5B
    R (R \ O₁) (fun (_ : Unit) => O₁) (fun (_ : Unit) => S) (fun _ => W₁)
    (congrArg (fun T => R \ T) (iUnion_const (ι := Unit) O₁).symm)
    hQ₁.isClosed (fun _ => fsT.trans interior_subset) (hdis O₁)
    (fun _ => hO₁) (fun _ => hS₁) (fun _ => etv)
  have hF₀ : Disjoint (frontier R) (⋃ i, B₀ i) := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact hx.2 (aYm (a7b i hi))
  have hF₁ : Disjoint (frontier R) (⋃ i, B₁ i) := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact hx.2 (fsT (aatk i hi))
  intro x hx hm
  have ezh : x ∈ R \ ⋃ (_ : Unit), S := by
    have hh := mem_connectedComponentIn hx
    rw [hcomp x hx] at hh
    exact connectedComponentIn_subset _ _ hh.1
  have hy := hrQ ezh
  have qOD : R \ O₀ ⊆ R \ O₁ := sdiff_subset_sdiff_right ake
  have e0F : r x ∈ connectedComponentIn (R \ O₁) x := by
    rw [hcomp x hx]
    exact ⟨cQy x ezh,qOD hy⟩
  exact hno (r x) hy (hm.mFm hQ₀ aVX hQ₁ aatj
    qOD isClosed_frontier B₀ sB₀ a3r hF₀ aJg B₁ sB₁ hF₁ ctT
    L g hg hgi (fun z hz => hreal z hz.1) hx hy e0F)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatz
    {E X ι κ : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Ql E] [Qa X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hgc : Qn g K.space) (hgi : InjOn g K.space)
    {Z : Set X} (hZ : IsClosed Z)
    (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    (hSZ : Disjoint (⋃ i, S i) Z) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 → apP e (S i) K g a)
    (Q : K.acf 3 → Qb X V3)
    (hQ : ∀ s i, (e i).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    {R Q₀ : Set X} (O : κ → Set X)
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (a7a : Q₀ = R \ ⋃ i, O i) (hQ₀ : Qe Q₀) (aVX : j3 e Q₀)
    (hO : ∀ i, IsOpen (O i)) (hCR : ∀ i, closure (O i) ⊆ interior R)
    (blM : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hopen : ∀ i z, (W₀ i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hcenter : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (hSC : ∀ i, S i ⊆ closure (O i))
    (B : κ × Bool → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (hBsub : ∀ i, B i ⊆ closure (O i.1))
    (cW : frontier Q₀ = frontier R ∪ ⋃ i, B i)
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (hno : ank e f Q₀)
    (aHb : (interior R)ᶜ ⊆ Z) :
    ∃ (F : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ Z ∪ g '' K.vertices ⊆ W ∧
      EqOn F id W ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (F '' S i)) ∧
      (Pairwise fun i j => Disjoint (F '' S i) (F '' S j)) ∧
      Disjoint (F '' (⋃ i, S i)) (Z ∪ g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (F '' S i) K g a) ∧
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).ncard ≤
        ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ (⋃ i, S i)).ncard ∧
      (∀ s : K.acf 3,
        b7G (Q s) (F '' (⋃ i, S i)) g s.1 (A s)) ∧
      ∃ (sB' : ∀ i, oG e (F '' B i))
        (W' : ∀ i, ((F '' S i) × unitInterval) ≃ₜ closure (F '' O i)),
        F '' R = R ∧ EqOn F id (frontier R) ∧
        F '' Q₀ = R \ ⋃ i, F '' O i ∧
        Qe (F '' Q₀) ∧ j3 e (F '' Q₀) ∧
        (∀ i, IsOpen (F '' O i)) ∧ (∀ i, closure (F '' O i) ⊆ interior R) ∧
        Pairwise (fun i j => Disjoint (closure (F '' O i)) (closure (F '' O j))) ∧
        (∀ i z, (W' i z : X) = F (W₀ i ((F.image (S i)).symm z.1,z.2))) ∧
        (∀ i z, (W' i z : X) ∈ F '' O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ i z, (W' i z : X) ∈ F '' S i ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ i, F '' S i ⊆ closure (F '' O i)) ∧
        Pairwise (fun i j => Disjoint (F '' B i) (F '' B j)) ∧
        (∀ i, F '' B i ⊆ closure (F '' O i.1)) ∧
        frontier (F '' Q₀) = frontier R ∪ ⋃ i, F '' B i ∧
        ank e f (F '' Q₀) := by
  obtain ⟨F,W,hW,hZW,hfix,hF,auc,sF,f6j,kO,u6,aEF,hbound,hpos⟩ :=
    aatA
      S sS hdis hcover he K N hK hNK g hgc hgi hZ hmark hSZ hSV
      alO k9 Q hQ A hmap hA
  have coT : EqOn F id (interior R)ᶜ :=
    hfix.mono (aHb.trans (subset_union_left.trans hZW))
  obtain ⟨_,sB',W',hFR,bDQ,aoW,hQc,hQpl,hO',hCR',aKY,dnq,amu,bkS,
      hSCl,iNb,iNc,arA,dgi⟩ :=
    hno.qOJ S O sS W₀ a7a hQ₀ aVX hO hCR blM
      hopen hcenter hSC B sB avM hBsub cW F coT hF K g hf hg hgi hreal
  exact ⟨F,W,hW,hZW,hfix,hF,auc,sF,f6j,kO,u6,aEF,hbound,hpos,
    sB',W',hFR,bDQ,aoW,hQc,hQpl,hO',hCR',aKY,dnq,amu,bkS,
    hSCl,iNb,iNc,arA,dgi⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem kgt
    {E : Type*} [Qd E] [Qh ℝ E] [Ql E]
    (K : SimplicialComplex ℝ E) {s u : Finset E} (hs : s ∈ K.faces) (hu : u ∈ K.faces)
    (hcard : s.card = u.card) (hne : s ≠ u) {x : E}
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hxu : x ∈ convexHull ℝ (u : Set E)) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  have kZ : s ∩ u ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left,fun he => hne (Finset.eq_of_subset_of_card_le
      (he ▸ Finset.inter_subset_right) hcard.ge)⟩
  apply (K.indep hs).bGV kZ
  rw [Finset.coe_inter,←K.convexHull_inter_convexHull hs hu]
  exact ⟨hxs,hxu⟩
theorem gTf
    {E X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Ql E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (z w : Σ s : K.acf 3, (D s).aP7) {x : E}
    (hxz : x ∈ (D z.1).carrier z.2) (hxw : x ∈ (D w.1).carrier w.2) (hxS : g x ∉ S) :
    z = w ∨ ∃ b c, x ∈ (D z.1).ci1 z.2 b ∧ x ∈ (D w.1).ci1 w.2 c ∧
      (D z.1).side z.2 b = (D w.1).side w.2 c := by
  rcases z with ⟨s,k⟩
  rcases w with ⟨u,l⟩
  dsimp only at hxz hxw ⊢
  have hxs := (D s).fuk k hxz
  have hxu := (D u).fuk l hxw
  have aaVp : x ∉ ⋃ i, (D s).arc i := fun h =>
    hxS (((D s).cLS.subset (mem_image_of_mem g h)).1)
  have aaVq : x ∉ ⋃ i, (D u).arc i := fun h =>
    hxS (((D u).cLS.subset (mem_image_of_mem g h)).1)
  by_cases hsu : s = u
  · subst u
    left
    have he := ((D s).eCt k x ⟨hxz,aaVp⟩).2.symm.trans
      ((D s).eCt l x ⟨hxw,aaVq⟩).2
    have hkl := (D s).mMI he
    subst l
    rfl
  · right
    have hne : s.1 ≠ u.1 := fun h => hsu (Subtype.ext h)
    have hxFs := kgt K s.2.1 u.2.1
      (s.2.2.trans u.2.2.symm) hne hxs hxu
    have hxFu := kgt K u.2.1 s.2.1
      (u.2.2.trans s.2.2.symm) hne.symm hxu hxs
    obtain ⟨b,hb,_⟩ := (D s).kgj hgi s.2.1 k hxz hxFs hxS
    obtain ⟨c,hc,_⟩ := (D u).kgj hgi u.2.1 l hxw hxFu hxS
    exact ⟨b,c,hb,hc,((D s).iPZ (D u) hgi
      s.2.1 u.2.1 k b l c ⟨x,hb,hc⟩).2.1⟩
theorem qYE
    {E X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Ql E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    {B : Set E} (hB : IsClosed B)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional)
    {x : E} (hxB : x ∈ B) (hxF : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    (hxS : g x ∉ S) :
    ∃ z : avy D B, x ∈ (D z.1.1).carrier z.1.2 := by
  obtain ⟨v,hv,hxv⟩ := ((K.indep ht).bYE
    (K.nonempty_of_mem_faces ht) x).mp hxF
  have hs3 : (t.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv,ht4]
  have hs : t.erase v ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by omega))
  let f : ax2 K t := ⟨⟨t.erase v,hs,hs3⟩,Finset.erase_subset _ _⟩
  have aGG : x ∈ convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i :=
    ⟨hxv,fun bIB => hxS (((D f).cLS.subset (mem_image_of_mem g bIB)).1)⟩
  obtain ⟨k,hxk,_⟩ := ((D f).iPV ⟨x,aGG⟩).mp (l7 f ⟨x,aGG⟩ hxB)
  have hk := qXV hgi D hB hcomp f k hxk hxB
  exact ⟨⟨⟨f,k⟩,hk⟩,hxk.1⟩
theorem gTd
    {E X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Ql E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (t : Bool → Finset E) (ht : ∀ i, t i ∈ K.faces) (ht4 : ∀ i, (t i).card = 4)
    (hne : t false ≠ t true) (B : Bool → Set E) (hB : ∀ i, IsClosed (B i))
    (hsub : ∀ i, B i ⊆ convexHull ℝ (t i : Set E))
    (hcomp : ∀ i x, x ∈ B i \ g ⁻¹' S →
      connectedComponentIn (convexHull ℝ (t i : Set E) \ g ⁻¹' S) x = B i \ g ⁻¹' S)
    (l7 : ∀ i (f : ax2 K (t i))
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ j, (D f.1).arc j : Set E)),
      (x : E) ∈ B i → ConnectedComponents.mk x ∉ (D f.1).exceptional)
    {x : E} (hx : x ∈ B false ∩ B true) (hxS : g x ∉ S) :
    ∃ z : avy (fun f : ax2 K (t false) => D f.1) (B false),
    ∃ w : avy (fun f : ax2 K (t true) => D f.1) (B true),
      x ∈ (D z.1.1.1).carrier z.1.2 ∧ x ∈ (D w.1.1.1).carrier w.1.2 ∧
      ((⟨z.1.1.1,z.1.2⟩ : Σ s : K.acf 3, (D s).aP7) = ⟨w.1.1.1,w.1.2⟩ ∨
        ∃ b c, x ∈ (D z.1.1.1).ci1 z.1.2 b ∧ x ∈ (D w.1.1.1).ci1 w.1.2 c ∧
          (D z.1.1.1).side z.1.2 b = (D w.1.1.1).side w.1.2 c) := by
  have hx₀ := kgt K (ht false) (ht true)
    ((ht4 false).trans (ht4 true).symm) hne (hsub false hx.1) (hsub true hx.2)
  have hx₁ := kgt K (ht true) (ht false)
    ((ht4 true).trans (ht4 false).symm) hne.symm (hsub true hx.2) (hsub false hx.1)
  obtain ⟨z,hz⟩ := qYE K g hgi (ht false)
    (ht4 false) (fun f => D f.1) (hB false) (hcomp false) (l7 false) hx.1 hx₀ hxS
  obtain ⟨w,hw⟩ := qYE K g hgi (ht true)
    (ht4 true) (fun f => D f.1) (hB true) (hcomp true) (l7 true) hx.2 hx₁ hxS
  exact ⟨z,w,hz,hw,gTf K g hgi D
    ⟨z.1.1.1,z.1.2⟩ ⟨w.1.1.1,w.1.2⟩ hz hw hxS⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ.axw
theorem qXI
    {E X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Ql E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (k : D.aP7) (b : Bool) :
    ∃ N n : Set E, c8 (ℝ × ℝ) N n ∧ N ⊆ D.carrier k ∧
      D.arc (D.cap k b) ⊆ n ∧ N ∩ (⋃ i, D.arc i) = D.arc (D.cap k b) := by
  classical
  obtain ⟨G,hG,hW,hZ,_,_⟩ := D.rectangle k
  obtain ⟨f,hf,hfG⟩ := hG
  let a : ℝ := if b then 1/2 else 0
  let c : ℝ := if b then 1 else 1/2
  let P : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a c
  have hac : a < c := by cases b <;> norm_num [a,c]
  have hsub : P ⊆ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have h0 : 0 ≤ a := by cases b <;> norm_num [a]
    have h1 : c ≤ 1 := by cases b <;> norm_num [c]
    exact ⟨h0.trans hx.2.1,hx.2.2.trans h1⟩
  have hfi : InjOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
    intro x hx y hy he
    have heq : G ⟨x,hx⟩ = G ⟨y,hy⟩ := Subtype.ext
      ((hfG ⟨x,hx⟩).trans (he.trans (hfG ⟨y,hy⟩).symm))
    exact congrArg Subtype.val (G.injective heq)
  have hP := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
    (aa2 hac)
  have hN := hP.aqT hf hsub hfi
  refine ⟨f '' P,f '' (({0,1} ×ˢ Icc a c) ∪ (Icc 0 1 ×ˢ {a,c})),hN,?_,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    rw [←hfG ⟨y,hsub hy⟩]
    exact (G ⟨y,hsub hy⟩).property
  · intro x hx
    have hxM : x ∈ D.carrier k := (D.e1Q k).1 (Or.inl (by
      cases b
      · exact Or.inl hx
      · exact Or.inr hx))
    let y := G.symm ⟨x,hxM⟩
    have hyx : f (y : ℝ × ℝ) = x := (hfG y).symm.trans (congrArg Subtype.val (G.apply_symm_apply _))
    have bqO : (y : ℝ × ℝ).2 = if b then 1 else 0 := by
      cases b
      · apply (hW y).mp
        exact (congrArg Subtype.val (G.apply_symm_apply _)).symm ▸ hx
      · apply (hZ y).mp
        exact (congrArg Subtype.val (G.apply_symm_apply _)).symm ▸ hx
    refine ⟨y,Or.inr ⟨y.property.1,?_⟩,hyx⟩
    rw [bqO]
    cases b <;> simp [a,c]
  · ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,mMO⟩
      have hyM : f y ∈ D.carrier k := (hfG ⟨y,hsub hy⟩) ▸ (G ⟨y,hsub hy⟩).property
      have rP := (D.gS4 k).subset ⟨hyM,mMO⟩
      have hy0 (h : f y ∈ D.arc (D.cap k false)) : y.2 = 0 :=
        (hW ⟨y,hsub hy⟩).mp ((hfG ⟨y,hsub hy⟩).symm ▸ h)
      have hy1 (h : f y ∈ D.arc (D.cap k true)) : y.2 = 1 :=
        (hZ ⟨y,hsub hy⟩).mp ((hfG ⟨y,hsub hy⟩).symm ▸ h)
      cases b
      · rcases rP with hw | hz
        · exact hw
        · have hle : y.2 ≤ 1/2 := hy.2.2
          rw [hy1 hz] at hle
          norm_num at hle
      · rcases rP with hw | hz
        · have hle : 1/2 ≤ y.2 := hy.2.1
          rw [hy0 hw] at hle
          norm_num at hle
        · exact hz
    · intro hx
      have hxM : x ∈ D.carrier k := (D.e1Q k).1 (Or.inl (by
        cases b
        · exact Or.inl hx
        · exact Or.inr hx))
      let y := G.symm ⟨x,hxM⟩
      have hyx : f (y : ℝ × ℝ) = x := (hfG y).symm.trans (congrArg Subtype.val (G.apply_symm_apply _))
      have bqO : (y : ℝ × ℝ).2 = if b then 1 else 0 := by
        cases b
        · exact (hW y).mp ((congrArg Subtype.val (G.apply_symm_apply _)).symm ▸ hx)
        · exact (hZ y).mp ((congrArg Subtype.val (G.apply_symm_apply _)).symm ▸ hx)
      refine ⟨⟨y,⟨y.property.1,?_⟩,hyx⟩,mem_iUnion.mpr ⟨D.cap k b,hx⟩⟩
      change a ≤ (y : ℝ × ℝ).2 ∧ (y : ℝ × ℝ).2 ≤ c
      rw [bqO]
      cases b <;> norm_num [a,c]
end PoincareMT.aY.aeQ.axw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem mMK
    {E X ι : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Ql E] [Finite ι] [Ql ι]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E))) :
    ∃ owner : ∀ f : ax2 K t, (D f).Arc → ι,
      (∀ f j, (D f).arc j ⊆ rim (owner f j)) ∧
      (∀ f j i, i ≠ owner f j → Disjoint ((D f).arc j) (cut i)) ∧
      (∀ i, rim i = ⋃ f : ax2 K t, ⋃ j : {j // owner f j = i}, (D f).arc j) ∧
      ∀ f k i, (D f).carrier k ∩ cut i =
        (if owner f ((D f).cap k false) = i then (D f).arc ((D f).cap k false) else ∅) ∪
        (if owner f ((D f).cap k true) = i then (D f).arc ((D f).cap k true) else ∅) := by
  classical
  have lgR : (⋃ i, cut i) ⊆ convexHull ℝ (t : Set E) := iUnion_subset hsub
  have c4U (f : ax2 K t) : convexHull ℝ (f.1.1 : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    apply (K.indep ht).bGV
    exact Finset.ssubset_iff_subset_ne.mpr ⟨f.2,fun he => by
      have hc := congrArg Finset.card he
      rw [f.1.2.2,ht4] at hc
      omega⟩
  have qXN (f : ax2 K t) (j : (D f).Arc) :
      (D f).arc j ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∩ ⋃ i, cut i := by
    intro x hx
    have hxF := (D f).dXU (mem_iUnion.mpr ⟨j,hx⟩)
    refine ⟨c4U f hxF,?_⟩
    apply (c40 K g hgi ht lgR aar
      (convexHull_mono f.2 hxF)).mpr
    exact ((D f).cLS.subset (mem_image_of_mem g (mem_iUnion.mpr ⟨j,hx⟩))).1
  choose owner ayR abZ using fun f => aaTy cut rim
    (D f).arc (D f).rim j8 lW hdis (D f).iPU (qXN f)
  have iPY (f : ax2 K t) (j : (D f).Arc) :
      (D f).arc j ⊆ cut (owner f j) := (ayR f j).trans (j8 _).1
  refine ⟨owner,ayR,abZ,?_,?_⟩
  · intro i
    ext x
    constructor
    · intro hx
      have bIB := (j8 i).1 hx
      have hxF := ((lW i).symm.subset hx).2
      obtain ⟨v,hv,hxv⟩ := ((K.indep ht).bYE
        (K.nonempty_of_mem_faces ht) x).mp hxF
      have hs3 : (t.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv,ht4]
      have hs : t.erase v ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by omega))
      let f : ax2 K t := ⟨⟨t.erase v,hs,hs3⟩,Finset.erase_subset _ _⟩
      have hxS : g x ∈ S := (aar.subset (mem_image_of_mem g (mem_iUnion.mpr ⟨i,bIB⟩))).1
      have cVE := (c40 K g hgi hs (D f).dXU
        (D f).cLS hxv).mpr hxS
      obtain ⟨j,hxj⟩ := mem_iUnion.mp cVE
      have hj : owner f j = i := by
        by_contra hne
        exact disjoint_left.mp (hdis hne) (iPY f j hxj) bIB
      exact mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨⟨j,hj⟩,hxj⟩⟩
    · intro hx
      obtain ⟨f,hxf⟩ := mem_iUnion.mp hx
      obtain ⟨j,hxj⟩ := mem_iUnion.mp hxf
      exact j.2 ▸ ayR f j hxj
  · intro f k i
    have kS : (D f).carrier k ∩ (⋃ i, cut i) =
        (D f).arc ((D f).cap k false) ∪ (D f).arc ((D f).cap k true) := by
      rw [←(D f).gS4 k]
      ext x
      constructor
      · rintro ⟨hxM,bIB⟩
        exact ⟨hxM,(c40 K g hgi f.1.2.1 (D f).dXU
          (D f).cLS ((D f).fuk k hxM)).mpr
          ((aar.subset (mem_image_of_mem g bIB)).1)⟩
      · rintro ⟨hxM,cVE⟩
        obtain ⟨j,hxj⟩ := mem_iUnion.mp cVE
        exact ⟨hxM,(qXN f j hxj).2⟩
    have af9 (j : (D f).Arc) : (D f).arc j ∩ cut i =
        if owner f j = i then (D f).arc j else ∅ := by
      split_ifs with hj
      · exact inter_eq_left.mpr (hj ▸ iPY f j)
      · exact disjoint_iff_inter_eq_empty.mp (abZ f j i (Ne.symm hj))
    have he : (D f).carrier k ∩ cut i =
        ((D f).carrier k ∩ (⋃ i, cut i)) ∩ cut i := by
      ext x
      constructor
      · exact fun hx => ⟨⟨hx.1,mem_iUnion.mpr ⟨i,hx.2⟩⟩,hx.2⟩
      · exact fun hx => ⟨hx.1.1,hx.2⟩
    rw [he,kS,union_inter_distrib_right,af9,af9]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ.axw
variable {E X : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [Ql E]
  {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
def aq4 (D : axw K g S s) (k : D.aP7) (b : Bool) : Finset E :=
  {D.edge k b 0,D.edge k b 1}
theorem kgi (D : axw K g S s) (k : D.aP7) (b : Bool) :
    D.side k b ⊆ convexHull ℝ (D.aq4 k b : Set E) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨_,_,_,_,hlo,hhi,_⟩ := D.cc3 k b
  have h := (iPX (D.edge k b)).subset
    (mem_image_of_mem (D.edge k b) ⟨hlo.1.le.trans hu.1,hu.2.trans hhi.2.le⟩)
  simpa only [aq4,Finset.coe_insert,Finset.coe_singleton] using h
theorem aaTT
    (D : axw K g S s) (k : D.aP7) (b : Bool) :
    Disjoint (D.side k b) K.vertices := by
  refine disjoint_left.mpr ?_
  intro x hx hxK
  have arW := (K.vertex_mem_convexHull_iff hxK (D.cc3 k b).2.1).mp
    (D.kgi k b hx)
  obtain ⟨u,hu,huX⟩ := hx
  obtain ⟨hei,_,_,_,hlo,hhi,_⟩ := D.cc3 k b
  have hu0 : 0 < u := hlo.1.trans_le hu.1
  have hu1 : u < 1 := hu.2.trans_lt hhi.2
  simp only [aq4,Finset.mem_insert,Finset.mem_singleton] at arW
  rcases arW with hx0 | hx1
  · exact hu0.ne' (hei (huX.trans hx0))
  · exact hu1.ne (hei (huX.trans hx1))
theorem qXO (D : axw K g S s) (k : D.aP7) :
    D.aq4 k false ≠ D.aq4 k true := by
  intro heq
  apply D.qXE (D.cap k false) (D.aq4 k false)
    (D.cc3 k false).2.2.1 (D.cc3 k false).2.2.2.1
  intro x hx
  have aLX := (D.qXD (D.cap k false)).subset hx
  have hxM := (D.e1Q k).1 (Or.inl (Or.inl aLX.1))
  rcases (D.gS3 k).subset ⟨hxM,aLX.2⟩ with hl | hr
  · exact D.kgi k false hl
  · rw [heq]
    exact D.kgi k true hr
theorem qXL (D : axw K g S s) (k : D.aP7) :
    Function.Injective (D.aq4 k) := by
  intro b c he
  cases b <;> cases c <;> try rfl
  · exact False.elim (D.qXO k he)
  · exact False.elim (D.qXO k he.symm)
theorem qXJ
    (D : axw K g S s) (k : D.aP7)
    {a : Finset E} (ha : a ∈ K.faces) (ha2 : a.card = 2)
    {x : E} (hxM : x ∈ D.carrier k)
    (hxF : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    (hxa : x ∈ convexHull ℝ (a : Set E)) :
    ∃! b : Bool, x ∈ D.side k b ∧ D.aq4 k b = a := by
  have hex : ∃ b : Bool, x ∈ D.side k b := by
    rcases (D.gS3 k).subset ⟨hxM,hxF⟩ with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := hex
  have hne : x ∉ (D.aq4 k b : Set E) := fun hv =>
    disjoint_left.mp (D.aaTT k b) hb
      (K.ala (D.cc3 k b).2.1 hv)
  have heq := qXP K (D.cc3 k b).2.1 ha
    (D.cc3 k b).2.2.2.1 ha2 (D.kgi k b hb) hxa hne
  refine ⟨b,⟨hb,heq⟩,?_⟩
  intro c hc
  exact D.qXL k (hc.2.trans heq.symm)
end PoincareMT.aY.aeQ.axw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY.dO
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem cc0.rn8
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R : Set X}
    (M : cc0 e R)
    {T : Set (M.vertices → ℝ × V3)} (c : (Q2 ×ˢ I) ≃ₜ T) (hc : c.f8)
    (hT : T ⊆ M.boundary.space)
    (j : V2 → (M.vertices → ℝ × V3)) (hj : fF j D2)
    (hi : InjOn j D2) (hjK : MapsTo j D2 M.complex.space)
    (rim : C(Q2, T)) (hjb : ∀ x : Q2, j x = (rim x : M.vertices → ℝ × V3))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map rim.continuous)) ≠ 1)
    (ju : ∀ x : Q2, (c.symm (rim x) : V2 × ℝ).2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ (D S : Set (M.vertices → ℝ × V3)) (gamma : Q2 ≃ₜ S),
      c8 V2 D S ∧ D ⊆ M.complex.space ∧
      D ∩ M.boundary.space = S ∧ gamma.f8 ∧
      ∀ x : Q2, (gamma x : M.vertices → ℝ × V3) =
        (c ⟨((x : V2), 0), x.property, by norm_num⟩ : M.vertices → ℝ × V3) := by
  classical
  obtain ⟨C, hC, b0Q⟩ := gU3
  let a := C.trans c
  have kgZ (x : Q2) :
      depth 1 (a.symm (rim x)) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) := by
    have hh := b0Q (a.symm (rim x))
    have hCa : C (a.symm (rim x)) = c.symm (rim x) := by
      simp [a]
    rw [hCa] at hh
    have hx := ju x
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨D, hD, hDK, cW⟩ := M.ab2j
    a (hC.trans hc) hT j hj hi hjK rim hjb anv kgZ
  obtain ⟨f, hf, aeh⟩ := hc
  let zeroSection : V2 →ᴬ[ℝ] V2 × ℝ :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 0)
  obtain ⟨K, hK, hKQ⟩ := kpD
  have ejL : fF zeroSection Q2 :=
    hKQ ▸ (K.wY zeroSection).afb hK
  have bLH : MapsTo zeroSection Q2 (Q2 ×ˢ I) := by
    intro x hx
    exact ⟨hx, by norm_num [zeroSection]⟩
  let g : V2 → (M.vertices → ℝ × V3) := f ∘ zeroSection
  have hg : fF g Q2 := hf.comp ejL bLH
  have ag6 (x : Q2) : g x =
      (c ⟨((x : V2), 0), x.property, by norm_num⟩ : M.vertices → ℝ × V3) :=
    (aeh                                 ⟨zeroSection x, bLH x.property⟩).symm
  have hgi : InjOn g Q2 := by
    intro x hx y hy hxy
    rw [ag6 ⟨x, hx⟩, ag6 ⟨y, hy⟩] at hxy
    have heq := c.injective (Subtype.ext hxy)
    exact congrArg (fun z : Q2 ×ˢ I => (z : V2 × ℝ).1) heq
  obtain ⟨gamma, kN, kn5⟩ := hg.akI hgi
  have hST : g '' Q2 ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ag6 ⟨x, hx⟩]
    exact (c ⟨(x, 0), hx, by norm_num⟩).property
  have lP (p : m9 1 (1 / 8 : ℝ)) :
      (a p : M.vertices → ℝ × V3) ∈ g '' Q2 ↔ depth 1 p = 0 := by
    constructor
    · rintro ⟨x, hx, heq⟩
      rw [ag6 ⟨x, hx⟩] at heq
      have hz := c.injective (Subtype.ext heq)
      have ht := congrArg (fun z : Q2 ×ˢ I => (z : V2 × ℝ).2) hz
      change (0 : ℝ) = (C p : V2 × ℝ).2 at ht
      linarith [b0Q p]
    · intro hp
      have ht : (C p : V2 × ℝ).2 = 0 := by rw [b0Q, hp]; ring
      refine ⟨(C p : V2 × ℝ).1, (C p).property.1, ?_⟩
      rw [ag6 ⟨_, (C p).property.1⟩]
      apply congrArg Subtype.val
      apply congrArg c
      apply Subtype.ext
      exact Prod.ext rfl ht.symm
  have agG := q1w hST a lP
  rw [agG] at hD cW
  exact ⟨D, g '' Q2, gamma, hD, hDK, cW, kN,
    fun x => (kn5 x).trans (ag6 x)⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Q0" => afz.trans ahg
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab8C
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    (k : Bool)
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : Qe (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    {j : V2 → X0} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z))
    (hjN : MapsTo j D (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (kZ : ∀ z : D,
      j z ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) ↔
        (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z ∈ R ∩ wM phi ⁻¹' {((if k then b else a : ℝ) : C0)})
    (kO : ∀ z : D, j z ∉ frontier R) :
    ∃ (P : uY e
        (R ∩ wM phi ⁻¹' AddCircle.nV p a b) j)
      (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      MapsTo P.map (D ×ˢ I) (frontier R)ᶜ ∧
      j3 e P.vY ∧ Qe P.vY ∧
      Qe A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ interior R ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (R ∩ wM psi ⁻¹' {((if k then b else a : ℝ) : C0)}) =
        ((R ∩ wM phi ⁻¹' {((if k then b else a : ℝ) : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ wM psi ⁻¹' {((if !k then b else a : ℝ) : C0)}) =
        (R ∩ wM phi ⁻¹' {((if !k then b else a : ℝ) : C0)}) ∧
      (R ∩ wM psi ⁻¹' AddCircle.nV p a b) = P.vY ∧
      IsOpen ((Subtype.val :
        ↥(R ∩ wM phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw) ∧
      (∀ z ∈ D ×ˢ I,
        P.map z ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) →
          P.map z ∈ R ∩ wM phi ⁻¹' {((if k then b else a : ℝ) : C0)}) := by
  cases k with
  | false =>
    exact ab8E hd jw F0 ha hab hb
      hN he cW hj hi hjN kZ lW kO
  | true =>
    exact ab8F hd jw F0 ha hab hb
      hN he cW hj hi hjN kZ lW kO
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab2w {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ psi : C(H0, H0),
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        let q := rG psi
        let R := q ⁻¹' AddCircle.nV p a b
        j3 e R ∧ frontier R = q ⁻¹' {(a : C0), (b : C0)} ∧
        ∃ (a7o a7p : Set X0)
          (lower : arQ e a7o (q ⁻¹' {(a : C0)}))
          (upper : arQ e a7p (q ⁻¹' {(b : C0)})),
          (∀ i, ¬ Nonempty (oG e (lower.components i))) ∧
          (∀ i, ¬ Nonempty (oG e (upper.components i))) ∧
          (∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x)) ∧
          (∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x)) ∧
          ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)),
            ∃ hFT : frontier R ⊆ T,
              ∀ x : frontier R,
                Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hFT) x) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  obtain ⟨a, ha, b, hb, psi, aad, H, auY, he, cW,
    a7o, a7p, lower, upper, fyn, fyo, hinj⟩ :=
    ab2x e d hI hd phi jw F
  let q := rG psi
  let A := q ⁻¹' {(a : C0)}
  let B := q ⁻¹' {(b : C0)}
  let R := q ⁻¹' AddCircle.nV p a b
  have hA : IsClosed A := isClosed_singleton.preimage q.continuous
  have hB : IsClosed B := isClosed_singleton.preimage q.continuous
  have hab : (a : C0) ≠ (b : C0) := by
    intro h
    have haP : a ∈ Ico (0 : ℝ) (0 + p) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hbP : b ∈ Ico (0 : ℝ) (0 + p) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico haP hbP).mp h
    linarith [ha.2, hb.1]
  have hAB : Disjoint A B := Set.disjoint_left.mpr (fun x hx hy => hab (hx.symm.trans hy))
  have hsplit : frontier R = A ∪ B := by
    rw [cW]
    ext x
    simp [A, B, q]
  have dg8 : R.Nonempty := by
    obtain ⟨x, hx⟩ := (lower.component ⟨0, lower.positive⟩).2.1.nonempty
    exact ⟨x, he.closed.frontier_subset (hsplit.symm ▸
      Or.inl ((lower.component ⟨0, lower.positive⟩).2.2.1 hx))⟩
  have b8c (i) (x : lower.components i) :
      Nontrivial (FundamentalGroup (lower.components i) x) := by
    have jyx : frontier R = B ∪ A := hsplit.trans (union_comm A B)
    exact (he.rqG he.closed.isCompact dg8
      hB hA hAB.symm jyx (lower.component i).2.1
      (lower.component i).2.2.1 (lower.component i).2.2.2 (fyn i)).2.1 x
  have b8d (i) (x : upper.components i) :
      Nontrivial (FundamentalGroup (upper.components i) x) :=
    (he.rqG he.closed.isCompact dg8
      hA hB hAB hsplit (upper.component i).2.1
      (upper.component i).2.2.1 (upper.component i).2.2.2 (fyo i)).2.1 x
  refine ⟨a, ha, b, hb, psi, aad, H, auY, he, cW,
    a7o, a7p, lower, upper, fyn, fyo, b8c, b8d, ?_⟩
  intro T hT
  obtain ⟨hAT, hiA⟩ := hinj T hT (a : C0) (by simp)
  obtain ⟨hBT, hiB⟩ := hinj T hT (b : C0) (by simp)
  have hFT : frontier R ⊆ T := by
    rw [hsplit]
    exact union_subset hAT hBT
  refine ⟨hFT, ?_⟩
  intro x
  exact FundamentalGroup.ko4
    hA hB hAB hsplit hFT (fun _ y => hiA y) (fun _ y => hiB y) x
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem rpk
    {α : Type*} (e : α → OpenPartialHomeomorph X V3)
    (phi : C(H, H)) {a b : ℝ} {theta theta' : C}
    (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta')) :
    let N := wQ phi a b
    let M := v7 phi theta \ frontier R
    ∃ hMF : M ⊆ frontier N, ∀ x : M,
      (∀ c : FundamentalGroup M x,
        FundamentalGroup.map (ContinuousMap.inclusion (hMF.trans he.closed.frontier_subset)) x c = 1 →
          FundamentalGroup.map (ContinuousMap.inclusion hMF) x c = 1) ∨
      ∃ (j : V2 → X) (rim : C(Q, M)),
        e5 e j D ∧
        Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D N ∧
        (∀ z : Q, j z = (rim z : X)) ∧
        (∀ z : D, j z ∈ frontier N ↔ (z : V2) ∈ Q) ∧
        (∀ z : D, j z ∉ frontier R) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((dO.acZ.map rim.continuous).map
            (ContinuousMap.inclusion hMF).continuous)) ≠ 1 := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let N := wQ phi a b
  let M := v7 phi theta \ frontier R
  have hMF : M ⊆ frontier N := fun _ hx => cW.symm.subset (Or.inr (Or.inl hx.1))
  have d0k : IsOpen ((Subtype.val : frontier N → X) ⁻¹' M) :=
    abYU cW hAB (b3K phi theta').isClosed
      isClosed_frontier
  refine ⟨hMF, ?_⟩
  intro x
  obtain hker | ⟨j, rim, hj, hi, hjN, blP, kZ, anv⟩ :=
    m87 e he (hMF.trans he.closed.frontier_subset) hMF d0k
      (ContinuousMap.inclusion hMF) x
  · exact Or.inl hker
  · refine Or.inr ⟨j, rim, hj, hi, hjN, blP, kZ, ?_, anv⟩
    intro z hz
    have avH := cW.symm.subset (Or.inl ⟨hjN z.property, hz⟩)
    have hzQ := (kZ z).mp avH
    exact (rim ⟨z, hzQ⟩).property.2 ((blP ⟨z, hzQ⟩) ▸ hz)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem abV3
    {X : Type*} [Qa X] {B : Set X}
    (c : (Q ×ˢ I) ≃ₜ B) (q : V2 × ℝ → X)
    (hcq : ∀ z : Q ×ˢ I, (c z : X) = q z) :
    dvj c = q '' (Q ×ˢ Ioo (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    exact ⟨z, ⟨z.property.1, hz⟩, (hcq z).symm.trans hzx⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2, hcq _⟩
theorem abV4
    {X α : Type*} [Qa X] [T2Space X]
    {e : α → Qb X V3} {N B : Set X}
    (he : j3 e N) (hN : Qe N)
    (c : (Q ×ˢ I) ≃ₜ B) (hB : B ⊆ frontier N)
    (q : V2 × ℝ → X) (hq : e5 e q (Q ×ˢ I))
    (hcq : ∀ z : Q ×ˢ I, (c z : X) = q z)
    (hopen : IsOpen ((Subtype.val : frontier N → X) ⁻¹' dvj c))
    (j : V2 → X) (hj : e5 e j D)
    (hji : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D N)
    (kZ : ∀ z : D, j z ∈ frontier N ↔ (z : V2) ∈ Q)
    (lW : ∀ z : Q, j z = (c ⟨((z : V2), 0), z.property, by norm_num⟩ : X)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e N j,
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = q (z, a * t)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : N → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier N → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v))) := by
  have hqi : InjOn q (Q ×ˢ I) := by
    intro x hx y hy hxy
    have m8r : c ⟨x, hx⟩ = c ⟨y, hy⟩ :=
      Subtype.ext ((hcq ⟨x, hx⟩).trans (hxy.trans (hcq ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (c.injective m8r)
  have aCe : MapsTo q (Q ×ˢ I) (frontier N) := by
    intro z hz
    rw [← hcq ⟨z, hz⟩]
    exact hB (c ⟨z, hz⟩).property
  have hcenter (z : V2) (hz : z ∈ Q) : q (z, 0) = j z :=
    (hcq ⟨(z, 0), hz, by norm_num⟩).symm.trans (lW ⟨z, hz⟩).symm
  have eEp : IsOpen ((Subtype.val : frontier N → X) ⁻¹'
      (q '' (Q ×ˢ Ioo (-1 : ℝ) 1))) := by
    rw [← abV3 c q hcq]
    exact hopen
  obtain ⟨a, ha, a8q, P, _, ayS, hPo⟩ :=
    ko9 hN he hj hji hjN kZ
      q hq hqi aCe hcenter eEp isOpen_univ (subset_univ _)
  exact ⟨a, ha, a8q, P, ayS, hPo⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
private instance : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
  (aHc (Fin 2))).isEmbedding.t2Space
private instance : CompactSpace (Q ×ˢ I) :=
  isCompact_iff_compactSpace.mp ((isCompact_sphere (0 : V2) 1).prod isCompact_Icc)
noncomputable def cdo (a b : ℝ) (z : V2 × ℝ) : X :=
  ((fun _ => z.1 0), QuotientAddGroup.mk ![z.2, (b - a) * (z.1 1 + 1) / 2 + a])
theorem abWd (a b : ℝ) :
    Continuous (cdo a b) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact (continuous_apply 0).comp continuous_fst
  · apply QuotientAddGroup.continuous_mk.comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
theorem fx3 (a b : ℝ) (hab : a < b)
    (tO : b < a + p) (z : Q) (t : ℝ) :
    cdo a b (z, t) =
      (c5V a b hab tO (z, (t : C)) : X) :=
  (abWe a b hab tO z t).symm
theorem m8l (a b : ℝ) (hab : a < b)
    (tO : b < a + p) :
    MapsTo (cdo a b) (Q ×ˢ (univ : Set ℝ))
      (frontier (wQ (ContinuousMap.id H) a b)) := by
  intro z hz
  rw [fx3 a b hab tO ⟨z.1, hz.1⟩ z.2]
  exact (c5V a b hab tO (⟨z.1, hz.1⟩, (z.2 : C))).property
theorem abWf (a b : ℝ) (hab : a < b)
    (tO : b < a + p) : InjOn (cdo a b) (Q ×ˢ I) := by
  intro z hz w hw hzw
  rw [fx3 a b hab tO ⟨z.1, hz.1⟩ z.2,
    fx3 a b hab tO ⟨w.1, hw.1⟩ w.2] at hzw
  have hh := (c5V a b hab tO).injective (Subtype.ext hzw)
  have hf : z.1 = w.1 := congrArg (fun x : Q × C => (x.1 : V2)) hh
  have ht : (z.2 : C) = (w.2 : C) := congrArg Prod.snd hh
  have hzI : z.2 ∈ Ico (-1 : ℝ) (-1 + p) := ⟨hz.2.1, by linarith [hz.2.2]⟩
  have hwI : w.2 ∈ Ico (-1 : ℝ) (-1 + p) := ⟨hw.2.1, by linarith [hw.2.2]⟩
  exact Prod.ext hf ((AddCircle.coe_eq_coe_iff_of_mem_Ico hzI hwI).mp ht)
def m8w (a b : ℝ) : Set X :=
  cdo a b '' (Q ×ˢ I)
def m8x (a b : ℝ) : Set X :=
  cdo a b '' (Q ×ˢ Ioo (-1 : ℝ) 1)
noncomputable def fx6 (a b : ℝ) (hab : a < b)
    (tO : b < a + p) : (Q ×ˢ I) ≃ₜ m8w a b :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn (cdo a b) (Q ×ˢ I)
      (abWf a b hab tO))
    (((abWd a b).comp continuous_subtype_val).subtype_mk _)
theorem kpa (a b : ℝ) (hab : a < b)
    (tO : b < a + p) :
    m8w a b ⊆ frontier (wQ (ContinuousMap.id H) a b) := by
  rintro _ ⟨z, hz, rfl⟩
  exact m8l a b hab tO ⟨hz.1, mem_univ _⟩
theorem roh (a b : ℝ) (hab : a < b)
    (tO : b < a + p) :
    IsOpen ((Subtype.val : frontier (wQ (ContinuousMap.id H) a b) → X) ⁻¹'
      m8x a b) := by
  let T := c5V a b hab tO
  let arc := AddCircle.br6 p 1
  have heq : (Subtype.val : frontier (wQ (ContinuousMap.id H) a b) → X) ⁻¹'
      m8x a b = (fun y => (T.symm y).2) ⁻¹' arc.target := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      rw [fx3 a b hab tO ⟨z.1, hz.1⟩ z.2] at hzy
      have hy : y = T (⟨z.1, hz.1⟩, (z.2 : C)) := (Subtype.ext hzy).symm
      change (T.symm y).2 ∈ arc.target
      rw [hy, T.symm_apply_apply]
      rw [AddCircle.eEt p (by norm_num)]
      exact ⟨z.2, hz.2, rfl⟩
    · intro hy
      change (T.symm y).2 ∈ arc.target at hy
      rw [AddCircle.eEt p (by norm_num)] at hy
      obtain ⟨t, ht, hty⟩ := hy
      refine ⟨((T.symm y).1, t), ⟨(T.symm y).1.property, ht⟩, ?_⟩
      rw [fx3 a b hab tO (T.symm y).1 t,
        hty, Prod.eta, T.apply_symm_apply]
  rw [heq]
  exact arc.open_target.preimage (continuous_snd.comp T.symm.continuous)
theorem rog (a b : ℝ) (hab : a < b)
    (tO : b < a + p) :
    dvj (fx6 a b hab tO) =
      m8x a b := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z.property.1, hz⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩, hz.2, rfl⟩
noncomputable def roe (a b : ℝ) (hab : a < b)
    (tO : b < a + p) : C(D, wQ (ContinuousMap.id H) a b) :=
  ⟨fun x => dvk a b hab tO (x, 0),
    (dvk a b hab tO).continuous.comp
      (continuous_id.prodMk continuous_const)⟩
theorem abWb (a b : ℝ) (hab : a < b)
    (tO : b < a + p) (x : Q) :
    (roe a b hab tO
      ⟨x, sphere_subset_closedBall x.property⟩ : X) =
      d0e (fx6 a b hab tO) x := by
  change (dvk a b hab tO
    (⟨x, sphere_subset_closedBall x.property⟩, (0 : C)) : X) = _
  rw [← AddCircle.coe_zero, kpb]
  rfl
noncomputable def rof (a b : ℝ) (hab : a < b)
    (tO : b < a + p) : C(frontier (wQ (ContinuousMap.id H) a b), Q) :=
  ⟨fun x => ((c5V a b hab tO).symm x).1,
    continuous_fst.comp (c5V a b hab tO).symm.continuous⟩
theorem abWc (a b : ℝ) (hab : a < b)
    (tO : b < a + p) (x : Q ×ˢ I) :
    rof a b hab tO
      ⟨fx6 a b hab tO x,
        kpa a b hab tO
          (fx6 a b hab tO x).property⟩ =
      ⟨x.val.1, x.property.1⟩ := by
  have heq : (⟨fx6 a b hab tO x,
      kpa a b hab tO
        (fx6 a b hab tO x).property⟩ :
      frontier (wQ (ContinuousMap.id H) a b)) =
      c5V a b hab tO
        (⟨x.val.1, x.property.1⟩, (x.val.2 : C)) := by
    apply Subtype.ext
    exact fx3 a b hab tO
      ⟨x.val.1, x.property.1⟩ x.val.2
  change ((c5V a b hab tO).symm _).1 = _
  rw [heq, Homeomorph.symm_apply_apply]
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
theorem a8u.acyX
    {U M ι : Type*} [Qd U] [Qh ℝ U]
    [Qa M] {e : ι → Qb M (Fin 3 → ℝ)}
    {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C R : Set M}
    {F : Bool → Set M} {s : Stage e S f r C}
    (A : a8u s R F) :
    ∃ B : a8u s R F,
      ∀ D : a8u s R F, B.bVm ≤ D.bVm := by
  classical
  have hex : ∃ n : ℕ, ∃ B : a8u s R F, B.bVm = n :=
    ⟨A.bVm, A, rfl⟩
  obtain ⟨B, hB⟩ := Nat.find_spec hex
  refine ⟨B, fun D => ?_⟩
  rw [hB]
  exact Nat.find_min' hex ⟨D, rfl⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Rim" => Set.ofPred (fun x : P2 => depth 8 x = -1 ∨ depth 8 x = 1)
variable {U M ι : Type*} [Qd U] [Qh ℝ U]
  [Qa M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
theorem a8u.rBR
    (A : a8u s R F) :
    ∃ (H : Ann ≃ₜ Ann) (B : a8u s R (fun b => F (!b))),
      H.f8 ∧ Function.Involutive H ∧
      (∀ x : Ann, depth 8 (H x : P2) = -depth 8 (x : P2)) ∧
      (∀ x : Ann, B.map x = A.map (H x)) ∧
      (∀ b z, B.map (ab3 b z) = A.map (ab3 (!b) z)) ∧
      B.bVm = A.bVm ∧
      aTY B.map Ann Rim =
        aTY A.map Ann Rim := by
  classical
  obtain ⟨H, hH, hinv, ahb, apy⟩ := rBu
  obtain ⟨G, hG, bsS⟩ := hH
  let g := A.map ∘ G
  have hvalue (x : Ann) : g x = A.map (H x) := congrArg A.map (bsS x).symm
  have hmap : MapsTo G Ann Ann := by
    intro x hx
    rw [← bsS ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hG' := hG
  obtain ⟨K, hK, hKs, _⟩ := hG'
  have hg : e5 s.charts g Ann := by
    have hh := A.afd.afH K hK
      (by simpa only [hKs] using hG) (fun x hx => hmap (hKs.subset hx))
    simpa only [hKs] using hh
  have hcompact : Qe (aac g Ann) := by
    let := isCompact_iff_compactSpace.mp A.ksL
    let D := kjv H hvalue
    let : CompactSpace (aac g Ann) := D.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hne (x y : Ann) (hxy : (x : P2) ≠ y) : (H x : P2) ≠ H y := by
    intro hh
    exact hxy (congrArg Subtype.val (H.injective (Subtype.ext hh)))
  have hgu : ∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
      x ≠ y → x ≠ z → g x = g y → g x = g z → y = z := by
    intro x hx y hy z hz hxy hxz hxyv mWV
    have hh := A.unique (H ⟨x, hx⟩) (H ⟨x, hx⟩).property
      (H ⟨y, hy⟩) (H ⟨y, hy⟩).property (H ⟨z, hz⟩) (H ⟨z, hz⟩).property
      (hne _ _ hxy) (hne _ _ hxz)
      ((hvalue ⟨x, hx⟩).symm.trans (hxyv.trans (hvalue ⟨y, hy⟩)))
      ((hvalue ⟨x, hx⟩).symm.trans (mWV.trans (hvalue ⟨z, hz⟩)))
    exact congrArg Subtype.val (H.injective (Subtype.ext hh))
  obtain ⟨D⟩ := A.nf8
  let mate : aac A.map Ann → aac A.map Ann := fun x =>
    ⟨D.ae4 ⟨x, D.space.symm.subset x.property⟩,
      D.space.subset (D.ae4 ⟨x, D.space.symm.subset x.property⟩).property⟩
  have avi (x : aac A.map Ann) (y : P2) (hy : y ∈ Ann)
      (hxy : A.map x = A.map y) (hne : (x : P2) ≠ y) : y = (mate x : P2) :=
    D.unique ⟨x, D.space.symm.subset x.property⟩ y hy hne hxy
  have mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → g x = g y →
      Nonempty (arZ s.charts g Ann (s.projection ⁻¹' R) x y) := by
    have hh := iSJ dJr
      dJr (Subset.refl Ann) (Subset.refl Ann)
      (by simp) (by simp) A.afd.continuousOn hg.continuousOn H.symm
      (fun x => (hvalue (H.symm x)).trans
        (congrArg (fun z : Ann => A.map z) (H.apply_symm_apply x)))
      mate avi (fun _ hx => hx.1) (fun x hx y hy hxy hne => A.crossings x hx y hy hne hxy)
    exact fun x hx y hy hne hxy => hh x hx y hy hxy hne
  have fq (x : Ann) : (H x : P2) ∈ Rim ↔ (x : P2) ∈ Rim := by
    change (depth 8 (H x : P2) = -1 ∨ depth 8 (H x : P2) = 1) ↔
      depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1
    rw [ahb]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  let original : C(Ann, R) := A.original.comp ⟨H, H.continuous⟩
  have bon (x : Ann) : (original x : M) = s.projection (g x) := by
    rw [hvalue]
    exact A.bKi (H x)
  have lW (b : Bool) : a2h original b = a2h A.original (!b) := by
    ext z
    change (A.original (H (ab3 b z)) : M) = _
    rw [apy]
    rfl
  let B : a8u s R (fun b => F (!b)) := {
    map := g
    original := original
    bKi := bon
    afd := hg
    proper := fun x hx => by
      rw [hvalue ⟨x, hx⟩, A.proper _ (H ⟨x, hx⟩).property]
      exact fq ⟨x, hx⟩
    mark := fun b z => by rw [hvalue, apy]; exact A.mark (!b) z
    essential := fun b => by rw [lW]; exact A.essential (!b)
    ksL := hcompact
    crossings := mD
    unique := hgu }
  have aKZ := acyY H hvalue fq
  refine ⟨H, B, ⟨G, hG, bsS⟩, hinv, ahb, hvalue, ?_, aKZ.1, aKZ.2⟩
  intro b z
  rw [show B.map (ab3 b z) = A.map (H (ab3 b z)) from hvalue _, apy]
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
noncomputable def bw7 : Set (ℝ × ℝ) := dO.aeD 8 1
noncomputable def br9 : Set (ℝ × ℝ) := dO.aeD 8 (-1)
theorem dic : c8 (ℝ × ℝ)
    bw7 (frontier bw7) :=
  dO.brN (by norm_num)
theorem gd1 : c8 (ℝ × ℝ)
    br9 (frontier br9) :=
  dO.brN (by norm_num)
theorem gY3 : bw7 ⊆ interior br9 := by
  intro z hz
  have hh := (dO.a0d 8 1 z).mp hz
  apply (dO.bgn 8 (-1) z).mpr
  linarith
theorem dvD : br9 \ interior bw7 =
    m9 8 1 := by
  ext z
  rw [br9, bw7, mem_sdiff, dO.a0d, dO.bgn,
    arO, mem_Icc]
  exact and_congr_right (fun _ ↦ not_lt)
theorem b8g (z : ℝ × ℝ) :
    z ∈ frontier br9 ↔ depth 8 z = -1 :=
  dO.bey 8 (-1) z
theorem bY9 (z : ℝ × ℝ) :
    z ∈ frontier bw7 ↔ depth 8 z = 1 :=
  dO.bey 8 1 z
theorem gev : frontier br9 ∪ frontier bw7 =
    {z : ℝ × ℝ | depth 8 z = -1 ∨ depth 8 z = 1} := by
  ext z
  simp only [mem_union, b8g, bY9, mem_ofPred_eq]
theorem nd1 :
    Disjoint (frontier br9) (frontier bw7) := by
  apply disjoint_left.mpr
  intro z h₀ h₁
  have h₀ := (b8g z).mp h₀
  have h₁ := (bY9 z).mp h₁
  linarith
end PoincareMT.aY.dO
namespace Geometry.aaU.a8u
open PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
variable {U M ι : Type*} [Qd U] [Qh ℝ U]
  [Qa M] {e : ι → Qb M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
theorem rBS (A : a8u s R F) :
    Nonempty (aH5 s.charts A.map
      (br9 \ interior bw7)
      (frontier br9 ∪ frontier bw7) (s.projection ⁻¹' R)) := by
  simpa only [dvD, gev] using A.nf8
end Geometry.aaU.a8u
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem cW4.rzV
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R)
    {i : D.decomposition.Index} {L d : ℝ}
    (T : cWa (e := e) (R := R) D.decomposition i L d)
    (hi : D.decomposition.pieces i = C₀)
    (hmi : D.decomposition.pieces (D.decomposition.mate i) = D.shift '' C₁)
    (j : Fin 2) :
    T.source j ⊆ if T.label j = 0 then D.first.space else D.shift '' D.second.space := by
  have hd := T.depth_pos
  have oT := T.a7g
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let : ConnectedSpace (Icc (-d) d) := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (show -d ≤ d by linarith))
  obtain ⟨E,_⟩ := cEp (show 0 < L by linarith) hd.le oT
  let : ConnectedSpace (m9 L d) := E.connectedSpace_iff.mp inferInstance
  have hconn : IsConnected (T.source j) := isConnected_iff_connectedSpace.mpr
    ((T.chart j).connectedSpace_iff.mp inferInstance)
  have hsub : T.source j ⊆ D.first.space ∪ D.shift '' D.second.space :=
    (T.dhe j).trans (interior_subset.trans D.ayU.subset)
  have hcases := isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
    D.first.space (D.shift '' D.second.space)
    (D.first.adC D.rzO).isClosed
    ((D.second.adC D.rzP).image D.shift.continuous).isClosed
    hsub (by rw [D.disjoint.inter_eq,inter_empty])
  let p : m9 L d := ⟨aen L (by linarith) ((0 : AddCircle (4 * L)), 0),
    _root_.dO.ax1 hd oT 0 ⟨0,by constructor <;> linarith⟩⟩
  have hpd : depth L (p : P2) = 0 := bpu (by linarith) (by simp; linarith) _
  have hpm := (T.middle j p).mpr hpd
  rw [hi,hmi] at hpm
  by_cases hj : T.label j = 0
  · simp only [hj,if_true] at hpm ⊢
    exact hcases.resolve_right (fun h => disjoint_left.mp D.disjoint
      (interior_subset (D.gZd hpm)) (h (T.chart j p).property))
  · simp only [hj,if_false] at hpm ⊢
    exact hcases.resolve_left (fun h => disjoint_left.mp D.disjoint (h (T.chart j p).property)
      (image_mono (D.gec.trans interior_subset) hpm))
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "stripSource" => aef.source
theorem aH5.acpj
    {E X ι : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qa X] [T2Space X]
    {e : ι → Qb X V3} {f : E → X}
    {S Q C D : Set E} {R W : Set X}
    (old : aH5 e f S Q R) (hf : e5 e f S)
    (he : j3 e R)
    (hball : c8 ℝ C (C ∩ Q))
    (aBf : C ⊆ aac f S) (hrest : IsClosed (aac f S \ C))
    (acpk : InjOn f C) (aBz : D ⊆ S) (hdis : Disjoint C D)
    (kL : ∀ x ∈ S, f x ∈ f '' C ↔ x ∈ C ∪ D)
    (hin : MapsTo f S R) (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ Q)
    (hW : IsOpen W) (hCW : f '' C ⊆ W) :
    ∃ (c : Bool → P2 → E) (τ : C3 → X),
      (∀ j, fF (c j) stripSource ∧
        IsEmbedding (fun p : stripSource => c j p) ∧ MapsTo (c j) stripSource S) ∧
      Disjoint (c false '' stripSource) (c true '' stripSource) ∧
      e5 e τ iG ∧ IsEmbedding (fun z : iG => τ z) ∧
      MapsTo τ iG R ∧ MapsTo τ iG W ∧
      (∀ j p, p ∈ stripSource → f (c j p) = τ (aIu j p)) ∧
      S ∩ f ⁻¹' (τ '' iG) = c false '' stripSource ∪ c true '' stripSource ∧
      (∀ j, c j '' arm 0 = if j then D else C) ∧
      (∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) ∧
      ∀ j p, p ∈ stripSource → (c j p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1) := by
  obtain ⟨i,hi⟩ := old.acpl
    hball.isCompact hball.isConnected aBf hrest
  obtain ⟨_,hmi⟩ := old.acpm i (hi.symm ▸ acpk) aBz
    (hi.symm ▸ hdis) (hi.symm ▸ kL)
  obtain ⟨c,τ,hc,hcd,hτ,hτi,hτR,hτW,hval,hpre,hcenter,a4U,lW⟩ :=
    old.neD hf he i (hi.symm ▸ hball) hin cW hW (hi.symm ▸ hCW)
  refine ⟨c,τ,hc,hcd,hτ,hτi,hτR,hτW,hval,hpre,?_,a4U,lW⟩
  intro j
  cases j
  · simpa only [Bool.false_eq_true,if_false,hi] using hcenter false
  · simpa only [if_true,hmi] using hcenter true
end PoincareMT.aY.dO.Annuli
end
