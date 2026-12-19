/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas
import PoincareCore.Part390
import PoincareCore.Part391
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => DiscreteTopology
local notation:max "Qh" => LocallyPathConnectedSpace
local notation:max "Qi" => TangentSpace
local notation:max "Qj" => ChartedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qb C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qj E C.limit.carrier.carrier := C.limit.carrier.chartedSpace
local instance : IsManifold (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
theorem xMN
    (q : C.limit.rS.carrier) (r : ℕ) (a b : Fin 3) :
    ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ r
      (fun y => d5.ahT C.limit.carrier q
        (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2)
      (aXr C.limit q) := by
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex C.limit.flow.interval.convex
    (C.limit.flow.interval.convex.nontrivial_iff_nonempty_interior.mp C.limit.flow.nontrivial)
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := ℝ)
    (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E)
  have hcont := (C.limit.flow.dSp q a b).continuousOn_iteratedFDerivWithin
    (show (r : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    (hJ.prod (isOpen_extChartAt_target q).uniqueDiffOn)
  apply (R.continuous.comp_continuousOn hcont).congr
  intro z hz
  exact flM (C.limit.flow.dSp q a b)
    hJ (isOpen_extChartAt_target q) hz.1 hz.2 (WithTop.coe_le_coe.mpr le_top)
theorem pNF
    (P : alX.{u}) (q : C.limit.rS.carrier)
    {aYd : Set ℝ} (bMF : Qe aYd) (hKJ : aYd ⊆ J)
    {index : ℕ → ℕ} (hindex : Tendsto index atTop atTop)
    {z : ℕ → ℝ × E} {p : ℝ × E}
    (htime : ∀ k, (z k).1 ∈ aYd) (hp : p.1 ∈ aYd)
    (lC : p.2 ∈ (extChartAt (𝓡 3) q).target)
    (hz : Tendsto z atTop (𝓝 p)) (r : ℕ) (a b : Fin 3) :
    Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => azQ (C.embedding (index k)) q a b ((z k).1, y))
        (z k).2) atTop
      (𝓝 (iteratedFDeriv ℝ r
        (fun y => d5.ahT C.limit.carrier q
          (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (p.1, y)) p.2)) := by
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex C.limit.flow.interval.convex
    (C.limit.flow.interval.convex.nontrivial_iff_nonempty_interior.mp C.limit.flow.nontrivial)
  obtain ⟨H, hH, hpH, hHt⟩ := exists_compact_subset
    (isOpen_extChartAt_target (I := 𝓡 3) q) lC
  have hzH : ∀ᶠ k in atTop, (z k).2 ∈ H :=
    (continuousAt_snd.tendsto.comp hz).eventually (mem_interior_iff_mem_nhds.mp hpH)
  have hunif : TendstoUniformlyOn
      (fun k (w : ℝ × E) => iteratedFDeriv ℝ r
        (fun y => azQ (C.embedding (index k)) q a b (w.1, y)) w.2)
      (fun w : ℝ × E => iteratedFDeriv ℝ r
        (fun y => d5.ahT C.limit.carrier q
          (fun t x v v' => (C.limit.flow.metric t).inner x v v') a b (w.1, y)) w.2)
      atTop (aYd ×ˢ H) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [hindex.eventually
      (jVa P C hJ q r bMF hKJ hH hHt
        hepsilon)] with k hk w hw
    simpa only [dist_eq_norm, norm_sub_rev] using hk.2.2 w.1 hw.1 w.2 hw.2 a b
  have ars : Tendsto z atTop (𝓝[aYd ×ˢ H] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hzH.mono (fun k hk => ⟨htime k, hk⟩)⟩
  exact hunif.tendsto_comp
    ((xMN C q r a b p ⟨hKJ hp, lC⟩).mono
      (fun w hw => ⟨hKJ hw.1, hHt hw.2⟩)) ars
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.M04
export PoincareMT.aaH (bcl)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (dA9)
end PoincareMT.M04
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : kW.{u}} {window : al9 F}
theorem ymy (R : cnN window)
    {s t : ℝ} (hs : s ∈ R.history.generalized.interval)
    (ht : t ∈ R.history.generalized.interval)
    (z : (R.history.generalized.slice s).carrier)
    (w : (R.history.generalized.slice t).carrier) (hst : s = t)
    (himage : HEq (R.history.history.forward s hs z) (R.history.history.forward t ht w)) :
    (⟨s, z⟩ : R.history.generalized.point) = ⟨t, w⟩ := by
  subst t
  have hz := (R.history.history.az5 s hs).injective (eq_of_heq himage)
  rw [hz]
theorem ymz (R : cnN window)
    {t : ℝ} (ht : t ∈ R.history.generalized.interval)
    (q : (R.geometry.toacL.slices t).Point)
    (z : (R.history.generalized.slice t).carrier)
    (himage : R.history.history.forward t ht z = R.history.history.forward t ht
      ((R.geometry.ag2 t).identification.symm q)) :
    (⟨t, z⟩ : R.geometry.toacL.Point) = q.val := by
  have hz := (R.history.history.az5 t ht).injective himage
  rw [hz]
  have hpoint :
      ((R.geometry.ag2 t).identification
        ((R.geometry.ag2 t).identification.symm q)).val =
      (⟨t, (R.geometry.ag2 t).identification.symm q⟩ :
        R.geometry.toacL.Point) :=
    (R.geometry.ag2 t).b5T _
  exact hpoint.symm.trans (congrArg Subtype.val
    ((R.geometry.ag2 t).identification.apply_symm_apply q))
theorem pMm
    (P : aBn.{u}) (P44 : aqZ.{u})
    {K : agd} (p : afC K)
    {O : adG F} (old : apF p F O)
    (ab5 : ai7 F) (R : cnN window)
    {B T S tau : ℝ} (hB : 1 ≤ B) {x endpoint : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 S x endpoint)
    (hmin : ajV path) (kB : 0 < tau) (b18 : tau ≤ S)
    (hS : S ≤ wO (p.i + 1))
    (ajC : tau + a60 B (p.r (Fin.last p.i)) ≤ wO (p.i + 1))
    (hfloor : ∀ s ∈ Icc 0 S,
      -6 ≤ afA R.geometry.toacL.wC (path.curve s))
    (tO : ag5 R.geometry.toacL path ≤ 3 * Real.sqrt S)
    (aR4 : T - tau ∈ abg O ∩ auk p.i)
    (htime : ∀ s ∈ Icc (-a60 B (p.r (Fin.last p.i))) 0,
      (T - tau) + s / 1 ∈ R.history.generalized.interval)
    (bvo : T - tau ∈ R.history.generalized.interval)
    (y0 : (R.history.generalized.slice (T - tau)).carrier)
    (x0 : (F.slice (T - tau)).carrier)
    (hx0 : R.history.history.forward (T - tau) bvo y0 = x0)
    (hpoint : path.curve tau = (⟨T - tau, y0⟩ : R.geometry.toacL.Point))
    (mo : ¬ auT F (T - tau) x0)
    (e : rJ F (F.slice (T - tau)) (T - tau) 1
      (Icc (-cTP B (p.r (Fin.last p.i))) 0)
      ((F.metric (T - tau)).ball x0 (p.r (Fin.last p.i) / (8 * B))))
    (hbase : ∀ h y, y ∈ (F.metric (T - tau)).ball x0 (p.r (Fin.last p.i) / (8 * B)) →
      HEq (e.forward 0 h y) y)
    (hscalar : ∀ s hs y,
      y ∈ (F.metric (T - tau)).ball x0 (p.r (Fin.last p.i) / (8 * B)) →
      (F.connection ((T - tau) + s / 1)).aF (e.forward s hs y) ≤
        4 * (p.r (Fin.last p.i))⁻¹ ^ 2)
    (hRm : ∀ s hs y,
      y ∈ (F.metric (T - tau)).ball x0 (p.r (Fin.last p.i) / (8 * B)) →
      (F.connection ((T - tau) + s / 1)).iQ (e.forward s hs y) ≤
        52 * (p.r (Fin.last p.i))⁻¹ ^ 2) :
    ∃ A : Set (R.geometry.toacL.slices
        (T - (tau + a60 B (p.r (Fin.last p.i))))).Point,
      IsOpen A ∧ A.Nonempty ∧
      ENNReal.ofReal (p.kappa (Fin.last p.i) *
        bJB B (p.r (Fin.last p.i)) ^ 3 / 8) ≤
        m7 (R.geometry.toacL.slices
          (T - (tau + a60 B (p.r (Fin.last p.i))))).abN A ∧
      ∀ q ∈ closure A, ∃ comparison : zH R.geometry.toacL T 0
          (tau + a60 B (p.r (Fin.last p.i))) x q.val,
        ag5 R.geometry.toacL comparison < aPZ p / 2 := by
  let r := p.r (Fin.last p.i)
  let d := a60 B r
  let rho := bJB B r
  let duration := cTP B r
  let U : TopologicalSpace.Opens (F.slice (T - tau)).carrier :=
    ⟨(F.metric (T - tau)).ball x0 (r / (8 * B)), M04.bcl _ _ _⟩
  have hr : 0 < r := p.r_pos _
  have hd : 0 < d := fYp hB hr
  have jD : 0 < rho := jUL hB hr
  have a1V : d < duration := ixo hB hr
  let J : mO := ⟨Icc (-d) 0, ordConnected_Icc,
    ⟨-d, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩⟩
  have hJ : J.domain = Icc (-d) 0 := rfl
  have hzero : 0 ∈ J.domain := ⟨by linarith, le_rfl⟩
  have hleft : -d ∈ J.domain := ⟨le_rfl, by linarith⟩
  have hsub : J.domain ⊆ Icc (-duration) 0 := Icc_subset_Icc_left (by linarith)
  obtain ⟨lifted, yI, bEK⟩ :=
    ymb R hd a1V hJ (U := U) e htime
  have hI : (ap5 (T - tau) 1 lifted.iO J).domain ⊆
      R.history.generalized.interval := by
    rintro _ ⟨s, hs, rfl⟩
    exact htime s hs
  have d7 (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : Qi (𝓡 3) z.val) :
      lifted.abL s hs z.val v v ≤ 2 * (F.metric (T - tau)).inner z.val v v := by
    rw [bEK s hs z.val z.property v v]
    have cQ : 6 * (52 * r⁻¹ ^ 2) * (-s) ≤ 1 / 2 := by
      apply le_trans _ (pZN hB hr)
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)
    simpa only [rJ.abL, one_mul] using
      (gHY P44 ab5 e U.isOpen hbase z.property v
        (hsub hs) cQ (fun t ht => hRm t ht z.val z.property)).2
  have ymA (s : ℝ) (hs : s ∈ J.domain) (z : U) :
      afA R.geometry.toacL.wC
        (lifted.aaF s hs z.val) ≤ 4 * r⁻¹ ^ 2 := by
    rw [ymc P R lifted s hs (htime s hs) z,
      yI s hs z.val z.property]
    exact hscalar s (hsub hs) z.val z.property
  obtain ⟨l9P, hAopen, hAcompact, iA9, ymB⟩ :=
    ymo P44 p old ab5 aR4 x0 mo hB e hbase hRm
  let iBa := e.forward (-d) l9P '' (F.metric (T - tau)).ball x0 rho
  obtain ⟨A, hA, _, _, hclosure, z9⟩ :=
    ymh P R (htime (-d) hleft) hAopen hAcompact iA9
  have l9Q : ENNReal.ofReal (p.kappa (Fin.last p.i) * rho ^ 3 / 8) ≤
      m7 (R.geometry.toacL.slices ((T - tau) + -d / 1)).abN
        A := by
    rw [z9]
    exact ymB
  have hne : A.Nonempty := by
    by_contra hn
    have hempty : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [hempty, measure_empty] at l9Q
    have aaS := p.aqS (Fin.last p.i)
    have hpos : 0 < ENNReal.ofReal (p.kappa (Fin.last p.i) * rho ^ 3 / 8) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (not_le_of_gt hpos) l9Q
  have adr : closure ((F.metric (T - tau)).ball x0 rho) ⊆ U := by
    have kF := M04.dA9 (F.metric (T - tau)) x0
      (by positivity : 0 < 2 * rho)
    rw [show 2 * rho / 2 = rho by ring] at kF
    intro z hz
    exact (kF hz).trans_le
      (ENNReal.ofReal_le_ofReal (l9N hB hr).le)
  have ymC : Qe (closure ((F.metric (T - tau)).ball x0 rho)) :=
    (F.aLV (T - tau) (O.adn aR4.1)).of_isClosed_subset
      isClosed_closure (subset_univ _)
  let chart := rH.aWD e U.isOpen (-d) l9P
  have pZP := chart.toOpenPartialHomeomorph.eTH
    ymC adr
  change e.forward (-d) l9P '' closure ((F.metric (T - tau)).ball x0 rho) =
    closure iBa at pZP
  have cZp : T - (tau + d) = (T - tau) + -d / 1 := by ring
  change ∃ A : Set (R.geometry.toacL.slices (T - (tau + d))).Point, _
  rw [cZp]
  refine ⟨A, hA, hne, l9Q, ?_⟩
  intro q hq
  have jYG := mem_image_of_mem
    (R.history.history.forward ((T - tau) + -d / 1) (htime (-d) hleft) ∘
      (R.geometry.ag2 ((T - tau) + -d / 1)).identification.symm) hq
  rw [hclosure, ← pZP] at jYG
  obtain ⟨z, hz, lVB⟩ := jYG
  obtain ⟨alpha, erx, f0d, aal, ymD, ymE⟩ :=
    ymn (F.metric (T - tau)) x0 jD hz
  have hsource : MapsTo alpha (Icc (0 : ℝ) 1) U := by
    intro s hs
    exact (ymD hs).trans_le
      (ENNReal.ofReal_le_ofReal (l9N hB hr).le)
  obtain ⟨beta, aam, l9G, edt, iu0, l9H⟩ :=
    ymF R.geometry kB hd jD.le hJ lifted hI
      (F.metric (T - tau)) d7 ymA alpha aal hsource ymE
  have jYH : x0 ∈ U := erx ▸ hsource ⟨le_rfl, zero_le_one⟩
  have hjoin : beta (Real.sqrt tau) = path.curve tau := by
    rw [edt hzero, erx, hpoint]
    have b0T := yI 0 hzero x0 jYH
    have ymG : HEq
        (R.history.history.forward ((T - tau) + 0 / 1) (htime 0 hzero)
          (lifted.forward 0 hzero x0)) x0 :=
      b0T.heq.trans (hbase (hsub hzero) x0 jYH)
    change (⟨(T - tau) + 0 / 1, lifted.forward 0 hzero x0⟩ :
      R.history.generalized.point) = ⟨T - tau, y0⟩
    exact ymy R (htime 0 hzero) bvo
      (lifted.forward 0 hzero x0) y0 (by ring) (ymG.trans hx0.symm.heq)
  have j6 : beta (Real.sqrt (tau + d)) = q.val := by
    rw [iu0 hleft, f0d]
    apply ymz R (htime (-d) hleft) q
    exact (yI (-d) hleft z (adr hz)).trans lVB
  obtain ⟨LG⟩ := P.m14.conclusion _ _ _ R.geometry.toacL
  have mK := ylS P.m12 LG p hB path hmin
    kB b18 hS ajC hfloor tO beta aam l9G hjoin l9H
  rw [j6] at mK
  exact mK
end PoincareMT.Proofs.wI
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology InnerProductSpace
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.aho.byV
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem x1P (v w : E) :
    b65.inner 0 v w = ⟪v, w⟫_ℝ := by
  change (16 / (‖(0 : E)‖ ^ 2 + 4) ^ 2) * ⟪v, w⟫_ℝ = ⟪v, w⟫_ℝ
  norm_num
theorem x1Q
    {X : Type*} [Qb X] [T2Space X] [CompactSpace X]
    [Qj E X] [IsManifold (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} (D : aO g)
    (hsec : ∀ (x : X) (v w : Qi (𝓡 3) x),
      aO.afl g x v w → D.oH x v w = 1)
    (x : X) :
    ∃ (U : Set E) (f : E → X), IsOpen U ∧ (0 : E) ∈ U ∧ f 0 = x ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U ∧
      (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible) ∧
      ∀ y ∈ U, ∀ v w : E,
        b65.inner y v w = g.inner (f y)
          (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
  let q : ajl 3 := ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩
  have hsec' (y : X) (v w : Qi (𝓡 3) y)
      (hn : g.inner y v v * g.inner y w w - (g.inner y v w) ^ 2 ≠ 0) :
      D.oH y v w = 1 :=
    D.cOk y 1
      (fun a b haa hbb hab => hsec y a b ⟨haa, hbb, hab⟩) v w hn
  obtain ⟨F, hq, hFx, hF, _, hFm⟩ := akh.jfU
    (ady 3) g (ady 3).abj D
    emZ hsec' q x
  let c := chartAt E q
  let f := F ∘ c.symm
  let U : Set E := c.symm ⁻¹' F.source
  have hU : IsOpen U := F.open_source.preimage (cer q).continuous
  have hzero : (0 : E) ∈ U := by
    simpa only [U, mem_preimage, c, a9O] using hq
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U :=
    hF.comp (cer q).contMDiffOn (fun _ hy => hy)
  have hfm (y : E) (hy : y ∈ U) (v w : E) :
      b65.inner y v w = g.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    have hder := mfderiv_comp y
      ((hF.contMDiffAt (F.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      ((cer q y).mdifferentiableAt (by simp))
    change _ = g.inner (F (c.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (F ∘ c.symm) y v)
      (mfderiv (𝓡 3) (𝓡 3) (F ∘ c.symm) y w)
    rw [hder]
    have hs : b65.inner y v w = (ady 3).inner
        (c.symm y) (mfderiv (𝓡 3) (𝓡 3) c.symm y v)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y w) :=
      (cOo q y v w).symm
    exact hs.trans (hFm _ hy _ _)
  have hinv (y : E) (hy : y ∈ U) : (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := by
    have hb := b65.aXJ g y
      (fun u v => (hfm y hy u v).symm)
    let : FiniteDimensional ℝ (Qi (𝓡 3) y) :=
      VectorBundle.finiteDimensional ℝ E (Qi (𝓡 3) : E → Type _) _
    let : FiniteDimensional ℝ (Qi (𝓡 3) (f y)) :=
      VectorBundle.finiteDimensional ℝ E (Qi (𝓡 3) : X → Type _) _
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv (𝓡 3) (𝓡 3) f y).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  refine ⟨U, f, hU, hzero, ?_, hf, hinv, hfm⟩
  simpa only [f, Function.comp_apply, c, a9O] using hFx
end PoincareMT.aho.byV
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qj (Qf ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x0L
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ≠ T) (x : H.aej g9)
    (v w : Qi (𝓡 3) x) :
    (H.cTD g9 t).abj.e4 x v w =
      (H.reference.flow.connection t).e4 (x : M) v w := by
  have h := (H.cTD g9 t).abj.bgB
    (H.reference.flow.connection t) (f := Subtype.val) isOpen_univ
    ((Poincare.auM (𝓡 3) (H.aej g9)).contMDiff.contMDiffOn)
    (fun y _ a b => by
      rw [Poincare.Geometry.Manifold.ahV.a6g]
      exact H.dqZ g9 ht y a b)
    (mem_univ x) v w
  simp only [Poincare.Geometry.Manifold.ahV.a6g] at h
  exact h
def am8 (H : zX F T M)
    (g9 : kD.{u}) :
    bY 3 (H.aej g9) (Ioc H.reference.kQ T) where
  metric := H.cTD g9
  connection t := (H.cTD g9 t).abj
  interval := ordConnected_Ioc
  nontrivial := ⟨(2 * H.reference.kQ + T) / 3,
    ⟨by linarith [H.reference.ag9], by linarith [H.reference.ag9]⟩,
    T, ⟨H.reference.ag9, le_rfl⟩, by linarith [H.reference.ag9]⟩
  smooth := H.x0M g9
  equation t ht x v w := by
    by_cases h : t = T
    · subst t
      have asq : (H.cTD g9 T).abj.e4 x v w =
          (H.agV g9).e4 x v w :=
        congrArg (fun g : RiemannianMetric 3 (H.aej g9) =>
          g.abj.e4 x v w) (H.fZh g9)
      rw [asq]
      exact H.x0N g9 x v w
    · rw [H.x0L g9 h]
      exact (H.l4X g9
        ⟨ht.1, lt_of_le_of_ne ht.2 h⟩ x v w).hasDerivWithinAt
theorem jWv
    (H : zX F T M) (g9 : kD.{u}) :
    (H.am8 g9).metric T = H.awp g9 :=
  H.fZh g9
theorem pSs
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t < T) :
    (H.am8 g9).metric t =
      (H.reference.flow.cAk (H.aej g9)).metric t :=
  H.jWw g9 (ne_of_lt ht)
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
variable {M : Type u} [Qb M]
  [Qj (Qf ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
abbrev bQe (H : zX F T M)
    (g9 : kD.{u}) :=
  Σ t : ℝ, (H.aYf g9 t).slice.carrier
theorem l57 (_H : zX F T M) (p : F.point) :
    p.1 ∈ F.interval :=
  (F.aXf p.1).mp ⟨p.2⟩
theorem l6f (H : zX F T M) (p : F.point) :
    p.1 ≠ T := by
  intro ht
  exact H.eVx (ht ▸ H.l57 p)
def bQd (H : zX F T M)
    (g9 : kD.{u}) (p : F.point) : H.bQe g9 :=
  ⟨p.1, H.bA7 g9 (H.l6f p) p.2⟩
@[simp] theorem pUc (H : zX F T M)
    (g9 : kD.{u}) (p : F.point) :
    (H.bQd g9 p).1 = p.1 := rfl
theorem gJo (H : zX F T M)
    (g9 : kD.{u}) {t : ℝ} (ht : t ≠ T)
    (x : (F.slice t).carrier) :
    H.bQd g9 ⟨t, x⟩ = ⟨t, H.bA7 g9 ht x⟩ := rfl
theorem gJu (H : zX F T M)
    (g9 : kD.{u}) : Injective (H.bQd g9) := by
  rintro ⟨t, x⟩ ⟨s, y⟩ hxy
  have hts : t = s := congrArg Sigma.fst hxy
  subst s
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    exact (H.bA7 g9 (H.l6f ⟨t, x⟩)).injective
      (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)
theorem x7P (H : zX F T M)
    (g9 : kD.{u}) :
    range (H.bQd g9) = {p : H.bQe g9 | p.1 ∈ F.interval} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact H.l57 q
  · intro hp
    have ht : p.1 ≠ T := fun ht => H.eVx (ht ▸ hp)
    refine ⟨⟨p.1, (H.bA7 g9 ht).symm p.2⟩, ?_⟩
    rw [H.gJo g9 ht]
    exact Sigma.ext rfl (heq_of_eq ((H.bA7 g9 ht).apply_symm_apply p.2))
theorem jW2 (H : zX F T M)
    (g9 : kD.{u}) (p : H.bQe g9) :
    p ∈ range (H.bQd g9) ↔ p.1 ≠ T := by
  constructor
  · rintro ⟨q, rfl⟩
    exact H.l6f q
  · intro ht
    refine ⟨⟨p.1, (H.bA7 g9 ht).symm p.2⟩, ?_⟩
    rw [H.gJo g9 ht]
    exact Sigma.ext rfl (heq_of_eq ((H.bA7 g9 ht).apply_symm_apply p.2))
def bQg (H : zX F T M)
    (g9 : kD.{u})
    (p : Ioc H.reference.kQ T × H.aej g9) : H.bQe g9 :=
  if ht : (p.1 : ℝ) = T then
    ⟨T, (H.aQH g9).symm p.2⟩
  else
    H.bQd g9
      ⟨p.1, H.reference.forward p.1 ⟨p.1.property.1.le, lt_of_le_of_ne p.1.property.2 ht⟩ p.2⟩
@[simp] theorem jW0 (H : zX F T M)
    (g9 : kD.{u})
    (p : Ioc H.reference.kQ T × H.aej g9) :
    (H.bQg g9 p).1 = (p.1 : ℝ) := by
  unfold bQg
  split_ifs with ht
  · exact ht.symm
  · rfl
theorem fZq (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T)
    (hlt : t < T) (x : H.aej g9) :
    H.bQg g9 (⟨t, ht⟩, x) =
      H.bQd g9 ⟨t, H.reference.forward t ⟨ht.1.le, hlt⟩ x⟩ := by
  simp only [bQg, dif_neg hlt.ne]
@[simp] theorem gJt (H : zX F T M)
    (g9 : kD.{u}) (x : H.aej g9) :
    H.bQg g9 (⟨T, ⟨H.reference.ag9, le_rfl⟩⟩, x) =
      ⟨T, (H.aQH g9).symm x⟩ := by
  simp [bQg]
theorem l6e (H : zX F T M)
    (g9 : kD.{u}) : Injective (H.bQg g9) := by
  rintro ⟨⟨t, ht⟩, x⟩ ⟨⟨s, hs⟩, y⟩ hxy
  have hts : t = s := by
    have h := congrArg Sigma.fst hxy
    simpa only [jW0] using h
  subst s
  apply Prod.ext
  · rfl
  change x = y
  by_cases hT : t = T
  · subst t
    rw [H.gJt g9, H.gJt g9] at hxy
    exact (H.aQH g9).symm.injective
      (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)
  · have hlt : t < T := lt_of_le_of_ne ht.2 hT
    rw [H.fZq g9 t ht hlt,
      H.fZq g9 t hs hlt] at hxy
    have x7S := H.gJu g9 hxy
    exact Subtype.ext ((H.reference.az5 t ⟨ht.1.le, hlt⟩).injective
      (eq_of_heq (Sigma.mk.inj_iff.mp x7S).2))
theorem jW1 (H : zX F T M)
    (g9 : kD.{u}) (p : H.bQe g9) :
    p ∈ range (H.bQd g9) ∨ p ∈ range (H.bQg g9) := by
  rcases p with ⟨t, x⟩
  by_cases ht : t = T
  · subst t
    right
    refine ⟨(⟨T, ⟨H.reference.ag9, le_rfl⟩⟩, H.aQH g9 x), ?_⟩
    rw [H.gJt g9]
    exact Sigma.ext rfl (heq_of_eq ((H.aQH g9).symm_apply_apply x))
  · left
    refine ⟨⟨t, (H.bA7 g9 ht).symm x⟩, ?_⟩
    rw [H.gJo g9 ht]
    exact Sigma.ext rfl (heq_of_eq ((H.bA7 g9 ht).apply_symm_apply x))
theorem x7R (H : zX F T M)
    (g9 : kD.{u}) :
    range (H.bQd g9) ∪ range (H.bQg g9) = univ := by
  exact eq_univ_of_forall (H.jW1 g9)
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT
theorem uO.l55
    (F : uO.{u}) (b : F.alS) :
    (F.box b).interval ⊆ F.interval := by
  obtain ⟨U, _, hU⟩ := (F.box b).bi9
  rw [hU]
  exact inter_subset_left
namespace zX
variable {M : Type u} [Qb M]
  [Qj (Qf ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem eV1 (H : zX F T M)
    (b : F.alS) {t : ℝ} (ht : t ∈ (F.box b).interval) : t ≠ T := by
  intro h
  exact H.eVx (h ▸ F.l55 b ht)
theorem x7w (H : zX F T M)
    (g9 : kD.{u}) (b : F.alS) :
    ∃ U : Set ℝ, IsOpen U ∧
      (F.box b).interval = H.cTH g9 ∩ U := by
  obtain ⟨U, hU, heq⟩ := (F.box b).bi9
  refine ⟨U ∩ Iio T, hU.inter isOpen_Iio, ?_⟩
  ext t
  rw [heq]
  constructor
  · intro ht
    exact ⟨H.jWY g9 ht.1, ht.2,
      (H.dFp ht.1).2⟩
  · rintro ⟨ht, hU, hT⟩
    refine ⟨?_, hU⟩
    rcases H.l56 g9 ht with ht | ht
    · exact ht
    · exact (hT.ne ht).elim
def fon (H : zX F T M)
    (g9 : kD.{u}) (b : F.alS) :
    c0H
      (fun t => (H.aYf g9 t).slice)
      (fun t => (H.aYf g9 t).metric)
      (H.cTH g9) where
  carrier := (F.box b).carrier
  interval := (F.box b).interval
  bi9 := H.x7w g9 b
  flow := (F.box b).flow
  forward := fun t ht =>
    H.bA7 g9 (H.eV1 b ht) ∘ (F.box b).forward t ht
  inverse := fun t ht =>
    (F.box b).inverse t ht ∘ (H.bA7 g9 (H.eV1 b ht)).symm
  az5 := fun t ht =>
    (H.bA7 g9 (H.eV1 b ht)).isOpenEmbedding.comp
      ((F.box b).az5 t ht)
  aa6 := fun t ht =>
    (H.izW g9 (H.eV1 b ht)).comp
      ((F.box b).aa6 t ht)
  yF := by
    intro t ht
    apply ((F.box b).yF t ht).comp
      (H.l53 g9
        (H.eV1 b ht)).contMDiffOn
    rintro z ⟨x, rfl⟩
    exact ⟨x, by simp only [Function.comp_apply, Homeomorph.symm_apply_apply]⟩
  tA := by
    intro t ht x
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using
      (F.box b).tA t ht x
  z7 := by
    intro t ht z hz
    rcases hz with ⟨x, rfl⟩
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply,
      (F.box b).tA t ht x]
  amg := by
    intro t ht x v w
    rw [mfderiv_comp x
      ((H.izW g9
        (H.eV1 b ht)).mdifferentiable (by simp) _)
      (((F.box b).aa6 t ht).mdifferentiable (by simp) x)]
    exact (H.l54 g9 (H.eV1 b ht)
      ((F.box b).forward t ht x)
      (mfderiv (𝓡 3) (𝓡 3) ((F.box b).forward t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) ((F.box b).forward t ht) x w)).trans
        ((F.box b).amg t ht x v w)
@[simp] theorem afkR (H : zX F T M)
    (g9 : kD.{u}) (b : F.alS) :
    (H.fon g9 b).carrier = (F.box b).carrier := rfl
@[simp] theorem afkS (H : zX F T M)
    (g9 : kD.{u}) (b : F.alS) :
    (H.fon g9 b).interval = (F.box b).interval := rfl
@[simp] theorem afkT (H : zX F T M)
    (g9 : kD.{u}) (b : F.alS) :
    (H.fon g9 b).flow = (F.box b).flow := rfl
end zX
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.aho.aXs
theorem x7l
    {M : Type u} [Qb M]
    [Qj (Qf ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {F : uO.{u}} {T : ℝ}
    (R : a5T F T M) {G K : aXs.{u}}
    (h : G = K) (i : K.slice.carrier → M)
    (abE : ecP R K.metric i) :
    ecP R G.metric (i ∘ cCF h) := by
  subst K
  exact abE
end PoincareMT.aho.aXs
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qj (Qf ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def eVZ (H : zX F T M)
    (g9 : kD.{u}) :
    (H.aYf g9 T).slice.carrier → M :=
  Subtype.val ∘ H.aQH g9
theorem x67 (H : zX F T M)
    (g9 : kD.{u}) :
    range (H.eVZ g9) = H.reference.anV := by
  rw [eVZ, range_comp, (H.aQH g9).surjective.range_eq,
    image_univ]
  exact Subtype.range_val
theorem x68 (H : zX F T M)
    (g9 : kD.{u}) :
    Topology.IsOpenEmbedding (H.eVZ g9) :=
  (H.aej g9).isOpen.isOpenEmbedding_subtypeVal.comp
    (H.aQH g9).isOpenEmbedding
theorem x69 (H : zX F T M)
    (g9 : kD.{u}) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.eVZ g9) :=
  contMDiff_subtype_val.comp (H.izN g9)
theorem x7a (H : zX F T M)
    (g9 : kD.{u})
    (x : (H.aYf g9 T).slice.carrier) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (H.eVZ g9) x) := by
  rw [eVZ, mfderiv_comp x
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    ((H.izN g9).mdifferentiable (by simp) x),
    Poincare.Geometry.Manifold.ahV.a6g]
  exact H.x7m g9 x
theorem x7b
    (H : zX F T M) (g9 : kD.{u}) :
    ecP H.reference (H.aYf g9 T).metric
      (H.eVZ g9) :=
  aho.aXs.x7l H.reference
    (G := H.aYf g9 T) (K := H.izU g9)
    (H.edb g9) Subtype.val
    (H.x05 g9)
theorem x66
    (H : zX F T M) (g9 : kD.{u}) :
    (∃ L : ℝ, ∀ x, L ≤ (H.aYf g9 T).connection.aF x) ∧
      ∀ K : Set ℝ, Qe K →
        Qe ((H.aYf g9 T).connection.aF ⁻¹' K) := by
  obtain ⟨⟨L, hL⟩, kZ⟩ := H.x1h g9
  constructor
  · refine ⟨L, fun x => ?_⟩
    rw [← H.jWV g9 x]
    exact hL _
  · intro K hK
    have heq : (H.aYf g9 T).connection.aF ⁻¹' K =
        (H.aQH g9) ⁻¹'
          ((H.agV g9).aF ⁻¹' K) := by
      ext x
      simp only [mem_preimage, H.jWV g9 x]
    rw [heq]
    exact (H.aQH g9).isCompact_preimage.mpr (kZ K hK)
end PoincareMT.zX
namespace PoincareMT.aho
def x7k {F : uO.{u}} {T : ℝ}
    (E : awo F T) (x : (E.extended.slice T).carrier) :
    aRs E where
  basepoint := x
  component := connectedComponent x
  arX := rfl
  xRs y hy := by
    let _ : Qh (E.extended.slice T).carrier :=
      ChartedSpace.locallyPathConnectedSpace (Qf ℝ (Fin 3)) _
    have hp : IsPathConnected (connectedComponent x) := by
      rw [← pathComponent_eq_connectedComponent]
      exact isPathConnected_pathComponent
    obtain ⟨γ, hγ⟩ := hp.joinedIn x mem_connectedComponent y hy
    exact ⟨γ, fun z ⟨s, hs⟩ => hs ▸ hγ s⟩
end PoincareMT.aho
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
theorem jRk (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ epsilon C : ℝ, 0 < epsilon → epsilon ≤ delta → 0 < C →
        ∀ (g₀ : k5) (E : agj g₀)
          (t : ℕ → ℝ) (x : ℕ → cZ)
          (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
          (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k))
            atTop atTop),
          (∀ k, esK
            ((afJ P E t x ht hR).flow k) epsilon C
            ((afJ P E t x ht hR).base k).1
            ((afJ P E t x ht hR).base k).2) →
          ∃ kappa : ℝ, 0 < kappa ∧
            ∃ L : ab9 (afJ P E t x ht hR)
              (acV ⊤),
              Nonempty (cS4 L.limit kappa) := by
  obtain ⟨delta, A, hdelta, hA, hbounds⟩ := pyZ P
  obtain ⟨l8, aIk, _, eaA⟩ := P.iqg
  refine ⟨min delta l8, lt_min hdelta aIk, ?_⟩
  intro epsilon C he ia4 hC g₀ E t x ht hR ae8
  obtain ⟨N⟩ := E.cSE
  let S := afJ P E t x ht hR
  have bWZ : epsilon ≤ delta := ia4.trans (min_le_left _ _)
  have H : cS5 S epsilon C N.kappa N.radius 1 ⊤ := by
    refine {
      epsilon_pos := he
      C_pos := hC
      aqS := N.aqS
      radius_pos := N.radius_pos
      branch := fun _ => Or.inr (w59 P E)
      canonical := fun k => (ae8 k).oOR
      awW := max A C
      bGd := hA.trans_le (le_max_left _ _)
      lM6_bound := ?_
      dp1 := ?_
      bXL := w6a P E t x ht hR
      asd_at_zero := fun B _ =>
        w6b P E t x ht hR N B
      cJD := zero_lt_one
      eTU := w6c P E t x ht hR zero_le_one
      cSP := ENNReal.zero_lt_top
      aHW := fun T _ _ B _ => w6d P E t x ht hR N B T
    }
    · intro k s hs hst y tW v hv
      obtain ⟨adX⟩ := ae8 k s hs hst y tW
      exact (hbounds epsilon C bWZ E.atlas g₀ E.flow s y adX).1 v hv
    · intro k b s hs hst y tW
      have hscalar := scalar_eq P E.flow.base.flow hs y
      have b8Y : 4 * S.scale k ≤ (aNe E.flow.base.flow).scalar
          ⟨s, (ase hs).symm y⟩ := tW.trans_eq hscalar.symm
      obtain ⟨adX⟩ := ae8 k s hs hst ((ase hs).symm y) b8Y
      exact ⟨_, P.curvature.ay4 3 cZ _ E.flow.base.flow s hs y,
        (hbounds epsilon C bWZ E.atlas g₀ E.flow s
          ((ase hs).symm y) adX).2⟩
  obtain ⟨L⟩ := eaA S epsilon C N.kappa N.radius 1 ⊤
    (ia4.trans (min_le_right _ _)) H
  exact ⟨N.kappa, N.aqS, L.convergence, L.fU1 rfl⟩
end PoincareMT.lN.aiF
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem j7G
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    {P : amr (M.v : E3) (fun p => M.D (f p)) g}
    {p : S2} {e : Qa E2 S2}
    (data : ayn M P p e)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (K : Set E2) (χ : Real → Real)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (hK : Qe K)
    (hfix : ∀ t z x, x ∉ K → Φ t z x = x)
    (hχ : ContDiff Real ∞ χ)
    (awy : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
      data.toalJ.awq i ∩ data.toalJ.aqh) :
    ∀ H₁ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, H₁ y = ayP Φ (χ (y 2)) y) →
      ∃ H₂ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        EqOn H₂ id data.toalJ.aqh ∧
        ∀ i, H₂ '' (H₁ '' data.toalJ.C i) =
          data.toalJ.awq i := by
  intro H₁ hH₁
  obtain ⟨_, _, H₂, _, sW, adJ⟩ :=
    Saddle.af4.Closing.zMA data hg Φ hzero hΦ
      hΦinv χ hχ H₁ hH₁ awy apm ae0
  exact ⟨H₂, sW, adJ⟩
end Poincare.Manifold.kG.ahp
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.aaU
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem abfO
    (L : Submodule ℤ V2) {α : Type*}
    {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
    {h : Qa (V1 × V2) V3}
    (retained : aQR (Fin 1) (Fin 2) L e h)
    {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → aIU L retained}
    {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
    {s0 st : Stage (fun _ : Unit ↦ (aIU L retained).openPartialHomeomorphSubtypeCoe
      (b7R L retained)) S f r C}
    (hS : S.space = source) (hSf : S.faces.Finite)
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    (ae5 : ∀ x ∈ Rim, (f x : V3) = h (coordinates x))
    (he : j3 (fun _ : Unit ↦ (aIU L retained).openPartialHomeomorphSubtypeCoe
      (b7R L retained)) (aNW L retained))
    (hreach : Reaches s0 st)
    (j : (V1 × V2) → st.Carrier)
    (hj : e5 st.charts j S.space)
    (hji : IsEmbedding (fun x : S.space ↦ j x))
    (hjR : MapsTo j S.space (st.projection ⁻¹' aNW L retained))
    (kZ : ∀ x ∈ S.space,
      j x ∈ frontier (st.projection ⁻¹' aNW L retained) ↔ x ∈ Rim)
    (oL : ∀ (b : Bool) (u : sphere (0 : V2) 1),
      j (endpoint b, u) = st.aRB hS b u) :
    ∃ k : (V1 × V2) → s0.Carrier, e5 s0.charts k S.space ∧
      IsEmbedding (fun x : S.space ↦ k x) ∧
      MapsTo k S.space (s0.projection ⁻¹' aNW L retained) ∧
      (∀ x ∈ S.space,
        k x ∈ frontier (s0.projection ⁻¹' aNW L retained) ↔ x ∈ Rim) ∧
      ∀ (b : Bool) (u : sphere (0 : V2) 1),
        k (endpoint b, u) = s0.aRB hS b u := by
  have hinj := mTs L retained hsource ae5
  have hdis := q4K L retained hsource ae5
  refine q1b (rel := fun a b ↦ Nonempty (Step a b))
    (P := fun s ↦ ∃ k : (V1 × V2) → s.Carrier,
      e5 s.charts k S.space ∧
      IsEmbedding (fun x : S.space ↦ k x) ∧
      MapsTo k S.space (s.projection ⁻¹' aNW L retained) ∧
      (∀ x ∈ S.space,
        k x ∈ frontier (s.projection ⁻¹' aNW L retained) ↔ x ∈ Rim) ∧
      ∀ (b : Bool) (u : sphere (0 : V2) 1),
        k (endpoint b, u) = s.aRB hS b u)
    ?_ hreach ⟨j, hj, hji, hjR, kZ, oL⟩
  rintro a b ⟨step⟩ ⟨upper, hu, hui, huR, hup, huw⟩
  exact abfQ L retained a b step hS hSf ae5 he
    hu hui huR hup huw hinj hdis
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 1 (1 / 8 : ℝ)
theorem aa3m
    {R : Set V3}
    (he : j3 (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    {j : V2 → V3}
    (hj : e5
      (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) j D2) :
    fF j D2 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (arl (ι := Fin 2))
  have h := e5.dIF he.compatible
    K hK (hKs ▸ hj) () (by intro x hx; trivial)
  change fF j K.space at h
  rwa [hKs] at h
theorem aa3n
    {R S : Set V3} (hR : Qe R)
    (he : j3 (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hS : S ⊆ frontier R) (gamma : Q2 ≃ₜ S) (kN : gamma.f8)
    (f : C(D2, R))
    (fq : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : V3) = (gamma x : V3)) :
    ∃ (T : Set V3) (c : Ann ≃ₜ T),
      T ⊆ frontier R ∧ S ⊆ T ∧ c.f8 ∧
      (∀ p : Ann, (c p : V3) ∈ S ↔ depth 1 p = 0) ∧
      ∃ (j : V2 → V3) (rim : C(Q2, T)),
        fF j D2 ∧ InjOn j D2 ∧ MapsTo j D2 R ∧
        (∀ x : Q2, j x = (rim x : V3)) ∧
        (∀ x : D2, j x ∈ frontier R ↔ (x : V2) ∈ Q2) ∧
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (acZ.map rim.continuous)) ≠ 1 ∧
        ∀ x : Q2, depth 1 (c.symm (rim x)) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8 : ℝ) := by
  obtain ⟨T, c, _, hTB, hST, hc, _, lP, F, O, U, _, _, _, _, _, hSF,
    hFT, hFB, aRc, _, ahb⟩ :=
    aa3o hR he hS gamma kN
  let e2p : C(Q2, F) := ⟨fun x ↦ ⟨gamma x, hSF (gamma x).property⟩,
    (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
  let u : C(F, T) := ⟨fun x ↦ ⟨x, hFT x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have anv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((acZ.map e2p.continuous).map u.continuous)) ≠ 1 := by
    have h := aa3p
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : 4 * (1 / 8 : ℝ) < 1)
      hST (Subset.rfl : T ⊆ T) c lP gamma (u.comp e2p) (fun _ ↦ rfl)
    exact h
  obtain ⟨j, e2q, hj, hi, hjR, hjb, hjp, hje⟩ :=
    f7w
      (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R he
      F hFB aRc f e2p fq u anv
  refine ⟨T, c, hTB, hST, hc, lP, j, u.comp e2q,
    aa3m he hj, ?_, hjR, hjb, hjp, hje, ?_⟩
  · intro x hx y hy hxy
    exact congrArg Subtype.val (hi.injective (show (fun x : D2 ↦ j x) ⟨x, hx⟩ =
      (fun x : D2 ↦ j x) ⟨y, hy⟩ from hxy))
  · intro x
    exact ahb (u (e2q x)) (e2q x).property
end PoincareMT.aY.dO
end
section
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "B" => frontier (aqr 1)
local notation "I" => Icc (0 : ℝ) 1
private theorem aaZq :
    ∃ Q : (B ×ˢ I : Set (P3 × ℝ)) ≃ₜ dYx.carrier,
      Q.f8 ∧ ∀ x, (Q x : V3 × ℝ).2 = (x : P3 × ℝ).2 := by
  have hpair : c8 P3 (aqr 1) B := by
    rw [fsS (Or.inl rfl)]
    exact eBN (Or.inl rfl)
  obtain ⟨C, hC, hCb⟩ := hpair.aXz
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : P3 ≃L[ℝ] V3)
  have hm (x : aqr 1) : (x : P3) ∈ B ↔ (C x : V3) ∈ Sphere := by
    simpa only [frontier_closedBall _ one_ne_zero] using hCb x
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  let D := C.aqz hpair.1 sphere_subset_closedBall hm
  have hD : D.f8 := hC.eBy
    hpair.1 sphere_subset_closedBall hm K hK hKs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have hI : (Homeomorph.refl I).f8 :=
    ⟨id, ⟨J, hJ, hJs, J.wY (ContinuousAffineMap.id ℝ ℝ)⟩,
      fun _ => rfl⟩
  exact ⟨_, hD.prod hI, fun _ => rfl⟩
theorem aaZr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U : Set X}
    (H : U ≃ₜ dYx.carrier) (σ : V3 × ℝ → X)
    (hσ : e5 e σ dYx.carrier)
    (aBp : ∀ z : dYx.carrier, σ z = (H.symm z : X)) :
    Qe U ∧ ∀ x : U, (x : X) ∈ frontier U ↔
      (H x : V3 × ℝ).2 ∈ ({0, 1} : Set ℝ) := by
  obtain ⟨Q, hQ, ht⟩ := aaZq
  obtain ⟨q, hq, abR⟩ := hQ
  obtain ⟨K, hK, hKs, q7⟩ := hq
  have hq' : fF q K.space := ⟨K, hK, rfl, q7⟩
  have hmaps : MapsTo q K.space dYx.carrier := by
    intro x hx
    rw [← abR ⟨x, hKs.subset hx⟩]
    exact (Q ⟨x, hKs.subset hx⟩).property
  have hs : e5 e (σ ∘ q) (B ×ˢ I) :=
    hKs ▸ hσ.afH K hK hq' hmaps
  let H0 := H.trans Q.symm
  have hval (z : (B ×ˢ I : Set (P3 × ℝ))) : (σ ∘ q) z = (H0.symm z : X) := by
    change σ (q z) = (H.symm (Q z) : X)
    rw [← abR z, aBp]
  obtain ⟨hU, hi, _⟩ := iNe H0 (σ ∘ q) hs hval
  refine ⟨hU, ?_⟩
  intro x
  have hσx : (σ ∘ q) (H0 x) = (x : X) :=
    (hval _).trans (congrArg Subtype.val (H0.symm_apply_apply x))
  have htime : (H0 x : P3 × ℝ).2 = (H x : V3 × ℝ).2 := by
    have ht' := ht (Q.symm (H x))
    rw [Q.apply_symm_apply] at ht'
    exact ht'.symm
  have hin := hi (H0 x)
  rw [hσx, htime] at hin
  rw [frontier, hU.isClosed.closure_eq]
  simp only [mem_sdiff, x.property, true_and, hin, mem_insert_iff, mem_singleton_iff]
  have hbounds := (H x).property.2
  constructor
  · intro hn
    rcases le_or_gt (H x : V3 × ℝ).2 0 with h | h
    · exact Or.inl (le_antisymm h hbounds.1)
    · exact Or.inr (le_antisymm hbounds.2 (le_of_not_gt (fun h' => hn ⟨h, h'⟩)))
  · rintro (h | h) <;> rw [h] <;> norm_num
theorem aaVK
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {U : Set X} {M : Set E}
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (G : U ≃ₜ M) (hG : ∀ x : U, (G x : E) = F x)
    (H : U ≃ₜ dYx.carrier) (σ : V3 × ℝ → X)
    (hσ : e5 e σ dYx.carrier)
    (aBp : ∀ z : dYx.carrier, σ z = (H.symm z : X)) :
    aE2 e F U := by
  obtain ⟨A, r, C, hA, hAS, hdis, ho, hC, hmark⟩ :=
    dYx.aaYz
  have htri := hC
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := htri
  have hcomp : fF (F ∘ σ) dYx.carrier :=
    hKs ▸ (hKs.symm ▸ hσ).aQN K hK hF
  let V := H.symm.trans G
  have hV : V.f8 := by
    refine ⟨F ∘ σ, hcomp, ?_⟩
    intro z
    exact (hG (H.symm z)).trans (congrArg F (aBp z).symm)
  refine aE2.f5z A r hA hAS hdis ho hF G hG
    (V.symm.trans C) (hV.symm.trans hC) ?_
  intro x
  have hv : V.symm (G x) = H x := by
    change H (G.symm (G x)) = H x
    rw [G.symm_apply_apply]
  change (x : X) ∈ frontier U ↔ (C (V.symm (G x)) : Fin 4 → ℝ) ∈ ⋃ b, r b
  rw [hv, ← hmark]
  exact (aaZr H σ hσ aBp).2 x
end PoincareMT.aY
end
section
open Set Geometry Geometry.aSp
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem aE2.aalU
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ : Bool → Type*} [∀ b, Finite (κ b)]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E}
    (R : Bool → Set X) (hR : ∀ b, IsCompact (R b))
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f (R false ∪ R true))
    (a r : ∀ b, κ b → Set V4)
    (ha : ∀ b j, c8 V3 (a b j) (r b j))
    (haS : ∀ b j, a b j ⊆ sphere)
    (hopen : ∀ b j, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a b j \ r b j)))
    (hdis : ∀ b, Pairwise fun j k => Disjoint (a b j) (a b k)) (i : ∀ b, κ b)
    (M : Bool → Set E) (G : ∀ b, R b ≃ₜ M b)
    (hG : ∀ b (x : R b), (G b x : E) = f x)
    (C : ∀ b, M b ≃ₜ (sphere \ ⋃ j, a b j \ r b j : Set V4))
    (hC : ∀ b, (C b).f8)
    {d q : Set X} (hqd : q ⊆ d)
    (hd : c8 (ℝ × ℝ) (f '' d) (f '' q))
    (kS : R false ∩ R true = d)
    (bza : ∀ b (x : R b), (x : X) ∈ d → (C b (G b x) : V4) ∈ r b (i b))
    (hout : ∀ b, ∃ x : R b, (C b (G b x) : V4) ∈ r b (i b) ∧ (x : X) ∉ d)
    (cW :
      let s : Bool → Set X := fun b => (Subtype.val : R b → X) ''
        ((fun x : R b => (C b (G b x) : V4)) ⁻¹' r b (i b))
      frontier (R false ∪ R true) =
        ((s false \ (d \ q)) ∪ (s true \ (d \ q))) ∪
        ⋃ (b : Bool) (j : {j : κ b // j ≠ i b}),
          (Subtype.val : R b → X) '' ((fun x : R b => (C b (G b x) : V4)) ⁻¹' r b j)) :
    aE2 e f (R false ∪ R true) := by
  let J := (b : Bool) × {j : κ b // j ≠ i b}
  let sX : ∀ b, κ b → Set X := fun b j => (Subtype.val : R b → X) ''
    ((fun x : R b => (C b (G b x) : V4)) ⁻¹' r b j)
  let sE : ∀ b, κ b → Set E := fun b j => (Subtype.val : M b → E) ''
    ((fun x : M b => (C b x : V4)) ⁻¹' r b j)
  have hRU (b : Bool) : R b ⊆ R false ∪ R true := by
    cases b; exact subset_union_left; exact subset_union_right
  have hdR (b : Bool) : d ⊆ R b := by
    cases b
    · exact fun _ hx => (kS.symm.subset hx).1
    · exact fun _ hx => (kS.symm.subset hx).2
  have hGi (b : Bool) (y : M b) : f ((G b).symm y) = y := by
    rw [←hG b ((G b).symm y),(G b).apply_symm_apply]
  have hMR (b : Bool) : M b = f '' R b := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨(G b).symm ⟨y,hy⟩,((G b).symm ⟨y,hy⟩).property,hGi b ⟨y,hy⟩⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hG b ⟨x,hx⟩ ▸ (G b ⟨x,hx⟩).property
  have kgP : M false ∩ M true = f '' d := by
    rw [hMR false,hMR true,←image_inter_on
      (fun _ hx _ hy hxy => hfi (hRU true hx) (hRU false hy) hxy),kS]
  have aaYj (b : Bool) (y : M b) (hy : (y : E) ∈ f '' d) :
      (C b y : V4) ∈ r b (i b) := by
    obtain ⟨z,hz,hzy⟩ := hy
    have hzx : z = ((G b).symm y : X) := hfi (hRU b (hdR b hz))
      (hRU b ((G b).symm y).property) (hzy.trans (hGi b y).symm)
    have h := bza b ((G b).symm y) (hzx ▸ hz)
    simpa only [(G b).apply_symm_apply] using h
  have iQn (b : Bool) : ∃ y : M b, (C b y : V4) ∈ r b (i b) ∧ (y : E) ∉ f '' d := by
    obtain ⟨x,hxr,hxd⟩ := hout b
    refine ⟨G b x,hxr,?_⟩
    rintro ⟨z,hz,hzx⟩
    have heq := hfi (hRU b (hdR b hz)) (hRU b x.property) (hzx.trans (hG b x))
    exact hxd (heq ▸ hz)
  obtain ⟨A,t,hAt,aSX,H,hH,o9,hmark⟩ := Set.aaYk
    M a r ha haS hopen hdis i C hC hd kgP aaYj iQn
  have hc (b : Bool) : ContinuousOn f (R b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := continuous_subtype_val.comp (G b).continuous
    convert h using 1
    funext x
    exact (hG b x).symm
  have hcU := (hc false).union_of_isClosed (hc true) (hR false).isClosed (hR true).isClosed
  let : CompactSpace (R false ∪ R true : Set X) := isCompact_iff_compactSpace.mp ((hR false).union (hR true))
  let U₀ : (R false ∪ R true : Set X) ≃ (f '' (R false ∪ R true)) :=
    Equiv.Set.imageOfInjOn f _ hfi
  have hU₀ : Continuous U₀ := hcU.domRestrict.subtype_mk _
  let U₁ := hU₀.homeoOfEquivCompactToT2 (f := U₀)
  have htarget : f '' (R false ∪ R true) = M false ∪ M true := by rw [image_union,←hMR,←hMR]
  let U := U₁.trans (Homeomorph.setCongr htarget)
  have gTo (x : (R false ∪ R true : Set X)) : (U x : E) = f x := rfl
  have himage (D : Set X) (hDU : D ⊆ R false ∪ R true)
      (x : (R false ∪ R true : Set X)) : (U x : E) ∈ f '' D ↔ (x : X) ∈ D := by
    rw [gTo]
    constructor
    · rintro ⟨y,hy,hyx⟩
      exact hfi (hDU hy) x.property hyx ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have ayf (b : Bool) (j : κ b) (x : (R false ∪ R true : Set X)) :
      (x : X) ∈ sX b j ↔ (U x : E) ∈ sE b j := by
    constructor
    · rintro ⟨y,hy,hyx⟩
      refine ⟨G b y,hy,?_⟩
      rw [hG,gTo,hyx]
    · rintro ⟨y,hy,hyx⟩
      let z := (G b).symm y
      have hzx : (z : X) = x := hfi (hRU b z.property) x.property
        ((hGi b y).trans (hyx.trans (gTo x)))
      refine ⟨z,?_,hzx⟩
      change (C b (G b ((G b).symm y)) : V4) ∈ r b j
      rwa [(G b).apply_symm_apply]
  apply aE2.f5z A t
    (fun j => (hAt j).1) (fun j => (hAt j).2.1) aSX (fun j => (hAt j).2.2)
    hf U gTo H hH
  intro x
  have hdx := himage d ((hdR false).trans (hRU false)) x
  have hqx := himage q (hqd.trans ((hdR false).trans (hRU false))) x
  have fDl : (x : X) ∈ (sX false (i false) \ (d \ q)) ∪ (sX true (i true) \ (d \ q)) ↔
      (H (U x) : V4) ∈ t none := by
    rw [←o9 (U x)]
    change ((x : X) ∈ sX false (i false) ∧ ¬ ((x : X) ∈ d ∧ (x : X) ∉ q)) ∨
      ((x : X) ∈ sX true (i true) ∧ ¬ ((x : X) ∈ d ∧ (x : X) ∉ q)) ↔ _
    rw [ayf false (i false) x,ayf true (i true) x,←hdx,←hqx]
    rfl
  change (x : X) ∈ frontier (R false ∪ R true) ↔ _
  rw [cW]
  constructor
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨none,fDl.mp hx⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨some ⟨b,j⟩,(hmark ⟨b,j⟩ (U x)).mp ((ayf b j x).mp hj)⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    cases j with
    | none => exact Or.inl (fDl.mpr hj)
    | some j =>
      exact Or.inr (mem_iUnion.mpr ⟨j.1,mem_iUnion.mpr ⟨j.2,
        (ayf j.1 j.2 x).mpr ((hmark j (U x)).mpr hj)⟩⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.qQ4
    {X : Type*} {κ : Type u} {ι E : Type*} [MetricSpace X] [Fintype κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R T U : Set X} (f : X → E)
    (c : aA6 e R κ)
    (hmax : ∀ (ν : Type u) [Fintype ν] (d : aA6 e R ν),
      ank e f d.carrier → Fintype.card ν ≤ Fintype.card κ)
    (sT : oG e T) (hT : T ⊆ interior c.carrier)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ (d : aA6 e R (Option κ)) (x : X),
      d.spheres = (fun i : Option κ => i.elim T c.spheres) ∧
      (∀ i,d.collar (some i) = c.collar i) ∧
      (∀ i b,d.ports (some i,b) = c.ports (i,b)) ∧
      d.carrier = c.carrier \ d.collar none ∧
      closure (d.collar none) ⊆ U ∩ interior c.carrier ∧
      x ∈ d.carrier ∧ aE2 e f (connectedComponentIn d.carrier x) ∧
      Nonempty (eBo e c.carrier T (d.collar none)
        (fun b => d.ports (none,b))) ∧
      ∀ (b : Bool) (A : Set X), adW e A (d.ports (none,b)) → A ⊆ d.carrier →
        ∃ A' : Set X, Nonempty (adW e A' T) ∧ A ⊆ interior A' ∧
          A' ⊆ A ∪ closure (d.collar none) ∧ A' ⊆ c.carrier := by
  classical
  obtain ⟨d,hS,hO,hB,o7,hclosed,z8,aE3⟩ :=
    c.aak8 sT hT hU hTU
  have hnot : ¬ ank e f d.carrier := by
    intro hd
    have h := hmax (Option κ) d hd
    simp only [Fintype.card_option] at h
    omega
  simp only [ank,not_forall,not_not] at hnot
  obtain ⟨x,hx,oq⟩ := hnot
  exact ⟨d,x,hS,hO,hB,o7,hclosed,hx,oq,z8,aE3⟩
theorem aA6.aaAl
    {X : Type*} {κ : Type u} {ι E : Type*} [MetricSpace X] [Fintype κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R T U : Set X} (f : X → E)
    (c : aA6 e R κ)
    (hmax : ∀ (ν : Type u) [Fintype ν] (d : aA6 e R ν),
      ank e f d.carrier → Fintype.card ν ≤ Fintype.card κ)
    (sT : oG e T) (hT : T ⊆ interior c.carrier)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ (d : aA6 e R (Option κ)) (x : X),
      d.spheres = (fun i : Option κ => i.elim T c.spheres) ∧
      (∀ i,d.collar (some i) = c.collar i) ∧
      (∀ i b,d.ports (some i,b) = c.ports (i,b)) ∧
      d.carrier = c.carrier \ d.collar none ∧
      closure (d.collar none) ⊆ U ∩ interior c.carrier ∧
      x ∈ d.carrier ∧ aE2 e f (connectedComponentIn d.carrier x) ∧
      ∀ (b : Bool) (A : Set X), adW e A (d.ports (none,b)) → A ⊆ d.carrier →
        ∃ A' : Set X, Nonempty (adW e A' T) ∧ A ⊆ interior A' ∧
          A' ⊆ A ∪ closure (d.collar none) ∧ A' ⊆ c.carrier := by
  obtain ⟨d,x,hS,hO,hB,o7,hclosed,hx,oq,_,aE3⟩ :=
    c.qQ4 f hmax sT hT hU hTU
  exact ⟨d,x,hS,hO,hB,o7,hclosed,hx,oq,aE3⟩
theorem aA6.mEs
    {X : Type*} {κ : Type u} {ι E : Type*} [MetricSpace X] [Fintype κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R T U : Set X} (f : X → E)
    (c : aA6 e R κ)
    (hmax : ∀ (ν : Type u) [Fintype ν] (d : aA6 e R ν),
      ank e f d.carrier → Fintype.card ν ≤ Fintype.card κ)
    (sT : oG e T) (hT : T ⊆ interior c.carrier)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ (d : aA6 e R (Option κ)) (x : X),
      d.spheres = (fun i : Option κ => i.elim T c.spheres) ∧
      (∀ i,d.collar (some i) = c.collar i) ∧
      (∀ i b,d.ports (some i,b) = c.ports (i,b)) ∧
      d.carrier = c.carrier \ d.collar none ∧
      closure (d.collar none) ⊆ U ∩ interior c.carrier ∧
      x ∈ d.carrier ∧ aE2 e f (connectedComponentIn d.carrier x) := by
  obtain ⟨d,x,hS,hO,hB,o7,hclosed,hx,oq,_⟩ :=
    c.aaAl f hmax sT hT hU hTU
  exact ⟨d,x,hS,hO,hB,o7,hclosed,hx,oq⟩
end PoincareMT.aY
end
section
open Set Metric Geometry Geometry.aSp
namespace PoincareMT.aY.adW
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Cube" => closedBall (0 : V3) 1
theorem aanZ
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {D bd : Set X}
    (b : adW e D bd) (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f D) :
    ∃ (G : D ≃ₜ (f '' D))
      (C : (f '' D) ≃ₜ (sphere \ (upper \ aAh) : Set V4)),
      (∀ x : D, (G x : E) = f x) ∧ C.f8 ∧
      (∀ x : D, (x : X) ∈ bd ↔ (C (G x) : V4) ∈ aAh) ∧
      (∀ x : D, (x : X) ∈ frontier D ↔ (C (G x) : V4) ∈ aAh) ∧
      (fun x : D => (C (G x) : V4)) ''
        ((Subtype.val : D → X) ⁻¹' bd) = aAh := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 3)
  have hp : e5 e b.map K.space := hKs.symm ▸ b.afd
  have hcomp : fF (f ∘ b.map) Cube := by
    rw [← hKs]
    exact hp.aQN K hK hf
  have hc : Continuous (fun x : D => f x) := by
    have hc₀ := hcomp.continuousOn.domRestrict.comp b.parametrization.symm.continuous
    convert hc₀ using 1
    funext x
    change f x = f (b.map (b.parametrization.symm x))
    rw [b.map_eq, b.parametrization.apply_symm_apply]
  let : CompactSpace D := isCompact_iff_compactSpace.mp b.isCompact
  let G : D ≃ₜ (f '' D) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f D hfi) (hc.subtype_mk _)
  have hG (x : D) : (G x : E) = f x := rfl
  have hball := b.e0b subset_rfl f hf hfi
  obtain ⟨H, hH, hHbd⟩ := hball.buh dXA
  have htarget : sphere \ (upper \ aAh) = lower := by
    rw [← e0c, ← gQQ]
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  let C := H.trans (Homeomorph.setCongr htarget.symm)
  have hC : C.f8 := hH.setCongr rfl htarget.symm
  have hbd (x : D) : (x : X) ∈ bd ↔ (C (G x) : V4) ∈ aAh := by
    have him : f x ∈ f '' bd ↔ (x : X) ∈ bd := by
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact hfi (b.aoY hy) x.property hyx ▸ hy
      · exact fun hx => ⟨x, hx, rfl⟩
    exact him.symm.trans (hHbd (G x))
  refine ⟨G, C, hG, hC, hbd, ?_, ?_⟩
  · intro x
    rw [b.frontier_eq]
    exact hbd x
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hbd x).mp hx
    · intro y hy
      have hyT : y ∈ sphere \ (upper \ aAh) := htarget.symm ▸ dXA.1 hy
      let x := G.symm (C.symm ⟨y, hyT⟩)
      have hvalue : (C (G x) : V4) = y := by
        dsimp only [x]
        rw [G.apply_symm_apply, C.apply_symm_apply]
      exact ⟨x, (hbd x).mpr (hvalue.symm ▸ hy), hvalue⟩
theorem qMh
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {D bd : Set X}
    (b : adW e D bd) (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f D) : aE2 e f D := by
  obtain ⟨G, C, hG, hC, _, hmark, _⟩ := b.aanZ f hf hfi
  have hopen : IsOpen ((Subtype.val : sphere → V4) ⁻¹' (upper \ aAh)) := by
    have heq : (Subtype.val : sphere → V4) ⁻¹' (upper \ aAh) =
        ((Subtype.val : sphere → V4) ⁻¹' lower)ᶜ := by
      ext x
      have hx := e0c.symm.subset x.property
      have hs := Set.ext_iff.mp gQQ (x : V4)
      simp only [mem_union] at hx
      simp only [mem_inter_iff] at hs
      simp only [mem_preimage, mem_sdiff, mem_compl_iff]
      tauto
    rw [heq]
    exact (dXA.isCompact.isClosed.preimage continuous_subtype_val).isOpen_compl
  have htarget : (sphere \ ⋃ _ : Unit, upper \ aAh : Set V4) =
      sphere \ (upper \ aAh) := by rw [iUnion_const]
  exact aE2.f5z
    (fun _ : Unit => upper) (fun _ : Unit => aAh)
    (fun _ => gQR) (fun _ => e0c ▸ subset_union_right)
    (fun i j hij => False.elim (hij (Subsingleton.elim _ _))) (fun _ => hopen)
    hf G hG (C.trans (Homeomorph.setCongr htarget.symm))
    (hC.setCongr rfl htarget.symm) (by
      intro x
      change (x : X) ∈ frontier D ↔ (C (G x) : V4) ∈ ⋃ _ : Unit, aAh
      simpa only [iUnion_const] using hmark x)
end PoincareMT.aY.adW
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.kb1
    {X E ι κ : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R : Set X}
    (c : aA6 e R κ) (d : aA6 e R (Option κ))
    (j8 : d.carrier = c.carrier \ d.collar none)
    (lU : closure (d.collar none) ⊆ interior c.carrier)
    (hno : ank e f c.carrier)
    {x : X} (hx : x ∈ d.carrier)
    (oq : aE2 e f (connectedComponentIn d.carrier x)) :
    ∃ b : Bool, d.ports (none, b) ⊆ connectedComponentIn d.carrier x := by
  classical
  let : Qh d.carrier := d.b2Y.locallyPathConnectedSpace
  have b0v : d.carrier ∪ closure (d.collar none) = c.carrier := by
    apply Subset.antisymm
    · exact union_subset (j8.subset.trans sdiff_subset) (lU.trans interior_subset)
    · intro y hy
      by_cases hyN : y ∈ d.collar none
      · exact Or.inr (subset_closure hyN)
      · exact Or.inl (j8.symm.subset ⟨hy, hyN⟩)
  have ad6 : IsConnected (closure (d.collar none)) := by
    let : ConnectedSpace (d.spheres none) :=
      isConnected_iff_connectedSpace.mp (d.dHG none).dHK.2
    let : ConnectedSpace (closure (d.collar none)) :=
      (d.product none).connectedSpace_iff.mp inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  have bza (b : Bool) : IsConnected (d.ports (none, b)) :=
    (d.bDP (none, b)).dHK.2
  have kS : d.carrier ∩ closure (d.collar none) =
      d.ports (none, false) ∪ d.ports (none, true) := by
    rw [inter_comm]
    exact d.dHH none
  have iMf (b : Bool) : d.ports (none, b) ⊆ d.carrier := by
    intro y hy
    apply (kS.symm.subset _).1
    cases b
    · exact Or.inl hy
    · exact Or.inr hy
  obtain ⟨a, ha⟩ := (bza false).nonempty
  obtain ⟨b, hb⟩ := (bza true).nonempty
  have aam4 : d.ports (none, false) ⊆ connectedComponentIn d.carrier a :=
    (bza false).isPreconnected.subset_connectedComponentIn ha (iMf false)
  have aam5 : d.ports (none, true) ⊆ connectedComponentIn d.carrier b :=
    (bza true).isPreconnected.subset_connectedComponentIn hb (iMf true)
  by_contra gLk
  have aso : x ∉ connectedComponentIn d.carrier a ∪ connectedComponentIn d.carrier b := by
    rintro (hxa | hxb)
    · apply gLk
      refine ⟨false, ?_⟩
      rw [← connectedComponentIn_eq hxa]
      exact aam4
    · apply gLk
      refine ⟨true, ?_⟩
      rw [← connectedComponentIn_eq hxb]
      exact aam5
  have aqt := Topology.gQC
    (P := d.carrier) d.b2Y.closed isClosed_closure ad6
    (bza false) (bza true) kS ha hb
  have heq : connectedComponentIn c.carrier x = connectedComponentIn d.carrier x := by
    rw [← b0v]
    exact aqt.2 x hx aso
  exact hno x ((j8.subset hx).1) (heq.symm ▸ oq)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "CubeSphere" => sphere (0 : V3) 1
theorem kbL
    {X E ι κ : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R : Set X} {M : Set E}
    (hR : IsClosed R) (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hMK : M ⊆ K.space) (G : R ≃ₜ M) (hginv : ∀ x : R, g (G x) = (x : X))
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ Sphere)
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)) (hC : C.f8)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r i) :
    ∃ (S : κ → Set X) (sS : ∀ i, oG e (S i)),
      (∀ i, S i = g '' ((Subtype.val : M → E) ''
        ((fun y : M => (C y : V4)) ⁻¹' r i))) ∧
      (∀ i, S i ⊆ R) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      frontier R = ⋃ i, S i ∧
      (∀ i (x : R), (x : X) ∈ S i ↔ (C (G x) : V4) ∈ r i) ∧
      ∀ i, (fun x : R => (C (G x) : V4)) ''
        ((Subtype.val : R → X) ⁻¹' S i) = r i := by
  classical
  let Q := Sphere \ ⋃ i, A i \ r i
  let T : κ → Set E := fun i => (Subtype.val : M → E) ''
    ((fun y : M => (C y : V4)) ⁻¹' r i)
  let S : κ → Set X := fun i => g '' T i
  have hTM (i : κ) : T i ⊆ M := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have fsK (i : κ) (x : M) : (x : E) ∈ T i ↔ (C x : V4) ∈ r i := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = x) ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hrQ (i : κ) : r i ⊆ Q := by
    intro x hx
    refine ⟨hAS i ((hA i).1 hx), ?_⟩
    intro hh
    obtain ⟨j, hja, hjr⟩ := mem_iUnion.mp hh
    by_cases hji : j = i
    · exact hjr (hji.symm ▸ hx)
    · exact disjoint_left.mp (aSX hji) hja ((hA i).1 hx)
  have cOi (i : κ) : Nonempty (oG e (S i)) := by
    obtain ⟨D, hD, hDb⟩ := (hA i).aXz (ContinuousLinearEquiv.refl ℝ V3)
    have qMs (x : A i) : (x : V4) ∈ r i ↔ (D x : V3) ∈ CubeSphere := by
      simpa only [frontier_closedBall _ one_ne_zero] using hDb x
    let d := D.aqz (hA i).1 sphere_subset_closedBall qMs
    obtain ⟨L, hL, hLS⟩ := a2d (ι := Fin 3)
    have hd : d.f8 := hD.eBy
      (hA i).1 sphere_subset_closedBall qMs L hL hLS
    have cDY := hd
    obtain ⟨_, ⟨J, hJ, hJr, _⟩, _⟩ := cDY
    let H := C.aqz (hTM i) (hrQ i) (fsK i)
    have hH : H.f8 := hC.eBy
      (hTM i) (hrQ i) (fsK i) J hJ hJr
    exact eBz K hg hgi ((hTM i).trans hMK)
      (H.trans d) (hH.trans hd)
  let sS : ∀ i, oG e (S i) := fun i => Classical.choice (cOi i)
  have hSsub (i : κ) : S i ⊆ R := by
    rintro _ ⟨y, hy, rfl⟩
    let x := G.symm ⟨y, hTM i hy⟩
    have hval : g y = (x : X) := by
      simpa only [x,G.apply_symm_apply] using hginv x
    exact hval.symm ▸ x.property
  have aar (i : κ) (x : R) : (x : X) ∈ S i ↔ (C (G x) : V4) ∈ r i := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      have heq : y = (G x : E) := hgi (hMK (hTM i hy)) (hMK (G x).property)
        (hyx.trans (hginv x).symm)
      exact (fsK i (G x)).mp (heq ▸ hy)
    · intro hx
      exact ⟨G x, (fsK i (G x)).mpr hx, hginv x⟩
  have aP4 : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    let y : R := ⟨x, hSsub i hxi⟩
    exact disjoint_left.mp (aSX hij)
      ((hA i).1 ((aar i y).mp hxi)) ((hA j).1 ((aar j y).mp hxj))
  have cW : frontier R = ⋃ i, S i := by
    apply Subset.antisymm
    · intro x hx
      let y : R := ⟨x, hR.frontier_subset hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((hmark y).mp hx)
      exact mem_iUnion.mpr ⟨i, (aar i y).mpr hi⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      let y : R := ⟨x, hSsub i hi⟩
      exact (hmark y).mpr (mem_iUnion.mpr ⟨i, (aar i y).mp hi⟩)
  refine ⟨S, sS, fun _ => rfl, hSsub, aP4, cW, aar, ?_⟩
  intro i
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (aar i x).mp hx
  · intro z hz
    let x := G.symm (C.symm ⟨z, hrQ i hz⟩)
    have hvalue : (C (G x) : V4) = z := by
      dsimp only [x]
      rw [G.apply_symm_apply,C.apply_symm_apply]
    exact ⟨x, (aar i x).mpr (hvalue.symm ▸ hz), hvalue⟩
theorem aE2.iL2
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R : Set X} {f : X → E}
    (oq : aE2 e f R) (hR : IsClosed R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x) :
    ∃ (n : ℕ) (S : Fin n → Set X) (sS : ∀ i, oG e (S i)),
      (∀ i, S i ⊆ R) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      frontier R = ⋃ i, S i := by
  obtain ⟨_, n, A, r, M, G, C, hA, aSX, hG, hC, hmark⟩ := oq
  have hMK : M ⊆ K.space := by
    intro y hy
    let x := G.symm ⟨y, hy⟩
    have hval : f x = y := (hG x).symm.trans
      (congrArg Subtype.val (G.apply_symm_apply _))
    exact hval ▸ (hreal x x.property).1
  have hginv (x : R) : g (G x) = (x : X) := by
    rw [hG x]
    exact (hreal x x.property).2
  obtain ⟨S, sS, _, hsub, hdis, cW, _, _⟩ :=
    kbL hR K g hg hgi hMK G hginv
      A r (fun i => (hA i).1) (fun i => (hA i).2.1) aSX C hC hmark
  exact ⟨n, S, sS, hsub, hdis, cW⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem aamp
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E}
    {R K B B₀ : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : Qe R) (hK : IsClosed K) (hKR : K ⊆ R)
    (aHS : frontier K = B₀ ∪ B)
    (hopen : IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY)
    (s : oG e B) (F : V3 × ℝ → X)
    (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = s.map z)
    (acR : F '' (Sphere ×ˢ {(0 : ℝ)}) = B₀)
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (sW : P.map '' (Rim ×ˢ J) ⊆ B)
    {k q : Set V3} (hk : c8 P2 k q) (hkS : k ⊆ Sphere)
    (kS : (s.map '' k) ∩ (P.map '' (Rim ×ˢ J)) = s.map '' q)
    (b : Bool) (lW : s.map '' q = P.aw0 b)
    {a₀ a₁ : X} (ha₀ : a₀ ∈ F '' (k ×ˢ {(0 : ℝ)}))
    (ha₁ : a₁ ∈ F '' (k ×ˢ {(1 : ℝ)}))
    (aap : a₁ ∈ connectedComponentIn P.vY a₀) :
    connectedComponentIn (P.vY ∪ F '' (k ×ˢ I)) a₀ =
      connectedComponentIn P.vY a₀ ∪ F '' (k ×ˢ I) ∧
      ¬ aE2 e f
        (connectedComponentIn (P.vY ∪ F '' (k ×ˢ I)) a₀) := by
  classical
  let H := F '' (k ×ˢ I)
  let p : Bool → Set X := fun d => F '' (k ×ˢ {if d then (1 : ℝ) else 0})
  obtain ⟨G, _, aamq, efn, aph⟩ := P.mDg
    hK hKR aHS s F hF hFi hFK htop acR a0V sW hk hkS kS b lW
  have hQ := (P.a9y (hR.inter_right isOpen_interior.isClosed_compl) hopen).1
  have hH : Qe H := (hk.isCompact.prod isCompact_Icc).image_of_continuousOn
    (hF.continuousOn.mono (prod_mono hkS subset_rfl))
  have eZ7 : IsConnected H := (hk.isConnected.prod
    (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num))).image _
    (hF.continuousOn.mono (prod_mono hkS subset_rfl))
  have hp (d : Bool) : IsConnected (p d) := by
    apply (hk.isConnected.prod (isConnected_singleton (x := if d then (1 : ℝ) else 0))).image
    apply hF.continuousOn.mono
    apply prod_mono hkS
    intro t ht
    rw [show t = (if d then (1 : ℝ) else 0) from ht]
    cases d <;> norm_num
  let : Qh P.vY := hPL.locallyPathConnectedSpace
  have haQ : a₀ ∈ P.vY := (aph.symm.subset (Or.inl ha₀)).1
  have hcomp := (Topology.gQC
    hQ.isClosed hH.isClosed eZ7 (hp false) (hp true) aph ha₀ ha₁).1
  rw [← connectedComponentIn_eq aap,union_self] at hcomp
  refine ⟨hcomp, ?_⟩
  rintro ⟨_, n, A, r, M, U, V, hA, aSX, _, _, _⟩
  have aamr : IsClosed (connectedComponentIn P.vY a₀) :=
    (bnk hQ haQ).isClosed
  have lrU : IsPathConnected (connectedComponentIn P.vY a₀) := by
    rw [connectedComponentIn_eq_image haQ,← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  have hpQ (d : Bool) : p d ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).1
    cases d
    · exact Or.inl hx
    · exact Or.inr hx
  have edk : p false ∪ p true ⊆ connectedComponentIn P.vY a₀ := by
    apply union_subset ((hp false).isPreconnected.subset_connectedComponentIn ha₀ (hpQ false))
    rw [connectedComponentIn_eq aap]
    exact (hp true).isPreconnected.subset_connectedComponentIn ha₁ (hpQ true)
  have rP (z : k × unitInterval) :
      (G z : X) ∈ connectedComponentIn P.vY a₀ ↔ z.2 = 0 ∨ z.2 = 1 := by
    constructor
    · intro hz
      exact (aamq z).mp (connectedComponentIn_subset _ _ hz)
    · intro hz
      apply edk
      rcases hz with hz | hz
      · exact Or.inl ((efn false z).mpr hz)
      · exact Or.inr ((efn true z).mpr hz)
  let : Nonempty k := hk.isConnected.nonempty.to_subtype
  have hno := Poincare.Topology.qLp
    aamr hH.isClosed lrU G rP
    A r (fun i => (hA i).1) (fun i => (hA i).2.1) aSX (fun i => (hA i).2.2)
  exact hno ⟨(Homeomorph.setCongr hcomp.symm).trans (U.trans V)⟩
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.kbO
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {R : Set X} (O : κ → Set X)
    (hR : Qe R) (hO : ∀ i, IsOpen (O i))
    (lU : ∀ i, closure (O i) ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hPL : j3 e (R \ ⋃ i, O i)) (i : κ) :
    j3 e (R \ ⋃ j : {j : κ // j ≠ i}, O j.val) := by
  classical
  obtain ⟨hQ,_,bQI,_⟩ := cU4 hR hO lU hdis
  obtain ⟨hA,_,bkB,_⟩ := cU4 hR
    (fun j : {j : κ // j ≠ i} => hO j.val)
    (fun j : {j : κ // j ≠ i} => lU j.val)
    (fun j k hjk => hdis (Subtype.val_injective.ne hjk))
  refine ⟨hPL.cover,hPL.compatible,hA.isClosed,?_⟩
  intro x hx
  have hxQ : x ∈ frontier (R \ ⋃ j, O j) := by
    rw [bQI]
    rcases bkB.subset hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨j.val,hj⟩)
  have bYz : x ∉ closure (O i) := by
    intro hxi
    rcases bkB.subset hx with hx | hx
    · exact hx.2 (lU i hxi)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact disjoint_left.mp (hdis j.property) (frontier_subset_closure hj) hxi
  obtain ⟨ell,v,B,hv,hxB,hzero,lV,kF⟩ := hPL.halfspace x hxQ
  let U := (closure (O i))ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  refine ⟨ell,v,B.restrOpen U hU,hv,⟨hxB,bYz⟩,hzero,?_,?_⟩
  · intro j
    exact (e j).blG B (lV j) hU
  · intro y hy
    change y ∈ R \ ⋃ j : {j : κ // j ≠ i}, O j.val ↔ 0 ≤ ell (B y)
    rw [←kF y hy.1]
    constructor
    · rintro ⟨hyR,hyO⟩
      refine ⟨hyR,?_⟩
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases hji : j = i
      · exact hy.2 (subset_closure (hji ▸ hj))
      · exact hyO (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
    · rintro ⟨hyR,hyO⟩
      exact ⟨hyR,fun h => hyO (by obtain ⟨j,hj⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨j.val,hj⟩)⟩
theorem qLw
    {X κ : Type*} [Qb X] {R : Set X} (O : κ → Set X) (i : κ)
    {a x : X}
    (hx : x ∈ connectedComponentIn (R \ ⋃ j : {j : κ // j ≠ i}, O j.val) a \ O i) :
    connectedComponentIn
      (connectedComponentIn (R \ ⋃ j : {j : κ // j ≠ i}, O j.val) a \ O i) x =
      connectedComponentIn (R \ ⋃ j, O j) x := by
  classical
  let A := R \ ⋃ j : {j : κ // j ≠ i}, O j.val
  let Q := R \ ⋃ j, O j
  have hQA : Q ⊆ A := by
    rintro y ⟨hyR,hyO⟩
    exact ⟨hyR,fun h => hyO (by obtain ⟨j,hj⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨j.val,hj⟩)⟩
  have hsub : connectedComponentIn A a \ O i ⊆ Q := by
    rintro y ⟨hyC,mC4⟩
    have hyA := connectedComponentIn_subset A a hyC
    refine ⟨hyA.1,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases hji : j = i
    · exact mC4 (hji ▸ hj)
    · exact hyA.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
  apply Subset.antisymm (connectedComponentIn_mono x hsub)
  have hxQ : x ∈ Q := hsub hx
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxQ)
  intro y hy
  have hyA : y ∈ connectedComponentIn A x := connectedComponentIn_mono x hQA hy
  have hyC : y ∈ connectedComponentIn A a := by
    rwa [←connectedComponentIn_eq hx.1] at hyA
  exact ⟨hyC,fun h => (connectedComponentIn_subset Q x hy).2 (mem_iUnion.mpr ⟨i,h⟩)⟩
theorem ank.qLx
    {X E ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E} {R Z : Set X}
    (O : κ → Set X) (hR : IsCompact R) (hO : ∀ i, IsOpen (O i))
    (lU : ∀ i, closure (O i) ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hPL : j3 e (R \ ⋃ i, O i))
    (hno : ank e f (R \ ⋃ i, O i))
    (i : κ) (hZ : IsConnected Z) (hZR : Z ⊆ interior R)
    (iL0 : ∀ j, j ≠ i → Disjoint Z (closure (O j))) :
    ∃ a ∈ Z,
      let C := connectedComponentIn (R \ ⋃ j : {j : κ // j ≠ i}, O j.val) a
      IsCompact C ∧ IsConnected C ∧ j3 e C ∧ Z ⊆ interior C ∧
      IsCompact (C \ O i) ∧ j3 e (C \ O i) ∧
      frontier (C \ O i) = (C \ O i) ∩ frontier (R \ ⋃ j, O j) ∧
      ank e f (C \ O i) ∧
      ∀ x ∈ C \ O i, connectedComponentIn (C \ O i) x =
        connectedComponentIn (R \ ⋃ j, O j) x := by
  classical
  let A := R \ ⋃ j : {j : κ // j ≠ i}, O j.val
  let Q := R \ ⋃ j, O j
  have hQA : Q ⊆ A := by
    rintro y ⟨hyR,hyO⟩
    exact ⟨hyR,fun h => hyO (by obtain ⟨j,hj⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨j.val,hj⟩)⟩
  have aalC : A \ O i = Q := by
    ext y
    constructor
    · rintro ⟨hyA,mC4⟩
      refine ⟨hyA.1,?_⟩
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases hji : j = i
      · exact mC4 (hji ▸ hj)
      · exact hyA.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
    · exact fun hy => ⟨hQA hy,fun h => hy.2 (mem_iUnion.mpr ⟨i,h⟩)⟩
  obtain ⟨hAc,hAint,_⟩ := cU4 hR
    (fun j : {j : κ // j ≠ i} => hO j.val)
    (fun j : {j : κ // j ≠ i} => lU j.val)
    (fun j k hjk => hdis (Subtype.val_injective.ne hjk))
  have b23 : j3 e A := hPL.kbO O hR hO lU hdis i
  have mC5 : Z ⊆ interior A := by
    rw [hAint]
    intro x hx
    refine ⟨hZR hx,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (iL0 j.val j.property) hx hj
  obtain ⟨a,ha⟩ := hZ.nonempty
  have haA : a ∈ A := interior_subset (mC5 ha)
  let C := connectedComponentIn A a
  have hCc : IsCompact C := bnk hAc haA
  have aXy : j3 e C := b23.connectedComponentIn hAc haA
  have aBf : C ⊆ A := connectedComponentIn_subset A a
  have hZC : Z ⊆ C := hZ.isPreconnected.subset_connectedComponentIn ha
    (mC5.trans interior_subset)
  let : LocallyPathConnectedSpace A := b23.locallyPathConnectedSpace
  obtain ⟨U,hU,hCU⟩ := b2Z aBf
    (bNc haA)
  have hCi : interior C = C ∩ interior A := iL1 hU hCU
  have hDC : C \ O i = Q ∩ U := by
    rw [hCU,←aalC]
    ext y
    simp only [mem_diff,mem_inter_iff]
    tauto
  have aBz : C \ O i ⊆ Q := hDC.subset.trans inter_subset_left
  have hDc : IsCompact (C \ O i) := hCc.diff (hO i)
  have bLP : IsOpen ((Subtype.val : Q → X) ⁻¹' (C \ O i)) := by
    have heq : (Subtype.val : Q → X) ⁻¹' (C \ O i) =
        (Subtype.val : Q → X) ⁻¹' U := by
      ext x
      simp only [mem_preimage,hDC,mem_inter_iff]
      exact and_iff_right x.property
    rw [heq]
    exact hU.preimage continuous_subtype_val
  refine ⟨a,ha,hCc,isConnected_connectedComponentIn_iff.mpr haA,aXy,?_,hDc,
    hPL.gQF aBz hDc.isClosed bLP,
    b20 hPL.closed hDc.isClosed hU hDC,?_,?_⟩
  · rw [hCi]
    exact fun x hx => ⟨hZC hx,mC5 hx⟩
  · intro x hx hm
    exact hno x (aBz hx) ((qLw O i hx) ▸ hm)
  · exact fun x hx => qLw O i hx
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aE2
theorem aanY
    {X E ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X (Fin 3 → ℝ)} {R Q : Set X} {f : X → E}
    (hm : aE2 e f R)
    (hQ : Qe Q) (hPL : j3 e Q) (hQR : Q ⊆ R)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier Q = ⋃ i, S i) {x : X} (hx : x ∈ Q) :
    aE2 e f (connectedComponentIn Q x) := by
  obtain ⟨hf,n,A,r,M,G,C,hA,aSX,hG,hC,hmark⟩ := hm
  obtain ⟨A',hA',mCV,u,H,hH,hu,_,_,fq⟩ :=
    hPL.mCW hQ hQR
      A r (fun i => (hA i).1) (fun i => (hA i).2.1) aSX (fun i => (hA i).2.2)
      f hf G hG C hC hmark S sS aP4 cW hx
  exact f5z A' _
    (fun i => (hA' i).1) (fun i => (hA' i).2.1) mCV (fun i => (hA' i).2.2)
    hf u hu H hH fq
theorem mDG
    {X E ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X (Fin 3 → ℝ)} {R Q : Set X} {f : X → E}
    (hm : aE2 e f R)
    (hQ : Qe Q) (hPL : j3 e Q) (hQc : IsConnected Q) (hQR : Q ⊆ R)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier Q = ⋃ i, S i) : aE2 e f Q := by
  obtain ⟨x,hx⟩ := hQc.nonempty
  have hh := hm.aanY hQ hPL hQR S sS aP4 cW hx
  rwa [hQc.isPreconnected.connectedComponentIn hx] at hh
end PoincareMT.aY.aE2
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Circle" => AddCircle (1 : ℝ)
theorem aE2.aarj
    {X E α : Type*} [Qb X]
    [Qc E] [Qd ℝ E]
    {e : α → Qa X V3} {f : X → E} {R : Set X}
    (hm : aE2 e f R)
    (s : C(Circle, R)) (r : C(R, Circle)) :
    ¬ Function.LeftInverse r s := by
  intro hleft
  obtain ⟨_, n, A, b, M, G, C, hA, hdis, _, _, _⟩ := hm
  let H := G.trans C
  let rho := r.comp ⟨H.symm, H.symm.continuous⟩
  let sigma : C(Circle, _) := ⟨fun z => H (s z), H.continuous.comp s.continuous⟩
  let gamma := (AddCircle.bGW 1).map sigma.continuous
  have h := aSp.qN0
    A b (fun i => (hA i).1) (fun i => (hA i).2.1) hdis
    (fun i => (hA i).2.2) rho (sigma 0) gamma
  have hcomp : rho.comp sigma = ContinuousMap.id Circle := by
    ext z
    change r (H.symm (H (s z))) = z
    rw [H.symm_apply_apply]
    exact hleft z
  change (((AddCircle.bGW 1).map sigma.continuous).map rho.continuous).Homotopic
    (Path.refl ((rho.comp sigma) 0)) at h
  rw [Path.map_map] at h
  change ((AddCircle.bGW 1).map (rho.comp sigma).continuous).Homotopic
    (Path.refl ((rho.comp sigma) 0)) at h
  rw [hcomp] at h
  exact AddCircle.f55 1 (by simpa using h)
theorem aaqU
    {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [Qc E] [Qd ℝ E]
    (L : Submodule ℤ (κ → ℝ)) [Qg L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {f : lY ι κ L → E}
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hindex : Fintype.card ι ≤ 2) :
    ¬ aE2 e f (p7 ι κ L) := by
  intro hm
  let : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let x : abh ι κ L := ⟨⟨0, mem_closedBall_self zero_le_one⟩, 0⟩
  obtain ⟨s, r, _, hleft⟩ := aark L x
  let H := aoO ι κ L
  let q := AddCircle.homeomorphAddCircle (4 * (128 : ℝ)) 1 (by norm_num) one_ne_zero
  let s' : C(Circle, p7 ι κ L) :=
    ⟨fun z => H.symm (s (q.symm z)), H.symm.continuous.comp (s.continuous.comp q.symm.continuous)⟩
  let r' : C(p7 ι κ L, Circle) :=
    ⟨fun z => q (r (H z)), q.continuous.comp (r.continuous.comp H.continuous)⟩
  apply hm.aarj s' r'
  intro z
  change q (r (H (H.symm (s (q.symm z))))) = z
  rw [H.apply_symm_apply, hleft, q.apply_symm_apply]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2→ℝ)
local notation "V3" => (Fin 3→ℝ)
local notation "D2" => closedBall (0:V2) 1
local notation "Q2" => sphere (0:V2) 1
theorem aiV.aaNI
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ→ℝ)} [Qg L]
    {e : α→Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos:0<Fintype.card ι)
    (v:κ→ℝ) (hv:v∈L) (hv0:v≠0) (hlen:3<‖v‖)
    (F:C(D2,(κ→ℝ)⧸L.toAddSubgroup))
    (hmid:∀x:Q2, x.val 0= -1 → |x.val 1|≤(‖v‖-3)/(‖v‖-2) →
      F ⟨x,sphere_subset_closedBall x.property⟩=QuotientAddGroup.mk
        ((‖v‖⁻¹+(1-2*‖v‖⁻¹)*((x.val 1+1)/2)) • v))
    (hrest:∀x:Q2, ¬(x.val 0= -1 ∧ |x.val 1|<(‖v‖-3)/(‖v‖-2)) →
      F ⟨x,sphere_subset_closedBall x.property⟩ ∈
        (QuotientAddGroup.mk : (κ→ℝ)→(κ→ℝ)⧸L.toAddSubgroup) ''
          closedBall (0:κ→ℝ) (3/2)) : False := by
  classical
  let c:ℝ:=(‖v‖-3)/(‖v‖-2)
  have hn:0<‖v‖:=norm_pos_iff.mpr hv0
  have hd2:0<‖v‖-2:=by linarith
  have hc0:0<c:=div_pos (by linarith) hd2
  have hc1:c<1:=(div_lt_one hd2).mpr (by linarith)
  let J:=Icc (-c) c
  let C:=Q2 \ {z:V2 | z 0= -1 ∧ -c<z 1 ∧ z 1<c}
  have aaNJ:IsPreconnected C:=aaNl
    (by linarith) (by linarith) hc1
  obtain ⟨hCa,hCb⟩ := aaNo
    (a:= -c) (b:=c) (by linarith) (by linarith) hc1
  let : PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp aaNJ
  let : PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let : ContractibleSpace D2:=(convex_closedBall (0:V2) 1).contractibleSpace
    ⟨0,mem_closedBall_self (by norm_num)⟩
  let : Qh D2:=(convex_closedBall (0:V2) 1).locallyPathConnectedSpace
  have hp: IsCoveringMap (QuotientAddGroup.mk : (κ→ℝ)→(κ→ℝ)⧸L.toAddSubgroup):=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap
  let zero:D2:=⟨0,mem_closedBall_self (by norm_num)⟩
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective (F zero)
  obtain ⟨g,⟨_,hg⟩,_⟩ := hp.existsUnique_continuousMap_lifts F zero z hz
  have ag6(x:D2): (QuotientAddGroup.mk (g x):(κ→ℝ)⧸L.toAddSubgroup)=F x:=congrFun hg x
  obtain ⟨H,hH,aNc,_⟩ := b.qUw hpos
  have haQ(t:J):(![-1,(t:ℝ)]:V2)∈Q2 := by
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      fin_cases i
      · norm_num
      · change |(t:ℝ)|≤1
        exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
    · have hh:=norm_le_pi_norm (![-1,(t:ℝ)]:V2) 0
      norm_num at hh
      exact hh
  let a:C(J,D2):=⟨fun t=>⟨![-1,(t:ℝ)],sphere_subset_closedBall (haQ t)⟩,by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop⟩
  let model:C(J,κ→ℝ):=⟨fun t=>(‖v‖⁻¹+(1-2*‖v‖⁻¹)*(((t:ℝ)+1)/2)) • v,by fun_prop⟩
  have oq(t:J): (QuotientAddGroup.mk ((g.comp a) t):(κ→ℝ)⧸L.toAddSubgroup)=
      QuotientAddGroup.mk (model t) := by
    rw [ContinuousMap.comp_apply,ag6]
    exact hmid ⟨![-1,(t:ℝ)],haQ t⟩ rfl (abs_le.mpr t.property)
  let ca:C:=⟨![-1,-c],hCa⟩
  let cb:C:=⟨![-1,c],hCb⟩
  let ja:J:=⟨-c,show -c∈Icc (-c) c from ⟨le_rfl,by linarith⟩⟩
  let jb:J:=⟨c,show c∈Icc (-c) c from ⟨by linarith,le_rfl⟩⟩
  have gtq:=mKO L (g.comp a) model oq ja jb
  let inc:C(C,D2):=⟨fun x=>⟨x,sphere_subset_closedBall x.property.1⟩,by fun_prop⟩
  have cv2(x:C): F (inc x)∈
      (QuotientAddGroup.mk : (κ→ℝ)→(κ→ℝ)⧸L.toAddSubgroup) ''
        closedBall (0:κ→ℝ) (3/2) := by
    apply hrest ⟨x,x.property.1⟩
    intro hh
    exact x.property.2 ⟨hh.1,(abs_lt.mp hh.2).1,(abs_lt.mp hh.2).2⟩
  let canon:C(C,κ→ℝ):=⟨fun x=>(H.symm ⟨F (inc x),cv2 x⟩).val,by fun_prop⟩
  have c2S(x:C): (QuotientAddGroup.mk ((g.comp inc) x):(κ→ℝ)⧸L.toAddSubgroup)=
      QuotientAddGroup.mk (canon x) :=
        (ag6 (inc x)).trans (aNc ⟨F (inc x),cv2 x⟩).symm
  have qVx:=mKO L (g.comp inc) canon c2S ca cb
  let u:κ→ℝ:=((3/2:ℝ)/‖v‖) • v
  have hu:u∈closedBall (0:κ→ℝ) (3/2) := by
    rw [mem_closedBall_zero_iff]
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hn),div_mul_cancel₀ _ (ne_of_gt hn)]
  have hnu:-u∈closedBall (0:κ→ℝ) (3/2) := by
    simpa only [mem_closedBall_zero_iff,norm_neg] using hu
  have aaNK:‖v‖⁻¹+(1-2*‖v‖⁻¹)*((-c+1)/2)=(3/2)/‖v‖ := by
    dsimp [c]
    field_simp
    ring
  have aaNL:‖v‖⁻¹+(1-2*‖v‖⁻¹)*((c+1)/2)=1-(3/2)/‖v‖ := by
    dsimp [c]
    field_simp
    ring
  have qVy:model ja=u := by dsimp [model,ja]; rw [aaNK]
  have qVz:model jb=v-u := by
    change (‖v‖⁻¹+(1-2*‖v‖⁻¹)*((c+1)/2)) • v=v-u
    rw [aaNL]
    dsimp [u]
    module
  have aaNM:canon ca=u := by
    have hval:F (inc ca)=QuotientAddGroup.mk u :=
      (ag6 (inc ca)).symm.trans ((oq ja).trans (congrArg QuotientAddGroup.mk qVy))
    have heq:H.symm ⟨F (inc ca),cv2 ca⟩=⟨u,hu⟩ := by
      apply H.injective
      apply Subtype.ext
      simpa only [H.apply_symm_apply] using hval.trans (hH ⟨u,hu⟩).symm
    exact congrArg Subtype.val heq
  have aaNN:canon cb= -u := by
    have hquot:(QuotientAddGroup.mk (v-u):(κ→ℝ)⧸L.toAddSubgroup)=QuotientAddGroup.mk (-u) := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa only [sub_neg_eq_add,sub_add_cancel] using (show v∈L.toAddSubgroup from hv)
    have hval:F (inc cb)=QuotientAddGroup.mk (-u) :=
      (ag6 (inc cb)).symm.trans ((oq jb).trans
        ((congrArg QuotientAddGroup.mk qVz).trans hquot))
    have heq:H.symm ⟨F (inc cb),cv2 cb⟩=⟨-u,hnu⟩ := by
      apply H.injective
      apply Subtype.ext
      simpa only [H.apply_symm_apply] using hval.trans (hH ⟨-u,hnu⟩).symm
    exact congrArg Subtype.val heq
  rw [qVy,qVz] at gtq
  rw [aaNM,aaNN] at qVx
  have hh:(v-u)-u=(-u)-u:=gtq.symm.trans qVx
  have hzv:v=0:=by linear_combination hh
  exact hv0 hzv
theorem aiV.qVp
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ→ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α→OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim:Fintype.card ι+Fintype.card κ=3) (hi:Fintype.card ι=1) :
    let E:=closure (p7 ι κ L \ D)
    ∃ (j:V2→lY ι κ L) (rim:C(Q2,frontier E)),
      e5 e j D2 ∧ Topology.IsEmbedding (fun x:D2=>j x) ∧ MapsTo j D2 E ∧
      (∀x:Q2, j x=(rim x:lY ι κ L)) ∧
      (∀x:D2, j x∈frontier E ↔ x.val∈Q2) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 := by
  classical
  dsimp only
  let E:=closure (p7 ι κ L \ D)
  obtain ⟨v,f,gamma,F,hv,hv0,hlen,hfg,hmid,hrest⟩ :=
    b.aaNO he hdim hi
  have anv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((dO.acZ.map gamma.continuous).map F.continuous)) ≠ 1 := by
    intro cii
    have aag : (F.comp gamma).Nullhomotopic :=
      dO.dYg (F.comp gamma)
        (Path.Homotopic.Quotient.exact cii)
    obtain ⟨G,hG⟩ := aag.egF (F.comp gamma)
    apply b.aaNI (by omega) v hv hv0 hlen G
    · intro x hx ht
      rw [hG x]
      exact hmid x hx ht
    · intro x hx
      rw [hG x]
      exact hrest x hx
  obtain ⟨j,rim,hj,hji,hjE,lW,kZ,himage⟩ :=
    dO.f7w e E
      (b.dX2 he hdim hi) (frontier E) subset_rfl
      (by simpa only [Subtype.coe_preimage_self] using (isOpen_univ : IsOpen (univ:Set (frontier E))))
      f gamma hfg F anv
  refine ⟨j,rim,hj,hji,hjE,lW,kZ,?_⟩
  intro aag
  have hh : (dO.acZ.map rim.continuous).Homotopic (Path.refl (rim dO.ajf)) :=
    Path.Homotopic.Quotient.exact aag
  apply himage
  apply Path.Homotopic.Quotient.eq.mpr
  have href : (Path.refl (rim dO.ajf)).map F.continuous =
      Path.refl (F (rim dO.ajf)) := by ext t; rfl
  simpa only [href] using hh.map F
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Time" => unitInterval
theorem aiV.aaHC
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : ContinuousOn p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
    (beB : dO.aeD 8 1 ⊆ P.inside) :
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∃ K : C(Time × ↥(frontier E \ p '' P.boundary ℝ),frontier E),
      (∀ x : ↥(frontier E \ p '' P.boundary ℝ),
        (K (0,x) : lY ι κ L) = x) ∧
      (∀ x, (K (1,x) : lY ι κ L) ∈ E ∩ frontier R) ∧
      ∀ t (x : ↥(frontier E \ p '' P.boundary ℝ)),
        (x : lY ι κ L) ∈ E ∩ frontier R →
        (K (t,x) : lY ι κ L) = x := by
  classical
  let X := lY ι κ L
  let R := p7 ι κ L
  let E := closure (R \ D)
  let A := E ∩ frontier R
  let T := p '' Ann
  have e1i : IsCompact Ann :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)
  have hT : T = E ∩ D :=
    (f67 p hp cW kL hint rP).trans
      (he.e1l b.ball.isCompact.isClosed b.a0c
        b.ball.aJn).symm
  obtain ⟨_,_,_,kS,_,_,f68⟩ := b.bQQ he hdim hi
  have hcover : A ∪ T = frontier E := by
    rw [f68,←kS,←hT]
    exact union_comm _ _
  let f : Ann → T := fun z => ⟨p z,z,z.property,rfl⟩
  have hf : Continuous f := hp.domRestrict.subtype_mk _
  have hfi : Function.Injective f := fun x y h =>
    Subtype.ext (hpi x.property y.property (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    rintro ⟨x,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  let : CompactSpace Ann := isCompact_iff_compactSpace.mp e1i
  let H := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  obtain ⟨gamma,a,hgi,ha,hav,hgd,hgr,_,hge⟩ :=
    mIW P hP hPi ahb beB
  obtain ⟨G,_,_,hfix,hrange,_⟩ :=
    dO.mJc gamma hgi a ha hav hgd hge
  have atp (z : Ann) (hz : depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) :
      G z = z := by
    rcases hz with hz | hz
    · obtain ⟨w,rfl⟩ := (dO.beC false).symm.subset hz
      exact hfix false w
    · obtain ⟨w,rfl⟩ := (dO.beC true).symm.subset hz
      exact hfix true w
  have efn (z : Ann) :
      (depth 8 (G.symm z : P2) = -1 ∨ depth 8 (G.symm z : P2) = 1) ↔
        depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1 := by
    constructor
    · intro hz
      have hh := atp (G.symm z) hz
      rw [G.apply_symm_apply] at hh
      exact hh ▸ hz
    · intro hz
      have hh : G.symm z = z := by
        apply G.injective
        rw [G.apply_symm_apply,atp z hz]
      simpa only [hh] using hz
  obtain ⟨C,_,hCv⟩ := dO.Annuli.egG
  let CY := sphere (0 : Fin 2 → ℝ) 1
  let J := Icc (-1 : ℝ) 1
  let W : (CY × J) ≃ₜ T :=
    (Homeomorph.Set.prod CY J).symm.trans (C.symm.trans (G.symm.trans H))
  have egH (z : CY × J) : (W z : X) ∈ A ↔
      (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1 := by
    have hWE : (W z : X) ∈ E := (hT.subset (W z).property).1
    change ((p (G.symm (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩))) ∈ E ∧
      p (G.symm (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)) ∈ frontier R) ↔ _
    change p (G.symm (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)) ∈ E at hWE
    rw [and_iff_right hWE,rP,efn]
    have hh := hCv (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)
    rw [C.apply_symm_apply] at hh
    rw [←hh]
  have lP : (fun z => (W z : X)) '' {z : CY × J | (z.2 : ℝ) = 0} =
      p '' P.boundary ℝ := by
    have a15 : G.symm '' {z : Ann | depth 8 (z : P2) = 0} = range gamma := by
      rw [←qSM,←hrange,image_image]
      simp only [G.symm_apply_apply,image_id']
    have cv2 : (fun z : CY × J => C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩) ''
        {z | (z.2 : ℝ) = 0} = {z : Ann | depth 8 (z : P2) = 0} := by
      ext w
      constructor
      · rintro ⟨z,hz,rfl⟩
        have hh := hCv (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)
        rw [C.apply_symm_apply] at hh
        exact hh.symm.trans hz
      · intro hw
        let z : CY × J := (⟨(C w).val.1,(C w).property.1⟩,⟨(C w).val.2,(C w).property.2⟩)
        refine ⟨z,(hCv w).trans hw,?_⟩
        exact C.symm_apply_apply w
    change ((p ∘ Subtype.val) ∘ G.symm ∘
      (fun z : CY × J => C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)) '' _ = _
    simp only [image_comp]
    rw [cv2,a15,hgr]
  have hh := aaFw
    (isClosed_closure.inter isClosed_frontier) (e1i.image_of_continuousOn hp).isClosed
    W hcover egH
  dsimp only at hh
  rw [lP] at hh
  exact hh
theorem aiV.keC
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qg L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    {x : lY ι κ L}
    (hx : x ∈ closure (p7 ι κ L \ D) ∩
      frontier (p7 ι κ L)) :
    x.2 ∉ (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
      Metric.ball (0 : κ → ℝ) (3/2) := by
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have hxf : x.1 ∈ sphere (0 : ι → ℝ) 1 := by
    have hf := hx.2
    change x ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
      (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))) at hf
    rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero] at hf
    exact hf.1
  rintro ⟨z,hz,hzx⟩
  have c4O : x ∈ aCn ι κ L (3/2) :=
    ⟨(x.1,z),⟨hxf,ball_subset_closedBall hz⟩,Prod.ext rfl hzx⟩
  have hxD := (hmark.symm.subset c4O).1
  have ht := (b.iOz he hdim hi).subset ⟨hx.1,hxD⟩
  apply ht.2
  refine ⟨c4O,?_⟩
  rintro ⟨w,hw,hwx⟩
  have hh := b.dIf (by omega)
    (sphere_subset_closedBall hw.2) (ball_subset_closedBall hz)
    ((congrArg Prod.snd hwx).trans hzx.symm)
  have hn := mem_sphere_zero_iff_norm.mp hw.2
  have hz' := mem_ball_zero_iff.mp hz
  rw [hh] at hn
  linarith
theorem aiV.aaHD
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : ContinuousOn p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
    (beB : dO.aeD 8 1 ⊆ P.inside) :
    let E := closure (p7 ι κ L \ D)
    ∀ j : C(closedBall (0 : Fin 2 → ℝ) 1,E),
      (∀ z : sphere (0 : Fin 2 → ℝ) 1,
        (j ⟨z,sphere_subset_closedBall z.property⟩ : lY ι κ L) ∈ frontier E) →
      (¬ ∃ F : C(closedBall (0 : Fin 2 → ℝ) 1,frontier E),
        ∀ z : sphere (0 : Fin 2 → ℝ) 1,
          (F ⟨z,sphere_subset_closedBall z.property⟩ : lY ι κ L) =
            j ⟨z,sphere_subset_closedBall z.property⟩) →
      (range (fun z : sphere (0 : Fin 2 → ℝ) 1 =>
        (j ⟨z,sphere_subset_closedBall z.property⟩ : lY ι κ L)) ∩
          p '' P.boundary ℝ).Nonempty := by
  classical
  intro E j hj hno
  by_contra aso
  let X := lY ι κ L
  let R := p7 ι κ L
  let Q2 := sphere (0 : Fin 2 → ℝ) 1
  let D2 := closedBall (0 : Fin 2 → ℝ) 1
  let C := p '' P.boundary ℝ
  obtain ⟨K,h0,h1,_⟩ := b.aaHC
    he hdim hi p hp hpi cW kL hint rP P hP hPi ahb beB
  let rim : C(Q2,D2) := ⟨fun z => ⟨z,sphere_subset_closedBall z.property⟩,by fun_prop⟩
  let u : C(Q2,↥(frontier E \ C)) := ⟨fun z =>
    ⟨j (rim z),hj z,fun hz => aso ⟨j (rim z),mem_range_self z,hz⟩⟩,
    (continuous_subtype_val.comp (j.continuous.comp rim.continuous)).subtype_mk _⟩
  let f : C(Q2,frontier E) := ⟨fun z => ⟨j (rim z),hj z⟩,
    (continuous_subtype_val.comp (j.continuous.comp rim.continuous)).subtype_mk _⟩
  let g : C(Q2,frontier E) := K.comp ⟨fun z => (1,u z),by fun_prop⟩
  let H : f.Homotopy g := {
    toFun := fun z => K (z.1,u z.2)
    continuous_toFun := K.continuous.comp (continuous_fst.prodMk
      (u.continuous.comp continuous_snd))
    map_zero_left := fun z => Subtype.ext (h0 (u z))
    map_one_left := fun _ => rfl }
  obtain ⟨hι⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hι
  let S := sphere (0 : ι → ℝ) 1
  have hSf : S.Finite := by
    apply ((Set.finite_singleton (fun _ : ι => (-1 : ℝ))).insert (fun _ : ι => (1 : ℝ))).subset
    intro x hx
    have hc : x = (fun _ => x default) := funext (fun i => congrArg x (Subsingleton.elim i default))
    have hn : |x default| = 1 := by
      have hh := mem_sphere_zero_iff_norm.mp hx
      rwa [hc,pi_norm_const,Real.norm_eq_abs] at hh
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hn
    rcases hn with hn | hn
    · exact Or.inl (hc.trans (by rw [hn]))
    · exact Or.inr (hc.trans (by rw [hn]))
  let : Finite S := hSf.to_subtype
  let : DiscreteTopology S := inferInstance
  have hgS (z : Q2) : (g z : X).1 ∈ S := by
    have hh := (h1 (u z)).2
    change (g z : X) ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
      (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))) at hh
    rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero] at hh
    exact hh.1
  let first : C(Q2,S) := ⟨fun z => ⟨(g z : X).1,hgS z⟩,by fun_prop⟩
  let : ConnectedSpace Q2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [←Module.finrank_eq_rank];simp) (0 : Fin 2 → ℝ) zero_le_one)
  let : Nonempty Q2 := (NormedSpace.sphere_nonempty.mpr zero_le_one :
    (sphere (0 : Fin 2 → ℝ) 1).Nonempty).to_subtype
  let z0 : Q2 := Classical.choice inferInstance
  let a : S := first z0
  have fO (z : Q2) : first z = a :=
    (isPreconnected_range first.continuous).subsingleton (mem_range_self z) (mem_range_self z0)
  obtain ⟨r,_,_,hr⟩ := b.aaHE he hdim hi a
  let inc : C(frontier E,E) := ⟨fun x => ⟨x,isClosed_closure.frontier_subset x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hfix (z : Q2) : r (inc (g z)) = g z := by
    apply Subtype.ext
    exact hr (inc (g z)) (congrArg Subtype.val (fO z))
      (b.keC he hdim hi (h1 (u z)))
  obtain ⟨F,hF⟩ := aaFx
    inc r j f g ⟨H⟩ (fun _ => rfl) hfix
  exact hno ⟨F,fun z => congrArg Subtype.val (hF z)⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
open Classical in
theorem aiV.aaHM
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hI : alo e (closure (p7 ι κ L \ D)))
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L))
    (hn : ¬ ∃ B, B ⊆ p7 ι κ L ∧ Nonempty (adW e B S))
    (Q : OpenPartialHomeomorph (lY ι κ L) V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hCQ : S ∩ frontier (closure (p7 ι κ L \ D)) ⊆ Q.source)
    (mD : ∀ w ∈ Q '' (S ∩ frontier (closure (p7 ι κ L \ D))),
      ∃ C : OpenPartialHomeomorph V3 C3,
        w ∈ C.source ∧ C w = 0 ∧ k7 C C.source ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier (closure (p7 ι κ L \ D)) ↔
          (C x).1.1 = 0) :
    let E := closure (p7 ι κ L \ D)
    ∃ (K B : SimplicialComplex ℝ P2) (p : P2 → lY ι κ L),
      K.faces.Finite ∧ B ≤ K ∧
      e5 e p K.space ∧ InjOn p K.space ∧
      p '' K.space = S ∩ E ∧ p '' B.space = S ∩ frontier E ∧
      (∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B.space) ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
      (∀ t ∈ B.faces, t.card ≤ 2) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset P2 | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      asa B.space ∧
      Nat.card (ConnectedComponents B.space) =
        Nat.card (ConnectedComponents (Q '' (S ∩ frontier E))) := by
  classical
  dsimp only
  let E := closure (p7 ι κ L \ D)
  have hE := (b.bQQ he hdim hi).1
  have hER := (b.bQQ he hdim hi).2.1
  have hne := (b.mKj he hdim hi).nonempty
  have aar : ∀ x ∈ S ∩ frontier E, ∃ H : OpenPartialHomeomorph _ V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i, (e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0 := by
    intro x hx
    obtain ⟨C,hxC,hC0,hC,hCS,hCE⟩ := mD (Q x) (mem_image_of_mem Q hx)
    exact ftB Q hQ C hC (hCQ hx) hxC hC0 hCS hCE
  rcases s.aaFr
      (bDR ι κ L) he hSR hE hI.1 hne aar with hsub | oq
  · obtain ⟨B,hB,hball⟩ := hI.qSB hE s hsub
    exact (hn ⟨B,hB.trans hER,hball⟩).elim
  · obtain ⟨K,B,p,hK,hBK,hp,hpi,hps,hpb,kZ,kL,hpure,cLZ,aKZ,abz,am5⟩ := oq
    refine ⟨K,B,p,hK,hBK,hp,hpi,hps,hpb,kZ,kL,hpure,cLZ,aKZ,abz,am5,?_⟩
    have hBs : B.space ⊆ K.space := SimplicialComplex.zV hBK
    let _ : CompactSpace B.space := isCompact_iff_compactSpace.mp
      (B.adC (hK.subset hBK))
    let H : B.space ≃ₜ ↥(S ∩ frontier E) :=
      (Continuous.homeoOfEquivCompactToT2
        (f := Equiv.Set.imageOfInjOn p B.space (hpi.mono hBs))
        ((hp.continuousOn.mono hBs).domRestrict.subtype_mk _)).trans (Homeomorph.setCongr hpb)
    let _ : CompactSpace ↥(S ∩ frontier E) := isCompact_iff_compactSpace.mp
      (s.isCompact.inter_right isClosed_frontier)
    let J : ↥(S ∩ frontier E) ≃ₜ ↥(Q '' (S ∩ frontier E)) :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.Set.imageOfInjOn Q _ (Q.injOn.mono hCQ))
        ((Q.continuousOn.mono hCQ).domRestrict.subtype_mk _)
    let HJ := H.trans J
    let C := HJ.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
      have aiS : HJ ⁻¹' {y} = {HJ.symm y} := by
        ext x
        exact HJ.toEquiv.eq_symm_apply.symm
      rw [aiS]
      exact isConnected_singleton
    exact Nat.card_congr C.toEquiv
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Filter Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaHS
    {X α : Type*} [Qb X]
    {e : α → Qa X V3} {S E : Set X}
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    (p : P2 → X) (hp : e5 e p K.space)
    (hpi : InjOn p K.space) (hps : p '' K.space ⊆ S ∩ E)
    (T : Qa X V3)
    (hT : ∀ i,(e i).symm.trans T ∈ jz V3)
    (hS : ∀ y ∈ T.source,y ∈ S ↔ T y 1 = 0)
    (hE : (∀ y ∈ T.source,y ∈ E ↔ 0 ≤ T y 0) ∨
      (∀ y ∈ T.source,y ∈ E ↔ T y 0 ≤ 0))
    {x : P2} (hx : x ∈ K.space) (hxT : p x ∈ T.source) (hTx : T (p x) = 0) :
    x ∉ interior K.space := by
  intro aga
  obtain ⟨N,W,hN,hNK,hW,hxW,hWN,hNT,aae⟩ :=
    hp.eBY K hK T hT ⟨x,hx⟩ hxT
  have hxN : x ∈ N.space := hWN ⟨⟨x,hx⟩,hxW,rfl⟩
  obtain ⟨U,hU,hUW⟩ :=
    (mem_nhds_subtype K.space ⟨x,hx⟩ W).mp (hW.mem_nhds hxW)
  have aaHT : x ∈ interior N.space := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Filter.inter_mem (mem_interior_iff_mem_nhds.mp aga) hU)
    rintro z ⟨hzK,hzU⟩
    exact hWN ⟨⟨z,hzK⟩,hUW hzU,rfl⟩
  let pr : V3 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 2)).toContinuousAffineMap
  let f : P2 → P2 := pr ∘ T ∘ p
  have hf : fF f N.space := aae.postcomp pr
  have hzero (z : P2) (hz : z ∈ N.space) : T (p z) 1 = 0 :=
    (hS _ (hNT hz)).mp (hps (mem_image_of_mem p (hNK hz))).1
  have hfi : InjOn f N.space := by
    intro z hz w hw hzw
    apply hpi (hNK hz) (hNK hw)
    apply T.injOn (hNT hz) (hNT hw)
    have h0 : T (p z) 0 = T (p w) 0 := congrArg Prod.fst hzw
    have h2 : T (p z) 2 = T (p w) 2 := congrArg Prod.snd hzw
    funext i
    fin_cases i
    · exact h0
    · exact (hzero z hz).trans (hzero w hw).symm
    · exact h2
  have hf0 : f x = 0 := by
    change pr (T (p x)) = 0
    rw [hTx]
    rfl
  have hi : f x ∈ interior (f '' N.space) :=
    hf.ciM rfl hfi aaHT
  rw [hf0] at hi
  rcases hE with hE | hE
  · have hs : f '' N.space ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hE _ (hNT hz)).mp (hps (mem_image_of_mem p (hNK hz))).2,mem_univ _⟩
    have hh := interior_mono hs hi
    rw [interior_prod_eq,interior_Ici,interior_univ] at hh
    exact (lt_irrefl (0 : ℝ)) hh.1
  · have hs : f '' N.space ⊆ Iic (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hE _ (hNT hz)).mp (hps (mem_image_of_mem p (hNK hz))).2,mem_univ _⟩
    have hh := interior_mono hs hi
    rw [interior_prod_eq,interior_Iic,interior_univ] at hh
    exact (lt_irrefl (0 : ℝ)) hh.1
theorem aaHU
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {S E : Set X}
    (he : j3 e E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    {B : Set P2} (hBK : B ⊆ K.space)
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E)
    (kZ : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ B)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0) :
    B ⊆ frontier K.space := by
  intro x hx
  have hxK := hBK hx
  have hxp := hps.subset (mem_image_of_mem p hxK)
  have hxf := (kZ x hxK).mpr hx
  obtain ⟨H,hxH,hH0,hHe,hHS,hHE⟩ := mD (p x) ⟨hxp.1,hxf⟩
  obtain ⟨T,hxT,hT0,hTe,hTS,_,hTE⟩ :=
    qSc he hxf H hxH hH0 hHe hHS hHE
  rw [(K.adC hK).isClosed.frontier_eq]
  exact ⟨hxK,aaHS
    K hK p hp hpi hps.subset T hTe hTS hTE hxK hxT hT0⟩
theorem oG.mI9
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {S E : Set X}
    (s : oG e S) (he : j3 e E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    {B : Set P2} (hBK : B ⊆ K.space)
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E)
    (kZ : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ B)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0) :
    frontier K.space = B := by
  apply Subset.antisymm
  · intro x hx
    have hxK := (K.adC hK).isClosed.frontier_subset hx
    by_contra hxB
    exact hx.2 (s.qTC he K hK p hp hpi hps kZ ⟨hxK,hxB⟩)
  · exact aaHU he K hK hBK p hp hpi hps kZ mD
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Filter Geometry Topology Metric
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaKn
    {K B : Set P2} {M C : Set V3} (hCM : C ⊆ M)
    (hC : Convex ℝ C) (hMC : M ⊆ closure C)
    (H : Qa K M)
    (lP : ∀ z ∈ H.source,(H z : V3) ∈ C ↔ (z : P2) ∉ B)
    {x : K} (hx : x ∈ H.source)
    {O : Set P2} (hO : IsOpen O) (xQ : (x : P2) ∈ O) :
    ∃ V : Set P2, IsOpen V ∧ (x : P2) ∈ V ∧ V ⊆ O ∧
      IsPreconnected (V ∩ (K \ B)) ∧ V ∩ K ⊆ closure (V ∩ (K \ B)) := by
  let U : Set K := Subtype.val ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_subtype_val
  have hHU : IsOpen (H '' (H.source ∩ U)) := H.isOpen_image_source_inter hU
  obtain ⟨W,hW,aTi⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hHU
  have hxW : (H x : V3) ∈ W := by
    change H x ∈ Subtype.val ⁻¹' W
    rw [aTi]
    exact ⟨x,⟨hx,xQ⟩,rfl⟩
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW _ hxW
  let kfc : Set M := Subtype.val ⁻¹' Metric.ball (H x : V3) r
  have eej : kfc ⊆ H.target := by
    intro y hy
    have hyW : y ∈ Subtype.val ⁻¹' W := hrW hy
    rw [aTi] at hyW
    obtain ⟨z,hz,rfl⟩ := hyW
    exact H.map_source hz.1
  let mKP := H.source ∩ H ⁻¹' kfc
  have aaKo : IsOpen mKP := H.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)
  obtain ⟨V0,hV0,iPc⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp aaKo
  let V := V0 ∩ O
  have hVeq : (Subtype.val : K → P2) ⁻¹' V = mKP := by
    apply Subset.antisymm
    · intro y hy
      exact iPc.subset hy.1
    · intro y hy
      refine ⟨iPc.symm.subset hy,?_⟩
      have hh : H y ∈ H '' (H.source ∩ U) := by
        rw [←aTi]
        exact hrW hy.2
      obtain ⟨z,hz,hzy⟩ := hh
      exact (H.injOn hz.1 hy.1 hzy) ▸ hz.2
  have hxV : (x : P2) ∈ V := hVeq.symm.subset
    ⟨hx,mem_ball_self hr⟩
  let iPd : Set M := kfc ∩ Subtype.val ⁻¹' C
  have cBv : Subtype.val '' iPd = Metric.ball (H x : V3) r ∩ C := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y,hCM hy.2⟩,hy,rfl⟩
  have mKQ : IsPreconnected iPd := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [cBv]
    exact ((convex_ball _ _).inter hC).isPreconnected
  have gHq : (fun z : M => (H.symm z : P2)) '' iPd = V ∩ (K \ B) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzt := eej hz.1
      have hzs := H.map_target hzt
      have hzV : H.symm z ∈ mKP := by
        refine ⟨hzs,?_⟩
        change H (H.symm z) ∈ kfc
        rw [H.right_inv hzt]
        exact hz.1
      refine ⟨hVeq.symm.subset hzV,(H.symm z).property,?_⟩
      exact (lP _ hzs).mp (by rw [H.right_inv hzt]; exact hz.2)
    · rintro ⟨hyV,hyK,hyB⟩
      let z : K := ⟨y,hyK⟩
      have hz := hVeq.subset (show z ∈ Subtype.val ⁻¹' V from hyV)
      refine ⟨H z,⟨hz.2,(lP z hz.1).mpr hyB⟩,?_⟩
      exact congrArg Subtype.val (H.left_inv hz.1)
  have hcont : ContinuousOn (fun z : M => (H.symm z : P2)) H.target :=
    continuous_subtype_val.comp_continuousOn H.symm.continuousOn
  refine ⟨V,hV0.inter hO,hxV,inter_subset_right,?_,?_⟩
  · rw [←gHq]
    exact mKQ.image _ (hcont.mono (fun _ hz => eej hz.1))
  · rintro y ⟨hyV,hyK⟩
    let z : K := ⟨y,hyK⟩
    have hz := hVeq.subset (show z ∈ Subtype.val ⁻¹' V from hyV)
    have hcl : H z ∈ closure iPd := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,cBv]
      exact isOpen_ball.inter_closure ⟨hz.2,hMC (H z).property⟩
    have hh := ((hcont.continuousWithinAt (H.map_source hz.1)).mono
      (fun _ hw => eej hw.1)).mem_closure hcl
      (show MapsTo (fun z : M => (H.symm z : P2)) iPd (V ∩ (K \ B)) from
        fun _ hw => gHq.subset (mem_image_of_mem _ hw))
    simpa only [H.left_inv hz.1] using hh
theorem aaKp
    (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3)
    (hu : psi.contLinear u = 1) (hv : ell.contLinear v = 1)
    (hpv : psi.contLinear v = 0) :
    {z | ell z = 0 ∧ 0 ≤ psi z} ⊆ closure {z | ell z = 0 ∧ 0 < psi z} := by
  intro z hz
  let d := u - ell.contLinear u • v
  have hld : ell.contLinear d = 0 := by
    change ell.contLinear (u - ell.contLinear u • v) = 0
    rw [map_sub,map_smul,hv]
    simp
  have hpd : psi.contLinear d = 1 := by
    change psi.contLinear (u - ell.contLinear u • v) = 1
    rw [map_sub,map_smul,hu,hpv]
    simp
  let f : ℝ → V3 := fun t => t • d + z
  have hf : Continuous f := by fun_prop
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hm : MapsTo f (Ioi (0 : ℝ)) {z | ell z = 0 ∧ 0 < psi z} := by
    intro t ht
    constructor
    · change ell (t • d + z) = 0
      change ell (t • d +ᵥ z) = 0
      rw [ell.map_vadd,map_smul]
      simp [hld,hz.1]
    · change 0 < psi (t • d + z)
      change 0 < psi (t • d +ᵥ z)
      rw [psi.map_vadd,map_smul]
      simpa [hpd] using add_pos_of_pos_of_nonneg ht hz.2
  have hh := hf.continuousWithinAt.mem_closure hzero hm
  simpa only [f,zero_smul,zero_add] using hh
theorem oG.aaJw
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {S E : Set X}
    (s : oG e S) (he : j3 e E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2}
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E)
    (kZ : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ B)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0) :
    ∀ x ∈ K.space, ∀ O : Set P2, IsOpen O → x ∈ O →
      ∃ V : Set P2, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
        IsPreconnected (V ∩ (K.space \ B)) ∧
        V ∩ K.space ⊆ closure (V ∩ (K.space \ B)) := by
  classical
  let _ : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let H0 : K.space ≃ₜ ↥(S ∩ E) :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn p K.space hpi)
      (hp.continuousOn.domRestrict.subtype_mk _)).trans (Homeomorph.setCongr hps)
  have hH0 (z : K.space) : (H0 z : X) = p z := rfl
  intro x hx O hO xQ
  have ftA := hps.subset (mem_image_of_mem p hx)
  obtain ⟨T,hxT,_,hcase⟩ := s.qSH he mD (p x) ftA
  have transport (M C : Set V3) (hCM : C ⊆ M) (hC : Convex ℝ C)
      (hdense : M ⊆ closure C)
      (hlocal : ∀ y ∈ T.source,y ∈ S ∩ E ↔ T y ∈ M)
      (lP : ∀ y ∈ T.source,y ∈ S ∩ E →
        (T y ∈ C ↔ y ∉ frontier E)) :
      ∃ V : Set P2, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
        IsPreconnected (V ∩ (K.space \ B)) ∧
        V ∩ K.space ⊆ closure (V ∩ (K.space \ B)) := by
    have himage : T.IsImage (S ∩ E) M := fun _ hy => (hlocal _ hy).symm
    obtain ⟨r,hrs,_,aDn,_⟩ := himage.kfd ⟨p x,ftA⟩ hxT
    let H := H0.toOpenPartialHomeomorph.trans r
    have hxH : (⟨x,hx⟩ : K.space) ∈ H.source := by
      exact ⟨mem_univ _,hrs.symm.subset hxT⟩
    have hval (z : K.space) (hz : z ∈ H.source) : (H z : V3) = T (p z) :=
      aDn (H0 z) hz.2
    apply aaKn hCM hC hdense H ?_ hxH hO xQ
    intro z hz
    rw [hval z hz]
    have hzT : p z ∈ T.source := hrs.subset hz.2
    exact (lP (p z) hzT (hps.subset (mem_image_of_mem p z.property))).trans
      (not_congr (kZ z z.property))
  rcases hcase with ⟨ell,v,_,hlocal,hdis⟩ | ⟨ell,psi,u,v,hu,hv,hpv,hlocal,lW⟩
  · let M : Set V3 := {z | ell z = 0}
    have hM : Convex ℝ M := (convex_singleton (0 : ℝ)).affine_preimage ell.toAffineMap
    apply transport M M subset_rfl hM subset_closure hlocal
    intro y hy iPe
    have hm := (hlocal y hy).mp iPe
    have hn : y ∉ frontier E := fun hf => disjoint_left.mp hdis hy ⟨iPe.1,hf⟩
    exact iff_of_true hm hn
  · let M : Set V3 := {z | ell z = 0 ∧ 0 ≤ psi z}
    let C : Set V3 := {z | ell z = 0 ∧ 0 < psi z}
    have hCM : C ⊆ M := fun _ hz => ⟨hz.1,hz.2.le⟩
    have hC : Convex ℝ C :=
      ((convex_singleton (0 : ℝ)).affine_preimage ell.toAffineMap).inter
        ((convex_Ioi (0 : ℝ)).affine_preimage psi.toAffineMap)
    apply transport M C hCM hC (aaKp ell psi u v hu hv hpv) hlocal
    intro y hy iPe
    have hm := (hlocal y hy).mp iPe
    constructor
    · intro hz hf
      have hh := (lW y hy).mp ⟨iPe.1,hf⟩
      exact (ne_of_gt hz.2) hh.2
    · intro hn
      refine ⟨hm.1,lt_of_le_of_ne hm.2 ?_⟩
      intro hh
      exact hn ((lW y hy).mpr ⟨hm.1,hh.symm⟩).2
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
theorem aaJb
    {K B A U W : Set P2} (hA : c8 P2 A (U ∪ W))
    (hAK : A ⊆ K) (hUB : U ⊆ B) (hW : IsClosed W)
    (hB : Disjoint B (interior K))
    (hlocal : ∀ x ∈ K, ∀ O : Set P2, IsOpen O → x ∈ O →
      ∃ V : Set P2, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
        IsPreconnected (V ∩ (K \ B)) ∧ V ∩ K ⊆ closure (V ∩ (K \ B))) :
    IsOpen ((Subtype.val : K → P2) ⁻¹' (A \ W)) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V,hV,hxV,hVO,hconn,hdense⟩ := hlocal x x.property Wᶜ hW.isOpen_compl hx.2
  have an3 : (x : P2) ∈ closure (interior A) :=
    (hA.bJ9 rfl).symm ▸ hx.1
  obtain ⟨y,hyV,hyA⟩ := mem_closure_iff.mp an3 V hV hxV
  have aMC : y ∈ V ∩ (K \ B) :=
    ⟨hyV,hAK (interior_subset hyA),fun hyB =>
      disjoint_left.mp hB hyB (interior_mono hAK hyA)⟩
  have hcover : V ∩ (K \ B) ⊆ interior A ∪ Aᶜ := by
    intro z hz
    by_cases hzA : z ∈ A
    · apply Or.inl
      apply (mem_interior_iff_notMem_frontier hzA).mpr
      intro hzF
      have brL := (hA.aGR rfl).subset hzF
      rcases brL with hzU | hzW
      · exact hz.2.2 (hUB hzU)
      · exact hVO hz.1 hzW
    · exact Or.inr hzA
  have kH : V ∩ (K \ B) ⊆ interior A := by
    rcases hconn.subset_or_subset isOpen_interior hA.isCompact.isClosed.isOpen_compl
        (disjoint_left.mpr fun _ hi hn => hn (interior_subset hi)) hcover with h | h
    · exact h
    · exact (h aMC (interior_subset hyA)).elim
  have hVA : V ∩ K ⊆ A := by
    intro z hz
    have h := closure_mono kH (hdense hz)
    rwa [hA.bJ9 rfl] at h
  refine ⟨Subtype.val ⁻¹' V,?_,hV.preimage continuous_subtype_val,hxV⟩
  intro z hz
  exact ⟨hVA ⟨hz,z.property⟩,hVO hz⟩
theorem aaJc
    {K A U W : Set P2} (hK : Qe K)
    (hA : c8 P2 A (U ∪ W)) (hAK : A ⊆ K)
    (hopen : IsOpen ((Subtype.val : K → P2) ⁻¹' (A \ W))) :
    ∃ B : Set P2, Qe B ∧ A ∪ B = K ∧ A ∩ B = W := by
  let B := K \ (A \ W)
  have hrel : IsClosed ((Subtype.val : K → P2) ⁻¹' B) := by
    have heq : ((Subtype.val : K → P2) ⁻¹' B) =
        ((Subtype.val : K → P2) ⁻¹' (A \ W))ᶜ := by
      ext x
      simp only [B,mem_preimage,mem_sdiff,x.property,true_and,mem_compl_iff]
    rw [heq]
    exact hopen.isClosed_compl
  have hB : IsClosed B := by
    have hemb := hK.isClosed.isClosedEmbedding_subtypeVal
    have himage : Subtype.val '' ((Subtype.val : K → P2) ⁻¹' B) = B := by
      exact image_preimage_eq_of_subset (fun _ hx => ⟨⟨_,hx.1⟩,rfl⟩)
    rw [←himage]
    exact hemb.isClosedMap _ hrel
  refine ⟨B,hK.of_isClosed_subset hB sdiff_subset,?_,?_⟩
  · ext x
    constructor
    · exact fun h => h.elim (fun hx => hAK hx) And.left
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx,fun h => hxA h.1⟩
  · ext x
    constructor
    · intro h
      by_contra hxW
      exact h.2.2 ⟨h.1,hxW⟩
    · intro hx
      have hxA := hA.1 (Or.inr hx)
      exact ⟨hxA,hAK hxA,fun h => h.2 hx⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaJG
    {X ι E : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {N C qN qC W : Set E} (hN : c8 P2 N qN)
    (hC : c8 P2 C qC) (hNJ : N ⊆ J.space)
    (hcover : J.space ⊆ N ∪ C) (ajN : N ∩ C = W)
    {f g : E → X} (hf : e5 e f J.space) (hfi : InjOn f J.space)
    (hg : e5 e g N) (hgi : InjOn g N) (hfix : EqOn g f W)
    (htrace : ∀ x ∈ N, g x ∈ f '' J.space ↔ x ∈ W) :
    ∃ k : E → X, e5 e k J.space ∧ InjOn k J.space ∧
      IsEmbedding (fun x : J.space ↦ k x) ∧
      EqOn k g N ∧ EqOn k f (J.space ∩ C) ∧
      k '' J.space = (g '' N) ∪ (f '' (J.space ∩ C)) := by
  have mKB := hN
  have cVf := hC
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKN, _⟩, _⟩, _⟩ := mKB
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLC, _⟩, _⟩, _⟩ := cVf
  obtain ⟨M, hM, hMs⟩ := J.a2f L hJ hL
  rw [hLC] at hMs
  have oL : N ∪ (J.space ∩ C) = J.space := by
    apply Subset.antisymm (union_subset hNJ inter_subset_left)
    intro x hx
    rcases hcover hx with hn | hc
    · exact Or.inl hn
    · exact Or.inr ⟨hx, hc⟩
  have agh : N ∩ (J.space ∩ C) = W := by
    rw [← ajN]
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hNJ h.1, h.2⟩⟩
  have hgK : e5 e g K.space := hKN.symm ▸ hg
  have hfM : e5 e f M.space :=
    hf.restrict_finite M hM (hMs.subset.trans inter_subset_left)
  obtain ⟨k, hk, hkN, hkC⟩ := _root_.dO.bJ8 he K M hK hM
    hgK hfM (fun x hx hy ↦ hfix (agh.subset ⟨hKN.subset hx, hMs.subset hy⟩))
  have dYe : EqOn k g N := hKN ▸ hkN
  have dIm : EqOn k f (J.space ∩ C) := hMs ▸ hkC
  have hkJ : e5 e k J.space := by
    simpa only [hKN, hMs, oL] using hk
  have mD (x y : E) (hx : x ∈ N) (hy : y ∈ J.space ∩ C) (hxy : k x = k y) : x = y := by
    have hgxy : g x = f y := (dYe hx).symm.trans (hxy.trans (dIm hy))
    have hxW : x ∈ W := (htrace x hx).mp ⟨y, hy.1, hgxy.symm⟩
    exact hfi (hNJ hx) hy.1 ((hfix hxW).symm.trans hgxy)
  have hki : InjOn k J.space := by
    intro x hx y hy hxy
    rcases oL.superset hx with hx | hx <;> rcases oL.superset hy with hy | hy
    · exact hgi hx hy ((dYe hx).symm.trans (hxy.trans (dYe hy)))
    · exact mD x y hx hy hxy
    · exact (mD y x hy hx hxy.symm).symm
    · exact hfi hx.1 hy.1 ((dIm hx).symm.trans (hxy.trans (dIm hy)))
  let : CompactSpace J.space := isCompact_iff_compactSpace.mp (J.adC hJ)
  have hke : IsEmbedding (fun x : J.space ↦ k x) :=
    (hkJ.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy ↦ Subtype.ext (hki x.property y.property hxy))).isEmbedding
  refine ⟨k,hkJ,hki,hke,dYe,dIm,?_⟩
  conv_lhs => rw [←oL,image_union,image_congr dYe,image_congr dIm]
theorem aaJH
    {X ι E κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {A R : Set X}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {q N C qN qC W : Set E} (aSZ : c8 P2 J.space q)
    (hN : c8 P2 N qN) (hC : c8 P2 C qC)
    (hNJ : N ⊆ J.space) (hcover : J.space ⊆ N ∪ C) (ajN : N ∩ C = W)
    {f v g u : E → X} (hf : e5 e f J.space) (hfi : InjOn f J.space)
    (hfR : MapsTo f J.space R) (aBq : ∀ x ∈ J.space,f x ∈ frontier R ↔ x ∈ q)
    (hv : e5 e v N) (hvi : InjOn v N) (f7l : EqOn v f W)
    (mKC : ∀ x ∈ N,v x ∈ f '' J.space ↔ x ∈ W)
    (hvR : MapsTo v N R) (dIl : ∀ x ∈ N,v x ∈ frontier R ↔ x ∈ q)
    (hg : e5 e g N) (hgi : InjOn g N) (a5W : EqOn g f W)
    (eCl : ∀ x ∈ N,g x ∈ f '' J.space ↔ x ∈ W)
    (e1z : Disjoint (g '' N) A)
    (H : C(↥(Icc (0 : ℝ) 1) × ↥N,X))
    (hH0 : ∀ x : N,H (⟨0,by norm_num⟩,x) = v x)
    (hH1 : ∀ x : N,H (⟨1,by norm_num⟩,x) = g x)
    (hHR : ∀ z,H z ∈ R)
    (bDZ : ∀ z,H z ∈ frontier R ↔ v z.2 ∈ frontier R)
    (auH : ∀ z,(z.2:E) ∈ W → H z = v z.2)
    (hu : ContinuousOn u J.space) (huq : ∀ x ∈ q,u x ∈ frontier R)
    (hne : ¬∃ F : C(J.space,frontier R),∀ x : q,(F ⟨x,aSZ.1 x.property⟩:X) = u x)
    (iO8 : C(↥(Icc (0 : ℝ) 1) × ↥(v '' N ∪ f '' (J.space ∩ C)),X))
    (aaJI : ∀ z : ↥(v '' N ∪ f '' (J.space ∩ C)),iO8 (⟨1,by norm_num⟩,z) = z)
    (aaJJ : ∀ z,iO8 z ∈ frontier R ↔ (z.2:X) ∈ frontier R)
    (aaJK : Function.Injective (fun z => iO8 (⟨0,by norm_num⟩,z)))
    (aaJL : u '' J.space ⊆ Set.range (fun z => iO8 (⟨0,by norm_num⟩,z)))
    (pieces : κ → Set E) (hclosed : ∀ i,IsClosed (pieces i))
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (aiE : ⋃ i,pieces i = J.space ∩ f ⁻¹' A) (hconn : ∀ i,IsConnected (pieces i))
    (a3i : ((J.space ∩ f ⁻¹' A) \ C).Nonempty) :
    ∃ k : E → X,e5 e k J.space ∧
      IsEmbedding (fun x : J.space => k x) ∧ MapsTo k J.space R ∧
      EqOn k f (J.space ∩ C) ∧
      (∀ x ∈ J.space,k x ∈ frontier R ↔ x ∈ q) ∧
      J.space ∩ k ⁻¹' A = (J.space ∩ f ⁻¹' A) ∩ C ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' A : Set E)) <
        Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' A : Set E)) ∧
      (¬∃ F : C(J.space,frontier R),∀ x : q,(F ⟨x,aSZ.1 x.property⟩:X) = k x) ∧
      ∃ O : Set X,IsOpen O ∧ A ∩ (k '' J.space) ⊆ O ∧
        ∀ z ∈ O,z ∈ k '' J.space ↔ z ∈ f '' J.space := by
  obtain ⟨j,hj,hji,_,hjN,hjC,brG⟩ := aaJG he J hJ
    hN hC hNJ hcover ajN hf hfi hv hvi f7l mKC
  have hjR : MapsTo j J.space R := by
    intro x hx
    rcases hcover hx with hn | hc
    · rw [hjN hn]; exact hvR hn
    · rw [hjC ⟨hx,hc⟩]; exact hfR hx
  have brJ (x : E) (hx : x ∈ J.space) : j x ∈ frontier R ↔ x ∈ q := by
    rcases hcover hx with hn | hc
    · rw [hjN hn]; exact dIl x hn
    · rw [hjC ⟨hx,hc⟩]; exact aBq x hx
  have cF6 := aaJM aSZ aSZ.1 hu huq
    hj.continuousOn hji brG brJ iO8 aaJI aaJJ aaJK aaJL hne
  obtain ⟨k,hk,_,hke,hkN,hkC,aMM,gQT,dgC⟩ :=
    qUm he J hJ hN hC hNJ hcover ajN
      hf hfi hg hgi a5W eCl e1z pieces hclosed hdis aiE hconn a3i
  obtain ⟨G,hG0,hG1,hGR,bpx,_⟩ := aaJN
    hN.isCompact.isClosed hC.isCompact.isClosed hcover ajN hj.continuousOn hkN
    (fun x hx => (hkC hx).trans (hjC hx).symm) H
    (fun x => (hH0 x).trans (hjN x.property).symm) hH1
    (fun z hz => (auH z hz).trans (hjN z.2.property).symm)
    hjR hHR (fun z => (bDZ z).trans (Iff.of_eq
      (congrArg (fun y : X => y ∈ frontier R) (hjN z.2.property).symm)))
  have aRx (x : E) (hx : x ∈ J.space) : k x ∈ frontier R ↔ x ∈ q := by
    rw [←hG1 ⟨x,hx⟩]
    exact (bpx _).trans (brJ x hx)
  refine ⟨k,hk,hke,?_,hkC,aRx,gQT,dgC,?_,?_⟩
  · intro x hx
    rw [←hG1 ⟨x,hx⟩]
    exact hGR _
  · exact qUn aSZ hj.continuousOn hk.continuousOn
      (fun x hx => (brJ x (aSZ.1 hx)).mpr hx) G hG0 hG1 bpx cF6
  · have oL : J.space = N ∪ (J.space ∩ C) := by
      apply Subset.antisymm
      · intro x hx
        exact (hcover hx).elim Or.inl (fun hc => Or.inr ⟨hx,hc⟩)
      · exact union_subset hNJ inter_subset_left
    have b0H : f '' J.space = (f '' (J.space ∩ C)) ∪ (f '' N) := by
      conv_lhs => rw [oL,image_union]
      exact union_comm _ _
    have hboth : (f '' (J.space ∩ C)) ∩ (f '' N) ⊆ g '' N := by
      rintro z ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
      have hxy := hfi hx.1 (hNJ hy) (hxz.trans hyz.symm)
      subst y
      exact ⟨x,hy,(a5W (ajN.subset ⟨hy,hx.2⟩)).trans hxz⟩
    exact mKD
      (hN.isCompact.image_of_continuousOn (hf.continuousOn.mono hNJ)).isClosed
      (hN.isCompact.image_of_continuousOn hg.continuousOn).isClosed b0H
      (aMM.trans (union_comm _ _)) hboth e1z
end PoincareMT.aY.dO.Annuli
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
theorem uY.qSz
    {X α F : Type*} [Qb X] [T2Space X]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : α → Qa X V3} {N E S O : Set X} {j : V2 → X}
    (P : uY e N j)
    (bDX : frontier N = N ∩ (frontier E ∪ S))
    (hPO : MapsTo P.map (Disk ×ˢ I) O)
    {d U C : Set F} (hd : c8 P2 d (U ∪ C))
    (H : Disk ≃ₜ d) (hH : H.f8)
    (aRy : ∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : F) ∈ U ∪ C)
    {f : F → X} (hj : ∀ z : Disk, j z = f (H z))
    (hjU : ∀ z : Disk, j z ∈ frontier E ↔ (H z : F) ∈ U)
    (hjC : ∀ z : Disk, j z ∈ S ↔ (H z : F) ∈ C)
    (hmark : ∀ z ∈ Rim, ∀ t ∈ I,
      (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
      (P.map (z,t) ∈ S ↔ j z ∈ S)) :
    ∃ k : F × ℝ → X,
      e5 e k (d ×ˢ I) ∧ InjOn k (d ×ˢ I) ∧
      (∀ z (hz : z ∈ d ×ˢ I), k z = P.map (H.symm ⟨z.1,hz.1⟩,z.2)) ∧
      (∀ x ∈ d,k (x,0) = f x) ∧ MapsTo k (d ×ˢ I) (N ∩ O) ∧
      Nonempty (adW e (k '' (d ×ˢ I))
        (k '' (((U ∪ C) ×ˢ I) ∪ (d ×ˢ ({-1,1} : Set ℝ))))) ∧
      (∀ z ∈ d ×ˢ I,k z ∈ frontier E ↔ z.1 ∈ U) ∧
      (∀ z ∈ d ×ˢ I,k z ∈ S ↔ z.1 ∈ C) ∧
      k '' (d ×ˢ I) ∩ frontier E = k '' (U ×ˢ I) ∧
      k '' (d ×ˢ I) ∩ S = k '' (C ×ˢ I) ∧
      k '' (U ×ˢ I) ∩ S = k '' ((U ∩ C) ×ˢ I) ∧
      (k '' (((U ∪ C) ×ˢ I) ∪ (d ×ˢ ({-1,1} : Set ℝ)))) ∩ frontier E =
        k '' (U ×ˢ I) ∧
      ((k '' (((U ∪ C) ×ˢ I) ∪ (d ×ˢ ({-1,1} : Set ℝ)))) \ k '' (U ×ˢ I)).Nonempty := by
  obtain ⟨r,hr,aDn⟩ := hH.symm
  have aLk : MapsTo r d Disk := by
    intro x hx
    rw [←aDn ⟨x,hx⟩]
    exact (H.symm ⟨x,hx⟩).property
  have hrinj : InjOn r d := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.symm.injective (Subtype.ext
      ((aDn ⟨x,hx⟩).trans (hxy.trans (aDn ⟨y,hy⟩).symm))))
  have hHr (x : F) (hx : x ∈ d) : (H ⟨r x,aLk hx⟩ : F) = x := by
    have hh : (⟨r x,aLk hx⟩ : Disk) = H.symm ⟨x,hx⟩ := Subtype.ext (aDn ⟨x,hx⟩).symm
    rw [hh,H.apply_symm_apply]
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJI,_⟩,_⟩,_⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  have hid : fF (id : ℝ → ℝ) I :=
    ⟨J,hJ,hJI,J.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let G := Prod.map r (id : ℝ → ℝ)
  have hG : fF G (d ×ˢ I) := hr.prodMap hid
  have a6r : MapsTo G (d ×ˢ I) (Disk ×ˢ I) := fun z hz => ⟨aLk hz.1,hz.2⟩
  let k := P.map ∘ G
  have hk : e5 e k (d ×ˢ I) := by
    obtain ⟨K,hK,hKs,hKf⟩ := hG
    rw [←hKs]
    exact P.polyhedral.afH K hK ⟨K,hK,rfl,hKf⟩
      (fun z hz => a6r (hKs.subset hz))
  have hki : InjOn k (d ×ˢ I) := by
    intro z hz w hw hzw
    have hh := P.injective (a6r hz) (a6r hw) hzw
    exact Prod.ext (hrinj hz.1 hw.1 (congrArg Prod.fst hh))
      (show z.2 = w.2 from congrArg (fun z : V2 × ℝ => z.2) hh)
  have c7g {T : Set X} {A : Set F} (hT : T ⊆ frontier E ∪ S)
      (hA : A ⊆ U ∪ C) (hjT : ∀ z : Disk,j z ∈ T ↔ (H z : F) ∈ A)
      (hPT : ∀ z ∈ Rim,∀ t ∈ I,P.map (z,t) ∈ T ↔ j z ∈ T)
      (z : F × ℝ) (hz : z ∈ d ×ˢ I) : k z ∈ T ↔ z.1 ∈ A := by
    have heq := hHr z.1 hz.1
    constructor
    · intro hmem
      have hfr : P.map (G z) ∈ frontier N := bDX.symm.subset
        ⟨P.inside (a6r hz),hT hmem⟩
      have lW := (P.proper (G z) (a6r hz)).mp hfr
      have hcen := (hPT (r z.1) lW z.2 hz.2).mp hmem
      exact heq ▸ (hjT ⟨r z.1,aLk hz.1⟩).mp hcen
    · intro hmem
      have hcenter : j (r z.1) ∈ T := (hjT ⟨r z.1,aLk hz.1⟩).mpr (heq.symm ▸ hmem)
      have lW : r z.1 ∈ Rim := (aRy ⟨r z.1,aLk hz.1⟩).mpr (heq.symm ▸ hA hmem)
      exact (hPT (r z.1) lW z.2 hz.2).mpr hcenter
  have hkU := c7g subset_union_left subset_union_left hjU
    (fun z hz t ht => (hmark z hz t ht).1)
  have hkC := c7g subset_union_right subset_union_right hjC
    (fun z hz t ht => (hmark z hz t ht).2)
  have hUA : U ⊆ d := subset_union_left.trans hd.1
  have hCA : C ⊆ d := subset_union_right.trans hd.1
  have himage {A : Set F} {T : Set X} (hAd : A ⊆ d)
      (hmem : ∀ z ∈ d ×ˢ I,k z ∈ T ↔ z.1 ∈ A) :
      k '' (d ×ˢ I) ∩ T = k '' (A ×ˢ I) := by
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hx⟩
      exact ⟨z,⟨(hmem z hz).mp hx,hz.2⟩,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨⟨z,⟨hAd hz.1,hz.2⟩,rfl⟩,(hmem z ⟨hAd hz.1,hz.2⟩).mpr hz.1⟩
  refine ⟨k,hk,hki,?_,?_,fun z hz => ⟨P.inside (a6r hz),hPO (a6r hz)⟩,
    bUI (hd.prod (aa2 (by norm_num : (-1 : ℝ) < 1)))
      (ContinuousLinearEquiv.ofFinrankEq (by simp)) hk Subset.rfl hki,
    hkU,hkC,himage hUA hkU,himage hCA hkC,?_,?_,?_⟩
  · intro z hz
    change P.map (r z.1,z.2) = _
    rw [←aDn ⟨z.1,hz.1⟩]
  · intro x hx
    change P.map (r x,0) = f x
    rw [P.central (r x) (aLk hx),hj ⟨r x,aLk hx⟩,hHr x hx]
  · apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hx⟩
      exact ⟨z,⟨⟨hz.1,(hkC z ⟨hUA hz.1,hz.2⟩).mp hx⟩,hz.2⟩,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨⟨z,⟨hz.1.1,hz.2⟩,rfl⟩,(hkC z ⟨hUA hz.1.1,hz.2⟩).mpr hz.1.2⟩
  · apply Subset.antisymm
    · intro x hx
      apply (himage hUA hkU).subset
      refine ⟨?_,hx.2⟩
      obtain ⟨z,hz,rfl⟩ := hx.1
      refine ⟨z,?_,rfl⟩
      rcases hz with hz | hz
      · exact ⟨hd.1 hz.1,hz.2⟩
      · exact ⟨hz.1,by rcases hz.2 with ht | ht <;> rw [ht] <;> norm_num⟩
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨⟨z,Or.inl ⟨Or.inl hz.1,hz.2⟩,rfl⟩,(hkU z ⟨hUA hz.1,hz.2⟩).mpr hz.1⟩
  · obtain ⟨x,hxd,hxq⟩ := hd.sdiff_nonempty
    refine ⟨k (x,1),⟨(x,1),Or.inr ⟨hxd,Or.inr rfl⟩,rfl⟩,?_⟩
    rintro ⟨z,hz,hzx⟩
    have heq := hki ⟨hUA hz.1,hz.2⟩ ⟨hxd,by norm_num⟩ hzx
    have hxU : x ∈ U := (show z.1 = x from congrArg Prod.fst heq) ▸ hz.1
    exact hxq (Or.inl hxU)
theorem aaHt
    {X α F : Type*} [Qb X] [T2Space X]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : α → Qa X V3}
    {d U : Set F} {a b : F} (hU : c8 ℝ U {a,b}) (hab : a ≠ b)
    (hUd : U ⊆ d) {k : F × ℝ → X}
    (hk : e5 e k (d ×ˢ I)) (hki : InjOn k (d ×ˢ I)) :
    ∃ r : P2 → X,
      e5 e r (Icc (0 : ℝ) 1 ×ˢ I) ∧
      InjOn r (Icc (0 : ℝ) 1 ×ˢ I) ∧
      r '' (Icc (0 : ℝ) 1 ×ˢ I) = k '' (U ×ˢ I) ∧
      r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) = k '' (U ×ˢ ({-1,1} : Set ℝ)) ∧
      (∀ t ∈ I,r (0,t) = k (a,t)) ∧ (∀ t ∈ I,r (1,t) = k (b,t)) ∧
      ∃ j : V2 → X, e5 e j Disk ∧ InjOn j Disk ∧
        j '' Disk = k '' (U ×ˢ I) ∧
        j '' Rim = k '' (({a,b} ×ˢ I) ∪ (U ×ˢ ({-1,1} : Set ℝ))) := by
  obtain ⟨H,hH,hHa,hHb⟩ := hU.aDH hab
  obtain ⟨u,hu,aw6⟩ := hH
  have azI : MapsTo u (Icc (0 : ℝ) 1) U := by
    intro x hx
    rw [←aw6 ⟨x,hx⟩]
    exact (H ⟨x,hx⟩).property
  have hui : InjOn u (Icc (0 : ℝ) 1) := by
    intro x hx y hy heq
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aw6 ⟨x,hx⟩).trans (heq.trans (aw6 ⟨y,hy⟩).symm))))
  have dgx : u '' Icc (0 : ℝ) 1 = U := by
    apply Subset.antisymm (image_subset_iff.mpr azI)
    intro x hx
    obtain ⟨z,hz⟩ := H.surjective ⟨x,hx⟩
    exact ⟨z,z.property,(aw6 z).symm.trans (congrArg Subtype.val hz)⟩
  have hua : u 0 = a := (aw6 ⟨0,by norm_num⟩).symm.trans hHa
  have hub : u 1 = b := (aw6 ⟨1,by norm_num⟩).symm.trans hHb
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJI,_⟩,_⟩,_⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  have hid : fF (id : ℝ → ℝ) I :=
    ⟨J,hJ,hJI,J.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let G := Prod.map u (id : ℝ → ℝ)
  have hG : fF G (Icc (0 : ℝ) 1 ×ˢ I) := hu.prodMap hid
  have a6r : MapsTo G (Icc (0 : ℝ) 1 ×ˢ I) (d ×ˢ I) :=
    fun z hz => ⟨hUd (azI hz.1),hz.2⟩
  let r := k ∘ G
  have hr : e5 e r (Icc (0 : ℝ) 1 ×ˢ I) := by
    obtain ⟨K,hK,hKs,hKf⟩ := hG
    rw [←hKs]
    exact hk.afH K hK ⟨K,hK,rfl,hKf⟩
      (fun z hz => a6r (hKs.subset hz))
  have hri : InjOn r (Icc (0 : ℝ) 1 ×ˢ I) := by
    intro z hz w hw heq
    have hh := hki (a6r hz) (a6r hw) heq
    exact Prod.ext (hui hz.1 hw.1 (congrArg Prod.fst hh))
      (show z.2 = w.2 from congrArg (fun z : F × ℝ => z.2) hh)
  have aNN : r '' (Icc (0 : ℝ) 1 ×ˢ I) = k '' (U ×ˢ I) := by
    apply Subset.antisymm
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨G z,⟨azI hz.1,hz.2⟩,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      obtain ⟨s,hs,huz⟩ := dgx.symm.subset hz.1
      exact ⟨(s,z.2),⟨hs,hz.2⟩,by change k (u s,z.2) = k z; rw [huz]⟩
  have dIa : r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) =
      k '' (U ×ˢ ({-1,1} : Set ℝ)) := by
    apply Subset.antisymm
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨G z,⟨azI hz.1,hz.2⟩,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      obtain ⟨s,hs,huz⟩ := dgx.symm.subset hz.1
      exact ⟨(s,z.2),⟨hs,hz.2⟩,by change k (u s,z.2) = k z; rw [huz]⟩
  have aSZ : c8 P2 Disk Rim :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨B,hB,j7b⟩ := aSZ.buh
    (hU.prod (aa2 (by norm_num : (-1 : ℝ) < 1)))
  obtain ⟨v,hv,atL⟩ := hB
  have aBr : MapsTo v Disk (U ×ˢ I) := by
    intro x hx
    rw [←atL ⟨x,hx⟩]
    exact (B ⟨x,hx⟩).property
  have hvi : InjOn v Disk := by
    intro x hx y hy heq
    exact congrArg Subtype.val (B.injective (Subtype.ext
      ((atL ⟨x,hx⟩).trans (heq.trans (atL ⟨y,hy⟩).symm))))
  have qTp : MapsTo v Disk (d ×ˢ I) := fun x hx => ⟨hUd (aBr hx).1,(aBr hx).2⟩
  have hj : e5 e (k ∘ v) Disk := by
    obtain ⟨K,hK,hKs,hKf⟩ := hv
    rw [←hKs]
    exact hk.afH K hK ⟨K,hK,rfl,hKf⟩
      (fun z hz => qTp (hKs.subset hz))
  refine ⟨r,hr,hri,aNN,dIa,?_,?_,k ∘ v,hj,hki.comp hvi qTp,?_,?_⟩
  · intro t ht
    change k (u 0,t) = k (a,t)
    rw [hua]
  · intro t ht
    change k (u 1,t) = k (b,t)
    rw [hub]
  · apply Subset.antisymm
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨v z,aBr hz,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      obtain ⟨y,hy⟩ := B.surjective ⟨z,hz⟩
      exact ⟨y,y.property,congrArg k ((atL y).symm.trans (congrArg Subtype.val hy))⟩
  · apply Subset.antisymm
    · rintro x ⟨z,hz,rfl⟩
      refine ⟨v z,?_,rfl⟩
      rw [←atL ⟨z,sphere_subset_closedBall hz⟩]
      exact (j7b ⟨z,sphere_subset_closedBall hz⟩).mp hz
    · rintro x ⟨z,hz,rfl⟩
      have hzU : z ∈ U ×ˢ I :=
        (hU.prod (aa2 (by norm_num : (-1 : ℝ) < 1))).1 hz
      obtain ⟨y,hy⟩ := B.surjective ⟨z,hzU⟩
      refine ⟨y,(j7b y).mpr ?_,congrArg k ((atL y).symm.trans (congrArg Subtype.val hy))⟩
      exact (congrArg Subtype.val hy).symm ▸ hz
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.qSY
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {D T : Set X}
    (b : adW e D T)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source) : j3 e D := by
  obtain ⟨s⟩ := b.dYb
  apply s.iMU b.isCompact b.frontier_eq _ lV hcover
  refine ⟨b.aoY,b.parametrization.symm,?_⟩
  intro x
  simpa only [b.parametrization.apply_symm_apply] using b.aBy (b.parametrization.symm x)
theorem aiV.eCh
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qg L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    {x : lY ι κ L} (hx : x ∈ interior (p7 ι κ L)) :
    x ∈ frontier (closure (p7 ι κ L \ D)) ↔ x ∈ frontier D := by
  let R := p7 ι κ L
  let E := closure (R \ D)
  obtain ⟨_,_,_,_,hiE,_,_⟩ := b.bQQ he hdim hi
  have hout : E ⊆ (interior D)ᶜ := closure_minimal
    (fun _ hy hz => hy.2 (interior_subset hz)) isOpen_interior.isClosed_compl
  constructor
  · intro h
    have hxE := isClosed_closure.frontier_subset h
    have hxD : x ∈ D := by
      by_contra hn
      exact h.2 (hiE.symm ▸ And.intro hx hn)
    exact ⟨subset_closure hxD,hout hxE⟩
  · intro h
    have hc := he.e1l b.ball.isCompact.isClosed
      b.a0c b.ball.aJn
    have hxE : x ∈ E := (hc.symm.subset (subset_closure ⟨h,hx⟩)).1
    refine ⟨subset_closure hxE,?_⟩
    intro hxi
    exact (hiE.subset hxi).2 (b.ball.isCompact.isClosed.frontier_subset h)
theorem aiV.aaKa
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qg L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D S W : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hW : j3 e W) (hWS : frontier W = S)
    (hSR : S ⊆ interior (p7 ι κ L))
    (mD : ∀ x ∈ S ∩ frontier (closure (p7 ι κ L \ D)),
      ∃ H : Qa (lY ι κ L) V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i, (e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
        ∀ y ∈ H.source, y ∈ frontier (closure (p7 ι κ L \ D)) ↔ H y 0 = 0) :
    Qe (D ∩ W) ∧ j3 e (D ∩ W) ∧
      frontier (D ∩ W) = (D ∩ W) ∩ (frontier D ∪ S) := by
  have hD := b.ball.qSY he.compatible he.cover
  have hDW : j3 e (D ∩ W) := by
    apply hD.qSC hW
    intro x hx
    have hxS : x ∈ S := hWS ▸ hx.2
    have hxR := hSR hxS
    have hxE := (b.eCh he hdim hi hxR).mpr hx.1
    obtain ⟨H,hxH,hHz,hHe,hHS,hHE⟩ := mD x ⟨hxS,hxE⟩
    let G := H.restrOpen (interior (p7 ι κ L)) isOpen_interior
    refine ⟨G,⟨hxH,hxR⟩,hHz,?_,?_,?_⟩
    · intro i
      exact (e i).blG H (hHe i) isOpen_interior
    · intro y hy
      exact (b.eCh he hdim hi hy.2).symm.trans (hHE y hy.1)
    · intro y hy
      exact hWS ▸ hHS y hy.1
  refine ⟨b.ball.isCompact.inter_right hW.closed,hDW,?_⟩
  apply Subset.antisymm
  · intro x hx
    refine ⟨hDW.closed.frontier_subset hx,?_⟩
    rcases (frontier_inter_subset D W) hx with h | h
    · exact Or.inl h.1
    · exact Or.inr (hWS ▸ h.2)
  · rintro x ⟨hx,hd | hs⟩
    · exact ⟨subset_closure hx,fun h => hd.2 (interior_mono inter_subset_left h)⟩
    · exact ⟨subset_closure hx,fun h => (hWS.symm ▸ hs).2 (interior_mono inter_subset_right h)⟩
theorem aiV.aaFW
    {ι κ α F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (s : oG e S)
    (hSR : S ⊆ interior (p7 ι κ L)) :
    let X := lY ι κ L
    let E := closure (p7 ι κ L \ D)
    ∀ (_hcross : ∀ x ∈ S ∩ frontier E,
      ∃ H : OpenPartialHomeomorph X V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i, (e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
        ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0)
      {d U C : Set F} (_hd : c8 (ℝ × ℝ) d (U ∪ C))
      {f : F → X} (_hf : e5 e f d) (_hfi : InjOn f d)
      (_hfE : MapsTo f d E)
      (_hfront : f '' d ∩ frontier E = f '' U)
      (_hsphere : f '' d ∩ S = f '' C),
    ∃ W : Set X, j3 e W ∧ frontier W = S ∧
      IsCompact (E ∩ W) ∧ j3 e (E ∩ W) ∧ MapsTo f d (E ∩ W) ∧
      (∀ z ∈ d, f z ∈ frontier (E ∩ W) ↔ z ∈ U ∪ C) ∧
      frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S) ∧
      IsCompact (D ∩ W) ∧ j3 e (D ∩ W) ∧
      frontier (D ∩ W) = (D ∩ W) ∩ (frontier D ∪ S) := by
  intro X E mD d U C hd f hf hfi hfE cW aaW
  have hE := (b.bQQ he hdim hi).1
  have heE := b.dX2 he hdim hi
  obtain ⟨Q,hQ,hQS,hpair,hq,hqc,hQR⟩ := s.aard L he hdim hSR
  have kO : Disjoint (f '' (d \ (U ∪ C))) (frontier Q) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hx
    obtain ⟨y,hy,heq⟩ := aaW.subset ⟨⟨z,hz.1,rfl⟩,hQS ▸ hx⟩
    exact hz.2 (Or.inr (hfi (hd.1 (Or.inr hy)) hz.1 heq ▸ hy))
  obtain ⟨W,hW,hWS,hfW,hfWi⟩ :
      ∃ W : Set X, j3 e W ∧ frontier W = S ∧ f '' d ⊆ W ∧
        f '' (d \ (U ∪ C)) ⊆ interior W := by
    rcases aaFi hd hf.continuousOn hQ.isClosed
        hq.aJn kO with hin | hout
    · exact ⟨Q,hq,hQS,hin⟩
    · exact ⟨(interior Q)ᶜ,hqc,hq.cLC.trans hQS,hout⟩
  have heN : j3 e (E ∩ W) := by
    apply heE.qSC hW
    intro x hx
    obtain ⟨H,hxH,hHz,hHe,hHS,hHE⟩ := mD x ⟨hWS ▸ hx.2,hx.1⟩
    exact ⟨H,hxH,hHz,hHe,hHE,fun y hy => hWS ▸ hHS y hy⟩
  have hfN : MapsTo f d (E ∩ W) := fun z hz => ⟨hfE hz,hfW ⟨z,hz,rfl⟩⟩
  refine ⟨W,hW,hWS,hE.inter_right hW.closed,heN,hfN,?_,?_,
    b.aaKa he hdim hi hW hWS hSR mD⟩
  · intro z hz
    constructor
    · intro hn
      by_contra hzq
      have hzE : f z ∈ interior E := by
        apply (mem_interior_iff_notMem_frontier (hfE hz)).mpr
        intro hx
        obtain ⟨y,hy,heq⟩ := cW.subset ⟨⟨z,hz,rfl⟩,hx⟩
        exact hzq (Or.inl (hfi (hd.1 (Or.inl hy)) hz heq ▸ hy))
      exact hn.2 (by rw [interior_inter]; exact ⟨hzE,hfWi ⟨z,⟨hz,hzq⟩,rfl⟩⟩)
    · intro hzq
      refine ⟨subset_closure (hfN hz),?_⟩
      intro hint
      rcases hzq with hu | hc
      · exact (cW.symm.subset ⟨z,hu,rfl⟩).2.2 (interior_mono inter_subset_left hint)
      · exact (hWS.symm ▸ (aaW.symm.subset ⟨z,hc,rfl⟩).2).2
          (interior_mono inter_subset_right hint)
  · apply Subset.antisymm
    · intro x hx
      refine ⟨heN.closed.frontier_subset hx,?_⟩
      rcases (frontier_inter_subset E W) hx with h | h
      · exact Or.inl h.1
      · exact Or.inr (hWS ▸ h.2)
    · rintro x ⟨hx,hxf⟩
      refine ⟨subset_closure hx,?_⟩
      intro hint
      rcases hxf with hE | hS
      · exact hE.2 (interior_mono inter_subset_left hint)
      · exact (hWS.symm ▸ hS).2 (interior_mono inter_subset_right hint)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aawz
    {X : Type*} [Qb X] {A Q N : Set X} {a x : X}
    (hQA : Q ⊆ A) (hNC : N ⊆ connectedComponentIn A a) (hx : x ∈ N) :
    connectedComponentIn ((Q \ connectedComponentIn A a) ∪ N) x =
      connectedComponentIn N x := by
  let C := connectedComponentIn A a
  let Q' := (Q \ C) ∪ N
  have hsub : Q' ⊆ A := union_subset (inter_subset_left.trans hQA)
    (hNC.trans (connectedComponentIn_subset A a))
  have hCC : connectedComponentIn Q' x ⊆ C := by
    have h := connectedComponentIn_mono x hsub
    rwa [←connectedComponentIn_eq (hNC hx)] at h
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show x ∈ Q' from Or.inr hx))
    intro y hy
    rcases connectedComponentIn_subset Q' x hy with hyQ | hyN
    · exact False.elim (hyQ.2 (hCC hy))
    · exact hyN
  · exact connectedComponentIn_mono x subset_union_right
theorem aawA
    {X : Type*} [Qb X] {A Q N : Set X} {a x : X}
    (hQA : Q ⊆ A) (hNC : N ⊆ connectedComponentIn A a)
    (hx : x ∈ Q \ connectedComponentIn A a) :
    connectedComponentIn ((Q \ connectedComponentIn A a) ∪ N) x =
      connectedComponentIn Q x := by
  let C := connectedComponentIn A a
  let Q' := (Q \ C) ∪ N
  have hsub : Q' ⊆ A := union_subset (inter_subset_left.trans hQA)
    (hNC.trans (connectedComponentIn_subset A a))
  have aHg : Disjoint (connectedComponentIn A x) C := by
    apply disjoint_left.mpr
    intro y hyx hya
    have heq := (connectedComponentIn_eq hyx).trans (connectedComponentIn_eq hya).symm
    exact hx.2 (heq ▸ mem_connectedComponentIn (hQA hx.1))
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show x ∈ Q' from Or.inl hx))
    intro y hy
    rcases connectedComponentIn_subset Q' x hy with hyQ | hyN
    · exact hyQ.1
    · exact False.elim (disjoint_left.mp aHg (connectedComponentIn_mono x hsub hy) (hNC hyN))
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1)
    intro y hy
    exact Or.inl ⟨connectedComponentIn_subset Q x hy,
      fun hyC => disjoint_left.mp aHg (connectedComponentIn_mono x hQA hy) hyC⟩
theorem ank.aawB
    {X E ι : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : X → E}
    {A Q N : Set X} {a : X}
    (hQA : Q ⊆ A) (hNC : N ⊆ connectedComponentIn A a)
    (hQ : ank e f Q)
    (hN : ank e f N) :
    ank e f ((Q \ connectedComponentIn A a) ∪ N) := by
  intro x hx hm
  rcases hx with hx | hx
  · rw [aawA hQA hNC hx] at hm
    exact hQ x hx.1 hm
  · rw [aawz hQA hNC hx] at hm
    exact hN x hx hm
theorem ank.mER
    {X E ι : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : X → E}
    {A O U : Set X} {a : X}
    (hOC : O ⊆ connectedComponentIn A a) (hUC : U ⊆ connectedComponentIn A a)
    (hQ : ank e f (A \ O))
    (hN : ank e f (connectedComponentIn A a \ U)) :
    ank e f (A \ U) := by
  have heq : ((A \ O) \ connectedComponentIn A a) ∪ (connectedComponentIn A a \ U) =
      A \ U := by
    ext x
    constructor
    · rintro (⟨⟨hxA,_⟩,hxC⟩ | ⟨hxC,hxU⟩)
      · exact ⟨hxA,fun hxU => hxC (hUC hxU)⟩
      · exact ⟨connectedComponentIn_subset A a hxC,hxU⟩
    · rintro ⟨hxA,hxU⟩
      by_cases hxC : x ∈ connectedComponentIn A a
      · exact Or.inr ⟨hxC,hxU⟩
      · exact Or.inl ⟨⟨hxA,fun xQ => hxC (hOC xQ)⟩,hxC⟩
  rw [←heq]
  exact hQ.aawB inter_subset_left inter_subset_left hN
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aE2.mGK
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R : Set X}
    (hm : aE2 e f R) (F : X ≃ₜ X)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R ∪ F '' R, f x ∈ L.space ∧ g (f x) = x)
    (hfF : ∀ i, k7 ((f ∘ F) ∘ (e i).symm) (e i).target) :
    aE2 e f (F '' R) := by
  obtain ⟨hf, n, A, r, M, G, C, hA, aSX, hG, hC, hmark⟩ := hm
  have hgG (x : R) : g (G x) = (x : X) := by
    rw [hG]
    exact (hreal x (Or.inl x.property)).2
  have hgM (y : M) : g y = (G.symm y : X) := by
    simpa only [G.apply_symm_apply] using hgG (G.symm y)
  have hML : M ⊆ L.space := by
    intro y hy
    have h := (hreal (G.symm ⟨y, hy⟩) (Or.inl (G.symm ⟨y, hy⟩).property)).1
    rw [← hG, G.apply_symm_apply] at h
    exact h
  have e0U : MapsTo g M R := by
    intro y hy
    rw [hgM ⟨y, hy⟩]
    exact (G.symm ⟨y, hy⟩).property
  have hfi : InjOn f (F '' R) := by
    intro x hx y hy hxy
    exact ((hreal x (Or.inr hx)).2).symm.trans
      ((congrArg g hxy).trans (hreal y (Or.inr hy)).2)
  have cVf := hC
  obtain ⟨_, ⟨J, hJ, hJM, _⟩, _⟩ := cVf
  have hcomp : fF ((f ∘ F) ∘ g) M := by
    rw [← hJM]
    exact (hg.restrict_finite J hJ (hJM.subset.trans hML)).aQN J hJ hfF
  have e0V : InjOn ((f ∘ F) ∘ g) M := by
    intro x hx y hy hxy
    apply hgi (hML hx) (hML hy)
    apply F.injective
    exact hfi (mem_image_of_mem F (e0U hx)) (mem_image_of_mem F (e0U hy)) hxy
  obtain ⟨T, hT, bmv⟩ := hcomp.akI e0V
  let G' := (F.image R).symm.trans (G.trans T)
  let C' := T.symm.trans C
  have hG' (x : F '' R) : (G' x : E) = f x := by
    change (T (G ((F.image R).symm x)) : E) = f x
    rw [bmv]
    change f (F (g (G ((F.image R).symm x)))) = f x
    rw [hgG]
    exact congrArg f (congrArg Subtype.val ((F.image R).apply_symm_apply x))
  refine ⟨hf, n, A, r, _, G', C', hA, aSX, hG', hT.symm.trans hC, ?_⟩
  intro x
  change (x : X) ∈ frontier (F '' R) ↔
    (C (T.symm (T (G ((F.image R).symm x)))) : Fin 4 → ℝ) ∈ ⋃ i, r i
  rw [T.symm_apply_apply, ← hmark]
  change (x : X) ∈ frontier (F '' R) ↔ F.symm x ∈ frontier R
  rw [← F.image_frontier R]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have heq : y = F.symm x := F.injective (hyx.trans (F.apply_symm_apply x).symm)
    exact heq ▸ hy
  · intro hx
    exact ⟨F.symm x, hx, F.apply_symm_apply x⟩
theorem ank.mGK
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {Q : Set X}
    (hno : ank e f Q) (F : X ≃ₜ X)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ Q ∪ F '' Q, f x ∈ L.space ∧ g (f x) = x)
    (hfF : ∀ i, k7 ((f ∘ F.symm) ∘ (e i).symm) (e i).target) :
    ank e f (F '' Q) := by
  rintro _ ⟨x, hx, rfl⟩ hm
  have hcomp : F.symm '' connectedComponentIn (F '' Q) (F x) = connectedComponentIn Q x := by
    rw [← F.image_connectedComponentIn hx]
    exact F.toEquiv.symm_image_image _
  apply hno x hx
  rw [← hcomp]
  apply hm.mGK F.symm L g hg hgi _ hfF
  intro y hy
  apply hreal
  rcases hy with hy | hy
  · exact Or.inr (connectedComponentIn_subset _ _ hy)
  · exact Or.inl (connectedComponentIn_subset _ _ (hcomp.subset hy))
theorem aawq
    {X E ι : Type*} [Qb X]
    [Qc E] [Qd ℝ E]
    (e : ι → Qa X V3) (f : X → E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (F : X ≃ₜ X)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) (i : ι) :
    k7 ((f ∘ F.symm) ∘ (e i).symm) (e i).target := by
  have h := OpenPartialHomeomorph.iNQ e hcover hf
    (F.toOpenPartialHomeomorph.trans (e i)) (fun j => hF j i)
  have ht : (F.toOpenPartialHomeomorph.trans (e i)).target = (e i).target := by
    simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      preimage_univ, inter_univ]
  rw [ht] at h
  exact h
theorem ank.gQJ
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {Q : Set X}
    (hno : ank e f Q) (F : X ≃ₜ X)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ Q ∪ F '' Q, f x ∈ L.space ∧ g (f x) = x) :
    ank e f (F '' Q) :=
  hno.mGK F L g hg hgi hreal
    (aawq e f hcover hf F hF)
theorem ank.qPe
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {Q D T : Set X}
    (hno : ank e f Q) (F : X ≃ₜ X)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hQD : Q ⊆ D) (hTD : T ⊆ D) (hfix : EqOn F id Tᶜ)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ D, f x ∈ L.space ∧ g (f x) = x) :
    ank e f (F '' Q) := by
  have hmap : MapsTo F D D := by
    intro x hx
    by_contra hn
    have hFx : F (F x) = F x := hfix (fun h => hn (hTD h))
    exact hn ((F.injective hFx).symm ▸ hx)
  apply hno.gQJ F hcover hf hF L g hg hgi
  intro x hx
  apply hreal
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact hQD hx
  · exact hmap (hQD hy)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u
open Set Geometry Metric wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaRm
    {E : Type u} {X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → OpenPartialHomeomorph X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    ∃ γ : Type u, Finite γ ∧ ∃ C : γ → SimplicialComplex ℝ E,
      (∀ c, (C c).faces.Finite ∧ IsConnected (C c).space ∧
        (C c).space ⊆ convexHull ℝ (t : Set E)) ∧
      Pairwise (fun c d => Disjoint (C c).space (C d).space) ∧
      (⋃ c, (C c).space) = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) ∧
      let F := intrinsicFrontier ℝ (convexHull ℝ (t : Set E))
      let disk := fun c => c8 P2 (C c).space ((C c).space ∩ F)
      (b3m (⋃ j, S j) (g '' convexHull ℝ (t : Set E)) (g '' F) ≠ 0 →
        ∃ c, ¬ disk c ∧ ((C c).space ∩ F).Nonempty) ∧
      ∀ c, ¬ disk c → ((C c).space ∩ F).Nonempty →
        ∃ (n : ℕ) (P : Polygon E (n + 3)) (d : Set E) (i : κ),
          Function.Injective P ∧ P.vH ∧
          c8 P2 d (P.boundary ℝ) ∧
          d ⊆ convexHull ℝ (t : Set E) ∧ d ∩ F = P.boundary ℝ ∧
          d ∩ g ⁻¹' (⋃ i, S i) = P.boundary ℝ ∧ g '' P.boundary ℝ ⊆ S i ∧
          (∃ c', ¬ disk c' ∧ P.boundary ℝ ⊆ (C c').space) ∧
          ∀ V : Set X, IsOpen V → g '' P.boundary ℝ ⊆ V →
            ∃ (H : X ≃ₜ X) (a : P2 → X),
              (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
                jz V3) ∧
              (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
                jz V3) ∧
              EqOn H id Vᶜ ∧ (∀ j x, H x ∈ S j ↔ x ∈ S j) ∧
              e5 e (H ∘ g) d ∧ InjOn (H ∘ g) d ∧
              (H ∘ g) '' d ⊆ interior (g '' convexHull ℝ (t : Set E)) ∧
              ((H ∘ g) '' d) ∩ (⋃ j, S j) = (H ∘ g) '' P.boundary ℝ ∧
              Disjoint ((H ∘ g) '' P.boundary ℝ) (g '' P.boundary ℝ) ∧
              e5 e a Ann ∧ InjOn a Ann ∧
              a '' Ann ⊆ S i ∩ V ∧ a '' Ann ⊆ g '' convexHull ℝ (t : Set E) ∧
              (a '' Ann) \ (g '' P.boundary ℝ) ⊆ interior (g '' convexHull ℝ (t : Set E)) ∧
              (∀ x ∈ Ann, a x ∈ g '' P.boundary ℝ ↔ depth 8 x = -1) ∧
              (∀ x ∈ Ann, a x ∈ (H ∘ g) '' P.boundary ℝ ↔ depth 8 x = 1) ∧
              g '' P.boundary ℝ ⊆ a '' Ann ∧ (H ∘ g) '' P.boundary ℝ ⊆ a '' Ann ∧
              ((H ∘ g) '' d) ∩ (a '' Ann) = (H ∘ g) '' P.boundary ℝ ∧
              (∃ (f : P2 → X) (F : Set X),
                e5 e f (closedBall (0 : P2) 1) ∧
                InjOn f (closedBall (0 : P2) 1) ∧
                MapsTo f (closedBall (0 : P2) 1) (S i) ∧
                f '' sphere (0 : P2) 1 = g '' P.boundary ℝ ∧ IsClosed F ∧
                (f '' closedBall (0 : P2) 1) ∪ F = S i ∧
                (f '' closedBall (0 : P2) 1) ∩ F = g '' P.boundary ℝ ∧
                H '' (f '' closedBall (0 : P2) 1) ⊆
                  (f '' closedBall (0 : P2) 1) \ (g '' P.boundary ℝ) ∧
                a '' Ann = (f '' closedBall (0 : P2) 1) \
                  (H '' (f '' (closedBall (0 : P2) 1 \ sphere (0 : P2) 1))) ∧
                ∀ C : Set X, IsPreconnected C → C ⊆ S i →
                  C ⊆ g '' convexHull ℝ (t : Set E) →
                  (C ∩ g '' P.boundary ℝ).Nonempty → C ⊆ f '' closedBall (0 : P2) 1) ∧
              (∃ U : Set X, IsOpen U ∧ S i ∩ U = a '' interior Ann ∧
                Disjoint U ((H ∘ g) '' d) ∧
                U ⊆ V ∩ interior (g '' convexHull ℝ (t : Set E))) ∧
              let D := convexHull ℝ (t : Set E) ∩
                g ⁻¹' (((H ∘ g) '' d) ∪ (a '' Ann))
              ∃ (v : Fin 2 → Set V3) (q : Set V3) (b : Fin 2)
                (raw : ∀ k, oG e (((sS i).map '' v k) ∪ ((H ∘ g) '' d))),
                (∀ k, c8 P2 (v k) q) ∧
                v 0 ∪ v 1 = sphere (0 : V3) 1 ∧ v 0 ∩ v 1 = q ∧
                (sS i).map '' q = (H ∘ g) '' P.boundary ℝ ∧
                (∀ k, EqOn (raw k).map (sS i).map (v k)) ∧
                (∀ k, (raw k).map '' v k.rev = (H ∘ g) '' d) ∧
                a '' Ann ⊆ (sS i).map '' v b ∧
                (a '' Ann) ∩ ((sS i).map '' v b.rev) = (H ∘ g) '' P.boundary ℝ ∧
                g '' P.boundary ℝ ⊆ (sS i).map '' v b ∧
                Disjoint (g '' P.boundary ℝ) ((sS i).map '' v b.rev) ∧
                c8 P2 D (P.boundary ℝ) ∧ D ∩ F = P.boundary ℝ ∧
                g '' D = ((H ∘ g) '' d) ∪ (a '' Ann) ∧
                g '' D ⊆ ((sS i).map '' v b) ∪ ((H ∘ g) '' d) ∧
                (g '' D) ∩ (((sS i).map '' v b.rev) ∪ ((H ∘ g) '' d)) =
                  (H ∘ g) '' d ∧
                (∀ s, a4S (Q s)
                  (⋃ j, aS0 S i
                    (fun b : Bool => ((sS i).map '' v (if b then 1 else 0)) ∪ ((H ∘ g) '' d)) j)
                  g s.1 (A s)) ∧
                (∀ x ∈ g '' D, connectedComponentIn
                  ((((sS i).map '' v b) ∪ ((H ∘ g) '' d)) ∩
                    (g '' convexHull ℝ (t : Set E))) x = g '' D) ∧
                (∃ c', ¬ disk c' ∧ g '' P.boundary ℝ ⊆ g '' (C c').space ∧
                  ∃ y ∈ (g '' (C c').space) ∩ (g '' F),
                    y ∈ (sS i).map '' v b.rev ∧ y ∉ g '' P.boundary ℝ) ∧
                (∀ k x, x ∈ ((((sS i).map '' v k) ∪ ((H ∘ g) '' d)) ∩
                    (g '' convexHull ℝ (t : Set E))) →
                  let Q := connectedComponentIn
                    ((((sS i).map '' v k) ∪ ((H ∘ g) '' d)) ∩
                      (g '' convexHull ℝ (t : Set E))) x
                  ∃ c', Q ⊆ (g '' (C c').space) ∪ ((H ∘ g) '' d) ∧
                    Q ∩ (⋃ j, S j) ⊆ g '' (C c').space) ∧
                (∃ ρ : Type u, Finite ρ ∧ ∃ (rim : ρ → Set X) (old : ρ → γ)
                    (side : ρ → ({j : κ // j ≠ i} ⊕ Fin 2)) (point : ρ → X),
                  (∀ j, IsClosed (rim j) ∧ IsConnected (rim j) ∧
                    rim j ⊆ g '' (C (old j)).space ∧ point j ∈ rim j) ∧
                  Pairwise (fun j k => Disjoint (rim j) (rim k)) ∧
                  (⋃ j, rim j) = (⋃ j, S j) ∩ g '' F ∧
                  (∃ j, rim j = g '' P.boundary ℝ ∧ side j = Sum.inr b) ∧
                  (∀ j, rim j ⊆ Sum.elim (fun k : {j : κ // j ≠ i} => S k.val)
                    (fun k => (sS i).map '' v k) (side j)) ∧
                  ∀ selected : Set ({j : κ // j ≠ i} ⊕ Fin 2),
                    let retained := {j | side j ∈ selected}
                    let family := Sum.elim (fun k : {j : κ // j ≠ i} => S k.val)
                      (fun k => (sS i).map '' v k ∪ (H ∘ g) '' d)
                    let label := fun j => (side j, connectedComponentIn
                      (family (side j) ∩ g '' convexHull ℝ (t : Set E)) (point j))
                    retained.ncard - (label '' retained).ncard <
                      b3m (⋃ j, S j) (g '' convexHull ℝ (t : Set E))
                        (g '' F)) ∧
                ∃ W : Set X, IsOpen W ∧
                  (∀ s ∈ K.faces, s.card ≤ 3 → g '' convexHull ℝ (s : Set E) ⊆ W) ∧
                  ((((sS i).map '' v 0) ∪ ((H ∘ g) '' d)) ∪
                    (((sS i).map '' v 1) ∪ ((H ∘ g) '' d))) ∩ W = S i ∩ W := by
  classical
  obtain ⟨γ,hγ,C,hC,bgc,mL3,hcap⟩ := aaRb
    he K hK g hg hgi Q A hmap hA S sS hS hdis kO arx ht ht4
  refine ⟨γ,hγ,C,hC,bgc,mL3,?_,?_⟩
  · intro hne
    obtain ⟨ball⟩ := bUI
      (dgI t (K.indep ht) ht4)
      (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
    exact aaRn C g hC bgc mL3
      (hg.continuousOn.mono (K.convexHull_subset_space ht))
      (hgi.mono (K.convexHull_subset_space ht))
      (intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed)
      (by rw [←ball.frontier_eq]; exact isClosed_frontier) hne
  dsimp only at hcap ⊢
  intro c hc hne
  obtain ⟨n,P,d,hPi,hPe,hd,hdT,hdF,hdS,ayR,ρ,hρ,m,L,kfX,hL,cpg,kfY,hrL⟩ :=
    hcap c hc hne
  let : Finite ρ := hρ
  have hrK : P.boundary ℝ ⊆ K.space := hd.1.trans (hdT.trans (K.convexHull_subset_space ht))
  have hrS : g '' P.boundary ℝ ⊆ ⋃ i, S i := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hdS.symm.subset hx).2
  obtain ⟨circle⟩ := P.blL hPe hPi
  have iO5 : IsConnected (g '' P.boundary ℝ) :=
    (isConnected_iff_connectedSpace.mpr (circle.connectedSpace_iff.mpr inferInstance)).image
      g (hg.continuousOn.mono hrK)
  obtain ⟨i,hri,_⟩ := iO5.cDW S
    (fun i => (sS i).isCompact.isClosed) hdis hrS
  refine ⟨n,P,d,i,hPi,hPe,hd,hdT,hdF,hdS,hri,ayR,?_⟩
  intro V hV hrV
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  obtain ⟨H,a,hH,hHi,hfix,hpres,hp,hpi,hcap,bqY,f7K,ha,hai,haS,haT,
      dfr,o9,hinner,hrA,hqA,kS,mL4,bV1⟩ :=
    aaRo he hcover K hK g hg hgi
    Q hQ A hmap hA S sS hdis kO u6 alO arx ht ht4 m L
    (fun k => (hL k).2.1) (fun k => (hL k).1) (fun k => (hL k).2.2) cpg
    (by rw [ball.frontier_eq]; exact kfY) kfX i (by rwa [←hrL])
    hd hdT hdF hdS hrL hV hrV
  refine ⟨H,a,hH,hHi,hfix,hpres,hp,hpi,hcap,bqY,f7K,ha,hai,haS,haT,
    dfr,o9,hinner,hrA,hqA,kS,mL4,bV1,?_⟩
  have qWO : ((H ∘ g) '' d) ∩ S i = (H ∘ g) '' P.boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => bqY.subset ⟨hx.1,mem_iUnion.mpr ⟨i,hx.2⟩⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hd.1 hx,rfl⟩,(hpres i (g x)).mpr (hri ⟨x,hx,rfl⟩)⟩
  obtain ⟨z,hz⟩ := iO5.nonempty
  have hzn : z ∉ (H ∘ g) '' P.boundary ℝ :=
    fun h => disjoint_left.mp f7K h hz
  obtain ⟨m,R,v,hRi,hR,hv,oL,hinter,lW,_,_,_,aar,_,qWP,_,_,_⟩ :=
    (sS i).aaRp he hd hp hpi qWO ⟨z,hri hz⟩ hzn
  obtain ⟨b,raw,z8,kfZ,kH,abZ,cQQ,kf0,hD,hDF,himage,hsub,aaRq⟩ :=
    (sS i).aaRr he K hK hg hgi ht ht4
      (fun x hx => (hdF.symm.subset hx).2) v hv oL hinter hd hp hpi qWO lW
      ha hai (haS.trans inter_subset_left) hcap haT dfr kS hinner hrA hqA o9
  have hunit : c8 P2 (closedBall (0 : P2) 1) (sphere (0 : P2) 1) := by
    have h := alF.b22 (by norm_num : (0 : ℝ) < 1)
    have hbase : alF.base 1 = closedBall (0 : P2) 1 := by
      ext x
      simp only [alF.base,mem_prod,mem_Icc,mem_closedBall,
        dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    have cW := h.aGR rfl
    rw [hbase,frontier_closedBall _ one_ne_zero] at cW
    rwa [hbase,←cW] at h
  obtain ⟨f,F,hf,hfi,hfS,hfr,hF,aaRs,afyQ,ake,aT9,bSo⟩ := mL4
  have b3k : (sS i).map '' R.boundary ℝ = H '' (f '' sphere (0 : P2) 1) := by
    rw [hfr,image_image]
    exact lW
  obtain ⟨_,aaRt⟩ := (sS i).aaRu he hcover hunit hf hfi hF
    aaRs (by rwa [hfr]) (hfr.symm ▸ iO5.nonempty) H hH (by rwa [hfr]) v hv oL hinter
    b3k b (by rwa [hfr])
  have qWQ : ((sS i).map '' v b) ∩ (f '' closedBall (0 : P2) 1) = a '' Ann :=
    aaRt.trans aT9.symm
  let pieces : γ → Set X := fun c => g '' (C c).space
  have hCK (c : γ) : (C c).space ⊆ K.space :=
    (hC c).2.2.trans (K.convexHull_subset_space ht)
  have hpc (c : γ) : IsConnected (pieces c) :=
    (hC c).2.1.image g (hg.continuousOn.mono (hCK c))
  have cvg (c : γ) : IsClosed (pieces c) :=
    (((C c).adC (hC c).1).image_of_continuousOn
      (hg.continuousOn.mono (hCK c))).isClosed
  have cLx : Pairwise fun c d => Disjoint (pieces c) (pieces d) := by
    intro c d hcd
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    exact disjoint_left.mp (bgc hcd) hx (hgi (hCK d hy) (hCK c hx) heq ▸ hy)
  have dYs : (⋃ c, pieces c) =
      (g '' convexHull ℝ (t : Set E)) ∩ (⋃ j, S j) := by
    change (⋃ c, g '' (C c).space) = _
    rw [←image_iUnion,mL3,image_inter_preimage]
  have hpS (c : γ) : pieces c ⊆ ⋃ j, S j :=
    (subset_iUnion pieces c).trans (dYs.subset.trans inter_subset_right)
  have hpT (c : γ) : pieces c ⊆ g '' convexHull ℝ (t : Set E) :=
    (subset_iUnion pieces c).trans (dYs.subset.trans inter_subset_left)
  have aaRv : IsConnected (a '' Ann) :=
    ⟨⟨z,hrA hz⟩,(qVm (by norm_num : (0:ℝ)<1)
      (by norm_num : (4:ℝ)*1<8)).image a ha.continuousOn⟩
  obtain ⟨c',cAX,_⟩ := aaRv.cDW pieces cvg cLx
    (fun x hx => dYs.symm.subset ⟨haT hx,mem_iUnion.mpr ⟨i,(haS hx).1⟩⟩)
  obtain ⟨j,kf1,_⟩ := (hpc c').cDW S
    (fun j => (sS j).isCompact.isClosed) hdis (hpS c')
  have hji : j = i := by
    by_contra hji
    exact disjoint_left.mp (hdis hji) (kf1 (cAX (hrA hz))) (hri hz)
  have qWR : pieces c' ⊆ f '' closedBall (0 : P2) 1 :=
    bSo (pieces c') (hpc c').isPreconnected (hji ▸ kf1) (hpT c')
      ⟨z,cAX (hrA hz),hz⟩
  obtain ⟨c0,hc0,iPI⟩ := ayR
  have afyR : c0 = c' := by
    by_contra hn
    exact disjoint_left.mp (cLx hn) (image_mono iPI hz) (cAX (hrA hz))
  subst c0
  have qWS : ∃ y ∈ pieces c' ∩
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))), y ∉ g '' P.boundary ℝ := by
    by_contra hn
    have cW : pieces c' ∩ (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) =
        g '' P.boundary ℝ := by
      apply Subset.antisymm
      · intro y hy
        by_contra hyr
        exact hn ⟨y,hy,hyr⟩
      · exact fun y hy => ⟨image_mono iPI hy,image_mono (fun x hx =>
          (hdF.symm.subset hx).2) hy⟩
    have jx2 : (C c').space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
        P.boundary ℝ := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨y,hy,heq⟩ := cW.subset ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
        exact hgi (hrK hy) (hCK c' hx.1) heq ▸ hy
      · exact fun x hx => ⟨iPI hx,(hdF.symm.subset hx).2⟩
    have hball := qWz he K hK g hg hgi Q A hmap hA
      S sS hdis alO arx ht ht4 pieces cvg cLx
      (by simpa only [inter_comm] using dYs.symm.subset) c' i (hji ▸ kf1)
      (hC c').2.2 rfl P hPi hPe (fun x hx => (hdF.symm.subset hx).2) cW
    exact hc0 (jx2.symm ▸ hball)
  obtain ⟨y,hy,f7H⟩ := qWS
  have b7s : y ∈ (sS i).map '' v b.rev := by
    have kf2 : y ∈ S i := hji ▸ kf1 hy.1
    have dT0 : y ∉ (sS i).map '' v b := by
      intro hyr
      have hya := qWQ.subset ⟨hyr,qWR hy.1⟩
      have e1J := dfr ⟨hya,f7H⟩
      have auv := hy.2
      rw [←ball.frontier_eq] at auv
      exact auv.2 e1J
    fin_cases b
    · exact (aar.symm.subset kf2).resolve_left dT0
    · exact (aar.symm.subset kf2).resolve_right dT0
  have qWT : ∀ x ∈ ((H ∘ g) '' d) ∪ (a '' Ann), connectedComponentIn
      ((((sS i).map '' v b) ∪ ((H ∘ g) '' d)) ∩
        (g '' convexHull ℝ (t : Set E))) x = ((H ∘ g) '' d) ∪ (a '' Ann) := by
    refine aaRw pieces cvg cLx
      (by simpa only [inter_comm] using dYs.symm.subset) hpS c'
      (fun x hx => mem_iUnion.mpr ⟨i,?_⟩) (hcap.trans interior_subset) haT kH cAX
      ?_ ?_ ?_ ?_
    · obtain ⟨y,hy,rfl⟩ := hx
      have hyS : y ∈ sphere (0 : V3) 1 := by
        fin_cases b
        · exact oL.subset (Or.inl hy)
        · exact oL.subset (Or.inr hy)
      rw [(sS i).map_eq ⟨y,hyS⟩]
      exact ((sS i).parametrization ⟨y,hyS⟩).property
    · exact fun x hx => qWQ.subset ⟨hx.1,qWR hx.2⟩
    · exact bqY.subset.trans hqA
    · rw [←himage]
      exact (hD.isCompact.image_of_continuousOn (hg.continuousOn.mono
        (inter_subset_left.trans (K.convexHull_subset_space ht)))).isClosed
    · rw [←himage]
      exact hD.isConnected.image g (hg.continuousOn.mono
        (inter_subset_left.trans (K.convexHull_subset_space ht)))
  refine ⟨v,R.boundary ℝ,b,raw,hv,oL,hinter,lW,z8,kfZ,kH,abZ,
    cQQ,kf0,hD,hDF,himage,hsub,aaRq,?_,?_,
    ⟨c',hc0,image_mono iPI,y,hy,b7s,f7H⟩,?_,?_,
    ((H ∘ g) '' d)ᶜ,(hd.isCompact.image_of_continuousOn hp.continuousOn).isClosed.isOpen_compl,
    ?_,?_⟩
  · intro s
    apply (arx s).iM8
      (hd.isCompact.image_of_continuousOn hp.continuousOn).isClosed
      ((mL1 K hg hgi ht ht4 s.2.1
        (by omega)).mono_left hcap)
    apply mEV
    simp only [Bool.false_eq_true,if_false,if_true]
    rw [union_comm (((sS i).map '' v 1) ∪ ((H ∘ g) '' d)),qWP]
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  · simpa only [himage] using qWT
  · intro k x hx
    apply qWU (S := ⋃ j, S j)
      (B := g '' convexHull ℝ (t : Set E)) pieces cvg cLx
      (by simpa only [inter_comm] using dYs.symm.subset) hpS c'
      (hd.isCompact.image_of_continuousOn hp.continuousOn).isClosed
      (bqY.subset.trans (hqA.trans cAX))
      (isConnected_connectedComponentIn_iff.mpr hx)
    intro z hz
    obtain ⟨hz,hzT⟩ := connectedComponentIn_subset _ _ hz
    refine ⟨?_,hzT⟩
    rcases hz with hz | hz
    · apply Or.inl
      refine mem_iUnion.mpr ⟨i,?_⟩
      obtain ⟨w,hw,rfl⟩ := hz
      have hwS : w ∈ sphere (0 : V3) 1 := by
        fin_cases k
        · exact oL.subset (Or.inl hw)
        · exact oL.subset (Or.inr hw)
      rw [(sS i).map_eq ⟨w,hwS⟩]
      exact ((sS i).parametrization ⟨w,hwS⟩).property
    · exact Or.inr hz
  · let aia : ρ → Set X := fun j => g '' (L j).boundary ℝ
    have hFT : intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ⊆
        convexHull ℝ (t : Set E) :=
      intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hFK := hFT.trans (K.convexHull_subset_space ht)
    have mL5 (j : ρ) : IsConnected (aia j) := by
      obtain ⟨h⟩ := (L j).blL (hL j).2.1 (hL j).1
      exact (isConnected_iff_connectedSpace.mpr (h.connectedSpace_iff.mpr inferInstance)).image
        g (hg.continuousOn.mono ((hL j).2.2.trans hFK))
    have asj (k : Fin 2) : v k ⊆ sphere (0 : V3) 1 := by
      fin_cases k
      · exact subset_union_left.trans oL.subset
      · exact subset_union_right.trans oL.subset
    have hVclosed (k : Fin 2) : IsClosed ((sS i).map '' v k) :=
      ((hv k).isCompact.image_of_continuousOn ((sS i).afd.continuousOn.mono
        (asj k))).isClosed
    have hsi : InjOn (sS i).map (sphere (0 : V3) 1) := by
      intro x hx y hy heq
      have heq' : (sS i).parametrization ⟨x,hx⟩ = (sS i).parametrization ⟨y,hy⟩ :=
        Subtype.ext (by simpa only [←(sS i).map_eq] using heq)
      exact congrArg Subtype.val ((sS i).parametrization.injective heq')
    have hVI : ((sS i).map '' v 0) ∩ ((sS i).map '' v 1) ⊆ (H ∘ g) '' d := by
      rw [←hsi.image_inter (asj 0) (asj 1),hinter,lW]
      exact image_mono hd.1
    have cLz : Disjoint ((H ∘ g) '' d)
        (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) := by
      apply disjoint_left.mpr
      intro x hx hxF
      rw [←ball.frontier_eq] at hxF
      exact hxF.2 (hcap hx)
    have aaRx : (((H ∘ g) '' d) ∪ (a '' Ann)) ∩
        (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) = aia kfX := by
      rw [←himage,←hgi.image_inter (inter_subset_left.trans (K.convexHull_subset_space ht)) hFK,
        hDF,hrL]
    obtain ⟨old,side,point,hold,kH,iPJ,hcount⟩ := aaRy
      pieces aia S cvg cLx (by simpa only [inter_comm] using dYs.symm.subset)
      hpS (fun j => (sS j).isCompact.isClosed) hdis
      (by rw [←ball.frontier_eq]; exact isClosed_frontier)
      (image_mono hFT) mL5 cpg kfY i (fun k => (sS i).map '' v k)
      hVclosed aar hVI (hd.isCompact.image_of_continuousOn hp.continuousOn).isClosed
      cLz c' (bqY.subset.trans (hqA.trans cAX)) kfX
      (by simpa only [aia,←hrL] using image_mono iPI)
      ⟨y,hy,by simpa only [aia,←hrL] using f7H⟩ b
      (by simpa only [aia,←hrL] using cQQ)
      (fun x hx => qWT x (Or.inr (hrA (by simpa only [aia,←hrL] using hx))))
      aaRx
    have qWV (j : ρ) : IsClosed (aia j) :=
      ((L j).bJ6.image_of_continuousOn
        (hg.continuousOn.mono ((hL j).2.2.trans hFK))).isClosed
    have ae8 := kf3
      (S := ⋃ j, S j) (B := g '' convexHull ℝ (t : Set E))
      (F := g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) pieces aia old cvg hpc
      cLx (by simpa only [inter_comm] using dYs) qWV mL5 cpg kfY
      (fun j => (hold j).1)
    exact ⟨ρ,hρ,aia,old,side,point,fun j => ⟨qWV j,mL5 j,(hold j).1,(hold j).2⟩,
      cpg,kfY,⟨kfX,congrArg (fun Z => g '' Z) hrL.symm,kH⟩,iPJ,
      fun selected => ae8.symm ▸ hcount selected⟩
  · intro s hs hs3 y hy mL6
    exact disjoint_left.mp (mL1 K hg hgi ht ht4 hs hs3)
      (hcap mL6) hy
  · rw [qWP]
    ext x
    simp only [mem_inter_iff,mem_union,mem_compl_iff]
    tauto
end PoincareMT.aY
end
section
attribute [local instance] PoincareMT.aY.aeQ.axw.qXC PoincareMT.aY.aeQ.axw.qXF
open Set Geometry
namespace PoincareMT.aY.aeQ
variable {E X : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {t : Finset E}
abbrev e1S
    (D : ∀ f : ax2 K t, axw K g S f.1.1) (B : Set E) :=
  {z : Σ f : ax2 K t, (D f).aP7 × Bool // (D z.1).carrier z.2.1 ⊆ B}
def e1S.carrier
    {D : ∀ f : ax2 K t, axw K g S f.1.1} {B : Set E}
    (z : e1S D B) : Set E := (D z.1.1).side z.1.2.1 z.1.2.2
theorem aaTU
    (hgi : InjOn g K.space) (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    {B : Set E} (hB : IsClosed B)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional)
    (z : e1S D B) :
    ∃! w : e1S D B, w.1.1 ≠ z.1.1 ∧ w.carrier = z.carrier := by
  classical
  rcases z with ⟨⟨f,k,b⟩,hk⟩
  obtain ⟨u,l,c,huf,hl,u6,kH,hopen⟩ :=
    qXK K g hgi ht ht4 D hB hcomp l7 f k b hk
  let w : e1S D B := ⟨⟨u,l,c⟩,hl⟩
  refine ⟨w,⟨huf,kH.symm⟩,?_⟩
  rintro ⟨⟨v,m,d⟩,hm⟩ ⟨hvf,qXQ⟩
  change (D v).side m d = (D f).side k b at qXQ
  have aaTV : (D v).ci1 m d = (D f).ci1 k b := by
    rw [←(D v).e1T hgi v.1.2.1,
      ←(D f).e1T hgi f.1.2.1,qXQ]
  obtain ⟨x,hx⟩ := (D f).qXR k b
  have hxv := aaTV.symm.subset hx
  obtain ⟨aaTW,_,_⟩ := (D f).iPZ (D v) hgi
    f.1.2.1 v.1.2.1 k b m d ⟨x,hx,hxv⟩
  have heu : ({(D f).edge k b 0,(D f).edge k b 1} : Finset E) ⊆ u.1.1 := by
    rw [u6]
    exact ((D u).cc3 l c).2.2.1
  have hev : ({(D f).edge k b 0,(D f).edge k b 1} : Finset E) ⊆ v.1.1 := by
    rw [aaTW]
    exact ((D v).cc3 m d).2.2.1
  obtain ⟨o,_,ho⟩ := mMN
    ((D f).cc3 k b).2.2.1 f.2 ((D f).cc3 k b).2.2.2.1 f.1.2.2 ht4
  have huf' : u.1.1 ≠ f.1.1 := fun he => huf (Subtype.ext (Subtype.ext he))
  have hvf' : v.1.1 ≠ f.1.1 := fun he => hvf (Subtype.ext (Subtype.ext he))
  have hvu : v = u := Subtype.ext (Subtype.ext
    ((ho v.1.1 ⟨v.2,v.1.2.2,hev,hvf'⟩).trans
      (ho u.1.1 ⟨u.2,u.1.2.2,heu,huf'⟩).symm))
  subst v
  have hxu := hopen.subset hx
  have hxS : g x ∉ S := ((D f).e1T hgi f.1.2.1 k b).symm.subset hx |>.2
  have hxM : x ∈ (D u).carrier l := (D u).cVD l c
    ((D u).cMb l c hxu)
  have bIB : x ∉ ⋃ i, (D u).arc i := fun h => hxS
    (((D u).cLS.subset (mem_image_of_mem g h)).1)
  have hxU := ((D u).eCt l x ⟨hxM,bIB⟩).1
  obtain ⟨r,hr,hru⟩ := ((D u).iPV ⟨x,hxU⟩).mp
    (l7 u ⟨x,hxU⟩ (hl hxM))
  have hml : m = l := (hru m ⟨(D u).cVD m d
    ((D u).cMb m d hxv),bIB⟩).trans (hru l ⟨hxM,bIB⟩).symm
  subst m
  have hdc : d = c := by
    obtain ⟨e,_,qXS⟩ := (D u).kgj hgi u.1.2.1 l hxM
      ((D u).aaTX l c ((D u).cMb l c hxu)) hxS
    exact (qXS d hxv).trans (qXS c hxu).symm
  subst d
  rfl
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem aaT5
    {E ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {S Q : Set E}
    (hS : c8 V3 S Q) (D q : ι → Set E)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (q i))
    (hsub : ∀ i, D i ⊆ S) (lW : ∀ i, D i ∩ Q = q i)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ κ : Type, Finite κ ∧ ∃ (B R : κ → Set E) (ends : ι → Bool → κ),
      Nat.card κ = Nat.card ι + 1 ∧
      (∀ k, c8 V3 (B k) (R k)) ∧
      (∀ k, R k = B k ∩ (Q ∪ ⋃ i, D i)) ∧
      (⋃ k, B k) = S ∧
      Pairwise (fun k l => B k ∩ B l ⊆ ⋃ i, D i) ∧
      (∀ i, ends i false ≠ ends i true) ∧
      (∀ i k, ((k = ends i false ∨ k = ends i true) → B k ∩ D i = D i) ∧
        (k ≠ ends i false → k ≠ ends i true → Disjoint (B k) (D i))) ∧
      (∀ k, R k = (B k ∩ Q) ∪ ⋃ i : {i // k = ends i false ∨ k = ends i true}, D i) ∧
      (∀ i b, D i ⊆ R (ends i b)) ∧
      (∀ k x, x ∈ B k \ ⋃ i, D i →
        connectedComponentIn (S \ ⋃ i, D i) x = B k \ ⋃ i, D i) ∧
      (∀ k, closure (B k \ ⋃ i, D i) = B k) := by
  classical
  obtain ⟨κ,hκ,B,R,hcard,hB,hR,hcover,hinter,cwI,hcomp,hclosure⟩ :=
    aaTD hS D q hD hsub lW hdis
  let : Finite κ := hκ
  choose a b hab ha hb abZ using cwI
  let ends : ι → Bool → κ := fun i c => if c then b i else a i
  have kS (i : ι) (k : κ) :
      B k ∩ D i = if k = ends i false ∨ k = ends i true then D i else ∅ := by
    change B k ∩ D i = if k = a i ∨ k = b i then D i else ∅
    split_ifs with hk
    · apply inter_eq_right.mpr
      rcases hk with rfl | rfl
      · exact ha i
      · exact hb i
    · exact disjoint_iff_inter_eq_empty.mp
        ((abZ i k (fun he => hk (Or.inl he)) (fun he => hk (Or.inr he))).symm)
  refine ⟨κ,hκ,B,R,ends,hcard,hB,hR,hcover,hinter,hab,?_,?_,?_,hcomp,hclosure⟩
  · intro i k
    exact ⟨fun hk => by simpa only [if_pos hk] using kS i k,
      fun hka hkb => (abZ i k hka hkb).symm⟩
  · intro k
    rw [hR k]
    ext x
    constructor
    · rintro ⟨hxB,hxQ | hxD⟩
      · exact Or.inl ⟨hxB,hxQ⟩
      · obtain ⟨i,hxi⟩ := mem_iUnion.mp hxD
        have hk : k = ends i false ∨ k = ends i true := by
          by_contra hk
          have hx := (kS i k).subset ⟨hxB,hxi⟩
          simpa only [if_neg hk,mem_empty_iff_false] using hx
        exact Or.inr (mem_iUnion.mpr ⟨⟨i,hk⟩,hxi⟩)
    · rintro (⟨hxB,hxQ⟩ | hxD)
      · exact ⟨hxB,Or.inl hxQ⟩
      · obtain ⟨i,hxi⟩ := mem_iUnion.mp hxD
        have hx : x ∈ B k ∩ D i := (kS i k).symm.subset
          (by simpa only [if_pos i.property] using hxi)
        exact ⟨hx.1,Or.inr (mem_iUnion.mpr ⟨i,hxi⟩)⟩
  · intro i c x hx
    apply (hR (ends i c)).symm.subset
    refine ⟨?_,Or.inr (mem_iUnion.mpr ⟨i,hx⟩)⟩
    cases c
    · exact ha i hx
    · exact hb i hx
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem m9I
    {X α : Type*} [Qb X] [T2Space X]
    (e : α → Qa X V3) {R M : Set X}
    (he : j3 e R) (hMT : M ⊆ R) (a3u : M ⊆ frontier R)
    (d0k : IsOpen ((Subtype.val : frontier R → X) ⁻¹' M)) (x : M) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hMT) x) ∨
      ∃ (j : V2 → X) (rim : C(Q, M)),
        e5 e j D ∧
        Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D R ∧
        (∀ z : Q, j z = (rim z : X)) ∧
        (∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) ∧
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 := by
  obtain hinj | ⟨gamma, f, _, hf, hnontrivial⟩ :=
    dO.rqu (ContinuousMap.inclusion hMT) x
  · exact Or.inl hinj
  · exact Or.inr (dO.f7w
      e R he M a3u d0k f gamma (fun z => congrArg Subtype.val (hf z))
      (ContinuousMap.id M) hnontrivial)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem ab16 {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ a ∈ Ioo ((4 * 16 : ℝ) / 4) ((4 * 16 : ℝ) / 3),
      ∃ b ∈ Ioo (2 * (4 * 16 : ℝ) / 3) (3 * (4 * 16 : ℝ) / 4),
        0 < a ∧ a < b ∧ b < 4 * 16 ∧
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)),
          ∀ theta ∈ ({(a : C0), (b : C0)} : Set C0),
            let M := q ⁻¹' {theta}
            ∃ hMT : M ⊆ T,
              M ⊆ frontier T ∧
              IsOpen ((Subtype.val : frontier T → X0) ⁻¹' M) ∧
              ∀ x : M,
                Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hMT) x) ∨
                  ∃ (j : V2 → X0) (rim : C(Q, M)),
                    e5 e j D ∧
                    Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D T ∧
                    (∀ z : Q, j z = (rim z : X0)) ∧
                    (∀ z : D, j z ∈ frontier T ↔ (z : V2) ∈ Q) ∧
                    FundamentalGroup.fromPath
                      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨a, haI, b, hbI, ha, hab, hb,
    hR, he, cW, aec, bNG, bTn, c9v⟩ :=
    ab17 e d hd phi jw F
  refine ⟨a, haI, b, hbI, ha, hab, hb, hR, he, cW,
    aec, bNG, bTn, ?_⟩
  intro T hT theta lX
  obtain ⟨hMT, a3u, d0k, _⟩ := c9v T hT theta lX
  refine ⟨hMT, a3u, d0k, ?_⟩
  intro x
  have heT : j3 e T := by
    rcases hT with hT | hT
    · exact hT ▸ he
    · exact hT ▸ bNG
  exact m9I e heT hMT a3u d0k x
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
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
def gdd : Set X :=
  aFE '' (Q ×ˢ Ioo (-1 : ℝ) 1)
theorem rqs :
    gdd ⊆ frontier R := by
  rintro y ⟨z, hz, rfl⟩
  exact i0g ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
def gYa : C(gdd, Q) := by
  have fO (y : gdd) : (y : X).1 ∈ Q := by
    obtain ⟨z, hz, hzy⟩ := y.property
    exact (congrArg Prod.fst hzy) ▸ hz.1
  exact ⟨fun y => ⟨(y : X).1, fO y⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk fO⟩
theorem ab15
    {α : Type*} (e : α → Qa X V3) (he : j3 e R) :
    ∃ (j : V2 → X) (rim : C(Q, gdd)),
      e5 e j D ∧
      Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D R ∧
      (∀ x : Q, j x = (rim x : X)) ∧
      (∀ x : D, j x ∈ frontier R ↔ (x : V2) ∈ Q) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((dO.acZ.map rim.continuous).map
          gYa.continuous)) ≠ 1 := by
  let : Qg (afI (Fin 1)).toAddSubgroup :=
    inferInstanceAs (Qg (afI (Fin 1)))
  let : T2Space X := inferInstance
  let f : C(D, R) :=
    ⟨fun x => ⟨((x : V2), 0), x.property, mem_univ _⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  have hmark (x : Q) : dKc L x ∈ gdd := by
    exact ⟨((x : V2), 0), ⟨x.property, by norm_num, by norm_num⟩, rfl⟩
  let gamma : C(Q, gdd) :=
    ⟨fun x => ⟨dKc L x, hmark x⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk hmark⟩
  have anv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((dO.acZ.map gamma.continuous).map
        gYa.continuous)) ≠ 1 :=
    dO.iSp
  exact dO.f7w e R he
    gdd rqs
    rqa f gamma (fun _ => rfl)
    gYa anv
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
private theorem abYV
    {Y Z W : Type*} [Qb Y] [Qb Z] [Qb W]
    (i : C(Y, Z)) (u : C(Y, W)) (y : Y) (c : FundamentalGroup Y y)
    (hc : FundamentalGroup.map i y c = 1) (hu : FundamentalGroup.map u y c ≠ 1) :
    ∃ (gamma : C(Q, Y)) (f : C(D, Z)),
      (∀ z : Q, f ⟨z, sphere_subset_closedBall z.property⟩ = i (gamma z)) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((dO.acZ.map gamma.continuous).map u.continuous)) ≠ 1 := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨gamma, kN⟩ := dO.iSq p
  have hbase : gamma dO.ajf = y := by
    simpa only [Path.source] using kN 0
  have hpi : (p.map i.continuous).Homotopic (Path.refl (i y)) :=
    Path.Homotopic.Quotient.exact hc
  have aM0 : (dO.acZ.map (i.comp gamma).continuous) =
      (p.map i.continuous).cast (congrArg i hbase) (congrArg i hbase) := by
    ext t
    exact congrArg i (kN t)
  have aag : (i.comp gamma).Nullhomotopic := by
    apply dO.dYg
    rw [aM0]
    have href : (Path.refl (i y)).cast (congrArg i hbase) (congrArg i hbase) =
        Path.refl ((i.comp gamma) dO.ajf) := by
      ext t
      exact (congrArg i hbase).symm
    simpa only [href] using hpi.pathCast (congrArg i hbase) (congrArg i hbase)
  obtain ⟨f, hf⟩ := aag.egF (i.comp gamma)
  refine ⟨gamma, f, hf, ?_⟩
  intro cii
  have hgp : ((dO.acZ.map gamma.continuous).map u.continuous).Homotopic
      (Path.refl (u (gamma dO.ajf))) := Path.Homotopic.Quotient.exact cii
  have heq : ((dO.acZ.map gamma.continuous).map u.continuous).cast
      (congrArg u hbase.symm) (congrArg u hbase.symm) = p.map u.continuous := by
    ext t
    exact congrArg u (kN t)
  have href : (Path.refl (u (gamma dO.ajf))).cast
      (congrArg u hbase.symm) (congrArg u hbase.symm) = Path.refl (u y) := by
    ext t
    exact congrArg u hbase
  apply hu
  apply Path.Homotopic.Quotient.eq.mpr
  simpa only [heq, href] using
    hgp.pathCast (congrArg u hbase.symm) (congrArg u hbase.symm)
theorem m87
    {X α Y : Type*} [Qb X] [T2Space X] [Qb Y]
    (e : α → Qa X V3) {N M : Set X}
    (hN : j3 e N) (hMN : M ⊆ N) (a3u : M ⊆ frontier N)
    (d0k : IsOpen ((Subtype.val : frontier N → X) ⁻¹' M))
    (u : C(M, Y)) (x : M) :
    (∀ c : FundamentalGroup M x,
      FundamentalGroup.map (ContinuousMap.inclusion hMN) x c = 1 →
        FundamentalGroup.map u x c = 1) ∨
      ∃ (j : V2 → X) (rim : C(Q, M)),
        e5 e j D ∧
        Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D N ∧
        (∀ z : Q, j z = (rim z : X)) ∧
        (∀ z : D, j z ∈ frontier N ↔ (z : V2) ∈ Q) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((dO.acZ.map rim.continuous).map u.continuous)) ≠ 1 := by
  classical
  by_cases h : ∀ c : FundamentalGroup M x,
      FundamentalGroup.map (ContinuousMap.inclusion hMN) x c = 1 →
        FundamentalGroup.map u x c = 1
  · exact Or.inl h
  push Not at h
  obtain ⟨c, hc, hu⟩ := h
  obtain ⟨gamma, f, hf, he⟩ := abYV
    (ContinuousMap.inclusion hMN) u x c hc hu
  exact Or.inr (dO.f7w
    e N hN M a3u d0k f gamma (fun z => congrArg Subtype.val (hf z)) u he)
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
theorem abWM
    {X : Type*} [Qb X] (gamma : C(Q, X)) (disk : C(D, X))
    (hom : gamma.Homotopic
      (disk.comp ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩, by fun_prop⟩)) :
    ∃ filling : C(D, X),
      ∀ x : Q, filling ⟨x, sphere_subset_closedBall x.property⟩ = gamma x := by
  let : ContractibleSpace D := (convex_closedBall (0 : V2) 1).contractibleSpace
    ⟨0, mem_closedBall_self (by norm_num)⟩
  let inc : C(Q, D) := ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩, by fun_prop⟩
  have aj9 : disk.Nullhomotopic := by
    simpa only [ContinuousMap.comp_id] using (id_nullhomotopic D).comp_right disk
  obtain ⟨x, hx⟩ := aj9.comp_left inc
  exact (show gamma.Nullhomotopic from ⟨x, hom.trans hx⟩).egF gamma
theorem roc
    {X α : Type*} [Qb X] [T2Space X]
    (e : α → Qa X V3) {N T : Set X}
    (hN : j3 e N)
    (hinj : ∀ x : N, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) x))
    (E : ↥(frontier N) ≃ₜ ↥(frontier T))
    (hom : (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier N, X)).Homotopic
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(frontier T, X)).comp ⟨E, E.continuous⟩))
    (F : Set X) (hF : F ⊆ frontier N)
    (aRc : IsOpen ((Subtype.val : frontier N → X) ⁻¹' F))
    (gamma : C(Q, F)) (ejq : C(D, T))
    (fq : ∀ x : Q,
      (ejq ⟨x, sphere_subset_closedBall x.property⟩ : X) =
        (E (Set.inclusion hF (gamma x)) : X))
    (retract : C(frontier T, Q))
    (hleft : ∀ x, retract (E (Set.inclusion hF (gamma x))) = x) :
    ∃ (j : V2 → X) (rim : C(Q, F)),
      e5 e j D ∧ Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D N ∧
      (∀ x : Q, j x = (rim x : X)) ∧
      (∀ x : D, j x ∈ frontier N ↔ (x : V2) ∈ Q) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((dO.acZ.map rim.continuous).map
          ((retract.comp ⟨E, E.continuous⟩).comp (ContinuousMap.inclusion hF)).continuous)) ≠ 1 := by
  let m8A := (ContinuousMap.inclusion hF).comp gamma
  let iN : C(N, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let kpf : C(Q, N) := (ContinuousMap.inclusion hN.closed.frontier_subset).comp m8A
  let m8B : C(D, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)).comp ejq
  let inc : C(Q, D) := ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩, by fun_prop⟩
  have hhom : (iN.comp kpf).Homotopic (m8B.comp inc) := by
    have hh := hom.comp (ContinuousMap.Homotopic.refl m8A)
    have heq : ((⟨Subtype.val, continuous_subtype_val⟩ : C(frontier T, X)).comp
        ⟨E, E.continuous⟩).comp m8A = m8B.comp inc := by
      apply ContinuousMap.ext
      intro x
      change (E (Set.inclusion hF (gamma x)) : X) =
        (ejq ⟨x, sphere_subset_closedBall x.property⟩ : X)
      exact (fq x).symm
    exact heq ▸ hh
  obtain ⟨ambient, aEL⟩ := abWM
    (iN.comp kpf) m8B hhom
  obtain ⟨f, hf⟩ := dO.abWL kpf
    (hinj (kpf dO.ajf)) ambient aEL
  let u := (retract.comp ⟨E, E.continuous⟩).comp (ContinuousMap.inclusion hF)
  have aze : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((dO.acZ.map gamma.continuous).map u.continuous)) ≠ 1 := by
    have hmap : u.comp gamma = ContinuousMap.id Q := by
      apply ContinuousMap.ext
      intro x
      exact hleft x
    have bxs : ∀ x, u (gamma x) = x := fun x => congrArg (fun f : C(Q, Q) => f x) hmap
    intro hn
    have hunit : FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk dO.acZ) = 1 := by
      have hn' := Path.Homotopic.Quotient.eq.mp hn
      have hh := hn'.pathCast (bxs dO.ajf).symm
        (bxs dO.ajf).symm
      apply Path.Homotopic.Quotient.eq.mpr
      convert hh using 1 <;> apply Path.ext <;> funext t
      · exact (bxs (dO.acZ t)).symm
      · exact (bxs dO.ajf).symm
    exact dO.iSp hunit
  exact dO.f7w e N hN F
    hF aRc f gamma (fun x => congrArg Subtype.val (hf x)) u aze
theorem abWI
    {X α : Type*} [Qb X] [T2Space X]
    (e : α → Qa X V3) {N T : Set X}
    (hN : j3 e N)
    (hinj : ∀ x : N, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) x))
    (E : ↥(frontier N) ≃ₜ ↥(frontier T))
    (hom : (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier N, X)).Homotopic
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(frontier T, X)).comp ⟨E, E.continuous⟩))
    (ejq : C(D, T)) (iZJ : C(Q, frontier T))
    (fq : ∀ x : Q,
      (ejq ⟨x, sphere_subset_closedBall x.property⟩ : X) = (iZJ x : X))
    (retract : C(frontier T, Q)) (hleft : ∀ x, retract (iZJ x) = x) :
    ∃ (j : V2 → X) (rim : C(Q, frontier N)),
      e5 e j D ∧ Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D N ∧
      (∀ x : Q, j x = (rim x : X)) ∧
      (∀ x : D, j x ∈ frontier N ↔ (x : V2) ∈ Q) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((dO.acZ.map rim.continuous).map
          (retract.comp ⟨E, E.continuous⟩).continuous)) ≠ 1 := by
  let gamma := (⟨E.symm, E.symm.continuous⟩ : C(frontier T, frontier N)).comp iZJ
  have hopen : IsOpen ((Subtype.val : frontier N → X) ⁻¹' frontier N) := by
    have heq : (Subtype.val : frontier N → X) ⁻¹' frontier N = univ := by
      ext x
      simp only [mem_preimage, x.property, mem_univ]
    rw [heq]
    exact isOpen_univ
  exact roc e hN hinj E hom
    (frontier N) subset_rfl hopen gamma ejq
    (fun x => by simpa only [gamma, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.inclusion_mk, E.apply_symm_apply] using fq x)
    retract (fun x => by simpa only [gamma, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.inclusion_mk, E.apply_symm_apply] using hleft x)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Q" => Metric.sphere (0 : V2) 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.acyG
    (s : Stage e S f r C) {R : Set M} {F : Bool → Set M}
    (he : j3 e R) (p : P2 → s.Carrier) (original : C(Ann, R))
    (hp : e5 s.charts p Ann)
    (hvalue : ∀ x : Ann, (original x : M) = s.projection (p x))
    (kZ : ∀ x ∈ Ann, p x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim)
    (hmark : ∀ b z, s.projection (p (ab3 b z)) ∈ F b)
    (anv : ∀ b, ¬ (a2h original b).Nullhomotopic)
    (hcompact : Qe (aac p Ann))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → p x = p y →
      Nonempty (arZ s.charts p Ann (s.projection ⁻¹' R) x y))
    (hunique : ∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
      x ≠ y → x ≠ z → p x = p y → p x = p z → y = z)
    (kO : Disjoint (aac p Ann) Rim) :
    ∃ (B : bVl s R F) (q : Bool → Circle ≃ₜ Circle),
      ∀ b z, B.map (ab3 b z) = p (ab3 b (q b z)) := by
  have hpR : MapsTo p Ann (s.projection ⁻¹' R) := by
    intro x hx
    change s.projection (p x) ∈ R
    rw [← hvalue ⟨x, hx⟩]
    exact (original ⟨x, hx⟩).property
  have hinterior : MapsTo p (aac p Ann) (interior (s.projection ⁻¹' R)) := by
    intro x hx
    by_contra hn
    exact disjoint_left.mp kO hx
      ((kZ x hx.1).mp ⟨subset_closure (hpR hx.1), hn⟩)
  obtain ⟨K, hK, hKs⟩ := duB
  have hdecomp : Nonempty (asJ p Ann) := by
    have hh := e2T s.compatible K hK
      (show e5 s.charts p K.space by simpa only [hKs] using hp)
      (show MapsTo p K.space (s.projection ⁻¹' R) by simpa only [hKs] using hpR)
      (show IsClosed (aac p K.space) by simpa only [hKs] using hcompact.isClosed)
      (by simpa only [hKs] using hinterior)
      (by simpa only [hKs] using mD)
      (by simpa only [hKs] using hunique)
    simpa only [hKs] using hh
  obtain ⟨D⟩ := hdecomp
  obtain ⟨period, _H, _hperiod, _hH, _hHi, _hHr, _hHb⟩ :=
    afx.gVf (S := afx.source) rfl
  let projection : C(s.projection ⁻¹' R, R) :=
    ⟨fun x => ⟨s.projection x, x.property⟩,
      (s.projection.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let rim : C(Q, R) := (a2h original false).comp
    ⟨period.symm, period.symm.continuous⟩
  have lW : ¬ rim.Nullhomotopic := by
    intro h
    have hh : rim.comp ⟨period, period.continuous⟩ = a2h original false := by
      ext z
      exact congrArg (fun x => (a2h original false x : M))
        (period.symm_apply_apply z)
    exact anv false (hh ▸ h.comp_left ⟨period, period.continuous⟩)
  have acyO (u : Q) :
      projection ⟨p (ab3 false (period.symm u)),
        hpR (ab3 false (period.symm u)).property⟩ = rim u := by
    apply Subtype.ext
    exact (hvalue (ab3 false (period.symm u))).symm
  obtain ⟨g, q, hg, hgi, aEK, aQQ, c5A⟩ :=
    acyv s.charts s.compatible period
      (s.f9U he) p hp hpR kZ projection rim lW acyO
      D hinterior mD
  let d0u : C(Ann, R) :=
    ⟨fun x => ⟨s.projection (g x), aEK x.property⟩,
      (s.projection.continuous.comp hgi.continuous).subtype_mk _⟩
  have gSZ (b : Bool) : a2h d0u b =
      (a2h original b).comp ⟨q b, (q b).continuous⟩ := by
    ext z
    change s.projection (g (ab3 b z)) =
      (original (ab3 b (q b z)) : M)
    rw [c5A]
    exact (hvalue _).symm
  let B : bVl s R F := {
    map := g
    original := d0u
    bKi := fun _ => rfl
    afd := hg
    embedding := hgi
    proper := fun x => aQQ x x.property
    mark := fun b z => by rw [c5A]; exact hmark b (q b z)
    essential := fun b h => by
      have hh : (a2h d0u b).comp
          ⟨(q b).symm, (q b).symm.continuous⟩ = a2h original b := by
        rw [gSZ]
        ext z
        exact congrArg (fun x => (a2h original b x : M))
          ((q b).apply_symm_apply z)
      exact anv b (hh ▸ h.comp_left ⟨(q b).symm, (q b).symm.continuous⟩) }
  exact ⟨B, q, c5A⟩
end Geometry.aaU
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem acvK
    {E X : Type*} {S Q : Set E} {F : Set X} {f g : E → X}
    (hgi : InjOn g S) (a5U : ∀ x ∈ S, g x ∈ F ↔ x ∈ Q)
    (p : X) (hpoint : ((f '' S) ∩ (g '' S)) ∩ F = {p}) :
    ∃ a : E, (S ∩ g ⁻¹' (f '' S)) ∩ Q = {a} := by
  have hp := hpoint.superset (mem_singleton p)
  obtain ⟨a, ha, hap⟩ := hp.1.2
  have haQ : a ∈ Q := (a5U a ha).mp (hap.symm ▸ hp.2)
  refine ⟨a, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨⟨hx, hxf⟩, hxQ⟩
    have hxp : g x = p := hpoint.subset ⟨⟨hxf, ⟨x, hx, rfl⟩⟩, (a5U x hx).mpr hxQ⟩
    exact hgi hx ha (hxp.trans hap.symm)
  · intro x hx
    have hxa : x = a := hx
    subst x
    exact ⟨⟨ha, show g a ∈ f '' S from hap.symm ▸ hp.1.1⟩, haQ⟩
theorem acvL
    {E X : Type*} [Qb X] {S Q H : Set E} {R F₀ F₁ : Set X}
    {f k : E → X} (hF₀ : F₀ ⊆ frontier R) (hdis : Disjoint F₀ F₁)
    (kZ : ∀ x ∈ S, k x ∈ frontier R ↔ x ∈ Q ∪ H)
    (aas : EqOn k f (S ∩ H)) (o9 : MapsTo k (S ∩ Q) F₁)
    (hmark : ∀ x ∈ S, f x ∈ F₀ ↔ x ∈ H) :
    ∀ x ∈ S, k x ∈ F₀ ↔ x ∈ H := by
  intro x hx
  constructor
  · intro hk
    rcases (kZ x hx).mp (hF₀ hk) with hq | hh
    · exact (disjoint_left.mp hdis hk (o9 ⟨hx, hq⟩)).elim
    · exact hh
  · intro hh
    rw [aas ⟨hx, hh⟩]
    exact (hmark x hx).mpr hh
theorem acvM
    {E X : Type*} {S H : Set E} {F : Set X} {f g k : E → X}
    (aas : EqOn k f (S ∩ H))
    (hf : ∀ x ∈ S, f x ∈ F ↔ x ∈ H)
    (hk : ∀ x ∈ S, k x ∈ F ↔ x ∈ H) :
    ((k '' S) ∩ (g '' S)) ∩ F = ((f '' S) ∩ (g '' S)) ∩ F := by
  ext y
  constructor
  · rintro ⟨⟨⟨x, hx, rfl⟩, hyG⟩, hyF⟩
    have hv := aas ⟨hx, (hk x hx).mp hyF⟩
    exact ⟨⟨⟨x, hx, hv.symm⟩, hyG⟩, hyF⟩
  · rintro ⟨⟨⟨x, hx, rfl⟩, hyG⟩, hyF⟩
    exact ⟨⟨⟨x, hx, aas ⟨hx, (hf x hx).mp hyF⟩⟩, hyG⟩, hyF⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem cW4.acqs
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R)
    (hC₀ : Qe C₀) (hC₁ : Qe C₁) (hc₀ : IsConnected C₀)
    (himage : f₀ '' C₀ = f₁ '' C₁) :
    ∃ i : D.decomposition.Index, D.decomposition.pieces i = C₀ ∧
      D.decomposition.pieces (D.decomposition.mate i) = D.shift '' C₁ ∧
      D.decomposition.mate i ≠ i := by
  classical
  let old := D.decomposition
  have hsub₀ : C₀ ⊆ D.first.space := D.gZd.trans interior_subset
  have hsub₁ : D.shift '' C₁ ⊆ D.shift '' D.second.space :=
    image_mono (D.gec.trans interior_subset)
  have hdis : Disjoint C₀ (D.shift '' C₁) := D.disjoint.mono hsub₀ hsub₁
  have hcover : old.graph.space = C₀ ∪ D.shift '' C₁ := old.space.trans D.kr1
  obtain ⟨i,hi⟩ := hc₀.eh6 old.pieces
    (fun i => (old.f9f i).isClosed)
    (by
      intro x hx
      exact old.cover.subset (hcover.symm.subset (Or.inl hx)))
    (g := ∅) (fun i j hij => (disjoint_iff_inter_eq_empty.mp (old.disjoint hij)).subset)
    (disjoint_empty _)
  have hCi : C₀ ⊆ old.pieces i := subset_closure.trans hi
  have hiC : old.pieces i ⊆ C₀ := by
    have hp : old.pieces i ⊆ C₀ ∪ D.shift '' C₁ :=
      (old.aDw i).trans D.kr1.subset
    have hcase := isPreconnected_iff_subset_of_disjoint_closed.mp
      (old.cwY i).isPreconnected C₀ (D.shift '' C₁)
      hC₀.isClosed (hC₁.image D.shift.continuous).isClosed hp
      (by rw [hdis.inter_eq,inter_empty])
    rcases hcase with h | h
    · exact h
    · obtain ⟨x,hx⟩ := hc₀.nonempty
      exact (disjoint_left.mp hdis hx (h (hCi hx))).elim
  have dVK : old.pieces i = C₀ := Subset.antisymm hiC hCi
  have avi : old.mate i ≠ i := by
    intro hm
    obtain ⟨x,hx⟩ := hc₀.nonempty
    have hxG := old.space.symm.subset (old.aDw i (hCi hx))
    have hp := (old.bU3 i ⟨x,hxG⟩).mp (hCi hx)
    change (old.ae4 ⟨x,hxG⟩ : P2) ∈ old.pieces (old.mate i) at hp
    rw [hm,dVK] at hp
    exact old.free ⟨x,hxG⟩ (D.rzQ (hsub₀ hp) (hsub₀ hx) (old.value ⟨x,hxG⟩))
  have acqt : old.pieces (old.mate i) = D.shift '' C₁ := by
    apply Subset.antisymm
    · intro x hx
      rcases D.kr1.subset (old.aDw (old.mate i) hx) with h | h
      · exact (disjoint_left.mp (old.disjoint avi) hx (hCi h)).elim
      · exact h
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,hxy⟩ := himage.symm.subset ⟨y,hy,rfl⟩
      have hyS : D.shift y ∈ D.source.space := D.ayU.symm.subset
        (Or.inr ⟨y,interior_subset (D.gec hy),rfl⟩)
      have hvalue : D.map x = D.map (D.shift y) :=
        (D.e2i (hsub₀ hx)).trans (hxy.trans
          (D.i2A y (interior_subset (D.gec hy))).symm)
      have hm := (old.cES i (D.shift y) hyS).mp ⟨x,hCi hx,hvalue⟩
      exact hm.resolve_left (fun h => disjoint_left.mp hdis (hiC h) ⟨y,hy,rfl⟩)
  exact ⟨i,dVK,acqt,avi⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem acpp
    {X : Type*} {S T C D : Set P2} {f₀ f₁ f : P2 → X}
    (a : P2 ≃ᴬ[ℝ] P2) (hC : C ⊆ S) (hD : D ⊆ T)
    (hfi : InjOn f₀ S) (hgi : InjOn f₁ T)
    (a4Y : EqOn f f₀ S) (beD : ∀ x ∈ T, f (a x) = f₁ x)
    (himage : f₀ '' C = f₁ '' D) :
    ∀ x ∈ S ∪ a '' T, f x ∈ f '' C ↔ x ∈ C ∪ a '' D := by
  have fO : f '' C = f₀ '' C := image_congr (a4Y.mono hC)
  intro x hx
  rw [fO]
  constructor
  · intro hxc
    rcases hx with hx | ⟨y,hy,rfl⟩
    · obtain ⟨y,hy,hyx⟩ := hxc
      have hyx' : y = x := hfi (hC hy) hx (hyx.trans (a4Y hx))
      exact Or.inl (hyx' ▸ hy)
    · have eyl : f₁ y ∈ f₁ '' D := himage.subset ((beD y hy) ▸ hxc)
      obtain ⟨z,hz,hzy⟩ := eyl
      exact Or.inr ⟨z,hz,congrArg a (hgi (hD hz) hy hzy)⟩
  · rintro (hxC | ⟨y,hy,rfl⟩)
    · exact ⟨x,hxC,(a4Y (hC hxC)).symm⟩
    · rw [beD y (hD hy)]
      exact himage.symm.subset ⟨y,hy,rfl⟩
theorem acpo
    {X : Type*} {S T A B C : Set P2} {f : P2 → X}
    (a : P2 ≃ᴬ[ℝ] P2) (hdis : Disjoint S (a '' T))
    (hC : C ⊆ S) (hB : B ⊆ T)
    (aEM : aac f (S ∪ a '' T) = A ∪ a '' B)
    (hrest : IsClosed (A \ C)) (gdU : IsClosed B) :
    IsClosed (aac f (S ∪ a '' T) \ C) := by
  have hd : Disjoint (a '' B) C := (hdis.mono hC (image_mono hB)).symm
  rw [aEM,union_sdiff_distrib,hd.sdiff_eq_left]
  exact hrest.union (a.toHomeomorph.isClosedMap _ gdU)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem aH5.acpl
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
    {S Q C : Set E} {R : Set X}
    (old : aH5 e f S Q R)
    (hC : Qe C) (hc : IsConnected C)
    (hsub : C ⊆ aac f S)
    (hrest : IsClosed (aac f S \ C)) :
    ∃ i : old.Index, old.pieces i = C := by
  classical
  let := old.dsM
  obtain ⟨i,hi⟩ := hc.eh6 old.pieces
    (fun i => (old.topology i).1.isClosed)
    (fun x hx => old.cover.subset (old.space.symm.subset (hsub hx)))
    (g := ∅) (fun i j hij => (disjoint_iff_inter_eq_empty.mp (old.disjoint hij)).subset)
    (disjoint_empty _)
  have hCi : C ⊆ old.pieces i := subset_closure.trans hi
  have hp : old.pieces i ⊆ C ∪ (aac f S \ C) := by
    intro x hx
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨old.aDw i hx,h⟩
  have hdis : Disjoint C (aac f S \ C) := disjoint_sdiff_right
  have hcase := isPreconnected_iff_subset_of_disjoint_closed.mp
    (old.topology i).2.1.isPreconnected C (aac f S \ C)
    hC.isClosed hrest hp (by rw [hdis.inter_eq,inter_empty])
  refine ⟨i,Subset.antisymm ?_ hCi⟩
  rcases hcase with h | h
  · exact h
  · obtain ⟨x,hx⟩ := hc.nonempty
    exact ((h (hCi hx)).2 hx).elim
theorem aH5.acpm
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
    {S Q D : Set E} {R : Set X}
    (old : aH5 e f S Q R) (i : old.Index)
    (hinj : InjOn f (old.pieces i)) (hDS : D ⊆ S)
    (hdis : Disjoint (old.pieces i) D)
    (kL : ∀ x ∈ S, f x ∈ f '' old.pieces i ↔ x ∈ old.pieces i ∪ D) :
    old.mate i ≠ i ∧ old.pieces (old.mate i) = D := by
  have avi : old.mate i ≠ i := by
    intro hm
    obtain ⟨x,hx⟩ := (old.topology i).2.1.nonempty
    have hxG := old.c6a i hx
    have hp := (old.bU3 i ⟨x,hxG⟩).mp hx
    change (old.ae4 ⟨x,hxG⟩ : E) ∈ old.pieces (old.mate i) at hp
    rw [hm] at hp
    exact old.free ⟨x,hxG⟩ (hinj hp hx (old.value ⟨x,hxG⟩))
  refine ⟨avi,Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxS := (old.aDw (old.mate i) hx).1
    have him := (old.cES i x hxS).mpr (Or.inr hx)
    exact ((kL x hxS).mp him).resolve_left
      (fun h => disjoint_left.mp (old.disjoint avi) hx h)
  · intro x hx
    have him := (kL x (hDS hx)).mpr (Or.inr hx)
    exact ((old.cES i x (hDS hx)).mp him).resolve_left
      (fun h => disjoint_left.mp hdis h hx)
end PoincareMT.aY.dO.Annuli
end
