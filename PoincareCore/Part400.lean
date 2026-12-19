/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Compactness.LocallyCompact
import PoincareCore.Part394
import PoincareCore.Part396
import PoincareCore.Part395
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem dox {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : v.val = w.val) : HEq v w := by
  cases h
  exact heq_of_eq (Subtype.ext hv)
theorem vHi
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (W : G.Horizontal x) :
    HEq (E.differential Z s hs W) (eQY G T x Z s W) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have heq : (fun A => E.gamma A s) =ᶠ[𝓝 Z] (fun A => aNV G T x A s) := by
    filter_upwards [(fiC E s).mem_nhds hs] with A hA
    exact o0Y jo j5 E hA
  have hd := congrArg (fun L : G.Horizontal x →L[ℝ] ahC n => L W)
    (heq.mfderiv_eq (I := 𝓘(ℝ, G.Horizontal x)) (I' := gI n))
  apply dox (o0Y jo j5 E hs)
  exact (E.d8Y Z s hs W).trans (hd.trans
    (lwJ jo j5 E.a0H
      (jGa E ▸ hs) W).symm)
theorem iju
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z W : G.Horizontal x) {b s : ℝ}
    (hb : (Z, b) ∈ E.domain) (hpos : 0 < b)
    (hs : s ∈ nU 0 (b ^ 2)) (akt : (Z, s) ∈ E.domain) :
    HEq ((bTq jo j5
      (cIP E Z b hb hpos) W).field s) (E.differential Z s akt W) :=
  (ijm jo j5
    (cIP E Z b hb hpos) W hs).trans
      (vHi jo j5 E akt W).symm
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJv
    (E : acB G T x) {B : Set (G.Horizontal x)} (hB : IsCompact B)
    {δ : ℝ} (hδ : 0 < δ) (ko : Icc (T - δ) T ⊆ I.domain) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ δ ∧
      ∀ Z ∈ B, ∀ τ ∈ Ioc 0 τ₀,
        ∃ hs : (Z, Real.sqrt τ) ∈ E.domain,
          Function.Bijective (E.differential Z (Real.sqrt τ) hs) := by
  obtain ⟨τS, hτS, _, akt⟩ := lwT E hB
    (K := univ) ⟨univ, isOpen_univ, mem_univ _, Subset.rfl⟩ hδ ko
  let A : Set (G.Horizontal x × ℝ) := {z | z.2 ≤ 0 ∨
    ∃ hs : z ∈ E.domain, Function.Bijective (E.differential z.1 z.2 hs)}
  let O := interior A
  have hBO : B ×ˢ {(0 : ℝ)} ⊆ O := by
    rintro ⟨Z, s⟩ ⟨hZ, hs⟩
    rcases mem_singleton_iff.mp hs with rfl
    have hZS := (akt Z hZ τS ⟨hτS.le, le_rfl⟩).1
    obtain ⟨V, hV, hZV, d, hd, _, adX⟩ :=
      vJB E (Real.sqrt_pos.mpr hτS) hZS
    have afm : V ×ˢ Iio d ⊆ A := by
      intro z hz
      by_cases hnon : z.2 ≤ 0
      · exact Or.inl hnon
      · exact Or.inr (adX z.1 hz.1 z.2 ⟨lt_of_not_ge hnon, hz.2.le⟩)
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset ((hV.prod isOpen_Iio).mem_nhds ⟨hZV, hd⟩) afm
  obtain ⟨V, W, _, hW, hBV, aTp, hVW⟩ :=
    generalized_tube_lemma hB isCompact_singleton isOpen_interior hBO
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp
    (hW.mem_nhds (aTp (mem_singleton 0)))
  let τ₀ := min δ ((ε / 2) ^ 2)
  have hτ₀ : 0 < τ₀ := lt_min hδ (sq_pos_of_pos (half_pos hε))
  refine ⟨τ₀, hτ₀, min_le_left _ _, ?_⟩
  intro Z hZ τ hτ
  have yT : Real.sqrt τ ≤ ε / 2 :=
    Real.sqrt_le_iff.mpr ⟨(half_pos hε).le, hτ.2.trans (min_le_right _ _)⟩
  have hball : Real.sqrt τ ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] using yT.trans_lt (half_lt_self hε)
  have hO : (Z, Real.sqrt τ) ∈ O := hVW ⟨hBV hZ, hεW hball⟩
  exact (interior_subset hO).resolve_left (not_le_of_gt (Real.sqrt_pos.mpr hτ.1))
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
structure aWB {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n))) (r : ℝ) where
  val : Qa ℝ (Fin n)
  property : val ∈ Metric.closedBall 0 r
namespace aWB
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n))) (r : ℝ)
theorem val_injective : Function.Injective (val : aWB g r → Qa ℝ (Fin n)) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  congr
instance : MetricSpace (aWB g r) :=
  MetricSpace.induced val (val_injective g r) g.toMetricSpace
theorem dist_eq (x y : aWB g r) : dist x y = (g.edist x.val y.val).toReal := rfl
def toClosedBallHomeomorph : aWB g r ≃ₜ Metric.closedBall (0 : Qa ℝ (Fin n)) r where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val
instance : CompactSpace (aWB g r) := by
  let : CompactSpace (Metric.closedBall (0 : Qa ℝ (Fin n)) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (toClosedBallHomeomorph g r).symm.compactSpace
end aWB
theorem wwT
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M) (D₀ : aO g₀)
    (hc : mC g₀) (hsec : D₀.ahW) (p : M)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ℕ → ℕ → M) (Φ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → M)
    (g : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) (azm : r < 1 / 8)
    (hcenter : ∀ k j,
      3 / 4 ≤ ((ac3 g₀ (Q k) (hQ k)).edist p (q j k)).toReal ∧
      ((ac3 g₀ (Q k) (hQ k)).edist p (q j k)).toReal ≤ 5 / 4)
    (ads : ∀ k j x, x ∈ Metric.closedBall 0 r →
      (ac3 g₀ (Q k) (hQ k)).edist (q j k) (Φ k j x) = ENNReal.ofReal ‖x‖)
    (hdist : ∀ j, TendstoUniformlyOn
      (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
        ((ac3 g₀ (Q k) (hQ k)).edist (Φ k j z.1) (Φ k j z.2)).toReal)
      (fun z => ((g j).edist z.1 z.2).toReal) atTop
      (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r))
    (δ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (mD : ∀ i j x, x ∈ Metric.closedBall 0 r → ∀ y, y ∈ Metric.closedBall 0 r →
      Tendsto (fun k => ((ac3 g₀ (Q k) (hQ k)).edist (Φ k i x) (Φ k j y)).toReal)
        atTop (𝓝 (δ i j x y))) :
    letI := g₀.toMetricSpace
    let mK := g₀.a4u D₀ hc hsec p
    let L := fun k => 1 / Real.sqrt (Q k)
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ (∀ k, 0 < L (τ k)) ∧
      (∀ k j (x : aWB (g j) r),
        Φ (τ k) j x.val ∈ bDd p (L (τ k)) (1 / 2) 2) ∧
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
        ∃ ψ : ℕ → ∀ j, aWB (g j) r → a4v mK (1 / 2) 2,
        ∃ e : ∀ j, aWB (g j) r → a4v mK (1 / 2) 2,
          (∀ k j x, a1S mK (L (τ k))
            ((1 / ((k : ℝ) + 1)) / 4) (Φ (τ k) j x.val) (ψ k j x)) ∧
          (∀ k (x y : bDd p (L (τ k)) (1 / 2) 2)
            (z w : a4v mK (1 / 2) 2),
            a1S mK (L (τ k)) ((1 / ((k : ℝ) + 1)) / 4) x z →
            a1S mK (L (τ k)) ((1 / ((k : ℝ) + 1)) / 4) y w →
            |(g₀.edist (x : M) (y : M)).toReal / L (τ k) - dist z w| < 1 / ((k : ℝ) + 1)) ∧
          (∀ j, Isometry (e j)) ∧
          (∀ j, TendstoUniformly (fun k => ψ k j) (e j) (U : Filter ℕ)) ∧
          (∀ i j x y, dist (e i x) (e j y) = δ i j x.val y.val) ∧
          ∀ j z, (∀ ε > 0, ∀ᶠ k in atTop, ∃ x, dist (ψ k j x) z < ε) → z ∈ range (e j) := by
  let L := fun k => 1 / Real.sqrt (Q k)
  have jg : Tendsto (fun k => Real.sqrt (Q k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hQzero
  have hL : Tendsto L atTop atTop := by
    simpa only [L, one_div, Function.comp_def] using
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨jg, Eventually.of_forall (fun k => Real.sqrt_pos.2 (hQ k))⟩)
  have abK (k : ℕ) (x y : M) :
      (g₀.edist x y).toReal / L k = ((ac3 g₀ (Q k) (hQ k)).edist x y).toReal := by
    rw [beT, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    dsimp only [L]
    rw [div_div_eq_mul_div, div_one, mul_comm]
  have hrad : ∀ᶠ k in atTop, ∀ j (x : aWB (g j) r),
      1 / 2 ≤ (g₀.edist p (Φ k j x.val)).toReal / L k ∧
        (g₀.edist p (Φ k j x.val)).toReal / L k ≤ 2 := by
    apply Eventually.of_forall
    intro k j x
    rw [abK]
    have hxn : ‖x.val‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    have cOc := congrArg ENNReal.toReal (ads k j x.val x.property)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at cOc
    let := (ac3 g₀ (Q k) (hQ k)).toMetricSpace
    have hl := dist_triangle p (Φ k j x.val) (q j k)
    have hu := dist_triangle p (q j k) (Φ k j x.val)
    rw [dist_comm (Φ k j x.val) (q j k)] at hl
    change ((ac3 g₀ (Q k) (hQ k)).edist p (q j k)).toReal ≤
      ((ac3 g₀ (Q k) (hQ k)).edist p (Φ k j x.val)).toReal +
      ((ac3 g₀ (Q k) (hQ k)).edist (q j k) (Φ k j x.val)).toReal at hl
    change ((ac3 g₀ (Q k) (hQ k)).edist p (Φ k j x.val)).toReal ≤
      ((ac3 g₀ (Q k) (hQ k)).edist p (q j k)).toReal +
      ((ac3 g₀ (Q k) (hQ k)).edist (q j k) (Φ k j x.val)).toReal at hu
    have plk := hcenter k j
    constructor <;> linarith [hr, plk.1, plk.2]
  have hdiag (j : ℕ) : TendstoUniformly
      (fun k (z : aWB (g j) r × aWB (g j) r) =>
        (g₀.edist (Φ k j z.1.val) (Φ k j z.2.val)).toReal / L k)
      (fun z => dist z.1 z.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hdist j) ε hε] with k hk z
    simpa only [abK, aWB.dist_eq] using
      hk (z.1.val, z.2.val) ⟨z.1.property, z.2.property⟩
  exact g₀.wua
    (A := fun j : ℕ => aWB (g j) r) (a := (1 / 2 : ℝ)) (b := 2)
    D₀ hc hsec p
    (by norm_num) (by norm_num) L hL (fun k j x => Φ k j x.val)
    (fun i j x y => δ i j x.val y.val) hrad hdiag (by
      intro i j x y
      simpa only [abK] using mD i j x.val x.property y.val y.property)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wsM
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    letI := (F.metric t₀).toMetricSpace
    let hsec : (F.connection t₀).ahW := fun x v w =>
      (F.connection t₀).aLF
        x (yZ t₀ ht₀ x) v w
    let mK := (F.metric t₀).a4u
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p
    ∀ η : awm p,
      ∃ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : aO g) (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (r δ : ℝ), 0 < r ∧ r < 1 / 16 ∧ 0 < δ ∧ δ ≤ min r (1 / 4) ∧
        (∀ v w, g.inner 0 v w = inner ℝ v w) ∧ f 0 = 1 / 2 ∧
        (∀ x ∈ Metric.closedBall 0 (2 * r),
          0 < f x ∧ ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x ∧
            D.iQ x = 0 ∧
            (∀ v w : EuclideanSpace ℝ (Fin n), D.k8 f x v w = g.inner x v w) ∧
            g.inner x (D.gradient f x) (D.gradient f x) = 2 * f x) ∧
        ∃ H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (AsymptoticCone p mK),
          H.source = g.ball 0 δ ∧
          H.target = Metric.ball (aZY mK (1, η)) δ ∧
          H 0 = aZY mK (1, η) ∧
          0 ∈ H.source ∧ H.source ⊆ Metric.closedBall 0 r ∧
          (∀ x ∈ H.source, f x = (alk mK (H x) : ℝ) ^ 2 / 2) ∧
          (∀ x ∈ H.source, ∀ y ∈ H.source, dist (H x) (H y) = (g.edist x y).toReal) ∧
          (∀ x ∈ H.target, ∀ y ∈ H.target,
            (g.edist (H.symm x) (H.symm y)).toReal = dist x y) := by
  classical
  let := (F.metric t₀).toMetricSpace
  let hsec : (F.connection t₀).ahW := fun x v w =>
    (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  let mK := (F.metric t₀).a4u
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p
  dsimp only
  intro η
  let q := fun k : ℕ => ai6 η ((k : ℝ) + 1)
  let Q := fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2
  have hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
  obtain ⟨S, hS, hSr, σ, hσ, L₀, Φ, akf, kq, abp,
    g, D, r, hr, gDX, hnorm, qO, hdist, C, f, zO, aoS, hf0, oq,
    τ, hτ, hL, hsource, U, hU, ψ, e, b1Y, eSY, he, hlim, hcover⟩ :=
    F.wuu hC hcomplete yZ
      hK hbound hκ ark hn t₀ ht₀ p hzero η
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  let cSH : MetricSpace A := MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
  let : PseudoEMetricSpace A :=
    @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
  let o : A := ⟨0, Metric.mem_closedBall_self hr.le⟩
  let gk := fun k => (F.aCg (Q (σ (τ k))) (hQ (σ (τ k))) t₀ ht₀).metric 0
  let L := fun k => 1 / Real.sqrt (Q (σ (τ k)))
  let ε := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hε : Tendsto ε (U : Filter ℕ) (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto ε atTop (𝓝 0)).mono_left hU
  have wuv : Tendsto (fun k => ε k / 4) (U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_div] using hε.div_const 4
  have wuw (k : ℕ) : L k = (σ (τ k) : ℝ) + 1 := by
    dsimp only [L, Q]
    rw [Real.sqrt_sq (by positivity : 0 ≤ ((σ (τ k) : ℝ) + 1)⁻¹), one_div, inv_inv]
  have jg (k : ℕ) (x y : M) :
      ((gk k).edist x y).toReal = ((F.metric t₀).edist x y).toReal / L k := by
    rw [evB]
    dsimp only [L]
    rw [div_div_eq_mul_div, div_one, mul_comm]
  have eSZ : Tendsto (fun k => ((gk k).edist p (q (σ (τ k)))).toReal)
      (U : Filter ℕ) (𝓝 1) := by
    have hconst : (fun k => ((gk k).edist p (q (σ (τ k)))).toReal) = fun _ => 1 := by
      funext k
      exact akf (τ k)
    rw [hconst]
    exact tendsto_const_nhds
  obtain ⟨δ, hδ, hδr, hδA, H, b6E, gDY, bkv, hHe, pkB, aNc⟩ :=
    (F.metric t₀).wux gk g p
      (fun k => q (σ (τ k))) (fun k => Φ (τ k)) hr (by linarith : r < S)
      (fun k => (abp (τ k)).1) (fun k => (abp (τ k)).2.1)
      (fun k => (abp (τ k)).2.2.1) (fun k => (abp (τ k)).2.2.2.2.2.2)
      L hL jg mK ψ e ε (fun k => ε k / 4)
      (fun k => by dsimp [ε]; positivity) hε hsource b1Y
      (fun k x y z w hxz hyw =>
        (eSY k x y x.property y.property z w hxz hyw).le)
      he hlim eSZ
  have heo : (e o : AsymptoticCone p mK) =
      aZY mK (1, η) := by
    have hpoint : Tendsto (fun k => (ψ k o : AsymptoticCone p mK))
        (U : Filter ℕ) (𝓝 (e o : AsymptoticCone p mK)) :=
      (continuous_subtype_val.tendsto _).comp (hlim.tendsto_at o)
    apply tendsto_nhds_unique hpoint
    apply pkj mK η
      (Eventually.of_forall hL) wuv
    apply Eventually.of_forall
    intro k
    change a1S mK (L k) (ε k / 4)
      (ai6 η (L k)) (ψ k o)
    have wuy : Φ (τ k) 0 = ai6 η (L k) := by
      rw [(abp (τ k)).2.2.1, wuw]
    rw [← wuy]
    exact b1Y k o
  have wuz (x : A) :
      (alk mK (e x) : ℝ) ^ 2 / 2 = f x := by
    apply wtA mK
      (Eventually.of_forall hL) (Eventually.of_forall (fun k => b1Y k x))
      ((continuous_subtype_val.tendsto _).comp (hlim.tendsto_at x))
    have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 (2 * r) :=
      Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r) x.property
    have aQh := ((aoS.tendsto_at hx).comp hτ).mono_left hU
    change Tendsto (fun k => ((gk k).edist p (Φ (τ k) x)).toReal ^ 2 / 2)
      (U : Filter ℕ) (𝓝 (f x)) at aQh
    simp_rw [jg] at aQh
    exact aQh
  refine ⟨g, D, f, r, δ, hr, by linarith, hδ, hδr, hnorm, hf0, oq,
    H, b6E, ?_, ?_, ?_, ?_, ?_, pkB, aNc⟩
  · exact gDY.trans (congrArg (fun z => Metric.ball z δ) heo)
  · exact bkv.trans heo
  · rw [b6E, ← g.toMetricSpace_ball]
    exact @Metric.mem_ball_self _ g.toMetricSpace.toPseudoMetricSpace 0 δ hδ
  · simpa only [b6E] using hδA
  · intro x hx
    have apn : x ∈ g.ball 0 δ := b6E ▸ hx
    rw [hHe x apn]
    exact (wuz ⟨x, hδA apn⟩).symm
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
set_option maxHeartbeats 800000 in
theorem wxC
    {m : ℕ} (hm : 0 < m) {M : Type u}
    [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qg M] [NoncompactSpace M] [Qf M] [BorelSpace M]
    [Qc (Qa ℝ (Fin (m + 1))) M] [Qd (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (m + 1)) ≤
        (F.metric t).e6 ((F.metric t).ball x r))
    {t₀ t₁ : ℝ} (ht₀ : t₀ < 0) (ht₁ : t₁ ≤ 0) (fkN : t₀ ≤ t₁)
    (p : M) (z9 : 0 < (F.metric t₁).aEt p)
    (aFo : ¬ BddAbove (range (fun x =>
      ((F.metric t₀).edist p x).toReal ^ 2 * (F.connection t₀).aF x))) :
    ∃ C : d5.{u} (m + 1), ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ cBE : bY (m + 1) C.carrier (Iio δ), ∃ base : C.carrier,
        (∀ t ∈ Iio δ, C.aio (cBE.metric t)) ∧
        (∀ t ∈ Iio δ, ∀ x, (cBE.connection t).aaO x) ∧
        (∀ t ∈ Iio δ, ∀ x,
          (cBE.connection t).iQ x ≤ 4 * (((m + 1 : ℕ) : ℝ)) ^ 2) ∧
        0 < (cBE.connection 0).aF base ∧
        0 < (cBE.metric 0).aEt base ∧
        ∃ (γ : ℝ → C.carrier) (f : C.carrier → ℝ),
          γ 0 = base ∧
          (∀ s t : ℝ, (cBE.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
          f = (cBE.metric 0).aiH γ ∧
          ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧
          RiemannianMetric.aJ6 (cBE.connection 0) f ∧
          RiemannianMetric.aIC (cBE.connection 0) f ∧ f base = 0 := by
  obtain ⟨C, δ, hδ, aBe, H, base, hc, hop, hnorm, hscalar, gDD, w8⟩ :=
    plr hm hC F
      hcomplete yZ hK hbound hκ ark ht₀ ht₁ fkN p z9 aFo
  let : Qg C.carrier := connectedSpace_iff_univ.mpr C.connected
  let : Qc (Qa ℝ (Fin (m + 1))) (ULift.{u} C.carrier) :=
    Poincare.Manifold.aMS _ C.carrier
  let : Qd (𝓡 (m + 1)) ∞ (ULift.{u} C.carrier) :=
    Poincare.Manifold.aTa (𝓡 (m + 1)) C.carrier
  let : Qg (ULift.{u} C.carrier) :=
    (Homeomorph.ulift.connectedSpace_iff).mpr inferInstance
  let : SecondCountableTopology (ULift.{u} C.carrier) :=
    Homeomorph.ulift.secondCountableTopology
  let L : d5.{u} (m + 1) :=
    d5.btL (m + 1) (ULift.{u} C.carrier)
  let cg8 : bY (m + 1) (ULift.{u} C.carrier) (Iio δ) := H.ulift
  let := C.aTE (H.metric 0)
  obtain ⟨γ, hγ, hγ0⟩ := w8
  let dDW : ℝ → ULift.{u} C.carrier := fun s => ULift.up.{u} (γ s)
  have ply : dDW 0 = ULift.up.{u} base := congrArg ULift.up hγ0
  have evN : ∀ s t : ℝ, (cg8.metric 0).edist (dDW s) (dDW t) =
      ENNReal.ofReal |s - t| := by
    intro s t
    rw [show (cg8.metric 0).edist (dDW s) (dDW t) =
      (H.metric 0).edist (γ s) (γ t) by exact H.cHT 0 _ _]
    change edist (γ s) (γ t) = ENNReal.ofReal |s - t|
    rw [hγ.edist_eq, edist_dist, Real.dist_eq]
  have jML (t : ℝ) (ht : t ∈ Iio δ) : mC (cg8.metric t) :=
    (H.daL t).mpr (hc t ht)
  have plz (t : ℝ) (ht : t ∈ Iio δ) (x : ULift.{u} C.carrier) :
      (cg8.connection t).aaO x :=
    (H.cAl t x).mpr (hop t ht x.down)
  have m5 : (cg8.connection 0).bKS := by
    intro x v
    exact ((cg8.connection 0).aH9
      (hC.acO (m + 1) (ULift.{u} C.carrier)
        (cg8.metric 0) (cg8.connection 0)) x (plz 0 hδ x) v).1
  obtain ⟨hf, hu, _, hz, hf0⟩ := (cg8.metric 0).gnN
    (cg8.connection 0) (jML 0 hδ) m5 evN
  have wxF : (cg8.metric 0).aEt (ULift.up.{u} base) =
      (H.metric 0).aEt base := by
    simp only [RiemannianMetric.aEt, cg8, H.gwh]
  refine ⟨L, δ, hδ, aBe, cg8, ULift.up.{u} base, jML, plz, ?_, ?_,
    wxF.symm ▸ gDD, dDW, (cg8.metric 0).aiH dDW,
    ply, evN, rfl, hf, hu, hz, ?_⟩
  · intro t ht x
    simpa only [cg8, H.b0V] using hnorm t ht x.down
  · simpa only [cg8, H.bWR] using hscalar
  · simpa only [ply] using hf0
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t3Space d5.abd
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped _root_.Topology
theorem wns
    {m : ℕ} {M : Type u} [Qb M] [Qf M] [BorelSpace M]
    [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin (m + 1))) M]
    [Qd (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : kD.{u}) (hm : 0 < m)
    (F : bY (m + 1) M J) {a b ν : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (hν : 0 < ν)
    (z9 : ∀ t ∈ Icc a b, ∀ x : M,
      ENNReal.ofReal ν ≤ (F.metric t).e6 ((F.metric t).ball x 1))
    (hbad : ∀ K : ℝ, ∃ t ∈ Ioc a b, ∃ x : M,
      K < (t - a) * (F.connection t).aF x) :
    ∃ (C : d5.{0} (m + 1)) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      ∃ G : bY (m + 1) C.carrier (Iio δ), ∃ p : C.carrier,
        (∀ t ∈ Iio δ, mC (G.metric t)) ∧
        0 < (G.connection 0).iQ p ∧
        (∀ t ∈ Iio δ, ∀ x : C.carrier,
          (G.connection t).iQ x ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * 4) ∧
        (∀ t ∈ Iio δ, ∀ x : C.carrier,
          (G.connection t).aaO x) ∧
        (∀ r : ℝ, 0 < r →
          ENNReal.ofReal (((ν / 2 ^ (m + 1)) / 2 ^ (m + 1)) * r ^ (m + 1)) ≤
            (G.metric 0).e6 ((G.metric 0).ball p r)) := by
  obtain ⟨p, τ, Q, A, hA, _, hQ, hsub, hτ, aC5, hscalar, cQ⟩ :=
    F.wo5 hC hm hab hJ
      hcomplete yZ hbad
  have hν' : 0 < ν / 2 ^ (m + 1) := by positivity
  have jG (r : ℝ) (hr : 0 < r) : ∀ᶠ k in atTop,
      ENNReal.ofReal ((ν / 2 ^ (m + 1)) *
        (r / Real.sqrt (Q k)) ^ (m + 1)) ≤
          (F.metric (τ k)).e6
            ((F.metric (τ k)).ball (p k) (r / Real.sqrt (Q k))) := by
    filter_upwards [cQ r hr] with k hk
    apply (F.metric (τ k)).piu
      (F.connection (τ k)) (by omega) (hcomplete _ (hτ k))
      (fun x v => ((F.connection (τ k)).aH9
        (hC.acO _ M _ _) x (yZ _ (hτ k) x) v).1)
      (p k) (p k) zero_lt_one (div_pos hr (Real.sqrt_pos.mpr (hQ k))) hk hν.le
    · let : Bundle.RiemannianBundle (Qe (𝓡 (m + 1)) : M → Type _) :=
        ⟨(F.metric (τ k)).toRiemannianMetric⟩
      change (F.metric (τ k)).edist (p k) (p k) < ENNReal.ofReal (1 / 2)
      have hself : (F.metric (τ k)).edist (p k) (p k) = 0 :=
        Manifold.riemannianEDist_self
      rw [hself]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    · simpa only [one_pow, mul_one] using z9 (τ k) (hτ k) (p k)
  obtain ⟨σ, _, δ, hδ, aBe, G, hc, aBm, hv⟩ :=
    wpe
      hC hm (fun _ => M) (fun _ => J) (fun _ => F) p Q τ A A hQ hA hA
      (fun k => (hsub k).trans hJ)
      (fun k t ht => hcomplete t (hsub k ht))
      (fun k t ht => yZ t (hsub k ht)) hscalar aC5 hν'
      (fun r hr => (jG r hr).frequently)
  exact ⟨G.f9, δ, hδ, aBe, G.m4, G.base,
    hc, aBm.1, aBm.2.1, aBm.2.2, hv⟩
end PoincareMT.bY
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  bY.aK7 bY.aK8 bY.aK9
  cbE ezf
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz 3 M} {S : afq K}
set_option maxHeartbeats 800000 in
theorem zgZ
    (hC : kD.{u}) (L : awI S)
    {t₀ : ℝ} (ht₀ : t₀ < 0) (p : L.convergence.limit.carrier.carrier)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t₀).aF))
    {η : ℝ} (hη : 0 < η) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    ∃ (q : ℕ → L.convergence.limit.carrier.carrier) (r : ℕ → ℝ)
      (hQ : ∀ i, 0 < (L.convergence.limit.flow.connection t₀).aF (q i)),
      let F := L.convergence.limit.flow
      let Q := fun i => (F.connection t₀).aF (q i)
      let R := fun i => r i * Real.sqrt (Q i)
      let H := fun i =>
        (F.ulift : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).cCS
          (Q i) (hQ i) t₀
      (∀ i, 0 < r i ∧
        (∀ x ∈ (F.metric t₀).ball (q i) (r i), (F.connection t₀).aF x ≤ 4 * Q i) ∧
        ∀ s ≤ t₀, ∀ x ∈ (F.metric t₀).ball (q i) (r i),
          (F.connection s).iQ x ≤ 36 * Q i) ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop ∧
      Tendsto Q atTop atTop ∧ Tendsto R atTop atTop ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal * Real.sqrt (Q i)) atTop atTop ∧
      Tendsto (fun i => r i / ((F.metric t₀).edist p (q i)).toReal) atTop (𝓝 0) ∧
      (∀ i, ((H i).connection 0).aF (ULift.up (q i)) = 1) ∧
      ∃ ν : ℝ, 0 < ν ∧
        (∀ᶠ i in atTop, ENNReal.ofReal ν ≤
          ((H i).metric 0).e6 (((H i).metric 0).ball (ULift.up (q i)) 1)) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < η ∧
          ∃ G : al3
            (fun _ => (d5.btL 3
              (ULift.{u} L.convergence.limit.carrier.carrier)).shrink)
            (fun i t => (H i).shrink.metric (t - δ))
            (fun i => equivShrink (ULift.{u} L.convergence.limit.carrier.carrier)
              (ULift.up (q i))) δ,
            (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
            (1 / 2 : ℝ) ≤ 9 * (G.m4.connection 0).iQ G.base ∧
            (0 < (G.m4.connection 0).iQ G.base ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).iQ x ≤ 36) ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).aaO x) ∧
             (letI := G.f9.aTE (G.m4.metric 0)
              ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base)) := by
  let : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  obtain ⟨q, r, adh, hd, zg2, hR, hdQ, hratio⟩ :=
    L.zg1 hC ht₀ p aFo
  let F := L.convergence.limit.flow
  let V : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  have hQ (i : ℕ) : 0 < (F.connection t₀).aF (q i) := (adh i).1
  let Q := fun i => (F.connection t₀).aF (q i)
  let R := fun i => r i * Real.sqrt (Q i)
  let H := fun i => V.cCS (Q i) (hQ i) t₀
  have htime (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i)) : t₀ + s / Q i < 0 := by
    have h := (div_lt_iff₀ (hQ i)).mpr hs
    linarith
  have ko (i : ℕ) (a : ℝ) : Icc a 0 ⊆ interior (Iio (-t₀ * Q i)) := by
    rw [isOpen_Iio.interior_eq]
    intro s hs
    exact hs.2.trans_lt (mul_pos (neg_pos.mpr ht₀) (hQ i))
  have cBz (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i)) :
      mC ((H i).metric s) := by
    apply V.dDO
    exact (F.daL _).mpr (L.convergence.limit.complete _ (htime i s hs))
  have cuG (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i))
      (x : ULift.{u} L.convergence.limit.carrier.carrier) :
      ((H i).connection s).aaO x := by
    apply V.cJk
    exact (F.cAl _ x).mpr
      (L.convergence.limit.au2 _ (htime i s hs) x.down)
  have hball (i : ℕ) : ((H i).metric 0).ball (ULift.up (q i)) (R i) =
      (V.metric t₀).ball (ULift.up (q i)) (r i) := by
    change (ac3 (V.metric (t₀ + 0 / Q i)) (Q i) (hQ i)).ball _ _ = _
    rw [cJj, zero_div, add_zero]
    dsimp only [R]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hQ i)).ne']
  have dpr (i : ℕ) (s : ℝ) (hs : s ≤ 0)
      (x : ULift.{u} L.convergence.limit.carrier.carrier)
      (hx : x ∈ ((H i).metric 0).ball (ULift.up (q i)) (R i)) :
      ((H i).connection s).aF x ≤ 4 := by
    have hst : t₀ + s / Q i ≤ t₀ :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
    have hx' : x.down ∈ (F.metric t₀).ball (q i) (r i) := by
      have := (hball i) ▸ hx
      simpa only [RiemannianMetric.ball, Set.mem_ofPred_eq, V, F.cHT] using this
    have hscalar := (L.convergence.limit.eXR
      L.dFX x.down (hst.trans_lt ht₀) ht₀ hst).trans
        ((adh i).2.2.1 x.down hx')
    dsimp only [H, bY.cCS]
    rw [bY.dDK, F.bWR]
    have h := mul_le_mul_of_nonneg_left hscalar (inv_nonneg.mpr (hQ i).le)
    calc
      _ ≤ (Q i)⁻¹ * (4 * Q i) := h
      _ = 4 := by rw [← mul_assoc, mul_comm _ 4, mul_assoc, inv_mul_cancel₀ (hQ i).ne', mul_one]
  have aC5 (i : ℕ) :
      ((H i).connection 0).aF (ULift.up (q i)) = 1 := by
    dsimp only [H, bY.cCS]
    rw [bY.dDK, zero_div, add_zero, F.bWR]
    exact inv_mul_cancel₀ (hQ i).ne'
  have hκ := L.convergence.limit.j3F
    hC K.aqS L.dFW L.dFX ht₀
  have hκH (i : ℕ) : a9p ((H i).metric 0) ((H i).connection 0)
      (K.kappa / 729) := by
    change a9p
      (ac3 (V.metric (t₀ + 0 / Q i)) (Q i) (hQ i))
      (asA (V.metric (t₀ + 0 / Q i))
        (V.connection (t₀ + 0 / Q i)) (Q i) (hQ i)) (K.kappa / 729)
    rw [show t₀ + 0 / Q i = t₀ by simp]
    exact
      (F.iFX t₀ hκ :
        a9p (V.metric t₀) (V.connection t₀) (K.kappa / 729)).ac3
          (Q i) (hQ i)
  let ν := (K.kappa / 729) * (1 / 6 : ℝ) ^ 3
  have hν : 0 < ν := mul_pos (div_pos K.aqS (by norm_num)) (by norm_num)
  have z9 : ∀ᶠ i in atTop, ENNReal.ofReal ν ≤
      ((H i).metric 0).e6 (((H i).metric 0).ball (ULift.up (q i)) 1) := by
    filter_upwards [hR.eventually_ge_atTop (1 / 6 : ℝ)] with i hi
    have cQ := (hκH i).2 (ULift.up (q i)) (1 / 6) (by norm_num) (by
      intro x hx
      have hxR : x ∈ ((H i).metric 0).ball (ULift.up (q i)) (R i) :=
        lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hi)
      have hx' : x.down ∈ (F.metric t₀).ball (q i) (r i) := by
        have := (hball i) ▸ hxR
        simpa only [RiemannianMetric.ball, Set.mem_ofPred_eq, V, F.cHT] using this
      have hb := (adh i).2.2.2 t₀ le_rfl x.down hx'
      change |(asA (V.metric (t₀ + 0 / Q i))
        (V.connection (t₀ + 0 / Q i)) (Q i) (hQ i)).iQ x| ≤ _
      rw [iF2, zero_div, add_zero,
        F.b0V, abs_mul, abs_of_pos (inv_pos.mpr (hQ i))]
      have hnonneg : 0 ≤ (F.connection t₀).iQ x.down := Real.sqrt_nonneg _
      rw [abs_of_nonneg hnonneg]
      have := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hQ i).le)
      calc
        _ ≤ (Q i)⁻¹ * (36 * Q i) := this
        _ = 36 * ((Q i)⁻¹ * Q i) := by ring
        _ = (1 / 6 : ℝ)⁻¹ ^ 2 := by rw [inv_mul_cancel₀ (hQ i).ne']; norm_num)
    rw [auP] at cQ
    exact cQ.trans (MeasureTheory.measure_mono
      (fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 6 : ℝ) ≤ 1))))
  let A : ℕ → ℝ := fun i => (i : ℝ) + 1
  have hA : Tendsto A atTop atTop := tendsto_atTop_mono
    (fun i => show (i : ℝ) ≤ A i by dsimp [A]; linarith) tendsto_natCast_atTop_atTop
  obtain ⟨δ, hδ, aBe, hδη, G, azO, bBU, aBm, buS, dTv⟩ :=
    bY.wo4
      hC (by norm_num : 0 < 2)
      (fun _ => d5.btL 3 (ULift.{u} L.convergence.limit.carrier.carrier))
      (fun i => Iio (-t₀ * Q i)) H (fun i => ULift.up (q i)) A R hA hR
      (fun i => ko i (-A i))
      (fun i s hs => cBz i s (interior_subset (ko i (-A i) hs)))
      (fun i s hs => cuG i s (interior_subset (ko i (-A i) hs)))
      (fun i s hs => dpr i s hs.2) aC5 hν z9 hη
  have zg3 (x : ULift.{u} L.convergence.limit.carrier.carrier) :
      MonotoneOn (fun t => (V.connection t).aF x) (Iio 0) := by
    intro s hs t ht hst
    simpa only [V, F.bWR] using
      L.convergence.limit.eXR
        L.dFX x.down hs ht hst
  have lqg (i : ℕ) (x : ULift.{u} L.convergence.limit.carrier.carrier)
      (hx : x ∈ (V.metric t₀).ball (ULift.up (q i)) (r i)) :
      (V.connection t₀).aF x ≤ 4 * Q i := by
    rw [F.bWR]
    apply (adh i).2.2.1 x.down
    simpa only [RiemannianMetric.ball, Set.mem_ofPred_eq, V, F.cHT] using hx
  have w8 := V.zgQ hC (by norm_num : 0 < 2)
    (fun t ht => (F.daL t).mpr (L.convergence.limit.complete t ht))
    (fun t ht x => (F.cAl t x).mpr
      (L.convergence.limit.au2 t ht x.down))
    zg3 t₀ ht₀ (ULift.up p) (fun i => ULift.up (q i)) r Q
    (fun i => (adh i).2.1) hQ lqg
    (by simpa only [V, F.cHT] using hd)
    (by simpa only [V, F.cHT] using hdQ) hR
    (by simpa only [V, F.cHT] using hratio) hδ G (azO 0 hδ)
  refine ⟨q, r, hQ, (fun i => (adh i).2), hd, zg2, hR, hdQ, hratio,
    aC5, ν, hν, z9, δ, hδ, aBe, hδη, G, azO,
    by norm_num at bBU ⊢; exact bBU, aBm, ?_, dTv, w8⟩
  norm_num at buS ⊢
  exact buS
end awI
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem zeB
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    (v : ℝ) {R : ℝ} (hR : 0 < R)
    (z9 : ∀ A : ℝ, 0 < A → A < R → ∀ᶠ k in atTop,
      ENNReal.ofReal (v * A ^ n) ≤
        (S.carrier (G.subsequence k)).dTG
          ((S.flow (G.subsequence k)).w9 0)
          ((S.flow (G.subsequence k)).azx A)) :
    ENNReal.ofReal (v * R ^ n) ≤
      G.f9.dTG
        (G.m4.w9 0) (G.m4.azx R) := by
  let V := G.f9.dTG
    (G.m4.w9 0) (G.m4.azx R)
  have hbound (C : ℝ) (hC : 1 < C) (hC2 : C < 2) :
      ENNReal.ofReal (v * (R / C) ^ n) ≤ ENNReal.ofReal C ^ n * V := by
    have hC0 := zero_lt_one.trans hC
    have hA : 0 < R / C := div_pos hR hC0
    have hAR : R / C < R := (div_lt_self hR hC)
    obtain ⟨k, fTB, bV5⟩ :=
      ((z9 (R / C) hA hAR).and
        (G.plH
          hT hcomplete hA hC hC2)).exists
    have heq : C * (R / C) = R := mul_div_cancel₀ R hC0.ne'
    exact fTB.trans (by simpa only [heq] using bV5)
  have hleft : Tendsto (fun C : ℝ => ENNReal.ofReal (v * (R / C) ^ n))
      (𝓝[>] (1 : ℝ)) (𝓝 (ENNReal.ofReal (v * R ^ n))) := by
    have hreal : Tendsto (fun C : ℝ => v * (R / C) ^ n)
        (𝓝[>] (1 : ℝ)) (𝓝 (v * R ^ n)) := by
      have hid : Tendsto (fun C : ℝ => C) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [div_one, Pi.div_apply] using (tendsto_const_nhds (x := v)).mul
        (((tendsto_const_nhds (x := R)).div hid (one_ne_zero : (1 : ℝ) ≠ 0)).pow n)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have xg : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_one, one_pow] using
      ENNReal.Tendsto.pow (n := n)
        ((ENNReal.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hright : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n * V)
      (𝓝[>] (1 : ℝ)) (𝓝 V) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul xg (Or.inl one_ne_zero)
      tendsto_const_nhds (Or.inr ENNReal.one_ne_top)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with C hC hC2
  exact hbound C hC hC2
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem zeC
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    (κ : ℝ) {R : ℝ} (hR : 0 < R)
    (ark : ∀ᶠ k in atTop, ∀ A : ℝ, 0 < A →
      (∀ x ∈ (S.flow (G.subsequence k)).azx A,
        |((S.flow (G.subsequence k)).flow.connection 0).iQ x| ≤ A⁻¹ ^ 2) →
      ENNReal.ofReal (κ * A ^ n) ≤
        (S.carrier (G.subsequence k)).dTG
          ((S.flow (G.subsequence k)).w9 0)
          ((S.flow (G.subsequence k)).azx A))
    (acn : ∀ A : ℝ, 0 < A → A < R → ∀ᶠ k in atTop,
      ∀ x ∈ (S.flow (G.subsequence k)).azx A,
        |((S.flow (G.subsequence k)).flow.connection 0).iQ x| ≤ A⁻¹ ^ 2) :
    ENNReal.ofReal (κ * R ^ n) ≤
      G.f9.dTG
        (G.m4.w9 0) (G.m4.azx R) := by
  apply G.zeB hT hcomplete κ hR
  intro A hA hAR
  filter_upwards [ark, acn A hA hAR] with k hk hbound
  exact hk A hA hbound
private theorem fpr
    (G : adL S) (q : G.f9.carrier)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∃ j, ∃ U : Set (ℝ × Qa ℝ (Fin n)), IsOpen U ∧ p ∈ U ∧
      ∀ z ∈ U, z.1 ∈ Ioo T' T ∧ z.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j := by
  let c := extChartAt (𝓡 n) q
  obtain ⟨j, hj⟩ := G.aoZ
    (isCompact_singleton (x := c.symm p.2))
  have hc : ContinuousAt c.symm p.2 :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp).contMDiffAt
      (extChartAt_target_mem_nhds' hp)).continuousAt
  have hU : ∀ᶠ z : ℝ × Qa ℝ (Fin n) in 𝓝 p,
      z.1 ∈ Ioo T' T ∧ z.2 ∈ c.target ∧ c.symm z.2 ∈ G.exhaustion j :=
    inter_mem (continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht))
      (inter_mem (continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp))
        ((hc.comp continuousAt_snd).preimage_mem_nhds
          ((G.ae9 j).mem_nhds (hj (mem_singleton _)))))
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.mp hU
  exact ⟨j, U, hUo, hpU, hUsub⟩
private theorem eWN
    (G : adL S) (q : G.f9.carrier)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    ∀ᶠ z : ℕ × (ℝ × Qa ℝ (Fin n)) in atTop ×ˢ 𝓝 p,
      z.2.1 ∈ Ioo T' T ∧ z.2.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2.2 ∈ G.exhaustion z.1 := by
  obtain ⟨j, U, hUo, hpU, hU⟩ := fpr G q p ht hp
  filter_upwards [(eventually_ge_atTop j).prod_mk (hUo.mem_nhds hpU)] with z hz
  exact ⟨(hU z.2 hz.2).1, (hU z.2 hz.2).2.1,
    G.auQ hz.1 (hU z.2 hz.2).2.2⟩
private theorem iCy
    (G : adL S) (q : G.f9.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦
      iteratedFDeriv ℝ r (G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1))
        a b) z.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.w9 t).inner x v w) a b) p)) := by
  obtain ⟨j, U, hUo, hpU, hU⟩ := fpr G q p ht hp
  obtain ⟨C, hC, hpC, hCU⟩ := exists_compact_between isCompact_singleton hUo
    (singleton_subset_iff.mpr hpU)
  have hCn : C ∈ 𝓝 p := mem_of_superset
    (isOpen_interior.mem_nhds (hpC (mem_singleton p))) interior_subset
  have hunif : TendstoUniformlyOn
      (fun k ↦ iteratedFDeriv ℝ r (G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) a b))
      (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.w9 t).inner x v w) a b)) atTop C := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, _, hN⟩ := G.aWC q j r C hC
      (fun z hz ↦ hU z (hCU hz)) ε hε
    exact (eventually_ge_atTop N).mono (fun k hk z hz ↦ by
      simpa only [dist_eq_norm, norm_sub_rev, bUm, d5.aGK]
        using hN k hk a b z hz)
  have f0J : TendstoUniformlyOn
      (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦
        iteratedFDeriv ℝ r (G.f9.ahT q
          (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1)) a b))
      (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.w9 t).inner x v w) a b)) (atTop ×ˢ 𝓝 p) C :=
    fun V hV ↦ tendsto_fst.eventually (hunif V hV)
  apply f0J.tendsto_comp
    ((G.m4.eyJ q a b p ht hp).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuousWithinAt
  rw [nhdsWithin_eq_nhds.mpr hCn]
  exact tendsto_snd
private theorem gK5
    (G : adL S) (q : G.f9.carrier) (r : ℕ)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦ iteratedFDeriv ℝ r
      (fun y ↦ G.f9.ahT q
        (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1))
        a b (z.2.1, y)) z.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (fun y ↦ G.f9.ahT q
        (fun t x v w ↦ (G.m4.w9 t).inner x v w) a b (p.1, y)) p.2)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r ↦
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin n)))
  have h := P.continuous.continuousAt.tendsto.comp
    (iCy G q r a b p ht hp)
  have hlim : iteratedFDeriv ℝ r (fun y ↦ G.f9.ahT q
      (fun t x v w ↦ (G.m4.w9 t).inner x v w) a b (p.1, y)) p.2 =
      P (iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t x v w ↦ (G.m4.w9 t).inner x v w) a b) p) := by
    ext v
    exact Poincare.Analysis.bPq _
      (G.m4.eyJ q a b p ht hp) r v
  rw [← hlim] at h
  apply h.congr'
  filter_upwards [eWN G q p ht hp] with z hz
  ext v
  exact (Poincare.Analysis.bPq _
    ((G.embedding z.1).j0f
      (G.ae9 z.1) q a b z.2 hz.1 hz.2) r v).symm
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem iCu
    (G : adL S) (k : ℕ) (q : G.f9.carrier)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm p.2 ∈ G.exhaustion k) :
    ∀ᶠ y in 𝓝 p.2,
      let φ := fun z ↦ ((G.embedding k).toFun (p.1, (extChartAt (𝓡 n) q).symm z)).2
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ y ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y) ∧
      ∀ a b : Fin n, ((S.flow (G.subsequence k)).w9 p.1).c7 φ y
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b) =
          G.f9.ahT q
            (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
            a b (p.1, y) := by
  let c := extChartAt (𝓡 n) q
  let f : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y ↦ ((G.embedding k).toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 k)
  apply Filter.Eventually.mono (hW.mem_nhds hp)
  intro y hy
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy.1).contMDiffAt
      (extChartAt_target_mem_nhds' hy.1)
  have hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (c.symm y) :=
    (G.embedding k).aVQ (G.ae9 k) ht hy.2
  have hd : mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y =
      (mfderiv (𝓡 n) (𝓡 n) f (c.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) c.symm y) :=
    mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  refine ⟨hf.comp y hc, ?_, ?_⟩
  · change Function.Injective (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y)
    rw [hd]
    have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact ((G.embedding k).dcy
      (G.ae9 k) ht hy.2).1.comp hi.injective
  · intro a b
    change ((S.flow (G.subsequence k)).w9 p.1).inner (f (c.symm y))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y (EuclideanSpace.basisFun (Fin n) ℝ b)) = _
    rw [hd]
    rfl
theorem iCv
    (G : adL S) (q : G.f9.carrier)
    (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦
      ((S.flow (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun (z.2.1, (extChartAt (𝓡 n) q).symm z.2.2)).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.m4.flow.connection p.1).iQ
        ((extChartAt (𝓡 n) q).symm p.2))) := by
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.f9.bDa
    (G.m4.w9 p.1) q p.1 p.2 hp
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  let φ := fun (z : ℕ × (ℝ × Qa ℝ (Fin n))) y ↦
    ((G.embedding z.1).toFun (z.2.1, (extChartAt (𝓡 n) q).symm y)).2
  have hφ := (eWN G q p ht hp).mono fun z hz ↦
    iCu G z.1 q z.2 hz.1 hz.2
  have hj (r : ℕ) (_hr : r ≤ 2) (a b : Fin n) :
      Tendsto (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦ iteratedFDeriv ℝ r
        (fun y ↦ ((S.flow (G.subsequence z.1)).w9 z.2.1).c7
          (φ z) y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) z.2.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (fun y ↦ g.inner y
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) p.2)) := by
    rw [G.f9.bXw
      q (fun _ x v w ↦ (G.m4.w9 p.1).inner x v w) p.1 p.2 g hg r a b]
    apply (gK5 G q r a b p ht hp).congr'
    filter_upwards [hφ] with z hz
    have he : (fun y ↦ ((S.flow (G.subsequence z.1)).w9 z.2.1).c7
        (φ z) y (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 z.2.2]
        (fun y ↦ G.f9.ahT q
          (aL1 G.m4 (S.flow (G.subsequence z.1)) (G.embedding z.1))
          a b (z.2.1, y)) := hz.mono (fun y hy ↦ hy.2.2 a b)
    exact (he.iteratedFDeriv ℝ r).self_of_nhds.symm
  have hn := aO.fYz
    (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) ↦
      (S.flow (G.subsequence z.1)).flow.connection z.2.1) φ D
    (fun z ↦ z.2.2) p.2 (hφ.mono fun _ hz ↦ hz.mono fun _ hy ↦ ⟨hy.1, hy.2.1⟩) hj
  rw [G.f9.exA
    (G.m4.w9 p.1) (G.m4.flow.connection p.1) q p.1 p.2 hp g D hg] at hn
  exact hn
theorem gKW₉₉
    (G : adL S) (p : ℝ × G.f9.carrier)
    (ht : p.1 ∈ Ioo T' T) :
    Tendsto (fun z : ℕ × (ℝ × G.f9.carrier) ↦
      ((S.flow (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun z.2).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.m4.flow.connection p.1).iQ p.2)) := by
  let c := extChartAt (𝓡 n) p.2
  have hx : p.2 ∈ c.source := mem_extChartAt_source p.2
  have hc : ContinuousAt (fun z : ℝ × G.f9.carrier ↦ (z.1, c z.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt p.2).comp continuousAt_snd)
  have hn := (G.iCv p.2
    (p.1, c p.2) ht (c.map_source hx)).comp (tendsto_id.prodMap hc.tendsto)
  change Tendsto (fun z : ℕ × (ℝ × G.f9.carrier) ↦
      ((S.flow (G.subsequence z.1)).flow.connection z.2.1).iQ
        ((G.embedding z.1).toFun (z.2.1, c.symm (c z.2.2))).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.m4.flow.connection p.1).iQ
        (c.symm (c p.2)))) at hn
  rw [c.left_inv hx] at hn
  apply hn.congr'
  filter_upwards [tendsto_snd.eventually (continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 n) p.2))] with z hz
  rw [c.left_inv hz]
theorem iCw₉₉
    (G : adL S)
    {A : Set (ℝ × G.f9.carrier)} (hA : IsCompact A)
    (ht : ∀ p ∈ A, p.1 ∈ Ioo T' T) {B : ℝ}
    (hB : ∀ p ∈ A, (G.m4.flow.connection p.1).iQ p.2 < B) :
    ∀ᶠ k in atTop, ∀ p ∈ A,
      ((S.flow (G.subsequence k)).flow.connection p.1).iQ
        ((G.embedding k).toFun p).2 < B := by
  classical
  have hlocal (p : A) : ∃ U ∈ 𝓝 p.val, ∀ᶠ k in atTop, ∀ z ∈ U,
      ((S.flow (G.subsequence k)).flow.connection z.1).iQ
        ((G.embedding k).toFun z).2 < B := by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp
      ((G.gKW₉₉ p.val (ht p.val p.property)).eventually
        (Iio_mem_nhds (hB p.val p.property)))
    exact ⟨{z | Q z}, hQ, hP.mono (fun k hk z hz ↦ hPQ hk hz)⟩
  choose U hU hb using hlocal
  obtain ⟨s, hs⟩ := hA.elim_nhds_subcover' (fun p hp ↦ U ⟨p, hp⟩)
    (fun p hp ↦ hU ⟨p, hp⟩)
  filter_upwards [s.eventually_all.mpr (fun p _ ↦ hb p)] with k hk p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hs hp)
  exact hk q hq p hpq
attribute [local instance] d5.t3Space
theorem zeD
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ G.m4.azx R,
      |(G.m4.flow.connection 0).iQ x| ≤ R⁻¹ ^ 2)
    {A : ℝ} (hA : 0 < A) (hAR : A < R) :
    ∀ᶠ k in atTop, ∀ x ∈ (S.flow (G.subsequence k)).azx A,
      |((S.flow (G.subsequence k)).flow.connection 0).iQ x| ≤ A⁻¹ ^ 2 := by
  obtain ⟨C, hC, jS2⟩ := exists_between
    (lt_min (by norm_num : (1 : ℝ) < 2) ((one_lt_div hA).mpr hAR))
  have hC0 : 0 < C := zero_lt_one.trans hC
  have zeE : C * A < R := (lt_div_iff₀ hA).mp (lt_min_iff.mp jS2).2
  let gL := G.m4.w9 0
  let pL := G.m4.base
  let K := {x | gL.edist pL x ≤ ENNReal.ofReal (C * A)}
  have hK : IsCompact K := gL.aEl hcomplete pL (C * A)
  have hKR : K ⊆ G.m4.azx R := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr zeE)
  have ap3 : R⁻¹ ^ 2 < A⁻¹ ^ 2 := by
    have hi : R⁻¹ < A⁻¹ := (inv_lt_inv₀ hR hA).mpr hAR
    nlinarith [inv_pos.mpr hR, inv_pos.mpr hA]
  have kq := G.iCw₉₉
    (isCompact_singleton.prod hK) (fun z hz ↦ by
      rcases z with ⟨t, x⟩
      rcases hz with ⟨rfl, _⟩
      exact hT)
    (B := A⁻¹ ^ 2) (fun z hz ↦ by
      rcases z with ⟨t, x⟩
      rcases hz with ⟨rfl, hx⟩
      exact (le_abs_self _).trans_lt ((hbound x (hKR hx)).trans_lt ap3))
  have hcover := G.lI8 hT hcomplete
  obtain ⟨j, hj⟩ := hcover A hA
  filter_upwards [kq, hj, eventually_ge_atTop j,
    G.lI3 hT hcover hA hC
      (lt_min_iff.mp jS2).1] with k chw bqR hjk fkL
  let Q := S.carrier (G.subsequence k)
  let gS := (S.flow (G.subsequence k)).w9 0
  let pS := (S.flow (G.subsequence k)).base
  let f := fun z ↦ ((G.embedding k).toFun (0, z)).2
  let inv := fun z ↦ ((G.embedding k).inverse (0, z)).2
  have hleft (z : G.f9.carrier) (hz : z ∈ G.exhaustion k) : inv (f z) = z :=
    (G.embedding k).gD3 hT hz
  have hbase : inv pS = pL := by
    rw [show pS = f pL from (congrArg Prod.snd (G.ay7 k)).symm]
    exact hleft pL (G.a1H k)
  let : EMetricSpace Q.carrier := Q.bck gS
  have hpS : pS ∈ (S.flow (G.subsequence k)).azx A := by
    change edist pS pS < ENNReal.ofReal A
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hA
  intro y hy
  obtain ⟨x, hx, rfl⟩ := bqR hy
  have hdist := (fkL pS hpS (f x) hy).1
  change gL.edist (inv pS) (inv (f x)) ≤ ENNReal.ofReal C * gS.edist pS (f x) at hdist
  rw [hbase, hleft x (G.auQ hjk hx)] at hdist
  have hxK : x ∈ K := by
    apply hdist.trans
    rw [ENNReal.ofReal_mul hC0.le]
    exact mul_le_mul_right (show gS.edist pS (f x) ≤ ENNReal.ofReal A from hy.le) _
  have h := chw (0, x) ⟨rfl, hxK⟩
  have hn : 0 ≤ ((S.flow (G.subsequence k)).flow.connection 0).iQ (f x) :=
    Real.sqrt_nonneg _
  rw [abs_of_nonneg hn]
  exact h.le
theorem zeF
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : G.f9.aio (G.m4.w9 0))
    (κ : ℝ)
    (ark : ∀ᶠ k in atTop, ∀ A : ℝ, 0 < A →
      (∀ x ∈ (S.flow (G.subsequence k)).azx A,
        |((S.flow (G.subsequence k)).flow.connection 0).iQ x| ≤ A⁻¹ ^ 2) →
      ENNReal.ofReal (κ * A ^ n) ≤
        (S.carrier (G.subsequence k)).dTG
          ((S.flow (G.subsequence k)).w9 0)
          ((S.flow (G.subsequence k)).azx A))
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ G.m4.azx R,
      |(G.m4.flow.connection 0).iQ x| ≤ R⁻¹ ^ 2) :
    ENNReal.ofReal (κ * R ^ n) ≤
      G.f9.dTG
        (G.m4.w9 0) (G.m4.azx R) := by
  apply G.zeC
    hT hcomplete κ hR ark
  exact fun A hA hAR ↦ G.zeD hT hcomplete hR hbound hA hAR
end PoincareMT.adL
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space
private def gMZ {n : ℕ} {C : d5.{0} n} {T : ℝ}
    (F : bY n C.carrier (Iio T)) (s : ℝ) :
    bY n C.carrier (Iio (T - s)) :=
  F.translate s (by
    rintro _ ⟨t, ht, rfl⟩
    change t < T - s at ht
    change t + s < T
    linarith)
    ordConnected_Iio ⟨T - s - 2, by simp, T - s - 1, by simp, by linarith⟩
private theorem qih {n : ℕ} (C : d5 n)
    (q : C.carrier) (B : ∀ _t : ℝ, ∀ x : C.carrier, C.tangent x → C.tangent x → ℝ)
    (a b : Fin n) (s : ℝ) :
    C.ahT q (fun t ↦ B (t + s)) a b =
      C.ahT q B a b ∘ (fun z ↦ z + (s, 0)) := by
  funext z
  change C.ahT q (fun t ↦ B (t + s)) a b z =
    C.ahT q B a b (z + (s, 0))
  have hz : z + (s, 0) = (z.1 + s, z.2) := Prod.ext rfl (add_zero _)
  rw [hz]
  rfl
def fqh {n : ℕ} {C : ℕ → d5.{0} n}
    {g : ∀ k, ℝ → (C k).metric} {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T) (s : ℝ) :
    al3 C (fun k t ↦ g k (t + s)) p (T - s) where
  f9 := G.f9
  m4 := gMZ G.m4 s
  base := G.base
  subsequence := G.subsequence
  ahP := G.ahP
  exhaustion := G.exhaustion
  ae9 := G.ae9
  bhm := G.bhm
  aWt := G.aWt
  aM9 := G.aM9
  aR6 := G.aR6
  embedding := G.embedding
  bCJ := G.bCJ
  aRj := G.aRj
  a1H := G.a1H
  ay7 := G.ay7
  b12 := by
    intro j K I hK hKE hI hIT ε hε
    obtain ⟨N, hjN, hN⟩ := G.b12 j K
      ((fun t : ℝ ↦ t + s) '' I) hK hKE (hI.image (continuous_id.add continuous_const))
      (by
        rintro _ ⟨t, ht, rfl⟩
        have hh : t < T - s := hIT ht
        change t + s < T
        linarith) ε hε
    exact ⟨N, hjN, fun k hk t ht ↦ hN k hk (t + s) (mem_image_of_mem _ ht)⟩
  aWC := by
    intro q j r K hK hKE ε hε
    let f := fun z : ℝ × Qa ℝ (Fin n) ↦ z + (s, 0)
    have hdom : f '' K ⊆ {z | z.1 ∈ Iio T ∧
        z.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j} := by
      rintro _ ⟨z, hz, rfl⟩
      have hh := hKE hz
      change z.1 + s ∈ Iio T ∧ z.2 + 0 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm (z.2 + 0) ∈ G.exhaustion j
      refine ⟨?_, by simpa only [add_zero] using hh.2⟩
      change z.1 + s < T
      have := hh.1
      change z.1 < T - s at this
      linarith
    obtain ⟨N, hjN, hN⟩ := G.aWC q j r (f '' K)
      (hK.image (continuous_id.add continuous_const)) hdom ε hε
    refine ⟨N, hjN, fun k hk a b z hz ↦ ?_⟩
    have hh := hN k hk a b (f z) (mem_image_of_mem f hz)
    let ck := G.f9.ahT q
      (fun t x v w ↦ bX6 G.f9 (C (G.subsequence k))
        (g (G.subsequence k) t) (G.embedding k) x v w) a b
    let cl := G.f9.ahT q
      (fun t x v w ↦ G.f9.aGK (G.m4.metric t) x v w) a b
    change ‖iteratedFDeriv ℝ r
      (G.f9.ahT q
        (fun t ↦ (fun u x v w ↦ bX6 G.f9 (C (G.subsequence k))
          (g (G.subsequence k) u) (G.embedding k) x v w) (t + s)) a b) z -
      iteratedFDeriv ℝ r (G.f9.ahT q
        (fun t ↦ (fun u x v w ↦ G.f9.aGK (G.m4.metric u) x v w)
          (t + s)) a b) z‖ < ε
    rw [qih G.f9 q
      (fun t x v w ↦ bX6 G.f9 (C (G.subsequence k))
        (g (G.subsequence k) t) (G.embedding k) x v w) a b s,
      qih G.f9 q
        (fun t x v w ↦ G.f9.aGK (G.m4.metric t) x v w) a b s]
    change ‖iteratedFDeriv ℝ r (fun w ↦ ck (w + (s, 0))) z -
      iteratedFDeriv ℝ r (fun w ↦ cl (w + (s, 0))) z‖ < ε
    rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := ck) r (s, 0) z,
      iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := cl) r (s, 0) z]
    exact hh
def j3L {n : ℕ} {C : ℕ → d5.{0} n}
    {g : ∀ k, ℝ → (C k).metric} {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T)
    (x : G.f9.carrier) (N : ℕ) (hx : x ∈ G.exhaustion N) :
    al3 (fun k ↦ C (G.subsequence (k + N)))
      (fun k ↦ g (G.subsequence (k + N))) (fun k ↦ G.embedding (k + N) x) T where
  f9 := G.f9
  m4 := G.m4
  base := x
  subsequence := id
  ahP := strictMono_id
  exhaustion := fun k ↦ G.exhaustion (k + N)
  ae9 := fun k ↦ G.ae9 (k + N)
  bhm := fun k ↦ G.bhm (k + N)
  aWt := fun k ↦ G.aWt (k + N)
  aM9 := fun k ↦ by
    simpa only [Nat.add_right_comm k 1 N] using G.aM9 (k + N)
  aR6 := by
    ext y
    constructor
    · exact fun _ ↦ mem_univ _
    · intro _
      have hy : y ∈ ⋃ k, G.exhaustion k := by rw [G.aR6]; exact mem_univ _
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨k, (monotone_nat_of_le_succ G.aM9)
        (by omega : k ≤ k + N) hk⟩
  embedding := fun k ↦ G.embedding (k + N)
  bCJ := fun k ↦ G.bCJ (k + N)
  aRj := fun k ↦ G.aRj (k + N)
  a1H := fun k ↦ (monotone_nat_of_le_succ G.aM9)
    (by omega : N ≤ k + N) hx
  ay7 := fun _ ↦ rfl
  b12 := by
    intro j K I hK hKE hI hIT ε hε
    obtain ⟨l, hjl, hl⟩ := G.b12 (j + N) K I hK hKE hI hIT ε hε
    exact ⟨l, by omega, fun k hk ↦ hl (k + N) (by omega)⟩
  aWC := by
    intro q j r K hK hKE ε hε
    obtain ⟨l, hjl, hl⟩ := G.aWC q (j + N) r K hK hKE ε hε
    exact ⟨l, by omega, fun k hk ↦ hl (k + N) (by omega)⟩
theorem zeG
    {n : ℕ} {C : ℕ → d5.{0} n} {T : ℝ}
    (F : ∀ k, bY n (C k).carrier (Iio T)) {p : ∀ k, (C k).carrier}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (κ : ℝ)
    (ark : ∀ k, ∀ r : ℝ, 0 < r →
      (∀ y ∈ ((F k).metric 0).ball (p k) r,
        |((F k).connection 0).iQ y| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤
        ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r))
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ y ∈ (G.m4.metric 0).ball G.base R,
      |(G.m4.connection 0).iQ y| ≤ R⁻¹ ^ 2) :
    ENNReal.ofReal (κ * R ^ n) ≤
      (G.m4.metric 0).e6 ((G.m4.metric 0).ball G.base R) := by
  obtain ⟨a, b, ha, hb, hbT, _⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr hT)
  have hsub : ∀ k : ℕ, Ioo a b ⊆ Iio T := fun _ _ ht ↦ ht.2.trans hbT
  let W := G.window F (ha.trans hb) hbT.le 0 hsub
  apply W.zeF ⟨ha, hb⟩ hcomplete κ
    (Eventually.of_forall fun k ↦ ark (G.subsequence (k + 0))) hR hbound
theorem zeH
    {n : ℕ} {C : ℕ → d5.{0} n} {T : ℝ}
    (F : ∀ k, bY n (C k).carrier (Iio T)) {p : ∀ k, (C k).carrier}
    (G : al3 C (fun k => (F k).metric) p T)
    (t : ℝ) (ht : t < T)
    (hcomplete : G.f9.aio (G.m4.metric t))
    (κ : ℝ)
    (ark : ∀ k, ∀ x : (C k).carrier, ∀ r : ℝ, 0 < r →
      (∀ y ∈ ((F k).metric t).ball x r,
        |((F k).connection t).iQ y| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤
        ((F k).metric t).e6 (((F k).metric t).ball x r)) :
    ∀ x : G.f9.carrier, ∀ r : ℝ, 0 < r →
      (∀ y ∈ (G.m4.metric t).ball x r,
        |(G.m4.connection t).iQ y| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤
        (G.m4.metric t).e6 ((G.m4.metric t).ball x r) := by
  intro x r hr hbound
  have hx : x ∈ ⋃ j, G.exhaustion j := by rw [G.aR6]; exact mem_univ _
  obtain ⟨N, hxN⟩ := mem_iUnion.mp hx
  let H := G.fqh t
  let H' := H.j3L x N hxN
  let F' := fun k ↦ gMZ (F (G.subsequence (k + N))) t
  have hzS (k : ℕ) (y : (C k).carrier) :
      ((F k).connection (0 + t)).iQ y =
        ((F k).connection t).iQ y :=
    congrArg (fun s ↦ ((F k).connection s).iQ y) (zero_add t)
  have hzL (y : G.f9.carrier) :
      (G.m4.connection (0 + t)).iQ y =
        (G.m4.connection t).iQ y :=
    congrArg (fun s ↦ (G.m4.connection s).iQ y) (zero_add t)
  have hvol := H'.zeG F'
    (by linarith : 0 < T - t)
    (by simpa only [H', H, j3L, fqh, gMZ, bY.translate, zero_add]
      using hcomplete) κ
    (fun k ↦ by
      convert! ark (G.subsequence (k + N)) (G.embedding (k + N) x) using 1
      simp only [F', H, fqh, gMZ, bY.translate, hzS, zero_add]) hr
    (by
      convert! hbound using 1
      simp only [H', H, j3L, fqh, gMZ, bY.translate, hzL, zero_add])
  simpa only [H', H, j3L, fqh, gMZ, bY.translate, zero_add]
    using hvol
end PoincareMT.al3
universe u
namespace PoincareMT.bY.zeI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
  bZx bZy bsl
end PoincareMT.bY.zeI
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
noncomputable section
universe u
namespace PoincareMT.apL
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {S : akq 3 M} (G : apL S)
def aED : bY 3 M (Iio 1) :=
  G.flow.translate (-1)
    (by rintro _ ⟨t, ht, rfl⟩; change t + -1 < 0; linarith [show t < 1 from ht])
    ordConnected_Iio ⟨-1, by simp, 0, by simp, by norm_num⟩
theorem iFV : G.aED.metric 0 = S.metric := by
  simpa only [aED, bY.translate, zero_add] using G.drH
theorem iFW (t : ℝ) (ht : t < 1) :
    Nonempty (bDC S.metric (G.aED.metric t) (1 - t)) := by
  have ht' : t + -1 < 0 := by linarith
  have heq : |t + -1| = 1 - t := by rw [abs_of_neg ht']; ring
  simpa only [aED, bY.translate, heq] using
    G.ccu (t + -1) ht'
theorem mmB (t : ℝ) (ht : t < 1) :
    mC (G.aED.metric t) := by
  obtain ⟨E⟩ := G.iFW t ht
  exact E.aio (sub_pos.mpr ht) S.complete
theorem qh8 (t : ℝ) (ht : t < 1) (x : M) :
    (G.aED.connection t).aaO x := by
  obtain ⟨E⟩ := G.iFW t ht
  exact E.if0 (sub_pos.mpr ht) S.connection
    (G.aED.connection t) S.cUe x
theorem qh9 (t : ℝ) (ht : t < 1) :
    a9p (G.aED.metric t)
      (G.aED.connection t) S.kappa := by
  obtain ⟨E⟩ := G.iFW t ht
  exact E.mmC (sub_pos.mpr ht) S.connection
    (G.aED.connection t) S.dFW
theorem qia :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t < 1 → ∀ x : M,
      |(G.aED.connection t).iQ x| ≤ B / (1 - t) := by
  obtain ⟨B, hB, hbound⟩ := S.a72
  refine ⟨B, hB, fun t ht x => ?_⟩
  obtain ⟨E⟩ := G.iFW t ht
  rw [E.aPX (sub_pos.mpr ht) S.connection, abs_mul,
    abs_of_pos (inv_pos.mpr (sub_pos.mpr ht)), div_eq_mul_inv, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hbound _) (inv_nonneg.mpr (sub_pos.mpr ht).le)
theorem zd7 (hC : kD.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, t < 1 → ∀ x : M,
      c / (1 - t) ≤ (G.aED.connection t).aF x := by
  obtain ⟨c, hc, jG⟩ := S.zd8 hC
  refine ⟨c, hc, fun t ht x => ?_⟩
  obtain ⟨E⟩ := G.iFW t ht
  rw [E.aF (sub_pos.mpr ht) S.connection, div_eq_mul_inv, mul_comm c]
  exact mul_le_mul_of_nonneg_left (jG _) (inv_nonneg.mpr (sub_pos.mpr ht).le)
theorem mmD (b : ℝ) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ b → ∀ x : M,
      |(G.aED.connection t).iQ x| ≤ C := by
  obtain ⟨B, hB, hbound⟩ := G.qia
  refine ⟨B / (1 - b), div_nonneg hB (sub_pos.mpr hb).le, fun t ht x => ?_⟩
  exact (hbound t (ht.trans_lt hb) x).trans
    (div_le_div_of_nonneg_left hB (sub_pos.mpr hb) (by linarith))
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
def mmE (a b : ℝ) (ha : a < 0) (hb : 0 < b) (hb1 : b < 1) :
    bY 3 (Shrink.{0} M) (Ioo a b) :=
  Poincare.Geometry.bY.ad8.asr G.aED.shrink
    (fun _ ht => ht.2.trans hb1)
    ordConnected_Ioo ⟨0, ⟨ha, hb⟩, b / 2, ⟨by linarith, by linarith⟩, by linarith⟩
def j3I (q : ℕ → M) (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hb1 : b < 1) (k : ℕ) :
    anZ 3 a b (afq.a4G (M := M)) where
  base := equivShrink M (q k)
  flow := G.mmE a b ha hb hb1
  e6 := (afq.a4G (M := M)).cg9
    ((G.mmE a b ha hb hb1).metric 0)
  dDG := fun _ _ => (1, 0)
  eSJ := fun _ _ => rfl
  dpn := fun _ _ => rfl
def qib (q : ℕ → M) (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hb1 : b < 1) : auw 3 a b where
  carrier := fun _ => afq.a4G (M := M)
  flow := G.j3I q a b ha hb hb1
def j3J (q : ℕ → M) (a b : ℝ) (ha : a < 0) (hb : 0 < b)
    (hb1 : b < 1) : axa 3 a b where
  aTF := ⟨ha, hb⟩
  sequence := G.qib q a b ha hb hb1
  dTu := fun _ => rfl
  dpo := by
    intro A _
    apply Filter.Eventually.of_forall
    intro k
    change IsCompact (closure ((G.aED.shrink.metric 0).ball
      (equivShrink M (q k)) A))
    exact (G.aED.shrink.metric 0).aLd
      ((G.aED.e8C 0).mpr
        (G.mmB 0 (by norm_num))) (equivShrink M (q k)) A
  evx := by
    intro A _ I _ _ _ hI
    obtain ⟨C, hC, hbound⟩ := G.mmD b hb1
    refine ⟨C, hC, Filter.Eventually.of_forall fun k => ?_⟩
    refine ⟨aNa.refl (G.j3I q a b ha hb hb1 k)
      (I ×ˢ (G.j3I q a b ha hb hb1 k).azx A),
      fun _ _ => rfl, hC, ?_⟩
    intro t ht x _
    change (G.aED.shrink.connection t).iQ x ≤ C
    rw [bY.cQ5]
    exact (le_abs_self _).trans (hbound t (hI ht).2.le _)
  cmZ := by
    intro A _
    obtain ⟨C, hC, hbound⟩ := G.mmD b hb1
    refine ⟨C, hC, Filter.Eventually.of_forall fun k => ?_⟩
    dsimp only
    intro t₀ _ t ht x _
    change (G.aED.shrink.connection t).iQ x ≤ C
    rw [bY.cQ5]
    exact (le_abs_self _).trans (hbound t ht.2.le _)
  cSE := by
    obtain ⟨B, hB, hbound⟩ := G.mmD 0 (by norm_num)
    let r : ℝ := (B + 1)⁻¹
    have hr : 0 < r := inv_pos.mpr (by linarith)
    have hrB : B ≤ r⁻¹ ^ 2 := by dsimp [r]; rw [inv_inv]; nlinarith
    have atI := ENNReal.toReal_pos (edN 3).ne'
      (f0K 3)
    refine ⟨r, S.kappa / (aO1 3).toReal, hr,
      div_pos S.aqS atI, Filter.Eventually.of_forall fun k => ?_⟩
    have hκ := G.aED.qic 0
      (G.qh9 0 (by norm_num))
    have cQ := hκ.2 (equivShrink M (q k)) r hr (by
      intro x _
      rw [bY.cQ5]
      exact (hbound 0 le_rfl _).trans hrB)
    have hvol := gK6
      (afq.a4G (M := M))
      (G.aED.shrink.metric 0)
      ((G.aED.shrink.metric 0).ball (equivShrink M (q k)) r)
      S.aqS hr cQ
    simpa only [anZ.c2e, anZ.azx, d5.bXB,
      qib, j3I, mmE,
      Poincare.Geometry.bY.ad8.asr,
      afq.a4G] using hvol
end PoincareMT.apL
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
private theorem zh8 {g h : RiemannianMetric n M}
    (D : aO g) (D' : aO h) (heq : g = h)
    (f : M → ℝ) (x : M) (v w : Qe (𝓡 n) x) :
    D.k8 f x v w = D'.k8 f x v w := by
  subst h
  unfold aO.k8 aO.axg
  rw [D.gmf D'
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) w)]
private theorem dUb {g h : RiemannianMetric n M}
    (D : aO g) (D' : aO h) (heq : g = h)
    (x : M) (v w : Qe (𝓡 n) x) :
    D.e4 x v w = D'.e4 x v w := by
  subst h
  simp only [aO.e4, D.bHY D']
private theorem qji {g h : RiemannianMetric n M}
    (D : aO g) (D' : aO h) (heq : g = h)
    (x : M) (v w a b : Qe (𝓡 n) x) :
    D.jW x v w a b = D'.jW x v w a b := by
  subst h
  exact D.bHY D' x v w a b
private theorem zh9 {g h : RiemannianMetric n M}
    (D : aO g) (D' : aO h) (heq : g = h) (x : M) :
    at3 D x = at3 D' x := by
  unfold at3
  have hker : bcv D x = bcv D' x := by
    apply Submodule.ext
    intro v
    simp only [a9b, dUb D D' heq]
  rw [hker]
end PoincareMT.bY.Splitting
namespace PoincareMT.apL
open bY.Splitting
variable {M : Type u} [Qb M] [T3Space M] [Qg M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [BorelSpace M] [SecondCountableTopology M]
  {S : akq 3 M} (G : apL S)
theorem qjg (x : M) (v w : Qe (𝓡 3) x) :
    (G.amX.connection 0).e4 x v w +
      (G.amX.connection 0).k8 S.potential x v w =
        (1 / 2 : ℝ) * (G.amX.metric 0).inner x v w := by
  rw [dUb _ S.connection G.eze,
    zh8 _ S.connection G.eze,
    G.eze]
  exact S.bMT x v w
theorem zhF
    (hC : kD.{u})
    (x : M) (v w : Qe (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0) :
    ∀ t < 0, ∀ y, at3 (G.flow.connection t) y = 1 := by
  have d7 := G.eze
  have hdim := G.amX.qi5 hC
    G.eXS.au2 (G.eXS.a6N 0 le_rfl)
    x v w (by simpa only [d7] using hv) (by simpa only [d7] using hw)
    (by simpa only [d7] using hvw) (by
      rw [qji _ S.connection d7]
      exact hzero)
  have hS (y : M) : at3 S.connection y = 1 := by
    rw [← zh9 _ S.connection d7]
    exact hdim y
  intro t ht y
  obtain ⟨E⟩ := G.ccu t ht
  rw [E.at3 (abs_pos.mpr ht.ne) S.connection (G.flow.connection t)]
  exact hS _
theorem gM3
    (hC : kD.{u})
    (x : M) (v w : TangentSpace (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0) :
    ∃ hc : IsCoveringMap (am7 (G.amX.connection 0)),
      (∀ y : M, Nat.card (am7
        (G.amX.connection 0) ⁻¹' {y}) = 2) ∧
      letI := azN (G.amX.connection 0) hc
      letI := aEW (G.amX.connection 0) hc
      letI := cuA (G.amX.connection 0) hc
      let g' := b6W (G.amX.connection 0) hc
      let r := bYc (G.amX.connection 0) S.potential
      mC g' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r ∧
        RiemannianMetric.aJ6 g'.abj r ∧
        RiemannianMetric.aIC g'.abj r ∧
        ∀ p, r (bGC (G.amX.connection 0) p) = -r p := by
  apply bY.Splitting.gM3 hC G.amX
    G.eXS.au2 (G.eXS.a6N 0 le_rfl)
    (G.eXS.complete 0 le_rfl) S.potential S.b2G
    G.qjg x v w
  · simpa only [G.eze] using hv
  · simpa only [G.eze] using hw
  · simpa only [G.eze] using hvw
  · rw [qji _ S.connection G.eze]
    exact hzero
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem xAT
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200)
    (B : abl) (lZ : acF epsilon 0 B)
    (g1 : RiemannianMetric 3 E) (D1 : aO g1)
    (D0 : aO (lN.ayN 0 zero_lt_one))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hx : lN.wP.symm (0, s) ∈ U) :
    (D1.aF (lN.wP.symm (0, s)) - 1) ^ 2 ≤
      (16 / 5 : ℝ) ^ 2 * ah1 0 B ⌊epsilon⁻¹⌋₊ (q, s) := by
  let g0 := lN.ayN 0 zero_lt_one
  let H : r6 3 E 2 := fun y v =>
    g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  let x := lN.wP.symm ((0, s) : n6)
  let X := g0.acp H x
  let Y := g0.acp (D0.j7 H) x
  let Z := g0.acp (D0.j7 (D0.j7 H)) x
  let J := ah1 0 B ⌊epsilon⁻¹⌋₊ (q, s)
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    change (2 : ℝ) ≤ epsilon⁻¹
    rw [← one_div, le_div_iff₀ hepsilon]
    linarith only [cQ]
  have zQ : X ^ 2 + Y ^ 2 + Z ^ 2 ≤ J :=
    pJv 0 zero_lt_one B g1 D0 q hU hcoeff s hx _ horder
  have hJ : 0 ≤ J := (by positivity : 0 ≤ X ^ 2 + Y ^ 2 + Z ^ 2).trans zQ
  have hsq : X ^ 2 + Y ^ 2 + Z ^ 2 ≤ (Real.sqrt J) ^ 2 := by
    rwa [Real.sq_sqrt hJ]
  have aj7 := pJw (Real.sqrt_nonneg J) hsq
  have hscalar := xAU hepsilon cQ (le_refl (0 : ℝ))
    B lZ g1 D1 D0 q hU hcoeff s hs hx
  have bFM : |D1.aF x - 1| ≤
      (3 / 4 : ℝ) * X + (1 / 10 : ℝ) * Y + (31 / 10 : ℝ) * Z := by
    have hY : 0 ≤ Y := Real.sqrt_nonneg _
    norm_num only [sub_zero, div_one] at hscalar
    linarith only [hscalar, hY]
  have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : (0 : ℝ) ≤ (16 / 5) * Real.sqrt J)).mpr
    (bFM.trans aj7)
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hJ] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem lWA
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {base Q a tau : ℝ}
    (hbase : base ∈ H.generalized.interval) (kB : 0 < tau) (ha : a < -tau)
    (U : TopologicalSpace.Opens (F.slice base).carrier) (p0 : U)
    (e : rJ F (F.slice base) base Q (Icc a 0) U)
    (agZ : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x) :
    ∃ htime : ∀ s ∈ Icc (-tau) 0, base + s / Q ∈ H.generalized.interval,
      ∃ d : abI H.generalized (F.slice base) base Q
          (Icc (-tau) 0) U,
        (∀ s hs x, x ∈ U → H.history.forward (base + s / Q) (htime s hs)
          (d.forward s hs x) = e.forward s ⟨ha.le.trans hs.1, hs.2⟩ x) ∧
        (∀ s hs x, x ∈ U → ∀ v w : TangentSpace (𝓡 3) x,
          d.abL s hs x v w =
            e.abL s ⟨ha.le.trans hs.1, hs.2⟩ x v w) ∧
        let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
        let j := bXS U p0
          (cu4 H U htime d) h0
        (∀ y : U, j y = y.val) ∧ Set.range (fun y : U => j y) = U := by
  have hsub : Icc (-tau) 0 ⊆ Icc a 0 :=
    fun _ hs => ⟨ha.le.trans hs.1, hs.2⟩
  let closed : rJ F (F.slice base) base Q (Icc (-tau) 0) U :=
    e.restrict hsub ordConnected_Icc (Subset.refl (U : Set (F.slice base).carrier))
  have htime (s : ℝ) (hs : s ∈ Icc (-tau) 0) :
      base + s / Q ∈ H.generalized.interval := by
    rw [H.aPg]
    apply W.aJd.out W.zero_mem (H.aPg ▸ hbase)
    exact ⟨F.ao7
      (e.afN (mem_image_of_mem _ (hsub hs))),
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 e.iO.le)⟩
  have l7 (s : ℝ) (hs : s ∈ Icc (-tau) 0) :
      closed.forward s hs '' (U : Set (F.slice base).carrier) ⊆
        aUP F (base + s / Q) := by
    apply e.dds (hsub hs)
    exact ⟨a, ⟨le_rfl, (ha.trans (neg_neg_of_pos kB)).le⟩, ha.trans_le hs.1⟩
  obtain ⟨d, hmaps, d7⟩ := H.cJP (F.slice base) base Q
    (Icc (-tau) 0) U U.isOpen htime closed l7
  refine ⟨htime, d, hmaps, d7, ?_⟩
  let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
  let j := bXS U p0
    (cu4 H U htime d) h0
  have yP := pGa H U htime d p0 h0
  have lB : base + 0 / Q = base := by simp only [zero_div, add_zero]
  have aro :
      (⟨base + 0 / Q, fun y : U =>
        H.history.forward (base + 0 / Q) (htime 0 h0) (d.forward 0 h0 y.val)⟩ :
          (t : ℝ) × (U → (F.slice t).carrier)) =
      ⟨base, (Subtype.val : U → (F.slice base).carrier)⟩ := by
    apply Sigma.ext lB
    apply Function.hfunext rfl
    intro y z hyz
    cases hyz
    exact (heq_of_eq (hmaps 0 h0 y.val y.property)).trans
      (agZ (hsub h0) y.val y.property)
  have oL :
      (⟨base, fun y : U => j y⟩ : (t : ℝ) × (U → (F.slice t).carrier)) =
        ⟨base, (Subtype.val : U → (F.slice base).carrier)⟩ :=
    yP.trans aro
  have hfun : (fun y : U => j y) = Subtype.val := eq_of_heq (Sigma.mk.inj oL).2
  have hj (y : U) : j y = y.val := congrFun hfun y
  change (∀ y : U, j y = y.val) ∧ Set.range (fun y : U => j y) = U
  refine ⟨hj, ?_⟩
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, rfl⟩
    change j z ∈ U
    rw [hj z]
    exact z.property
  · intro hy
    exact ⟨⟨y, hy⟩, hj ⟨y, hy⟩⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qc E₃ M]
  [Qd (𝓡 3) ∞ M] [Qf M] [BorelSpace M]
  [T2Space M] [T3Space M]
private theorem xvI {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    Real.sqrt (1 + epsilon) * (Real.sqrt 2 * Real.pi + epsilon⁻¹) ≤
      (21 / 20 : ℝ) * epsilon⁻¹ := by
  have hroot : Real.sqrt (1 + epsilon) ≤ 101 / 100 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 + epsilon)]
  have htwo : Real.sqrt 2 ≤ 3 / 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have aaW : Real.sqrt 2 * Real.pi ≤ 6 := by
    have h := mul_le_mul htwo Real.pi_lt_four.le Real.pi_pos.le
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    norm_num at h ⊢
    exact h
  have abK : Real.sqrt 2 * Real.pi * epsilon ≤ 3 / 100 := by
    have h := mul_le_mul_of_nonneg_right aaW hepsilon.le
    linarith
  have xg : Real.sqrt (1 + epsilon) * (Real.sqrt 2 * Real.pi * epsilon + 1) ≤
      21 / 20 := by
    have h := mul_le_mul hroot (show Real.sqrt 2 * Real.pi * epsilon + 1 ≤ 103 / 100
      by linarith) (by positivity) (by norm_num : (0 : ℝ) ≤ 101 / 100)
    nlinarith only [h]
  apply (mul_le_mul_iff_right₀ hepsilon).mp
  have hleft : epsilon * (Real.sqrt (1 + epsilon) * (Real.sqrt 2 * Real.pi + epsilon⁻¹)) =
      Real.sqrt (1 + epsilon) * (Real.sqrt 2 * Real.pi * epsilon + 1) := by
    field_simp
  have hright : epsilon * ((21 / 20 : ℝ) * epsilon⁻¹) = 21 / 20 := by field_simp
  rw [hleft, hright]
  exact xg
theorem xvJ {g : RiemannianMetric 3 M}
    (N : d9 g) (cQ : N.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal ((21 / 20 : ℝ) * N.epsilon⁻¹ * N.scale) := by
  have jg := N.iO
  have hepsilon := N.epsilon_pos
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU : N.cO z = x := by
    have h := congrArg Subtype.val (N.dD_right x hx)
    rwa [N.cO_eq] at h
  have agO : N.cO (z.1, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have aIm := N.dCf z.1 hzero hz
  simp only [sub_zero] at aIm
  rw [Prod.eta z, jU] at aIm
  have mJ : N.scale * Real.sqrt (1 + N.epsilon) * |z.2| ≤
      N.scale * Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹ :=
    mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz.1.le, hz.2.le⟩) (by positivity)
  calc
    g.edist N.center x ≤ g.edist N.center (N.cO (z.1, 0)) +
        g.edist (N.cO (z.1, 0)) x := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi) +
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹) :=
      add_le_add (N.pfH N.aay agO)
        (aIm.trans (ENNReal.ofReal_le_ofReal mJ))
    _ = ENNReal.ofReal
        ((Real.sqrt (1 + N.epsilon) * (Real.sqrt 2 * Real.pi + N.epsilon⁻¹)) * N.scale) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (xvI N.epsilon_pos cQ) N.iO.le)
theorem xvK {J : Set ℝ}
    (G : bY 3 M J) (T : ℝ)
    (N : d9 (G.metric T)) (cQ : N.epsilon ≤ 1 / 200)
    (o7 : N.carrier = univ)
    (lB : ∀ s ∈ Icc (-1 : ℝ) 0, T + s / (N.scale⁻¹ ^ 2) ∈ J)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => (N.scale⁻¹ ^ 2) * oP
        (G.metric (T + s / (N.scale⁻¹ ^ 2))) N.cO z v w))
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : M) :
    (G.metric (T + s / (N.scale⁻¹ ^ 2))).edist N.center x ≤
      ENNReal.ofReal ((5 / 2 : ℝ) * N.epsilon⁻¹ * N.scale) := by
  have hbound (y : M) (v : Qe (𝓡 3) y) :
      (G.metric (T + s / (N.scale⁻¹ ^ 2))).inner (id y)
        (mfderiv (𝓡 3) (𝓡 3) id y v) (mfderiv (𝓡 3) (𝓡 3) id y v) ≤
          (23 / 10 : ℝ) ^ 2 * (G.metric T).inner y v v := by
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
    exact xvL G T N cQ lB acg s hs y
      (o7.symm ▸ mem_univ y) v
  have hd := (G.metric T).bSm
    (G.metric (T + s / (N.scale⁻¹ ^ 2))) contMDiff_id
    (by norm_num : (0 : ℝ) < 23 / 10) hbound N.center x
  have hdiam := xvJ N cQ (o7.symm ▸ mem_univ x)
  calc
    _ ≤ ENNReal.ofReal (23 / 10 : ℝ) * (G.metric T).edist N.center x := hd
    _ ≤ ENNReal.ofReal (23 / 10 : ℝ) *
        ENNReal.ofReal ((21 / 20 : ℝ) * N.epsilon⁻¹ * N.scale) :=
      mul_le_mul_right hdiam _
    _ = ENNReal.ofReal ((483 / 200 : ℝ) * N.epsilon⁻¹ * N.scale) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (inv_pos.mpr N.epsilon_pos).le) N.iO.le)
theorem xvM (P : alX.{u})
    {F : kW.{u}} {T epsilon : ℝ}
    (N : bfY F T epsilon) (cQ : epsilon ≤ 1 / 200)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = N.b9.carrier)
    (E : rJ F (F.slice T) T 1
      (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x)
    (hagree : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
      (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
      ∀ x ∈ U,
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x))
    (s : ℝ) (hs : s ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) (x : U) :
    (F.metric (T + s / 1)).edist (E.forward s hs N.b9.center) (E.forward s hs x.val) ≤
      ENNReal.ofReal ((5 / 2 : ℝ) * epsilon⁻¹ * N.b9.scale) := by
  let Q := N.b9.scale⁻¹ ^ 2
  have hQ : 0 < Q := N.cylinder.iO
  have acR : -Q⁻¹ < (0 : ℝ) := neg_neg_of_pos (inv_pos.mpr hQ)
  have hzero : (0 : ℝ) ∈ Icc (-Q⁻¹) 0 := ⟨acR.le, le_rfl⟩
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  obtain ⟨G, yA⟩ := ivR P acR U
    ⟨N.b9.center, hcenter⟩ E
  have yP := gHF U E hzero agZ G
    (fun y v w => (yA 0 hzero y).1 v w)
  obtain ⟨N0, hepsilon, jg, _hconnection, c1c, o7, apV⟩ :=
    gHG N.b9 U hU (G.metric T) (G.connection T) yP
  have avE : ∀ v ∈ Ioc (-1 : ℝ) 0, v / Q ∈ Icc (-Q⁻¹) 0 := by
    intro v hv
    have hp := gHH N hv
    exact ⟨hp.1.le, hp.2⟩
  have acg := ivS N U hU E G
    (fun v hv y w w' => (yA v hv y).1 w w') avE hagree
    N0 hepsilon jg apV
  have lB (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0) :
      T + v / (N0.scale⁻¹ ^ 2) ∈ Icc (T + -Q⁻¹) (T + 0) := by
    rw [jg]
    have hlo := div_le_div_of_nonneg_right hv.1 hQ.le
    have hhi : v / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv.2 hQ.le
    simp only [neg_div, one_div] at hlo
    constructor <;> linarith only [hlo, hhi]
  have u7 : Q * s ∈ Icc (-1 : ℝ) 0 := by
    have hlo := mul_le_mul_of_nonneg_left hs.1 hQ.le
    have hcancel : Q * (-Q⁻¹) = -1 := by field_simp
    rw [hcancel] at hlo
    exact ⟨hlo, mul_nonpos_of_nonneg_of_nonpos hQ.le hs.2⟩
  have cui : T + Q * s / (N0.scale⁻¹ ^ 2) = T + s / 1 := by
    rw [jg, mul_div_cancel_left₀ _ hQ.ne', div_one]
  have aY0 : N0.epsilon ≤ 1 / 200 := by
    rw [hepsilon, N.aaX]
    exact cQ
  have hd := xvK G T N0 aY0 o7
    lB acg (Q * s) u7 x
  rw [cui, hepsilon, N.aaX, jg] at hd
  have yI : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun y : U => E.forward s hs y.val) := by
    intro y
    exact ((E.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val y)
  have hpull := (G.metric (T + s / 1)).bSm
    (F.metric (T + s / 1)) (yI.of_le (by simp)) (by norm_num : (0 : ℝ) < 1)
    (fun y v => by simpa only [one_pow, one_mul] using ((yA s hs y).1 v v).le)
    N0.center x
  simp only [ENNReal.ofReal_one, one_mul] at hpull
  rw [c1c] at hpull
  exact hpull.trans hd
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem jTN {c D a h R : ℝ}
    (hc : 0 < c) (hD : 0 < D) (ha : 0 < a) (hh : 0 < h)
    (hfloor : c / (2 * h ^ 2) ≤ R) (aR9 : R ≤ D * (a⁻¹ ^ 2)) :
    a ≤ (1 + 2 * D / c) * h := by
  have hbound := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
    (sq_pos_of_pos hh))).mp (hfloor.trans aR9)
  have mD : c * a ^ 2 ≤ 2 * D * h ^ 2 := by
    calc
      _ ≤ (D * (a⁻¹ ^ 2) * (2 * h ^ 2)) * a ^ 2 :=
        mul_le_mul_of_nonneg_right hbound (sq_nonneg a)
      _ = _ := by field_simp [ha.ne']
  have aek : a ^ 2 ≤ (2 * D / c) * h ^ 2 := by
    apply (mul_le_mul_iff_left₀ hc).mp
    calc
      a ^ 2 * c = c * a ^ 2 := mul_comm _ _
      _ ≤ 2 * D * h ^ 2 := mD
      _ = ((2 * D / c) * h ^ 2) * c := by field_simp
  have hratio : 0 < 2 * D / c := div_pos (mul_pos (by norm_num) hD) hc
  have xwT : 2 * D / c ≤ (1 + 2 * D / c) ^ 2 := by
    nlinarith [sq_nonneg (2 * D / c)]
  have hfinal : a ^ 2 ≤ ((1 + 2 * D / c) * h) ^ 2 := by
    rw [mul_pow]
    exact aek.trans (mul_le_mul_of_nonneg_right xwT (sq_nonneg h))
  nlinarith [mul_pos (show 0 < 1 + 2 * D / c by linarith) hh]
theorem xwJ (P : alX.{u})
    (g0 : k5) {epsilon c : ℝ} (hepsilon : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 200) (hc : 0 < c) :
    ∃ A : ℝ, g0.s9.radius + 5 < A ∧
      ∀ {F : kW.{u}}, F.n5 = g0 →
      ∀ {T : ℝ} (N : bfY F T epsilon),
      ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
        (U : Set (F.slice T).carrier) = N.b9.carrier →
      ∀ E : rJ F (F.slice T) T 1
          (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U,
        (∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) →
        (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
          (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
          ∀ x ∈ U,
            HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) →
        let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
        let ha : a ∈ Icc a 0 :=
          ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
        let t := T + a / 1
        ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
        ∀ (i : Fin (F.event t hT).w6) (contact : U),
          E.forward a ha contact.val ∈ ((F.event t hT).caps i).carrier →
          c / (2 * (F.parameters.h t) ^ 2) ≤
            (F.connection t).aF (E.forward a ha contact.val) →
          ∀ y : U, E.forward a ha y.val ∈
            (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) := by
  obtain ⟨D, hD, hscalar⟩ := pHA P
  let d := 4 * (2 * Real.pi + 2 * epsilon⁻¹)
  let L := 1 + 2 * D / c
  let aNg := g0.s9.radius + 5
  let A := aNg + 2 * d * L + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have aZD : 0 < aNg := by
    dsimp only [aNg]
    linarith [g0.s9.radius_pos]
  have hA : aNg < A := by
    dsimp only [A]
    nlinarith [mul_pos hd hL]
  refine ⟨A, hA, ?_⟩
  intro F aPF T N U hU E agZ hagree
  dsimp only
  intro hT hn i contact kS hfloor y
  let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
  have ha : a ∈ Icc a 0 :=
    ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
  let t := T + a / 1
  let h := F.parameters.h t
  have hh : 0 < h :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have fcW : 0 < N.b9.scale := N.b9.iO
  have hR := hscalar N cQ U hU E agZ hagree a ha contact
  have hratio : N.b9.scale ≤ L * h :=
    jTN hc hD N.b9.iO hh hfloor
      ((le_abs_self _).trans hR)
  have cnE := pH2 P N cQ U hU E agZ hagree
    a ha contact
  have hdy := pH2 P N cQ U hU E agZ hagree a ha y
  let g := F.metric t
  let center := E.forward a ha N.b9.center
  let z := E.forward a ha contact.val
  let w := E.forward a ha y.val
  let tip := ((F.event t hT).caps i).tip
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : (F.slice t).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsymm : g.edist z center = g.edist center z := Manifold.riemannianEDist_comm
  have xwU : g.edist z w ≤ ENNReal.ofReal (2 * d * N.b9.scale) := by
    calc
      _ ≤ g.edist z center + g.edist center w := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (d * N.b9.scale) + ENNReal.ofReal (d * N.b9.scale) := by
        rw [hsymm]
        exact add_le_add cnE hdy
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_pos hd N.b9.iO).le
          (mul_pos hd N.b9.iO).le]
        congr 1
        ring
  have o9 : g.edist tip z ≤ ENNReal.ofReal (aNg * h) := by
    have ho := ((F.event t hT).caps i).bTI kS
    change (F.metric t).edist ((F.event t hT).caps i).tip z ≤
      ENNReal.ofReal (F.parameters.h t * (F.n5.s9.radius + 5))
      at ho
    have iv5 : F.n5.s9.radius + 5 = aNg :=
      congrArg (fun g0 : k5 => g0.s9.radius + 5) aPF
    rw [iv5] at ho
    simpa only [g, tip, h, mul_comm] using ho
  have hsum : 0 ≤ aNg * h + 2 * d * N.b9.scale := by positivity
  have hstrict : aNg * h + 2 * d * N.b9.scale < A * h := by
    have abK := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * d)
    dsimp only [A]
    nlinarith only [abK, hh]
  change g.edist tip w < ENNReal.ofReal (A * h)
  calc
    _ ≤ g.edist tip z + g.edist z w := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (aNg * h) + ENNReal.ofReal (2 * d * N.b9.scale) :=
      add_le_add o9 xwU
    _ = ENNReal.ofReal (aNg * h + 2 * d * N.b9.scale) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (hsum.trans_lt hstrict)).mpr hstrict
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.je
theorem xl0
    (P : alX.{u}) {F : kW.{u}} {T c l H : ℝ}
    (N : bfY F T F.parameters.epsilon)
    (hl : l < T - (N.b9.scale⁻¹ ^ 2)⁻¹) (hH : T < H)
    (cho : Ico l H ⊆ F.vO)
    (hTc : T < c) (hJ : Icc T c ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc T c))
    (times : ℕ → Icc T c) (points : ℕ → (F.slice T).carrier)
    (avE : Tendsto (fun n => (times n).val) atTop (𝓝 T))
    (aAW : Tendsto points atTop (𝓝 N.b9.center))
    (hbad : ∀ n, ¬ ajR F (times n).val
      ((F.am3 T c hTc hJ hfree).identify (times n) (points n))
      F.parameters.epsilon F.parameters.C) :
    ∃ E : rJ F (F.slice T) T 1
        (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) N.b9.carrier,
      (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
        (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
        ∀ x ∈ N.b9.carrier,
          HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) ∧
      (∀ hs x, x ∈ N.b9.carrier → HEq (E.forward 0 hs x) x) ∧
      ∃ hT : T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1)).carrier],
          ∃ i : Fin (F.event (T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1) hT).w6,
            (E.forward (-(N.b9.scale⁻¹ ^ 2)⁻¹)
                ⟨le_rfl, (neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le)⟩ ''
                N.b9.carrier ∩
              ((F.event (T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1) hT).caps i).carrier).Nonempty := by
  rcases xwv N hl hH cho with adr | hcap
  · obtain ⟨d, b, hd, hb, _hld, _hbH, E, hagree, agZ⟩ := adr
    let U : TopologicalSpace.Opens (F.slice T).carrier := ⟨N.b9.carrier, N.b9.rO⟩
    exact (xvq P N U rfl hd hb E agZ hagree
      hTc hJ hfree times points avE aAW hbad).elim
  · exact hcap
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
open M36 rH M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable {M : Type u} [Qb M]
  [Qc E M] [Qd (𝓡 3) ∞ M]
theorem jTH {g0 : RiemannianMetric 3 M}
    (N : d9 g0) (cQ : N.epsilon ≤ 1 / 200)
    (g : RiemannianMetric 3 M) (D : aO g)
    {Q u : ℝ} (hQ : 0 < Q) (hu : u ≤ 0)
    (lZ : acF N.epsilon u
      (fun z v w => Q * oP g N.cO z v w))
    (x : M) (hx : x ∈ N.carrier) :
    |D.aF x / Q - 1 / (1 - u)| ≤ (16 / 5 : ℝ) * N.epsilon := by
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  let p := lN.wP.symm ((0, z.2) : n6)
  let f := aku N z.1 0
  let U := aL0 N 0
  have hU : IsOpen U := bjo N 0
  have hp : p ∈ U := by
    change (lN.wP p).2 + 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply, add_zero] using hz
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U := fun y hy =>
    (a9g N z.1 0 hy).contMDiffWithinAt
  have hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    fun y hy => chv N z.1 0 hy
  obtain ⟨gE, DE, W, hW, hpW, hWU, d7⟩ :=
    RiemannianMetric.aIZ hU hp (g.c7 f)
      (fun y hy => (g.aii
        (a9g N z.1 0 hy)).contDiffWithinAt)
      (fun y _ v w => g.symm (f y) _ _)
      (fun y hy v hv => by
        apply g.pos (f y)
        intro h
        apply hv
        exact (hinv y hy).injective (h.trans (map_zero _).symm))
  let gQ := aEY gE Q hQ
  let DQ := byK gE DE Q hQ
  let D0 := DQ.dkL (lN.ayN u (by linarith))
  have hcoeff (y : E) (hy : y ∈ W) (i j : Fin 3) :
      gQ.inner y (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh
        (fun z v w => Q * oP g N.cO z v w)
        (chartAt E2 z.1) (lN.wP y) i j := by
    have baO : gQ.jd y = amj
        (fun z v w => Q * oP g N.cO z v w) z.1 0 y := by
      calc
        gQ.jd y = Q • gE.jd y := rfl
        _ = Q • g.c7 f y := congrArg (fun B => Q • B) (d7 y hy)
        _ = (aEY g Q hQ).c7 f y := rfl
        _ = _ := fXv N g hQ z.1 0 (hWU hy)
    have h := congrArg (fun B => B (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) baO
    rw [amj, bMn] at h
    simp only [RiemannianMetric.jd, aqK,
      show ((0 : E2), (0 : ℝ)) = 0 from rfl, add_zero] at h
    convert! h using 1
  have hscalar : DE.aF p = D.aF (f p) :=
    DE.av9 D hW (hf.mono hWU)
      (fun y hy v w => congrArg (fun B => B v w) (d7 y hy)) hpW
  have jg : DQ.aF p = DE.aF p / Q := by
    have h := M13.bgV gE gQ (Diffeomorph.refl (𝓡 3) E ∞)
      Q hQ (c2z hQ) DE DQ p
    simpa only [Diffeomorph.coe_refl, id_eq] using h
  have hfp : f p = x := by
    have hc : aw9 z.1 0 p = z := by
      change ((chartAt E2 z.1).symm (lN.wP p).1,
        (lN.wP p).2 + 0) = z
      dsimp only [p]
      rw [ContinuousLinearEquiv.apply_symm_apply, add_zero]
      apply Prod.ext
      · rw [← aVm z.1]
        exact (chartAt E2 z.1).left_inv (mem_chart_source E2 z.1)
      · rfl
    change N.cO (aw9 z.1 0 p) = x
    rw [hc]
    exact bk7 N hx
  have h := PoincareMT.je.lXC N.epsilon_pos cQ hu
    _ lZ gQ DQ D0 z.1 hW hcoeff z.2 hz hpW
  change |DQ.aF p - 1 / (1 - u)| ≤ _ at h
  rwa [jg, hscalar, hfp] at h
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M04 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
theorem xQy
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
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
        ‖(D.aF (f x), aje g D (f x),
            D.laplacian D.aF (f x) + 2 * D.z6 (f x)) -
          ((G.limit.flow.connection 0).aF x,
            aje (G.limit.flow.metric 0) (G.limit.flow.connection 0) x,
            (G.limit.flow.connection 0).laplacian
                (G.limit.flow.connection 0).aF x +
              2 * (G.limit.flow.connection 0).z6 x)‖ ≤ eta := by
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
  have aVy := xP5 D
    (G.limit.flow.connection 0) h c.symm hK hKc hsource (fun m _ => nQ m) jh
  let W := c.source ∩ c ⁻¹' K
  have hW : W ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds q)
    ((continuousAt_extChartAt q).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hqK))
  refine ⟨W, hW, ?_⟩
  filter_upwards [aVy] with k hk
  dsimp only
  intro x hx
  have hpoint : h k (c x) = f k x := congrArg (f k) (c.toPartialEquiv.left_inv hx.1)
  have he := hk (c x) hx.2
  rw [hpoint] at he
  change ‖((D k).aF (f k x), aje (g k) (D k) (f k x),
      (D k).laplacian (D k).aF (f k x) + 2 * (D k).z6 (f k x)) -
    ((G.limit.flow.connection 0).aF (c.toPartialEquiv.symm (c x)),
      aje (G.limit.flow.metric 0) (G.limit.flow.connection 0)
        (c.toPartialEquiv.symm (c x)),
      (G.limit.flow.connection 0).laplacian (G.limit.flow.connection 0).aF
          (c.toPartialEquiv.symm (c x)) +
        2 * (G.limit.flow.connection 0).z6 (c.toPartialEquiv.symm (c x)))‖ ≤ eta at he
  rw [c.toPartialEquiv.left_inv hx.1] at he
  exact he
end PoincareMT.je
end
