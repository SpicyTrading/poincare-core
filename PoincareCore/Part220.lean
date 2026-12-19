/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.Real.Pointwise
import Mathlib.Topology.Path
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import PoincareCore.Part215
import PoincareCore.Part216
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => OpenPartialHomeomorph
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => TangentSpace
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => ContDiff
local notation:max "Qp" => Continuous
local notation:max "Qq" => PartialDiffeomorph
local notation:max "Qr" => TendstoUniformlyOn
local notation:max "Qs" => ContDiffAt
local notation:max "Qt" => ContDiffOn
local notation:max "Qu" => IntervalIntegrable
local notation:max "Qv" => IsCompact
local notation:max "Qw" => HasCompactSupport
local notation:max "Qx" => Monotone
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
noncomputable section
open Set Filter Topology MeasureTheory Function
open PoincareMT Poincare.GromovHausdorff Poincare.apI
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
private theorem nMS
    {m k : ℕ} {δ H : ℝ} (A : a2u m k δ H)
    (q : A.carrier) (hq : (A.metric.edist A.a0i q).toReal ≤ 3/2)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1/4) :
    ∀ y, A.metric.edist q y ≤ ENNReal.ofReal R → y ∈ A.metric.ball A.a0i 2 := by
  let : MetricSpace A.carrier := A.metric.toMetricSpace
  intro y hy
  have hyR := ENNReal.toReal_le_of_le_ofReal hR0 hy
  rw [← A.metric.toMetricSpace_ball,Metric.mem_ball,dist_comm]
  change dist A.a0i q ≤ 3/2 at hq
  change dist q y ≤ R at hyR
  have htri := dist_triangle A.a0i q y
  linarith
private theorem ssd
    {m k : ℕ} {δ H : ℝ} (A : a2u m k δ H) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) A.aoa A.domain A.regular A.value
    letI := akU (m := m) A.aoa A.domain A.regular A.value
    let gL := A.metric.aoz A.aoa A.domain A.regular A.value
    IntegrableOn A.error
      (abe A.joint A.domain A.value ⁻¹' A.metric.ball A.a0i 2) gL.e6 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) A.aoa A.domain A.regular A.value
  let := akU (m := m) A.aoa A.domain A.regular A.value
  apply (A.gkJ.continuousOn.integrableOn_compact
    (A.metric.e8D A.complete A.aoa.continuous
      A.domain A.value A.a0i 2 A.buffer)).mono_set
  intro x hx
  exact (show A.metric.edist A.a0i (abe A.joint A.domain A.value x) <
    ENNReal.ofReal 2 from hx).le
private theorem sse
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    (h : aVe X Y) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) :
    aVe (fun j => X (φ j)) Y := by
  intro r hr
  obtain ⟨δ,hδ,hpos,⟨⟨C,hC⟩,hdist⟩⟩ := h r hr
  exact ⟨fun j => δ (φ j),hδ.comp hφ,fun j => hpos (φ j),
    ⟨C,fun j => hC (φ j)⟩,hdist.comp hφ⟩
set_option maxHeartbeats 2500000 in
theorem PoincareMT.ssf
    {m k : ℕ} (hm : 1 ≤ m) {δ H v r₀ C aMd c aJv : ℝ}
    (hv : 0 ≤ v) (fCC : v < aMd) (aec : aMd < c)
    (aeB : c < aJv) (cx1 : aJv < 1)
    (hr₀ : 0 < r₀) (hC : 0 < C)
    (jez : ∀ (A : a2u (m+2) k δ H)
        (p : afj A.joint A.domain A.value),
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+2)+k))) =
          (m+2)+k) := ⟨finrank_euclideanSpace_fin⟩
      letI := ajb (m := m+2) A.aoa A.domain A.regular A.value
      letI := akU (m := m+2) A.aoa A.domain A.regular A.value
      let incl := abe A.joint A.domain A.value
      let gL := A.metric.aoz A.aoa A.domain A.regular A.value
      letI := A.metric.toMetricSpace
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (∀ y, A.metric.edist (incl p) y ≤ ENNReal.ofReal (4*r) → y ∈ A.domain) →
        (∀ y : A.carrier, r/2 < dist (incl p) y → dist (incl p) y < 3*r →
          aNs v (incl p) y) →
        (∫ x in {x | (A.metric.edist (incl p) (incl x)).toReal ∈
            Icc (113*r/96) (19*r/16)}, max 0 (gL.abj.aF x)
              ∂gL.e6) ≤
          C*(r^m + ∫ x in {x | (A.metric.edist (incl p) (incl x)).toReal ∈
            Icc (r/2) (3*r)}, A.error x ∂gL.e6))
    (A : ℕ → a2u (m+2) k δ H)
    (T : aQW.{0})
    (K : TopologicalSpace.NonemptyCompacts T.aoy.carrier)
    (hlim : d2C A T K)
    (hdiv : Tendsto (fun j => (A j).cj9) atTop atTop) :
    let Y := T.aoy
    ∃ y : K, dist Y.base y.val ≤ 5/4 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (ref q : ∀ j, afj (A (φ j)).joint (A (φ j)).domain (A (φ j)).value)
        (b ρ : ℝ) (a : ℕ → ℝ),
      0 < b ∧ 0 < ρ ∧
      (∀ z : Y.carrier, 0 < dist y.val z → dist y.val z ≤ b →
        aNs aJv y.val z) ∧
      Tendsto (fun j => ((A (φ j)).metric.edist (A (φ j)).a0i
        (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (ref j))).toReal)
        atTop (𝓝 (dist Y.base y.val)) ∧
      aVe
        (fun j => (A (φ j)).metric.toBasedMetricSpace
          (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (ref j)))
        (Y.bsk y.val) ∧
      Tendsto (fun j => ((A (φ j)).metric.edist
        (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (ref j))
        (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (q j))).toReal)
        atTop (𝓝 0) ∧
      (∀ j, letI := (A (φ j)).metric.toMetricSpace
        ∀ z ∈ (A (φ j)).cN1,
          dist (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (ref j)) z ≤ ρ →
          aoR c b
            (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (q j)) ≤
              2*aoR c b z) ∧
      (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ j, letI := (A (φ j)).metric.toMetricSpace
        a j = aoR c b
          (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (q j))) ∧
      Tendsto (fun j => (A (φ j)).metric.emF
        (A (φ j)).aoa (A (φ j)).domain (A (φ j)).regular (A (φ j)).value
        (A (φ j)).error
        (abe (A (φ j)).joint (A (φ j)).domain (A (φ j)).value (q j))
        (4*a j) (8*a j)) atTop atTop := by
  classical
  let Y := T.aoy
  let g := fun j => (A j).metric
  let D := fun j => (A j).connection
  let incl := fun j => abe (A j).joint (A j).domain (A j).value
  let E := fun j => (A j).cN1
  let (j : ℕ) : MetricSpace (A j).carrier := (A j).metric.toMetricSpace
  let : ProperSpace Y.carrier := hlim.1
  let : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  let cap := min r₀ (1/64)
  have hcap : 0 < cap := lt_min hr₀ (by norm_num)
  have c7a : cap ≤ r₀ := min_le_left _ _
  have aeWu : cap ≤ 1/64 := min_le_right _ _
  obtain ⟨s,t,ε,bZz,ced,hεpos,hε,hs,ht,Q,hQ,hK,yI,wL,
    B,P,S,b,ρ,hB,dw0,hBmax,hPK,hSK,hS,bHC,hb,bBN,hρ,hρb,awx,
    ref,q,href,hmark,hpair,jeA,c7b,aKC,ajO⟩ :=
    ssg A T K hlim (hv.trans fCC.le)
      aec aeB cx1 hcap
  let P' : Finset K := P.subtype (· ∈ K)
  let S' : Finset K := S.subtype (· ∈ K)
  let si (i : S') : S := ⟨i.val.val,Finset.mem_subtype.mp i.property⟩
  let qs := fun j (i : S') => q j (si i)
  have ssi : (univ : Set K) \ (S' : Set K) ⊆
      ⋃ y ∈ P', Metric.ball y (B y.val/4) \ {y} := by
    intro x hx
    have hxS : x.val ∉ S := by
      intro h
      exact hx.2 (Finset.mem_subtype.mpr h)
    obtain ⟨y,hy,hxy,hne⟩ := mem_iUnion₂.mp (bHC ⟨x.property,hxS⟩)
    let y' : K := ⟨y,hPK hy⟩
    refine mem_iUnion₂.mpr ⟨y',Finset.mem_subtype.mpr hy,hxy,?_⟩
    intro heq
    exact hne (congrArg Subtype.val (mem_singleton_iff.mp heq))
  have aE3 : ∀ {ι : Type} [Finite ι] (y : ι → K) (r : ι → ℝ),
      (univ : Set K) ⊆ ⋃ i, Metric.ball (y i) (r i) →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        E j ⊆ ⋃ i, Metric.ball (incl j (ref j (y i))) (r i+η) := by
    intro ι _ y r hcover η hη
    exact ssj
      A K hs ht hε Q hK yI ref href hmark y r hcover hη
  have nMT (i : S') : Tendsto
      (fun j => dist (incl j (ref j i.val)) (incl j (qs j i))) atTop (𝓝 0) :=
    (ajO (si i)).2.2.1
  obtain ⟨O,hO,nMU,a1g⟩ :=
    ssk E
      (fun j y => incl j (ref j y)) hpair isCompact_univ aE3 P' S'
      (fun y => B y.val)
      (fun y _ => ⟨(hB y.val).1,by have hh := (hB y.val).2; linarith⟩)
      ssi (fun j i => incl j (qs j i)) nMT
      (fun _ => b/12) (fun _ => div_pos hb (by norm_num))
  let o := fun j (a : O) => ref j a.val.1
  let rad := fun a : O => a.val.2
  have fCE (a : O) : 0 < rad a := (hO a.val a.property).2.1
  have kGC (a : O) : rad a ≤ cap := by
    have hr := (hO a.val a.property).2.2.2
    have hBB := (hB a.val.1.val).2
    have hp := fCE a
    dsimp [rad] at hp ⊢
    linarith
  let dw8 : Finset K := S'.filter (fun y => dist Y.base y.val ≤ 5/4)
  let gi (i : dw8) : S' := ⟨i.val,(Finset.mem_filter.mp i.property).1⟩
  let qc := fun j (i : dw8) => qs j (gi i)
  let a := fun j (i : dw8) => aoR c b (incl j (qc j i))
  have ha (j : ℕ) (i : dw8) : 0 ≤ a j i := djB _ _ _
  have hab (j : ℕ) (i : dw8) : a j i ≤ b := kGD hb.le _
  have ssl (i : S') :
      Tendsto (fun j => dist (A j).a0i (incl j (qs j i)))
        atTop (𝓝 (dist Y.base i.val.val)) := by
    apply (jeA i.val).1.congr_dist
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => dist_dist_dist_le_right (A j).a0i
        (incl j (ref j i.val)) (incl j (qs j i))) (nMT i)
  have acH : ∀ᶠ j in atTop, ∀ i : S', ¬ dist Y.base i.val.val ≤ 5/4 →
      9/8 < dist (A j).a0i (incl j (qs j i)) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : dist Y.base i.val.val ≤ 5/4
    · exact Filter.Eventually.of_forall fun j h => (h hi).elim
    · filter_upwards [(ssl i).eventually_const_lt (show 9/8 < dist Y.base i.val.val by linarith)]
        with j hj
      exact fun _ => hj
  have hcover : ∀ᶠ j in atTop,
      incl j ⁻¹' (A j).metric.ball (A j).a0i 1 ⊆
        (⋃ i : O, {x | ((A j).metric.edist (incl j (o j i)) (incl j x)).toReal ∈
          Icc (113*rad i/96) (19*rad i/16)}) ∪
        ⋃ i : dw8, incl j ⁻¹' (A j).metric.ball (incl j (qc j i)) (b/12) := by
    filter_upwards [a1g,acH] with j hj hfj
    intro x hx
    have hx1 : dist (A j).a0i (incl j x) < 1 := by
      change incl j x ∈ (A j).metric.ball (A j).a0i 1 at hx
      rw [← (A j).metric.toMetricSpace_ball] at hx
      exact Metric.mem_ball'.mp hx
    have hxE : incl j x ∈ E j := ⟨x,by change dist (A j).a0i (incl j x) ≤ (3/2:ℝ); linarith only [hx1],rfl⟩
    rcases hj hxE with hord | aqb
    · obtain ⟨z,hz,hlo,hhi⟩ := mem_iUnion₂.mp hord
      apply Or.inl
      refine mem_iUnion.mpr ⟨⟨z,hz⟩,?_,?_⟩
      · change 113*z.2/96 ≤ dist (incl j (ref j z.1)) (incl j x)
        convert hlo using 1
        ring
      · change dist (incl j (ref j z.1)) (incl j x) ≤ 19*z.2/16
        convert hhi using 1
        ring
    · obtain ⟨i,hi⟩ := mem_iUnion.mp aqb
      have adX : dist Y.base i.val.val ≤ 5/4 := by
        by_contra hn
        have dL3 := hfj i hn
        have hxi : dist (incl j x) (incl j (qs j i)) < b/12 := Metric.mem_ball.mp hi
        have htri := dist_triangle (A j).a0i (incl j x) (incl j (qs j i))
        linarith
      let i' : dw8 := ⟨i.val,Finset.mem_filter.mpr ⟨i.property,adX⟩⟩
      apply Or.inr
      refine mem_iUnion.mpr ⟨i',?_⟩
      change incl j x ∈ (A j).metric.ball (incl j (qc j i')) (b/12)
      rw [← (A j).metric.toMetricSpace_ball]
      exact hi
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+2)+k))) = (m+2)+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let (j : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin (m+2)))
      (afj (A j).joint (A j).domain (A j).value) :=
    ajb (m := m+2) (A j).aoa (A j).domain (A j).regular (A j).value
  let (j : ℕ) : IsManifold (𝓡 (m+2)) ∞
      (afj (A j).joint (A j).domain (A j).value) :=
    akU (m := m+2) (A j).aoa (A j).domain (A j).regular (A j).value
  let gL := fun j => (A j).metric.aoz
    (A j).aoa (A j).domain (A j).regular (A j).value
  let DL := fun j => (gL j).abj
  let W := fun j => incl j ⁻¹' (A j).metric.ball (A j).a0i 2
  have hdomain (j : ℕ) (z : (A j).carrier)
      (hz : ((A j).metric.edist (A j).a0i z).toReal ≤ 3/2)
      {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1/4) :
      ∀ y, (A j).metric.edist z y ≤ ENNReal.ofReal R → y ∈ (A j).domain := by
    intro y hy
    exact (A j).buffer y (show (A j).metric.edist (A j).a0i y ≤
      ENNReal.ofReal 2 from (nMS (A j) z hz hR0 hR y hy).le)
  have gkK (j : ℕ) (z : (A j).carrier)
      (hz : ((A j).metric.edist (A j).a0i z).toReal ≤ 3/2)
      {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1/4)
      (x : afj (A j).joint (A j).domain (A j).value)
      (hx : ((A j).metric.edist z (incl j x)).toReal ≤ R) : x ∈ W j := by
    apply nMS (A j) z hz hR0 hR (incl j x)
    rw [← ENNReal.ofReal_toReal ((A j).metric.edist_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hx
  have ssm : ∀ᶠ j in atTop, ∀ i : O, ∀ y : (A j).carrier,
      rad i/2 < dist (incl j (o j i)) y → dist (incl j (o j i)) y < 3*rad i →
      aNs v (incl j (o j i)) y := by
    apply eventually_all.mpr
    intro i
    let : ProperSpace (Y.bsk i.val.1.val).carrier := show ProperSpace Y.carrier from inferInstance
    have hh := RiemannianMetric.kGE
      g D (fun j => (A j).complete) (K := 1) (by norm_num)
      (fun j => (A j).a6h) (fun j => incl j (o j i))
      (jeA i.val.1).2 (half_pos (fCE i)) fCC
      (R := 3*rad i) (fun y hy hyR => dw0 i.val.1.val y
        ((half_pos (fCE i)).trans_le hy)
        (hyR.trans_lt (hO i.val i.property).2.2.2))
    filter_upwards [hh] with j hj
    exact fun y hy hyR => hj y hy.le hyR.le
  have ssn (j : ℕ) (i : dw8) (r : ℝ) (hr : 0 < r)
      (har : 2*a j i ≤ r) (hrb : r ≤ b/6) :
      ∀ y : (A j).carrier, r/2 < dist (incl j (qc j i)) y →
        dist (incl j (qc j i)) y < 3*r →
        aNs v (incl j (qc j i)) y := by
    intro y hy hyR
    have hh := kGF (c := c) (b := b)
      (p := incl j (qc j i)) (by dsimp only [a] at har; linarith)
      (by linarith)
    exact hh.mono (fCC.trans aec).le
  have hest : ∀ᶠ j in atTop,
      (∀ i : O,
        (∫ x in {x | ((A j).metric.edist (incl j (o j i)) (incl j x)).toReal ∈
          Icc (113*rad i/96) (19*rad i/16)}, max 0 ((DL j).aF x)
          ∂(gL j).e6) ≤
          C*(rad i)^m+C*∫ x in {x | ((A j).metric.edist (incl j (o j i)) (incl j x)).toReal ∈
            Icc (rad i/2) (3*rad i)}, (A j).error x ∂(gL j).e6) ∧
      (∀ (i : dw8) r, 0 < r → 2*a j i ≤ r → r ≤ b/6 →
        (∫ x in {x | ((A j).metric.edist (incl j (qc j i)) (incl j x)).toReal ∈
          Icc (113*r/96) (19*r/16)}, max 0 ((DL j).aF x)
          ∂(gL j).e6) ≤
          C*(r^m+∫ x in {x | ((A j).metric.edist (incl j (qc j i)) (incl j x)).toReal ∈
            Icc (r/2) (3*r)}, (A j).error x ∂(gL j).e6)) := by
    filter_upwards [ssm] with j hj
    constructor
    · intro i
      have hp := fCE i
      have hc := kGC i
      have hh := jez (A j) (o j i) (rad i) hp (hc.trans c7a)
        (hdomain j _ (href j i.val.1) (by positivity) (by linarith))
        (hj i)
      simpa only [mul_add] using hh
    · intro i r hr har hrb
      have hh := jez (A j) (qc j i) r hr (by linarith)
        (hdomain j _ (c7b j (si (gi i))) (by positivity) (by linarith))
        (ssn j i r hr har hrb)
      exact hh
  have sso (j : ℕ) : MeasurableSet (W j) := by
    change MeasurableSet (incl j ⁻¹' (A j).metric.ball (A j).a0i 2)
    rw [← (A j).metric.toMetricSpace_ball]
    exact (Metric.isOpen_ball.preimage
      (b8O (A j).joint (A j).domain (A j).value).continuous).measurableSet
  have gkL (j : ℕ) (i : O) :
      ∀ y, (g j).edist (incl j (o j i)) y ≤ ENNReal.ofReal (3*rad i) →
        y ∈ (A j).domain := by
    have hp := fCE i
    have hh := kGC i
    exact hdomain j _ (href j i.val.1) (by positivity) (by linarith)
  have fCF (j : ℕ) (i : dw8) :
      ∀ y, (g j).edist (incl j (qc j i)) y ≤ ENNReal.ofReal (3*(b/6)) →
        y ∈ (A j).domain :=
    hdomain j _ (c7b j (si (gi i))) (by positivity) (by linarith)
  have kGG (j : ℕ) (i : dw8) :
      ∀ y, (g j).edist (incl j (qc j i)) y ≤ ENNReal.ofReal (8*a j i) →
        y ∈ (A j).domain := by
    have h0 := ha j i
    have h1 := hab j i
    exact hdomain j _ (c7b j (si (gi i))) (by positivity) (by linarith)
  have gkM (j : ℕ) (i : O) :
      {x | ((g j).edist (incl j (o j i)) (incl j x)).toReal ∈
        Icc (rad i/2) (3*rad i)} ⊆ W j := by
    intro x hx
    have hp := fCE i
    have hh := kGC i
    exact gkK j _ (href j i.val.1) (by positivity) (by linarith) x hx.2
  have gkN (j : ℕ) (i : dw8) :
      {x | ((g j).edist (incl j (qc j i)) (incl j x)).toReal ≤ 3*(b/6)} ⊆ W j :=
    fun x hx => gkK j _ (c7b j (si (gi i))) (by positivity) (by linarith) x hx
  have jeB (j : ℕ) (i : dw8) :
      incl j ⁻¹' (g j).ball (incl j (qc j i)) (8*a j i) ⊆ W j := by
    intro x hx
    have h0 := ha j i
    have h1 := hab j i
    apply gkK j _ (c7b j (si (gi i))) (show 0 ≤ 8*a j i by positivity)
      (show 8*a j i ≤ 1/4 by linarith) x
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (show (g j).edist (incl j (qc j i)) (incl j x) < ENNReal.ofReal (8*a j i) from hx).le
  obtain ⟨i,φ,hφ,hapos,jeC,_⟩ :=
    RiemannianMetric.ssp
      g (fun j => (A j).complete) (fun j => (A j).joint)
      (fun j => (A j).aoa) (fun j => (A j).domain)
      (fun j => (A j).regular) (fun j => (A j).value) (by omega) hm
      DL (fun j => (A j).point) o rad (fun i => C*(rad i)^m) (fun _ => C)
      qc a (fun _ => b/6) (fun _ => b/12) (fun _ => C) W (fun j => (A j).error)
      (fun j => (A j).gkO) sso
      (fun j => ssd (A j))
      (fun j => (A j).gkP) ha
      (fun _ => by positivity) (fun _ => by positivity) (fun _ => by linarith)
      (fun _ => hC.le) (fun _ => hC.le) (fun i => (fCE i).le)
      (fun j y hy => (A j).buffer y (hy.trans (ENNReal.ofReal_le_ofReal (by norm_num))))
      gkL fCF kGG gkM gkN jeB
      (hcover.and hest) hdiv
  refine ⟨i.val,(Finset.mem_filter.mp i.property).2,φ,hφ,
    (fun j => ref (φ j) i.val),(fun j => qc (φ j) i),b,ρ,
    (fun j => a (φ j) i),hb,hρ,?_,?_,?_,?_,?_,hapos,?_,?_,?_⟩
  · intro z hz hzb
    exact awx (si (gi i)) z hz (by linarith)
  · exact (jeA i.val).1.comp hφ.tendsto_atTop
  · exact sse (jeA i.val).2 φ hφ.tendsto_atTop
  · exact (ajO (si (gi i))).2.2.1.comp hφ.tendsto_atTop
  · intro j
    exact (aKC (φ j) (si (gi i))).2.2
  · exact (ajO (si (gi i))).2.1.comp hφ.tendsto_atTop
  · exact fun _ => rfl
  · exact jeC
end
end
section
noncomputable section
open Set Filter MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
namespace Poincare.apI
theorem st6
    {X : Type*} [MetricSpace X] {p : X} {c c' b r r₀ : ℝ}
    (hcc' : c' ≤ c) (hinner : 2 * aoR c b p ≤ r)
    (hr : r ≤ r₀) (o9 : 3 * r₀ ≤ b) :
    ∀ y : X, r / 2 < dist p y → dist p y < 3 * r →
      aNs c' p y := by
  intro y cN2 cN3
  apply aNs.mono
    (kGF
      (by linarith : aoR c b p < dist p y)
      (by linarith : dist p y ≤ b)) hcc'
end Poincare.apI
namespace PoincareMT.RiemannianMetric
open Poincare.apI
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
universe u
namespace PoincareMT.RiemannianMetric
private theorem g62 {r τ ε t z : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hε : ε ≤ r / 65536)
    (ht : t ∈ Icc (7 * r / 12) (9 * r / 10))
    (hz : z ∈ Icc (2 * τ * t - (τ * r / 1024) / 4)
      (2 * τ * t + (τ * r / 1024) / 4)) :
    z ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) ∧
      ∀ d : ℝ, |z - τ * d| ≤ τ * ε → 9 * r / 8 < d ∧ d < 15 * r / 8 := by
  have hτr : 0 < τ * r := mul_pos hτ hr
  have hlo := mul_le_mul_of_nonneg_left ht.1 hτ.le
  have hhi := mul_le_mul_of_nonneg_left ht.2 hτ.le
  have he := mul_le_mul_of_nonneg_left hε hτ.le
  refine ⟨⟨by nlinarith only [hz.1, hlo, hτr], by nlinarith only [hz.2, hhi, hτr]⟩, ?_⟩
  intro d hd
  obtain ⟨cOb, emN⟩ := abs_le.mp hd
  constructor
  · apply (mul_lt_mul_iff_right₀ hτ).mp
    nlinarith only [hz.1, hlo, emN, he, hτr]
  · apply (mul_lt_mul_iff_right₀ hτ).mp
    nlinarith only [hz.2, hhi, cOb, he, hτr]
private theorem kHz
    {E : Type*} [Qe E] [InnerProductSpace ℝ E]
    (u v : E) {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 256)
    (hul : 1 - δ ^ 2 ≤ ‖u‖) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1 + δ ^ 2) (hsum : ‖u + v‖ ≤ 64 * δ) :
    (1 / 2 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧
    (1 / 2 : ℝ) ≤ ‖(1 / (1 + δ ^ 2)) • v‖ ∧
    ‖(1 / (1 + δ ^ 2)) • v‖ ≤ 1 ∧
    inner ℝ u ((1 / (1 + δ ^ 2)) • v) ≤ -1 + 128 * δ := by
  let κ := 1 / (1 + δ ^ 2)
  have hden : 0 < 1 + δ ^ 2 := by positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hn : ‖κ • v‖ = κ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  have hv1 : ‖κ • v‖ ≤ 1 := by
    rw [hn]
    calc
      _ ≤ κ * (1 + δ ^ 2) := mul_le_mul_of_nonneg_left hv hκ.le
      _ = 1 := by dsimp [κ]; field_simp
  have kHA : inner ℝ u (u + v) ≤ 64 * δ := by
    calc
      _ ≤ ‖u‖ * ‖u + v‖ := real_inner_le_norm _ _
      _ ≤ 1 * (64 * δ) := mul_le_mul hu hsum (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hu0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have g63 : (1 - δ ^ 2) ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ hu0 hul 2
  have huv : inner ℝ u v ≤ -1 + 64 * δ + 2 * δ ^ 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq] at kHA
    nlinarith [sq_nonneg (δ ^ 2)]
  have hnum : -1 + 64 * δ + 2 * δ ^ 2 ≤
      (-1 + 128 * δ) * (1 + δ ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg δ) hδ.le]
  have hpair : inner ℝ u (κ • v) ≤ -1 + 128 * δ := by
    rw [inner_smul_right]
    change κ * inner ℝ u v ≤ _
    calc
      _ ≤ κ * (-1 + 64 * δ + 2 * δ ^ 2) := mul_le_mul_of_nonneg_left huv hκ.le
      _ ≤ κ * ((-1 + 128 * δ) * (1 + δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnum hκ.le
      _ = -1 + 128 * δ := by dsimp [κ]; field_simp
  have nW : (1 / 2 : ℝ) ≤ ‖κ • v‖ := by
    have hneg : -inner ℝ u (κ • v) ≤ ‖κ • v‖ := by
      calc
        _ ≤ |inner ℝ u (κ • v)| := neg_le_abs _
        _ ≤ ‖u‖ * ‖κ • v‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖κ • v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ = _ := one_mul _
    linarith
  exact ⟨by nlinarith, hu, nW, hv1, hpair⟩
private theorem jff
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (c : ℝ) (f : M → ℝ) (x : M) :
    D.gradient (fun y => c * f y) x = c • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  rw [D.aha, bsq]
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
private theorem sxV
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      -1 ≤ D.oH x v w)
    (p : M) {r σ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hσ : 0 < σ) (kHJ : σ ≤ 1 / 256)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    let τ := 1 / (1 + σ ^ 2 / 8)
    let ε₀ := σ ^ 4 * r / 1048576
    let s := τ * r / 1024
    let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
    IsProperMap (I.restrictPreimage u) →
    (∀ x : M, u x ∈ I →
      r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r) →
    (∀ x : M, r < (g.edist p x).toReal → (g.edist p x).toReal < 2 * r →
      |u x - τ * (g.edist p x).toReal| ≤ τ * ε₀ ∧
      1 - σ ^ 2 ≤ g.cV x (D.gradient u x) ∧
      g.cV x (D.gradient u x) ≤ 1 ∧
      ∀ w : TangentSpace (𝓡 n) x, D.k8 u x w w ≤ (5 / r) * g.inner x w w) →
    letI := g.toMetricSpace
    ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
      IsCompact (u ⁻¹' Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)) ∧
      ∃ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v ∧
        let V := u ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
        (∀ x : M, u x = 2 * τ * t → Metric.closedBall x (s / 16) ⊆ V) ∧
        ∀ x ∈ V,
          r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r ∧
          (1 / 2 : ℝ) ≤ g.cV x (D.gradient u x) ∧
          g.cV x (D.gradient u x) ≤ 1 ∧
          (1 / 2 : ℝ) ≤ g.cV x (D.gradient v x) ∧
          g.cV x (D.gradient v x) ≤ 1 ∧
          g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + 128 * σ ∧
          ∀ w : TangentSpace (𝓡 n) x,
            D.k8 u x w w ≤ (3 / s) * g.inner x w w ∧
            D.k8 v x w w ≤ (3 / s) * g.inner x w w := by
  dsimp only
  let := g.toMetricSpace
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  let τ := 1 / (1 + σ ^ 2 / 8)
  let ε₀ := σ ^ 4 * r / 1048576
  let s := τ * r / 1024
  let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
  intro kZ sW lP t ht
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg σ]
  have hσ4 : σ ^ 4 ≤ 1 := by
    have h := pow_le_pow_left₀ hσ.le (show σ ≤ 1 by linarith) 4
    norm_num at h
    exact h
  have hε : ε₀ ≤ r / 65536 := by
    have h := mul_le_mul_of_nonneg_right hσ4 hr.le
    dsimp [ε₀]
    linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hτ1 hr.le
    dsimp [s]
    nlinarith
  have h4s : 4 * s ≤ r / 256 := by
    have h := mul_le_mul_of_nonneg_right hτ1 hr.le
    dsimp [s]
    nlinarith
  have hHs : (5 / r) * s ≤ 1 := by
    have he : (5 / r) * s = 5 * τ / 1024 := by dsimp [s]; field_simp
    rw [he]
    linarith
  let T := u ⁻¹' Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)
  have glg : Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4) ⊆ I := by
    intro z hz
    exact (g62 hr hτ hε ht hz).1
  have hT : IsCompact T :=
    Poincare.bRN.dxc kZ glg
  have kHB (x : M) (hx : x ∈ T) :
      9 * r / 8 < dist p x ∧ dist p x < 15 * r / 8 := by
    have hxc := sW x (glg hx)
    exact (g62 hr hτ hε ht hx).2
      ((g.edist p x).toReal) (lP x hxc.1 hxc.2).1
  have adr (x : M) (hx : x ∈ T) (y : M) (hy : y ∈ Metric.closedBall x (4 * s)) :
      1 - σ ^ 2 ≤ g.cV y (D.gradient u y) ∧
      g.cV y (D.gradient u y) ≤ 1 ∧
      ∀ w : TangentSpace (𝓡 n) y,
        D.k8 u y w w ≤ (5 / r) * g.inner y w w := by
    have hxy : dist x y ≤ 4 * s := by
      simpa only [Metric.mem_closedBall, dist_comm] using hy
    have hxc := kHB x hx
    have hlo : r < (g.edist p y).toReal := by
      change r < dist p y
      have htri := dist_triangle p y x
      rw [dist_comm y x] at htri
      linarith
    have hhi : (g.edist p y).toReal < 2 * r := by
      change dist p y < 2 * r
      have htri := dist_triangle p x y
      linarith
    exact (lP y hlo hhi).2
  have o8 (x : M) (hx : x ∈ T) :
      s ≤ (2 * τ * t + 3 * s / 2) - u x ∧
        (2 * τ * t + 3 * s / 2) - u x ≤ 2 * s := by
    change u x ∈ Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4) at hx
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨v, hv, hpair⟩ := g.nOv D hc hsec hu hT
    hs hs1 hσ (by linarith : σ ≤ 1 / 16) (by positivity : 0 ≤ 5 / r) hHs o8 adr
  let ν := 1 / (1 + σ ^ 2)
  let h := fun x => ν * v x
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hν1 : ν ≤ 1 := by
    dsimp [ν]
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg σ]
  have hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h := contMDiff_const.mul hv
  have hH3 : 5 / r ≤ 3 / s := (le_div_iff₀ hs).mpr (by linarith)
  refine ⟨hT, h, hh, ?_, ?_⟩
  · intro x hux y hy
    have hxT : x ∈ T := by
      change u x ∈ Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)
      rw [hux]
      constructor <;> linarith
    have hxy : (g.edist x y).toReal ≤ s / 16 := by
      change dist x y ≤ s / 16
      simpa only [Metric.mem_closedBall, dist_comm] using hy
    have hvalue := g.e8V hc hu x y
      (L := 1) (by
        intro z hz
        exact (adr x hxT z (by
          apply Metric.mem_closedBall.mpr
          have hz' : dist z x ≤ (g.edist x y).toReal := hz
          linarith)).2.1)
    simp only [NNReal.coe_one, one_mul] at hvalue
    have habs := hvalue.trans hxy
    rw [hux] at habs
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    change 2 * τ * t - s / 4 < u y ∧ u y < 2 * τ * t + s / 4
    constructor <;> linarith
  · intro x hx
    have hxT : x ∈ T := ⟨hx.1.le, hx.2.le⟩
    have ckf := adr x hxT x (Metric.mem_closedBall.mpr (by simp; positivity))
    have hp := hpair x hxT
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have oR : D.gradient h x = ν • D.gradient v x := jff D ν v x
    have hb := kHz
      (D.gradient u x) (D.gradient v x) hσ kHJ ckf.1 ckf.2.1 hp.2.1 hp.2.2.2
    have aj8 := sW x (glg hxT)
    refine ⟨aj8.1, aj8.2, ?_⟩
    change (1 / 2 : ℝ) ≤ ‖D.gradient u x‖ ∧ ‖D.gradient u x‖ ≤ 1 ∧
      (1 / 2 : ℝ) ≤ ‖D.gradient h x‖ ∧ ‖D.gradient h x‖ ≤ 1 ∧
      inner ℝ (D.gradient u x) (D.gradient h x) ≤ -1 + 128 * σ ∧ _
    rw [oR]
    refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, ?_⟩
    intro w
    have hw : 0 ≤ g.inner x w w := by
      change 0 ≤ inner ℝ w w
      exact real_inner_self_nonneg
    refine ⟨(ckf.2.2 w).trans (mul_le_mul_of_nonneg_right hH3 hw), ?_⟩
    change D.k8 (fun y => ν * v y) x w w ≤ _
    rw [D.ceg]
    calc
      _ ≤ ν * ((3 / s) * g.inner x w w) :=
        mul_le_mul_of_nonneg_left (hp.2.2.1 w) hν.le
      _ ≤ 1 * ((3 / s) * g.inner x w w) :=
        mul_le_mul_of_nonneg_right hν1 (mul_nonneg (by positivity) hw)
      _ = _ := one_mul _
theorem swp
    {n k : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      -1 ≤ D.oH x v w)
    (p : M) (f h : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    {b4p C q : ℝ} (e8W : 0 ≤ b4p) (hC : 0 ≤ C) (hq : 0 < q)
    (hpair : ∀ i x, x ∈ U →
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1 ∧
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * b4p)
    (agQ : ∀ i x, x ∈ U → ∀ v : TangentSpace (𝓡 n) x,
      D.k8 (f i) x v v ≤ C * g.inner x v v ∧
      D.k8 (h i) x v v ≤ C * g.inner x v v)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    {r Δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hΔ : 0 < Δ) (cqQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1)))
    (hball : ∀ x, g.edist p x ≤ ENNReal.ofReal (4 * r) → x ∈ U) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε ^ 2 / 2048
    (4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + σ ^ 2 / 8 ≤ ε / 2) →
    (∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ ε) →
    (∀ y : M, r / 2 < (g.edist p y).toReal →
      (g.edist p y).toReal < 3 * r → ∀ a : ℝ, 0 < a →
        ∃ z : M, (g.edist y z).toReal < a ∧
          (1 - σ ^ 2 / 8) * (g.edist y z).toReal <
            (g.edist p z).toReal - (g.edist p y).toReal) →
    letI := g.toMetricSpace
    let τ := 1 / (1 + σ ^ 2 / 8)
    let ε₀ := σ ^ 4 * r / 1048576
    let s := τ * r / 1024
    let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
    ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      IsProperMap (I.restrictPreimage u) ∧
      (∀ x : M, u x ∈ I → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      (∀ x : M, u x ∈ I →
        r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r) ∧
      (∀ x : M, r < (g.edist p x).toReal → (g.edist p x).toReal < 2 * r →
        |u x - τ * (g.edist p x).toReal| ≤ τ * ε₀ ∧
        1 - σ ^ 2 ≤ g.cV x (D.gradient u x) ∧
        g.cV x (D.gradient u x) ≤ 1 ∧
        (∀ v : TangentSpace (𝓡 n) x,
          D.k8 u x v v ≤ (5 / r) * g.inner x v v) ∧
        ((∀ i, |f i x - f i p| ≤ q) → ∀ i,
          |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε / 2 ∧
          |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε / 2)) ∧
      ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
        IsCompact (u ⁻¹' Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)) ∧
        ∃ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v ∧
          let V := u ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
          let S := {x : M | x ∈ V ∧ ∀ i, |f i x - f i p| < q}
          let H := max C (3 / s)
          let a := Δ / 4
          let β := a / ((k : ℝ) + 1)
          let F := fun x => (1 - a) * u x + β * ∑ i, h i x
          let G := fun x => (1 - a) * v x + β * ∑ i, h i x
          let f' := Fin.cons F f
          let h' := Fin.cons G h
          IsOpen S ∧
          (∀ x : M, u x = 2 * τ * t → (∀ i, f i x = f i p) →
            Metric.closedBall x (min (s / 16) (q / 2)) ⊆ S) ∧
          (∀ x : M, u x = 2 * τ * t → Metric.closedBall x (s / 16) ⊆ V) ∧
          (∀ x ∈ V,
            r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r ∧
            (1 / 2 : ℝ) ≤ g.cV x (D.gradient u x) ∧
            g.cV x (D.gradient u x) ≤ 1 ∧
            (1 / 2 : ℝ) ≤ g.cV x (D.gradient v x) ∧
            g.cV x (D.gradient v x) ≤ 1 ∧
            g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + ε ^ 2 / 8 ∧
            ∀ w : TangentSpace (𝓡 n) x,
              D.k8 u x w w ≤ (3 / s) * g.inner x w w ∧
              D.k8 v x w w ≤ (3 / s) * g.inner x w w) ∧
          (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f' i)) ∧
          (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h' i)) ∧
          (∀ x ∈ S,
            (∀ i,
              (1 - 2 * Δ ≤ g.cV x (D.gradient (f' i) x) ∧
                g.cV x (D.gradient (f' i) x) ≤ 1) ∧
              (1 - 2 * Δ ≤ g.cV x (D.gradient (h' i) x) ∧
                g.cV x (D.gradient (h' i) x) ≤ 1) ∧
              g.inner x (D.gradient (f' i) x) (D.gradient (h' i) x) ≤ -1 + 2 * Δ) ∧
            (∀ i j, i ≠ j →
              |g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x)| ≤ Δ ∧
              |g.inner x (D.gradient (h' i) x) (D.gradient (f' j) x)| ≤ Δ ∧
              |g.inner x (D.gradient (h' i) x) (D.gradient (h' j) x)| ≤ Δ ∧
              g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x) ≤ 0) ∧
            (∀ i : Fin k,
              g.inner x (D.gradient (f' 0) x) (D.gradient (f' i.succ) x) < 0) ∧
            ∀ w : TangentSpace (𝓡 n) x, ∀ i,
              D.k8 (f' i) x w w ≤ H * g.inner x w w ∧
              D.k8 (h' i) x w w ≤ H * g.inner x w w) ∧
          ∀ x ∈ S, Function.Surjective
            (mfderiv (𝓡 n) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun y i => f' i y) x) := by
  dsimp only
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε ^ 2 / 2048
  intro aed cF5 aLC
  let := g.toMetricSpace
  let τ := 1 / (1 + σ ^ 2 / 8)
  let ε₀ := σ ^ 4 * r / 1048576
  let s := τ * r / 1024
  let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have g60 : Δ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 16 * ((k : ℝ) + 1))).mp cqQ
    nlinarith [mul_nonneg hk hΔ.le]
  have hεΔ : ε ≤ Δ := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((k : ℝ) + 1))).mpr
    nlinarith [mul_nonneg hk hΔ.le]
  have hε1 : ε ≤ 1 := by linarith
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have kHJ : σ ≤ 1 / 256 := by
    have he2 : ε ^ 2 ≤ 1 := by nlinarith
    dsimp [σ]
    linarith
  have hσ2 : σ ^ 2 ≤ 1 / 4 := by nlinarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg σ]
  have hs : 0 < s := by dsimp [s]; positivity
  have aeWO : b4p ≤ ε := by
    have hsq := Real.sq_sqrt e8W
    have aeWP := Real.sqrt_nonneg b4p
    have hCr := mul_nonneg hC hr.le
    have ckg : 0 ≤ 3 * q / r := by positivity
    have hroot : Real.sqrt b4p ≤ ε / 8 := by
      nlinarith [sq_nonneg σ]
    nlinarith [sq_nonneg (ε - Real.sqrt b4p)]
  obtain ⟨u, hu, kZ, hreg, sW, sxW⟩ :=
    g.swN
      D hc hsec p f h hU hf hh e8W hC hq.le hpair agQ
      hr hr1 (sq_pos_of_pos hσ) hσ2 hball aLC
  have cyd : (σ ^ 2) ^ 2 * r / 1048576 = ε₀ := by dsimp [ε₀]; ring
  have lP (x : M) (hx : r < (g.edist p x).toReal)
      (hx' : (g.edist p x).toReal < 2 * r) :
      |u x - τ * (g.edist p x).toReal| ≤ τ * ε₀ ∧
      1 - σ ^ 2 ≤ g.cV x (D.gradient u x) ∧
      g.cV x (D.gradient u x) ≤ 1 ∧
      (∀ w : TangentSpace (𝓡 n) x,
        D.k8 u x w w ≤ (5 / r) * g.inner x w w) ∧
      ((∀ i, |f i x - f i p| ≤ q) → ∀ i,
        |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε / 2 ∧
        |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε / 2) := by
    have hb := sxW x hx hx'
    rw [cyd] at hb
    refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, ?_⟩
    intro oW i
    have mD := hb.2.2.2.2 oW i
    have cF7 : 0 ≤ 4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + σ ^ 2 / 8 := by positivity
    have hB : τ * (4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + σ ^ 2 / 8) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right hτ1 cF7).trans (by simpa only [one_mul] using aed)
    exact ⟨mD.1.trans hB, mD.2.trans hB⟩
  refine ⟨u, hu, kZ, hreg, sW, lP, ?_⟩
  intro t ht
  obtain ⟨hcompact, v, hv, adr, hb₀⟩ :=
    sxV g D hc hsec p hr hr1 hσ kHJ hu
      kZ sW
      (fun x hx hx' => ⟨(lP x hx hx').1, (lP x hx hx').2.1,
        (lP x hx hx').2.2.1, (lP x hx hx').2.2.2.1⟩) t ht
  let V := u ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
  let S := {x : M | x ∈ V ∧ ∀ i, |f i x - f i p| < q}
  let H := max C (3 / s)
  have hb (x : M) (hx : x ∈ V) :
      r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r ∧
      (1 / 2 : ℝ) ≤ g.cV x (D.gradient u x) ∧
      g.cV x (D.gradient u x) ≤ 1 ∧
      (1 / 2 : ℝ) ≤ g.cV x (D.gradient v x) ∧
      g.cV x (D.gradient v x) ≤ 1 ∧
      g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + ε ^ 2 / 8 ∧
      ∀ w : TangentSpace (𝓡 n) x,
        D.k8 u x w w ≤ (3 / s) * g.inner x w w ∧
        D.k8 v x w w ≤ (3 / s) * g.inner x w w := by
    obtain ⟨hlo, hhi, hul, huu, hvl, hvu, hop, jfk⟩ := hb₀ x hx
    refine ⟨hlo, hhi, hul, huu, hvl, hvu, ?_, jfk⟩
    dsimp [σ] at hop
    linarith [sq_nonneg ε]
  have hxU (x : M) (hx : x ∈ S) : x ∈ U := by
    apply hball
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top p x)]
    apply ENNReal.ofReal_le_ofReal
    have hhi := (hb x hx.1).2.1
    linarith
  have hH : 0 ≤ H := hC.trans (le_max_left _ _)
  have hunit : ∀ x ∈ S,
      g.cV x (D.gradient u x) ≤ 1 ∧
      g.cV x (D.gradient v x) ≤ 1 ∧
      ∀ i, g.cV x (D.gradient (f i) x) ≤ 1 ∧
        g.cV x (D.gradient (h i) x) ≤ 1 := by
    intro x hx
    obtain ⟨_, _, _, huu, _, hvu, _, _⟩ := hb x hx.1
    exact ⟨huu, hvu, fun i => ⟨(hpair i x (hxU x hx)).1,
      (hpair i x (hxU x hx)).2.1⟩⟩
  have cqT : ∀ x ∈ S, ∀ w : TangentSpace (𝓡 n) x,
      D.k8 u x w w ≤ H * g.inner x w w ∧
      D.k8 v x w w ≤ H * g.inner x w w ∧
      ∀ i, D.k8 (f i) x w w ≤ H * g.inner x w w ∧
        D.k8 (h i) x w w ≤ H * g.inner x w w := by
    intro x hx w
    have hw : 0 ≤ g.inner x w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (g.pos x w hw).le
    obtain ⟨_, _, _, _, _, _, _, jfk⟩ := hb x hx.1
    exact ⟨(jfk w).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw),
      (jfk w).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw),
      fun i => ⟨(agQ i x (hxU x hx) w).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw),
        (agQ i x (hxU x hx) w).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)⟩⟩
  have d2t := D.swG f h u v hf hh hu hv
    hΔ cqQ hH hunit (fun x hx => aJw x (hxU x hx)) cqT
    (fun x hx => ⟨(hb x hx.1).2.2.2.2.2.2.1, fun i =>
      (hpair i x (hxU x hx)).2.2.trans (by linarith)⟩)
    (fun x hx i j hij => ⟨(cF5 x (hxU x hx) i j hij).1,
      (cF5 x (hxU x hx) i j hij).2.1⟩)
    (fun x hx i j hij => (cF5 x (hxU x hx) i j hij).2.2)
    (fun x hx => (lP x (hb x hx.1).1 (hb x hx.1).2.1).2.2.2.2 (fun i => (hx.2 i).le))
  have nN6 : IsOpen S := by
    have ho : IsOpen {x : M | ∀ i, |f i x - f i p| < q} := by
      simpa only [ofPred_forall, Pi.sub_apply] using isOpen_iInter_of_finite (fun i =>
        isOpen_lt (((hf i).continuous.sub continuous_const).abs) continuous_const)
    exact (hu.continuous.isOpen_preimage _ isOpen_Ioo).inter ho
  have b8V : q ≤ r := by
    have hqr : 3 * q / r ≤ ε / 2 := by
      have hCr := mul_nonneg hC hr.le
      nlinarith [Real.sqrt_nonneg b4p, sq_nonneg σ]
    have hm := (div_le_iff₀ hr).mp hqr
    nlinarith [mul_le_mul_of_nonneg_right hε1 hr.le]
  have d2M (x : M) (hux : u x = 2 * τ * t)
      (oW : ∀ i, f i x = f i p) :
      Metric.closedBall x (min (s / 16) (q / 2)) ⊆ S := by
    have hxV : x ∈ V := by
      change 2 * τ * t - s / 4 < u x ∧ u x < 2 * τ * t + s / 4
      rw [hux]
      constructor <;> linarith
    have aj8 := hb x hxV
    have o8 := g.nOa hc f hf p x
      (q := q / 2) (R := 4 * r) (by positivity) oW
      (by linarith [aj8.2.1])
      (fun i z hz => (hpair i z (hball z hz)).1)
    intro y hy
    have hxy : dist x y ≤ min (s / 16) (q / 2) := by
      simpa only [Metric.mem_closedBall, dist_comm] using hy
    refine ⟨adr x hux (by
      apply Metric.mem_closedBall.mpr
      simpa only [dist_comm] using hxy.trans (min_le_left _ _)), ?_⟩
    have he : g.edist x y ≤ ENNReal.ofReal (q / 2) := by
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top x y)]
      exact ENNReal.ofReal_le_ofReal (hxy.trans (min_le_right _ _))
    intro i
    exact (o8 y he i).trans_lt (by linarith)
  exact ⟨hcompact, v, hv, nN6, d2M, adr, hb, d2t⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.RiemannianMetric
private theorem sus (m : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    akE (m + 2) 1 (2 * r) ≤
      (axf (m + 2) * 2 ^ (m + 2) *
        Real.exp (2 * ((m + 1 : ℕ) : ℝ))) * r ^ m := by
  have h := jeP (n := m + 2) (κ := 1)
    zero_le_one (by positivity : 0 ≤ 2 * r)
  rw [c7h (by omega : 1 ≤ m + 2)] at h
  simp only [show m + 2 - 1 = m + 1 by omega, Real.sqrt_one, one_mul] at h
  calc
    _ ≤ axf (m + 2) * (2 * r) ^ (m + 2) *
        Real.exp (((m + 1 : ℕ) : ℝ) * (2 * r)) := h
    _ ≤ axf (m + 2) * (2 * r) ^ (m + 2) *
        Real.exp (2 * ((m + 1 : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]))
      exact mul_nonneg (cF1 _) (pow_nonneg (by positivity) _)
    _ = (axf (m + 2) * 2 ^ (m + 2) *
        Real.exp (2 * ((m + 1 : ℕ) : ℝ))) * r ^ (m + 2) := by
      rw [mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr1 (by omega : m ≤ m + 2))
      positivity [bzK (m + 2)]
theorem st8
    {m : ℕ} (hm : 1 ≤ m) {M : Type u} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
    [IsManifold (𝓡 (m + 2)) ∞ M]
    (g : RiemannianMetric (m + 2) M) (D : aO g) (hc : mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 (m + 2)) x,
      -1 ≤ D.oH x v w)
    (p : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (kZ : IsProperMap ((Ioo (9 * r / 16) (15 * r / 16)).restrictPreimage f))
    (hreg : ∀ x, f x ∈ Ioo (9 * r / 16) (15 * r / 16) →
      mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (oM : ∀ x, f x ∈ Ioo (9 * r / 16) (15 * r / 16) →
      (1 / 4 : ℝ) ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1)
    (agQ : ∀ x, f x ∈ Ioo (9 * r / 16) (15 * r / 16) →
      ∀ v : TangentSpace (𝓡 (m + 2)) x,
        D.k8 f x v v ≤ (5 / r) * g.inner x v v)
    (nNH : f ⁻¹' Icc (55 * r / 96) (9 * r / 10) ⊆ g.ball p (2 * r))
    (ads : {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)} ⊆
      f ⁻¹' Icc (7 * r / 12) (3 * r / 5)) :
    let U := g.ahS hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI (t : ℝ) := ahu hf U (g.atu hf) (m + 1) t
    letI (t : ℝ) := alx hf U (g.atu hf) (m + 1) t
    let DL := fun t => (RiemannianMetric.arI
      hf U (g.atu hf) t g).abj
    ∀ C : ℝ, 0 ≤ C →
      (∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
        (∫ z, max 0 ((DL t).aF z)
          ∂g.awL hf U (g.atu hf) t) ≤
        C * (r ^ (m - 1) + ∫ z,
          D.bVD f (fun _ => 1) (d2A m / t)
            (aai f U t z)
          ∂g.awL hf U (g.atu hf) t)) →
      (∫ x in {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)},
        max 0 (D.aF x) ∂g.e6) ≤
        g6F m C * r ^ m := by
  let a := 7 * r / 12
  let b := 3 * r / 5
  let α := d2A m
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hα : 0 < α := jeM m
  have heq : 3 * b / 2 = 9 * r / 10 := by dsimp [b]; ring
  have abC : Icc a (3 * b / 2) ⊆ Ioo (9 * r / 16) (15 * r / 16) := by
    intro t ht
    dsimp [a, b] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hball : f ⁻¹' Icc a (3 * b / 2) ⊆ g.ball p (2 * r) := by
    intro x hx
    apply nNH
    rw [← heq]
    exact ⟨by dsimp [a] at hx; linarith [hx.1], hx.2⟩
  obtain ⟨aeW, dL6, djF⟩ :=
    D.nNw
      hc hsec hf p hr hr1 kZ oM agQ nNH
  rw [← heq] at aeW dL6 djF
  dsimp only
  intro C hC hind
  let Q := α * C + ((m + 2 : ℕ) : ℝ) ^ 2
  let P := α * C * (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) +
    ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3)
  let V := axf (m + 2) *
    2 ^ (m + 2) * Real.exp (2 * ((m + 1 : ℕ) : ℝ))
  have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hα.le hC) (sq_nonneg _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have aYz := D.nNI
    hf isOpen_Ioo kZ hreg ha hab (by omega : 2 ≤ m + 1) hα hC
    (κ := r ^ (m - 1)) (pow_nonneg hr.le _) abC
    (K := fun _ => 1) continuousOn_const (fun _ _ => zero_le_one)
    (fun x _ v w => hsec x v w) aeW dL6 djF (by simpa only [heq] using hind)
  change (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
    2 * Q * (∫ _ in f ⁻¹' Icc a (3 * b / 2), (1 : ℝ) ∂g.e6) +
      3 * α * C * r ^ (m - 1) * b + 2 * P * (3 * b / 2) ^ m + 4 * α * b ^ m at aYz
  have hcompact := Poincare.bRN.dxc kZ abC
  have cN8 := ((continuous_const (y := (0 : ℝ))).max
    D.ayr).continuousOn.integrableOn_compact hcompact
      (μ := g.e6)
  have hbpos : 0 < b := ha.trans hab
  have hbb : b ≤ 3 * b / 2 := by linarith only [hbpos]
  have hinner : f ⁻¹' Icc a b ⊆ f ⁻¹' Icc a (3 * b / 2) :=
    preimage_mono (fun _ hx => ⟨hx.1, hx.2.trans hbb⟩)
  have sut :
      (∫ x in {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)},
        max 0 (D.aF x) ∂g.e6) ≤
      ∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6 :=
    setIntegral_mono_set (cN8.mono_set hinner)
      (Eventually.of_forall (fun _ => le_max_left _ _)) (Eventually.of_forall ads)
  have z9 := measureReal_mono hball (g.cF4 hc p (2 * r)).ne
  have suu := g.gkG
    p (by omega : 1 ≤ m + 2) hc D hsec (by positivity : 0 < 2 * r)
  have al5 : (∫ _ in f ⁻¹' Icc a (3 * b / 2), (1 : ℝ) ∂g.e6) ≤
      V * r ^ m := by
    have oq := z9.trans suu |>.trans (sus m hr hr1)
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using oq
  have hbr : b ≤ r := by dsimp only [b]; linarith only [hr]
  have suv : 3 * b / 2 ≤ r := by dsimp only [b]; linarith only [hr]
  have hκb : r ^ (m - 1) * b ≤ r ^ m := by
    calc
      r ^ (m - 1) * b ≤ r ^ (m - 1) * r :=
        mul_le_mul_of_nonneg_left hbr (pow_nonneg hr.le _)
      _ = r ^ m := by rw [← pow_succ]; congr 1; omega
  have sux := mul_le_mul_of_nonneg_left hκb
    (show 0 ≤ 3 * α * C by positivity)
  have suy := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ 3 * b / 2 by positivity) suv m)
    (show 0 ≤ 2 * P by positivity)
  have suz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbpos.le hbr m)
    (show 0 ≤ 4 * α by positivity)
  have suA := mul_le_mul_of_nonneg_left al5 (show 0 ≤ 2 * Q by positivity)
  apply sut.trans (aYz.trans ?_)
  change _ ≤ (2 * Q * V + 3 * α * C + 2 * P + 4 * α) * r ^ m
  nlinarith only [sux, suy, suz, suA]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ov7 :
    ∃ (H : Plane → ℝ) (u : aeI D aaP),
      Qp H ∧ Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      H =ᵐ[g.e6.restrict aaP]
        (cfP D aaP bcb
          bqx bs5 u : Plane → ℝ) ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      ∀ v : aeI D aaP,
        aIA D aaP u v = cQv D aaP
          bcb bqx
          bs5 v := by
  obtain ⟨u, ayH, fq⟩ := uiy D
  let q := bcb
  let hq := bqx
  let hqc := bs5
  let f := d6u D q hq hqc
  have dAp : (f : Plane → ℝ) =ᵐ[g.e6] D.laplacian q :=
    ((D.bir hq).memLp_of_hasCompactSupport
      (D.cGg hqc)).coeFn_toLp
  obtain ⟨W, hWs, dxv⟩ := q6.nUL
    (D := D) (by norm_num : 0 < 2) a5t u f (D.laplacian q)
    (D.bBM hq) dAp ayH
  have ahv : aaP.indicator W =ᵐ[g.e6]
      aaP.indicator (toL2 D aaP u : Plane → ℝ) := by
    filter_upwards [(ae_restrict_iff' a5t.measurableSet).mp dxv] with y hy
    by_cases hya : y ∈ aaP
    · simp only [indicator_of_mem hya, hy hya]
    · simp only [indicator_of_notMem hya]
  let Z := aaP.indicator W
  have hZc : Qp Z := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ closure aaP
    · obtain ⟨e, V, F, hxe, hxV, hV, hVc, hVs, he, hei, hflat, hF, hUF, hzero⟩ :=
        fq ⟨x, hx⟩
      let Half : Set Plane := {z | 0 < z 0}
      have hH : IsOpen Half := isOpen_lt continuous_const (by fun_prop)
      have hVH : IsOpen (V ∩ Half) := hV.inter hH
      have hcomp := (ae_restrict_iff' hVc.measurableSet).mp
        (g.e9T e he hei hVc hVs ahv)
      have ukE : (fun z => W (e z)) =ᵐ[volume.restrict (V ∩ Half)] F := by
        filter_upwards [ae_restrict_of_ae hcomp, hUF, ae_restrict_mem hVH.measurableSet]
          with z hz hzF hzV
        have hze : e z ∈ aaP :=
          (hflat z (hVs (subset_closure hzV.1))).mpr hzV.2
        have heq := hz (subset_closure hzV.1)
        simp only [indicator_of_mem hze] at heq
        exact heq.trans hzF
      have hWc : Qg (fun z => W (e z)) (V ∩ Half) :=
        hWs.continuousOn.comp
          (e.continuousOn.mono (fun z hz => hVs (subset_closure hz.1)))
          (fun z hz => (hflat z (hVs (subset_closure hz.1))).mpr hz.2)
      have hWF : EqOn (fun z => W (e z)) F (V ∩ Half) :=
        Measure.eqOn_open_of_ae_eq ukE hVH hWc hF.continuousOn
      have hZF (z : Plane) (hz : z ∈ V) : Z (e z) = F z := by
        have hzs : z ∈ e.source := hVs (subset_closure hz)
        by_cases hzH : 0 < z 0
        · rw [show Z (e z) = W (e z) from indicator_of_mem ((hflat z hzs).mpr hzH) W]
          exact hWF ⟨hz, hzH⟩
        · have hzA : e z ∉ aaP := fun h => hzH ((hflat z hzs).mp h)
          change aaP.indicator W (e z) = F z
          rw [indicator_of_notMem hzA, hzero z (le_of_not_gt hzH)]
      have ow0 : ContinuousAt e.symm x :=
        e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hxe)
      have ukF : Z =ᶠ[𝓝 x] (fun y => F (e.symm y)) := by
        filter_upwards [e.open_target.mem_nhds hxe,
          ow0.preimage_mem_nhds (hV.mem_nhds hxV)] with y hy hyV
        calc
          Z y = Z (e (e.symm y)) := by rw [e.right_inv hy]
          _ = F (e.symm y) := hZF (e.symm y) hyV
      exact (hF.continuousAt.comp ow0).congr_of_eventuallyEq ukF
    · have eKY : Z =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact indicator_of_notMem (fun h => hy (subset_closure h)) W
      exact continuousAt_const.congr_of_eventuallyEq eKY
  let H : Plane → ℝ := fun x => q x + Z x
  have hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP := by
    apply (hq.contMDiffOn.add hWs).congr
    intro x hx
    simp only [H, Z, indicator_of_mem hx, Pi.add_apply, q]
  have aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP q hq hqc u : Plane → ℝ) := by
    filter_upwards [dxv, ae_restrict_mem a5t.measurableSet,
      ae_restrict_of_ae (Lp.coeFn_add ((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q)
        (toL2 D aaP u)),
      ae_restrict_of_ae ((hq.continuous.memLp_of_hasCompactSupport hqc).coeFn_toLp)]
      with x hxW hx h7m hxq
    change q x + Z x = _
    change _ = ((((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q) +
      toL2 D aaP u : Lp ℝ 2 g.e6) : Plane → ℝ) x
    rw [h7m, Pi.add_apply, hxq, show Z x = W x from indicator_of_mem hx W, hxW]
  refine ⟨H, u, hq.continuous.add hZc, hHs, aXS, ?_, ?_, ?_, ayH⟩
  · apply ukG D a5t hHs
    intro φ
    rw [e9R a5t aXS
      ((D.cyq φ).trans φ.support_subset)]
    have h := ukH D q hq hqc u φ
    rw [ayH, sub_self] at h
    simpa only [mul_comm] using h
  · intro x hx
    have hxA : x ∉ aaP := by
      intro h
      have h1 := h.1
      rw [hx] at h1
      exact lt_irrefl _ h1
    change q x + aaP.indicator W x = 0
    rw [indicator_of_notMem hxA, add_zero]
    exact owz hx
  · intro x hx
    have hxA : x ∉ aaP := by
      intro h
      have h2 := h.2
      rw [hx] at h2
      exact lt_irrefl _ h2
    change q x + aaP.indicator W x = 1
    rw [indicator_of_notMem hxA, add_zero]
    exact owA hx
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology unitInterval
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ov2 (r t : ℝ) :
    Qm (bvw r)
      (fderiv ℝ afM (r, t) (0, 1)) t := by
  have h := (bfx.differentiable (by simp) (r, t)).hasFDerivAt.comp_hasDerivAt
    t ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
  simpa only [Function.comp_def, afM] using h
theorem ov3 (H : Plane → ℝ) (r : ℝ) :
    bmD D H r =
      ∫ t in (0 : ℝ)..1, aVH D H (r, t) (0, 1) := by
  have hext : EqOn (guf r).extend (bvw r) I := by
    intro t ht
    rw [Path.extend_apply _ ht]
    rfl
  rw [bmD, curveIntegral_def]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [curveIntegralFun_def, hext ht,
    derivWithin_congr hext (hext ht),
    (ov2 r t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)]
  rfl
theorem uit {H : Plane → ℝ}
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    {V : Cover → ℝ}
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) :
    V (r, 1) - V (r, 0) = bmD D H r := by
  have hd (t : ℝ) : Qm (fun s : ℝ => V (r, s))
      (aVH D H (r, t) (0, 1)) t := by
    have h := (hdV (r, t) hr).comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))
    simpa only [Function.comp_def] using h
  have hβc := (h7h D hHs ab7).1.continuousOn
  have hc : Qp (fun t : ℝ => aVH D H (r, t) (0, 1)) := by
    have hmap : MapsTo (fun t : ℝ => (r, t)) univ ajY := fun _ _ => hr
    have h := hβc.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    exact (continuousOn_univ.mp h).clm_apply continuous_const
  rw [ov3]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)).symm
theorem uiu {H : Plane → ℝ}
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0) :
    ∃ V : Cover → ℝ,
      Qt ℝ ∞ V ajY ∧
      (∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z) ∧
      ∀ z ∈ ajY,
        V (z + (0, 1)) = V z + bmD D H (3 / 2) := by
  obtain ⟨V, P, hVs, hdV, hP⟩ := uiv D hHs ab7
  have hpoint : ((3 / 2 : ℝ), 0) ∈ ajY := by
    norm_num [ajY]
  have heq : P = bmD D H (3 / 2) := by
    have h := uit D hHs ab7 hdV
      (r := (3 / 2 : ℝ)) (by norm_num)
    have hp := hP _ hpoint
    norm_num only [Prod.mk_add_mk, add_zero, zero_add] at hp
    linarith
  exact ⟨V, hVs, hdV, fun z hz => heq ▸ hP z hz⟩
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT.agK
open Poincare.Analysis.Sobolev
open Weak Euclidean aPG eM0 cYz
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
private theorem umm
    {u : Plane → ℝ} (hc : Qw u) (hu : awB 6 u univ) :
    ∃ F : Plane → ℝ, Qp F ∧ u =ᵐ[volume] F := by
  obtain ⟨R, hR, hKR⟩ := hc.isBounded.subset_ball_lt 0 (0 : Plane)
  obtain ⟨χ, hχ, hχc, -, awy, hχs⟩ :=
    aOi.apg.bzR hc Metric.isOpen_ball hKR
  have huB : ac4 1 (ENNReal.ofReal 6) u (Metric.ball (0 : Plane) (4 * R)) := by
    apply ac4.cOY.mpr
    simpa using Euclidean.awB.mono_set Metric.isOpen_ball (subset_univ _) hu
  obtain ⟨F, hF, hFu⟩ := dM4.k8z
    (by norm_num : (2 : ℝ) < 6) (by positivity : 0 < 4 * R) 0 huB
  have hχu (x : Plane) : χ x * u x = u x := by
    by_cases hx : u x = 0
    · simp [hx]
    · rw [awy x (subset_tsupport u hx), one_mul]
  have hball : Metric.ball (0 : Plane) (4 * R / 4) = Metric.ball (0 : Plane) R := by
    congr 1
    ring
  rw [hball] at hFu
  have k8A : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Plane) R → u x = F x :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hFu
  refine ⟨fun x => χ x * F x, hχ.continuous.mul hF.continuous, ?_⟩
  filter_upwards [k8A] with x hx
  by_cases hxB : x ∈ Metric.ball (0 : Plane) R
  · rw [← hx hxB, hχu]
  · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxB (hKR h))
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxB (hχs h))
    simp [hu0, hχ0]
theorem umn {u : Plane → ℝ}
    (hc : Qw u) (hu : ac4 2 2 u Half) :
    ∃ F : Plane → ℝ, Qp F ∧ u =ᵐ[volume.restrict Half] F := by
  have hup : ac4 2 (ENNReal.ofReal (3 / 2)) u Half :=
    gus.h7A 2
      ayw (isClosed_tsupport u) hc.measure_lt_top.ne
      (by norm_num) (by norm_num) (subset_refl _) hu
  have hu6 : ac4 1 6 u Half := by
    convert! dyO.k8B 1
      (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) hc hup using 1 ;
      norm_num
  have he : awB 6 (dPY u) univ :=
    oxy (by norm_num) (by norm_num) hu6.aDZ
  obtain ⟨F, hF, hae⟩ := umm
    (oxz hc) he
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem ayw.measurableSet]
    with x hx hxH
  exact (oxA u hxH).symm.trans hx
theorem owm {u : Plane → ℝ}
    (hc : Qw u) (hu : ac4 3 2 u Half) :
    ∃ G : Fin 2 → Plane → ℝ, (∀ i, Qp (G i)) ∧
      ∀ i, afg 2 i u Half =ᵐ[volume.restrict Half] G i := by
  let v (i : Fin 2) := bx3 2 Half (tsupport u) 1 (fun _ : Fin 1 => i) u
  have hvc (i : Fin 2) : Qw (v i) :=
    k8C hc (isClosed_tsupport u) (subset_refl _) 1 _
  have hv (i : Fin 2) : ac4 2 2 (v i) Half := by
    simpa using jvd (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ayw (isClosed_tsupport u) 1 3 (by omega) (fun _ : Fin 1 => i) hu
      (subset_refl _)
  have k8D (i : Fin 2) : v i =ᵐ[volume.restrict Half] afg 2 i u Half := by
    have h := h7B (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ayw (isClosed_tsupport u) 1 3 (by omega) (fun _ : Fin 1 => i) hu
      (subset_refl _)
    simpa only [cQx, dmB] using h
  choose G hGc hG using fun i => umn (hvc i) (hv i)
  exact ⟨G, hGc, fun i => (k8D i).symm.trans (hG i)⟩
end PoincareMT.agK
end
end
section
set_option maxHeartbeats 800000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
variable {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k, (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (f : G.f9.carrier → L.f9.carrier) (hf : Qp f)
    (hconv : letI := (L.m4.w9 0).toMetricSpace
      ∀ Q : Set G.f9.carrier, Qv Q →
        Qr (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop Q)
    (qG : G.f9.carrier) (qL : L.f9.carrier)
    (t : ℝ) (hGt : t ∈ Ioo a b) (hLt : t ∈ Ioo c d)
    (gLa : ∀ k, (F (G.subsequence k)).w9 t = (H (L.subsequence k)).w9 t)
include aBC aET azO aHw hsource hσ hf hconv hGt hLt gLa in
theorem yEc
    {y : Qa ℝ (Fin n)} (hy : y ∈ G.dF5 L f qG qL) :
    ∀ᶠ k in atTop, ∀ v w,
      L.bX5 qL (σ k) t (G.bwu L qG qL (σ k) y)
        (fderiv ℝ (G.bwu L qG qL (σ k)) y v)
        (fderiv ℝ (G.bwu L qG qL (σ k)) y w) =
      G.bX5 qG (σ k) t y v w := by
  let := (G.m4.w9 0).toMetricSpace
  let := (L.m4.w9 0).toMetricSpace
  obtain ⟨K, hK, hyK, hKΩ⟩ := exists_compact_between isCompact_singleton
    (G.j0b L f hf qG qL) (singleton_subset_iff.mpr hy)
  have hKc : K ⊆ (extChartAt (𝓡 n) qG).target := fun _ hx ↦ (hKΩ hx).1
  have bn3 := hK.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) qG).continuousOn.mono hKc)
  obtain ⟨r₀, hr₀⟩ := bn3.isBounded.subset_ball G.m4.base
  let r := max r₀ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKr : MapsTo (extChartAt (𝓡 n) qG).symm K (G.m4.awj 0 r) := by
    intro z hz
    change (extChartAt (𝓡 n) qG).symm z ∈
      (G.m4.w9 0).ball G.m4.base r
    rw [← (G.m4.w9 0).toMetricSpace_ball]
    exact Metric.ball_subset_ball (le_max_left _ _) (hr₀ (mem_image_of_mem _ hz))
  obtain ⟨i, hi⟩ := G.aoZ bn3
  obtain ⟨j, hj⟩ := L.aoZ
    ((L.m4.w9 0).aLd aHw
      L.m4.base (4 * r))
  obtain ⟨T, _, _, htarget⟩ := G.mdk L f hf hconv
    qG qL hK hKΩ
  filter_upwards [hσ.tendsto_atTop.eventually (eyI C F H G L
      aBC aET azO aHw hsource hr),
    hσ.tendsto_atTop.eventually (eventually_ge_atTop i),
    hσ.tendsto_atTop.eventually (eventually_ge_atTop j), htarget,
    p5p C F H G L aBC aET azO aHw
      hsource hσ f hf hconv qG qL hK hKΩ] with k hk hik hjk hkt hks v w
  apply G.yD7 L qG qL (σ k) aBC aET t hGt hLt
    (gLa _) isOpen_interior hks ?_ y (hyK (mem_singleton _)) v w
  intro z hz
  have hzr := hKr (interior_subset hz)
  exact ⟨G.auQ hik (hi (mem_image_of_mem _ (interior_subset hz))),
    L.auQ hjk (hj (subset_closure (hk.1 hzr))),
    hkt.2 z (interior_subset hz), hk.2.2 _ hzr⟩
include aBC aET azO aHw hsource d7 hσ hf hconv hGt hLt gLa in
theorem yEd :
    let fc := fun y ↦ extChartAt (𝓡 n) qL (f ((extChartAt (𝓡 n) qG).symm y))
    ∀ y ∈ G.dF5 L f qG qL, ∀ v w,
      (L.m4.w9 t).c7 (extChartAt (𝓡 n) qL).symm (fc y)
        (fderiv ℝ fc y v) (fderiv ℝ fc y w) =
      (G.m4.w9 t).c7 (extChartAt (𝓡 n) qG).symm y v w := by
  have hB : TendstoLocallyUniformlyOn (fun k ↦ L.bX5 qL (σ k) t)
      ((L.m4.w9 t).c7 (extChartAt (𝓡 n) qL).symm)
      atTop (extChartAt (𝓡 n) qL).target := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_extChartAt_target (I := 𝓡 n) qL)).mpr
    intro K hKc hK
    exact (L.p5j qL t hLt hK hKc).seq_tendstoUniformlyOn
      σ hσ.tendsto_atTop
  apply aF4.jjp
    (isOpen_extChartAt_target (I := 𝓡 n) qL)
    (a6s := fun k ↦ G.bX5 qG (σ k) t)
    (apT := fun k ↦ L.bX5 qL (σ k) t)
    (fseq := fun k ↦ G.bwu L qG qL (σ k)) ?_ hB
    ((L.m4.w9 t).apf qL).continuousOn ?_ ?_ ?_ ?_
  · intro y hy v w
    have hA := (G.yD6 qG t hGt).tendsto_at hy.1
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp
        (hA.comp hσ.tendsto_atTop))
  · intro y hy
    exact (extChartAt (𝓡 n) qL).map_source hy.2
  · intro y hy
    exact mdo C F H G L f hconv qG qL hy
  · intro y hy v
    have nQ := (yD9 C F H G L aBC aET
      azO aHw hsource d7 hσ f hf hconv qG qL 1).tendsto_at hy
    have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin n)) (fun _ : Fin 1 ↦ v)
    simpa only [Function.comp_def, iteratedFDeriv_one_apply] using
      (hev.continuous.tendsto _).comp nQ
  · intro y hy
    exact yEc C F H G L aBC aET
      azO aHw hsource hσ f hf hconv qG qL t hGt hLt gLa hy
end PoincareMT.adL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
theorem yEt
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k, (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0) :
    letI := (L.m4.w9 0).toMetricSpace
    letI := (G.m4.w9 0).toMetricSpace
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ e : Diffeomorph (𝓡 n) (𝓡 n) G.f9.carrier L.f9.carrier ∞,
        Isometry e ∧
        (∀ Q : Set G.f9.carrier, IsCompact Q →
          TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
            (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) e atTop Q) ∧
        (∀ Q : Set L.f9.carrier, IsCompact Q →
          TendstoUniformlyOn (fun k y ↦ ((G.embedding (σ k)).inverse
            (0, ((L.embedding (σ k)).toFun (0, y)).2)).2) e.symm atTop Q) := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  obtain ⟨σ, hσ, e, hconv⟩ := yEs C F H G L aBC aET
    azO aHw hsource d7
  have hinv := yEi C F H G L aBC aET
    azO aHw hsource hσ e hconv
  have he := mdp C F H G L aBC aET azO aHw
    hsource d7 hσ e e.continuous hconv
  have hei := mdp C H F L G aET aBC aHw azO
    (fun k r ↦ (hsource k r).symm) (fun k ↦ (d7 k).symm) hσ
    e.symm e.symm.continuous hinv
  let E : Diffeomorph (𝓡 n) (𝓡 n) G.f9.carrier L.f9.carrier ∞ :=
    ⟨e.toEquiv, he, hei⟩
  exact ⟨σ, hσ, E, e.isometry, hconv, hinv⟩
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
  {K : oz n M} {S : afq K}
local instance : (volume : Measure (ℝ × Qa ℝ (Fin n))).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).IsAddHaarMeasure
  infer_instance
private theorem yBo
    {I : Set ℝ} {O : Set (Qa ℝ (Fin n))}
    {u ρ Q R : ℝ × Qa ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hI : IsOpen I) (hO : IsOpen O) (hu : LipschitzOnWith L u (I ×ˢ O))
    (hρ : AEStronglyMeasurable ρ ((volume.restrict I).prod (volume.restrict O)))
    (hQ : AEStronglyMeasurable Q ((volume.restrict I).prod (volume.restrict O)))
    (hR : AEStronglyMeasurable R ((volume.restrict I).prod (volume.restrict O)))
    (sO : ∀ τ ∈ I, ∀ᵐ x ∂volume.restrict O,
      2 * deriv (fun s => u (s, x)) τ + Q (τ, x) / ρ (τ, x) - R (τ, x) +
        u (τ, x) / τ = 0) :
    ∀ᵐ z ∂(volume.restrict I).prod (volume.restrict O),
      2 * fderiv ℝ u z (1, 0) + Q z / ρ z - R z + u z / z.1 = 0 := by
  have hum : AEStronglyMeasurable u ((volume.restrict I).prod (volume.restrict O)) := by
    rw [Measure.prod_restrict]
    exact hu.continuousOn.aestronglyMeasurable (hI.measurableSet.prod hO.measurableSet)
  have hdm : AEStronglyMeasurable (fun z => fderiv ℝ u z (1, 0))
      ((volume.restrict I).prod (volume.restrict O)) := by
    rw [Measure.prod_restrict]
    exact (Poincare.Analysis.Elliptic.jZ1
      (μ := volume) (hI.prod hO) hu (1, 0)).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun z => 2 * fderiv ℝ u z (1, 0) +
      Q z / ρ z - R z + u z / z.1) ((volume.restrict I).prod (volume.restrict O)) :=
    (((hdm.const_mul 2).add
      (hQ.aemeasurable.div hρ.aemeasurable).aestronglyMeasurable).sub hR).add
      (hum.aemeasurable.div continuous_fst.aemeasurable).aestronglyMeasurable
  apply Poincare.Analysis.Elliptic.yBp hm
  have hd := Measure.ae_ae_of_ae_prod
    (Poincare.Analysis.Elliptic.p36 hI hO hu)
  filter_upwards [ae_restrict_mem hI.measurableSet, hd] with τ hτ hdτ
  filter_upwards [sO τ hτ, hdτ] with x hx hdx
  rwa [hdx] at hx
private theorem yBq
    (G : ahf S) (P : agf K)
    (k : ℕ) (q : G.limit.carrier.carrier)
    (hk : a9r k ∈ 𝓝 (-1 : ℝ)) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x, x ∈ (G.aBJ k q).source →
      let e := G.aBJ k q
      let F := (S.rescaling (G.subsequence k)).flow
      let u := fun s => G.aA5 k
        ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm x) s
      2 * deriv u τ + G.eyC k q (τ, x) /
        (F.metric (-τ)).zR e x -
        (F.connection (-τ)).aF (e x) + u τ / τ = 0 := by
  let e := G.aBJ k q
  let F := (S.rescaling (G.subsequence k)).flow
  obtain ⟨he, hei⟩ := G.drm k q
  have hHJ := (S.rescaling (G.subsequence k)).mcY
    P S.reference hτ e he hei
  filter_upwards [hHJ] with x hx ax7
  have hh := hx ax7
  have oD :
      (fun y : EuclideanSpace ℝ (Fin n) => aat K.flow 0 S.reference (e y)
        (S.scale (G.subsequence k) * τ)) =
      (fun y => G.aA5 k
        ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm y) τ) :=
    G.gK3 k q hk τ
  have htime : (fun b => aat K.flow 0 S.reference (e x)
      (S.scale (G.subsequence k) * b)) = fun b => G.aA5 k
        ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm x) b := by
    funext b
    exact congrFun (G.gK3 k q hk b) x
  dsimp only at hh ⊢
  simp only [oD, congrFun oD, htime] at hh
  have aLe : 0 < (F.metric (-τ)).zR e x :=
    bY.aAD.dpl F e he hei (z := (x, τ)) ax7
  change 2 * deriv _ τ +
    ((F.metric (-τ)).zR e x * _) /
      (F.metric (-τ)).zR e x - _ + _ = 0
  rw [mul_div_cancel_left₀ _ aLe.ne']
  exact hh
private theorem p4p
    {O : Set (Qa ℝ (Fin n))} {I : Set ℝ}
    {f : Qa ℝ (Fin n) × ℝ → ℝ}
    (hI : IsOpen I) (hO : IsOpen O) (hf : Qg f (O ×ˢ I)) :
    AEStronglyMeasurable (fun z : ℝ × Qa ℝ (Fin n) => f (z.2, z.1))
      ((volume.restrict I).prod (volume.restrict O)) := by
  rw [Measure.prod_restrict]
  have hc : Qg (fun z : ℝ × Qa ℝ (Fin n) => f (z.2, z.1))
      (I ×ˢ O) :=
    hf.comp (continuous_swap.continuousOn : Qg
      (Prod.swap : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n) × ℝ) (I ×ˢ O))
      (show MapsTo Prod.swap (I ×ˢ O) (O ×ˢ I) from fun _ hz => ⟨hz.2, hz.1⟩)
  exact hc.aestronglyMeasurable (hI.measurableSet.prod hO.measurableSet)
private theorem p4q
    (e : Qh (Qa ℝ (Fin n)) M)
    {O : Set (Qa ℝ (Fin n))} (hOs : O ⊆ e.source)
    {α β : ℝ} (hα : 0 < α) :
    O ×ˢ Ioo α β ⊆ bY.aAD.domain (Iio 0) e := by
  intro z hz
  exact ⟨hOs hz.1, by
    simpa only [interior_Iio, mem_preimage, mem_Iio] using neg_neg_of_pos (hα.trans hz.2.1)⟩
private theorem yBr
    (F : bY n M (Iio 0))
    (e : Qh (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOs : O ⊆ e.source)
    {α β : ℝ} (hα : 0 < α) :
    AEStronglyMeasurable (fun z : ℝ × Qa ℝ (Fin n) =>
      (F.metric (-z.1)).zR e z.2)
      ((volume.restrict (Ioo α β)).prod (volume.restrict O)) := by
  have hc : Qg (bY.aAD.density F e) (O ×ˢ Ioo α β) :=
    (bY.aAD.dlh F e he hei).continuousOn.mono
      (p4q e hOs hα)
  exact p4p
    (f := bY.aAD.density F e) isOpen_Ioo hO hc
private theorem yBs
    (F : bY n M (Iio 0))
    (e : Qh (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOs : O ⊆ e.source)
    {α β : ℝ} (hα : 0 < α) :
    AEStronglyMeasurable (fun z : ℝ × Qa ℝ (Fin n) =>
      (F.connection (-z.1)).aF (e z.2))
      ((volume.restrict (Ioo α β)).prod (volume.restrict O)) := by
  have hc : Qg (fun z : Qa ℝ (Fin n) × ℝ =>
      (F.connection (-z.2)).aF (e z.1)) (O ×ˢ Ioo α β) :=
    (bY.aAD.p4n F e he hei).continuousOn.mono
      (p4q e hOs hα)
  exact p4p
    (f := fun z : Qa ℝ (Fin n) × ℝ =>
      (F.connection (-z.2)).aF (e z.1)) isOpen_Ioo hO hc
theorem yAQ
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    ∀ᶠ k in atTop,
      ∀ᵐ z ∂(volume.restrict (Ioo α β)).prod (volume.restrict (Metric.ball a (r / 2))),
        let e := G.aBJ k q
        let g := (S.rescaling (G.subsequence k)).flow.metric (-z.1)
        let u := fun w : ℝ × EuclideanSpace ℝ (Fin n) =>
          G.aA5 k ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm w.2) w.1
        2 * fderiv ℝ u z (1, 0) +
          G.eyC k q z / g.zR e z.2 -
          ((S.rescaling (G.subsequence k)).flow.connection (-z.1)).aF (e z.2) +
          u z / z.1 = 0 := by
  let c := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let O := Metric.ball a (r / 2)
  let I := Ioo α β
  let μ := (volume.restrict I).prod (volume.restrict O)
  have hUC : O ⊆ Metric.closedBall a r :=
    (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans Metric.ball_subset_closedBall
  have cQ : Metric.closedBall a r ⊆ c.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  obtain ⟨L, C, hC, zO⟩ := G.eWF
    P q hr hα hαβ lC
  have zQ := (G.mcO
    P hσ l hlim q hr hα hαβ lC).2
  filter_upwards [zO, zQ,
    G.eWG q (isCompact_closedBall a r) cQ,
    bq5 (by norm_num : (-1 : ℝ) < 0)] with k hk hkE eSV hk₀
  let e := G.aBJ k q
  let F := (S.rescaling (G.subsequence k)).flow
  let u := fun z : ℝ × EuclideanSpace ℝ (Fin n) => G.aA5 k (c z.2) z.1
  let ρ := fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
    (F.metric (-z.1)).zR e z.2
  let R := fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
    (F.connection (-z.1)).aF (e z.2)
  have hu : LipschitzOnWith L u (I ×ˢ O) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [u, c, Prod.swap, Prod.dist_eq, max_comm] using hk.1.dist_le_mul z.swap
      ⟨hUC hz.2, ⟨hz.1.1.le, hz.1.2.le⟩⟩ w.swap
      ⟨hUC hw.2, ⟨hw.1.1.le, hw.1.2.le⟩⟩
  obtain ⟨he, hei⟩ := G.drm k q
  have hρm : AEStronglyMeasurable ρ μ := yBr F e he hei
    Metric.isOpen_ball (hUC.trans eSV) hα
  have hRm : AEStronglyMeasurable R μ := yBs F e he hei
    Metric.isOpen_ball (hUC.trans eSV) hα
  have hEm : AEStronglyMeasurable (G.eyC k q) μ := by
    simpa only [μ, I, O, restrict_Ioo_eq_restrict_Icc] using hkE.aestronglyMeasurable
  apply yBo isOpen_Ioo Metric.isOpen_ball hu hρm hEm hRm
  intro τ hτ
  have bOD : 0 < τ := hα.trans hτ.1
  have hHJ := G.yBq P k q hk₀ bOD
  filter_upwards [ae_restrict_of_ae hHJ, ae_restrict_mem measurableSet_ball] with x hx xQ
  exact hx (eSV (hUC xQ))
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M] {K : oz n M}
theorem aUH.toReal_edist_sq_scale {c : ℝ} (R : aUH K c)
    {τ : ℝ} (hτ : 0 < τ) (x y : M) :
    ((R.flow.metric (-τ)).edist x y).toReal ^ 2 =
      ((K.flow.metric (-(c * τ))).edist x y).toReal ^ 2 / c := by
  rw [R.lET (-τ) (neg_neg_of_pos hτ), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (one_div_nonneg.mpr R.ai5.le)]
  simp only [mul_neg]
  ring
theorem afq.p4C
    (S : afq K) (P : agf K)
    (k : ℕ) {τ : ℝ} (hτ : 0 < τ) (q : M) :
    (((S.rescaling k).flow.metric (-τ)).edist (S.base k) q).toReal ^ 2 /
        (16 * (2 * (n : ℝ) + 604) ^ 2 * τ) -
          (n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹ - 1 ≤
      aat K.flow 0 S.reference q (S.scale k * τ) := by
  have hl := P.yCL S.reference (S.base k) q
    (mul_pos (S.iO k) hτ)
  have hb := S.p3T P k hτ
  rw [(S.rescaling k).toReal_edist_sq_scale hτ]
  have heq :
      ((K.flow.metric (-(S.scale k * τ))).edist (S.base k) q).toReal ^ 2 / S.scale k /
          (16 * (2 * (n : ℝ) + 604) ^ 2 * τ) =
        ((K.flow.metric (-(S.scale k * τ))).edist (S.base k) q).toReal ^ 2 /
          (16 * (2 * (n : ℝ) + 604) ^ 2 * (S.scale k * τ)) := by
    rw [div_div]
    congr 1
    ring
  rw [heq]
  linarith
theorem afq.yBI
    (S : afq K) (P : agf K)
    (k : ℕ) {τ : ℝ} (hτ : 0 < τ) (q : M) :
    Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)) ≤
      Real.exp ((n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹ + 1) *
        Real.exp (-(((S.rescaling k).flow.metric (-τ)).edist (S.base k) q).toReal ^ 2 /
          (16 * (2 * (n : ℝ) + 604) ^ 2 * τ)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := S.p4C P k hτ q
  rw [neg_div]
  linarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
  {K : oz n M} {S : afq K}
theorem yBv
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ))) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂(G.limit.flow.metric (-τ)).e6,
      (G.limit.flow.metric (-τ)).cV x
        ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x) ≤
        Real.sqrt (3 / τ) * Real.sqrt (l (x, τ)) := by
  filter_upwards [G.yBw P hσ l hlim hτ] with x hx
  have h := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq (show 0 ≤ (G.limit.flow.metric (-τ)).cV x
    ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x) from
      Real.sqrt_nonneg _)] at h
  rwa [show 3 * l (x, τ) / τ = (3 / τ) * l (x, τ) by ring,
    Real.sqrt_mul (show 0 ≤ 3 / τ by positivity)] at h
end PoincareMT.ahf
end
section
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
open Poincare.Geometry.Riemannian.e9P.Gradient.Flow
variable {M : Type*} [Qb M] [T2Space M] [T3Space M]
  [Qn M] [NoncompactSpace M] [Qi M] [Ql M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem yH2
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let f := a7u p
    ∃ l : ℝ, 0 < l ∧ ∀ W : ℝ, 0 ≤ W →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
        ∀ N : d9 g, N.epsilon ≤ ε₀ → 2 ≤ f N.center →
          (2 * Real.pi + 2 * W) * N.scale ≤ 1 / 2 →
          p ∉ N.cO ''
            (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) →
          let U := {x | 1 / 2 < f x ∧ f x < f N.center + 1 + 1 / 2}
          ∃ (u : M → ℝ) (V : Set M) (Q : M → M),
            ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
            (∀ x ∈ aDP p (f N.center + 2), 0 < f x →
              |u x - f x| ≤ min N.scale (1 / 8)) ∧
            1 < u N.center ∧ u N.center < f N.center + 1 ∧
            (∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
            IsCompact {x | x ∈ U ∧ u x ∈ Icc 1 (u N.center)} ∧
            IsOpen V ∧ {x | x ∈ U ∧ u x = u N.center} ⊆ V ∧ V ⊆ U ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ Q V ∧
            MapsTo Q {x | x ∈ U ∧ u x = u N.center} {x | x ∈ U ∧ u x = 1} ∧
            SurjOn Q {x | x ∈ U ∧ u x = u N.center} {x | x ∈ U ∧ u x = 1} ∧
            InjOn Q {x | x ∈ U ∧ u x = u N.center} ∧
            (∀ x ∈ U, u x = u N.center → ∀ v : TangentSpace (𝓡 3) x,
              mvfderiv (𝓡 3) u x v = 0 →
              g.cV (Q x) (mfderiv (𝓡 3) (𝓡 3) Q x v) ≤
                2 * g.cV x v) ∧
            ∀ x ∈ N.carrier, |(N.dD x).2| ≤ W →
              x ∈ U ∧ g.cV x (D.gradient u x) ≤ 2 ∧
              l / 2 ≤ |mvfderiv (𝓡 3) u x (N.scale⁻¹ •
                mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
                  N.cO (N.dD x) (0, 1))| := by
  let := g.toMetricSpace
  let f := a7u p
  obtain ⟨l, hl, hsmooth⟩ :=
    g.p6t D hc hsec p
  refine ⟨l, hl, ?_⟩
  intro W hW
  obtain ⟨ε₀, hε₀, gLg, aIm⟩ :=
    d9.mea
      (G := 2) hl (by norm_num) hW
  refine ⟨ε₀, hε₀, gLg, ?_⟩
  intro N hN hcenter jg aKQ
  let C := aDP p (f N.center + 2)
  let U := {x | 1 / 2 < f x ∧ f x < f N.center + 1 + 1 / 2}
  let e := min N.scale (1 / 8)
  have he : 0 < e := lt_min N.iO (by norm_num)
  have md9 : e ≤ 1 / 8 := min_le_right _ _
  obtain ⟨u, H, V, Q, _, hu, yJ, j4, agQ, ads, hcpos, hcb,
    l7, hcompact, hV, iCP, hVU, hQ, hmaps, edR, hinj, hbound⟩ :=
    hsmooth N.center hcenter e he md9
  have hUC : U ⊆ C := by
    intro x hx
    apply (ceu (by linarith : 0 ≤ f N.center + 2)).mp
    change f x ≤ f N.center + 2
    linarith [hx.2]
  refine ⟨u, V, Q, hu, yJ, hcpos, hcb, l7, hcompact, hV, iCP, hVU,
    hQ, hmaps, edR, hinj, hbound, ?_⟩
  intro x hx mJ
  have hd := N.toReal_edist_central_sphere_le_of_mem_carrier hx N.aay
  have a8Z : dist x N.center ≤ 1 / 2 :=
    hd.trans ((mul_le_mul_of_nonneg_right (by linarith) N.iO.le).trans jg)
  have hH9 : |f x - f N.center| ≤ dist x N.center := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (d3c p).dist_le_mul x N.center
  have aE5 : |f x - f N.center| ≤ 1 / 2 := hH9.trans a8Z
  have bTG : 1 ≤ f x := by linarith [(abs_le.mp aE5).1]
  have hxU : x ∈ U := by
    constructor
    · linarith
    · linarith [(abs_le.mp aE5).2]
  have hxC := hUC hxU
  have hpC : p ∈ C := e9o p (f N.center + 2)
    (by simp only [mem_closedBall, dist_self]; linarith)
  have hconvex (γ : ℝ → M) (L : ℝ) (hγ : g.og γ (Icc 0 L))
      (h0 : γ 0 ∈ C) (hL : γ L ∈ C) : MapsTo γ (Icc 0 L) C :=
    glH
      (fun ray acX _ => g.e9q
        D hc hsec (fun _ _ => rfl) acX hγ) h0 hL
  exact ⟨hxU, j4 x hxC, aIm D hc N hN hu hpC hconvex agQ aKQ
    hx mJ hxC (ads x hxC bTG).1 (ads x hxC bTG).2 (j4 x hxC)⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Topology Manifold ContDiff Bundle BigOperators
namespace PoincareMT
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
omit [Qi M] [Ql M] [T2Space M] [T3Space M] in
theorem yJd
    (g : RiemannianMetric 3 M) (f : e8 → M)
    {ε Q : ℝ} (hε : 0 ≤ ε)
    (lZ : acF ε 0 (fun z v w => Q * oP g f z v w))
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v w : aiK z) :
    |Q * oP g f z v w - ada 0 z v w| ≤
      ε * Real.sqrt (ada 0 z v v) *
        Real.sqrt (ada 0 z w w) := by
  let : Bundle.RiemannianBundle (aiK : e8 → Type _) :=
    ⟨a6J.toRiemannianMetric⟩
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  let x : e8 := (c.symm p.1, p.2)
  let b := ctJ z.1 p
  let : FiniteDimensional ℝ (aiK x) := Module.Finite.of_basis b
  let D := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f x
  let A : aiK x →ₗ[ℝ] aiK x →ₗ[ℝ] ℝ :=
    Q • (g.inner (f x)).toBilinForm.comp D.toLinearMap D.toLinearMap -
      (a6J.inner x).toBilinForm
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) = ab6 0 c p := by
    ext i j
    simp only [Matrix.of_apply, b, cgj]
    exact dRn z.1 p i j
  have hcoef (i j : Fin 3) : A (b i) (b j) =
      vh (fun z v w => Q * oP g f z v w)
        c p i j - ab6 0 c p i j := by
    change Q * oP g f x (b i) (b j) -
      a6J.inner x (b i) (b j) = _
    rw [b6z]
    simp only [b, cgj]
    rfl
  have hA : (∑ i : Fin 2 → Fin 3, ∑ j : Fin 2 → Fin 3,
      (∏ r, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ (i r) (j r)) *
        A (b (i 0)) (b (i 1)) * A (b (j 0)) (b (j 1))) ≤ ε ^ 2 := by
    simp only [a99, hcoef]
    obtain ⟨_, bound, hbound, nQ⟩ := lZ
    apply le_of_lt
    apply lt_of_le_of_lt ?_ ((nQ z hz).trans_lt hbound)
    change akP 0 c p
      (abt 0 c
        (fun z v w => Q * oP g f z v w) 0 p) ≤ _
    dsimp only [ah1]
    apply Finset.single_le_sum (f := fun k =>
      akP 0 c p
        (abt 0 c
          (fun z v w => Q * oP g f z v w) k p))
    · intro k _
      exact cl6 z.1 _ _
    · simp
  have hx : x = z := Prod.ext (c.left_inv (mem_chart_source _ z.1)) rfl
  have hbound : ∀ v w : aiK x,
      |Q * oP g f x v w - ada 0 x v w| ≤
        ε * Real.sqrt (ada 0 x v v) *
          Real.sqrt (ada 0 x w w) := by
    intro v w
    have h := fgM
      (gDu A) b hε hA ![v, w]
    have hnorm (a : aiK x) :
        Real.sqrt (ada 0 x a a) = ‖a‖ := by
      rw [← b6z]
      exact (norm_eq_sqrt_real_inner a).symm
    simp only [gDu, MultilinearMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two] at h
    change |Q * oP g f x v w - a6J.inner x v w| ≤
      ε * (‖v‖ * ‖w‖) at h
    simpa only [b6z, hnorm, mul_assoc] using h
  exact Eq.mp (congrArg (fun y : e8 =>
    ∀ v w : aiK y,
      |Q * oP g f y v w - ada 0 y v w| ≤
        ε * Real.sqrt (ada 0 y v v) *
          Real.sqrt (ada 0 y w w)) hx) hbound v w
theorem p6S
    (g : RiemannianMetric 3 M) (f : e8 → M)
    {ε r : ℝ} (hε : 0 ≤ ε) (aHu : ε < 1 / 2) (hr : 0 < r)
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g f z v w))
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v : aiK z) (hv : oP g f z v v = 1) :
    r * Real.sqrt (ada 0 z v v) ≤ 2 := by
  have hnonneg : 0 ≤ ada 0 z v v := by
    rw [← b6z]
    by_cases hv : v = 0
    · simp [hv]
    · exact (a6J.pos z v hv).le
  have nW := (abs_le.mp (gLh
    g f hε lZ hz v)).1
  rw [hv, mul_one] at nW
  have bRW := mul_le_mul_of_nonneg_left nW (sq_nonneg r)
  have hcancel : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp
  have hsq : (r * Real.sqrt (ada 0 z v v)) ^ 2 ≤ 4 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    nlinarith [mul_nonneg (sq_nonneg r) hnonneg]
  nlinarith [mul_nonneg hr.le (Real.sqrt_nonneg (ada 0 z v v))]
theorem yJe
    (g : RiemannianMetric 3 M) (f : e8 → M)
    {ε r : ℝ} (hε : 0 ≤ ε) (aHu : ε < 1 / 2) (hr : 0 < r)
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g f z v w))
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v : aiK z) (hv : oP g f z v v = 1) :
    |r⁻¹ * oP g f z v (0, 1) - r * v.2| ≤ 2 * ε := by
  have h := yJd g f hε lZ hz v (0, 1)
  have hax : ada 0 z v (0, 1) = v.2 := by
    simp [ada]
  have haa : ada 0 z (0, 1) (0, 1) = 1 := by
    simp [ada]
  rw [hax, haa, Real.sqrt_one, mul_one] at h
  have abK : |r * (r⁻¹ ^ 2 * oP g f z v (0, 1) - v.2)| ≤
      r * (ε * Real.sqrt (ada 0 z v v)) := by
    simpa only [abs_mul, abs_of_pos hr] using mul_le_mul_of_nonneg_left h hr.le
  have heq : r * (r⁻¹ ^ 2 * oP g f z v (0, 1) - v.2) =
      r⁻¹ * oP g f z v (0, 1) - r * v.2 := by
    field_simp [hr.ne']
  rw [heq] at abK
  exact abK.trans (by
    nlinarith [p6S g f hε aHu hr lZ hz v hv])
theorem yI7
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε r : ℝ}
    (hε : 0 ≤ ε) (aHu : ε < 1 / 2) (hr : 0 < r)
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g f z v w))
    {a : M → ℝ}
    (ha : Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)))
    (hvalue : ∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, a (f z) = z.2)
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v : Qj (𝓡 3) (f z)) (hv : g.cV (f z) v = 1)
    {α β : ℝ} (hα : 0 ≤ α)
    (abx : 1 - β ≤ r * mvfderiv (𝓡 3) a (f z) v)
    (fkw : 2 * β + 5 * ε ≤ α ^ 2) :
    g.cV (f z)
      (v - r⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z (0, 1)) ≤ α := by
  let dqq : Qj (𝓡 3) (f z) :=
    r⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z (0, 1)
  have hB9 : 0 ≤ g.inner (f z) v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos (f z) v hv).le
  have hvv : g.inner (f z) v v = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hv
    dsimp only [RiemannianMetric.cV] at h
    rwa [Real.sq_sqrt hB9, one_pow] at h
  obtain ⟨w, hw⟩ := ((hf ⟨z, ⟨mem_univ _, hz⟩⟩).mfderivToContinuousLinearEquiv
    (by simp)).surjective v
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z w = v at hw
  have yJf : oP g f z w w = 1 := by
    dsimp only [oP]
    rw [hw]
    exact hvv
  have yJg : mvfderiv (𝓡 3) a (f z) v = w.2 := by
    rw [← hw]
    exact p6K hf ha hvalue ⟨mem_univ _, hz⟩ w
  have hpair := yJe g f hε aHu hr
    lZ hz w yJf
  dsimp only [oP] at hpair
  rw [hw] at hpair
  have aT8 : |g.inner (f z) v dqq - r * mvfderiv (𝓡 3) a (f z) v| ≤ 2 * ε := by
    rw [yJg]
    simpa only [dqq, map_smul, smul_eq_mul] using hpair
  have haa : g.inner (f z) dqq dqq ≤ 1 + ε := by
    have h := gLh g f hε lZ hz (0, 1)
    have oq : ada 0 z (0, 1) (0, 1) = 1 := by
      simp [ada]
    rw [oq, mul_one] at h
    have h' : |g.inner (f z) dqq dqq - 1| ≤ ε := by
      simpa only [dqq, oP, map_smul, smul_apply, smul_eq_mul,
        pow_two, mul_assoc] using h
    linarith [(abs_le.mp h').2]
  have hva : 1 - β - 2 * ε ≤ g.inner (f z) v dqq := by
    linarith [(abs_le.mp aT8).1]
  have hsq : g.inner (f z) (v - dqq) (v - dqq) ≤ α ^ 2 := by
    simp only [map_sub, sub_apply]
    rw [g.symm (f z) dqq v]
    nlinarith
  exact (Real.sqrt_le_iff).mpr ⟨hα, hsq⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
end PoincareMT.RiemannianMetric
namespace PoincareMT.aDp
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T3Space M] [CompactSpace M] [Qn M]
theorem pdC
    {Y : Set M} (C : aDp .cmQ Y)
    (g : RiemannianMetric 3 M) (D : aO g) (hc : mC g)
    (hsec : ∀ x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) : Y ≠ univ := by
  intro hY
  subst Y
  let S := C.bI9
  let := S.az6
  let := S.aEV
  let := S.aKT
  obtain ⟨P⟩ := S.aZO
  let e : S.model ≃ₜ M := {
    toFun := S.forward
    invFun := S.inverse
    left_inv := S.z7
    right_inv := fun x => S.tA x (mem_univ x)
    continuous_toFun := S.aa6.continuous
    continuous_invFun := continuousOn_univ.mp S.yF.continuousOn }
  obtain ⟨b, enX⟩ := P.wck
  let : Finite (FundamentalGroup M (e b)) :=
    Poincare.Topology.a5M.wce
      g D hc hsec (e b)
  let : Finite (FundamentalGroup S.model b) :=
    Finite.of_injective (e.bjn b) (e.bjn b).injective
  exact enX.false
end PoincareMT.aDp
end
end
section
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.dcw
theorem wb9 (B : dcw.{u}) :
    letI := B.bXs
    IsOpenMap B.projection := by
  let := B.bXs
  let := B.fj9
  let := B.fka
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hxU, f, g, himage, hleft, hright, hf, hg, r8⟩ :=
    B.dTl (B.projection x)
  let e : OpenPartialHomeomorph B.carrier (aZ × auS) := {
    toFun := f
    invFun := g
    source := B.projection ⁻¹' U
    target := univ ×ˢ U
    map_source' := fun y hy => himage ▸ mem_image_of_mem f hy
    map_target' := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := himage.symm ▸ hz
      simpa only [hleft hy] using hy
    left_inv' := hleft
    right_inv' := hright
    open_source := hU.preimage B.cSw
    open_target := isOpen_univ.prod hU
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hg.continuousOn }
  have hopen : IsOpen (Prod.snd '' (e '' (S ∩ e.source))) :=
    isOpenMap_snd _ (e.isOpen_image_of_subset_source (hS.inter e.open_source)
      inter_subset_right)
  have aIa : B.projection x ∈ Prod.snd '' (e '' (S ∩ e.source)) :=
    ⟨f x, ⟨x, ⟨hx, hxU⟩, rfl⟩, r8 x hxU⟩
  apply mem_of_superset (hopen.mem_nhds aIa)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y, hy.1, (r8 y hy.2).symm⟩
theorem wcb
    (B : dcw.{u}) {E : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] :
    letI := B.bXs
    ∀ q : E → B.carrier, Continuous q → IsOpenMap q → ¬ CompactSpace E := by
  let := B.bXs
  intro q hq etR hcompact
  let : CompactSpace E := hcompact
  let x₀ : E := Classical.choice inferInstance
  let p : C(E, auS) := ⟨B.projection ∘ q, B.cSw.comp hq⟩
  obtain ⟨r, hr⟩ := eSq (p x₀)
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    c17.existsUnique_continuousMap_lifts p x₀ r hr
  have hopen : IsOpenMap F :=
    c17.isLocalHomeomorph.wcc F.continuous
      (by rw [hF]; exact B.wb9.comp etR)
  have hK : IsCompact (range F) := isCompact_range F.continuous
  have kL : range F = univ :=
    (show IsClopen (range F) from ⟨hK.isClosed, hopen.isOpen_range⟩).eq_univ
      (range_nonempty F)
  exact noncompact_univ ℝ (kL ▸ hK)
end PoincareMT.dcw
namespace PoincareMT.bW5
open Poincare.Topology
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [CompactSpace M] [Qn M] {g : RiemannianMetric 3 M}
theorem pdy {X : Set M}
    (C : bW5 g X) (D : aO g)
    (hc : mC g)
    (hsec : ∀ x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) : C.carrier ≠ univ := by
  intro oL
  let := C.model.bXs
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : byC M :=
    jKG 3 M
  let x₀ : M := Classical.choice inferInstance
  let := a5M.chartedSpace x₀
  let := a5M.isManifold x₀
  let : LocallyPathConnectedSpace (a5M x₀) :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) (a5M x₀)
  let e : M ≃ₜ C.model.carrier := (Homeomorph.Set.univ M).symm.trans
    ((Homeomorph.setCongr oL.symm).trans C.homeomorph)
  exact C.model.wcb
    (e ∘ a5M.proj (x₀ := x₀))
    (e.continuous.comp (a5M.continuous_proj x₀))
    (e.isOpenMap.comp (a5M.isCoveringMap x₀).isOpenMap)
    (a5M.pdB g D hc hsec x₀)
end PoincareMT.bW5
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
section Homothety
variable {M : Type u} {N : Type v} [Qb M] [Qb N]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) N]
  [Qd (𝓡 3) ∞ M] [Qd (𝓡 3) ∞ N]
theorem Homothety.pdP
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (he : ame g h e Q) :
    au4 h Set.univ = Real.sqrt Q * au4 g Set.univ := by
  have hdist (x y : M) :
      (h.edist (e x) (e y)).toReal = Real.sqrt Q * (g.edist x y).toReal := by
    rw [Homothety.b0d g h e Q hQ he,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hrange :
      Set.range (fun p : ↥(Set.univ : Set N) × ↥(Set.univ : Set N) =>
        (h.edist p.1 p.2).toReal) =
      Set.range (fun p : ↥(Set.univ : Set M) × ↥(Set.univ : Set M) =>
        Real.sqrt Q * (g.edist p.1 p.2).toReal) := by
    ext r
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      refine ⟨(⟨e.symm x, Set.mem_univ _⟩, ⟨e.symm y, Set.mem_univ _⟩), ?_⟩
      simpa only [e.apply_symm_apply] using (hdist (e.symm x) (e.symm y)).symm
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(⟨e x, Set.mem_univ _⟩, ⟨e y, Set.mem_univ _⟩), hdist x y⟩
  unfold au4
  rw [hrange]
  exact (Real.mul_iSup_of_nonneg (Real.sqrt_nonneg Q) _).symm
end Homothety
section Normalization
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qi M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M]
  {K : oz 3 M} {p : M}
theorem aFS.jKU
    (A : aFS K p 0) :
    au4 (A.target.flow.metric 0) Set.univ =
      Real.sqrt A.scale * au4 (K.flow.metric 0) Set.univ := by
  unfold au4
  simp_rw [A.toReal_edist_zero]
  exact (Real.mul_iSup_of_nonneg (Real.sqrt_nonneg A.scale) _).symm
end Normalization
namespace bY
attribute [local instance] aK7 aK8 aK9 bsl
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [T3Space M] [SecondCountableTopology M]
  {J : Set ℝ}
@[simp] theorem jKQ (F : bY 3 M J) (t : ℝ) :
    au4 (F.shrink.metric t) Set.univ =
      au4 (F.metric t) Set.univ := by
  simpa only [Real.sqrt_one, one_mul] using
    Homothety.pdP (F.metric t) (F.shrink.metric t)
      (Poincare.Manifold.buK (𝓡 3) M) 1 zero_lt_one
      (F.gCX t)
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wer
    (P : aJL.{u}) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qi M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M],
        ∀ K : oz 3 M,
          ∃ B : ℝ, 0 ≤ B ∧ B < D ∧ ∀ t : ℝ, t ≤ 0 → ∀ x : M,
            aje (K.flow.metric t) (K.flow.connection t) x ≤
              B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ) ∧
            |(K.flow.connection t).laplacian (K.flow.connection t).aF x +
                2 * (K.flow.connection t).z6 x| ≤
              B * (K.flow.connection t).aF x ^ 2 := by
  obtain ⟨B, hB, hbound⟩ :=
    cBs.lEv P.eR5
  refine ⟨B + 1, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K
  refine ⟨B, hB.le, by linarith, ?_⟩
  intro t ht x
  obtain ⟨N⟩ := P.normalization M K x t ht
  obtain ⟨awQ, ay2⟩ := hbound N.target x N.bk0
  exact ⟨N.lEw hB.le awQ,
    N.eR9 P.eR5 ht ay2⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem v9x
    {g h : RiemannianMetric n M} {c : ℝ}
    (d7 : ∀ x v w, h.inner x v w = c * g.inner x v w)
    (p : M) {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) p).target) (v w : Qa ℝ (Fin n)) :
    ajp (h.c7 (extChartAt (𝓡 n) p).symm) x v w =
      ajp (g.c7 (extChartAt (𝓡 n) p).symm) x v w := by
  let f := (extChartAt (𝓡 n) p).symm
  let B := g.c7 f
  let H := h.c7 f
  have heq : H = c • B := by
    ext y a b
    exact d7 _ _ _
  have hD : fderiv ℝ H x = c • fderiv ℝ B x := by
    rw [heq]
    exact congrFun (fderiv_const_smul_field c) x
  have hB := g.aDh p hx
  have hH := h.aDh p hx
  apply hH.injective
  change H x ((H x).inverse (asL (fderiv ℝ H x) v w)) =
    H x ((B x).inverse (asL (fderiv ℝ B x) v w))
  rw [hH.self_apply_inverse, hD, heq]
  change asL (c • fderiv ℝ B x) v w =
    c • (B x ((B x).inverse (asL (fderiv ℝ B x) v w)))
  rw [hB.self_apply_inverse]
  ext z
  simp only [asL, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring
theorem v9y
    {g h : RiemannianMetric n M} {c : ℝ}
    (d7 : ∀ x v w, h.inner x v w = c * g.inner x v w)
    {curve : ℝ → M} {s : Set ℝ} (aak : h.og curve s) :
    g.og curve s := by
  intro t ht
  obtain ⟨p, q, w, hqw⟩ := aak t ht
  refine ⟨p, q, w, ?_⟩
  filter_upwards [hqw] with u hu
  refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
  simpa only [v9x d7 p hu.2.1]
    using hu.2.2.2
end RiemannianMetric
namespace pbW
def v9z (c : ℝ) (hc : 0 < c) : Ioi (0 : ℝ) ≃ₜ Ioi (0 : ℝ) where
  toFun r := ⟨r.val / c, div_pos r.property hc⟩
  invFun r := ⟨c * r.val, mul_pos hc r.property⟩
  left_inv r := by ext; dsimp; field_simp
  right_inv r := by ext; dsimp; field_simp
  continuous_toFun := (continuous_subtype_val.div_const c).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
end pbW
namespace aFS
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
  {K : oz 3 M} {q : M}
def lDw (A : aFS K q 0)
    (P : RiemannianMetric.aHG (K.flow.metric 0)) :
    RiemannianMetric.aHG (A.target.flow.metric 0) where
  center := P.center
  jgh := by
    intro curve a b aak ha hb
    apply P.jgh curve a b
      (RiemannianMetric.v9y (c := A.scale) ?_ aak) ha hb
    intro x v w
    simpa only [zero_div, zero_add] using A.ahN 0 x v w
  euclidean := P.euclidean
  jgi := P.jgi
  radial := {
    toHomeomorph := ((Homeomorph.refl _).prodCongr
      (pbW.v9z (Real.sqrt A.scale)
        (Real.sqrt_pos.mpr A.iO))).trans P.radial.toHomeomorph
    djX := by
      intro z
      rw [A.toReal_edist_zero]
      simp only [Homeomorph.trans_apply, P.radial.djX]
      change Real.sqrt A.scale * (z.2.val / Real.sqrt A.scale) = z.2.val
      field_simp [(Real.sqrt_pos.mpr A.iO).ne'] }
@[simp] theorem ae5o (A : aFS K q 0)
    (P : RiemannianMetric.aHG (K.flow.metric 0)) :
    (A.lDw P).center = P.center := rfl
end aFS
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qi M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M]
  {K : oz 3 M}
  (C : ais K)
  {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (kF : epsilon < 1 / 2)
  (q : aZ)
  (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
  (ha : ∀ (x : aZ) (v w : Qj (𝓡 2) x),
    (K.flow.connection t).aF (C.cover (q, 0)) *
      (C.sphere.metric t).inner (a x)
        (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
  (s : ℝ)
  (hs : epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))) ≤ s)
noncomputable def cmS : amh K t epsilon :=
  C.dS7 ht hε kF (q, s) (C.cbB ht _) a
    (by rw [C.aMm ht (C.cover (q, s)) (C.cover (q, 0))]; exact ha)
    (by rw [C.aMm ht (C.cover (q, s)) (C.cover (q, 0))]; exact hs)
@[simp] theorem ae4R :
    (C.cmS ht hε kF q a ha s hs).center = C.cover (q, s) := rfl
@[simp] theorem ae4S :
    (C.cmS ht hε kF q a ha s hs).adU.center = C.cover (q, s) := rfl
@[simp] theorem ae4T :
    (C.cmS ht hε kF q a ha s hs).adU.epsilon = epsilon := rfl
theorem v7v :
    (C.cmS ht hε kF q a ha s hs).adU.scale =
      ((K.flow.connection t).aF (C.cover (q, 0))) ^ (-1 / 2 : ℝ) := by
  change ((K.flow.connection t).aF (C.cover (q, s))) ^ (-1 / 2 : ℝ) = _
  rw [C.aMm ht (C.cover (q, s)) (C.cover (q, 0))]
theorem d99 :
    (C.cmS ht hε kF q a ha s hs).adU.carrier =
      C.cover '' (univ ×ˢ Ioo
        (s - epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))))
        (s + epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))))) := by
  unfold cmS
  rw [C.v63, C.aMm ht (C.cover (q, s)) (C.cover (q, 0))]
theorem imP :
    (C.cmS ht hε kF q a ha s hs).adU.lK =
      C.cover '' (univ ×ˢ ({s} : Set ℝ)) := by
  unfold cmS
  exact C.v64 _ _ _ _ _ _ _ _
theorem imO {l u : ℝ} (hl : -epsilon⁻¹ ≤ l) (hu : u ≤ epsilon⁻¹) :
    (C.cmS ht hε kF q a ha s hs).adU.region l u =
      C.cover '' (univ ×ˢ Ioo
        (s + l / Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))))
        (s + u / Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))))) := by
  unfold cmS
  rw [C.v65 _ _ _ _ _ _ _ _ hl hu,
    C.aMm ht (C.cover (q, s)) (C.cover (q, 0))]
noncomputable def aEA : ℝ :=
  epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0)))
include ht hε in
theorem b6t : 0 < C.aEA (t := t) (epsilon := epsilon) q :=
  div_pos (inv_pos.mpr hε) (Real.sqrt_pos.mpr (C.cbB ht _))
noncomputable def a5K (i : ℤ) : amh K t epsilon :=
  C.cmS ht hε kF q a ha
    ((max (i : ℝ) 0 + 2) * C.aEA (t := t) (epsilon := epsilon) q)
    (by
      change C.aEA (t := t) (epsilon := epsilon) q ≤ _
      have hL := C.b6t ht hε q
      have hi := le_max_right (i : ℝ) 0
      nlinarith)
theorem jJ6 (i : ℤ) (hi : 0 ≤ i) :
    (C.a5K ht hε kF q a ha i).adU.center =
      C.cover (q, ((i : ℝ) + 2) * C.aEA (t := t) (epsilon := epsilon) q) := by
  change C.cover (q, (max (i : ℝ) 0 + 2) * _) = _
  rw [max_eq_left (by exact_mod_cast hi : (0 : ℝ) ≤ i)]
theorem v66 (i : ℤ) (hi : 0 ≤ i) :
    (C.a5K ht hε kF q a ha i).adU.carrier =
      C.cover '' (univ ×ˢ Ioo
        (((i : ℝ) + 1) * C.aEA (t := t) (epsilon := epsilon) q)
        (((i : ℝ) + 3) * C.aEA (t := t) (epsilon := epsilon) q)) := by
  unfold a5K
  rw [C.d99, max_eq_left (by exact_mod_cast hi : (0 : ℝ) ≤ i)]
  congr 3 <;> dsimp [aEA] <;> ring
theorem v7n (i : ℤ) (hi : 0 ≤ i) :
    (C.a5K ht hε kF q a ha i).adU.lK =
      C.cover '' (univ ×ˢ ({((i : ℝ) + 2) * C.aEA (t := t) (epsilon := epsilon) q} : Set ℝ)) := by
  unfold a5K
  rw [C.imP, max_eq_left (by exact_mod_cast hi : (0 : ℝ) ≤ i)]
theorem v68 (i : ℤ) (hi : 0 ≤ i) {b c : ℝ} (hb : -1 ≤ b) (hc : c ≤ 1) :
    (C.a5K ht hε kF q a ha i).adU.region (b * epsilon⁻¹) (c * epsilon⁻¹) =
      C.cover '' (univ ×ˢ Ioo
        (((i : ℝ) + 2 + b) * C.aEA (t := t) (epsilon := epsilon) q)
        (((i : ℝ) + 2 + c) * C.aEA (t := t) (epsilon := epsilon) q)) := by
  unfold a5K
  have hl : -epsilon⁻¹ ≤ b * epsilon⁻¹ := by nlinarith [inv_pos.mpr hε]
  have hu : c * epsilon⁻¹ ≤ epsilon⁻¹ := by nlinarith [inv_pos.mpr hε]
  rw [C.imO _ _ _ _ _ _ _ _ hl hu,
    max_eq_left (by exact_mod_cast hi : (0 : ℝ) ≤ i)]
  congr 3 <;> dsimp [aEA] <;> ring
theorem v7d (i : ℤ) :
    (C.a5K ht hε kF q a ha i).adU.scale * epsilon⁻¹ =
      C.aEA (t := t) (epsilon := epsilon) q := by
  unfold a5K
  rw [C.v7v]
  have hR := C.cbB ht (C.cover (q, 0))
  rw [neg_div, Real.rpow_neg hR.le]
  dsimp [aEA]
  rw [Real.sqrt_eq_rpow]
  ring
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem aXn.eR5
    (P : aXn.{u}) : dS5.{u} where
  acO := P.acO
  ay4 := P.ay4
  bmQ := P.bmQ
  normalization := P.normalization
  boU := P.boU
  cSn := P.cSn
theorem pa2
    (S : dS5.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qi M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M],
        ∀ K : oz 3 M,
          ∃ B : ℝ, 0 ≤ B ∧ B < C ∧ ∀ t, t ≤ 0 → ∀ x : M,
            0 < (K.flow.connection t).aF x ∧
            aje (K.flow.metric t) (K.flow.connection t) x ≤
              B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ) ∧
            ∃ d : ℝ,
              HasDerivWithinAt (fun s => (K.flow.connection s).aF x)
                d (Set.Iic 0) t ∧
              |d| ≤ B * (K.flow.connection t).aF x ^ 2 := by
  obtain ⟨B, hB, hbound⟩ := cBs.lEv S
  refine ⟨B + 1, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K
  refine ⟨B, hB.le, by linarith, ?_⟩
  intro t ht x
  obtain ⟨N⟩ := S.normalization M K x t ht
  obtain ⟨oR, htime⟩ := hbound N.target x N.bk0
  refine ⟨N.baS ▸ N.iO, N.lEw hB.le oR, ?_⟩
  exact N.wcq S ht htime
theorem lDI
    (P : aXn.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qi M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M],
        ∀ K : oz 3 M,
          ∃ B : ℝ, 0 ≤ B ∧ B < C ∧ ∀ t, t ≤ 0 → ∀ x : M,
            0 < (K.flow.connection t).aF x ∧
            aje (K.flow.metric t) (K.flow.connection t) x ≤
              B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ) ∧
            ∃ d : ℝ,
              HasDerivWithinAt (fun s => (K.flow.connection s).aF x)
                d (Set.Iic 0) t ∧
              |d| ≤ B * (K.flow.connection t).aF x ^ 2 :=
  pa2 P.eR5
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
namespace bY
theorem zl1
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {T' T K : ℝ}
    (hT : T' < 0 ∧ 0 < T) (hTJ : Ioo T' T ⊆ J) (hK : 0 ≤ K)
    (e : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (m5 : ∀ t ∈ Ioo T' T, ∀ v : Qj (𝓡 n) (e x),
      |(F.connection t).e4 (e x) v v| ≤ K * (F.metric t).inner (e x) v v)
    {t : ℝ} (ht : t ∈ Ioo T' T) (v : Qa ℝ (Fin n)) :
    Real.exp (-(2 * K) * (T - T')) *
        (F.metric 0).c7 e x v v ≤
      (F.metric t).c7 e x v v ∧
    (F.metric t).c7 e x v v ≤
      Real.exp ((2 * K) * (T - T')) *
        (F.metric 0).c7 e x v v := by
  let w := mfderiv (𝓡 n) (𝓡 n) e x v
  have hnonneg : 0 ≤ (F.metric 0).inner (e x) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric 0).pos (e x) w hw).le
  have h := F.cHo (convex_Ioo T' T) hTJ
    (e x) w K (fun s hs => m5 s hs w) hT ht
  have htime : |t - 0| ≤ T - T' := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hT.1, hT.2]
  have hC : 0 ≤ 2 * K := by positivity
  change Real.exp (-(2 * K) * (T - T')) * (F.metric 0).inner (e x) w w ≤
      (F.metric t).inner (e x) w w ∧
    (F.metric t).inner (e x) w w ≤
      Real.exp ((2 * K) * (T - T')) * (F.metric 0).inner (e x) w w
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) hnonneg) h.1
    nlinarith [mul_le_mul_of_nonneg_left htime hC]
  · apply h.2.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) hnonneg)
    exact mul_le_mul_of_nonneg_left htime hC
end bY
namespace axo
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {p : M}
  {T' T U' U A R ρ a b K : ℝ} {N : ℕ}
def mnq (C : axo F.metric p T' T A R ρ a b N)
    (hT : T' < 0 ∧ 0 < T) (hU : U' < 0 ∧ 0 < U) (hUJ : Ioo U' U ⊆ J)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (m5 : ∀ i, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ t ∈ Ioo U' U,
      ∀ v : Qj (𝓡 n) (C.chart i x),
        |(F.connection t).e4 (C.chart i x) v v| ≤
          K * (F.metric t).inner (C.chart i x) v v) :
    axo F.metric p U' U A R ρ
      (Real.exp (-(2 * K) * (U - U')) * a)
      (Real.exp ((2 * K) * (U - U')) * b) N := by
  have hD : 0 ≤ (2 * K) * (U - U') :=
    mul_nonneg (by positivity) (by linarith [hU.1, hU.2])
  have jG : Real.exp (-(2 * K) * (U - U')) * a ≤ a := by
    calc
      Real.exp (-(2 * K) * (U - U')) * a ≤ 1 * a :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith)) ha
      _ = a := one_mul a
  have j4 : b ≤ Real.exp ((2 * K) * (U - U')) * b := by
    calc
      b = 1 * b := (one_mul b).symm
      _ ≤ Real.exp ((2 * K) * (U - U')) * b :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hD) hb
  refine { C with coefficients := ?_, distances := ?_ }
  · intro i t ht x hx v
    obtain ⟨hl, hu⟩ := F.zl1
      hU hUJ hK (C.chart i) x (m5 i x hx) ht v
    obtain ⟨hl0, hu0⟩ := C.coefficients i 0 hT x hx v
    constructor
    · calc
        (Real.exp (-(2 * K) * (U - U')) * a) * ‖v‖ ^ 2 =
            Real.exp (-(2 * K) * (U - U')) * (a * ‖v‖ ^ 2) := mul_assoc _ _ _
        _ ≤ Real.exp (-(2 * K) * (U - U')) *
            (F.metric 0).c7 (C.chart i) x v v :=
          mul_le_mul_of_nonneg_left hl0 (Real.exp_nonneg _)
        _ ≤ (F.metric t).c7 (C.chart i) x v v := hl
    · calc
        (F.metric t).c7 (C.chart i) x v v ≤
            Real.exp ((2 * K) * (U - U')) *
              (F.metric 0).c7 (C.chart i) x v v := hu
        _ ≤ Real.exp ((2 * K) * (U - U')) * (b * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hu0 (Real.exp_nonneg _)
        _ = (Real.exp ((2 * K) * (U - U')) * b) * ‖v‖ ^ 2 :=
          (mul_assoc _ _ _).symm
  · intro i x hx y hy
    obtain ⟨hl, hu⟩ := C.distances i x hx y hy
    exact ⟨(mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt jG)
      (dist_nonneg : 0 ≤ dist x y)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt j4) dist_nonneg)⟩
@[simp] theorem aftQ
    (C : axo F.metric p T' T A R ρ a b N)
    (hT : T' < 0 ∧ 0 < T) (hU : U' < 0 ∧ 0 < U) (hUJ : Ioo U' U ⊆ J)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (m5 : ∀ i, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ t ∈ Ioo U' U,
      ∀ v : Qj (𝓡 n) (C.chart i x),
        |(F.connection t).e4 (C.chart i x) v v| ≤
          K * (F.metric t).inner (C.chart i x) v v) :
    (C.mnq hT hU hUJ ha hb hK m5).chart = C.chart := rfl
@[simp] theorem aftR
    (C : axo F.metric p T' T A R ρ a b N)
    (hT : T' < 0 ∧ 0 < T) (hU : U' < 0 ∧ 0 < U) (hUJ : Ioo U' U ⊆ J)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (m5 : ∀ i, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ t ∈ Ioo U' U,
      ∀ v : Qj (𝓡 n) (C.chart i x),
        |(F.connection t).e4 (C.chart i x) v v| ≤
          K * (F.metric t).inner (C.chart i x) v v) :
    (C.mnq hT hU hUJ ha hb hK m5).centre = C.centre := rfl
def qkc [T2Space M]
    (C : axo F.metric p T' T A R ρ a b N)
    (hT : T' < 0 ∧ 0 < T) (hU : U' < 0 ∧ 0 < U) (hUJ : Ioo U' U ⊆ J)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (kq : ∀ i, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ t ∈ Ioo U' U,
      (F.connection t).iQ (C.chart i x) ≤ K) :
    axo F.metric p U' U A R ρ
      (Real.exp (-(2 * ((n : ℝ) ^ 3 * K)) * (U - U')) * a)
      (Real.exp ((2 * ((n : ℝ) ^ 3 * K)) * (U - U')) * b) N := by
  apply C.mnq hT hU hUJ ha hb (by positivity)
  intro i x hx t ht v
  have h := (F.connection t).bxt (C.chart i x) v
  have hdim : Module.finrank ℝ (Qj (𝓡 n) (C.chart i x)) = n :=
    finrank_euclideanSpace_fin
  simp only [Fintype.card_fin, hdim] at h
  have hnonneg : 0 ≤ (F.metric t).inner (C.chart i x) v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((F.metric t).pos (C.chart i x) v hv).le
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (kq i x hx t ht) (by positivity)) hnonneg)
@[simp] theorem aftS [T2Space M]
    (C : axo F.metric p T' T A R ρ a b N)
    (hT : T' < 0 ∧ 0 < T) (hU : U' < 0 ∧ 0 < U) (hUJ : Ioo U' U ⊆ J)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (kq : ∀ i, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ t ∈ Ioo U' U,
      (F.connection t).iQ (C.chart i x) ≤ K) :
    (C.qkc hT hU hUJ ha hb hK kq).chart = C.chart := rfl
def qka [T2Space M]
    (C : axo F.metric p T' T A R ρ a b N)
    (hT : T' < 0 ∧ 0 < T) (hU : U' < 0 ∧ 0 < U) (hUJ : Ioo U' U ⊆ J)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hρR : 2 * ρ < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (kq : ∀ t ∈ Ioo U' U, ∀ x ∈ (F.metric 0).ball p (A + R),
      (F.connection t).iQ x ≤ K) :
    axo F.metric p U' U A R ρ
      (Real.exp (-(2 * ((n : ℝ) ^ 3 * K)) * (U - U')) * a)
      (Real.exp ((2 * ((n : ℝ) ^ 3 * K)) * (U - U')) * b) N :=
  C.qkc hT hU hUJ ha hb hK
    (fun i _x hx t ht => kq t ht _
      (C.mdL hA hR i (Metric.closedBall_subset_ball hρR hx)))
@[simp] theorem aftT [T2Space M]
    (C : axo F.metric p T' T A R ρ a b N)
    (hT : T' < 0 ∧ 0 < T) (hU : U' < 0 ∧ 0 < U) (hUJ : Ioo U' U ⊆ J)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hρR : 2 * ρ < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (kq : ∀ t ∈ Ioo U' U, ∀ x ∈ (F.metric 0).ball p (A + R),
      (F.connection t).iQ x ≤ K) :
    (C.qka hT hU hUJ hA hR hρR ha hb hK kq).chart =
      C.chart := rfl
end axo
end PoincareMT
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
theorem mdD
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (hcomplete : ∀ t ∈ Iio T, G.f9.aio (G.m4.metric t))
    (κ : ℝ)
    (hsource : ∀ t ∈ Iio T, ∀ᶠ k in atTop, ∀ x : (C k).carrier, ∀ r : ℝ, 0 < r →
      (∀ y ∈ ((F k).metric t).ball x r,
        |((F k).connection t).iQ y| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ ((F k).metric t).e6 (((F k).metric t).ball x r)) :
    ∀ t ∈ Iio T, ∀ x : G.f9.carrier, ∀ r : ℝ, 0 < r →
      (∀ y ∈ (G.m4.metric t).ball x r,
        |(G.m4.connection t).iQ y| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤
        (G.m4.metric t).e6 ((G.m4.metric t).ball x r) := by
  intro t ht x r hr kq
  obtain ⟨a, b, ha, hb, hbT, htw⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply W.zlY
    (htw (mem_singleton t)) (hcomplete t ht) x hr κ ?_ kq
  intro ρ hρ _
  have ae3 := (G.ahP.tendsto_atTop.comp
    (tendsto_add_atTop_nat N)).eventually (hsource t ht)
  filter_upwards [ae3] with k hk
  exact hk _ ρ hρ
end PoincareMT.al3
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem axo.zme
    {n : ℕ} {T' T : ℝ} {C : d5 n}
    {F : anZ n T' T C} {A R ρ a b : ℝ} {N : ℕ}
    (cover : @axo n C.carrier C.topologicalSpace C.chartedSpace
      C.isManifold
      (@bY.metric n C.carrier C.topologicalSpace C.chartedSpace
        C.isManifold (Set.Ioo T' T) F.flow)
      F.base T' T A R ρ a b N)
    (i : Fin (N + 1)) (hρ : 0 < ρ) (_ha : 0 < a) :
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
    letI : MetricSpace C.carrier := C.aTE (F.flow.metric 0)
    ∀ x y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (Real.sqrt a * (ρ / 2)) * dist x y ≤
        dist (cover.a6I i x) (cover.a6I i y) := by
  letI : TopologicalSpace C.carrier := C.topologicalSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  letI : MetricSpace C.carrier := C.aTE (F.flow.metric 0)
  intro x y
  have hxy := (cover.fNS hρ i x y).1
  simpa only [d5.eWZ] using hxy
end PoincareMT
end
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.axa
theorem zmq
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (axL : bvE.{0})
    {l r : ℝ} (h0 : (0 : ℝ) ∈ Icc l r) (hJ : Icc l r ⊆ Ioo T' T)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ cover : axo F.w9 F.base T' T A R ρ a b N,
        ∀ i, ∀ t ∈ Icc l r, ∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j ((F.w9 t).c7 (cover.chart i)) x‖ ≤ B := by
  have hR : 0 < R := lt_trans (by positivity : 0 < 2 * ρ) hρR
  induction m with
  | zero =>
      refine ⟨b, hb, Filter.Eventually.of_forall ?_⟩
      intro k
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      let : TopologicalSpace C.carrier := C.topologicalSpace
      let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      dsimp only
      intro cover i t ht x hx j hj
      have hj0 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      exact cover.p5S hb i (hJ ht)
        (Metric.closedBall_subset_closedBall (by linarith) hx)
  | succ q ih =>
      obtain ⟨B, hB, jG⟩ := ih
      let D : ℝ := max B 1
      have hD : 1 ≤ D := le_max_right _ _
      choose K hK kq using fun s =>
        H.zlM
          axL isCompact_Icc hJ (A + R) (by positivity) s
      obtain ⟨C, hC, aoC⟩ := aaI.c0V
        n q K (fun s => (hK s).le) ha hb D hD
      obtain ⟨Z, hZ, oC⟩ :=
        H.zml axL
          (R := R) (a := a) (b := b) (N := N) hA hρ (by linarith) (q + 1)
      let E : ℝ := max Z 1 * Real.exp ((C + C) * (|T'| + |T|))
      have hE : 0 ≤ E := by dsimp [E]; positivity
      refine ⟨max B E, le_max_of_le_left hB, ?_⟩
      filter_upwards [jG, oC, (eventually_all_finite (Set.finite_Iic (q + 1))).mpr
        (fun s _ => kq s)] with k hk hk0 chw
      let S := H.sequence.carrier k
      let F := H.sequence.flow k
      let : TopologicalSpace S.carrier := S.topologicalSpace
      let : ChartedSpace (EuclideanSpace ℝ (Fin n)) S.carrier := S.chartedSpace
      let : IsManifold (𝓡 n) ∞ S.carrier := S.isManifold
      dsimp only at hk hk0 chw ⊢
      intro cover i t ht x hx j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · apply le_trans _ (le_max_right B E)
        have hx2 : x ∈ Metric.closedBall 0 (2 * ρ) :=
          Metric.closedBall_subset_closedBall (by linarith) hx
        have hxR : x ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR hx2
        have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (cover.chart i) (Metric.ball 0 R) := by
          simpa only [cover.source i] using (cover.chart i).contMDiffOn
        have hi : ∀ y ∈ Metric.ball 0 R,
            (mfderiv (𝓡 n) (𝓡 n) (cover.chart i) y).IsInvertible := by
          intro y hy
          exact ⟨((cover.chart i).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
            ((cover.source i).symm ▸ hy)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
        have hdiff : ∀ s ∈ Icc l r, DifferentiableAt ℝ
            (fun u => iteratedFDeriv ℝ (q + 1)
              ((F.w9 u).c7 (cover.chart i)) x) s := by
          intro s hs
          have aox := aaI.cl0
            (F.flow.cux isOpen_Ioo Metric.isOpen_ball he)
            isOpen_Ioo Metric.isOpen_ball (q + 1)
          exact ((aox.contDiffAt (x := (s, x))
            ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hJ hs, hxR⟩)).comp s
              (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hbound : ∀ s ∈ Icc l r,
            ‖deriv (fun u => iteratedFDeriv ℝ (q + 1)
              ((F.w9 u).c7 (cover.chart i)) x) s‖ ≤
              C + C * ‖iteratedFDeriv ℝ (q + 1)
                ((F.w9 s).c7 (cover.chart i)) x‖ := by
          intro s hs
          have h := aoC F.flow isOpen_Ioo Metric.isOpen_ball he hi (hJ hs) hxR
            (fun v => (cover.coefficients i s (hJ hs) x hx2 v).1)
            (fun v => (cover.coefficients i s (hJ hs) x hx2 v).2)
            (fun d hd => chw d hd s hs _ (cover.mdL hA.le hR.le i hxR))
            (fun d hd hdq => (hk cover i s hs x hx d hdq).trans
              ((le_max_left B 1).trans (by
                simpa only [pow_one] using pow_le_pow_right₀ hD hd)))
          simpa only [anZ.w9, mul_add, mul_one] using h
        have a85 := aaI.fgB
          (convex_Icc l r) h0 hdiff hC hC (hk0 cover i x hx) hbound ht
        apply a85.trans
        apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (le_max_right Z 1))
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (add_nonneg hC hC)
        rw [abs_le]
        constructor
        · linarith [(hJ ht).1, neg_abs_le T', abs_nonneg T]
        · linarith [(hJ ht).2, le_abs_self T, abs_nonneg T']
      · exact (hk cover i t ht x hx j (by omega)).trans (le_max_left B E)
end PoincareMT.axa
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT
theorem u1s
    (P02 : bLV.{u})
    (P58 : bR3.{u}) :
    eOq.{u} := by
  let S := u1t P02
  refine ⟨S, u1o S, ?_⟩
  exact ⟨u1q P58 S, u1u⟩
theorem u1v :
    eOq.{u} :=
  u1s oML
    gl3
end PoincareMT
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set
open scoped Topology NNReal Manifold ContDiff Bundle
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X}
theorem pjI (hc : ap7 p) (a : ℝ≥0)
    (x z : AsymptoticCone p hc) :
    dist x (aGL hc a z) ^ 2 =
      (a : ℝ) ^ 2 * (alk hc z : ℝ) ^ 2 +
        (alk hc x : ℝ) ^ 2 - a *
          ((alk hc z : ℝ) ^ 2 +
            (alk hc x : ℝ) ^ 2 - dist x z ^ 2) := by
  obtain ⟨⟨r, u⟩, rfl⟩ := cBB hc x
  obtain ⟨⟨s, v⟩, rfl⟩ := cBB hc z
  rw [ipj, eSU,
    eSU, fkK,
    fkK]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  ring
theorem wtm (hc : ap7 p)
    (x y z : AsymptoticCone p hc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hxz : dist x z = t * dist x y) (hzy : dist z y = (1 - t) * dist x y) :
    (alk hc z : ℝ) ^ 2 =
      (1 - t) * (alk hc x : ℝ) ^ 2 +
        t * (alk hc y : ℝ) ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  obtain ⟨⟨r, u⟩, _⟩ := cBB hc x
  let o := b6C hc (0, u)
  have ho (w : AsymptoticCone p hc) : dist o w = alk hc w := by
    obtain ⟨⟨s, v⟩, rfl⟩ := cBB hc w
    rw [dist_comm, pjR, fkK]
  have hcone (a : ℝ) (ha : 0 < a) (v w : AsymptoticCone p hc) :
      dist v (aGL hc a.toNNReal w) ^ 2 =
        a ^ 2 * dist o w ^ 2 + dist o v ^ 2 -
          a * (dist o w ^ 2 + dist o v ^ 2 - dist v w ^ 2) := by
    rw [pjI, Real.coe_toNNReal _ ha.le, ho, ho]
  simpa only [ho] using wri o x y z
    (fun a => aGL hc a.toNNReal) hcone ht hxz hzy
theorem wtn (hc : ap7 p)
    (x y : AsymptoticCone p hc) (γ : ℝ → AsymptoticCone p hc)
    (hγ0 : γ 0 = x) (hγ1 : γ 1 = y)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (alk hc (γ t) : ℝ) ^ 2 =
      (1 - t) * (alk hc x : ℝ) ^ 2 +
        t * (alk hc y : ℝ) ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  apply wtm hc x y (γ t) ht
  · simpa only [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1] using hγ 0 (by simp) t ht
  · simpa only [hγ1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using
      hγ t ht 1 (by simp)
theorem jMn (hc : ap7 p)
    (x y : at4 p hc) (hxy : dist x y < 2)
    (γ : ℝ → AsymptoticCone p hc) (hγ0 : γ 0 = x.1) (hγ1 : γ 1 = y.1)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) :
    0 < Real.sqrt (1 - dist x y ^ 2 / 4) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (alk hc (γ t) : ℝ) ^ 2 =
          1 - t * (1 - t) * dist x y ^ 2 ∧
        Real.sqrt (1 - dist x y ^ 2 / 4) ≤ alk hc (γ t) := by
  have mo : 0 < 1 - dist x y ^ 2 / 4 := by
    nlinarith [dist_nonneg (x := x) (y := y)]
  refine ⟨Real.sqrt_pos.2 mo, ?_⟩
  intro t ht
  have heq := wtn hc x.1 y.1 γ hγ0 hγ1 hγ ht
  rw [x.property, y.property] at heq
  simp only [NNReal.coe_one, one_pow, mul_one] at heq
  have heq' : (alk hc (γ t) : ℝ) ^ 2 =
      1 - t * (1 - t) * dist x y ^ 2 := by
    change _ = 1 - t * (1 - t) * dist x.1 y.1 ^ 2
    linarith
  refine ⟨heq', ?_⟩
  apply (Real.sqrt_le_iff).2
  refine ⟨(alk hc (γ t)).coe_nonneg, ?_⟩
  rw [heq']
  nlinarith [mul_nonneg (sq_nonneg (t - 1 / 2)) (sq_nonneg (dist x y))]
theorem pjO (hc : ap7 p)
    (x y : at4 p hc) (hxy : dist x y < 2)
    (γ : ℝ → AsymptoticCone p hc) (hγ0 : γ 0 = x.1) (hγ1 : γ 1 = y.1)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) :
    ∃ P : Path x y, ∀ t : unitInterval,
      (P t).1 = aGL hc (alk hc (γ t))⁻¹ (γ t) := by
  have hbound := jMn hc x y hxy γ hγ0 hγ1 hγ
  have hpos (t : unitInterval) : 0 < alk hc (γ t) := by
    exact_mod_cast hbound.1.trans_le (hbound.2 t t.property).2
  have hcont : Qp (fun t : unitInterval => γ t) := by
    apply (show LipschitzWith (Real.toNNReal (dist x y)) (fun t : unitInterval => γ t) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hγ s s.property t t.property, Real.coe_toNNReal _ dist_nonneg]
    change |(s : ℝ) - t| * dist x y ≤ dist x y * |(s : ℝ) - t|
    exact le_of_eq (mul_comm _ _)
  let c : unitInterval → aLt p hc := fun t => ⟨γ t, hpos t⟩
  have bH6 : Qp c := hcont.subtype_mk hpos
  refine ⟨{
    toFun := fun t => fkI hc (c t)
    continuous_toFun := (wto hc).comp bH6
    source' := ?_
    target' := ?_ }, fun _ => rfl⟩
  · apply Subtype.ext
    change aGL hc (alk hc (γ 0))⁻¹ (γ 0) = x.1
    rw [hγ0, x.property, inv_one, c2g]
  · apply Subtype.ext
    change aGL hc (alk hc (γ 1))⁻¹ (γ 1) = y.1
    rw [hγ1, y.property, inv_one, c2g]
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qn M]
  [NoncompactSpace M] [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
theorem ws1
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∀ x y : at4 p hc, dist x y < 2 →
      ∃ γ : ℝ → AsymptoticCone p hc, γ 0 = x.1 ∧ γ 1 = y.1 ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y) ∧
        0 < Real.sqrt (1 - dist x y ^ 2 / 4) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          (alk hc (γ t) : ℝ) ^ 2 =
            1 - t * (1 - t) * dist x y ^ 2 ∧
          Real.sqrt (1 - dist x y ^ 2 / 4) ≤ alk hc (γ t)) ∧
        ∃ P : Path x y, ∀ t : unitInterval,
          (P t).1 = aGL hc (alk hc (γ t))⁻¹ (γ t) := by
  let := g.toMetricSpace
  let hc := g.a4u D hcomplete hsec p
  dsimp only
  intro x y hxy
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := g.pjQ D hcomplete hsec p x.1 y.1
  have hbound := jMn hc x y hxy γ hγ0 hγ1 hγ
  exact ⟨γ, hγ0, hγ1, hγ, hbound.1, hbound.2,
    pjO hc x y hxy γ hγ0 hγ1 hγ⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u}
  [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [CompactSpace M]
theorem vNl (g0 : RiemannianMetric n M) :
    ∃ T : ℝ, 0 < T ∧ ∃ g : ℝ → RiemannianMetric n M,
      g 0 = g0 ∧ RiemannianMetric.ahF g (Set.Ico 0 T) ∧
      ∀ (t : ℝ), t ∈ Set.Ico 0 T → ∀ (D : aO (g t))
        (x : M) (u v : Qj (𝓡 n) x),
        HasDerivWithinAt (fun s ↦ (g s).inner x u v)
          (-2 * D.e4 x u v) (Set.Ico 0 T) t := by
  exact o3d.ij9 g0
theorem o3e : o3f n M := by
  intro g0
  obtain ⟨T, hT, g, hg0, hsm, heq⟩ := vNl g0
  obtain ⟨D⟩ : Nonempty ((t : ℝ) → aO (g t)) :=
    ⟨fun t ↦ Classical.choice (ctC (g t))⟩
  obtain ⟨s, hs0, hsT⟩ := exists_between hT
  exact ⟨T, hT, {
    metric := g
    connection := D
    interval := Set.ordConnected_Ico
    nontrivial := ⟨0, ⟨le_rfl, hT⟩, s, ⟨hs0.le, hsT⟩, ne_of_lt hs0⟩
    smooth := hsm
    equation := fun t ht x u v ↦ heq t ht (D t) x u v
  }, hg0⟩
theorem vNm : cIT n M := by
  exact bY.Local.vNn
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff Bundle intervalIntegral NNReal
namespace PoincareMT.oz
open aaE aaE.aun
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
private noncomputable def y9V (K : oz 2 M)
    {τ u : ℝ} (hτ : 0 < τ) (hu : τ ≤ u)
    (path : adA K.flow 0 0 u) : adA K.flow 0 0 τ where
  curve := path.curve
  nonnegative := le_rfl
  ordered := hτ
  bhj := path.bhj
  agF s hs := path.agF s ⟨hs.1, hs.2.trans hu⟩
  continuous := path.continuous.mono (Icc_subset_Icc_right hu)
  regular := path.regular.mono (Ioo_subset_Ioo_right hu)
  a1G := path.a1G.mono_set (by
    rw [uIcc_of_le hτ.le, uIcc_of_le (hτ.le.trans hu)]
    exact Icc_subset_Icc_right hu)
theorem qgz (K : oz 2 M) (p : M) :
    MonotoneOn (fun τ => 2 * Real.sqrt τ * K.aZ9 p τ) (Ioi 0) := by
  intro τ hτ u _hu hu
  change 0 < τ at hτ
  obtain ⟨paths, α, hstart, hanti, hlim, hα0, huniform⟩ :=
    K.qgA p (hτ.trans_le hu)
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  let path := K.y9V hτ hu (paths k)
  have dEF := K.cve path (hstart k) rfl
  have hden : 0 < 2 * Real.sqrt τ := by positivity
  have hbound := (le_div_iff₀ hden).mp
    ((K.ees p (path.curve τ) τ).trans dEF)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) u)]
      aBX K.flow 0 (paths k).curve := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact K.iCs _ hs.1.le
  have hmono := intervalIntegral.integral_mono_interval (a := (0 : ℝ)) le_rfl hτ.le hu
    hnonneg (paths k).a1G
  have abf : ag4 K.flow 0 0 τ path.curve ≤
      ag4 K.flow 0 0 u (paths k).curve := hmono
  have aWT : 2 * Real.sqrt τ * K.aZ9 p τ ≤
      ag4 K.flow 0 0 τ path.curve := by
    simpa only [mul_comm] using hbound
  exact aWT.trans abf
theorem y9W (K : oz 2 M)
    (p : M) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ u : ℝ, 0 < τ → τ ≤ u → u ≤ B →
      2 * Real.sqrt u * K.aZ9 p u -
        2 * Real.sqrt τ * K.aZ9 p τ ≤ C * (u - τ) := by
  obtain ⟨L, hL, acM⟩ := K.mjY p B
  obtain ⟨S, hS, hsub⟩ := K.y9X p B L
  obtain ⟨C, hC, kq⟩ := K.y9Y hS hB
  refine ⟨Real.sqrt B * C, mul_nonneg (Real.sqrt_nonneg B) hC, ?_⟩
  intro τ u hτ hu huB
  have hu' : 0 < u := hτ.trans_le hu
  obtain ⟨q, hq, hsupport⟩ := K.y9Z p hτ
  have hqS : q ∈ S := hsub τ hτ (hu.trans huB) (by
    change aat K.flow 0 p q τ ≤ L
    rw [hq]
    exact (K.ees p p τ).trans (acM τ hτ (hu.trans huB)))
  have hR (r : ℝ) (hr : r ∈ Icc τ u) :
      (K.flow.connection (0 - r)).aF q ≤ C := by
    have htime : 0 - r ∈ Icc (-B) 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h := kq (0 - r) htime q hqS
    rw [(K.flow.connection (0 - r)).hn5 q,
      abs_abs] at h
    exact (le_abs_self _).trans h
  have hcont : Qg
      (fun r => Real.sqrt r * (K.flow.connection (0 - r)).aF q) (Icc τ u) :=
    Real.continuous_sqrt.continuousOn.mul
      ((K.flow.evc q).comp
        (continuous_const.sub continuous_id).continuousOn
        (fun r hr => show 0 - r ∈ Iic 0 from by
          exact sub_nonpos.mpr (hτ.le.trans hr.1)))
  have htail : (∫ r in τ..u,
      Real.sqrt r * (K.flow.connection (0 - r)).aF q) ≤
        (u - τ) * (Real.sqrt B * C) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hu (hcont.intervalIntegrable_of_Icc hu)
      intervalIntegrable_const (fun r hr =>
        (mul_le_mul_of_nonneg_left (hR r hr) (Real.sqrt_nonneg r)).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hr.2.trans huB)) hC))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hden : 0 < 2 * Real.sqrt u := by positivity
  have hact := (le_div_iff₀ hden).mp (hsupport u hu)
  nlinarith
theorem y90 (K : oz 2 M)
    (p : M) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ≥0, LipschitzOnWith C
      (fun τ => 2 * Real.sqrt τ * K.aZ9 p τ) (Ioc 0 B) := by
  obtain ⟨C, hC, hbound⟩ := K.y9W p hB
  refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro τ hτ u hu
  change |2 * Real.sqrt τ * K.aZ9 p τ -
      2 * Real.sqrt u * K.aZ9 p u| ≤ C * |τ - u|
  rcases le_total τ u with htu | hut
  · have hmono := K.qgz p hτ.1 hu.1 htu
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr htu)]
    nlinarith [hbound τ u hτ.1 htu hu.2]
  · have hmono := K.qgz p hu.1 hτ.1 hut
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hut)]
    exact hbound u τ hu.1 hut hτ.2
theorem y91 (K : oz 2 M)
    (p : M) : Qg (K.aZ9 p) (Ioi 0) := by
  have afT : Qg
      (fun τ => 2 * Real.sqrt τ * K.aZ9 p τ) (Ioi 0) := by
    intro τ hτ
    change 0 < τ at hτ
    obtain ⟨C, hC⟩ := K.y90 p (by linarith : 0 < τ + 1)
    exact (hC.continuousOn.continuousAt
      (Ioc_mem_nhds hτ (by linarith : τ < τ + 1))).continuousWithinAt
  have hquot := afT.div (continuous_const.mul Real.continuous_sqrt).continuousOn
    (fun τ hτ => show 2 * Real.sqrt τ ≠ 0 by
      change 0 < τ at hτ
      positivity)
  apply hquot.congr
  intro τ hτ
  change 0 < τ at hτ
  exact (mul_div_cancel_left₀ (K.aZ9 p τ)
    (show 2 * Real.sqrt τ ≠ 0 by positivity)).symm
end PoincareMT.oz
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem cUd {J : Set ℝ} {T s : ℝ}
    (ht : T - s ^ 2 ∈ interior J) :
    s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J) :=
  mem_interior_iff_mem_nhds.mpr
    ((continuous_const.sub (continuous_id.pow 2)).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp ht))
noncomputable def oX (x : M) (v : Qa ℝ (Fin n))
    (y : M) : Qj (𝓡 n) y :=
  (trivializationAt (Qa ℝ (Fin n)) (Qj (𝓡 n)) x).symmL ℝ y v
theorem aXO (x : M) (v : Qa ℝ (Fin n)) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y (oX x v y))
      (chartAt (Qa ℝ (Fin n)) x).source := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qj (𝓡 n)) x
  have hmap : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : M ↦ (y, v)) e.baseSet := contMDiffOn_id.prodMk contMDiffOn_const
  apply (e.contMDiffOn_symm.comp hmap (fun y hy ↦ e.mem_target.mpr hy)).congr
  intro y hy
  rw [show oX x v y = e.symm y v from Bundle.Trivialization.symmL_apply e hy v]
  exact e.mk_symm hy v
theorem qgP (x : M) (γ : ℝ → M)
    (v : ℝ → Qa ℝ (Fin n)) (I : Set ℝ)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (hv : Qt ℝ ∞ v I)
    (lC : ∀ s ∈ I, γ s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    Qf 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (γ s) (oX x (v s) (γ s))) I := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qj (𝓡 n)) x
  have hm : Qf 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (γ s, v s)) I := hγ.prodMk hv.contMDiffOn
  apply (e.contMDiffOn_symm.comp hm (fun s hs ↦ e.mem_target.mpr (lC s hs))).congr
  intro s hs
  rw [show oX x (v s) (γ s) = e.symm (γ s) (v s) from
    Bundle.Trivialization.symmL_apply e (lC s hs) (v s)]
  exact e.mk_symm (lC s hs) (v s)
theorem ii8 {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qa ℝ (Fin n)) :
    oX x v y = VectorField.mpullback (𝓡 n) (𝓡 n)
      (extChartAt (𝓡 n) x) (fun _ ↦ v) y := by
  symm
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  apply (isInvertible_mfderiv_extChartAt (I := 𝓡 n) hy').inverse_apply_eq.mpr
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt (Qa ℝ (Fin n)) (Qj (𝓡 n)) x) hy v).symm
theorem dbP {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) :
    VectorField.mlieBracket (𝓡 n) (oX x v) (oX x w) y = 0 := by
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  let : Qd (𝓡 n) (minSmoothness ℝ 2) M := IsManifold.of_le htwo
  have heq (z : Qa ℝ (Fin n)) : oX x z =ᶠ[𝓝 y]
      VectorField.mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) (fun _ ↦ z) := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy] with p hp
    exact ii8 hp z
  rw [(heq v).mlieBracket_vectorField_eq (heq w)]
  have hconst (z : Qa ℝ (Fin n)) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt
      (𝕜 := ℝ) (V := fun _ ↦ z) (x := extChartAt (𝓡 n) x y) (n := (1 : ℕ∞ω))).mpr
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have lC : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) x) y :=
    contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hy
  rw [← VectorField.mpullback_mlieBracket (hconst v) (hconst w)
    lC htwo]
  have hzero : VectorField.mlieBracket (𝓡 n)
      (fun _ : Qa ℝ (Fin n) ↦ v) (fun _ : Qa ℝ (Fin n) ↦ w) = 0 := by
    funext q
    change VectorField.mlieBracketWithin (𝓡 n) (fun _ ↦ v) (fun _ ↦ w) univ q = 0
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    simp [VectorField.lieBracketWithin]
  rw [hzero, VectorField.mpullback_zero]
  rfl
theorem f1x {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qa ℝ (Fin n)) :
    oX x v y = mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
      (extChartAt (𝓡 n) x y) v := by
  unfold oX
  rw [TangentBundle.symmL_trivializationAt hy]
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rfl
theorem dGg {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) f y)
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x y) v =
      mvfderiv (𝓡 n) f y (oX x v y) := by
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hinv : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm (e y) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x _ htarget).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget)
  have h := mvfderiv_comp_apply_of_eq (e y) hf (hinv.mdifferentiableAt (by simp))
    (e.left_inv hy') v
  change mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (f ∘ e.symm) (e y) v =
    mvfderiv (𝓡 n) f y (mfderiv (𝓡 n) (𝓡 n) e.symm (e y) v) at h
  rw [mfderiv_eq_fderiv, ← f1x hy v] at h
  exact h
theorem gMc {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) (v w : Qa ℝ (Fin n)) :
    Qm (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w)
      (4 * s * (F.connection (T - s ^ 2)).e4 y (oX x v y) (oX x w y)) s := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have heq : (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w) =
      (fun r ↦ (F.metric (T - r ^ 2)).inner y (oX x v y) (oX x w y)) := by
    funext r
    unfold ac9
    rw [(extChartAt (𝓡 n) x).left_inv hy', cCW _ hy]
    rfl
  rw [heq]
  have aoC := (F.equation (T - s ^ 2) (interior_subset ht) y
    (oX x v y) (oX x w y)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have htime : Qm (fun r : ℝ ↦ T - r ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub T
  convert aoC.comp s htime using 1 <;> first | rfl | ring
end PoincareMT.aaE.Variation.Geometry
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem j18 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Qx t)
    (htime : ∀ s ∈ Icc (t 0) (t (Fin.last m)), T - s ^ 2 ∈ J)
    (aoS : Qg
      (fun z : ℝ × M => 2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2)
      (Icc (t 0) (t (Fin.last m)) ×ˢ univ))
    (γ : ℝ → M) (hγ : Qg γ (Icc (t 0) (t (Fin.last m))))
    (hreg : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo (t 0) (t (Fin.last m))))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    Qu (axb F T γ) volume (t 0) (t (Fin.last m)) ∧
      (∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)) =
        ∫ s in t 0..t (Fin.last m), axb F T γ s := by
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last m)) :=
    Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  have a2v (i : Fin m) :
      Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo (t i.castSucc) (t i.succ)) :=
    hreg.mono (Ioo_subset_Ioo (ht (Fin.zero_le _)) (ht (Fin.le_last _)))
  have hv (i : Fin m) :
      (w i : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
        deriv ((extChartAt (𝓡 n) (x i)) ∘ γ) := by
    filter_upwards [mb7 (acW i)
      ((extChartAt (𝓡 n) (x i)) ∘ γ) (w i) (anz i)] with s hs
    exact hs.deriv.symm
  have hV (i : Fin m) : Qg
      (fun s => 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s))
      (Icc (t i.castSucc) (t i.succ)) :=
    (aoS.comp (continuousOn_id.prodMk hγ) (fun s hs => ⟨hs, mem_univ _⟩)).mono (hsub i)
  have hint (i : Fin m) :
      Qu (axb F T γ) volume (t i.castSucc) (t i.succ) :=
    gKU F T (acW i) (x i) γ (hγ.mono (hsub i)) (a2v i)
      (hsrc i) (fun s hs => htime s (hsub i hs)) (hV i) (w i) (hv i)
  obtain ⟨ahv, hsum⟩ := dd7 t (axb F T γ) hint
  refine ⟨ahv, ?_⟩
  calc
    _ = ∑ i : Fin m, ∫ s in t i.castSucc..t i.succ, axb F T γ s := by
      apply Finset.sum_congr rfl
      intro i _
      exact eWB F T (acW i) (x i) γ (a2v i) (hsrc i)
        (hV i) (hint i) (w i) (hv i)
    _ = _ := hsum
end PoincareMT.aaE.aun
namespace PoincareMT.oz
open aaE.aun
variable {M : Type*} [MetricSpace M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qi M] [Ql M] [SecondCountableTopology M] [Qn M]
theorem zaf (K : oz 2 M)
    {τ : ℝ} (hτ : 0 < τ) {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Qx t)
    (hta : t 0 = 0) (htb : t (Fin.last m) = Real.sqrt τ)
    (γ : ℝ → M) (hγ : Qg γ (Icc 0 (Real.sqrt τ)))
    (hreg : Qf (𝓘(ℝ, ℝ)) (𝓡 2) 1 γ (Ioo 0 (Real.sqrt τ)))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qa ℝ (Fin 2)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 2) (x i) (γ s) = extChartAt (𝓡 2) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r)
    (hmin : (∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      2 * Real.sqrt τ * K.aZ9 (γ 0) τ) :
    ∃ p : adA K.flow 0 0 τ,
      (∀ s, p.curve s = γ (Real.sqrt s)) ∧
      ag4 K.flow 0 0 τ p.curve =
        2 * Real.sqrt τ * K.aZ9 (γ 0) τ ∧
      ∀ q : adA K.flow 0 0 τ, q.curve 0 = γ 0 →
        ag4 K.flow 0 0 τ p.curve ≤ ag4 K.flow 0 0 τ q.curve := by
  have htime (s : ℝ) (_hs : s ∈ Icc (t 0) (t (Fin.last m))) :
      0 - s ^ 2 ∈ Iic (0 : ℝ) := sub_nonpos.mpr (sq_nonneg s)
  have aQh : Qg (fun z : ℝ × M =>
      2 * z.1 ^ 2 * (K.flow.connection (0 - z.1 ^ 2)).aF z.2)
      (Icc (t 0) (t (Fin.last m)) ×ˢ univ) := by
    rw [hta, htb]
    exact K.eed le_rfl (Real.sqrt_nonneg τ) univ
  obtain ⟨hint, hact⟩ := j18 K.flow 0 t ht htime aQh
    γ (by simpa only [hta, htb] using hγ) (by simpa only [hta, htb] using hreg)
    x hsrc w anz
  have wL (r : ℝ) (hr : r ∈ Icc 0 τ) : 0 - r ∈ Iic (0 : ℝ) := sub_nonpos.mpr hr.1
  let p := dFj K.flow 0 0 τ le_rfl hτ (by simp) wL γ
    (by simpa only [Real.sqrt_zero] using hγ)
    (by simpa only [Real.sqrt_zero] using hreg)
    (by simpa only [hta, htb, Real.sqrt_zero] using hint)
  have foZ : ag4 K.flow 0 0 τ p.curve =
      ∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i) := by
    rw [fnH]
    simpa only [hta, htb, Real.sqrt_zero] using hact.symm
  have hbound (q : adA K.flow 0 0 τ) (hq : q.curve 0 = γ 0) :
      2 * Real.sqrt τ * K.aZ9 (γ 0) τ ≤
        ag4 K.flow 0 0 τ q.curve := by
    have hle := (K.ees (γ 0) (q.curve τ) τ).trans
      (K.cve q hq rfl)
    simpa only [mul_comm] using (le_div_iff₀ (show 0 < 2 * Real.sqrt τ by positivity)).mp hle
  have hpa : p.curve 0 = γ 0 := by change γ (Real.sqrt 0) = γ 0; rw [Real.sqrt_zero]
  have heq := le_antisymm (foZ.trans_le hmin) (hbound p hpa)
  exact ⟨p, fun _ => rfl, heq, fun q hq => heq.le.trans (hbound q hq)⟩
end PoincareMT.oz
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe uM
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type uM} [MetricSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable local instance : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qk ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def deB {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (a b : ℝ) (γ : ℝ → M) (w : aKq (Qa ℝ (Fin n)) a b) : Prop :=
  ∀ (ξ : ℝ → M), Qg ξ (Icc a b) → ξ a = γ a → ξ b = γ b →
    MapsTo ξ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source →
    ∀ v : aKq (Qa ℝ (Fin n)) a b,
      (∀ s ∈ Icc a b, extChartAt (𝓡 n) x (ξ s) = extChartAt (𝓡 n) x (ξ a) +
        ∫ r in a..s, v r) →
      a9q F T x a b γ w ≤ a9q F T x a b ξ v
set_option maxHeartbeats 800000 in
theorem iEN {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    (aoS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)) {a b : ℝ} (hab : a < b)
    (x : M) (γ : ℝ → M) (hγ : Qg γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J))
    (w : aKq (Qa ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (hmin : deB F T x a b γ w)
    (η ν : ℝ → Qa ℝ (Fin n))
    (hη : Qg η (Icc a b)) (hν : Qg ν (Icc a b))
    (hd : ∀ s ∈ Ioo a b, Qm η (ν s) s)
    (hηa : η a = 0) (hηb : η b = 0) :
    (∫ s in a..b,
      aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (γ s))
          (η s) (w s) (w s) / 2 +
        ac9 F T x (s, extChartAt (𝓡 n) x (γ s)) (w s) (ν s) +
        aAB (ay9 F T x) (s, extChartAt (𝓡 n) x (γ s)) (η s)) = 0 := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qa ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qg u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  obtain ⟨K, hK, hKt, huK, δ, hδ, hδ1, hδK⟩ :=
    iBj x γ hγ hsrc η hη
  obtain ⟨C, hC, hcoeff⟩ := mjm F T aoS x K hK hKt htime
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  obtain ⟨D₂, hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hν
  let D := |D₁| + |D₂|
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdir : ∀ s ∈ Icc a b, ‖η s‖ ≤ D ∧ ‖ν s‖ ≤ D := by
    intro s hs
    have h₁ := hD₁ s hs
    have h₂ := hD₂ s hs
    dsimp only [D]
    constructor <;> linarith [le_abs_self D₁, le_abs_self D₂, abs_nonneg D₁, abs_nonneg D₂]
  have hsub : Icc a b ×ˢ K ⊆ aVU F T x :=
    fun z hz ↦ ⟨htime z.1 hz.1, hKt hz.2⟩
  have hG := bhO F T x
  have hV := cKA F T aoS x
  have hDG := cT5 (aTO F T x) _ hG
  have hDV := cT5 (aTO F T x) _ hV
  let f : ℝ → ℝ := fun ε ↦ ∫ s in a..b,
    ac9 F T x (s, u s + ε • η s) (w s + ε • ν s) (w s + ε • ν s) / 2 +
      ay9 F T x (s, u s + ε • η s)
  have hf := (iBl hab.le hδ hδ1 hC hD K u w η ν hu
    (Lp.memLp w) hη hν
    (fun s v ↦ ac9 F T x (s, v))
    (fun s v ↦ ay9 F T x (s, v))
    (fun s v ↦ aAB (ac9 F T x) (s, v))
    (fun s v ↦ aAB (ay9 F T x) (s, v))
    (hG.continuousOn.mono hsub) (hV.continuousOn.mono hsub)
    (hDG.mono hsub) (hDV.mono hsub)
    (fun ε hε s hs ↦ hδK ε (abs_lt.mpr hε) hs)
    (fun s hs v hv ↦ bPA (aTO F T x) _ hG
      (hsub ⟨hs, hv⟩))
    (fun s hs v hv ↦ bPA (aTO F T x) _ hV
      (hsub ⟨hs, hv⟩))
    (fun s hs v hv ↦ eXr F T x (hsub ⟨hs, hv⟩))
    hcoeff hdir).2
  have mjn : MemLp ν 2 (volume.restrict (Icc a b)) :=
    (bJE hν).mono_exponent le_top
  have hbase : a9q F T x a b γ w = f 0 := by
    have h := iER F T aoS hab.le x γ hγ hsrc
      (fun s hs ↦ show s ∈ ((fun r : ℝ => T - r ^ 2) ⁻¹' J) from
        interior_subset (htime s hs)) u
      (fun s hs ↦ (e.left_inv (aG9 hs)).symm) w w Filter.EventuallyEq.rfl
    simpa only [f, zero_smul, add_zero] using h
  have hlocal : IsLocalMin f 0 := by
    have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
    filter_upwards [hnhds] with ε hε
    have htarget : MapsTo (fun s ↦ e (γ s) + ε • η s) (Icc a b) e.target :=
      fun s hs ↦ hKt (hδK ε (abs_lt.mpr hε) hs)
    obtain ⟨ξ, v, hξ, hξa, hξb, bQm, mjo, hv, _, mjp⟩ :=
      iBk hab.le x γ hγ hsrc w hw η ν hη hd mjn hηa hηb ε htarget
    have afT := iER F T aoS hab.le x ξ hξ bQm
      (fun s hs ↦ show s ∈ ((fun r : ℝ => T - r ^ 2) ⁻¹' J) from
        interior_subset (htime s hs)) (fun s ↦ u s + ε • η s)
      (fun s _ ↦ mjo s) v (fun s ↦ w s + ε • ν s) hv
    change a9q F T x a b ξ v = f ε at afT
    rw [← hbase, ← afT]
    exact hmin ξ hξ hξa hξb bQm v mjp
  exact hlocal.hasDerivAt_eq_zero hf
set_option maxHeartbeats 800000 in
theorem j2b {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    (aoS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)) {a b : ℝ} (hab : a < b)
    (x : M) (γ : ℝ → M) (hγ : Qg γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J))
    (w : aKq (Qa ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (hmin : deB F T x a b γ w) :
    Qt ℝ 1 ((extChartAt (𝓡 n) x) ∘ γ) (Icc a b) := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qa ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qg u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  have hpair : Qg (fun s ↦ (s, u s)) (Icc a b) := continuousOn_id.prodMk hu
  have hdom : MapsTo (fun s ↦ (s, u s)) (Icc a b) (aVU F T x) :=
    fun s hs ↦ ⟨htime s hs, e.map_source (aG9 hs)⟩
  let G := fun s ↦ ac9 F T x (s, u s)
  let DG := fun s ↦ aAB (ac9 F T x) (s, u s)
  let DV := fun s ↦ aAB (ay9 F T x) (s, u s)
  have hG : Qg G (Icc a b) :=
    (bhO F T x).continuousOn.comp hpair hdom
  have hDG : Qg DG (Icc a b) :=
    (cT5 (aTO F T x) _
      (bhO F T x)).comp hpair hdom
  have hDV : Qg DV (Icc a b) :=
    (cT5 (aTO F T x) _
      (cKA F T aoS x)).comp hpair hdom
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hDG
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hDV
  let C := |C₀| + |C₁| + |C₂|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ s ∈ Icc a b, ‖G s‖ ≤ C ∧ ‖DG s‖ ≤ C ∧ ‖DV s‖ ≤ C := by
    intro s hs
    have h₀ := hC₀ s hs
    have h₁ := hC₁ s hs
    have h₂ := hC₂ s hs
    dsimp only [C]
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [le_abs_self C₀, le_abs_self C₁, le_abs_self C₂,
        abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂]
  let A := fun s ↦ aGl F T x (s, u s)
  let B := fun s ↦ Ring.inverse (A s)
  let Q := fun s ↦ aQC (DG s) (DV s) (w s)
  have hA : Qg A (Icc a b) :=
    (iEP F T x).continuousOn.comp hpair hdom
  have hB : Qg B (Icc a b) :=
    (iEM F T x).continuousOn.comp hpair hdom
  have hinv : ∀ s ∈ Icc a b, ∀ v : Qa ℝ (Fin n), B s (A s v) = v :=
    fun s hs v ↦ cyC _ (f1F F T x (hdom hs)) v
  have boN (s : ℝ) : A s (w s) = aPc (G s) (w s) := rfl
  obtain ⟨hP, hQ⟩ := eQV hab.le hC w (Lp.memLp w)
    G DG DV hG hDG hDV hbound
  have aaj : ∀ φ : ℝ → ℝ, Qo ℝ ∞ φ → Qw φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • A s (w s)) =
        -(∫ s in a..b, φ s • Q s) := by
    intro φ hφ _ fiO
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha ↦ (lt_irrefl a) (fiO ha).1)
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb ↦ (lt_irrefl b) (fiO hb).2)
    have aX7 (z : Qa ℝ (Fin n)) :
        (∫ s in a..b, DG s (φ s • z) (w s) (w s) / 2 +
          G s (w s) (deriv φ s • z) + DV s (φ s • z)) = 0 := by
      apply iEN F T aoS hab x γ hγ hsrc htime w hw hmin
        (fun s ↦ φ s • z) (fun s ↦ deriv φ s • z)
        (hφ.continuous.continuousOn.smul continuousOn_const)
        ((hφ.continuous_deriv (by simp)).continuousOn.smul continuousOn_const)
      · intro s _
        exact ((hφ.differentiable (by simp)) s).hasDerivAt.smul_const z
      · simp only [hφa, zero_smul]
      · simp only [hφb, zero_smul]
    exact (iBm hab.le hC w (Lp.memLp w)
      G DG DV hG hDG hDV hbound φ hφ aX7).2.2
  obtain ⟨c, q, _, _, _, _, _, _, hreg⟩ := iBn hab u w hw A B hA hB hinv
    Q hQ hP aaj
  exact hreg
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [Qi M] [Ql M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [CompactSpace M] [SimplyConnectedSpace M]
  {N : aPs (M := M)}
theorem uZQ
    (G56 : jzz.{u})
    (G54 : dBp.{u})
    (G55 : eOt.{u})
    (G : b5S N)
    (L : bIG G.certificate.flow) :
    Nonempty {P : dBn (cHZ G).flow L //
      l6j G54 G55 P} :=
  G56.pUn G54 G55 N G L
end PoincareMT
end
section
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xAX (P : kD.{u})
    {tau R K rho a b : ℝ} (kB : 0 < tau) (hK : 0 < K)
    (jD : 0 < rho) (atx : 2 * rho < R) (ha : 0 < a) (hb : 0 ≤ b)
    (Z : ℕ → ℝ) (j : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {M : Type u} [Qb M] [Qc E M]
      [Qd (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-tau) 0))
        (dQ : Qq (𝓡 3) (𝓡 3) E M ∞),
      dQ.source = Metric.ball 0 R →
      (∀ s ∈ Icc (-tau) 0, ∀ y ∈ dQ '' Metric.ball 0 R,
        (F.connection s).iQ y ≤ K) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
        a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 dQ x v v ∧
          (F.metric 0).c7 dQ x v v ≤ b * ‖v‖ ^ 2) →
      ∀ x ∈ Metric.closedBall (0 : E) rho,
      (∀ k ≤ j, ‖iteratedFDeriv ℝ k ((F.metric 0).c7 dQ) x‖ ≤ Z k) →
      ∀ s ∈ Icc (-(tau / 2)) 0, ∀ t ∈ Icc (-(tau / 2)) 0,
        ‖iteratedFDeriv ℝ j ((F.metric t).c7 dQ) x -
          iteratedFDeriv ℝ j ((F.metric s).c7 dQ) x‖ ≤ L * |t - s| := by
  classical
  let lower := a * Real.exp (-54 * K * tau)
  let upper := b * Real.exp (54 * K * tau)
  have jG : 0 < lower := mul_pos ha (Real.exp_pos _)
  have j4 : 0 ≤ upper := mul_nonneg hb (Real.exp_pos _).le
  have hsub : Icc (-(tau / 2)) 0 ⊆ Icc (-tau) 0 := by
    intro s hs
    exact ⟨by linarith only [hs.1, kB], hs.2⟩
  have htwo : Metric.closedBall (0 : E) rho ⊆ Metric.closedBall 0 (2 * rho) :=
    Metric.closedBall_subset_closedBall (by linarith only [jD])
  have o9 : Metric.closedBall (0 : E) rho ⊆ Metric.ball 0 (3 * rho / 2) :=
    Metric.closedBall_subset_ball (by linarith only [jD])
  cases j with
  | zero =>
    refine ⟨2 * (3 : ℝ) ^ 3 * K * upper, by positivity, ?_⟩
    intro M _ _ _ _ _ F dQ hsource z8 yP x hx _hjets s hs t ht
    have hsmooth : Qf (𝓡 3) (𝓡 3) ∞ dQ (Metric.ball 0 (2 * rho)) := by
      apply dQ.contMDiffOn.mono
      rw [hsource]
      exact Metric.ball_subset_ball atx.le
    have d7 : ∀ v ∈ Icc (-tau) 0, ∀ y ∈ Metric.ball (0 : E) (2 * rho), ∀ w,
        (F.metric v).c7 dQ y w w ≤ upper * ‖w‖ ^ 2 := by
      intro v hv y hy w
      exact (fXT kB hK.le atx F dQ z8
        yP hv (Metric.ball_subset_closedBall hy) w).2
    have kq : ∀ v ∈ Icc (-tau) 0, ∀ y ∈ Metric.ball (0 : E) (2 * rho),
        (F.connection v).iQ (dQ y) ≤ K := by
      intro v hv y hy
      exact z8 v hv _ ⟨y, Metric.ball_subset_ball atx.le hy, rfl⟩
    have h := rH.pqK
      (by linarith only [kB] : -tau < 0) j4 hK.le F Metric.isOpen_ball
      hsmooth d7 kq x (Metric.closedBall_subset_ball (by linarith only [jD]) hx)
    exact h.2 s (hsub hs) t (hsub ht)
  | succ q =>
    choose lZU lZV acn using
      fun k => pJG P (b := b) kB hK jD atx ha k
    obtain ⟨B, hB, hbounded⟩ := xGc P kB hK jD atx ha hb Z (q + 1)
    let A := max B 1
    have hA : 1 ≤ A := le_max_right _ _
    obtain ⟨C, hC, aoC⟩ := aaI.c0V
      3 q lZU lZV jG j4 A hA
    refine ⟨C * (1 + B), by positivity, ?_⟩
    intro M _ _ _ _ _ F dQ hsource z8 yP x hx qO
    have hsmooth : Qf (𝓡 3) (𝓡 3) ∞ dQ (Metric.ball 0 R) := by
      simpa only [hsource] using dQ.contMDiffOn
    have dDx : ∀ y ∈ Metric.ball 0 R,
        (mfderiv (𝓡 3) (𝓡 3) dQ y).IsInvertible := by
      intro y hy
      exact ⟨(dQ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (hsource.symm ▸ hy)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hnorm := hbounded F dQ hsource z8 yP x hx qO
    let f := fun t => iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 dQ) x
    have hxR : x ∈ Metric.ball 0 R := Metric.closedBall_subset_ball atx (htwo hx)
    have hf : Qt ℝ 1 f (Icc (-tau) 0) :=
      (rH.fUW (by linarith only [kB] : -tau < 0)
        F Metric.isOpen_ball hsmooth (q + 1) hxR).of_le (by simp)
    apply rH.lLn
      (by linarith only [kB] : -(tau / 2) < 0) (hf.mono hsub)
    intro t ht
    let G := rH.flz (by linarith only [kB] : -tau < 0) F
    have beh : t ∈ Icc (-(tau / 2)) 0 := Ioo_subset_Icc_self ht
    have htG : t ∈ Ioo (-tau) 0 := ⟨by linarith only [ht.1, kB], ht.2⟩
    have apU := aoC G isOpen_Ioo Metric.isOpen_ball hsmooth dDx htG hxR
      (fun v => (fXT kB hK.le atx F dQ z8
        yP (hsub beh) (htwo hx) v).1)
      (fun v => (fXT kB hK.le atx F dQ z8
        yP (hsub beh) (htwo hx) v).2)
      (fun k _ => acn k F dQ hsource z8 yP t beh x (o9 hx))
      (fun k hk hkq => (hnorm t beh k (hkq.trans (Nat.le_succ q))).trans
        ((le_max_left B 1).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hA hk)))
    exact apU.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hnorm t beh (q + 1) le_rfl)) hC)
end PoincareMT.je
end
section
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
open M36 rH M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilinear" => E →L[ℝ] E →L[ℝ] ℝ
private theorem lZM (m : ℕ) (u : ℝ) :
    iteratedFDeriv ℝ m (apG u) 0 =
      (1 - u) • iteratedFDeriv ℝ m asv 0 +
        u • iteratedFDeriv ℝ m
          (fun _ : E => ahr.smulRight ahr) 0 := by
  have oq := cmW.contDiffAt (x := (0 : E))
  have hconstant : Qs ℝ ∞
      (fun _ : E => ahr.smulRight ahr) 0 :=
    contDiffAt_const
  change iteratedFDeriv ℝ m (fun x => (1 - u) • asv x +
    u • ahr.smulRight ahr) 0 = _
  rw [fun_iteratedFDeriv_add_apply
    ((oq.const_smul (1 - u)).of_le (by exact_mod_cast le_top))
    ((hconstant.const_smul u).of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (oq.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hconstant.of_le (by exact_mod_cast le_top))]
theorem pJz (m : ℕ) :
    ∃ Z L : ℝ, 0 ≤ Z ∧ 0 ≤ L ∧
      (∀ u ∈ Icc (-1 : ℝ) 0,
        ‖iteratedFDeriv ℝ m (apG u) (0 : E)‖ ≤ Z) ∧
      ∀ u v : ℝ,
        ‖iteratedFDeriv ℝ m (apG u) (0 : E) -
          iteratedFDeriv ℝ m (apG v) (0 : E)‖ ≤ L * |u - v| := by
  let A := iteratedFDeriv ℝ m asv (0 : E)
  let B := iteratedFDeriv ℝ m
    (fun _ : E => ahr.smulRight ahr) 0
  refine ⟨2 * ‖A‖ + ‖B‖, ‖A‖ + ‖B‖, by positivity, by positivity, ?_, ?_⟩
  · intro u hu
    rw [lZM]
    have xg : |1 - u| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hu.1, hu.2]
    have htime : |u| ≤ 1 := by rw [abs_le]; exact ⟨hu.1, hu.2.trans (by norm_num)⟩
    calc
      _ ≤ ‖(1 - u) • A‖ + ‖u • B‖ := norm_add_le _ _
      _ = |1 - u| * ‖A‖ + |u| * ‖B‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 * ‖A‖ + 1 * ‖B‖ := add_le_add
        (mul_le_mul_of_nonneg_right xg (norm_nonneg _))
        (mul_le_mul_of_nonneg_right htime (norm_nonneg _))
      _ = _ := by rw [one_mul]
  · intro u v
    rw [lZM, lZM]
    have heq : (1 - u) • A + u • B - ((1 - v) • A + v • B) =
        (u - v) • (B - A) := by module
    rw [heq, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |u - v| * (‖B‖ + ‖A‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
      _ = _ := by ring
theorem xAW (m : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ {epsilon u : ℝ}, 0 < epsilon → epsilon ≤ 1 / 2 →
      u ∈ Icc (-1 : ℝ) 0 → ∀ {B : abl},
      acF epsilon u B → m ≤ ⌊epsilon⁻¹⌋₊ →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ‖iteratedFDeriv ℝ m (amj B z.1 z.2) (0 : E)‖ ≤ Z := by
  obtain ⟨C, hC, yJ⟩ := gHI m
  obtain ⟨Z, _L, hZ, _hL, oq, _hmodulus⟩ := pJz m
  refine ⟨C + Z, by positivity, ?_⟩
  intro epsilon u hepsilon cQ hu B lZ horder z hz
  have zL := yJ hepsilon hu lZ horder z hz
  have hB := gFb lZ z hz
  have hM := (b2f u).contDiffAt (x := (0 : E))
  rw [fun_iteratedFDeriv_sub_apply (hB.of_le (by exact_mod_cast le_top))
    (hM.of_le (by exact_mod_cast le_top))] at zL
  apply (norm_le_norm_sub_add _ _).trans
  exact add_le_add (zL.trans (by nlinarith only [hC, cQ])) (oq u hu)
end PoincareMT.je
end
section
set_option maxSynthPendingDepth 16
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.Proofs.je
open M36 rH M45 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem lXA {epsilon t : ℝ} (hepsilon : 0 < epsilon)
    (ht : t ∈ Icc (-1 : ℝ) 0) {B : abl}
    (hB : acF epsilon t B) (z : e8)
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ‖amj B z.1 z.2 0 - apG t 0‖ ≤
      36 * epsilon := by
  let B0 := b2e t B
  let V (i j : Fin 3) : E →L[ℝ] E →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).smulRight
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j))
  have hV (i j : Fin 3) : ‖V i j‖ = 1 := by simp [V]
  have hterm (i j : Fin 3) :
      ‖a4B B0 z.1 z.2 0 ![i, j] 0 • V i j‖ ≤ 4 * epsilon := by
    rw [norm_smul, hV, mul_one]
    simpa only [Nat.add_zero, pow_two, show (2 : ℝ) * 2 = 4 by norm_num] using
      pHB                                                       hepsilon.le ht hB (Nat.zero_le _) z hz ![i, j]
  have heq : (fun p => amj B z.1 z.2 p - apG t p) =
      fun p => ∑ i, ∑ j, a4B B0 z.1 z.2 0 ![i, j] p • V i j := by
    rw [← jOG, dDw]
    rfl
  rw [congrFun heq 0]
  calc
    _ ≤ ∑ i : Fin 3, ‖∑ j : Fin 3,
        a4B B0 z.1 z.2 0 ![i, j] 0 • V i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
        ‖a4B B0 z.1 z.2 0 ![i, j] 0 • V i j‖ :=
      Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 4 * epsilon :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp; ring
theorem pHC {epsilon t : ℝ} (hepsilon : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 200) (ht : t ∈ Icc (-1 : ℝ) 0)
    {B : abl} (hB : acF epsilon t B)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ amj B z.1 z.2 0 v v := by
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v)
    dcO
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have oq : ‖v‖ ^ 2 ≤ apG t 0 v v := by
    rw [eTK]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    nlinarith [ht.2]
  have zL : |amj B z.1 z.2 0 v v -
      apG t 0 v v| ≤ 36 * epsilon * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖amj B z.1 z.2 0 - apG t 0‖ *
          ‖v‖ * ‖v‖ :=
        (amj B z.1 z.2 0 - apG t 0).le_opNorm₂ v v
      _ ≤ (36 * epsilon) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (lXA hepsilon ht hB z hz) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  have hlo := (abs_le.mp zL).1
  have aEn : 36 * epsilon ≤ 1 / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right aEn (sq_nonneg ‖v‖)]
theorem xvD :
    ∃ H : ℝ, 0 < H ∧ ∀ {epsilon t : ℝ}, 0 < epsilon → epsilon ≤ 1 / 200 →
      t ∈ Icc (-1 : ℝ) 0 → ∀ {B : abl},
      acF epsilon t B → ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ‖aax (amj B z.1 z.2) 0‖ ≤ H := by
  choose A hA aUl using fun j : Fin 3 => gHI j
  let A0 : ℝ := ∑ j : Fin 3, A j
  have hA0 : 0 ≤ A0 := Finset.sum_nonneg fun j _ => (hA j).le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (lLN.continuousOn :
      Qg bv9 (Icc (-1 : ℝ) 0))
  refine ⟨A0 + |C| + 1, by positivity, ?_⟩
  intro epsilon t hepsilon cQ ht B hB z hz
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    rw [inv_eq_one_div, le_div_iff₀ hepsilon]
    linarith
  let G := amj B z.1 z.2
  let D := fun p => G p - apG t p
  have hG : Qs ℝ ∞ G 0 := gFb hB z hz
  have hD : Qs ℝ ∞ D 0 :=
    hG.sub (b2f t).contDiffAt
  have qO (j : ℕ) (hj : j ≤ 2) : ‖iteratedFDeriv ℝ j D 0‖ ≤ A0 := by
    let k : Fin 3 := ⟨j, by omega⟩
    calc
      _ ≤ A k * epsilon := aUl k hepsilon ht hB (hj.trans horder) z hz
      _ ≤ A k := by nlinarith [hA k]
      _ ≤ A0 := Finset.single_le_sum (fun l _ => (hA l).le) (Finset.mem_univ k)
  have nQ := jN6 (m := 0) hD qO
  rw [norm_iteratedFDeriv_zero] at nQ
  have heq : aax D 0 = aax G 0 - bv9 t :=
    ewb hG (b2f t).contDiffAt
  rw [heq] at nQ
  calc
    _ ≤ ‖aax G 0 - bv9 t‖ +
        ‖bv9 t‖ := norm_le_norm_sub_add _ _
    _ ≤ A0 + C := add_le_add nQ (hC t ht)
    _ ≤ A0 + |C| + 1 := by linarith [le_abs_self C]
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  (e : rJ F C origin scale I U)
  (hU : IsOpen U) (hzero : 0 ∈ I) (V : Set C.carrier) (hVU : V ⊆ U)
noncomputable def iwa :
    rJ F (F.slice (origin + 0 / scale)) (origin + 0 / scale)
      scale I (e.forward 0 hzero '' V) := by
  let chart := rH.aWD e hU 0 hzero
  have lB : ∀ s ∈ I, (origin + 0 / scale) + s / scale = origin + id s / scale := by
    intro s _hs
    simp only [zero_div, add_zero, id_eq]
  let shifted := bm9 e e.iO e.aJd id
    (fun _ hs => hs) (fun _ _ _ _ hst => hst) lB
  have hsource : e.forward 0 hzero '' V ⊆ chart.target := image_mono hVU
  have hmaps : MapsTo chart.symm (e.forward 0 hzero '' V) U :=
    fun _ hx => chart.map_target (hsource hx)
  exact eU0 shifted chart.symm (e.forward 0 hzero '' V) hsource hmaps
theorem xxw (h : 0 ∈ I)
    (x : (F.slice (origin + 0 / scale)).carrier) (hx : x ∈ e.forward 0 hzero '' V) :
    HEq ((iwa e hU hzero V hVU).forward 0 h x) x := by
  let chart := rH.aWD e hU 0 hzero
  have lB : ∀ s ∈ I, (origin + 0 / scale) + s / scale = origin + id s / scale := by
    intro s _hs
    simp only [zero_div, add_zero, id_eq]
  have he := bo7 e e.iO e.aJd id
    (fun _ hs => hs) (fun _ _ _ _ hst => hst) lB 0 h (chart.symm x)
  change HEq ((iwa e hU hzero V hVU).forward 0 h x)
    (e.forward 0 h (chart.symm x)) at he
  exact he.trans (heq_of_eq (chart.right_inv ((image_mono hVU) hx)))
theorem xxy
    (s : ℝ) (hs : s ∈ I) {x : C.carrier} (hx : x ∈ V)
    (v w : Qj (𝓡 3) x) :
    (iwa e hU hzero V hVU).abL s hs (e.forward 0 hzero x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 hzero) x w) =
      e.abL s hs x v w := by
  let chart := rH.aWD e hU 0 hzero
  have lB : ∀ s ∈ I, (origin + 0 / scale) + s / scale = origin + id s / scale := by
    intro s _hs
    simp only [zero_div, add_zero, id_eq]
  let shifted := bm9 e e.iO e.aJd id
    (fun _ hs => hs) (fun _ _ _ _ hst => hst) lB
  have hsource : e.forward 0 hzero '' V ⊆ chart.target := image_mono hVU
  have hmaps : MapsTo chart.symm (e.forward 0 hzero '' V) U :=
    fun _ hy => chart.map_target (hsource hy)
  have h := pHY shifted chart (e.forward 0 hzero '' V)
    hsource hmaps hU s hs (hVU hx) (mem_image_of_mem _ hx) v w
  have hc := eUY e e.iO e.aJd id
    (fun _ ht => ht) (fun _ _ _ _ hst => hst) lB s hs x v w
  rw [div_self e.iO.ne', one_mul] at hc
  exact h.trans hc
theorem xxv
    (s : ℝ) (hs : s ∈ I) {coordinate : e8 → C.carrier}
    {z : e8}
    (apV : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z)
    (hz : coordinate z ∈ V) (v w : aiK z) :
    azP (iwa e hU hzero V hVU)
        (e.forward 0 hzero ∘ coordinate) s z v w =
      azP e coordinate s z v w := by
  have he := ((e.aa6 0 hzero).contMDiffAt
    (hU.mem_nhds (hVU hz))).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z he apV
  simp only [azP, dif_pos hs, Function.comp_apply,
    hchain, ContinuousLinearMap.comp_apply]
  exact xxy e hU hzero V hVU s hs hz _ _
end PoincareMT.Proofs.je
end
section
open Set
universe u
namespace PoincareMT.je
theorem xRl
    {F : kW.{u}} {C : l5.{u}}
    {origin Q a : ℝ} {U : Set C.carrier}
    (E : rJ F C origin Q (Icc a 0) U)
    (hU : IsOpen U) (ha : a < 0) (h : ℝ) (hh : 0 < h) :
    let t := origin + a / Q
    let V := E.forward a ⟨le_rfl, ha.le⟩ '' U
    let d := (origin - t) / h ^ 2
    0 < d ∧
      ∃ f : rJ F (F.slice t) t (h⁻¹ ^ 2) (Icc 0 d) V,
        (∀ hs x, x ∈ V → HEq (f.forward 0 hs x) x) ∧
        ∀ hd hz x, x ∈ U →
          HEq (f.forward d hd (E.forward a ⟨le_rfl, ha.le⟩ x))
            (E.forward 0 hz x) := by
  dsimp only
  have hQ := E.iO
  have hd : 0 < (origin - (origin + a / Q)) / h ^ 2 := by
    apply div_pos _ (sq_pos_of_pos hh)
    linarith only [div_neg_of_neg_of_pos ha hQ]
  obtain ⟨hmem, f, based, hpoint⟩ := jTK E hU ha h hh
  refine ⟨hd, f, based, ?_⟩
  intro htop hzero x hx
  let d := (origin - (origin + a / Q)) / h ^ 2
  have apA : a + Q * d * h ^ 2 = 0 := by
    dsimp only [d]
    field_simp [hQ.ne', hh.ne']
    ring
  have yP (s : ℝ) (hs : s ∈ Icc a 0) (hs0 : s = 0) :
      HEq (E.forward s hs x) (E.forward 0 hzero x) := by
    subst s
    rfl
  exact (Sigma.mk.inj (hpoint d htop x hx)).2.trans
    (yP _ (hmem htop) apA)
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afiz : Qe (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiA : Qk ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance afiB :
    Qe V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiC :
    Qk ℝ V := ContinuousLinearMap.toNormedSpace
variable {α : Type v} (l : Filter α) (M : α → Type u)
  [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
  [∀ k, Qd (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
theorem xPE (P : kD.{u})
    {τ R K ρ a0 b0 : ℝ} (hτ : 0 < τ) (hK : 0 < K)
    (hρ : 0 < ρ) (hρR : 2 * ρ < R) (ha0 : 0 < a0) (hb0 : 0 ≤ b0)
    (F : ∀ k, bY 3 (M k) (Icc (-τ) 0))
    (Φ : ∀ k, Qq (𝓡 3) (𝓡 3) E (M k) ∞)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 R)
    (z8 : ∀ᶠ k in l, ∀ t ∈ Icc (-τ) 0, ∀ y ∈ Φ k '' Metric.ball 0 R,
      ((F k).connection t).iQ y ≤ K)
    (afR : ∀ᶠ k in l, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
      a0 * ‖v‖ ^ 2 ≤ ((F k).metric 0).c7 (Φ k) x v v ∧
        ((F k).metric 0).c7 (Φ k) x v v ≤ b0 * ‖v‖ ^ 2)
    (yP : ∀ m : ℕ, ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ k in l,
      ∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (((F k).metric 0).c7 (Φ k)) x‖ ≤ Z) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ t ∈ Ioo (-(τ / 2)) 0, ∀ x ∈ Metric.closedBall 0 ρ,
        ‖iteratedFDeriv ℝ m (fun p : ℝ × E =>
          ((F k).metric p.1).c7 (Φ k) p.2) (t, x)‖ ≤ B := by
  let f := fun k (p : ℝ × E) => ((F k).metric p.1).c7 (Φ k) p.2
  let J := fun _ : α => Ioo (-τ) 0
  let U := fun _ : α => Metric.ball (0 : E) R
  let S := fun _ : α => Ioo (-(τ / 2)) 0 ×ˢ Metric.closedBall (0 : E) ρ
  have hsubset : ∀ k, S k ⊆ J k ×ˢ U k := by
    intro k p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩,
      Metric.closedBall_subset_ball (by linarith : ρ < R) hp.2⟩
  have aaV (k : α) : Qf (𝓡 3) (𝓡 3) ∞ (Φ k) (U k) := by
    simpa only [hsource k] using (Φ k).contMDiffOn
  have dmJ (k : α) (x : E) (hx : x ∈ U k) :
      (mfderiv (𝓡 3) (𝓡 3) (Φ k) x).IsInvertible :=
    ⟨((Φ k).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      ((hsource k).symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hsmooth : ∀ k, Qt ℝ ∞ (f k) (J k ×ˢ U k) := by
    intro k
    exact (rH.bdY (F k) Metric.isOpen_ball
      (aaV k)).mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have hinv : ∀ k p, p ∈ J k ×ˢ U k → (f k p).IsInvertible := by
    intro k p hp
    exact ((F k).metric p.1).aVi (dmJ k p.2 hp.2).injective
  have aoC : ∀ k t, t ∈ J k → ∀ x ∈ U k,
      Qm (fun s => f k (s, x))
        (aaI.a5C 3
          (aaI.aax (fun y => f k (t, y)) x)) t := by
    intro k t ht x hx
    exact rH.eTM
      (rH.flz (by linarith : -τ < 0) (F k)) isOpen_Ioo
      Metric.isOpen_ball (aaV k) (dmJ k) ht hx
  have aBS : ∀ᶠ k in l, ∀ p ∈ S k, ∀ v,
      (a0 * Real.exp (-54 * K * τ)) * ‖v‖ ^ 2 ≤ f k p v v := by
    filter_upwards [z8, afR] with k hk hq p hp v
    exact (gIB hτ hK.le hρR (F k) (Φ k) hk hq
      ⟨by linarith [hp.1.1], hp.1.2.le⟩
      (Metric.closedBall_subset_closedBall (by linarith) hp.2) v).1
  have ag1 : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ p ∈ S k, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun x => f k (p.1, x)) p.2‖ ≤ B := by
    intro m
    obtain ⟨Z, hZ, hz⟩ := yP m
    obtain ⟨B, hB, hbound⟩ := xNZ P hτ hK hρ hρR ha0 hb0 hZ m
    refine ⟨B, hB, ?_⟩
    filter_upwards [z8, afR, hz] with k hk hq hj p hp n hn
    exact hbound (F k) (Φ k) (hsource k) hk hq hj
      p.1 (Ioo_subset_Icc_self hp.1) p.2 hp.2 n hn
  have h := rH.lMM l 3 f J U S hsmooth
    (fun _ => isOpen_Ioo) (fun _ => Metric.isOpen_ball) hsubset hinv aoC
    (mul_pos ha0 (Real.exp_pos _)) aBS ag1
  intro m
  obtain ⟨B, hB, hbound⟩ := h m
  exact ⟨B, hB, hbound.mono fun k hk t ht x hx => hk (t, x) ⟨ht, hx⟩⟩
theorem xPm (P : kD.{u})
    {τ R K ρ a0 b0 : ℝ} (hτ : 0 < τ) (hK : 0 < K)
    (hρ : 0 < ρ) (hρR : 2 * ρ < R) (ha0 : 0 < a0) (hb0 : 0 ≤ b0)
    (F : ∀ k, bY 3 (M k) (Icc (-τ) 0))
    (Φ : ∀ k, Qq (𝓡 3) (𝓡 3) E (M k) ∞)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 R)
    (z8 : ∀ᶠ k in l, ∀ t ∈ Icc (-τ) 0, ∀ y ∈ Φ k '' Metric.ball 0 R,
      ((F k).connection t).iQ y ≤ K)
    (afR : ∀ᶠ k in l, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
      a0 * ‖v‖ ^ 2 ≤ ((F k).metric 0).c7 (Φ k) x v v ∧
        ((F k).metric 0).c7 (Φ k) x v v ≤ b0 * ‖v‖ ^ 2)
    (yP : ∀ m : ℕ, ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ k in l,
      ∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (((F k).metric 0).c7 (Φ k)) x‖ ≤ Z)
    (f : α → ℝ × E → V)
    (adD : ∀ᶠ k in l, EqOn (f k)
      (fun p : ℝ × E => ((F k).metric p.1).c7 (Φ k) p.2)
      (Ioo (-τ) 0 ×ˢ Metric.ball 0 R)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ t ∈ Ioo (-(τ / 2)) 0, ∀ x ∈ Metric.closedBall 0 ρ,
        ‖iteratedFDeriv ℝ m (f k) (t, x)‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := xPE l M P hτ hK hρ hρR ha0 hb0
    F Φ hsource z8 afR yP m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, adD] with k hk heq t ht x hx
  have hmem : (t, x) ∈ Ioo (-τ) 0 ×ˢ Metric.ball (0 : E) R :=
    ⟨⟨by linarith [ht.1], ht.2⟩, Metric.closedBall_subset_ball (by linarith) hx⟩
  have acP : f k =ᶠ[𝓝 (t, x)]
      (fun p : ℝ × E => ((F k).metric p.1).c7 (Φ k) p.2) := by
    filter_upwards [(isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hmem] with p hp
    exact heq hp
  rw [(acP.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  exact hk t ht x hx
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped ENNReal
namespace PoincareMT.je
theorem xMM {kappa r : ℝ} {V : ℝ≥0∞}
    (z9 : ∀ theta ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (kappa * theta ^ 9 * r ^ 3) ≤ V) :
    ENNReal.ofReal (kappa * r ^ 3) ≤ V := by
  exact PoincareMT.Proofs.je.pEc z9
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {C : l5.{u}}
  {origin Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem xLP
    (e : abI H.generalized C origin Q I U)
    (hI : I.OrdConnected) (hU : IsOpen U) (x : C.carrier)
    (a : ℝ) (ha : a ∈ I) (ht : origin + a / Q ∈ H.generalized.interval)
    {r K : ℝ} (hrange : ∀ s ∈ Icc (-r ^ 2) 0, a + Q * s ∈ I)
    (p : (F.slice (origin + a / Q)).carrier)
    (hball : (F.metric (origin + a / Q)).ball p r ⊆
      gIv e H.history a ha ht '' U)
    (hK : ∀ s (hs : s ∈ I), ∀ y ∈ U,
      (H.generalized.connection (origin + s / Q)).iQ
        (e.forward s hs y) ≤ K) :
    ∃ d : rJ F (F.slice (origin + a / Q))
        (origin + a / Q) 1 (Icc (-r ^ 2) 0)
        ((F.metric (origin + a / Q)).ball p r),
      (∀ h y, y ∈ (F.metric (origin + a / Q)).ball p r →
        HEq (d.forward 0 h y) y) ∧
      (∀ s hs y, y ∈ (F.metric (origin + a / Q)).ball p r →
        (F.connection ((origin + a / Q) + s / 1)).iQ
          (d.forward s hs y) ≤ K) := by
  have htime (s : ℝ) (hs : s ∈ I) : origin + s / Q ∈ H.generalized.interval :=
    (H.generalized.aXf _).mp ⟨e.forward s hs x⟩
  obtain ⟨raw, hmap, _hmetric⟩ :=
    H.ecm C origin Q I U hI hU htime e
  apply jSL raw hU a ha hrange
    ((F.metric (origin + a / Q)).ball p r)
  · intro y hy
    obtain ⟨z, hz, heq⟩ := hball hy
    exact ⟨z, hz, (hmap a ha z hz).trans heq⟩
  · intro s hs y hy
    rw [hmap s hs y hy, H.dqx]
    exact hK s hs y hy
theorem xLQ
    (e : abI H.generalized C origin Q I U)
    (hI : I.OrdConnected) (hU : IsOpen U) (x : C.carrier)
    (a : ℝ) (ha : a ∈ I) (ht : origin + a / Q ∈ H.generalized.interval)
    {r kappa : ℝ} (hr : 0 < r) (j8 : r ≤ F.parameters.epsilon)
    {J : Set ℝ} (z9 : cu2 F J kappa (fun _ _ => True))
    (hJ : origin + a / Q ∈ J)
    (hrange : ∀ s ∈ Icc (-r ^ 2) 0, a + Q * s ∈ I)
    (p : (F.slice (origin + a / Q)).carrier)
    (hball : (F.metric (origin + a / Q)).ball p r ⊆
      gIv e H.history a ha ht '' U)
    (hK : ∀ s (hs : s ∈ I), ∀ y ∈ U,
      (H.generalized.connection (origin + s / Q)).iQ
        (e.forward s hs y) ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (kappa * r ^ 3) ≤
      m7 (F.metric (origin + a / Q))
        ((F.metric (origin + a / Q)).ball p r) := by
  obtain ⟨d, agZ, acn⟩ :=
    xLP H e hI hU x a ha ht hrange p hball hK
  have htime : origin + a / Q ∈ F.vO :=
    W.afN (H.aPg ▸ ht)
  exact z9 _ hJ htime p trivial r hr j8 d agZ acn
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem gHl
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
    [∀ k, Qd (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
    {X : Type v} [Qb X] [Qc E X]
    [Qd (𝓡 3) ∞ X] [T2Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (h : RiemannianMetric 3 X)
    (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Qx U)
    (bjv : (⋃ k, U k) = univ)
    (phi : ∀ k, Qq (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qq (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qv K → K ⊆ (c i).target → Qr
      (fun k => iteratedFDeriv ℝ j ((g k).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ Dk : aO (g k),
      |Dk.aF (phi k x) - D.aF x| < eta := by
  obtain ⟨i, hxi⟩ := aJM x
  have aWm : ({c i x} : Set E) ⊆ (c i).target :=
    singleton_subset_iff.mpr ((c i).map_source hxi)
  have dqt := (gHk U hU hmono bjv phi hsource
    (c i) isCompact_singleton aWm).2
  have xqc (j : ℕ) : Qr
      (fun k => iteratedFDeriv ℝ j ((g k).c7
        ((phi k).symm.trans (c i)).symm))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop {c i x} :=
    nQ i j {c i x} isCompact_singleton aWm
  have hscalar := pFC g h D
    (fun k => (phi k).symm) (fun _ : Unit => c i) (fun _ : Unit => {c i x})
    (fun _ => isCompact_singleton) (fun _ => aWm) (fun _ => dqt)
    (fun _ j _ => xqc j) jh
  obtain ⟨jx, hjx⟩ := (isCompact_singleton (x := x)).elim_directed_cover U hU
    (by rw [bjv]; exact subset_univ _) hmono.directed_le
  filter_upwards [hscalar, eventually_ge_atTop jx] with k hk fW7 Dk
  have ax7 : x ∈ (phi k).source := by
    rw [hsource k]
    exact hmono fW7 (hjx (mem_singleton x))
  have hleft : (phi k).symm (phi k x) = x := (phi k).left_inv ax7
  have cf0 : ∃ _ : Unit, (phi k).symm (phi k x) ∈ (c i).source ∧
      c i ((phi k).symm (phi k x)) ∈ ({c i x} : Set E) := by
    rw [hleft]
    exact ⟨(), hxi, mem_singleton _⟩
  have zL := hk Dk (phi k x) ((phi k).map_source ax7) cf0
  rw [hleft] at zL
  rwa [abs_sub_comm] at zL
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
open rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem ykw {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 200)
    (kq : D.iQ x ≤ 9)
    (acN : ∀ u v : E, D.jW x u v u v =
      g.inner x u u * g.inner x v v - g.inner x u v ^ 2)
    (yJ : ∀ j ≤ 2,
      g.acp (D.aaC (aUL g h) j) x ≤ epsilon)
    (u v : E) (huv : aO.afl h x u v) :
    (1 / 2 : ℝ) ≤ D'.oH x u v := by
  have d7 (u v : E) : |h.inner x u v - g.inner x u v| ≤
      epsilon * (g.cV x u * g.cV x v) := by
    simpa! only [Nat.add_zero, aO.aaC, aUL,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      ebf D 0 x (yJ 0 (by omega)) ![u, v]
  have afR (v : E) : g.cV x v ^ 2 = g.inner x v v := by
    apply Real.sq_sqrt
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have adH (u v : E) : |D'.jW x u v u v -
      (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)| ≤
        13 * epsilon * (g.inner x u u * g.inner x v v) := by
    have hh := jN1 D D' x hepsilon
      (show epsilon ≤ 1 / 4 by linarith) kq yJ u v u v
    rw [acN] at hh
    have hp : g.cV x u * g.cV x v *
        g.cV x u * g.cV x v = g.inner x u u * g.inner x v v := by
      rw [← afR, ← afR]
      ring
    rw [hp] at hh
    have hcoeff : (9 + 3 : ℝ) * epsilon + 10 * epsilon ^ 2 ≤ 13 * epsilon := by
      nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right hcoeff (by
      rw [← afR, ← afR]
      positivity))
  exact ppc D' x hepsilon cQ d7 adH u v huv
theorem ykx
    (g : RiemannianMetric 3 E) (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    (x : E)
    (mo : ∀ u v : E,
      aO.afl (aEY g Q hQ) x u v →
      0 < (byK g D Q hQ).oH x u v) :
    ∀ u v : E, aO.afl g x u v →
      0 < D.oH x u v := by
  intro u v huv
  let a := (Real.sqrt Q)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hQ).ne'
  have xg : a * a * Q = 1 := by
    rw [show a * a = Q⁻¹ from M13.dND Q hQ.le,
      inv_mul_cancel₀ hQ.ne']
  have hinner (v w : E) :
      (aEY g Q hQ).inner x (a • v) (a • w) = g.inner x v w := by
    rw [dpM]
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc
      Q * (a * (a * g.inner x v w)) = (a * a * Q) * g.inner x v w := by ring
      _ = _ := by rw [xg, one_mul]
  have hpair : aO.afl (aEY g Q hQ) x
      (a • u) (a • v) := by
    simpa only [aO.afl, hinner] using huv
  have hp := mo _ _ hpair
  rw [M36.eu2 _ x u v ha ha] at hp
  have jg : (byK g D Q hQ).oH x u v =
      D.oH x u v / Q := by
    simpa only [Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using
      M13.dkO g (aEY g Q hQ)
        (Diffeomorph.refl (𝓡 3) E ∞) Q hQ (c2z hQ)
        D (byK g D Q hQ) x u v
  rw [jg] at hp
  exact (div_pos_iff_of_pos_right hQ).mp hp
theorem yky
    {M : Type u} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) {epsilon : ℝ}
    (N : amn g epsilon) (cQ : epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier) :
    ∀ u v : Qj (𝓡 3) x, aO.afl g x u v →
      0 < D.oH x u v := by
  obtain ⟨B, _, hB⟩ := jN2
  obtain ⟨_, horder⟩ := M45.jS9 N.epsilon_pos cQ
  obtain ⟨f, V, gB, DB, hfzero, hV, aNU, hf, hinv, kq, acN, adD⟩ :=
    hB N (by linarith) horder (N.inverse x)
  have fW6 : f 0 = x := hfzero.trans (N.z7 hx)
  obtain ⟨gE, DE, W, hW, aTp, hWV, d7⟩ :=
    M45.iu5 g hV aNU hf hinv
  let gQ := aEY gE N.scale N.iO
  let DQ := byK gE DE N.scale N.iO
  have hcoeff : gQ.jd =ᶠ[𝓝 0]
      (fun y => N.scale • g.c7 f y) := by
    filter_upwards [hW.mem_nhds aTp] with y hy
    exact congrArg (fun B => N.scale • B) (d7 y hy)
  obtain ⟨_, _, yJ⟩ := adD gQ hcoeff
  have ykz : ∀ u v : E, aO.afl gQ 0 u v →
      0 < DQ.oH 0 u v := by
    intro u v huv
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (ykw DB DQ 0 N.epsilon_pos.le cQ kq acN
        (fun j hj => yJ j (by omega)) u v huv)
  have ykA := ykx gE DE N.iO 0 ykz
  have ad5 (y : E) (hy : y ∈ W) (v w : E) :
      gE.inner y v w = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    congrArg (fun B => B v w) (d7 y hy)
  have hp := (fWZ DE D hW (hf.mono hWV)
    ad5 aTp).mp ykA
  exact fW6 ▸ hp
theorem pM5
    {F : kW.{u}} {t : ℝ} {x : (F.slice t).carrier}
    (ae8 : ajR F t x F.parameters.epsilon F.parameters.C)
    (mo : ¬ auT F t x) :
    (∃ N : bfY F t F.parameters.epsilon, N.b9.center = x) ∨
    ∃ N : nJ (F.metric t), N.epsilon = F.parameters.epsilon ∧
      N.aan ≤ F.parameters.C ∧ N.connection = F.connection t ∧ x ∈ N.core := by
  cases ae8 with
  | b9 N hx => exact Or.inl ⟨N, hx⟩
  | cap N he hC hD hx => exact Or.inr ⟨N, he, hC, hD, hx⟩
  | component N hx =>
      have ecL : x ∈ connectedComponent N.basepoint := by rwa [← N.arX]
      have xO : connectedComponent x = N.carrier :=
        (connectedComponent_eq ecL).symm.trans N.arX.symm
      exact (mo (fun y hy => N.bPk y (xO ▸ hy))).elim
  | round N hx =>
      have ecL : x ∈ connectedComponent N.basepoint := by rwa [← N.arX]
      have xO : connectedComponent x = N.carrier :=
        (connectedComponent_eq ecL).symm.trans N.arX.symm
      exact (mo (fun y hy => yky (F.metric t) (F.connection t)
        N F.parameters.a3g (xO ▸ hy))).elim
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem yjS
    {F : kW.{u}} {t s : ℝ} {U : Set (F.slice t).carrier}
    (hU : IsOpen U) (hst : s = t)
    (f : (F.slice t).carrier → (F.slice s).carrier)
    (hbase : ∀ y ∈ U, HEq (f y) y)
    {y : (F.slice t).carrier} (hy : y ∈ U) (V W : Qj (𝓡 3) y) :
    (F.metric s).inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y V)
      (mfderiv (𝓡 3) (𝓡 3) f y W) = (F.metric t).inner y V W := by
  subst s
  have iJ : f =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact eq_of_heq (hbase z hz)
  rw [iJ.mfderiv_eq, mfderiv_id]
  change (F.metric t).inner (f y) V W = (F.metric t).inner y V W
  rw [iJ.eq_of_nhds]
  rfl
theorem fXA
    {F : kW.{u}} {t q : ℝ} {J : Set ℝ}
    {U : Set (F.slice t).carrier} (hU : IsOpen U)
    (e : rJ F (F.slice t) t q J U)
    (hzero : (0 : ℝ) ∈ J) (hbase : ∀ y ∈ U, HEq (e.forward 0 hzero y) y)
    {y : (F.slice t).carrier} (hy : y ∈ U) (V W : Qj (𝓡 3) y) :
    e.abL 0 hzero y V W = q * (F.metric t).inner y V W := by
  unfold rJ.abL
  congr 1
  exact yjS hU (by simp) _ hbase hy V W
theorem yju
    {F : kW.{u}} {S : anL F.n5}
    {t : ℝ} {hT : t ∈ F.lG} [Nonempty (F.slice t).carrier]
    {i : Fin (F.event t hT).w6} {A eta mu : ℝ} {J : Set ℝ}
    {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J) {s : ℝ} (hs : s ∈ J)
    (hbound : ∀ x ∈ F.n5.metric.ball 0 A, ∀ v : cZ,
      mu * a6Z e initial.chart 0 hzero x v v ≤
        a6Z e initial.chart s hs x v v)
    {y : (F.slice t).carrier} (hy : y ∈ U) (V : Qj (𝓡 3) y) :
    mu * e.abL 0 hzero y V V ≤ e.abL s hs y V V := by
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  obtain ⟨x, hx, rfl⟩ := (himage.symm ▸ hy)
  let f := aVT initial
  have hlocal := f.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx
  let L := hlocal.mfderivToContinuousLinearEquiv (by simp)
  have hdf : mfderiv (𝓡 3) (𝓡 3) initial.chart x (L.symm V) = V :=
    L.apply_symm_apply V
  have h := hbound x hx (L.symm V)
  rw [ect, ect, hdf] at h
  exact h
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def aUQ
    (e : rJ F C origin scale I U) (x : C.carrier) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then
    (F.connection (origin + s / scale)).aF (e.forward s hs x) else 0
noncomputable def cvb
    (e : rJ F C origin scale I U) (x : C.carrier) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then
    (F.connection (origin + s / scale)).laplacian
      (F.connection (origin + s / scale)).aF (e.forward s hs x) +
      2 * (F.connection (origin + s / scale)).z6 (e.forward s hs x) else 0
theorem byR (e : rJ F C origin scale I U)
    (x : C.carrier) (s : ℝ) (hs : s ∈ I) :
    aUQ e x s =
      (F.connection (origin + s / scale)).aF (e.forward s hs x) := by
  classical
  simp only [aUQ, dif_pos hs]
theorem pZC (e : rJ F C origin scale I U)
    {x : C.carrier} (hx : x ∈ U) {a b : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (r s : ℝ) (hr : r ∈ I) (hs : s ∈ I)
    (hr' : origin + r / scale ∈ Icc a b) (hs' : origin + s / scale ∈ Icc a b) :
    let S := F.am3 a b hab hJ hfree
    aUQ e x s = (S.flow.connection (origin + s / scale)).aF
      ((S.identify ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)) := by
  dsimp only
  rw [byR e x s hs]
  let S := F.am3 a b hab hJ hfree
  have hmap := e.aNd a b hab hJ hfree r hr s hs hr' hs' x hx
  change S.identify ⟨origin + s / scale, hs'⟩
    ((S.identify ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)) =
      e.forward s hs x at hmap
  rw [← hmap]
  exact rH.lLu F S ⟨origin + s / scale, hs'⟩ _
theorem ylD
    (P : aqZ.{u})
    (e : rJ F C origin scale I U)
    {x : C.carrier} (hx : x ∈ U) {a b : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (r s : ℝ) (hr : r ∈ I) (hs : s ∈ I)
    (hr' : origin + r / scale ∈ Icc a b) (hs' : origin + s / scale ∈ Icc a b) :
    let S := F.am3 a b hab hJ hfree
    let z := (S.identify ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)
    cvb e x s =
      (S.flow.connection (origin + s / scale)).laplacian
        (S.flow.connection (origin + s / scale)).aF z +
        2 * (S.flow.connection (origin + s / scale)).z6 z := by
  classical
  dsimp only
  rw [cvb, dif_pos hs]
  let S := F.am3 a b hab hJ hfree
  have hmap := e.aNd a b hab hJ hfree r hr s hs hr' hs' x hx
  change S.identify ⟨origin + s / scale, hs'⟩
    ((S.identify ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)) =
      e.forward s hs x at hmap
  rw [← hmap]
  exact (rH.wHe P F S ⟨origin + s / scale, hs'⟩ _).symm
theorem ylE
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale I U)
    {x : C.carrier} (hx : x ∈ U)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (r s : ℝ) (hr : r ∈ I) (hs : s ∈ I)
    (hr' : origin + r / scale ∈ Ico (F.event T hT).kQ T)
    (hs' : origin + s / scale ∈ Ico (F.event T hT).kQ T) :
    let event := F.event T hT
    aUQ e x s =
      (event.aiO.connection (origin + s / scale)).aF
        ((event.abr ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)) := by
  dsimp only
  let event := F.event T hT
  have hc := rH.iqn P ab5 e
    hT s hs r hr hs' hr' x hx
  have hm := congrArg (event.abr ⟨origin + s / scale, hs'⟩) hc
  dsimp only [event] at hm
  simp only [Diffeomorph.apply_symm_apply] at hm
  rw [byR e x s hs, hm]
  have d7 : ame (event.aiO.metric (origin + s / scale))
      (F.metric (origin + s / scale))
      (event.abr ⟨origin + s / scale, hs'⟩) 1 := by
    intro y v w
    simpa only [one_mul] using event.bhk ⟨origin + s / scale, hs'⟩ y v w
  simpa only [div_one] using M13.bgV _ _
    (event.abr ⟨origin + s / scale, hs'⟩) 1 zero_lt_one d7
    (event.aiO.connection (origin + s / scale))
    (F.connection (origin + s / scale)) _
end PoincareMT.Proofs.wI
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
open aaI aF4
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afm4 :
    Qe (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afm5 :
    Qk ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
variable {ι : Type*} {l : Filter ι}
theorem yqo
    {A C : ι → E → aaT 3} {phi : ι → E → E} {r s : ι → ℝ}
    (hE : aSW (fun i p => A i p - rH.apG (s i) p)
      (fun _ => 0) l)
    (hH : aSW (fun i p => C i p - rH.apG 0 p)
      (fun _ => 0) l)
    (hs : ∀ i, s i ∈ Icc (-1 : ℝ) 0) (hr : ∀ i, 1 ≤ r i)
    (jw : ∀ i, phi i 0 = 0)
    (d7 : ∀ i, ∀ v w : E, A i 0 v w = r i *
      C i (phi i 0) (fderiv ℝ (phi i) 0 v) (fderiv ℝ (phi i) 0 w)) :
    l.IsBoundedUnder (· ≤ ·) (fun i => ‖fderiv ℝ (phi i) 0‖) := by
  have hEn : Tendsto (fun i => ‖A i 0 - rH.apG (s i) 0‖)
      l (𝓝 0) := by simpa only [norm_zero] using hE.values.norm
  have hHn : Tendsto (fun i => ‖C i 0 - rH.apG 0 0‖)
      l (𝓝 0) := by simpa only [norm_zero] using hH.values.norm
  refine ⟨3, ?_⟩
  change ∀ᶠ i in l, ‖fderiv ℝ (phi i) 0‖ ≤ 3
  filter_upwards [hEn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hHn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hiA hiC
  have hAb := p0h (hs i) (A i 0) hiA.le
  have hCb := p0h
    (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num) (C i 0) hiC.le
  have h := gn5 (A i 0) (r i • C i 0)
    (fderiv ℝ (phi i) 0) (a := 1 / 2) (C := 9 / 2)
    (by norm_num) (by norm_num) (fun v => (hAb v).2) (fun v => ?_)
    (fun v w => ?_)
  · norm_num at h ⊢
    have yT : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [yT] using h
  · change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ r i * C i 0 v v
    have hc := (hCb v).1
    have hc0 : 0 ≤ C i 0 v v := le_trans (by positivity) hc
    nlinarith only [hc, hr i, mul_nonneg (sub_nonneg.mpr (hr i)) hc0]
  · simpa only [jw i, smul_apply, smul_eq_mul] using (d7 i v w).symm
theorem yqp
    {A C : ι → E → aaT 3} {A0 C0 : E → aaT 3}
    {phi : ι → E → E} {U V : ι → Set E}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hx : ∀ i, (0 : E) ∈ U i) (hy : ∀ i, (0 : E) ∈ V i)
    (hA : ∀ i, Qt ℝ ∞ (A i) (U i))
    (hC : ∀ i, Qt ℝ ∞ (C i) (V i))
    (hAi : ∀ i y, y ∈ U i → (A i y).IsInvertible)
    (hCi : ∀ i y, y ∈ V i → (C i y).IsInvertible)
    (yqC : ∀ i y, y ∈ V i → ∀ v w, C i y v w = C i y w v)
    (jw : ∀ i, Qt ℝ ∞ (phi i) (U i))
    (hmap : ∀ i, MapsTo (phi i) (U i) (V i)) (hzero : ∀ i, phi i 0 = 0)
    (d7 : ∀ i y, y ∈ U i → ∀ v w,
      A i y v w = C i (phi i y) (fderiv ℝ (phi i) y v) (fderiv ℝ (phi i) y w))
    (hAj : a9m A (fun _ => 0) A0 0 l)
    (hCj : a9m C (fun _ => 0) C0 0 l)
    (hA0 : Qs ℝ ∞ A0 0) (hC0 : Qs ℝ ∞ C0 0)
    (k2T : (A0 0).IsInvertible) (yqD : (C0 0).IsInvertible)
    (fO : l.IsBoundedUnder (· ≤ ·) (fun i => ‖fderiv ℝ (phi i) 0‖)) :
    ∀ m, blq m phi (fun _ => 0) l := by
  have hAs (i : ι) := (hA i).contDiffAt ((hU i).mem_nhds (hx i))
  have hCs (i : ι) := (hC i).contDiffAt ((hV i).mem_nhds (hy i))
  have yqE (i : ι) := (jw i).contDiffAt ((hU i).mem_nhds (hx i))
  have hGA := hAj.bgU hAs hA0 (fun i => hAi i 0 (hx i)) k2T
  have hGC := hCj.bgU hCs hC0 (fun i => hCi i 0 (hy i)) yqD
  apply yqF yqE
    (fun i => abq.aOg
      (hAs i) (hAi i 0 (hx i)))
    (fun i => by
      rw [hzero i]
      exact abq.aOg (hCs i) (hCi i 0 (hy i)))
    (fun m => hGA.p02 m)
    (fun m => by simpa only [hzero] using hGC.p02 m)
    (show l.IsBoundedUnder (· ≤ ·) (fun i => ‖phi i 0‖) from by
      refine ⟨0, ?_⟩
      change ∀ᶠ i in l, ‖phi i 0‖ ≤ 0
      exact Filter.Eventually.of_forall (fun i => by rw [hzero i, norm_zero]))
    fO
  intro i
  filter_upwards [(hU i).mem_nhds (hx i)] with y hyU
  exact kOg
    (hU i) (hV i) (hA i) (hC i) (hAi i) (hCi i) (yqC i) (jw i) (hmap i)
    (fun p hp => faU (hAi i p hp) (d7 i p hp))
    (d7 i) hyU
end PoincareMT.M45
end
section
open Set Filter
open scoped ContDiff Topology
open PoincareMT.adY
namespace PoincareMT.M45
variable {ι : Type*} {l : Filter ι}
theorem yql {eta : ι → ℝ}
    (hpos : ∀ i, 0 < eta i) (hzero : Tendsto eta l (𝓝 0)) (m : ℕ) :
    ∀ᶠ i in l, m ≤ ⌊(eta i)⁻¹⌋₊ := by
  have hd : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  filter_upwards [hzero.eventually (gt_mem_nhds hd)] with i hi
  apply Nat.le_floor
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (hpos i)).mpr
  have hb := (lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp hi
  nlinarith only [hb, hpos i]
theorem maz
    {eta t : ι → ℝ} {B : ι → abl} {z : ι → e8}
    (hpos : ∀ i, 0 < eta i) (hzero : Tendsto eta l (𝓝 0))
    (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 0)
    (hB : ∀ i, acF (eta i) (t i) (B i))
    (hz : ∀ i, (z i).2 ∈ Ioo (-(eta i)⁻¹) (eta i)⁻¹) :
    aSW (fun i p => M36.amj (B i) (z i).1 (z i).2 p -
      rH.apG (t i) p) (fun _ => 0) l := by
  intro m
  obtain ⟨C, hC, hbound⟩ := gHI m
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [yql hpos hzero m] with i hi
    exact hbound (hpos i) (ht i) (hB i) hi (z i) (hz i)
  · simpa only [mul_zero] using hzero.const_mul C
variable {E F : Type*} [Qe E] [Qk ℝ E]
  [Qe F] [Qk ℝ F]
theorem a9m.p0P {f g : ι → E → F} {x : ι → E}
    {f0 : E → F} {x0 : E}
    (hg : a9m g x f0 x0 l)
    (he : aSW (fun i y => f i y - g i y) x l)
    (hfs : ∀ i, Qs ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qs ℝ ∞ (g i) (x i)) : a9m f x f0 x0 l := by
  intro m
  have h := (he m).add (hg m)
  simpa only [fun_iteratedFDeriv_sub_apply
    ((hfs _).of_le (by exact_mod_cast le_top))
    ((hgs _).of_le (by exact_mod_cast le_top)), sub_add_cancel, zero_add] using h
theorem a9m.yqm {f : ι → E → F} {x : ι → E}
    {f0 : E → F} {x0 : E} {c : ι → ℝ} {c0 : ℝ}
    (hf : a9m f x f0 x0 l) (hc : Tendsto c l (𝓝 c0))
    (hfs : ∀ i, Qs ℝ ∞ (f i) (x i)) (hf0 : Qs ℝ ∞ f0 x0) :
    a9m (fun i y => c i • f i y) x (fun y => c0 • f0 y) x0 l := by
  intro m
  simpa only [iteratedFDeriv_const_smul_apply'
    ((hfs _).of_le (by exact_mod_cast le_top)), iteratedFDeriv_const_smul_apply'
      (hf0.of_le (by exact_mod_cast le_top))] using hc.smul (hf m)
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 16
open Filter
open scoped Manifold ContDiff Topology BigOperators
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance : Qe (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qk ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : Qe (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance : Qk ℝ (afh 3) := Prod.normedSpace
noncomputable local instance : Qe (byL 3) :=
  Prod.normedAddCommGroup
noncomputable local instance : Qk ℝ (byL 3) := Prod.normedSpace
theorem yq3 {F G : E → aaT 3} {x : E}
    (hF : Qs ℝ 2 F x) (hG : Qs ℝ 2 G x) :
    aax (fun p => F p - G p) x = aax F x - aax G x := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact fderiv_fun_sub (hF.differentiableAt (by norm_num))
      (hG.differentiableAt (by norm_num))
  change fderiv ℝ (fderiv ℝ (fun p => F p - G p)) x =
    fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x
  ext u v : 2
  have h := congrArg (fun L => L ![u, v]) (fun_iteratedFDeriv_sub_apply hF hG)
  simpa only [iteratedFDeriv_two_apply, sub_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h
theorem yq4 {F G : E → aaT 3} {x : E}
    (hF : Qs ℝ ∞ F x) (hG : Qs ℝ ∞ G x) :
    a6Y (fun p => F p - G p) x =
      a6Y F x - a6Y G x := by
  have hJ : aax (fun p => F p - G p) =ᶠ[𝓝 x]
      (fun p => aax F p - aax G p) := by
    filter_upwards [(hF.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide),
      (hG.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)] with p hpF hpG
    exact yq3 hpF hpG
  have hJF := c2A hF
  have hJG := c2A hG
  apply Prod.ext
  · exact ewb hF hG
  apply Prod.ext
  · funext i
    change fderiv ℝ (aax (fun p => F p - G p)) x _ = _
    rw [hJ.fderiv_eq, fderiv_fun_sub (hJF.differentiableAt (by simp))
      (hJG.differentiableAt (by simp))]
    rfl
  · funext i j
    change fderiv ℝ (fderiv ℝ (aax (fun p => F p - G p))) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        fderiv ℝ (fderiv ℝ (aax F)) x
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
        fderiv ℝ (fderiv ℝ (aax G)) x
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
    have h := congrArg
      (fun L => L ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j])
      ((hJ.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds.trans
        (fun_iteratedFDeriv_sub_apply
          (hJF.of_le (by decide)) (hJG.of_le (by decide))))
    simpa only [iteratedFDeriv_two_apply, sub_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h
set_option maxHeartbeats 800000 in
theorem yqY :
    ∃ C : ℝ, 0 < C ∧
      ∀ {epsilon t : ℝ}, 0 < epsilon → t ∈ Set.Icc (-1 : ℝ) 0 →
      ∀ {B : abl}, acF epsilon t B →
      4 ≤ ⌊epsilon⁻¹⌋₊ → ∀ z : e8,
      z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ‖a6Y (amj B z.1 z.2) 0 -
          a6Y (apG t) 0‖ ≤ C * epsilon := by
  choose A hA aUl using fun j : Fin 5 => gHI j
  let C : ℝ := 1 + ∑ j : Fin 5, A j
  have hsum : 0 ≤ ∑ j : Fin 5, A j := Finset.sum_nonneg fun j _ => (hA j).le
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro epsilon t hepsilon ht B hB horder z hz
  have hF := gFb hB z hz
  have hG := (b2f t).contDiffAt (x := (0 : E))
  rw [← yq4 hF hG]
  apply lLw (hF.sub hG)
  intro j hj
  let k : Fin 5 := ⟨j, by omega⟩
  apply (aUl k hepsilon ht hB (hj.trans horder) z hz).trans
  apply mul_le_mul_of_nonneg_right _ hepsilon.le
  have ha := Finset.single_le_sum (fun l _ => (hA l).le) (Finset.mem_univ k)
  dsimp [C]
  linarith
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 16
open scoped ContDiff Topology BigOperators
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "H" => aTI
noncomputable local instance afmD :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmE :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem p0s (i : Fin 3) (x : E) :
    H (e i) x = ![(aqK x).1 0,
      (aqK x).1 1, 0] i := by
  rw [cuM, b1T]
  fin_cases i <;> simp [oK, EuclideanSpace.inner_single_left]
theorem yph (x : E) (i : Fin 3) :
    H x (e i) = ![(aqK x).1 0,
      (aqK x).1 1, 0] i := by
  rw [jYR, p0s]
set_option maxHeartbeats 1600000 in
theorem ypi {t : ℝ} (ht : t < 1)
    (x : E) (i j k l : Fin 3) :
    aY3 (aax (apG t) x) (e i) (e j) (e k) (e l) =
      (512 * (1 - t) / bUj x ^ 4) *
        (H (e i) (e k) * H (e j) (e l) - H (e i) (e l) * H (e j) (e k)) := by
  let J := aax (apG t) x
  change (2⁻¹ : ℝ) *
      (fderiv ℝ (fderiv ℝ (apG t)) x (e i) (e l) (e j) (e k) -
        fderiv ℝ (fderiv ℝ (apG t)) x (e i) (e k) (e j) (e l) -
        fderiv ℝ (fderiv ℝ (apG t)) x (e j) (e l) (e i) (e k) +
        fderiv ℝ (fderiv ℝ (apG t)) x (e j) (e k) (e i) (e l)) +
    (-fderiv ℝ (apG t) x (e i) (aKk J (e j) (e l)) (e k) +
      fderiv ℝ (apG t) x (e j) (aKk J (e i) (e l)) (e k) +
      apG t x (aKk J (e i) (aKk J (e j) (e l))) (e k) -
      apG t x
        (aKk J (e j) (aKk J (e i) (e l))) (e k)) = _
  simp only [yo5, mak,
    p0m]
  dsimp only [J]
  simp only [p0q ht,
    yo9 ht,
    ypa ht, zero_mul, add_zero]
  have hxx : H x x = ‖(aqK x).1‖ ^ 2 := by
    rw [cuM, real_inner_self_eq_norm_sq]
  rw [hxx]
  simp_rw [dcP]
  simp only [p0s,
    yph, bUj,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hden : (aqK x).1 0 ^ 2 +
      (aqK x).1 1 ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [byM, oK,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left] <;>
    field_simp [hden] <;> ring_nf
end PoincareMT.M45
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M45
open PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem yoV :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qc E M] [Qd (𝓡 3) ∞ M],
      ∀ (g : RiemannianMetric 3 M) (D : aO g) (epsilon : ℝ)
        (R : amn g epsilon), epsilon ≤ 1 / 200 →
        ∀ x ∈ R.carrier, bhI g D x C := by
  obtain ⟨B, _, hB⟩ := jN2
  obtain ⟨Cg, hCg, awQ⟩ :=
    p0i B
  obtain ⟨Ce, hCe, ay2⟩ := jN3 3
    (show (0 : ℝ) < 1 / 2 by norm_num) B
  refine ⟨max Cg Ce, lt_of_lt_of_le hCg (le_max_left _ _), ?_⟩
  intro M _ _ _ g D epsilon R cQ x hx
  obtain ⟨_, horder⟩ := jS9 R.epsilon_pos cQ
  obtain ⟨f, V, gB, DB, hfzero, hV, aNU, hf, hinv, kq, acN, adD⟩ :=
    hB R (by linarith) horder (R.inverse x)
  have fW6 : f 0 = x := hfzero.trans (R.z7 hx)
  obtain ⟨gE, DE, W, hW, aTp, hWV, d7⟩ :=
    iu5 g hV aNU hf hinv
  let gQ := aEY gE R.scale R.iO
  let DQ := byK gE DE R.scale R.iO
  have hcoeff : gQ.jd =ᶠ[𝓝 0]
      (fun y => R.scale • g.c7 f y) := by
    filter_upwards [hW.mem_nhds aTp] with y hy
    exact congrArg (fun B => R.scale • B) (d7 y hy)
  obtain ⟨aCV, hell, yJ⟩ := adD gQ hcoeff
  have mo := ppb DB DQ 0
    R.epsilon_pos.le cQ kq acN (fun j hj => yJ j (by omega))
  have ad5 (y : E) (hy : y ∈ W) (v w : E) :
      gE.inner y v w = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    congrArg (fun B => B v w) (d7 y hy)
  have jg : DQ.aF 0 = DE.aF 0 / R.scale :=
    M13.bgV gE gQ (Diffeomorph.refl (𝓡 3) E ∞)
      R.scale R.iO (c2z R.iO) DE DQ 0
  rw [jg, DE.av9 D hW (hf.mono hWV) ad5 aTp]
    at mo
  have hscalar : R.scale ≤ D.aF (f 0) := by
    have h := (le_div_iff₀ R.iO).mp mo
    linarith [R.iO]
  have h := p0k D gE DE R.iO hCg hCe hW aTp
    (hf.mono hWV) (fun y hy => hinv y (hWV hy)) ad5 hscalar
    (awQ gQ DQ 0 aCV hell) (ay2 gQ DQ 0 aCV hell)
  simpa only [fW6] using h
end PoincareMT.M45
end
section
open Set
open scoped Manifold ContDiff
universe u
open PoincareMT.adY
namespace PoincareMT.M45
def jYT (epsilon : ℝ) : axX epsilon ≃ₜ axX epsilon where
  toFun z := (z.1, ⟨-z.2.1, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
  invFun z := (z.1, ⟨-z.2.1, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def p0w (N : d9 g) : d9 g where
  epsilon := N.epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := N.aiJ
  scale := N.scale
  iO := N.iO
  center := N.center
  connection := N.connection
  aiy := N.aiy
  aye := N.aye
  carrier := N.carrier
  rO := N.rO
  coordinate := (jYT N.epsilon).trans N.coordinate
  cO := N.cO ∘ bf3
  cO_eq := fun z => N.cO_eq (jYT N.epsilon z)
  acz := N.acz.comp
    mas.contMDiffOn (by
      intro z hz
      exact ⟨mem_univ _, by
        change -N.epsilon⁻¹ < -z.2 ∧ -z.2 < N.epsilon⁻¹
        constructor <;> linarith [hz.2.1, hz.2.2]⟩)
  dD := bf3 ∘ N.dD
  aa3 := by
    intro x hx
    have h := N.aa3 x hx
    exact ⟨mem_univ _, by
      change -N.epsilon⁻¹ < -(N.dD x).2 ∧
        -(N.dD x).2 < N.epsilon⁻¹
      constructor <;> linarith [h.2.1, h.2.2]⟩
  dD_left := by
    intro z
    change bf3
      (N.dD (N.coordinate (jYT N.epsilon z))) = _
    rw [N.dD_left]
    simp [jYT, bf3]
  dD_right := by
    intro x hx
    apply Subtype.ext
    change (N.coordinate _ : M) = x
    rw [N.cO_eq]
    change N.cO ((N.dD x).1, - -(N.dD x).2) = x
    simpa only [neg_neg] using M36.bk7 N hx
  afX :=
    mas.comp_contMDiffOn N.afX
  lK := N.lK
  amF := by
    rw [N.amF]
    ext x
    constructor <;> rintro ⟨z, hz, rfl⟩
    · refine ⟨z, hz, ?_⟩
      have hz0 : z.2 = 0 := hz.2
      apply congrArg N.cO
      apply Prod.ext
      · rfl
      · change -z.2 = z.2
        simp only [hz0, neg_zero]
    · refine ⟨bf3 z, ⟨mem_univ _, ?_⟩, rfl⟩
      have hz0 : z.2 = 0 := hz.2
      simp [bf3, hz0]
  aay := N.aay
  abQ := N.abQ
  aj0 := ypQ g N.aj0
theorem ypH (N : d9 g) (a b : ℝ) :
    (p0w N).region a b = N.region (-b) (-a) := by
  ext x
  change (x ∈ N.carrier ∧ a < -(N.dD x).2 ∧
    -(N.dD x).2 < b) ↔
      x ∈ N.carrier ∧ -b < (N.dD x).2 ∧
        (N.dD x).2 < -a
  constructor <;> rintro ⟨hx, h₁, h₂⟩ <;> exact ⟨hx, by linarith, by linarith⟩
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
open adY
set_option maxHeartbeats 1000000 in
theorem pBv : eOx := by
  classical
  constructor
  intro g₀
  obtain ⟨r, hr, hrA, q0, hq0, acn⟩ := xe3 g₀
  let q := max q0 101
  have iut : 100 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hqA : 100 * (4 + g₀.s9.radius) ^ 2 < q := by
    simpa only [add_comm] using hq0.trans_le (le_max_left q0 101)
  obtain ⟨C, gGQ, acn⟩ := acn q (le_max_left _ _)
  have hC : 0 < C := by linarith only [iut, gGQ]
  obtain ⟨dqn, cOy, acn⟩ := acn C le_rfl
  choose comparison mK lZ using fun eta : {e : ℝ // 0 < e} =>
    xe4 g₀ C q hC.le hr eta.2
  let fWC : ℝ → ℝ := fun eta =>
    if jh : 0 < eta then comparison ⟨eta, jh⟩ else 1
  have jRZ (eta : ℝ) (jh : 0 < eta) : 0 < fWC eta := by
    dsimp only [fWC]
    rw [dif_pos jh]
    exact mK ⟨eta, jh⟩
  let upper := min dqn (1 / (aoH g₀ * (6 + 2 * C)))
  have j4 : 0 < upper := lt_min cOy (by
    have := eb5 g₀
    positivity)
  let K := fWD g₀ q C 1 upper fWC iut gGQ
    zero_lt_one j4 jRZ
  have aDT : gGM g₀ K := xe5 g₀ q C 1 upper
    fWC iut gGQ zero_lt_one j4 jRZ hqA
  have pBw : K.a2X ≤ upper := xe6 g₀ q C 1 upper
    fWC iut gGQ zero_lt_one j4 jRZ
  refine ⟨{
    constants := K
    profile := aDT
    xeM := gGQ
    operation := ?_
  }⟩
  intro M _ _ _ _ _ _ _ _ g I
  have j8 : aoH g₀ < I.b9.epsilon⁻¹ := by
    simpa only [aoH, add_comm] using xe7
      g₀ q C 1 upper fWC iut gGQ zero_lt_one j4
        jRZ I.b9.epsilon_pos I.bcC
  have hsize : I.b9.epsilon ≤ 1 / (aoH g₀ * (6 + 2 * K.C₀)) :=
    (I.bcC.trans pBw).trans (min_le_right _ _)
  have xe8 : I.b9.epsilon ≤ dqn :=
    (I.bcC.trans pBw).trans (min_le_left _ _)
  have cQ : I.b9.epsilon < 1 / 200 := I.bcC.trans_lt K.eUB
  have fUC : 0 < 1 - 6 * I.b9.epsilon :=
    b6T I.b9 cQ
  have jga := acn (M := M) (g := g) I.b9 j8 xe8
    I.b9.aiy fUC
  apply xeN g₀ aDT I hr hrA j8 hsize
  · dsimp only [K, fWD]
    exact jga
  · intro eta jh hepsilon
    have he : I.b9.epsilon ≤ comparison ⟨eta, jh⟩ := by
      simpa only [K, fWD, fWC, dif_pos jh] using hepsilon
    dsimp only [K, fWD]
    exact lZ ⟨eta, jh⟩ (M := M) (g := g) I.b9 j8 cQ he
end PoincareMT
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
open aaI
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qc cZ (aCD k)]
  [∀ k, Qd (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A)
noncomputable def aHv (p : ℝ × cZ) : aaT 3 :=
  if p.1 ∈ Ioo 0 A.time then G.coefficients p else aEB.jd p.2
theorem ebL {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    G.aHv (t, x) = G.coefficients (t, x) := by
  simp only [aHv, ht, if_true]
theorem lQL (x : cZ) :
    G.aHv (0, x) = aEB.jd x := by
  simp [aHv]
noncomputable def dc8 (m : ℕ) (p : ℝ × cZ) :
    cZ [×m]→L[ℝ] aaT 3 :=
  iteratedFDeriv ℝ m (fun y => G.aHv (p.1, y)) p.2
theorem eUb (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x : cZ) :
    G.dc8 m (t, x) =
      iteratedFDeriv ℝ m (fun y => G.coefficients (t, y)) x := by
  simp only [dc8, aHv, ht, if_true]
theorem fV6 (m : ℕ) (x : cZ) :
    G.dc8 m (0, x) = iteratedFDeriv ℝ m aEB.jd x := by
  simp only [dc8, G.lQL]
theorem lQM (m : ℕ) :
    Qt ℝ ∞ (G.dc8 m) (Ioo 0 A.time ×ˢ univ) := by
  apply (G.smooth.c2C isOpen_univ m).congr
  intro p hp
  exact G.eUb m hp.1 p.2
theorem isV (P : kD.{0}) (m : ℕ) :
    Qg (G.dc8 m) (Ico 0 A.time ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _hx⟩
  by_cases aBR : t = 0
  · subst t
    obtain ⟨C, _hC, hbound⟩ := G.lQN P
      (isCompact_closedBall x 1) m
    apply lPN
      (K := Metric.closedBall x 1) (C := C)
      (Metric.closedBall_mem_nhds x zero_lt_one)
      ((aEB.afL x).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)) (G.fV6 m x)
    intro s hs y hy
    by_cases c2H : s = 0
    · simp only [c2H, G.fV6, sub_self, norm_zero, mul_zero, le_refl]
    · have agR : s ∈ Ioo 0 A.time := ⟨lt_of_le_of_ne hs.1 (Ne.symm c2H), hs.2⟩
      rw [G.eUb m agR]
      exact hbound s agR y hy
  · have htpos : t ∈ Ioo 0 A.time := ⟨lt_of_le_of_ne ht.1 (Ne.symm aBR), ht.2⟩
    exact ((G.lQM m).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htpos, mem_univ x⟩)).continuousAt.continuousWithinAt
end PoincareMT.nD.bGf
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
set_option synthInstance.maxHeartbeats 400000 in
theorem wZ2 {g0 : k5}
    (F : ao0 g0) {t : ℝ} (ht : t ∈ Ioo 0 F.lifetime)
    (x : cZ) :
    Qm (fun s => (F.flow.metric s).jd x)
      (a0J 3 (ah6 2
        (fun p : ℝ × cZ => (F.flow.metric p.1).jd p.2)
        (t, x))) t := by
  have hne : (Ioo 0 F.lifetime).Nontrivial := by
    refine ⟨F.lifetime / 3, ⟨?_, ?_⟩, 2 * F.lifetime / 3, ⟨?_, ?_⟩, ?_⟩ <;>
      linarith [F.ayl]
  let H := Poincare.Geometry.bY.ad8.asr F.flow
    Ioo_subset_Ico_self ordConnected_Ioo hne
  have hinv (y : cZ) (_hy : y ∈ (univ : Set cZ)) :
      (mfderiv (𝓡 3) (𝓡 3) id y).IsInvertible := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have heq := dRe H isOpen_Ioo isOpen_univ
    contMDiffOn_id hinv ht (mem_univ x)
  simp only [RiemannianMetric.irS] at heq
  have hreg := (lQd F).mono
    (prod_mono Ioo_subset_Ico_self (Subset.refl univ))
  have hpoint := hreg.contDiffAt (x := (t, x))
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hd := (hpoint.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by simp)
  have hder := hd.hasDerivAt
  rw [a0J, Function.comp_apply, aRi]
  convert! hder using 1
  exact heq.symm
namespace byP
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S)
set_option synthInstance.maxHeartbeats 400000 in
theorem wZ3 (m : ℕ) {t : ℝ} (ht : 0 < t)
    (x : cZ) :
    ah6 m L.cB2 (t, x) = ah6 m
      (fun p : ℝ × cZ => (F.flow.metric p.1).jd p.2)
      (S - t, x) := by
  funext j
  exact L.pwO j ht x
set_option synthInstance.maxHeartbeats 400000 in
theorem pwP (P : kD.{0})
    (E0 : aHV g0) {B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    (t : ℝ) (x : cZ) :
    ah6 2 L.cB2 (t, x) ∈ boI 3 := by
  change ((aEy 3 (ah6 2 L.cB2 (t, x))).1).IsInvertible
  rw [aRi]
  change (L.cB2 (t, x)).IsInvertible
  by_cases ht : 0 < t
  · rw [L.isZ ht]
    convert! (F.flow.metric (S - t)).akx x
  · simp only [cB2, ht, if_false]
    convert! (L.metric P E0 hS hSF hB kL).akx x
set_option synthInstance.maxHeartbeats 400000 in
theorem pwQ (hSF : S ≤ F.lifetime)
    {t : ℝ} (ht : t ∈ Ioo 0 S) (x : cZ) :
    deriv (fun r => L.cB2 (r, x)) t =
      -a0J 3 (ah6 2 L.cB2 (t, x)) := by
  have htime : S - t ∈ Ioo 0 F.lifetime :=
    ⟨sub_pos.mpr ht.2, (sub_lt_self S ht.1).trans_le hSF⟩
  have hd := wZ2 F htime x
  have hr : Qm (fun r : ℝ => S - r) (-1) t := by
    convert! (hasDerivAt_id t).const_sub S using 1
  have hcomp := hd.scomp t hr
  have heq : (fun r => L.cB2 (r, x)) =ᶠ[𝓝 t]
      (fun r => (F.flow.metric (S - r)).jd x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht.1] with r hr
    exact L.isZ hr x
  rw [heq.deriv_eq, L.wZ3 2 ht.1]
  have h := hcomp.deriv
  simp only [neg_smul, one_smul] at h
  convert! h using 1
variable (P : kD.{0}) (E0 : aHV g0)
  {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
include P E0 hS hSF hB kL
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem wZ4 :
    Qt ℝ ∞ L.cB2 (Ico 0 S ×ˢ univ) :=
  lN0
    (bAv 3) (bIO 3).neg
    (L.lQe hSF)
    (L.pwR P E0 hS hSF hB kL)
    (fun p _ => L.pwP P E0 hS hSF hB kL p.1 p.2)
    (fun p hp => L.pwQ hSF hp.1 p.2)
set_option synthInstance.maxHeartbeats 400000 in
theorem wZ5 {t : ℝ} (ht : t ∈ Ico 0 S)
    (x : cZ) :
    HasDerivWithinAt (fun r => L.cB2 (r, x))
      (-a0J 3 (ah6 2 L.cB2 (t, x))) (Ico 0 S) t :=
  lN1 (p := (t, x))
    (bAv 3) (bIO 3).neg
    (L.lQe hSF)
    (L.pwR P E0 hS hSF hB kL)
    (fun p _ => L.pwP P E0 hS hSF hB kL p.1 p.2)
    (fun p hp => L.pwQ hSF hp.1 p.2) ⟨ht, mem_univ x⟩
end byP
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
theorem dc7 {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x u v : cZ) :
    Tendsto (fun k => A.coefficients (G.subsequence k) t x u v) atTop
      (𝓝 (G.coefficients (t, x) u v)) := by
  have hc : Qp (fun B : aaI.aaT 3 => B u v) := by
    fun_prop
  exact hc.continuousAt.tendsto.comp (G.itj ht x)
theorem itk {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x u v : cZ) :
    G.coefficients (t, x) u v = G.coefficients (t, x) v u := by
  apply tendsto_nhds_unique (G.dc7 ht x u v)
  apply (G.dc7 ht x v u).congr'
  exact Eventually.of_forall (fun k => ((A.flow (G.subsequence k)).metric t).symm _ _ _)
theorem dqc (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x v : cZ) :
    Real.exp (-6 * A.apC 0 * t) * g0.metric.jd x v v ≤
        G.coefficients (t, x) v v ∧
      G.coefficients (t, x) v v ≤
        Real.exp (6 * A.apC 0 * t) * g0.metric.jd x v v := by
  have hs := G.strictMono.tendsto_atTop.eventually
    (eUe g0 (isCompact_singleton (x := x)))
  have hb : ∀ᶠ k : ℕ in atTop,
      Real.exp (-6 * A.apC 0 * t) * g0.metric.jd x v v ≤
          A.coefficients (G.subsequence k) t x v v ∧
        A.coefficients (G.subsequence k) t x v v ≤
          Real.exp (6 * A.apC 0 * t) * g0.metric.jd x v v := by
    filter_upwards [hs] with k hk
    exact A.dqc P (G.subsequence k) (Ioo_subset_Icc_self ht)
      (hk (mem_singleton x)) v
  exact ⟨ge_of_tendsto (G.dc7 ht x v v) (hb.mono fun _ h => h.1),
    le_of_tendsto (G.dc7 ht x v v) (hb.mono fun _ h => h.2)⟩
theorem itl (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x v : cZ) (hv : v ≠ 0) :
    0 < G.coefficients (t, x) v v :=
  (mul_pos (Real.exp_pos _) (g0.metric.pos x v hv)).trans_le
    (G.dqc P ht x v).1
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aDt Proofs.M03
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
theorem gFz :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (p : U) (x : V n), x ∈ U →
      g.inner ((extChartAt (𝓡 n) p).symm x) =
        g.c7 (extChartAt (𝓡 n) p).symm x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g p x hx
  have hr : (extChartAt (𝓡 n) p).symm x = (⟨x, hx⟩ : U) :=
    flO hU p ⟨x, hx⟩
  rw [hr]
  exact (RiemannianMetric.dx3 U hU g p ⟨x, hx⟩).symm
set_option maxHeartbeats 800000 in
theorem irK
    {dH : ℕ} (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J : Set ℝ} (F : bY n U J) (p : U), ContDiffOn (F := FH n) ℝ ∞
      (fun z : ℝ × V n => ((F.metric z.1).inner
        ((extChartAt (𝓡 n) p).symm z.2) : FH n))
      (J ×ˢ U) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J F p
  let BH := fun x : U => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
  have hbase : (chartAt (V n) p).source ⊆ (trivializationAt (FH n) BH p).baseSet := by
    simp [BH, hom_trivializationAt_baseSet]
  have hc := bvS (E := BH) qH
    (fun t x => (F.metric t).inner x) F.smooth p hbase
  have hf : ContDiffOn ℝ ∞
      (fun z : ℝ × V n => qH ((F.metric z.1).inner ((extChartAt (𝓡 n) p).symm z.2)))
      (J ×ˢ U) := by
    simpa only [BH, lNQ (𝓡 n)
      (cBV hU), gFF hU, extChartAt_coe_symm,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq] using hc
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    qH.symm.contDiff.comp_contDiffOn hf
set_option maxHeartbeats 800000 in
theorem lND
    {dA : ℕ} (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U),
      ContDiffOn (F := FA n) ℝ ∞ (fun z : ℝ × V n => (CovariantDerivative.difference
        (F.connection z.1).connection (F'.connection z.1).connection
        ((extChartAt (𝓡 n) p).symm z.2) : FA n)) ((J ∩ J') ×ˢ U) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' p
  let BA := fun x : U => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  let A : ℝ → U → FA n := fun s x => CovariantDerivative.difference
    (F.connection s).connection (F'.connection s).connection x
  have hF := F.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J from inter_subset_left) subset_rfl)
  have hF' := F'.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J' from inter_subset_right) subset_rfl)
  have hsm := fQZ hF hF' F.connection F'.connection
  have hbase : (chartAt (V n) p).source ⊆ (trivializationAt (FA n) BA p).baseSet := by
    simp only [BA, hom_trivializationAt_baseSet,
      fVu (𝓡 n) (cBV hU), inter_self]
    exact subset_univ _
  have hc := bvS (E := BA) qA A hsm p hbase
  have hf : ContDiffOn ℝ ∞
      (fun z : ℝ × V n => qA (A z.1 ((extChartAt (𝓡 n) p).symm z.2))) ((J ∩ J') ×ˢ U) := by
    simpa only [BA, ptT (𝓡 n)
      (cBV hU), gFF hU, extChartAt_coe_symm,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq] using hc
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    qA.symm.contDiff.comp_contDiffOn hf
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wQx
    {n dH dS : ℕ}
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
      letI := hNE
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (g : RiemannianMetric n U) (D : aO g)
        (g' : RiemannianMetric n U) (D' : aO g') (p : U) (x : V n), x ∈ U →
        let B0 := g.c7 (extChartAt (𝓡 n) p).symm
        let B1 := g'.c7 (extChartAt (𝓡 n) p).symm
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ H) →
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ H) →
        (∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
        (∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
        ∀ R R' : FS n,
          raw R = bMz U hU g D p x →
          raw R' = bMz U hU g' D' p x →
          (∑ alpha : Fin dS, 2 * qS (R - R') alpha *
            cbW qS
              (ewm (B0 x) (B1 x) R R') alpha) ≤
            C * ((∑ i, qH (B0 x - B1 x) i ^ 2) + (∑ i, qS (R - R') i ^ 2)) := by
  obtain ⟨M, hM, hbound⟩ := ptD n ha H
  obtain ⟨C, hC, a2z⟩ := wQL qH qS
    (zero_le_one.trans hM)
  refine ⟨C, hC, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x hx B0 B1 hj0 hj1 he0 he1 R R' hR hR'
  have hb0 := hbound U hU hNE g D p x hx hj0 he0 R hR
  have hb1 := hbound U hU hNE g' D' p x hx hj1 he1 R' hR'
  have hxt : x ∈ (extChartAt (𝓡 n) p).target := by
    rw [gFO (𝕜 := ℝ) hU p]
    exact hx
  exact a2z (B0 x) (B1 x) (g.aDh p hxt)
    (g'.aDh p hxt) R R' hb0.1 hb1.1 hb0.2 hb1.2
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
noncomputable def isn (n : ℕ)
    (J : Jet (V n) (aaT n) 3) (i j k : Fin n) : ℝ :=
  ∑ l : Fin n, fVm n J i l l j k
noncomputable def jPX (n : ℕ)
    (J : Jet (V n) (aaT n) 3) (i j : Fin n) : V n :=
  ebv n J (∑ k : Fin n,
    (-isn n J i j k - isn n J j k i +
      isn n J k i j) • EuclideanSpace.proj k)
theorem wUT (n : ℕ) :
    Qg (isn n) (bTS n 1) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  apply continuousOn_finsetSum
  intro l _
  exact continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp (continuousOn_pi.mp
      (lNP n) i) l) l) j) k
theorem wUr (n : ℕ) :
    Qg (jPX n) (bTS n 1) := by
  have hC (i j k : Fin n) := continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp (wUT n) i) j) k
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  apply (gFE n).continuousOn.clm_apply
  apply continuousOn_finsetSum
  intro k _
  exact (((hC i j k).neg.sub (hC j k i)).add (hC k i j)).smul continuousOn_const
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
noncomputable def dcY :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (_D : aO g) (_p : U) (_x : V n)
      (_i _j : Fin n), V n := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x i j
  let C := fun i j k => ∑ l : Fin n,
    dUa U hU g D p x i l l j k
  exact (g.c7 (extChartAt (𝓡 n) p).symm x).inverse
    (∑ k : Fin n, (-C i j k - C j k i + C k i j) • EuclideanSpace.proj k)
theorem wSS :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      jPX n (ah6 3 (fun z : ℝ × V n =>
        g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
          dcY U hU g D p x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  funext i j
  dsimp only [jPX, isn,
    dcY]
  rw [flP U hU,
    jPi U hU g D p x hx]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem wRv
    (n : ℕ) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
      letI := hNE
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j
          (g.c7 (extChartAt (𝓡 n) p).symm) x‖ ≤ M) →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.c7 (extChartAt (𝓡 n) p).symm x v v) →
        norm (E := FS n) (bcE D ((extChartAt (𝓡 n) p).symm x)) ≤ C := by
  obtain ⟨C, hC, hb⟩ := ptD n ha M
  refine ⟨C, hC, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx hj he
  let R : FS n := bcE D ((extChartAt (𝓡 n) p).symm x)
  have z8 : raw R = bMz U hU g D p x := by
    funext l j k m
    exact congrArg (EuclideanSpace.proj l)
      (cuT D ((extChartAt (𝓡 n) p).symm x)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single m 1))
  exact (hb U hU hNE g D p x hx hj he R z8).2
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
noncomputable def cbV (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 4) : ℝ × ℝ × ℝ :=
  (bJf (aEy n (aR2 2 2 J)),
    jPB n (aR2 3 1 J), jPA n J)
theorem lMS (n : ℕ) :
    Qg (cbV n) (bTS n 2) := by
  intro J hJ
  apply ContinuousAt.continuousWithinAt
  have hS : ContinuousAt
      (fun A : Jet (Qa ℝ (Fin n)) (aaT n) 4 =>
        bJf (aEy n (aR2 2 2 A))) J :=
    (ira (J := aEy n (aR2 2 2 J)) hJ).continuousAt
      |>.comp_of_eq (((aEy n).comp (aR2 2 2)).continuous.continuousAt) rfl
  have hJ3 : aR2 3 1 J ∈ bTS n 1 := by
    exact hJ
  have hD := ((ptG n).continuousAt
    ((dEk n 1).mem_nhds hJ3)).comp
      (aR2 3 1).continuous.continuousAt
  have hE := (ptF n).continuousAt
    ((dEk n 2).mem_nhds hJ)
  exact hS.prodMk (hD.prodMk hE)
theorem ire {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    cbV n (ah6 4
      (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x)) =
      (D.aF x, g.cV x (D.gradient D.aF x),
        D.laplacian D.aF x + 2 * D.z6 x) := by
  have h2 := dAb 2 2
    (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x)
  have h3 := dAb 3 1
    (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x)
  simp only [cbV, h2, h3, aRi,
    fTh D, lN6 D,
    lN5 D]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
set_option maxHeartbeats 800000 in
theorem wQH
    {n dH dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : U) (φ : V n → ℝ),
      Continuous φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
        (R R' : ℝ → U → FS n),
        (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
        (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
        let r := (extChartAt (𝓡 n) p).symm
        let H : ℝ × V n → FH n := fun z =>
          (F.metric z.1).inner (r z.2) - (F'.metric z.1).inner (r z.2)
        let S := fun z : ℝ × V n => R z.1 (r z.2) - R' z.1 (r z.2)
        ∀ t ∈ interior (J ∩ J'),
          (∑ alpha : Fin dH, ∫ x, 2 * φ x ^ 2 * qH (H (t, x)) alpha *
            fderiv ℝ (fun z => qH (H z) alpha) (t, x) (1, 0)) ≤
            (∑ alpha : Fin dH, ∫ x, (φ x * qH (H (t, x)) alpha) ^ 2) +
              C * (∑ beta : Fin dS, ∫ x, (φ x * qS (S (t, x)) beta) ^ 2) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  obtain ⟨C, hC, hbound⟩ := Proofs.M03.lyF
    (M := U) qH qS
  refine ⟨C, hC, ?_⟩
  intro p φ hφ hφc hφU J J' F F' R R' hR hR' r H S t ht
  have hc : ∀ a ∈ ({p} : Finset U), Continuous φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (chartAt (V n) a).target := by
    intro a _
    rw [gFF hU]
    exact ⟨hφ, hφc, hφU⟩
  have hh := hbound {p} (fun _ => φ) hc J J' F F' R R' hR hR' t ht
  simpa only [r, H, S, Finset.sum_singleton,
    lNQ (𝓡 n) (cBV hU),
    lNR (𝓡 n) (cBV hU),
    extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq] using hh
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
theorem wQw
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ CF CW : ℝ, 0 ≤ CF ∧ 0 ≤ CW ∧
      ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
        letI := hNE
        letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
        letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
        ∀ (g : RiemannianMetric n U) (D : aO g)
          (g' : RiemannianMetric n U) (D' : aO g') (p : U) (x : V n), x ∈ U →
          let B0 := g.c7 (extChartAt (𝓡 n) p).symm
          let B1 := g'.c7 (extChartAt (𝓡 n) p).symm
          (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ M) →
          (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ M) →
          (∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
          (∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
          (∀ (H : FH n) (A : FA n) (S : FS n),
            (∑ alpha : Fin dS, ∑ i : Fin n, cbW qS
              (irH U hU g D g' D' p x H A S i) alpha ^ 2) ≤
              CF * ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2))) ∧
          (∀ (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) (ε : ℝ), 0 < ε →
            (∑ alpha : Fin dS, 2 * qS S alpha *
              irI U hU qS g D g' D' p x d H A S alpha) ≤
              ε * (∑ beta, d beta ^ 2) + (CW / ε + CW) *
                ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2))) := by
  obtain ⟨CF, CW, hCF, hCW, hbound⟩ := wQS qH qA qS ha M
  refine ⟨CF, CW, hCF, hCW, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x hx B0 B1 hj0 hj1 he0 he1
  let J0 := ah6 3 (fun z : ℝ × V n => B0 z.2) (0, x)
  let J1 := ah6 3 (fun z : ℝ × V n => B1 z.2) (0, x)
  have hM : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 0 B0 x)).trans (hj0 0 (by omega))
  have hJ0 : ‖J0‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    exact hj0 j (by omega)
  have hJ1 : ‖J1‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    exact hj1 j (by omega)
  have hb := hbound J0 J1 hJ0 hJ1 he0 he1
  constructor
  · intro H A S
    have hh := hb.1 H A S
    dsimp only [J0, J1, B0, B1] at hh
    rw [wQq U hU g D g' D' p x hx] at hh
    exact hh
  · intro d H A S ε hε
    have hh := hb.2 d H A S ε hε
    dsimp only [J0, J1, B0, B1] at hh
    rw [wQr U hU qS g D g' D' p x hx] at hh
    exact hh
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open scoped BigOperators
namespace PoincareMT.nD.aDt
theorem wRO {n : ℕ}
    (ad9 agM : Gamma n) (R0 R1 : Raw n) (A : FA n) (S : FS n)
    (hA : ag A = ad9 - agM) (hS : raw S = R0 - R1) (i j k : Fin n) :
    (∑ l : Fin n, b2i ad9 i R0 l l j k) -
        (∑ l : Fin n, b2i agM i R1 l l j k) =
      fVw ad9 S i j k + fVv R1 A i j k := by
  rw [lN8, lN8]
  dsimp only [fVw, fVv,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hA, hS]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, mul_sub, sub_mul]
  ring
theorem wT3 {n : ℕ} (G0 G1 : FH n)
    (hG0 : G0.IsInvertible) (hG1 : G1.IsInvertible) (P0 P1 : Gamma n) :
    ewr G0.inverse P0 - ewr G1.inverse P1 =
      ewr G0.inverse (P0 - P1) +
        isj G0.inverse
          (fun i j => G1.inverse (∑ k : Fin n, P1 i j k • EuclideanSpace.proj k))
          (G0 - G1) := by
  let L : (Fin n → Fin n → V n) →L[ℝ] FA n :=
    ContinuousLinearMap.a77
  change L (fun j i => G0.inverse (∑ k : Fin n, P0 i j k • EuclideanSpace.proj k)) -
      L (fun j i => G1.inverse (∑ k : Fin n, P1 i j k • EuclideanSpace.proj k)) =
    L (fun j i => G0.inverse (∑ k : Fin n, (P0 - P1) i j k • EuclideanSpace.proj k)) +
      L (fun j i => -G0.inverse
        ((G0 - G1) (G1.inverse (∑ k : Fin n, P1 i j k • EuclideanSpace.proj k))))
  rw [← map_sub, ← map_add]
  congr 1
  funext j i
  simp only [Pi.sub_apply, Pi.add_apply, sub_smul, Finset.sum_sub_distrib,
    sub_apply, map_sub, hG0.inverse_apply_self, hG1.self_apply_inverse]
  abel
theorem wSQ {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    (G0 G1 : FH n) (hG0 : G0.IsInvertible) (hG1 : G1.IsInvertible)
    (C0 C1 : Gamma n) (gamma : Gamma n) (R1 : Raw n)
    (d : Fin dS × Fin n → ℝ) (A : FA n) (S : FS n)
    (hC : C0 - C1 = fVs qS d +
      fVv R1 A + fVw gamma S) :
    ewr G0.inverse (fVI n C0) -
        ewr G1.inverse (fVI n C1) =
      gFQ qS G0.inverse gamma R1
        (fun i j => G1.inverse (∑ k : Fin n,
          fVI n C1 i j k • EuclideanSpace.proj k)) d (G0 - G1) A S := by
  rw [wT3 G0 G1 hG0 hG1, ← map_sub, hC, map_add, map_add,
    map_add, map_add]
  dsimp only [gFQ, jPU,
    jPV, jPW, LinearMap.comp_apply]
  abel
end PoincareMT.nD.aDt
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nD
variable {g0 : k5} (F : anL g0)
  (P : byI)
  (R : asF F.base.flow.metric (aST F.base))
local notation "G" => aza
  (I := aST F.base) (F := F.base.flow) R
include P
theorem prI (E0 : aHV g0)
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop)
    (H : cSS F) {r0 epsilon C A : ℝ}
    (hr0 : 0 < r0) (aao : r0 ≤ H.radius) (hrtime : r0 ^ 2 ≤ F.base.lifetime / 4)
    (hepsilon : 0 < epsilon) (hC : 0 < C) (hA : 0 < A)
    (adX : ∀ k, ∀ q : (G).point, q.1 ≤ (p k).1 →
      4 * (G).scalar (p k) ≤ (G).scalar q → dT3 (G) epsilon C A q) :
    Nonempty (cS5 (bo4 (G) p mo aG4)
      epsilon C H.kappa r0 1 ⊤) := by
  let S := bo4 (G) p mo aG4
  refine ⟨{
    epsilon_pos := hepsilon
    C_pos := hC
    aqS := H.aqS
    radius_pos := hr0
    branch := fun _ => wPG F.base P E0 R
    canonical := fun k => wOi (p k) (adX k)
    awW := A
    bGd := hA
    lM6_bound := ?_
    dp1 := ?_
    bXL := ?_
    asd_at_zero := ?_
    cJD := zero_lt_one
    eTU := wPH F.base P R
      p mo aG4 zero_le_one
    cSP := by simp
    aHW := fun T _ _ B _ => psM F P R
      p mo aG4 H aao hrtime T B
  }⟩
  · intro k t _ htime x tW
    exact (adX k ⟨t, x⟩ htime tW).lM6
  · intro k b t ht htime x tW
    have he := prL (I := aST F.base)
      (F := F.base.flow) R (flF F.base P R) b ht x
    exact (adX k ⟨t, ((G).box b).forward t ht x⟩ htime
      (tW.trans_eq he.symm)).doq b ht x rfl
  · intro B _
    exact Eventually.of_forall fun k => wPI F.base P R (p k)
      (B / Real.sqrt (S.scale k))
  · intro B _
    filter_upwards [psM F P R p mo aG4
      H aao hrtime 1 B] with k hk
    obtain ⟨slab⟩ := hk
    intro x hx
    have hzero : (0 : ℝ) ∈ Ioc (-1) 0 := by norm_num
    have h := slab.asd 0 hzero x hx
    rwa [slab.aL2 hzero x hx] at h
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem wN0 {eta : ℝ} (jh : 0 < eta) :
    ∃ aeY : ℝ, 0 < aeY ∧
      ∀ (M : Type u) [Qb M] [Qc E₃ M]
        [Qd (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (N : d9 g), N.epsilon < aeY →
        (∀ x ∈ N.carrier, |N.scale ^ 2 * N.connection.aF x - 1| < eta) ∧
        (∀ x ∈ closure N.carrier,
          |N.scale ^ 2 * N.connection.aF x - 1| ≤ eta) := by
  obtain ⟨aeY, aPB, aHs⟩ := wNV jh
  refine ⟨aeY, aPB, ?_⟩
  intro M _ _ _ _ g N hN
  have hpoint (q : aZ) (s : ℝ)
      (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
      |N.scale ^ 2 * N.connection.aF (N.cO (q, s)) - 1| < eta := by
    obtain ⟨gE, DE, V, hV, h0, hdom, hcoeff, hscalar⟩ :=
      N.lMY q s hs
    apply (show |DE.aF 0 - 1| < eta → _ from fun h => by
      rwa [hscalar] at h)
    apply aHs N.epsilon N.epsilon_pos hN
      (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
      N.aj0.close q s hs gE DE
    intro a b
    filter_upwards [hV.mem_nhds h0] with x hx
    have hc := congrArg (fun A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ =>
      A (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) (hcoeff x hx)
    exact hc.trans (N.lM0 q s (hdom x hx) a b)
  have o7 : ∀ x ∈ N.carrier,
      |N.scale ^ 2 * N.connection.aF x - 1| < eta := by
    intro x hx
    have h := hpoint (N.dD x).1 (N.dD x).2
      (N.aa3 x hx).2
    rwa [N.irg hx] at h
  refine ⟨o7, ?_⟩
  have hc : Qp (fun x => |N.scale ^ 2 * N.connection.aF x - 1|) :=
    ((continuous_const.mul (atH N.connection).continuous).sub
      continuous_const).abs
  exact closure_minimal (fun x hx => (o7 x hx).le)
    (isClosed_le hc continuous_const)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T3Space M] [Qi M] [Ql M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wNT
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (x : C.limit.rS.carrier) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
      fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
    Tendsto (fun k =>
      let z := (C.embedding k).aaF 0 (h0 k) x
      (((G).connection z.1).laplacian ((G).connection z.1).aF z.2 +
        2 * ((G).connection z.1).z6 z.2) /
          ((G).scalar (p (C.subsequence k))) ^ 2) atTop
      (𝓝 ((C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF x +
        2 * (C.limit.flow.connection 0).z6 x)) := by
  classical
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  let c := extChartAt (𝓡 3) x
  let z := c x
  have hz : z ∈ c.target := c.map_source (mem_extChartAt_source x)
  have hcx : (extChartAt (𝓡 3) x).symm z = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hzV, _, heq⟩ := C.limit.carrier.bDa
    (C.limit.flow.metric 0) x 0 z hz
  have hg : ∀ᶠ y in 𝓝 z, ∀ a b : Fin 3,
      g.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      C.limit.carrier.ahT x
        (fun _ y v w => (C.limit.flow.metric 0).inner y v w) a b (0, y) :=
    Filter.Eventually.mono (hVo.mem_nhds hzV) heq
  obtain ⟨j, hj⟩ := C.aoZ (isCompact_singleton (x := x))
  have a1K {k : ℕ} (hk : j ≤ k) : c.symm z ∈ C.exhaustion.space k := by
    rw [hcx]
    exact C.exhaustion.avu hk (hj (mem_singleton _))
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)), aO g,
        ∀ᶠ y in 𝓝 z, ∀ a b : Fin 3,
          gd.1.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) =
          azQ (C.embedding k) x a b (0, y) := by
    filter_upwards [eventually_ge_atTop j] with k hk
    obtain ⟨gk, Dk, Vk, dcz, irc, _, heqk⟩ :=
      (C.embedding k).bDa (C.exhaustion.ak0 k)
        x (h0 k) z ⟨hz, a1K hk⟩
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds irc) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have qO (r : ℕ) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => (gd k).1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) z) atTop
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) z)) := by
    erw [C.limit.carrier.bXw
      x _ 0 z g hg r a b]
    apply (prT R p mo aG4 C
      hJ x r a b (0, z) ⟨C.limit.zero_mem, hz⟩).congr'
    filter_upwards [hgd] with k hk
    have he : (fun y => (gd k).1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 z]
        (fun y => azQ (C.embedding k) x a b (0, y)) :=
      hk.mono (fun y hy => hy a b)
    exact (he.iteratedFDeriv ℝ r).self_of_nhds.symm
  have hn := aO.wNU
    (fun k => (gd k).2) D z (fun r _ =>
      RiemannianMetric.prU
        r z (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (qO r))
  have abE : D.laplacian D.aF z + 2 * D.z6 z =
      (C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF x +
        2 * (C.limit.flow.connection 0).z6 x := by
    simpa only [hcx] using C.limit.carrier.ird
      (C.limit.flow.metric 0) (C.limit.flow.connection 0) x 0 z hz g D hg
  rw [abE] at hn
  apply hn.congr'
  filter_upwards [hgd, eventually_ge_atTop j] with k hk hjk
  let A : (G).point → ℝ := fun y =>
    ((G).connection y.1).laplacian ((G).connection y.1).aF y.2 +
      2 * ((G).connection y.1).z6 y.2
  have ha := (C.embedding k).ird
    (C.exhaustion.ak0 k) x (h0 k) z ⟨hz, a1K hjk⟩ (gd k).1 (gd k).2 hk
  change (gd k).2.laplacian (gd k).2.aF z + 2 * (gd k).2.z6 z =
    A ((C.embedding k).aaF 0 (h0 k) ((extChartAt (𝓡 3) x).symm z)) /
      ((G).scalar (p (C.subsequence k))) ^ 2 at ha
  rw [hcx] at ha
  exact ha
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T3Space M] [Qi M] [Ql M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wNY
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (x : C.limit.rS.carrier) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
      fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
    Tendsto (fun k =>
      let z := (C.embedding k).aaF 0 (h0 k) x
      aje ((G).metric z.1) ((G).connection z.1) z.2 /
        ((G).scalar (p (C.subsequence k))) ^ (3 / 2 : ℝ)) atTop
      (𝓝 (aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) x)) := by
  classical
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  let c := extChartAt (𝓡 3) x
  let z := c x
  have hz : z ∈ c.target := c.map_source (mem_extChartAt_source x)
  have hcx : (extChartAt (𝓡 3) x).symm z = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hzV, _, heq⟩ := C.limit.carrier.bDa
    (C.limit.flow.metric 0) x 0 z hz
  have hg : ∀ᶠ y in 𝓝 z, ∀ a b : Fin 3,
      g.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      C.limit.carrier.ahT x
        (fun _ y v w => (C.limit.flow.metric 0).inner y v w) a b (0, y) :=
    Filter.Eventually.mono (hVo.mem_nhds hzV) heq
  obtain ⟨j, hj⟩ := C.aoZ (isCompact_singleton (x := x))
  have a1K {k : ℕ} (hk : j ≤ k) : c.symm z ∈ C.exhaustion.space k := by
    rw [hcx]
    exact C.exhaustion.avu hk (hj (mem_singleton _))
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)), aO g,
        ∀ᶠ y in 𝓝 z, ∀ a b : Fin 3,
          gd.1.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) =
          azQ (C.embedding k) x a b (0, y) := by
    filter_upwards [eventually_ge_atTop j] with k hk
    obtain ⟨gk, Dk, Vk, dcz, irc, _, heqk⟩ :=
      (C.embedding k).bDa (C.exhaustion.ak0 k)
        x (h0 k) z ⟨hz, a1K hk⟩
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds irc) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have qO (r : ℕ) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => (gd k).1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) z) atTop
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) z)) := by
    erw [C.limit.carrier.bXw
      x _ 0 z g hg r a b]
    apply (prT R p mo aG4 C
      hJ x r a b (0, z) ⟨C.limit.zero_mem, hz⟩).congr'
    filter_upwards [hgd] with k hk
    have he : (fun y => (gd k).1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 z]
        (fun y => azQ (C.embedding k) x a b (0, y)) :=
      hk.mono (fun y hy => hy a b)
    exact (he.iteratedFDeriv ℝ r).self_of_nhds.symm
  have hn := aO.wNZ
    (fun k => (gd k).2) D z (fun r _ =>
      RiemannianMetric.prU
        r z (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (qO r))
  have abE : g.cV z (D.gradient D.aF z) =
      aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) x := by
    rw [← dEm]
    simpa only [hcx] using C.limit.carrier.irf
      (C.limit.flow.metric 0) (C.limit.flow.connection 0) x 0 z hz g D hg
  rw [abE] at hn
  apply hn.congr'
  filter_upwards [hgd, eventually_ge_atTop j] with k hk hjk
  rw [← dEm]
  let A : (G).point → ℝ := fun y =>
    aje ((G).metric y.1) ((G).connection y.1) y.2
  have ha := (C.embedding k).irf
    (C.exhaustion.ak0 k) x (h0 k) z ⟨hz, a1K hjk⟩ (gd k).1 (gd k).2 hk
  change aje (gd k).1 (gd k).2 z =
    A ((C.embedding k).aaF 0 (h0 k) ((extChartAt (𝓡 3) x).symm z)) /
      ((G).scalar (p (C.subsequence k))) ^ (3 / 2 : ℝ) at ha
  rw [hcx] at ha
  exact ha
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afaP :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaQ :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afaR :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afaS :
    Qk ℝ (afh 3) := Prod.normedSpace
theorem wJN
    (g : RiemannianMetric 3 E) (D : aO g)
    (f : Qq (𝓡 3) (𝓡 3) E E ∞) {x : E} (hx : x ∈ f.source)
    (C : ℝ) (u v : E)
    (hJ : aax (g.c7 f) x ∈ bk6 C u v) :
    aax g.jd (f x) ∈ bk6 C
      (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
  have hinv : ∀ y ∈ f.source, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := by
    intro y hy
    exact ⟨(f.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  obtain ⟨gE, DE, V, hV, hxV, hsub, d7⟩ :=
    RiemannianMetric.aIZ f.open_source hx (g.c7 f)
      (fun y hy => (g.aii
        (f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hy))).contDiffWithinAt)
      (fun y _ a b => g.symm (f y) _ _)
      (fun y hy a ha => by
        apply g.pos (f y)
        intro hz
        apply ha
        apply (hinv y hy).injective
        rw [map_zero]
        exact hz)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 f :=
    eventually_of_mem (hV.mem_nhds hxV) d7
  have htwo : aax gE.jd x =
      aax (g.c7 f) x := by
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  have ad5 (y : E) (hy : y ∈ V) (a b : E) :
      gE.inner y a b = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y a)
        (mfderiv (𝓡 3) (𝓡 3) f y b) := congrArg (fun B => B a b) (d7 y hy)
  have hscalar := (iqF DE D
    (f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx))
    (eventually_of_mem (hV.mem_nhds hxV) (fun y hy => hinv y (hsub hy)))
    (eventually_of_mem (hV.mem_nhds hxV) ad5)).1
  have b1Q : DE.oH x u v =
      D.oH (f x) (mfderiv (𝓡 3) (𝓡 3) f x u)
        (mfderiv (𝓡 3) (𝓡 3) f x v) := by
    unfold aO.oH
    rw [DE.bdj D hV (f.contMDiffOn.mono hsub) ad5 hxV,
      ad5 x hxV u u, ad5 x hxV v v, ad5 x hxV u v]
  have hlocal : aax gE.jd x ∈ bk6 C u v := htwo ▸ hJ
  have pqA := hlocal.2.2
  simp only [gE4, ev9 DE,
    dBT DE] at pqA
  have aby : DE.oH x u v < C⁻¹ * DE.aF x :=
    sub_pos.mp pqA
  rw [b1Q, ← hscalar] at aby
  refine ⟨g.akx (f x), hJ.2.1, ?_⟩
  simp only [gE4, ev9 D, dBT D]
  exact sub_pos.mpr aby
theorem wJO {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (F : bY 3 E J) (x : E) :
    Qg (fun t => aax (F.metric t).jd x) J := by
  have hid (g : RiemannianMetric 3 E) : g.c7 id = g.jd := by
    ext y v w
    simp only [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  have h := jOz hJ F isOpen_univ
    (contMDiff_id.contMDiffOn (s := univ)) (mem_univ x)
  simpa only [hid] using h
theorem jNP {g0 : k5}
    (S : agj g0) {C theta : ℝ}
    (hC : 0 < C) (aWv : 0 ≤ theta) (lX : theta < 1) :
    ∃ x u v : E,
      Qv ((fun t => aax (S.flow.metric t).jd x) ''
        Icc (0 : ℝ) theta) ∧
      ∀ t ∈ Icc (0 : ℝ) theta,
        aax (S.flow.metric t).jd x ∈ bk6 C u v := by
  obtain ⟨f, hx, _hcompact, aby⟩ := wJM S hC aWv lX
  let u := mfderiv (𝓡 3) (𝓡 3) f 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
  let v := mfderiv (𝓡 3) (𝓡 3) f 0 (EuclideanSpace.basisFun (Fin 3) ℝ 2)
  have afe := wJO
    (uniqueDiffOn_Ico 0 S.flow.base.lifetime) S.flow.base.flow (f 0)
  have hsub : Icc (0 : ℝ) theta ⊆ Ico (0 : ℝ) S.flow.base.lifetime := by
    rw [S.aNY]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt lX⟩
  refine ⟨f 0, u, v, isCompact_Icc.image_of_continuousOn (afe.mono hsub), ?_⟩
  intro t ht
  exact wJN (S.flow.metric t) (S.flow.connection t) f hx C
    (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 2) (aby t ht)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
noncomputable local instance afbL :
    Qe (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbM :
    Qk ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem wKI
    {g0 : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta K : ℝ}
    (Q : azy g0 S g tip scale eta) (cQ : eta ≤ 1 / 4)
    (hK : 0 ≤ K) (kq : ∀ x, g0.connection.iQ x ≤ K)
    {N : Type*} [Qb N] [Qc E N] [Qd (𝓡 3) ∞ N]
    [T2Space N] (h : RiemannianMetric 3 N) (D : aO h)
    (a : Qq (𝓡 3) (𝓡 3) E N ∞)
    (hsub : a.source ⊆ g0.metric.ball 0 eta⁻¹)
    (ace : EqOn (h.c7 a) Q.a0U a.source)
    {x : E} (hx : x ∈ a.source) :
    |D.aF (a x)| ≤ 72 * (K + 3) := by
  have horder : 2 ≤ ⌊eta⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, inv_eq_one_div, le_div_iff₀ Q.aIP]
    linarith
  have hinv (y : E) (hy : y ∈ a.source) :
      (mfderiv (𝓡 3) (𝓡 3) a y).IsInvertible :=
    ⟨(a.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  obtain ⟨gE, DE, V, hV, hxV, hVa, d7⟩ :=
    RiemannianMetric.aIZ a.open_source hx (h.c7 a)
      (fun y hy => (h.aii
        (a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds hy))).contDiffWithinAt)
      (fun y _ v w => h.symm (a y) _ _)
      (fun y hy v hv => by
        apply h.pos (a y)
        intro hz
        apply hv
        apply (hinv y hy).injective
        rw [map_zero]
        exact hz)
  have hcoeff : gE.jd =ᶠ[𝓝 x] Q.a0U :=
    eventually_of_mem (hV.mem_nhds hxV)
      (fun y hy => (d7 y hy).trans (ace (hVa hy)))
  have zL : aUL g0.metric gE =ᶠ[𝓝 x]
      (fun (y : E) (v : Fin 2 → E) =>
        scale⁻¹ ^ 2 * dcU g Q.map y v - g0.metric.inner y (v 0) (v 1)) := by
    filter_upwards [hcoeff] with y hy
    funext v
    change gE.jd y (v 0) (v 1) - _ = _
    rw [hy]
    rfl
  have yJ (j : ℕ) (hj : j ≤ 2) :
      g0.metric.acp (g0.connection.aaC
        (aUL g0.metric gE) j) x ≤ eta := by
    have heq := (M36.eTz
      g0.connection zL j).self_of_nhds
    have hn : g0.metric.acp (g0.connection.aaC
        (aUL g0.metric gE) j) x =
        g0.metric.acp (g0.connection.aaC
          (fun y v => scale⁻¹ ^ 2 * dcU g Q.map y v -
            g0.metric.inner y (v 0) (v 1)) j) x := by
      unfold RiemannianMetric.acp
      rw [heq]
      rfl
    rw [hn]
    exact (Q.pqO (hsub hx) (hj.trans horder)).le
  have hscalar := (iqG DE D hV
    (a.contMDiffOn.mono hVa) (fun y hy => hinv y (hVa hy))
    (fun y hy v w => congrArg (fun B => B v w) (d7 y hy)) hxV).1
  rw [hscalar]
  exact wKj g0.connection DE x Q.aIP.le
    cQ hK (kq x) yJ
theorem pqE
    {g0 : k5} (estimate : aHV g0) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (S : l5.{u})
      (g : RiemannianMetric 3 S.carrier) (tip : S.carrier) (scale eta : ℝ)
      (Q : azy g0 S g tip scale eta), eta ≤ 1 / 4 →
      ∀ {N : Type*} [Qb N] [Qc E N] [Qd (𝓡 3) ∞ N]
        [T2Space N] (h : RiemannianMetric 3 N) (D : aO h)
        (a : Qq (𝓡 3) (𝓡 3) E N ∞),
      a.source ⊆ g0.metric.ball 0 eta⁻¹ →
      EqOn (h.c7 a) Q.a0U a.source →
      ∀ y ∈ a.target, D.aF y ≤ M := by
  obtain ⟨K, hK, kq⟩ := estimate.fUt 0
  simp only [aO.aXU] at kq
  refine ⟨72 * (K + 3), by linarith, ?_⟩
  intro S g tip scale eta Q cQ N _ _ _ _ h D a hsub ace y hy
  have hb := wKI Q cQ hK kq h D a hsub ace
    (a.map_target hy)
  rw [a.right_inv hy] at hb
  exact (le_abs_self _).trans hb
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afaX :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaY :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afaZ :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afa0 :
    Qk ℝ (afh 3) := Prod.normedSpace
theorem wJR (P : aqZ.{u})
    (C : ℝ) (u v : E) {model : Set (afh 3)} (oq : Qv model)
    (aby : model ⊆ bk6 C u v)
    {K H r a b Z : ℝ} (hK : 0 < K) (hH : 0 < H) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 ≤ b) (hZ : 1 ≤ Z) :
    ∃ delta tau : ℝ, 0 < delta ∧ 0 < tau ∧
      ∀ (M : Type u) [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ {T : ℝ}, 0 < T → T ≤ H → T ≤ tau → ∀ F : bY 3 M (Icc 0 T),
      ∀ e : Qq (𝓡 3) (𝓡 3) E M ∞,
      (∀ j ≤ 2, ∀ y ∈ e.target, (F.connection 0).aah j y ≤ K) →
      ∀ {V : Set E}, IsOpen V → V ⊆ e.source →
      (∀ y ∈ V, Qv (closure ((F.metric 0).ball (e y) r))) →
      (∀ y ∈ V, closure ((F.metric 0).ball (e y) r) ⊆ e.target) →
      (∀ y ∈ V, ∀ w, a * ‖w‖ ^ 2 ≤ (F.metric 0).c7 e y w w) →
      (∀ y ∈ V, ∀ w, (F.metric 0).c7 e y w w ≤ b * ‖w‖ ^ 2) →
      (∀ y ∈ V, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j ((F.metric 0).c7 e) y‖ ≤ Z) →
      ∀ x ∈ V, ∀ J ∈ model,
      ‖aax ((F.metric 0).c7 e) x - J‖ ≤ delta →
      (∀ c ∈ Ioc (0 : ℝ) T,
        (∀ s ∈ Ico (0 : ℝ) c, ∃ p q : Qj (𝓡 3) (e x),
          aO.afl (F.metric s) (e x) p q ∧
          (F.connection s).oH (e x) p q <
            C⁻¹ * (F.connection s).aF (e x)) →
        ∀ s ∈ Icc (0 : ℝ) c, ∀ y ∈ e.target, (F.connection s).iQ y ≤ K) →
      (∀ t ∈ Icc (0 : ℝ) T,
        aax ((F.metric t).c7 e) x ∈ bk6 C u v) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ e.target, (F.connection t).iQ y ≤ K) := by
  obtain ⟨_, L, _, hL, hmod⟩ := lMe P 2 hK hH hr ha hb hZ
  obtain ⟨d, tau, hd, kB, bs7⟩ :=
    pqz C u v oq aby hL
  obtain ⟨d0, hd0, lMf⟩ := jOx C u v oq aby
  refine ⟨min d d0, tau, lt_min hd hd0, kB, ?_⟩
  intro M _ _ _ _ _ T hT hTH b2c F e z5 V hV hsub hcompact lU
    jG j4 qO x hx J hJ iJ dcT
  let f : ℝ → afh 3 := fun t => aax ((F.metric t).c7 e) x
  have hinv : ∀ y ∈ e.source, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible := by
    intro y hy
    exact ⟨(e.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  have adH (s : ℝ) (hs : f s ∈ bk6 C u v) :
      ∃ p q : Qj (𝓡 3) (e x),
        aO.afl (F.metric s) (e x) p q ∧
        (F.connection s).oH (e x) p q <
          C⁻¹ * (F.connection s).aF (e x) :=
    jOy (F.metric s) (F.connection s)
      e.open_source e.contMDiffOn hinv (hsub hx) C u v hs
  have hcont : Qg f (Icc (0 : ℝ) T) :=
    jOz (uniqueDiffOn_Icc hT) F e.open_source e.contMDiffOn
      (hsub hx)
  have hzero : f 0 ∈ bk6 C u v :=
    lMf J hJ _ (iJ.trans (min_le_right _ _))
  have aas : MapsTo f (Icc (0 : ℝ) T) (bk6 C u v) := by
    apply hcont.po4 (lMg C u v) hzero
    intro c hc bFZ
    have kq := dcT c hc (fun s hs => adH s (bFZ hs))
    let G := Poincare.Geometry.bY.ad8.asr F
      (Icc_subset_Icc le_rfl hc.2) ordConnected_Icc
      (show (Icc (0 : ℝ) c).Nontrivial from ⟨0, ⟨le_rfl, hc.1.le⟩,
        c, ⟨hc.1.le, le_rfl⟩, hc.1.ne⟩)
    apply bs7 (fun s => (F.metric s).c7 e) x J hJ
      (iJ.trans (min_le_left _ _)) c hc.1.le (hc.2.trans b2c)
    intro j hj
    have h := (hmod M hc.1 (hc.2.trans hTH) G e kq z5 hV hsub hcompact
      lU jG j4 qO j hj x hx).2 0 ⟨le_rfl, hc.1.le⟩ c ⟨hc.1.le, le_rfl⟩
    simpa only [G, Poincare.Geometry.bY.ad8.asr, sub_zero,
      abs_of_nonneg hc.1.le] using h
  refine ⟨fun t ht => aas ht, ?_⟩
  exact dcT T ⟨hT, le_rfl⟩ (fun s hs => adH s (aas ⟨hs.1, hs.2.le⟩))
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.rH
theorem wEO
    {F : kW.{u}} {C : l5.{u}}
    {origin scale B : ℝ} {U : Set C.carrier} {ι : Type v}
    (b : ι → ℝ) (e : ∀ i, rJ F C origin scale (Ico 0 (b i)) U)
    (hB : 0 < B) (hcover : ∀ s ∈ Ico 0 B, ∃ i, s < b i)
    (oC : ∀ i j (hi : 0 < b i) (hj : 0 < b j), ∀ x ∈ U,
      (e i).forward 0 ⟨le_rfl, hi⟩ x = (e j).forward 0 ⟨le_rfl, hj⟩ x) :
    ∃ E : rJ F C origin scale (Ico 0 B) U,
      ∀ i s (hs : s ∈ Ico 0 (b i)) (hs' : s ∈ Ico 0 B), ∀ x ∈ U,
        E.forward s hs' x = (e i).forward s hs x := by
  classical
  let pick (s : ℝ) (hs : s ∈ Ico 0 B) : ι := Classical.choose (hcover s hs)
  have bmn (s : ℝ) (hs : s ∈ Ico 0 B) : s ∈ Ico 0 (b (pick s hs)) :=
    ⟨hs.1, Classical.choose_spec (hcover s hs)⟩
  let forward (s : ℝ) (hs : s ∈ Ico 0 B) := (e (pick s hs)).forward s (bmn s hs)
  let inverse (s : ℝ) (hs : s ∈ Ico 0 B) := (e (pick s hs)).inverse s (bmn s hs)
  have hmatch (s : ℝ) (hs : s ∈ Ico 0 B) (i : ι) (hi : s < b i)
      (x : C.carrier) (hx : x ∈ U) :
      forward s hs x = (e i).forward s ⟨hs.1, hi⟩ x := by
    apply ebb (e (pick s hs)) (e i) hs.1
      (fun _ ht => ⟨ht.1, ht.2.trans_lt (bmn s hs).2⟩)
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hi⟩) x hx hx
    exact oC (pick s hs) i (hs.1.trans_lt (bmn s hs).2) (hs.1.trans_lt hi) x hx
  have jg := (e (pick 0 ⟨le_rfl, hB⟩)).iO
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    dsimp only
    linarith [(div_lt_div_iff_of_pos_right jg).mpr hst]
  let E : rJ F C origin scale (Ico 0 B) U := {
    iO := jg
    aJd := ordConnected_Ico
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      exact (e (pick s hs)).afN (mem_image_of_mem _ (bmn s hs))
    forward := forward
    inverse := inverse
    aa6 := fun s hs => (e (pick s hs)).aa6 s (bmn s hs)
    yF := fun s hs => (e (pick s hs)).yF s (bmn s hs)
    tA := fun s hs => (e (pick s hs)).tA s (bmn s hs)
    z7 := fun s hs => (e (pick s hs)).z7 s (bmn s hs)
    aNd := by
      intro a d had hJ hNo s hs t ht hs' ht' x hx
      obtain ⟨i, hi⟩ := hcover (max s t) ⟨le_max_of_le_left hs.1, max_lt hs.2 ht.2⟩
      have hsi : s < b i := (le_max_left _ _).trans_lt hi
      have hti : t < b i := (le_max_right _ _).trans_lt hi
      rw [hmatch s hs i hsi x hx, hmatch t ht i hti x hx]
      exact (e i).aNd a d had hJ hNo
        s ⟨hs.1, hsi⟩ t ⟨ht.1, hti⟩ hs' ht' x hx
    bcA := by
      intro s hs hT _ aXo
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hcover s hs
      rw [hmatch s hs i hi x hx]
      obtain ⟨t, ht, hts⟩ := aXo
      exact (e i).bcA s ⟨hs.1, hi⟩ hT
        ⟨t, ⟨ht.1, hts.trans hi⟩, hts⟩ (mem_image_of_mem _ hx)
    aVR := by
      intro s hs hT _ t ht ht' x hx
      obtain ⟨i, hi⟩ := hcover s hs
      have hti : t < b i := (lB.lt_iff_lt.mp ht'.2).trans hi
      rw [hmatch t ht i hti x hx]
      exact (e i).aVR s ⟨hs.1, hi⟩ hT t ⟨ht.1, hti⟩ ht' x hx
    aY5 := by
      intro s hs hT _ t ht ht' x hx
      obtain ⟨i, hi⟩ := hcover s hs
      have hti : t < b i := (lB.lt_iff_lt.mp ht'.2).trans hi
      rw [hmatch t ht i hti x hx, hmatch s hs i hi x hx]
      exact (e i).aY5 s ⟨hs.1, hi⟩ hT t ⟨ht.1, hti⟩ ht' x hx
  }
  exact ⟨E, fun i s hs hs' x hx => hmatch s hs' i hs.2 x hx⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
local notation "V" => aaT 3
noncomputable local instance afcl : Qe V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afcm : Qk ℝ V :=
  ContinuousLinearMap.toNormedSpace
theorem wMV
    {fseq : ℕ → ℝ × E → V} {b : ℝ × E → V} {U : Set (ℝ × E)}
    (h : aCh fseq b atTop U)
    (m : ℕ) {K : Set (ℝ × E)} (hK : Qv K) (hKU : K ⊆ U) :
    Qr
      (fun k p => iteratedFDeriv ℝ m (fun x => fseq k (p.1, x)) p.2)
      (fun p => iteratedFDeriv ℝ m (fun x => b (p.1, x)) p.2) atTop K := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := V) (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E)
  have kL := P.uniformContinuous.comp_tendstoUniformlyOn (h.aX1 m K hK hKU)
  apply (kL.congr ?_).congr_right ?_
  · filter_upwards [h.bMy K hK hKU] with k hk
    intro p hp
    apply ContinuousMultilinearMap.ext
    intro v
    exact (Poincare.Analysis.bPq (fseq k) (hk p hp) m v).symm
  · intro p hp
    apply ContinuousMultilinearMap.ext
    intro v
    exact (Poincare.Analysis.bPq b
      (h.smooth.contDiffAt (h.isOpen.mem_nhds (hKU hp))) m v).symm
set_option maxHeartbeats 800000 in
theorem wMW
    {fseq : ℕ → ℝ × E → V} {b : ℝ × E → V} {T T0 : ℝ}
    (hT0 : 0 ≤ T0) (dpT : T0 < T)
    (hconv : aCh fseq b atTop (Ioo 0 T ×ˢ univ))
    (m : ℕ) {K : Set E} (hK : Qv K)
    (ahL : Qr
      (fun k x => iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x)
      (fun x => iteratedFDeriv ℝ m (fun y => b (0, y)) x) atTop K)
    (aYI : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Ioo 0 T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun y => fseq k (t, y)) x -
          iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x‖ ≤ L * t) :
    Qr
      (fun k p => iteratedFDeriv ℝ m (fun y => fseq k (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ m (fun y => b (p.1, y)) p.2) atTop (Icc 0 T0 ×ˢ K) := by
  let A (k : ℕ) (p : ℝ × E) := iteratedFDeriv ℝ m (fun y => fseq k (p.1, y)) p.2
  let B (p : ℝ × E) := iteratedFDeriv ℝ m (fun y => b (p.1, y)) p.2
  have hT : 0 < T := hT0.trans_lt dpT
  obtain ⟨L, hL, hmod⟩ := aYI
  have abE (t : ℝ) (ht : t ∈ Ico 0 T) (x : E) (hx : x ∈ K) :
      dist (B (t, x)) (B (0, x)) ≤ L * t := by
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · subst t
      simp only [dist_self, mul_zero, le_refl]
    · rw [dist_eq_norm]
      exact le_of_tendsto
        (((lMJ hconv (p := (t, x))
          ⟨⟨hpos, ht.2⟩, mem_univ x⟩ m).sub (ahL.tendsto_at hx)).norm)
        (hmod.mono fun k hk => hk t ⟨hpos, ht.2⟩ x hx)
  change TendstoUniformlyOn A B atTop (Icc 0 T0 ×ˢ K)
  rw [Metric.tendstoUniformlyOn_iff]
  intro eta jh
  have hL1 : 0 < L + 1 := by linarith
  let d := min (T / 2) ((eta / 6) / (L + 1))
  have hd : 0 < d := lt_min (half_pos hT) (div_pos (by positivity) hL1)
  have aa9 : Icc d T0 ×ˢ K ⊆ Ioo 0 T ×ˢ (univ : Set E) := by
    intro p hp
    exact ⟨⟨hd.trans_le hp.1.1, hp.1.2.trans_lt dpT⟩, mem_univ _⟩
  have hinterior := Metric.tendstoUniformlyOn_iff.mp
    (wMV hconv m
      (isCompact_Icc.prod hK) aa9) eta jh
  have wMX := Metric.tendstoUniformlyOn_iff.mp ahL (eta / 3) (by positivity)
  filter_upwards [hmod, hinterior, wMX] with k hk hki hk0
  rintro ⟨t, x⟩ ht
  by_cases hdt : d ≤ t
  · exact hki (t, x) ⟨⟨hdt, ht.1.2⟩, ht.2⟩
  · have htd : t < d := lt_of_not_ge hdt
    have cQ : L * t < eta / 6 := by
      have hratio : t < (eta / 6) / (L + 1) := htd.trans_le (min_le_right _ _)
      have hmul := (lt_div_iff₀ hL1).mp hratio
      nlinarith [ht.1.1]
    have akM : dist (A k (0, x)) (A k (t, x)) ≤ L * t := by
      rcases eq_or_lt_of_le ht.1.1 with hzero | hpos
      · change 0 = t at hzero
        subst t
        simp only [dist_self, mul_zero, le_refl]
      · rw [dist_comm, dist_eq_norm]
        exact hk t ⟨hpos, ht.1.2.trans_lt dpT⟩ x ht.2
    have hlim := abE t ⟨ht.1.1, ht.1.2.trans_lt dpT⟩ x ht.2
    have wMY := hk0 x ht.2
    have adp := (dist_triangle (B (t, x)) (B (0, x)) (A k (t, x))).trans
      (add_le_add le_rfl (dist_triangle (B (0, x)) (A k (0, x)) (A k (t, x))))
    change dist (B (t, x)) (A k (t, x)) < eta
    change dist (B (0, x)) (A k (0, x)) < eta / 3 at wMY
    linarith
theorem wMZ
    {g0 : k5} (S : ao0 g0)
    {fseq : ℕ → ℝ × E → V} {T T0 : ℝ}
    (hT0 : 0 ≤ T0) (dpT : T0 < T)
    (hconv : aCh fseq
      (fun p => (S.flow.metric p.1).jd p.2) atTop
      (Ioo 0 T ×ˢ univ))
    (m : ℕ) {K : Set E} (hK : Qv K)
    (ahL : Qr
      (fun k x => iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x)
      (iteratedFDeriv ℝ m g0.metric.jd) atTop K)
    (aYI : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Ioo 0 T, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun y => fseq k (t, y)) x -
          iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x‖ ≤ L * t) :
    Qr
      (fun k p => iteratedFDeriv ℝ m (fun y => fseq k (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ m (S.flow.metric p.1).jd p.2)
      atTop (Icc 0 T0 ×ˢ K) := by
  apply wMW hT0 dpT hconv m hK
    (by simpa only [S.aPW] using ahL) aYI
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH.aZ3
local notation "E" => cZ
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta R : ℝ}
  {Q : azy g₀ S g tip scale eta}
theorem wLZ (D : aZ3 Q R) :
    mfderiv (𝓡 3) (𝓡 3) D.map 0 = D.frame.toContinuousLinearMap := by
  have h0 : (0 : E) ∈ Metric.ball 0 R := Metric.mem_ball_self D.radius_pos
  have hm := (D.smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds h0)).mdifferentiableAt (by simp)
  have lC : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) tip) (D.map 0) := by
    rw [D.map_zero]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ tip)
  have hd := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) 0 lC hm
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (fun v => extChartAt (𝓡 3) tip (D.map v)) 0 =
    (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) tip) (D.map 0)).comp
      (mfderiv (𝓡 3) (𝓡 3) D.map 0) at hd
  rw [D.doj.fderiv, D.map_zero, mfderiv_extChartAt_self,
    ContinuousLinearMap.id_comp] at hd
  exact hd.symm
theorem wL0 (D : aZ3 Q R) :
    fderiv ℝ D.aMl 0 =
      (mfderiv (𝓡 3) (𝓡 3) Q.inverse tip).comp D.frame.toContinuousLinearMap := by
  have h0 : (0 : E) ∈ Metric.ball 0 R := Metric.mem_ball_self D.radius_pos
  have hm := (D.smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds h0)).mdifferentiableAt (by simp)
  have hi := (Q.yF.contMDiffAt
    (Q.toPartialDiffeomorph.open_target.mem_nhds (D.map_mem 0 h0))).mdifferentiableAt (by simp)
  have hd := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) 0 hi hm
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ D.aMl 0 =
    (mfderiv (𝓡 3) (𝓡 3) Q.inverse (D.map 0)).comp
      (mfderiv (𝓡 3) (𝓡 3) D.map 0) at hd
  rw [D.wLZ] at hd
  let wL1 : S.carrier → E →L[ℝ] E := fun p => mfderiv (𝓡 3) (𝓡 3) Q.inverse p
  have hpoint : (mfderiv (𝓡 3) (𝓡 3) Q.inverse (D.map 0) : E →L[ℝ] E) =
      mfderiv (𝓡 3) (𝓡 3) Q.inverse tip :=
    congrArg wL1 D.map_zero
  exact hd.trans (congrArg (fun A : E →L[ℝ] E => A.comp D.frame.toContinuousLinearMap) hpoint)
theorem pqq (D : aZ3 Q R) (v w : E) :
    Q.a0U 0 (fderiv ℝ D.aMl 0 v) (fderiv ℝ D.aMl 0 w) =
      inner ℝ v w := by
  have h0 : (0 : E) ∈ g₀.metric.ball 0 eta⁻¹ := by
    rw [M36.bf2 g₀ (inv_pos.mpr Q.aIP)]
    exact Metric.mem_ball_self ((M36.bPU g₀ _).mpr
      (inv_pos.mpr Q.aIP))
  let e := Q.toPartialDiffeomorph
  have heD : e.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨e.mdifferentiableOn (by simp), e.symm.mdifferentiableOn (by simp)⟩
  have hcancel := heD.comp_symm_deriv (e.map_source h0)
  change (mfderiv (𝓡 3) (𝓡 3) Q.map (Q.inverse (Q.map 0))).comp
    (mfderiv (𝓡 3) (𝓡 3) Q.inverse (Q.map 0)) = ContinuousLinearMap.id ℝ E at hcancel
  rw [Q.tA h0, Q.cuI] at hcancel
  have hframe (a : E) : mfderiv (𝓡 3) (𝓡 3) Q.map 0
      (fderiv ℝ D.aMl 0 a) = D.frame a := by
    rw [D.wL0]
    exact congrArg (fun L => L (D.frame a)) hcancel
  rw [Q.lMu, hframe v, hframe w]
  have aar := D.lMC v w
  rw [Q.aOH.bHH] at aar
  have hpoint := congrArg
    (fun p : S.carrier => scale⁻¹ ^ 2 * g.inner p (D.frame v) (D.frame w)) Q.cuI
  exact hpoint.trans aar
end PoincareMT.rH.aZ3
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" => cZ
theorem wMg (g₀ : k5) (v : E) :
    g₀.metric.og (fun t : ℝ => cbU g₀ (t • v)) univ := by
  intro t _
  let R := ‖v‖ + ‖t • v‖ + 1
  have hexp : ∀ w ∈ Metric.ball (0 : E) R, ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ γ : ℝ → E,
      g₀.metric.og γ (Ioo (-epsilon) (1 + epsilon)) ∧ γ 0 = 0 ∧
      Qm (fun s => extChartAt (𝓡 3) (0 : E) (γ s))
        ((ContinuousLinearEquiv.refl ℝ E) w) 0 ∧
      γ 1 = cbU g₀ w := by
    intro w _
    simpa only [cZ, extChartAt_self_eq, modelWithCornersSelf_coe,
      id_eq, ContinuousLinearEquiv.refl_apply] using pq4 g₀ w
  apply g₀.metric.nYu 0 (ContinuousLinearEquiv.refl ℝ E)
    (cbU g₀) hexp (v := v)
  · simp only [Metric.mem_ball, dist_zero_right, R]
    linarith [norm_nonneg (t • v)]
  · simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, R]
    linarith [norm_nonneg v]
noncomputable def bTQ (g₀ : k5) (L : E ≃L[ℝ] E) :
    E → E := cbU g₀ ∘ L
theorem iq1 (g₀ : k5) (L : E ≃L[ℝ] E) :
    Qo ℝ ∞ (bTQ g₀ L) :=
  (prb g₀).comp L.contDiff
theorem wMh (g₀ : k5) (L : E ≃L[ℝ] E) :
    bTQ g₀ L 0 = 0 := by
  simp only [bTQ, Function.comp_apply, map_zero,
    gFf]
theorem wMi
    (g₀ : k5) (L : E ≃L[ℝ] E) :
    HasFDerivAt (bTQ g₀ L) L.toContinuousLinearMap 0 := by
  have hd : HasFDerivAt (cbU g₀) (ContinuousLinearMap.id ℝ E) (L 0) :=
    by simpa only [map_zero] using prc g₀
  simpa only [bTQ, ContinuousLinearMap.id_comp] using
    hd.comp 0 L.hasFDerivAt
noncomputable def cuP (g₀ : k5) (L : E ≃L[ℝ] E)
    (z : E × ℝ) : E × E :=
  (bTQ g₀ L (z.2 • z.1),
    fderiv ℝ (bTQ g₀ L) (z.2 • z.1) z.1)
theorem lMH (g₀ : k5) (L : E ≃L[ℝ] E) :
    Qo ℝ ∞ (cuP g₀ L) := by
  have he := iq1 g₀ L
  have harg : ContDiff ℝ ∞ (fun z : E × ℝ => z.2 • z.1) := by fun_prop
  exact (he.comp harg).prodMk
    (((he.fderiv_right (m := ∞) (by simp)).comp harg).clm_apply contDiff_fst)
theorem prd
    (g₀ : k5) (L : E ≃L[ℝ] E) (v : E) (t : ℝ) :
    cuP g₀ L (v, t) =
      (bTQ g₀ L (t • v),
        deriv (fun s => bTQ g₀ L (s • v)) t) := by
  have hd := ((iq1 g₀ L).differentiable (by simp)
    (t • v)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
  refine Prod.ext rfl ?_
  simpa only [cuP, Function.comp_def, id_eq, one_smul] using hd.deriv.symm
theorem lMF (g₀ : k5) (L : E ≃L[ℝ] E) (v : E) :
    cuP g₀ L (v, 0) = (0, L v) := by
  simp only [cuP, zero_smul, wMh,
    (wMi g₀ L).fderiv,
    ContinuousLinearEquiv.coe_coe]
theorem pq8 (g₀ : k5) (L : E ≃L[ℝ] E)
    (v : E) (t : ℝ) :
    Qm (fun s => cuP g₀ L (v, s))
      (aMY g₀.metric.jd
        (cuP g₀ L (v, t))) t := by
  have ow : g₀.metric.og
      (fun s => bTQ g₀ L (s • v)) univ := by
    simpa only [bTQ, Function.comp_apply, map_smul] using
      wMg g₀ (L v)
  have zW := ow.aQV (t := t) (mem_univ t) (0 : E)
    (by simp [cZ])
  simp only [cZ, extChartAt_self_eq, modelWithCornersSelf_coe,
    id_eq] at zW
  have hcoeff : g₀.metric.c7 (extChartAt (𝓡 3) (0 : E)).symm =
      g₀.metric.jd := by
    ext x a b
    simp [cZ, RiemannianMetric.c7,
      RiemannianMetric.jd]
    rfl
  rw [hcoeff] at zW
  have heq : (fun s => cuP g₀ L (v, s)) =
      (fun s => (bTQ g₀ L (s • v),
        deriv (fun u => bTQ g₀ L (u • v)) s)) := by
    funext s
    exact prd g₀ L v s
  rw [heq, prd]
  exact zW.1.prodMk zW.2
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T b : ℝ}
theorem wMj
    (event : amG g0 K P slice metric T)
    {V : Set E} (hV : IsOpen V) {A : E → (slice event.kQ).carrier}
    (hA : Qf (𝓡 3) (𝓡 3) ∞ A V)
    (hret : MapsTo A V (interior event.acu))
    (hi : ∀ x ∈ V, (mfderiv (𝓡 3) (𝓡 3) A x).IsInvertible)
    {x : E} (hx : x ∈ V) :
    (mfderiv (𝓡 3) (𝓡 3) (event.abT.map ∘ A) x).IsInvertible := by
  have hlocal := (dTQ event.abT).isLocalDiffeomorphAt
    (𝓡 3) (𝓡 3) ∞ (hret hx)
  have hri : (mfderiv (𝓡 3) (𝓡 3) event.abT.map (A x)).IsInvertible :=
    ⟨hlocal.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hr := event.abT.agA.contMDiffAt
    (mem_interior_iff_mem_nhds.mp (hret hx))
  rw [mfderiv_comp x (hr.mdifferentiableAt (by simp))
    ((hA.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp))]
  exact hri.comp (hi x hx)
theorem wKW
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b)) (hTb : T < b)
    (ahL : G.metric T = metric T)
    {V : Set E} (hV : IsOpen V) {A : E → (slice event.kQ).carrier}
    (hA : Qf (𝓡 3) (𝓡 3) ∞ A V)
    (hret : MapsTo A V (interior event.acu))
    (hi : ∀ x ∈ V, (mfderiv (𝓡 3) (𝓡 3) A x).IsInvertible)
    {t : ℝ} (ht : t ∈ Ioo event.kQ b) {x : E} (hx : x ∈ V) :
    Qm (fun s => cBS event G A (s, x))
      (aaI.a5C 3 (aaI.aax
        (fun y => cBS event G A (t, y)) x)) t := by
  have hsmooth := pqR event G hTb ahL hV hA hret
  have qO (m : ℕ) := (cSA hsmooth
    isOpen_Ioo.uniqueDiffOn hV m).continuousOn
  have hAr : Qf (𝓡 3) (𝓡 3) ∞ (event.abT.map ∘ A) V :=
    (event.abT.agA.mono interior_subset).comp hA hret
  have hir := fun y hy => wMj event hV hA hret hi (x := y) hy
  have hinv : ∀ p ∈ Ioo event.kQ b ×ˢ V,
      (cBS event G A p).IsInvertible := by
    intro p hp
    unfold cBS
    split_ifs
    · exact (event.aiO.metric p.1).aVi (hi p.2 hp.2).injective
    · exact (G.metric p.1).aVi (hir p.2 hp.2).injective
  apply pq1 isOpen_Ioo (finite_singleton T)
    hsmooth.continuousOn qO hinv _ ht hx
  intro s hs hnot y hy
  have hne : s ≠ T := by simpa only [mem_singleton_iff] using hnot
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let H := Poincare.Geometry.bY.ad8.asr event.aiO
      Ioo_subset_Ico_self ordConnected_Ioo (Ioo_infinite event.ag9).nontrivial
    have hd := eTM H isOpen_Ioo hV hA hi ⟨hs.1, hlt⟩ hy
    have heq : (fun r => cBS event G A (r, y)) =ᶠ[𝓝 s]
        (fun r => (H.metric r).c7 A y) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      change r < T at hr
      simp only [cBS, if_pos hr, H,
        Poincare.Geometry.bY.ad8.asr]
    simpa only [cBS, if_pos hlt, H,
      Poincare.Geometry.bY.ad8.asr] using
        hd.congr_of_eventuallyEq heq
  · let H := Poincare.Geometry.bY.ad8.asr G
      Ioo_subset_Icc_self ordConnected_Ioo (Ioo_infinite hTb).nontrivial
    have hd := eTM H isOpen_Ioo hV hAr hir ⟨hgt, hs.2⟩ hy
    have heq : (fun r => cBS event G A (r, y)) =ᶠ[𝓝 s]
        (fun r => (H.metric r).c7 (event.abT.map ∘ A) y) := by
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      change T < r at hr
      simp only [cBS, if_neg (not_lt_of_gt hr), H,
        Poincare.Geometry.bY.ad8.asr]
    simpa only [cBS, if_neg (not_lt_of_gt hgt), H,
      Poincare.Geometry.bY.ad8.asr] using
        hd.congr_of_eventuallyEq heq
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {origin scale c d B : ℝ}
  {U V : Set (F.slice origin).carrier}
theorem lL0
    (outer : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (inner : rJ F (F.slice origin) origin scale (Ico 0 d) V)
    (hc : 0 < c) (hcd : c < d) (hVU : V ⊆ U) (hV : V.Nonempty)
    (z5 : ∀ h x, x ∈ V → HEq (inner.forward 0 h x) x) :
    ¬ dcM F outer (origin + c / scale) := by
  obtain ⟨x, hx⟩ := hV
  rintro (hempty | ⟨hT, hn, o9, s0, hs0, b6K⟩)
  · exact hempty.false (inner.forward c ⟨hc.le, hcd⟩ x)
  · let := hn
    obtain ⟨r, hr, hr'⟩ := gEF outer.iO hc
      (F.event (origin + c / scale) hT).ag9
    let s := max s0 r
    have hs : s ∈ Ico (0 : ℝ) c :=
      ⟨le_max_of_le_left hs0.1, max_lt hs0.2 hr.2⟩
    have hsin : s ∈ Ico (0 : ℝ) d := ⟨hs.1, hs.2.trans hcd⟩
    have ht : origin + s / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale) := by
      constructor
      · have hrs : r / scale ≤ s / scale :=
          (div_le_div_iff_of_pos_right outer.iO).mpr (le_max_right s0 r)
        linarith only [hr'.1, hrs]
      · have hsc := (div_lt_div_iff_of_pos_right outer.iO).mpr hs.2
        linarith only [hsc]
    have heq : outer.forward s hs x = inner.forward s hsin x := by
      apply ebb outer inner hs.1
        (fun _ hb => ⟨hb.1, hb.2.trans_lt hs.2⟩)
        (fun _ hb => ⟨hb.1, hb.2.trans_lt hsin.2⟩) x (hVU hx) hx
      exact eq_of_heq ((o9 _ x (hVU hx)).trans (z5 _ x hx).symm)
    have hout := b6K s hs (le_max_left s0 r) x (hVU hx) ht
    rw [heq] at hout
    exact hout (inner.aVR c ⟨hc.le, hcd⟩ hT s hsin ht x hx)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance ae87 :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae88 :
    Qk ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae89 :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9a :
    Qk ℝ (afh 3) := Prod.normedSpace
def cS1 (k : ℝ) (u v : E) : Set (afh 3) :=
  {J | J.1.IsInvertible ∧ 0 < bAU u v J ∧
    k * bAU u v J < aY3 J u v u v}
theorem wHI (k : ℝ) (u v : E) :
    IsOpen (cS1 k u v) := by
  rw [isOpen_iff_mem_nhds]
  intro J hJ
  have hinv := (ebl 3).mem_nhds hJ.1
  have acN := (iqS u v).continuousAt.eventually
    (lt_mem_nhds hJ.2.1)
  have mo : ∀ᶠ K in 𝓝 J,
      0 < aY3 K u v u v - k * bAU u v K :=
    ((d8l hJ.1 u v u v).continuousAt.sub
      (continuousAt_const.mul (iqS u v).continuousAt)).eventually
        (lt_mem_nhds (sub_pos.mpr hJ.2.2))
  filter_upwards [hinv, acN, mo] with K hI hG hP
  exact ⟨hI, hG, sub_pos.mp hP⟩
theorem wHJ (k : ℝ) (u v : E)
    {K : Set (afh 3)} (hK : Qv K)
    (hsub : K ⊆ cS1 k u v) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ J ∈ K, ∀ J' : afh 3,
      ‖J' - J‖ ≤ delta → J' ∈ cS1 k u v := by
  obtain ⟨delta, hdelta, lU⟩ :=
    hK.exists_cthickening_subset_open (wHI k u v) hsub
  refine ⟨delta, hdelta, ?_⟩
  intro J hJ J' iJ
  exact lU (Metric.mem_cthickening_of_dist_le J' J delta K hJ
    (by simpa only [dist_eq_norm] using iJ))
theorem ppL (t : ℝ) :
    bAU (e 0) (e 1) (bv9 t) = (2 * (1 - t)) ^ 2 := by
  unfold bAU
  change apG t 0 (e 0) (e 0) *
      apG t 0 (e 1) (e 1) -
        (apG t 0 (e 0) (e 1)) ^ 2 = _
  rw [eTK]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    dcP, bXy]
  simp [byM, oK, pow_two,
    EuclideanSpace.inner_single_left]
theorem wHK (t : ℝ) :
    aY3 (bv9 t) (e 0) (e 1) (e 0) (e 1) = 2 * (1 - t) := by
  rw [jOg]
  simp only [dcP]
  simp [byM, oK,
    EuclideanSpace.inner_single_left]
theorem wHL {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    bv9 t ∈ cS1 (1 / 4) (e 0) (e 1) := by
  refine ⟨iqT ht, ?_, ?_⟩
  · rw [ppL]
    exact sq_pos_of_pos (by linarith)
  · rw [ppL, wHK]
    have hmul := mul_nonneg ht0 (sub_pos.mpr ht).le
    nlinarith
theorem wHM {theta : ℝ} (lX : theta < 1) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t ∈ Icc (0 : ℝ) theta, ∀ J : afh 3,
      ‖J - bv9 t‖ ≤ delta →
        J ∈ cS1 (1 / 4) (e 0) (e 1) := by
  obtain ⟨delta, hdelta, aby⟩ :=
    wHJ (1 / 4) (e 0) (e 1)
      (isCompact_Icc.image lLN)
      (by
        rintro J ⟨t, ht, rfl⟩
        exact wHL ht.1 (ht.2.trans_lt lX))
  exact ⟨delta, hdelta, fun t ht J iJ => aby _ ⟨t, ht, rfl⟩ J iJ⟩
theorem wHN {C theta : ℝ}
    (hC : 0 < C) (lX : theta < 1) :
    ∃ oB : ℝ, 0 < oB ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ oB → ∀ t ∈ Icc (0 : ℝ) theta,
      ∀ B : abl, acF epsilon t B →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        aax (amj B z.1 z.2) 0 ∈
          bk6 C (e 0) (e 2) ∩
            cS1 (1 / 4) (e 0) (e 1) := by
  obtain ⟨dC, hdC, ad6⟩ := ppM hC lX
  obtain ⟨dS, hdS, aaW⟩ := wHM lX
  refine ⟨min dC (min (1 / 2) (dS / 810)),
    lt_min hdC (lt_min (by norm_num) (by positivity)), ?_⟩
  intro epsilon hepsilon cQ t ht B hB z hz
  refine ⟨ad6 epsilon hepsilon (cQ.trans (min_le_left _ _)) t ht B hB z hz, ?_⟩
  have kF := cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdelta := cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, inv_eq_one_div, le_div_iff₀ hepsilon]
    linarith only [kF]
  apply aaW t ht
  exact (jOh hepsilon ht.1 (ht.2.trans_lt lX)
    hB horder z hz).trans (by linarith only [hdelta])
theorem wHO {g0 : k5}
    (S : agj g0) {C theta : ℝ}
    (hC : 0 < C) (aWv : 0 ≤ theta) (lX : theta < 1) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ center : cZ,
      ∃ N : ah5 epsilon⁻¹ center,
      ∀ t ∈ Icc (0 : ℝ) theta, ∀ z : aZ,
        aax ((S.flow.metric t).c7
          (dpP N z 0)) 0 ∈
            bk6 C (e 0) (e 2) ∩
              cS1 (1 / 4) (e 0) (e 1) := by
  obtain ⟨epsilon, hepsilon, aby⟩ :=
    wHN hC lX
  have htime : theta ∈ Ico (0 : ℝ) S.flow.base.lifetime := by
    rw [S.aNY]
    exact ⟨aWv, lX⟩
  obtain ⟨A⟩ := S.asymptotic theta htime epsilon hepsilon
  obtain ⟨center, hx⟩ := (ne_univ_iff_exists_notMem A.fk6).mp A.compact.ne_univ
  obtain ⟨N, hN⟩ := A.patches center hx
  have acg : aiP epsilon (Icc (0 : ℝ) theta)
      (fun t => oP (S.flow.metric t) N.coordinate) := by
    simpa only [ev1, zero_add, div_one, one_mul] using hN
  refine ⟨epsilon, hepsilon, center, N, ?_⟩
  intro t ht z
  have lZ : acF epsilon t
      (oP (S.flow.metric t) N.coordinate) := by
    obtain ⟨bound, hbound, qO⟩ := acg.2
    exact ⟨acg.1 t ht, bound, hbound, qO t ht⟩
  have nQ := aby epsilon hepsilon le_rfl t ht _ lZ (z, 0)
    ⟨neg_neg_of_pos (inv_pos.mpr hepsilon), inv_pos.mpr hepsilon⟩
  let f := dpP N z 0
  have hsource : (0 : E) ∈ f.source := by
    rw [lLO]
    simp only [map_zero, add_zero, mem_Ioo]
    exact ⟨neg_neg_of_pos (inv_pos.mpr hepsilon), inv_pos.mpr hepsilon⟩
  have heq : (S.flow.metric t).c7 f =ᶠ[𝓝 (0 : E)]
      amj (oP (S.flow.metric t) N.coordinate) z 0 :=
    eventually_of_mem (f.open_source.mem_nhds hsource) (fun p hp =>
      ppN N z 0 (S.flow.metric t) hp)
  have htwo : aax ((S.flow.metric t).c7 f) 0 =
      aax (amj
        (oP (S.flow.metric t) N.coordinate) z 0) 0 := by
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact htwo ▸ nQ
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wG3 (P : aqZ.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [Qb X]
      [Qc E X] [Qd (𝓡 3) ∞ X] [T2Space X]
      {g : RiemannianMetric 3 X} (D : aO g) {epsilon : ℝ}
      (R : amn g epsilon), epsilon ≤ 1 / 200 → ∀ x ∈ R.carrier,
        |D.laplacian D.aF x + 2 * D.z6 x| ≤
          C * D.aF x ^ 2 := by
  obtain ⟨B, _, hB⟩ := jN2
  obtain ⟨C, hC, hbound⟩ := jN3 3
    (show (0 : ℝ) < 1 / 2 by norm_num) B
  refine ⟨C, hC, ?_⟩
  intro X _ _ _ _ g D epsilon R cQ x hx
  have horder : 4 ≤ ⌊epsilon⁻¹⌋₊ := by
    have hinv : (4 : ℝ) ≤ epsilon⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ R.epsilon_pos]
      linarith
    exact Nat.le_floor hinv
  obtain ⟨f, V, gB, DB, hf0, hV, h0V, hf, hinv, kq, acN, qO⟩ :=
    hB R (by linarith) horder (R.inverse x)
  have hf0' : f 0 = x := hf0.trans (R.z7 hx)
  let gQ := aEY g R.scale R.iO
  let DQ := byK g D R.scale R.iO
  obtain ⟨gE, DE, W, hW, h0W, hWV, d7⟩ :=
    RiemannianMetric.aIZ hV h0V (gQ.c7 f)
      (fun y hy => (gQ.aii
        (hf.contMDiffAt (hV.mem_nhds hy))).contDiffWithinAt)
      (fun y _ v w => gQ.symm (f y) _ _)
      (fun y hy v hv => by
        apply gQ.pos (f y)
        intro hz
        apply hv
        apply (hinv y hy).injective
        rw [map_zero]
        exact hz)
  have hcoeff : gE.jd =ᶠ[𝓝 0]
      (fun y => R.scale • g.c7 f y) := by
    filter_upwards [hW.mem_nhds h0W] with y hy
    exact d7 y hy
  obtain ⟨aCV, hell, yJ⟩ := qO gE hcoeff
  have hlocal := hbound gE DE 0 aCV hell
  have mo := ppb DB DE 0
    R.epsilon_pos.le cQ kq acN (fun j hj => yJ j (by omega))
  have ad5 (y : E) (hy : y ∈ W) (v w : E) :
      gE.inner y v w = gQ.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    congrArg (fun H => H v w) (d7 y hy)
  have lLp := ppd DE DQ hW (hf.mono hWV)
    (fun y hy => hinv y (hWV hy)) ad5 h0W (flo P DQ (f 0))
  have hscalar := (iqF DE DQ
    (hf.contMDiffAt (hV.mem_nhds h0V))
    (eventually_of_mem (hW.mem_nhds h0W) (fun y hy => hinv y (hWV hy)))
    (eventually_of_mem (hW.mem_nhds h0W) ad5)).1
  rw [lLp, hf0'] at hlocal
  rw [← hscalar, hf0'] at mo
  have jg := jN4 D R.iO x (flo P D)
  have lLq : DQ.aF x = D.aF x / R.scale :=
    M13.bgV g gQ (Diffeomorph.refl (𝓡 3) X ∞)
      R.scale R.iO (c2z R.iO) D DQ x
  change DQ.laplacian DQ.aF x + 2 * DQ.z6 x = _ at jg
  rw [jg, abs_div, abs_of_pos (sq_pos_of_pos R.iO)] at hlocal
  rw [lLq] at mo
  have hR := (le_div_iff₀ R.iO).mp mo
  have hsq : R.scale ^ 2 ≤ D.aF x ^ 2 := by nlinarith [R.iO]
  exact ((div_le_iff₀ (sq_pos_of_pos R.iO)).mp hlocal).trans
    (mul_le_mul_of_nonneg_left hsq hC.le)
end PoincareMT.rH
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qi M] [Ql M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M] [PreconnectedSpace M]
  {g : RiemannianMetric n M}
theorem tlp
    (D : aO g) {Ω : Set M} (S : Poincare.Manifold.auB n Ω)
    {η : M → ℝ} (hη : Qp η) (hηc : Qw η)
    (hηΩ : tsupport η ⊆ Ω) (a1o : ∀ x, η x ∈ Icc 0 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hsupport : ∀ x, 0 < η x → ∃ (U : Set M) (σ : M → ℝ),
      IsOpen U ∧ x ∈ U ∧ Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U ∧
      σ x = η x ∧ (∀ y ∈ U, σ y ≤ η y) ∧ -B ≤ D.laplacian σ x)
    {t : ℝ} (ht : 0 < t) (x : M) :
    η x - B * t ≤ ∫ y, aC1 D S t x y ∂g.e6 := by
  let : SecondCountableTopology M := g.secondCountableTopology
  obtain ⟨χ, hχ, hχc, hχΩ, bn7, awy, -⟩ :=
    Poincare.Manifold.fCm (𝓡 n) hηc S.isOpen hηΩ
  let φ : aep D Ω := ⟨χ, hχ, hχc, hχΩ⟩
  obtain ⟨F, hF, avB, bxp⟩ := hC9 D S φ
  have hFc : Qp (fun p : M × ℝ => F p.2 p.1) :=
    continuous_eval.comp ((hF.comp continuous_snd).prodMk continuous_fst)
  have hnonneg (z : M) (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ F s z := by
    by_cases hsp : 0 < s
    · rw [bxp s hsp, crP D S 0 hsp]
      exact kS0 D S φ (fun w => (bn7 w).1) s hsp z
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hsp) hs.1
      rw [hs0, avB]
      exact (bn7 z).1
  have hderiv (z : M) (s : ℝ) (hs : s ∈ Ioc 0 t) :
      Qm (fun r => F r z) (deriv (fun r => F r z) s) s := by
    let f := toDomainL2 D Ω (φ : aeI D Ω)
    have hT := gp1 D S 0 hs.1
    have hd : Qm (fun r : ℝ => bCi D S 0 r f z)
        (-bCi D S 1 s f z) s := by
      have h := (BoundedContinuousFunction.evalCLM ℝ z).hasFDerivAt.comp_hasDerivAt s
        (hT.clm_apply (hasDerivAt_const s f))
      convert! h using 1
      simp
    have heq : (fun r => F r z) =ᶠ[𝓝 s]
        fun r => bCi D S 0 r f z := by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      rw [bxp r hr]
    exact (hd.congr_of_eventuallyEq heq).differentiableAt.hasDerivAt
  have hbound := D.tkz S.isOpen hη hηc hηΩ hB hsupport
    (F := fun z s => F s z) (F' := fun z s => deriv (fun r => F r z) s) (b := t)
    hFc.continuousOn
    (fun s hs => jmW D S φ F bxp s hs.1) hderiv
    (fun z hz s hs => (jmX D S φ F bxp s hs.1 z hz).deriv.ge)
    hnonneg (fun z => by
      rw [avB]
      by_cases hz : z ∈ tsupport η
      · change η z ≤ χ z
        rw [awy.self_of_nhdsSet z hz]
        exact (a1o z).2
      · rw [image_eq_zero_of_notMem_tsupport hz]
        exact (bn7 z).1)
  apply (hbound x t ⟨ht.le, le_rfl⟩).trans
  rw [bxp t ht, crP D S 0 ht,
    ← fbS D S t ht x φ]
  have hK := crM D S
  have heq : (∫ y, aC1 D S t x y ∂g.e6) =
      ∫ y in Ω, aEs D S t ht x y ∂g.e6 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ω) (fun y hy => hK.d4F t ht x y (Or.inr hy))]
    simp only [cfb D S ht]
  rw [heq]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun y => mul_nonneg (dN6 D S t ht x y)
      (bn7 y).1)
  · exact jmY D S t ht x
  · exact ae_of_all _ (fun y => mul_le_of_le_one_right
      (dN6 D S t ht x y) (bn7 y).2)
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.aO
theorem kS1
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qi M] [Ql M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M] {g : RiemannianMetric n M}
    {D : aO g} {Ω : ℕ → Set M}
    {K : ℕ → ℝ → M → M → ℝ}
    (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
    (hbdd : ∀ t, 0 < t → ∀ x y, BddAbove (range (fun j => K j t x y)))
    {t : ℝ} (ht : 0 < t) :
    Measurable (fun p : M × M => aDy K t p.1 p.2) := by
  have hlsc : LowerSemicontinuous
      (fun p : (M × M) × Ioi (0 : ℝ) =>
        aDy K p.2 p.1.1 p.1.2) :=
    b40.lowerSemicontinuous hK hbdd
  have hm : Measurable
      (fun q : (M × M) × Ioi (0 : ℝ) =>
        aDy K q.2 q.1.1 q.1.2) := hlsc.measurable
  have hcst : Measurable (fun p : M × M =>
      (p, (⟨t, ht⟩ : Ioi (0 : ℝ)))) :=
    Measurable.prodMk measurable_id measurable_const
  change Measurable ((fun q : (M × M) × Ioi (0 : ℝ) =>
    aDy K q.2 q.1.1 q.1.2) ∘ (fun p : M × M =>
    (p, (⟨t, ht⟩ : Ioi (0 : ℝ)))))
  exact hm.comp hcst
theorem tlA
    (m : ℕ) (κ : ℝ) (hm : 0 < m) (hκ : 0 ≤ κ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [Qi M] [Ql M]
        [Qc (Qa ℝ (Fin (m + 1))) M]
        [Qd (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
        (g : RiemannianMetric (m + 1) M), mC g →
        ∀ D : aO g,
          (∀ x (v : Qj (𝓡 (m + 1)) x),
            -(m : ℝ) * κ * g.inner x v v ≤ D.e4 x v v) →
          ∀ (Ω : ℕ → Set M)
            (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j)),
            Qx Ω → (⋃ j, Ω j) = univ →
            ∀ t, 0 < t → t ≤ 1 → ∀ x y,
              aDy
                  (fun j => Dirichlet.aC1 D (S j)) t x y ≤
                A / g.e6.real (g.ball x (Real.sqrt t)) *
                  Real.exp (-(g.edist x y).toReal ^ 2 / (192 * t)) := by
  obtain ⟨A, hA, hconst⟩ :=
    PoincareMT.RiemannianMetric.tkH
      (m + 1) κ
        (2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ))
        (by omega) hκ (by positivity)
  refine ⟨A, hA, ?_⟩
  intro M _ _ _ _ _ _ _ g hc D m5 Ω S amW hcover t ht ht1 x y
  let K := fun j => Dirichlet.aC1 D (S j)
  have hK : ∀ j, Dirichlet.ckS D (Ω j) (K j) :=
    fun j => Dirichlet.crM D (S j)
  have hbdd : ∀ s, 0 < s → ∀ p q,
      BddAbove (range (fun j => K j s p q)) := by
    intro s hs p q
    exact D.eKa (by omega) hc
      (k := (m : ℝ) * κ) (by positivity)
      (fun z v => by simpa [mul_assoc] using m5 z v) S amW hcover hs p q
  have hmono : ∀ s, 0 < s → ∀ p q, Qx (fun j => K j s p q) := by
    intro s hs p q
    exact D.dlb S amW hs p q
  let H := aDy K
  have al5 : ∀ s, 0 < s → ∀ p,
      Integrable (H s p) g.e6 ∧
        (∫ q, H s p q ∂g.e6) ≤ 1 := by
    intro s hs p
    exact b40.mass hK hmono hbdd hs p
  have hnonneg : ∀ s, 0 < s → ∀ p q, 0 ≤ H s p q := by
    intro s hs p q
    exact b40.nonneg hK hbdd hs p q
  have hsymm : ∀ s, 0 < s → ∀ p q, H s p q = H s q p := by
    intro s hs p q
    exact b40.symmetric hK hs p q
  have hmeas : ∀ s, 0 < s → Measurable (fun p : M × M => H s p.1 p.2) := by
    intro s hs
    let : SecondCountableTopology M := g.secondCountableTopology
    exact kS1 hK hbdd hs
  have hB7 : ∀ a b, 0 < a → a < b → ∀ p q z,
      H a p z ≤ H b q z * Real.exp
        (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
          2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * κ) * (b - a) +
          (g.edist p q).toReal ^ 2 / (2 * (b - a))) := by
    intro a b ha hab p q z
    exact tls D hm hc hκ m5
      (fun j => (S j).isOpen) amW hcover hK hmono ha hab p q z
  have aEM : ∀ s, 0 < s → ∀ p q,
      (∫ z in g.ball p (Real.sqrt s), ∫ w in g.ball q (Real.sqrt s),
        H (3 * s) z w ∂g.e6 ∂g.e6) ≤
      Real.sqrt (g.e6.real (g.ball p (Real.sqrt s))) *
        Real.sqrt (g.e6.real (g.ball q (Real.sqrt s))) *
          Real.exp (-(max ((g.edist p q).toReal - 2 * Real.sqrt s) 0) ^ 2 /
            (48 * s)) := by
    intro s hs p q
    apply b40.tly
      hK hmono hbdd
      (g.cF4 hc p (Real.sqrt s))
      (g.cF4 hc q (Real.sqrt s)) (by positivity)
    intro j
    simpa only [K, H, show 16 * (3 * s) = 48 * s by ring] using
      (Dirichlet.tkD
        D (S j) hc (t := 3 * s) (by positivity) p q (Real.sqrt s))
  have cPw : ∀ z (v : Qj (𝓡 (m + 1)) z),
      -((((m + 1 : ℕ) : ℝ) - 1) * κ) * g.inner z v v ≤ D.e4 z v v := by
    intro z v
    simpa [Nat.cast_add] using m5 z v
  exact hconst M g hc D cPw H hmeas hnonneg hsymm
    (fun s hs p => (al5 s hs p).1) (fun s hs p => (al5 s hs p).2)
    hB7 aEM t ht ht1 x y
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n d : ℕ} {M : Type*} [Qb M]
  [Qi M] [Ql M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
def c8F (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M) : Set F :=
  {z | 0 < T z ∧ X z ∈ e₁.source ∧ Y z ∈ e₂.source}
omit [Qi M] [Ql M] [T3Space M]
  [Qc E M] [Qd (𝓡 n) ∞ M] in
theorem n8b (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M) :
    IsOpen (c8F T X Y e₁ e₂) :=
  (isOpen_lt continuous_const T.continuous).inter
    ((e₁.open_source.preimage X.continuous).inter (e₂.open_source.preimage Y.continuous))
def eKf [NeZero n] (D : aO g)
    {Ω : Set M} (S : Poincare.Manifold.auB n Ω)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M) : F → ℝ :=
  fun z => aC1 D S (T z) (e₁ (X z)) (e₂ (Y z))
def hz8 [NeZero n] (D : aO g)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M) : F → ℝ :=
  fun z => aDy (fun q => aC1 D (S q))
    (T z) (e₁ (X z)) (e₂ (Y z))
theorem tjW [NeZero n] (D : aO g)
    {Ω : Set M} (S : Poincare.Manifold.auB n Ω)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M)
    (he₁ : Qf (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (he₂ : Qf (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    {z : F} (hz : z ∈ c8F T X Y e₁ e₂)
    (hxΩ : e₁ (X z) ∈ Ω) (hyΩ : e₂ (Y z) ∈ Ω) :
    Qs ℝ ∞ (eKf D S T X Y e₁ e₂) z := by
  have hX : ContMDiffAt (𝓡 d) (𝓡 n) ∞ (fun w => e₁ (X w)) z :=
    (he₁.contMDiffAt (e₁.open_source.mem_nhds hz.2.1)).comp z
      X.contDiff.contMDiff.contMDiffAt
  have hY : ContMDiffAt (𝓡 d) (𝓡 n) ∞ (fun w => e₂ (Y w)) z :=
    (he₂.contMDiffAt (e₂.open_source.mem_nhds hz.2.2)).comp z
      Y.contDiff.contMDiff.contMDiffAt
  have hT : ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ T z := T.contDiff.contMDiff.contMDiffAt
  have hp : ((e₁ (X z), e₂ (Y z)), T z) ∈ ((Ω ×ˢ Ω) ×ˢ Ioi (0 : ℝ)) :=
    ⟨⟨hxΩ, hyΩ⟩, hz.1⟩
  have hk := (n8c D S).contMDiffAt
    (((S.isOpen.prod S.isOpen).prod isOpen_Ioi).mem_nhds hp)
  have hcomp := hk.comp z ((hX.prodMk hY).prodMk hT)
  exact contMDiffAt_iff_contDiffAt.mp hcomp
theorem tjX [NeZero n] (D : aO g)
    {Ω : Set M} (S : Poincare.Manifold.auB n Ω)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M)
    (he₁ : Qf (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (he₂ : Qf (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    {V : Set F} (hV : V ⊆ c8F T X Y e₁ e₂)
    (hxΩ : (fun z => e₁ (X z)) '' V ⊆ Ω)
    (hyΩ : (fun z => e₂ (Y z)) '' V ⊆ Ω) :
    Qt ℝ ∞ (eKf D S T X Y e₁ e₂) V := by
  intro z hz
  exact (tjW D S T X Y e₁ e₂ he₁ he₂ (hV hz)
    (hxΩ (mem_image_of_mem _ hz)) (hyΩ (mem_image_of_mem _ hz))).contDiffWithinAt
theorem tjY [NeZero n] (D : aO g)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Qx Ω) (hcover : (⋃ q, Ω q) = univ)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M)
    (he₁ : Qf (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (he₂ : Qf (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    {V : Set F} (hVc : Qv (closure V))
    (hV : closure V ⊆ c8F T X Y e₁ e₂) :
    ∀ᶠ q in atTop, Qt ℝ ∞ (eKf D (S q) T X Y e₁ e₂) V := by
  have kSL : Qg (fun z => e₁ (X z)) (closure V) :=
    e₁.continuousOn.comp X.continuous.continuousOn (fun z hz => (hV hz).2.1)
  have kSM : Qg (fun z => e₂ (Y z)) (closure V) :=
    e₂.continuousOn.comp Y.continuous.continuousOn (fun z hz => (hV hz).2.2)
  obtain ⟨q₁, hq₁⟩ := (hVc.image_of_continuousOn kSL).elim_directed_cover Ω
    (fun q => (S q).isOpen) (by rw [hcover]; exact subset_univ _) amW.directed_le
  obtain ⟨q₂, hq₂⟩ := (hVc.image_of_continuousOn kSM).elim_directed_cover Ω
    (fun q => (S q).isOpen) (by rw [hcover]; exact subset_univ _) amW.directed_le
  filter_upwards [eventually_ge_atTop (max q₁ q₂)] with q hq
  apply tjX D (S q) T X Y e₁ e₂ he₁ he₂
    (subset_closure.trans hV)
  · exact (image_mono subset_closure).trans
      (hq₁.trans (amW ((le_max_left _ _).trans hq)))
  · exact (image_mono subset_closure).trans
      (hq₂.trans (amW ((le_max_right _ _).trans hq)))
theorem tjZ [NeZero n] (D : aO g)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Qx Ω) (hcover : (⋃ q, Ω q) = univ)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M)
    (he₁ : Qf (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (he₂ : Qf (𝓡 n) (𝓡 n) ∞ e₂ e₂.source) :
    ∀ z ∈ c8F T X Y e₁ e₂, ∃ V : Set F,
      IsOpen V ∧ z ∈ V ∧ V ⊆ c8F T X Y e₁ e₂ ∧
        ∀ᶠ q in atTop, Qt ℝ ∞ (eKf D (S q) T X Y e₁ e₂) V := by
  intro z hz
  obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.mp
    (n8b T X Y e₁ e₂) z hz
  have hVD : closure (Metric.ball z (R / 2)) ⊆ c8F T X Y e₁ e₂ :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (half_lt_self hR)).trans hRD)
  have hVc : Qv (closure (Metric.ball z (R / 2))) :=
    (isCompact_closedBall z (R / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  exact ⟨Metric.ball z (R / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hR),
    subset_closure.trans hVD,
    tjY D S amW hcover T X Y e₁ e₂ he₁ he₂ hVc hVD⟩
theorem tj0 [NeZero n] [PreconnectedSpace M]
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qj (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Qx Ω) (hcover : (⋃ q, Ω q) = univ)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qh E M) {z : F}
    (hz : z ∈ c8F T X Y e₁ e₂) :
    Tendsto (fun q => eKf D (S q) T X Y e₁ e₂ z) atTop
      (𝓝 (hz8 D S T X Y e₁ e₂ z)) := by
  apply b40.eo0
    (fun t ht x y => D.dlb S amW ht x y)
    (fun t ht x y => D.hy9
      (Nat.pos_of_ne_zero (NeZero.ne n)) hc hk m5
      (fun q => (S q).isOpen) amW hcover
      (fun q => crM D (S q))
      (fun t ht x y => D.dlb S amW ht x y)
      ht x y) hz.1
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Ql M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem n8g
    (g : RiemannianMetric n M)
    (e : Qh (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {V : Set (Qa ℝ (Fin n))} (hVo : IsOpen V)
    (eo2 : Qv (closure V)) (hz9 : closure V ⊆ e.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ,
      MemLp f 2 (g.e6.restrict (e '' V)) →
      MemLp (fun x => f (e x)) 2 (volume.restrict V) ∧
      (eLpNorm (fun x => f (e x)) 2 (volume.restrict V)).toReal ≤
        C * (eLpNorm f 2 (g.e6.restrict (e '' V))).toReal := by
  obtain hVe | hVne := (closure V).eq_empty_or_nonempty
  · have hVe' : V = ∅ := Set.subset_empty_iff.mp (hVe ▸ subset_closure)
    subst V
    refine ⟨1, by norm_num, ?_⟩
    intro f hf
    simp
  have hVs : V ⊆ e.source := subset_closure.trans hz9
  have hVt : e '' V ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hVs hx)
  have a5l := e.isOpen_image_of_subset_source hVo hVs
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ (x) (hx : x ∈ closure V) := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds (hz9 hx)))
      (hD.mfderiv_injective (hz9 hx))
  obtain ⟨x, hx, hmin⟩ := eo2.exists_isMinOn hVne
    (fun y hy => (hρ y hy).1.continuousAt.continuousWithinAt)
  let c : ℝ≥0∞ := ENNReal.ofReal (g.zR e x)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (hρ x hx).2).ne'
  have hct : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  let ν := (volume.withDensity
    (fun y => ENNReal.ofReal (g.zR e y))).restrict V
  have aE4 : c • volume.restrict V ≤ ν := by
    calc
      _ = (volume.restrict V).withDensity (fun _ => c) := withDensity_const c |>.symm
      _ ≤ (volume.restrict V).withDensity
          (fun y => ENNReal.ofReal (g.zR e y)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hVo.measurableSet] with y hy
        exact ENNReal.ofReal_le_ofReal (hmin (subset_closure hy))
      _ = ν := (restrict_withDensity hVo.measurableSet _).symm
  have hdom : volume.restrict V ≤ c⁻¹ • ν := by
    have h := smul_le_smul_left c⁻¹ aE4
    rw [smul_smul, ENNReal.inv_mul_cancel hc hct, one_smul] at h
    exact h
  have hmap : (g.e6.restrict (e '' V)).map e.symm = ν :=
    g.nSI e he hei hVo.measurableSet hVs
  have heν : AEMeasurable e ν :=
    (e.continuousOn.mono hVs).aemeasurable hVo.measurableSet
  have heμ : AEMeasurable e.symm (g.e6.restrict (e '' V)) :=
    (e.symm.continuousOn.mono hVt).aemeasurable a5l.measurableSet
  have n8h : ν.map e = g.e6.restrict (e '' V) := by
    rw [← hmap, AEMeasurable.map_map_of_aemeasurable (hmap ▸ heν) heμ]
    have hid : (e ∘ e.symm) =ᵐ[g.e6.restrict (e '' V)] id := by
      filter_upwards [ae_restrict_mem a5l.measurableSet] with y hy
      exact e.right_inv (hVt hy)
    rw [Measure.map_congr hid, Measure.map_id]
  let A : ℝ≥0∞ := c⁻¹ ^ ((2 : ℝ≥0∞)⁻¹).toReal
  have hAt : A ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr hc)
  have hA : 0 < A := ENNReal.rpow_pos
    (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hct)) (ENNReal.inv_ne_top.mpr hc)
  refine ⟨A.toReal, ENNReal.toReal_pos hA.ne' hAt, ?_⟩
  intro f hf
  have aEP : MemLp f 2 (ν.map e) := n8h ▸ hf
  have tj4 : MemLp (fun x => f (e x)) 2 ν := aEP.comp_of_map heν
  have hnorm : eLpNorm (fun x => f (e x)) 2 ν =
      eLpNorm f 2 (g.e6.restrict (e '' V)) := by
    rw [← n8h]
    exact (eLpNorm_map_measure aEP.1 heν).symm
  refine ⟨tj4.of_measure_le_smul (ENNReal.inv_ne_top.mpr hc) hdom, ?_⟩
  have hb : eLpNorm (fun x => f (e x)) 2 (volume.restrict V) ≤
      A * eLpNorm f 2 (g.e6.restrict (e '' V)) := by
    simpa only [one_div, hnorm, A, smul_eq_mul] using
      (eLpNorm_le_of_measure_le_smul (f := fun x => f (e x)) (p := 2) hdom)
  have hbt := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt hf.2.ne) hb
  simpa only [ENNReal.toReal_mul] using hbt
theorem tiF
    (g : RiemannianMetric n M)
    (e : Qh (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {V : Set (Qa ℝ (Fin n))} (hVo : IsOpen V)
    (eo2 : Qv (closure V)) (hz9 : closure V ⊆ e.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω, e '' V ⊆ Ω → ∀ f : M → ℝ,
      MemLp f 2 (g.e6.restrict Ω) →
      MemLp (fun x => f (e x)) 2 (volume.restrict V) ∧
      (eLpNorm (fun x => f (e x)) 2 (volume.restrict V)).toReal ≤
        C * (eLpNorm f 2 (g.e6.restrict Ω)).toReal := by
  obtain ⟨C, hC, hbound⟩ :=
    g.n8g e he hei hVo eo2 hz9
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ f hf
  have aE4 := Measure.restrict_mono (μ := g.e6) hΩ le_rfl
  obtain ⟨hmem, hnorm⟩ := hbound f (hf.mono_measure aE4)
  refine ⟨hmem, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure f aE4)) hC.le
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO.Dirichlet
universe u
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qi M] [Ql M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
theorem n7V
    (D : aO g) (hn : 0 < n) (hc : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qj (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (hΩ : ∀ q, IsOpen (Ω q))
    (amW : Qx Ω) (hcover : (⋃ q, Ω q) = univ)
    {H : ℕ → ℝ → M → M → ℝ}
    (hH : ∀ q, Dirichlet.ckS D (Ω q) (H q))
    (hmono : ∀ t, 0 < t → ∀ x y, Qx (fun q => H q t x y))
    (O : M) {R : ℝ} (hR : 1 ≤ R) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc a b, ∀ x,
      (g.edist O x).toReal ≤ R → ∀ y,
      aDy H t x y ≤
        C * aDy H (b + 1) O y := by
  let : Bundle.RiemannianBundle (Qj (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA, cY1⟩ :=
    D.tiO hn hc hk m5 O hR
  let C : ℝ := Real.exp (2 * (n : ℝ) * Real.log ((b + 1) / a) +
    A * (b + 1) + R ^ 2 / 2)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro t ht x hx y
  have ht0 : 0 < t := ha.trans_le ht.1
  have hb0 : 0 < b + 1 := by linarith
  have htb : t < b + 1 := by linarith [ht.2]
  have hself : (g.edist O O).toReal = 0 := by
    have heq : g.edist O O = 0 := by
      simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    rw [heq, ENNReal.toReal_zero]
  have hdist : (g.edist x O).toReal ≤ R := by
    have heq : g.edist x O = g.edist O x := Manifold.riemannianEDist_comm
    simpa only [heq] using hx
  have hh := cY1 Ω hΩ amW hcover H hH hmono
    t (b + 1) ht0 htb x O hx (by rw [hself]; linarith) y
  have hnonneg : 0 ≤ aDy H (b + 1) O y := by
    apply le_ciSup_of_le (D.hy9
      hn hc hk m5 hΩ amW hcover hH hmono hb0 O y) 0
    exact (hH 0).nonneg (b + 1) hb0 O y
  have hlog : Real.log ((b + 1) / t) ≤ Real.log ((b + 1) / a) :=
    Real.log_le_log (div_pos hb0 ht0)
      (div_le_div_of_nonneg_left hb0.le ha ht.1)
  have aek : (g.edist x O).toReal ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hdist 2
  have hquot : (g.edist x O).toReal ^ 2 / (2 * (b + 1 - t)) ≤ R ^ 2 / 2 := by
    apply (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0 : ℝ) < 2)
      (by linarith [ht.2])).trans
    exact div_le_div_of_nonneg_right aek (by norm_num)
  have hexp : Real.exp (2 * (n : ℝ) * Real.log ((b + 1) / t) +
      A * (b + 1 - t) + (g.edist x O).toReal ^ 2 / (2 * (b + 1 - t))) ≤ C := by
    apply Real.exp_le_exp.mpr
    have fO := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 2 * (n : ℝ) by positivity)
    have kJ := mul_le_mul_of_nonneg_left
      (show b + 1 - t ≤ b + 1 by linarith) hA.le
    exact add_le_add (add_le_add fO kJ) hquot
  exact hh.trans (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hexp hnonneg)
end PoincareMT.aO
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
namespace PoincareMT.q6
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem sRy (g : RiemannianMetric n M)
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) (p : aW)
    (ai3 : let u := extChartAt (𝓡 n) (φ p) ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) (φ p)).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) p = 0) :
    fderiv ℝ (fun x => xZ g φ x 0 0 - xZ g φ x 1 1) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
    fderiv ℝ (fun x => -2 * xZ g φ x 0 1) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  let c := extChartAt (𝓡 n) (φ p)
  let u := c ∘ φ
  let B := g.c7 c.symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (φ p) := contMDiffAt_extChartAt
  have hu : ContDiffAt ℝ ∞ u p := contMDiffAt_iff_contDiffAt.mp (hc.comp p (hφ p))
  have hB : ContDiffAt ℝ ∞ B (u p) := (g.apf (φ p)).contDiffAt
    ((isOpen_extChartAt_target (φ p)).mem_nhds (c.map_source (mem_extChartAt_source _)))
  have hdu (k : Fin 2) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ u x (e k)) p :=
    (hu.fderiv_right (by simp)).clm_apply contDiffAt_const
  have lV (v : aW) (b d : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun x => B (u x) b d) p v =
        B (u p) (abq.aaZ B (u p) (fderiv ℝ u p v) b) d +
          B (u p) b (abq.aaZ B (u p) (fderiv ℝ u p v) d) := by
    have hd := (((hB.differentiableAt (by simp)).hasFDerivAt.comp p
      (hu.differentiableAt (by simp)).hasFDerivAt).clm_apply
        (hasFDerivAt_const b p)).clm_apply (hasFDerivAt_const d p)
    dsimp only [Function.comp_def] at hd
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
    exact aRH.cYl g (φ p)
      (c.map_source (mem_extChartAt_source _)) _ _ _
  have bl7 := ah8.d3N
    (hu.of_le (WithTop.coe_le_coe.mpr le_top))
    (aRH.c7E g (φ p) (u p)) (e 0) (e 1)
  have h := (kMq
    (Γ := dkg (abq.aaZ B) u)
    (e 0) (e 1) ((hB.comp p hu).differentiableAt (by simp))
    ((hdu 0).differentiableAt (by simp)) ((hdu 1).differentiableAt (by simp))
    lV (fun _ _ => g.symm _ _ _) bl7
    (by simpa only [kMe, c, u, B, e,
      Fin.sum_univ_two] using ai3)).1
  have hmem : ∀ᶠ x in 𝓝 p, φ x ∈ c.source := hφ.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  have hpair (i j : Fin 2) :
      (fun x => B (u x) (fderiv ℝ u x (e i)) (fderiv ℝ u x (e j))) =ᶠ[𝓝 p]
        (fun x => xZ g φ x i j) := by
    filter_upwards [hmem] with x hx
    have hd (k : Fin 2) : fderiv ℝ u x (e k) = mfderiv (𝓡 n) (𝓡 n) c (φ x)
        (mfderiv (𝓡 2) (𝓡 n) φ x (e k)) := by
      have hh := mfderiv_comp x
        ((contMDiffAt_extChartAt' (x := φ p) (by simpa only [c, extChartAt_source] using hx)
          (n := ∞)).mdifferentiableAt (by simp)) ((hφ x).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hh
      exact congrArg (fun L => L (e k)) hh
    rw [hd i, hd j]
    exact aRH.c7J g (φ p) hx _ _
  have hA := (hpair 0 0).sub (hpair 1 1)
  have hC := (EventuallyEq.refl (𝓝 p) (fun _ : aW => (-2 : ℝ))).mul (hpair 0 1)
  dsimp only [Function.comp_def] at h
  erw [hA.fderiv_eq (𝕜 := ℝ), hC.fderiv_eq (𝕜 := ℝ)] at h
  exact h
def ahY (t θ : ℝ) : aW :=
  t • EuclideanSpace.basisFun (Fin 2) ℝ 0 + θ • EuclideanSpace.basisFun (Fin 2) ℝ 1
theorem g9A (t θ : ℝ) :
    Qm (fun s => ahY s θ) (EuclideanSpace.basisFun (Fin 2) ℝ 0) t := by
  have h := ((hasDerivAt_id t).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add_const
    (θ • EuclideanSpace.basisFun (Fin 2) ℝ 1)
  simp only [one_smul, id_eq] at h
  exact h
theorem gnj (t θ : ℝ) :
    Qm (ahY t) (EuclideanSpace.basisFun (Fin 2) ℝ 1) θ := by
  have h := ((hasDerivAt_id θ).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1)).const_add
    (t • EuclideanSpace.basisFun (Fin 2) ℝ 0)
  simp only [one_smul, id_eq] at h
  exact h
theorem gni
    {F : Type*} [Qe F] [Qk ℝ F] [CompleteSpace F]
    {S : aW → F}
    (hS : Qo ℝ ∞ S) (T t : ℝ) :
    Qm (fun s => ∫ θ in 0..T, S (ahY s θ))
      (∫ θ in 0..T, fderiv ℝ S (ahY t θ) (EuclideanSpace.basisFun (Fin 2) ℝ 0)) t := by
  let B := fun s θ => fderiv ℝ S (ahY s θ) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hB : Qp (Function.uncurry B) :=
    ((hS.continuous_fderiv (by simp)).comp (by dsimp only [ahY]; fun_prop)).clm_apply
      continuous_const
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_uIcc (a := 0) (b := T))).exists_bound_of_continuousOn
    (s := Icc (t - 1) (t + 1) ×ˢ Set.uIcc 0 T) hB.continuousOn
  have hF (s : ℝ) : Qp (fun θ => S (ahY s θ)) := by
    exact hS.continuous.comp
      (show Continuous (ahY s) by unfold ahY; fun_prop)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := B) (s := Metric.ball t 1) (bound := fun _ => C) (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).intervalIntegrable 0 T)
    ((hB.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ s hs => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ s _ =>
      (hS.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (g9A s θ))).2
  apply hC (s, θ)
  refine ⟨?_, Set.uIoc_subset_uIcc hθ⟩
  have hh := Metric.mem_ball.mp hs
  rw [Real.dist_eq, abs_lt] at hh
  constructor <;> linarith
private theorem sRz {S V : aW → ℝ}
    (hS : Qo ℝ ∞ S) (hV : Qo ℝ ∞ V) (T : ℝ)
    (heq : ∀ t > 0, ∀ θ : ℝ,
      fderiv ℝ S (ahY t θ) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        fderiv ℝ V (ahY t θ) (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (p8 : ∀ t > 0, V (ahY t T) = V (ahY t 0))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ θ in 0..T, S (ahY s θ)) = ∫ θ in 0..T, S (ahY t θ) := by
  have hd (r : ℝ) (hr : 0 < r) :
      Qm (fun a => ∫ θ in 0..T, S (ahY a θ)) 0 r := by
    have h := gni hS T r
    have hh : (∫ θ in 0..T, fderiv ℝ S (ahY r θ)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = 0 := by
      simp_rw [heq r hr]
      have hcont : Qp (fun θ => fderiv ℝ V (ahY r θ)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) :=
        ((hV.continuous_fderiv (by simp)).comp
          (show Continuous (ahY r) by unfold ahY; fun_prop)).clm_apply
            continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ => (hV.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
          (gnj r θ)) (hcont.intervalIntegrable 0 T)]
      simp only [Function.comp_apply, p8 r hr, sub_self]
    rw [hh] at h
    exact h
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht
private theorem jin (g : RiemannianMetric n M)
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) (a x : aW) :
    xZ g (fun y => φ (y + a)) x = xZ g φ (x + a) := by
  have hs : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y : aW => y + a) x
      (ContinuousLinearMap.id ℝ aW) :=
    ((hasFDerivAt_id x).add_const a).hasMFDerivAt
  have hd := mfderiv_comp x ((hφ (x + a)).mdifferentiableAt (by simp)) hs.mdifferentiableAt
  rw [hs.mfderiv] at hd
  ext i j
  unfold xZ
  change g.inner _ (mfderiv (𝓡 2) (𝓡 n) (φ ∘ (fun y => y + a)) x _)
    (mfderiv (𝓡 2) (𝓡 n) (φ ∘ (fun y => y + a)) x _) = _
  rw [hd]
  rfl
theorem sRf (g : RiemannianMetric n M)
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) {T : ℝ} (hT : 0 < T)
    (p8 : ∀ x, φ (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = φ x)
    (ai3 : ∀ t > 0, ∀ θ : ℝ,
      let p := ahY t θ
      let u := extChartAt (𝓡 n) (φ p) ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) (φ p)).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) p = 0)
    (hfinite : IntegrableOn (fun t => ∫ θ in 0..T,
      2 * agl g φ (ahY t θ)) (Ioi 0)) :
    ∀ t > 0, (∫ θ in 0..T, xZ g φ (ahY t θ) 0 0) =
      ∫ θ in 0..T, xZ g φ (ahY t θ) 1 1 := by
  let S := fun x => xZ g φ x 0 0 - xZ g φ x 1 1
  let V := fun x => -2 * xZ g φ x 0 1
  let F := fun t => ∫ θ in 0..T, S (ahY t θ)
  have hS : ContDiff ℝ ∞ S :=
    (cOQ g hφ 0 0).sub (cOQ g hφ 1 1)
  have hV : ContDiff ℝ ∞ V := contDiff_const.mul (cOQ g hφ 0 1)
  have hper (t : ℝ) (_ht : 0 < t) : V (ahY t T) = V (ahY t 0) := by
    have he : (fun y => φ (y + T • EuclideanSpace.basisFun (Fin 2) ℝ 1)) = φ := funext p8
    have hg := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1)
      (jin g hφ (T • EuclideanSpace.basisFun (Fin 2) ℝ 1) (ahY t 0))
    rw [he] at hg
    dsimp only [ahY] at hg ⊢
    simp only [zero_smul, add_zero] at hg ⊢
    dsimp only [V]
    exact congrArg (fun z : ℝ => -2 * z) hg.symm
  have hconst (t : ℝ) (ht : 0 < t) : F t = F 1 :=
    sRz hS hV T (fun r hr θ =>
      sRy g hφ (ahY r θ) (ai3 r hr θ))
      hper ht zero_lt_one
  have hbound (t : ℝ) : ‖F t‖ ≤ ∫ θ in 0..T, 2 * agl g φ (ahY t θ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT.le ?_ ?_
    · refine Eventually.of_forall fun θ _ => ?_
      have h0 := bZU g φ (ahY t θ) 0
      have h1 := bZU g φ (ahY t θ) 1
      change ‖_ - _‖ ≤ 2 * (1 / 2 * Matrix.trace _)
      rw [Matrix.trace_fin_two, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hc := ((cOQ g hφ 0 0).continuous.add
        (cOQ g hφ 1 1).continuous).comp
        (show Continuous (ahY t) by unfold ahY; fun_prop)
      convert hc.intervalIntegrable (μ := volume) 0 T using 1
      unfold agl
      simp only [Matrix.trace_fin_two, Function.comp_def, Pi.add_apply]
      funext θ; ring
  have hci : IntegrableOn (fun _ : ℝ => F 1) (Ioi 0) := hfinite.mono'
    aestronglyMeasurable_const (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← hconst t ht]
      exact hbound t)
  have hz : F 1 = 0 := by
    rcases integrable_const_iff.mp hci with h | h
    · exact h
    · have hh := h.measure_univ_lt_top
      exfalso
      simp only [Measure.restrict_apply_univ, Real.volume_Ioi, lt_self_iff_false] at hh
  intro t ht
  have he : F t = 0 := (hconst t ht).trans hz
  have hi (i : Fin 2) : IntervalIntegrable
      (fun θ => xZ g φ (ahY t θ) i i) volume 0 T :=
    ((cOQ g hφ i i).continuous.comp
      (show Continuous (ahY t) by unfold ahY; fun_prop)).intervalIntegrable
        0 T
  rw [show F t = (∫ θ in 0..T, xZ g φ (ahY t θ) 0 0) -
    (∫ θ in 0..T, xZ g φ (ahY t θ) 1 1) from
      intervalIntegral.integral_sub (hi 0) (hi 1)] at he
  exact sub_eq_zero.mp he
private theorem sRA {v : ℝ → ℝ} (hv : Qp v)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ θ in 0..T, v θ) ^ 2 ≤ T * (∫ θ in 0..T, (v θ) ^ 2) := by
  let I := ∫ θ in 0..T, v θ
  let J := ∫ θ in 0..T, (v θ) ^ 2
  have hi := hv.intervalIntegrable (μ := volume) 0 T
  have hj := (hv.pow 2).intervalIntegrable (μ := volume) 0 T
  have am5 (a : ℝ) : 0 ≤ T * (a * a) + (2 * I) * a + J := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hT
      (fun θ _ => sq_nonneg (v θ + a))
    have he : (fun θ => (v θ + a) ^ 2) =
        (fun θ => ((v θ) ^ 2 + (2 * a) * v θ) + a ^ 2) := by funext θ; ring
    rw [he] at h
    erw [intervalIntegral.integral_add (hj.add (hi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add hj (hi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at h
    simp only [sub_zero, smul_eq_mul] at h
    change 0 ≤ J + (2 * a) * I + T * a ^ 2 at h
    nlinarith only [h]
  have hd := discrim_le_zero am5
  unfold discrim at hd
  change I ^ 2 ≤ T * J
  nlinarith only [hd]
theorem nVC
    {F : Type*} [Qe F] [Qk ℝ F] [CompleteSpace F]
    {u : ℝ → F} (hu : Qo ℝ ∞ u) {T : ℝ} (hT : 0 < T) {θ : ℝ}
    (hθ : θ ∈ Icc 0 T) :
    ‖u θ - T⁻¹ • (∫ s in 0..T, u s)‖ ^ 2 ≤
      4 * T * (∫ s in 0..T, ‖deriv u s‖ ^ 2) := by
  let I := ∫ s in 0..T, ‖deriv u s‖
  have hv : Continuous (fun s => ‖deriv u s‖) := (hu.continuous_deriv (by simp)).norm
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hT.le (fun _ _ => norm_nonneg _)
  have aWY (r : ℝ) (hr : r ∈ Icc 0 T) : ‖u r - u 0‖ ≤ I := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hu.differentiable (by simp) s).hasDerivAt)
      ((hu.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 r)
    rw [← he]
    exact (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun _ => norm_nonneg _) (hv.intervalIntegrable 0 T))
  have aJx : u θ - T⁻¹ • (∫ s in 0..T, u s) =
      T⁻¹ • (∫ s in 0..T, u θ - u s) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hu.continuous.intervalIntegrable 0 T), intervalIntegral.integral_const, sub_zero,
      smul_sub, inv_smul_smul₀ hT.ne']
  have hb : ‖∫ s in 0..T, u θ - u s‖ ≤ (2 * I) * T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun s => u θ - u s) (C := 2 * I) (fun s hs => ?_)
    · simpa only [sub_zero, abs_of_pos hT] using h
    · have hs' : s ∈ Icc 0 T := by
        rw [Set.uIoc_of_le hT.le] at hs
        exact ⟨hs.1.le, hs.2⟩
      have htri := norm_sub_le_norm_sub_add_norm_sub (u θ) (u 0) (u s)
      rw [norm_sub_rev (u 0) (u s)] at htri
      exact htri.trans (by linarith [aWY θ hθ, aWY s hs'])
  have hn : ‖u θ - T⁻¹ • (∫ s in 0..T, u s)‖ ≤ 2 * I := by
    rw [aJx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
    calc
      _ ≤ T⁻¹ * ((2 * I) * T) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hT.le)
      _ = 2 * I := by field_simp
  have hs := mul_self_le_mul_self (norm_nonneg _) hn
  have hc := sRA hv hT.le
  change I ^ 2 ≤ T * (∫ s in 0..T, ‖deriv u s‖ ^ 2) at hc
  nlinarith only [hs, hc]
def dM1 {k : ℕ} (u : aW → Qa ℝ (Fin k)) (T t : ℝ) :=
  T⁻¹ • (∫ θ in 0..T, u (ahY t θ))
theorem sRB {k : ℕ} {u : aW → Qa ℝ (Fin k)}
    (hu : Qo ℝ ∞ u) (T : ℝ) : Qo ℝ ∞ (dM1 u T) := by
  have hp : Qo ℝ ∞ (fun x : ℝ × ℝ => ahY x.1 x.2) := by
    unfold ahY; fun_prop
  exact (contDiff_const (c := T⁻¹)).smul
    (Poincare.Analysis.gna (hu.comp hp) 0 T)
theorem sRC {k : ℕ} {u : aW → Qa ℝ (Fin k)}
    (hu : Qo ℝ ∞ u) (T t : ℝ) :
    Qm (dM1 u T)
      (dM1 (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) T t) t :=
  (gni hu T t).const_smul T⁻¹
def be3 {k : ℕ} (u : aW → Qa ℝ (Fin k))
    (i : Fin 2) (x : aW) := fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ i)
theorem dxQ {k : ℕ} {u : aW → Qa ℝ (Fin k)}
    (hu : Qo ℝ ∞ u) (i : Fin 2) : Qo ℝ ∞ (be3 u i) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const
def b9f {k : ℕ} (u : aW → Qa ℝ (Fin k))
    (T : ℝ) (x : aW) := u x - dM1 u T (x 0)
theorem c7P (t θ : ℝ) : ahY t θ 0 = t := by
  simp [ahY, EuclideanSpace.basisFun_apply]
theorem gnh {k : ℕ} {u : aW → Qa ℝ (Fin k)}
    (hu : Qo ℝ ∞ u) (T : ℝ) : Qo ℝ ∞ (b9f u T) := by
  have hc : ContDiff ℝ ∞ (fun x : aW => x 0) := by fun_prop
  exact hu.sub ((sRB hu T).comp hc)
theorem sRD {k : ℕ} {u : aW → Qa ℝ (Fin k)}
    (hu : Qo ℝ ∞ u) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (∫ θ in 0..T, b9f u T (ahY t θ)) = 0 := by
  have hi : Qu (fun θ => u (ahY t θ)) volume 0 T :=
    (hu.continuous.comp (show Continuous (ahY t) by
      unfold ahY; fun_prop)).intervalIntegrable 0 T
  simp only [b9f, c7P, dM1]
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]
theorem sRE {k : ℕ} {u : aW → Qa ℝ (Fin k)}
    (hu : Qo ℝ ∞ u) (T t θ : ℝ) :
    Qm (fun s => b9f u T (ahY s θ))
      (b9f (be3 u 0) T (ahY t θ)) t := by
  have h := ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (g9A t θ)).sub (sRC hu T t)
  simp only [b9f, c7P, be3]
  simp only [Function.comp_def] at h
  exact h
theorem sRF {k : ℕ} {u : aW → Qa ℝ (Fin k)}
    (hu : Qo ℝ ∞ u) (T t θ : ℝ) :
    Qm (fun s => b9f u T (ahY t s))
      (be3 u 1 (ahY t θ)) θ := by
  have h := ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
    (gnj t θ)).sub_const (dM1 u T t)
  simpa only [Function.comp_def, b9f, c7P, be3] using h
private theorem sRG {k : ℕ}
    {u : aW → Qa ℝ (Fin k)} (hu : Qo ℝ ∞ u) (T t : ℝ)
    (p8 : ∀ x, u (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = u x) :
    (∫ θ in 0..T, ‖be3 u 1 (ahY t θ)‖ ^ 2 +
      inner ℝ (b9f u T (ahY t θ))
        (be3 (be3 u 1) 1 (ahY t θ))) = 0 := by
  let Z := be3 u 1
  let w := b9f u T
  have hZ := dxQ hu 1
  have hZ1 := dxQ hZ 1
  have hw := gnh hu T
  have hd (θ : ℝ) : Qm
      (fun s => inner ℝ (w (ahY t s)) (Z (ahY t s)))
      (‖Z (ahY t θ)‖ ^ 2 + inner ℝ (w (ahY t θ))
        (be3 Z 1 (ahY t θ))) θ := by
    have h := (sRF hu T t θ).inner ℝ
      ((hZ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (gnj t θ))
    simp only [Function.comp_def, real_inner_self_eq_norm_sq, add_comm] at h
    exact h
  have hcont : Qp (fun θ => ‖Z (ahY t θ)‖ ^ 2 +
      inner ℝ (w (ahY t θ)) (be3 Z 1 (ahY t θ))) :=
    ((hZ.continuous.norm.pow 2).add (hw.continuous.inner hZ1.continuous)).comp
      (show Continuous (ahY t) by unfold ahY; fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hcont.intervalIntegrable 0 T)]
  have hpoint : ahY t T = ahY t 0 +
      T • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by simp [ahY]
  have hwp : w (ahY t T) = w (ahY t 0) := by
    simp only [w, b9f, c7P]
    rw [hpoint, p8]
  have hzp : Z (ahY t T) = Z (ahY t 0) := by
    have hf := congrArg (fun f : aW → Qa ℝ (Fin k) =>
      fderiv ℝ f (ahY t 0)) (funext p8)
    rw [fderiv_comp_add_right] at hf
    rw [hpoint]
    exact congrArg (fun L => L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) hf
  rw [hwp, hzp, sub_self]
theorem sRg {k : ℕ}
    {u : aW → Qa ℝ (Fin k)} (hu : Qo ℝ ∞ u)
    {T : ℝ} (hT : 0 < T) (t : ℝ)
    (p8 : ∀ x, u (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = u x) :
    Qm
      (fun s => ∫ θ in 0..T, inner ℝ (b9f u T (ahY s θ))
        (be3 u 0 (ahY s θ)))
      (∫ θ in 0..T,
        ‖b9f (be3 u 0) T (ahY t θ)‖ ^ 2 +
        ‖be3 u 1 (ahY t θ)‖ ^ 2 +
        inner ℝ (b9f u T (ahY t θ))
          (be3 (be3 u 0) 0 (ahY t θ) +
            be3 (be3 u 1) 1 (ahY t θ))) t := by
  let Y := be3 u 0
  let Z := be3 u 1
  let w := b9f u T
  let v := b9f Y T
  let S := fun x => inner ℝ (w x) (Y x)
  let A := fun x => ‖Z x‖ ^ 2 + inner ℝ (w x) (be3 Z 1 x)
  let B := fun x => inner ℝ (dM1 Y T t) (v x)
  let D := fun x => ‖v x‖ ^ 2 + ‖Z x‖ ^ 2 +
    inner ℝ (w x) (be3 Y 0 x + be3 Z 1 x)
  have hY := dxQ hu 0
  have hZ := dxQ hu 1
  have hw := gnh hu T
  have hv := gnh hY T
  have hY0 := dxQ hY 0
  have hZ1 := dxQ hZ 1
  have hS : Qo ℝ ∞ S := hw.inner ℝ hY
  have hp : Continuous (ahY t) := by unfold ahY; fun_prop
  have hA : Qu (fun θ => A (ahY t θ)) volume 0 T :=
    (((hZ.continuous.norm.pow 2).add (hw.continuous.inner hZ1.continuous)).comp
      hp).intervalIntegrable 0 T
  have hB : Qu (fun θ => B (ahY t θ)) volume 0 T :=
    ((continuous_const.inner hv.continuous).comp hp).intervalIntegrable 0 T
  have hD : Qu (fun θ => D (ahY t θ)) volume 0 T :=
    ((((hv.continuous.norm.pow 2).add (hZ.continuous.norm.pow 2)).add
      (hw.continuous.inner (hY0.continuous.add hZ1.continuous))).comp hp).intervalIntegrable 0 T
  have hAz : (∫ θ in 0..T, A (ahY t θ)) = 0 :=
    sRG hu T t p8
  have hBz : (∫ θ in 0..T, B (ahY t θ)) = 0 := by
    have hh := (innerSL ℝ (dM1 Y T t)).intervalIntegral_comp_comm
      ((hv.continuous.comp hp).intervalIntegrable (μ := volume) 0 T)
    simp only [Function.comp_def] at hh
    rw [sRD hY hT t, map_zero] at hh
    exact hh
  have hd (θ : ℝ) : fderiv ℝ S (ahY t θ)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        D (ahY t θ) - A (ahY t θ) + B (ahY t θ) := by
    have h1 := (hS.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (g9A t θ)
    have h2 := (sRE hu T t θ).inner ℝ
      ((hY.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (g9A t θ))
    have he := h1.unique h2
    simp only [Function.comp_def] at he
    rw [he]
    change inner ℝ (w (ahY t θ)) (be3 Y 0 (ahY t θ)) +
      inner ℝ (v (ahY t θ)) (Y (ahY t θ)) = _
    have hy : Y (ahY t θ) = v (ahY t θ) + dM1 Y T t := by
      simp [v, b9f, c7P]
    rw [hy, inner_add_right, real_inner_self_eq_norm_sq]
    dsimp only [D, A, B]
    rw [inner_add_right, real_inner_comm (v (ahY t θ)) (dM1 Y T t)]
    ring
  have h := gni hS T t
  have he : (∫ θ in 0..T, fderiv ℝ S (ahY t θ)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = ∫ θ in 0..T, D (ahY t θ) := by
    simp_rw [hd]
    rw [intervalIntegral.integral_add (hD.sub hA) hB,
      intervalIntegral.integral_sub hD hA, hAz, hBz, sub_zero, add_zero]
  rw [he] at h
  exact h
theorem sRi {k : ℕ}
    {u : aW → Qa ℝ (Fin k)} (hu : Qo ℝ ∞ u)
    {T : ℝ} (hT : 0 < T) (t : ℝ) :
    |∫ θ in 0..T, inner ℝ (b9f u T (ahY t θ))
        (be3 u 0 (ahY t θ))| ≤
      T * (∫ θ in 0..T, ‖be3 u 0 (ahY t θ)‖ ^ 2 +
        ‖be3 u 1 (ahY t θ)‖ ^ 2) := by
  let Y := be3 u 0
  let Z := be3 u 1
  let w := b9f u T
  let J := ∫ θ in 0..T, ‖Z (ahY t θ)‖ ^ 2
  have hp : ContDiff ℝ ∞ (ahY t) := by unfold ahY; fun_prop
  have hY := dxQ hu 0
  have hZ := dxQ hu 1
  have hw := gnh hu T
  have hder (θ : ℝ) : deriv (u ∘ ahY t) θ = Z (ahY t θ) := by
    exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (gnj t θ)).deriv
  have a8M (θ : ℝ) (hθ : θ ∈ Icc 0 T) : ‖w (ahY t θ)‖ ^ 2 ≤ 4 * T * J := by
    have h := nVC (hu.comp hp) hT hθ
    simp_rw [hder] at h
    simpa only [w, b9f, dM1, c7P, Function.comp_def] using h
  have hpoint (θ : ℝ) (hθ : θ ∈ Icc 0 T) :
      |inner ℝ (w (ahY t θ)) (Y (ahY t θ))| ≤
        J + T * ‖Y (ahY t θ)‖ ^ 2 := by
    have hc := abs_real_inner_le_norm (w (ahY t θ)) (Y (ahY t θ))
    have hs := sq_nonneg (‖w (ahY t θ)‖ - 2 * T * ‖Y (ahY t θ)‖)
    have hh := a8M θ hθ
    have hb : 4 * T * (‖w (ahY t θ)‖ * ‖Y (ahY t θ)‖) ≤
        4 * T * (J + T * ‖Y (ahY t θ)‖ ^ 2) := by
      nlinarith only [hs, hh]
    exact hc.trans ((mul_le_mul_iff_right₀ (by positivity : 0 < 4 * T)).mp hb)
  have hIi : Qu (fun θ =>
      |inner ℝ (w (ahY t θ)) (Y (ahY t θ))|) volume 0 T :=
    (((hw.continuous.inner hY.continuous).comp hp.continuous).abs).intervalIntegrable 0 T
  have hYi := ((hY.continuous.norm.pow 2).comp hp.continuous).intervalIntegrable
    (μ := volume) 0 T
  have hZi := ((hZ.continuous.norm.pow 2).comp hp.continuous).intervalIntegrable
    (μ := volume) 0 T
  calc
    _ ≤ ∫ θ in 0..T, |inner ℝ (w (ahY t θ)) (Y (ahY t θ))| :=
      intervalIntegral.abs_integral_le_integral_abs hT.le
    _ ≤ ∫ θ in 0..T, J + T * ‖Y (ahY t θ)‖ ^ 2 :=
      intervalIntegral.integral_mono_on hT.le hIi
        (intervalIntegrable_const.add (hYi.const_mul T)) hpoint
    _ = T * (∫ θ in 0..T, ‖Y (ahY t θ)‖ ^ 2 +
        ‖Z (ahY t θ)‖ ^ 2) := by
      erw [intervalIntegral.integral_add intervalIntegrable_const (hYi.const_mul T),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hYi hZi]
      simp only [sub_zero, smul_eq_mul, J, Z, Function.comp_def, Pi.pow_apply]
      ring
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Manifold ContDiff Pointwise
noncomputable section
universe u
namespace PoincareMT.q6
theorem dxz {E : Type*} [Qe E] [Qk ℝ E]
    (u : aW → E) (a : aW) (s : ℝ) (z : aW) :
    fderiv ℝ (fun y => u (a + s • y)) z = s • fderiv ℝ u (a + s • z) := by
  change fderiv ℝ (fun y => (fun w => u (a + w)) (s • y)) z = _
  rw [fderiv_comp_smul (f := fun w => u (a + w)) s, fderiv_comp_add_left]
theorem sJy {E : Type*} [Qe E] [Qk ℝ E]
    (u : aW → E) (a : aW) (s : ℝ) (z v w : aW) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => u (a + s • x)) y v) z w =
      s ^ 2 • fderiv ℝ (fun y => fderiv ℝ u y v) (a + s • z) w := by
  simp_rw [dxz, smul_apply]
  change fderiv ℝ (s • (fun y => fderiv ℝ u (a + s • y) v)) z w = _
  rw [fderiv_const_smul_field, Pi.smul_apply,
    dxz (fun y => fderiv ℝ u y v) a s z]
  simp only [smul_apply, smul_smul, pow_two]
theorem jhm (a : aW) {s : ℝ} (hs : 0 < s) (R : ℝ) :
    (fun z : aW => a + s • z) '' Metric.closedBall 0 R =
      Metric.closedBall a (s * R) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw) hs.le
  · intro hz
    refine ⟨s⁻¹ • (z - a), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      have h := mul_le_mul_of_nonneg_left
        (show ‖z - a‖ ≤ s * R by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)
        (inv_nonneg.mpr hs.le)
      simpa only [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] using h
    · change a + s • (s⁻¹ • (z - a)) = z
      rw [smul_inv_smul₀ hs.ne']
      abel
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
omit [Qd (𝓡 n) ∞ M] in
theorem sJz (f : aW → M)
    (hf : MDifferentiable (𝓡 2) (𝓡 n) f) (a : aW) (s : ℝ) (z : aW) :
    mfderiv (𝓡 2) (𝓡 n) (fun y => f (a + s • y)) z =
      s • mfderiv (𝓡 2) (𝓡 n) f (a + s • z) := by
  have hA : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y : aW => a + s • y) z
      (s • ContinuousLinearMap.id ℝ aW) :=
    (((hasFDerivAt_id z).const_smul s).const_add a).hasMFDerivAt
  change mfderiv (𝓡 2) (𝓡 n) (f ∘ (fun y => a + s • y)) z = _
  rw [mfderiv_comp z (hf _) hA.mdifferentiableAt, hA.mfderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  rfl
theorem sJA (g : RiemannianMetric n M) (f : aW → M)
    (hf : MDifferentiable (𝓡 2) (𝓡 n) f) (a : aW) (s : ℝ) (z : aW) :
    xZ g (fun y => f (a + s • y)) z = s ^ 2 • xZ g f (a + s • z) := by
  ext i j
  simp only [xZ, sJz f hf, smul_apply,
    Matrix.smul_apply, smul_eq_mul, map_smul]
  ring_nf
  rfl
theorem kLa (g : RiemannianMetric n M) (f : aW → M)
    (hf : MDifferentiable (𝓡 2) (𝓡 n) f) (a : aW) (s : ℝ) (z : aW) :
    agl g (fun y => f (a + s • y)) z =
      s ^ 2 * agl g f (a + s • z) := by
  unfold agl
  rw [sJA g f hf]
  simp only [Matrix.trace_smul, smul_eq_mul]
  ring
theorem gmD (F : aW → ℝ) (a : aW)
    {s : ℝ} (hs : 0 < s) (S : Set aW) :
    (∫ z in S, s ^ 2 * F (a + s • z)) =
      ∫ z in (fun w => a + s • w) '' S, F z := by
  rw [integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume (fun w => F (a + w)) S hs]
  have hdim : Module.finrank ℝ aW = 2 := by simp [aW]
  rw [hdim, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
  have ht := (measurePreserving_add_left (volume : Measure aW) a).setIntegral_image_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding F (s • S)
  have hset : (fun x : aW => a + x) '' (s • S) =
      (fun w => a + s • w) '' S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨s • w, ⟨w, hw, rfl⟩, rfl⟩
  rw [← ht, hset]
theorem sJB
    {E : Type*} [Qe E] [Qk ℝ E]
    (Gamma : E → E →L[ℝ] E →L[ℝ] E) (u V : aW → E)
    (a : aW) (s t : ℝ) (z d : aW) :
    ah8.aco Gamma (fun y => u (a + s • y))
      (fun y => t • V (a + s • y)) d z =
        (s * t) • ah8.aco Gamma u V d (a + s • z) := by
  unfold ah8.aco
  rw [dxz]
  have hd : fderiv ℝ (fun y => t • V (a + s • y)) z =
      t • (s • fderiv ℝ V (a + s • z)) := by
    change fderiv ℝ (t • (fun y => V (a + s • y))) z = _
    rw [fderiv_const_smul_field, Pi.smul_apply, dxz]
  rw [hd]
  simp only [smul_apply, map_smul, smul_add, smul_smul]
  module
theorem nTb
    {E : Type*} [Qe E] [Qk ℝ E]
    (Gamma : E → E →L[ℝ] E →L[ℝ] E) (u : aW → E)
    (q : aW → ℝ) (hq : ∀ x, 0 ≤ q x)
    (a : aW) (s rho alpha : ℝ) (z : aW) :
    (∑ i : Fin 2, ah8.aco Gamma (fun y => u (a + s • y))
      (fun y => ((s * rho) ^ 2 + s ^ 2 * q (a + s • y)) ^ (alpha - 1) •
        fderiv ℝ (fun w => u (a + s • w)) y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z) =
      (s ^ 2 * (s ^ 2) ^ (alpha - 1)) •
        ∑ i : Fin 2, ah8.aco Gamma u
          (fun y => (rho ^ 2 + q y) ^ (alpha - 1) •
            fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
              (EuclideanSpace.basisFun (Fin 2) ℝ i) (a + s • z) := by
  have aqc (i : Fin 2) :
      (fun y => ((s * rho) ^ 2 + s ^ 2 * q (a + s • y)) ^ (alpha - 1) •
        fderiv ℝ (fun w => u (a + s • w)) y (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      (fun y => (s * (s ^ 2) ^ (alpha - 1)) •
        ((rho ^ 2 + q (a + s • y)) ^ (alpha - 1) •
          fderiv ℝ u (a + s • y) (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
    funext y
    rw [dxz]
    have hbase : (s * rho) ^ 2 + s ^ 2 * q (a + s • y) =
        s ^ 2 * (rho ^ 2 + q (a + s • y)) := by ring
    rw [hbase, Real.mul_rpow (sq_nonneg s) (add_nonneg (sq_nonneg rho) (hq _))]
    simp only [smul_apply, smul_smul]
    congr 1
    ring
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [aqc i]
  have h := sJB Gamma u
    (fun y => (rho ^ 2 + q y) ^ (alpha - 1) •
      fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
    a s (s * (s ^ 2) ^ (alpha - 1)) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hc : s * (s * (s ^ 2) ^ (alpha - 1)) = s ^ 2 * (s ^ 2) ^ (alpha - 1) := by ring
  rw [hc] at h
  exact h
end PoincareMT.q6
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem sEG [T2Space M]
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : D.ahW)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    (B : Qh (Qa ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hB : Qf (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : Qf (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hvB : v ∈ B.source)
    (hv0 : v ≠ 0)
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    {κ ρ : ℝ} (hρ : 0 ≤ ρ) (hρv : ρ ≤ ‖v‖)
    (hball : ∀ y, (g.edist y (e v)).toReal ≤ ρ → ∀ u z,
      κ * (g.inner y u u * g.inner y z z - (g.inner y u z) ^ 2) ≤
        D.jW y u z u z)
    (w : Qj (𝓡 n) (e v)) :
    D.k8 (fun y => ‖B.symm y‖) (e v) w w ≤
      (1 / ‖v‖ - κ * ‖v‖ * ((1 - (1 - ρ / ‖v‖) ^ 3) / 3)) *
        (g.inner (e v) w w - (mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w) ^ 2) := by
  have hD : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have heq : e =ᶠ[𝓝 v] B :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hvB) heB
  have hiB : (mfderiv (𝓡 n) (𝓡 n) B v).IsInvertible := ⟨hD.mfderiv hvB, rfl⟩
  have hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
    rw [heq.mfderiv_eq]
    exact hiB
  have hcoeff : g.c7 e =ᶠ[𝓝 v] g.c7 B := by
    filter_upwards [eventually_eventually_nhds.mpr heq] with y hy
    change e =ᶠ[𝓝 y] B at hy
    unfold c7
    rw [hy.mfderiv_eq, hy.self_of_nhds]
  have hΓ : ajp (g.c7 e) v =
      ajp (g.c7 B) v := by
    funext a b
    simp only [ajp, hcoeff.self_of_nhds, hcoeff.fderiv_eq]
  have afr : ∀ᶠ y in 𝓝 v, ∀ z,
      g.c7 B y y z = inner ℝ y z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv, hcoeff] with y hy hcy z
    rw [← hcy]
    exact g.djP D he hnorm ads y hy z
  let z := (mfderiv (𝓡 n) (𝓡 n) e v).inverse w
  have hbound := fDu.sEz
    g D hsec he hnorm ads hv hv0 hi.bijective hmin hρ hρv hball z
  have hsq := g.nQX D B hB hBi hvB hv0 afr z
  rw [← heq.mfderiv_eq, ← heq.self_of_nhds, hi.self_apply_inverse] at hsq
  rw [hcoeff.self_of_nhds, hΓ] at hbound
  have afR : g.c7 B v z z = g.inner (e v) w w := by
    rw [← hcoeff.self_of_nhds]
    change g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v z)
      (mfderiv (𝓡 n) (𝓡 n) e v z) = _
    rw [hi.self_apply_inverse]
  rw [afR] at hbound
  have hs := g74 B hBi (B.map_source hvB)
    (by simpa only [B.left_inv hvB] using hv0)
  rw [← heq.self_of_nhds] at hs
  have hmul := D.nQY hs hs w w
  simp only [← sq, show B.symm (e v) = v by rw [heq.self_of_nhds, B.left_inv hvB]] at hmul
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have oR := D.jgl B hB hBi hvB hv0
    (afr.self_of_nhds)
  have hwB : mfderiv (𝓡 n) (𝓡 n) B v z = w := by
    rw [← heq.mfderiv_eq]
    exact hi.self_apply_inverse w
  have hd : mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w =
      ‖v‖⁻¹ * inner ℝ v z := by
    rw [← D.aha, heq.self_of_nhds, oR]
    rw [← hwB]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact congrArg (fun a : ℝ => ‖v‖⁻¹ * a) (afr.self_of_nhds z)
  have hinner : inner ℝ v z =
      ‖v‖ * mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w := by
    rw [hd, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hinner] at hbound
  apply (mul_le_mul_iff_of_pos_right hr).mp
  have cOt :
      ((1 / ‖v‖ - κ * ‖v‖ * ((1 - (1 - ρ / ‖v‖) ^ 3) / 3)) *
        (g.inner (e v) w w - (mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w) ^ 2)) * ‖v‖ =
      (g.inner (e v) w w - κ * (‖v‖ ^ 2 * g.inner (e v) w w -
        (‖v‖ * mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w) ^ 2) *
          ((1 - (1 - ρ / ‖v‖) ^ 3) / 3)) -
            (mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w) ^ 2 := by
    field_simp
    ring
  rw [cOt]
  nlinarith only [hmul, hsq, hbound]
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff Bundle Interval
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
theorem go5
    (F : Qh (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2))) (k : Fin 3) :
    (fun t : ℝ => F (AffineMap.lineMap (b (k + 1)) (b ((k + 1) + 1)) t)) '' Icc (0 : ℝ) 1 =
      F '' affineSegment ℝ (b (k.succAbove 0)) (b (k.succAbove 1)) := by
  have himage (p q : Qa ℝ (Fin 2)) :
      (fun t : ℝ => F (AffineMap.lineMap p q t)) '' Icc (0 : ℝ) 1 = F '' affineSegment ℝ p q := by
    rw [affineSegment, image_image]
  rw [himage]
  fin_cases k
  · rfl
  · change F '' affineSegment ℝ (b 2) (b 0) = F '' affineSegment ℝ (b 0) (b 2)
    rw [affineSegment_eq_segment, affineSegment_eq_segment, segment_symm]
  · rfl
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem tdk (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t u : M.Triangle)
    {s : Finset (M.anq f)}
    (ht : s ∈ M.bme f t) (hu : s ∈ M.bme f u) :
    t = u := by
  by_contra htu
  let a : (M.aQn f).Triangle :=
    ⟨s, M.dkY f |>.mpr ⟨t, ht⟩⟩
  let b := acE (M.aQn f) a
  have hsub : range b ⊆
      convexHull ℝ (range (acE M t)) ∩
        convexHull ℝ (range (acE M u)) := by
    simp only [aJD]
    intro z hz
    have hz' : z ∈ convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set _)) := by
      apply subset_convexHull
      simpa only [b, aJD, a, vE.aQn] using hz
    exact ⟨M.d4x f t ht hz',
      M.d4x f u hu hz'⟩
  apply (affineIndependent_iff_not_collinear.mp b.ind)
  rcases fbG M t u htu with
    ⟨k, l, hinter, _⟩ | ⟨v, _, hinter⟩
  · have hb (i : Fin 3) : b i ∈
        line[ℝ, acE M t (k.succAbove 0),
          acE M t (k.succAbove 1)] := by
      apply convexHull_subset_affineSpan
      rw [convexHull_pair, ← affineSegment_eq_segment, ← hinter]
      exact hsub (mem_range_self i)
    have heq : (b : Fin 3 → Plane) = ![b 0, b 1, b 2] := by
      funext i
      fin_cases i <;> rfl
    have hr := congrArg Set.range heq
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union,
      insert_empty_eq] at hr
    rw [hr]
    exact collinear_triple_of_mem_affineSpan_pair (hb 0) (hb 1) (hb 2)
  · exact (collinear_singleton ℝ (M.position v)).subset (hsub.trans hinter)
private def tdl (N : vE) {V : Type}
    (T : Finset (Finset V)) (p : V → Plane) :=
  {e : N.Triangle ≃ {s : Finset V // s ∈ T} //
    ∀ s, range (acE N s) = p '' ((e s).1 : Set V)}
private def n52 (M : vE) (f : Plane →ᵃ[ℝ] ℝ)
    (t : M.Triangle) :
    tdl (M.b9w f t)
      (M.bme f t) ((↑) : M.anq f → Plane) := by
  unfold vE.b9w vE.bme
  split_ifs <;> exact ⟨Equiv.refl _, fun s => aJD _ s⟩
def d4y (M : vE) (f : Plane →ᵃ[ℝ] ℝ)
    (t : M.Triangle) :
    (M.b9w f t).Triangle ≃
      {s : Finset (M.anq f) // s ∈ M.bme f t} :=
  (n52 M f t).1
theorem tdm (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle)
    (s : (M.b9w f t).Triangle) :
    range (acE (M.b9w f t) s) =
      ((↑) : M.anq f → Plane) ''
        ((d4y M f t s).1 : Set (M.anq f)) :=
  (n52 M f t).2 s
def gpH (M : vE) (f : Plane →ᵃ[ℝ] ℝ) :
    (Σ t : M.Triangle, (M.b9w f t).Triangle) ≃
      (M.aQn f).Triangle :=
  Equiv.ofBijective (fun a =>
    ⟨(d4y M f a.1 a.2).1,
      M.dkY f |>.mpr
        ⟨a.1, (d4y M f a.1 a.2).2⟩⟩) (by
    constructor
    · rintro ⟨t, s⟩ ⟨u, r⟩ h
      have hv : (d4y M f t s).1 =
          (d4y M f u r).1 := congrArg Subtype.val h
      have htu : t = u := tdk M f t u
        (d4y M f t s).2
        (hv ▸ (d4y M f u r).2)
      subst u
      have hsr : s = r := (d4y M f t).injective (Subtype.ext hv)
      subst r
      rfl
    · rintro ⟨s, hs⟩
      obtain ⟨t, ht⟩ := M.dkY f |>.mp hs
      refine ⟨⟨t, (d4y M f t).symm ⟨s, ht⟩⟩, ?_⟩
      apply Subtype.ext
      change ((d4y M f t)
        ((d4y M f t).symm ⟨s, ht⟩)).1 = s
      simp only [Equiv.apply_symm_apply])
theorem jl9 (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle)
    (s : (M.b9w f t).Triangle) :
    range (acE (M.aQn f)
      (gpH M f ⟨t, s⟩)) =
        range (acE (M.b9w f t) s) := by
  rw [aJD, tdm]
  rfl
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
theorem tdn
    (g : RiemannianMetric 2 S) (F : Qh Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ) (x : S) :
    afF g F (M.aQn f) x =
      ∑ t : M.Triangle,
        afF g F (M.b9w f t) x := by
  unfold afF
  rw [← (gpH M f).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  exact d4v g F _ _
    (jl9 M f t s) x
theorem n5w
    (g : RiemannianMetric 2 S) (F : Qh Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ)
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source) (x : S) :
    afF g F (M.aQn f) x =
      afF g F M x +
      ∑ t : M.Triangle, ∑ q ∈ (bmd M f t).toFinset,
        if F q = x then Real.pi else 0 := by
  rw [tdn]
  simp_rw [n5Y g F M f _ hF hFi
    ((aMZ M _).trans hM) x]
  rw [Finset.sum_add_distrib]
  rfl
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
theorem s8W {I : Type*}
    (face : I → auq S) (F : I → Qh Plane S)
    (b : I → AffineBasis (Fin 3) ℝ Plane)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (i j : I) (v : Fin 3) (hqj : F i (b i v) ∈ (face j).carrier) :
    ∃ k : Fin 3, F j (b j k) = F i (b i v) := by
  by_cases hji : j = i
  · subst j
    exact ⟨v, rfl⟩
  have hqi : F i (b i v) ∈ (face i).carrier := by
    rw [o7 i]
    exact mem_image_of_mem (F i) (subset_convexHull ℝ _ (mem_range_self v))
  rcases hinter j i hji with ⟨k, l, nZ, u6⟩ | ⟨w, hw⟩
  · have bH1 : F i (b i v) ∈ ((face i).boundary l).map '' Icc (0 : ℝ) 1 := by
      rw [← u6, ← nZ]
      exact ⟨hqj, hqi⟩
    obtain ⟨t, ht, htq⟩ := bH1
    have u7 := htq
    rw [fq i l] at u7
    have rP := Euler.jlp (F j) (b j) (hsource j)
      k ((face i).boundary l) (hinj i l) (by rw [← fq j k]; exact u6.symm)
    have eoJ : F i (b i v) ∈
        ({F j (b j (k.succAbove 0)), F j (b j (k.succAbove 1))} : Set S) := by
      rcases Euler.fFX (F i) (b i) (hsource i) l v ht u7 with h0 | h1
      · rw [h0] at htq
        exact htq ▸ rP.1
      · rw [h1] at htq
        exact htq ▸ rP.2
    rcases eoJ with h0 | h1
    · exact ⟨k.succAbove 0, h0.symm⟩
    · exact ⟨k.succAbove 1, (mem_singleton_iff.mp h1).symm⟩
  · exact ⟨w, (mem_singleton_iff.mp (hw ⟨hqj, hqi⟩)).symm⟩
theorem jlq {I : Type*}
    (face : I → auq S) (F : I → Qh Plane S)
    (b : I → AffineBasis (Fin 3) ℝ Plane)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (q : Euler.ali F b) (j : I) :
    q.1 ∈ (face j).carrier ↔ ∃! k : Fin 3, F j (b j k) = q.1 := by
  constructor
  · intro hq
    obtain ⟨⟨i, v⟩, hv⟩ := q.2
    change F i (b i v) = q.1 at hv
    have hq' : F i (b i v) ∈ (face j).carrier := hv.symm ▸ hq
    obtain ⟨k, hk⟩ := s8W face F b
      hsource o7 fq hinj hinter i j v hq'
    refine ⟨k, hk.trans hv, ?_⟩
    intro l hl
    apply (b j).ind.injective
    exact (F j).injOn (hsource j (subset_convexHull ℝ _ (mem_range_self l)))
      (hsource j (subset_convexHull ℝ _ (mem_range_self k))) (hl.trans (hk.trans hv).symm)
  · rintro ⟨k, hk, _⟩
    rw [o7 j, ← hk]
    exact mem_image_of_mem (F j) (subset_convexHull ℝ _ (mem_range_self k))
end PoincareMT.Topology.Surface
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem zN0
    {ι : Type*} [Finite ι] {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {b w η : Real} (hw : 0 < w) (hη : 0 < η)
    (a s : ι → Real) (ha : ∀ i, a i < b) (hs : ∀ i, s i < 0)
    (N : ι → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN : ∀ i, EqOn (N i) Q {y | b - η ≤ inner Real v y})
    (E : ι → Set E3)
    (hE : ∀ i, N i '' E i =
      agE hv (a i) (s i) (hs i).ne A '' ah3 v ∪
        aYk (A '' sphere (0 : Hemisphere.Plane v) 1) (a i) b)
    (B : ι → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : ∀ i, B i '' sphere (0 : E3) 1 = E i ∪
      Q.symm '' (agE hv b w hw.ne' A '' ah3 v)) :
    ∃ (g : E2 → E3) (r : Real),
      Qo Real ∞ g ∧ Injective g ∧ (∀ x, Injective (fderiv Real g x)) ∧
      1 < r ∧
      g '' closedBall (0 : E2) 1 =
        Q.symm '' (agE hv b w hw.ne' A '' ah3 v) ∧
      g '' ball (0 : E2) 1 =
        (Q.symm '' (agE hv b w hw.ne' A '' ah3 v)) \
          {y | inner Real v y = b} ∧
      (∀ i, g '' closedBall (0 : E2) r ⊆ B i '' sphere (0 : E3) 1) := by
  classical
  obtain ⟨k, hk, hki, hkd, hkb, hkh, hkc, _, eAd⟩ :=
    qt5 hv b w hw.ne' A
  let J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro hz; simp [hz] at hv)).repr.symm
  let f : E2 → E3 := k ∘ J
  have hf : Qo Real ∞ f := hk.comp J.toContinuousLinearEquiv.contDiff
  have hfi : Injective f := hki.comp J.injective
  have hfd (x : E2) : Injective (fderiv Real f x) := by
    change Injective (fderiv Real (k ∘ J.toContinuousLinearEquiv) x)
    rw [fderiv_comp x
      (hk.differentiable (by simp) _) (J.toContinuousLinearEquiv.differentiable x),
      J.toContinuousLinearEquiv.fderiv]
    exact (hkd (J x)).comp J.injective
  have eY2 : f '' closedBall (0 : E2) 1 =
      agE hv b w hw.ne' A '' ah3 v := by
    rw [show f = k ∘ J from rfl, image_comp, J.image_closedBall, map_zero]
    exact eAd
  have hfb (x : E2) (hx : ‖x‖ = 1) : f x = b • v + (A (J x) : E3) :=
    hkb (J x) (by simpa only [J.norm_map] using hx)
  have bJQ (x : E2) (hx : x ∈ closedBall (0 : E2) 1) : b ≤ inner Real v (f x) := by
    have hm := eY2 ▸ mem_image_of_mem f hx
    obtain ⟨z, hz, heq⟩ := hm
    rw [← heq, bKP]
    exact le_add_of_nonneg_right (mul_nonneg hw.le
      (cUy hz))
  have bs3 (y : E3) : inner Real v (Q.symm y) = inner Real v y := by
    rw [← hQ (Q.symm y), Q.apply_symm_apply]
  let V : Set E2 := ball 0 (5 / 4) ∩
    {x | b - η < inner Real v (f x)} ∩ ⋂ i, {x | a i < inner Real v (f x)}
  have qw7 : Qp (fun x => inner Real v (f x)) :=
    continuous_const.inner hf.continuous
  have hV : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const qw7)).inter
      (isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const qw7))
  have hunit : closedBall (0 : E2) 1 ⊆ V := by
    intro x hx
    refine ⟨⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx)
      (by norm_num)), ?_⟩, mem_iInter.mpr (fun i => (ha i).trans_le (bJQ x hx))⟩
    exact (sub_lt_self b hη).trans_le (bJQ x hx)
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : E2) 1).exists_cthickening_subset_open hV hunit
  rw [cthickening_closedBall hδ.le (by norm_num : (0 : Real) ≤ 1)] at hδV
  let g : E2 → E3 := Q.symm ∘ f
  have hg : Qo Real ∞ g := Q.symm.contDiff.comp hf
  have hgi : Injective g := Q.symm.injective.comp hfi
  have f3W : g '' closedBall (0 : E2) 1 =
      Q.symm '' (agE hv b w hw.ne' A '' ah3 v) := by
    rw [show g = Q.symm ∘ f from rfl, image_comp, eY2]
  refine ⟨g, δ + 1, hg, hgi, ?_, by linarith, f3W, ?_, ?_⟩
  · intro x
    rw [show g = Q.symm ∘ f from rfl, fderiv_comp x
      (Q.symm.contDiff.differentiable (by simp) _) (hf.differentiable (by simp) x)]
    have hd := (Q.symm.mfderivToContinuousLinearEquiv (by simp) (f x)).injective
    change Injective (mfderiv (𝓡 3) (𝓡 3) Q.symm (f x)) at hd
    simp only [mfderiv_eq_fderiv, TangentSpace] at hd
    exact hd.comp (hfd x)
  · rw [← f3W]
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem g (ball_subset_closedBall hx), ?_⟩
      have hh := hkh (J x) (by simpa only [J.norm_map] using mem_ball_zero_iff.mp hx)
      intro heq
      change inner Real v (Q.symm (f x)) = b at heq
      rw [bs3] at heq
      change 0 < (inner Real v (f x) - b) / w at hh
      rw [heq, sub_self, zero_div] at hh
      exact lt_irrefl _ hh
    · rintro y ⟨⟨x, hx, rfl⟩, hh⟩
      refine ⟨x, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) ?_), rfl⟩
      intro hn
      apply hh
      change inner Real v (Q.symm (f x)) = b
      rw [bs3, hfb x hn]
      exact cF8 hv (b, A (J x))
  · intro i y hy
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hx1 : ‖x‖ ≤ 1
    · rw [hB i]
      exact Or.inr (f3W ▸ mem_image_of_mem g (mem_closedBall_zero_iff.mpr hx1))
    have hxV := hδV hx
    have hxpos : 0 < ‖x‖ := by linarith
    let q : Hemisphere.Plane v := ‖x‖⁻¹ • J x
    have hq : ‖q‖ = 1 := by
      simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), J.norm_map,
        inv_mul_cancel₀ hxpos.ne']
    have hqx : ‖x‖ • q = J x := by
      simp only [q, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    have hfc : f x = (b + w * ((1 - ‖x‖ ^ 2) / (2 * ‖x‖))) • v + (A q : E3) := by
      change k (J x) = _
      rw [← hqx]
      exact hkc q hq ‖x‖ (by linarith) (by linarith [mem_ball_zero_iff.mp hxV.1.1])
    have hfh : inner Real v (f x) = b + w * ((1 - ‖x‖ ^ 2) / (2 * ‖x‖)) := by
      rw [hfc]
      exact cF8 hv (_, A q)
    have igg : inner Real v (f x) ≤ b := by
      rw [hfh]
      have hnum : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hw.le
        (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)))
    have hm : f x ∈ N i '' E i := by
      rw [hE i]
      apply Or.inr
      rw [eAr]
      refine ⟨(inner Real v (f x), A q),
        ⟨⟨(mem_iInter.mp hxV.2 i).le, igg⟩,
          mem_image_of_mem A (mem_sphere_zero_iff_norm.mpr hq)⟩, ?_⟩
      rw [hfh, hfc]
    have hn : N i (g x) = f x := by
      change N i (Q.symm (f x)) = f x
      have hmem : Q.symm (f x) ∈ {y | b - η ≤ inner Real v y} := by
        change b - η ≤ inner Real v (Q.symm (f x))
        rw [bs3]
        exact hxV.1.2.le
      rw [hN i hmem, Q.apply_symm_apply]
    obtain ⟨z, hz, heq⟩ := hm
    rw [hB i]
    exact Or.inl ((N i).injective (heq.trans hn.symm) ▸ hz)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
