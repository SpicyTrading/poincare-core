/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.InnerProductSpace.Calculus
import PoincareCore.Part220
import PoincareCore.Part222
import PoincareCore.Part221
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => IsCompact
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => Continuous
local notation:max "Qq" => TangentBundle
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => SimplyConnectedSpace
local notation:max "Qt" => ContMDiff
local notation:max "Qu" => PartialDiffeomorph
local notation:max "Qv" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Filter MeasureTheory
open Poincare.apI Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.RiemannianMetric
theorem ssc
    {m : ℕ} (hm : 1 ≤ m) {M : ℕ → Type*}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) (M j)]
    [∀ j, IsManifold (𝓡 (m + 2)) ∞ (M j)] [∀ j, PreconnectedSpace (M j)]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ∀ j, RiemannianMetric (m + 2) (M j)) (D : ∀ j, aO (g j))
    (hcomplete : ∀ j, mC (g j))
    (hsec : ∀ j x (v w : TangentSpace (𝓡 (m + 2)) x),
      -1 ≤ (D j).oH x v w)
    (p : ∀ j, M j) (o : ∀ j, κ → M j) (s : κ → ℝ) (q : ∀ j, ι → M j)
    {b c δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 256)
    (hb : 0 < b) (hb2 : b ≤ 2) (hc : 1 - δ ^ 2 / 8 ≤ c)
    (hs : ∀ i, 0 < s i ∧ s i ≤ 1)
    (aLC : ∀ j i, letI := (g j).toMetricSpace
      ∀ x : M j, s i / 2 < dist (o j i) x → dist (o j i) x < 3 * s i →
        aNs (1 - δ ^ 2 / 8) (o j i) x)
    (hcover : ∀ j, (g j).ball (p j) 1 ⊆
      (⋃ i, {x : M j | ((g j).edist (o j i) x).toReal ∈
        Icc (113 * s i / 96) (19 * s i / 16)}) ∪
          ⋃ i, (g j).ball (q j i) (b / 12))
    (abo : Tendsto (fun j => ∫ x in (g j).ball (p j) 1,
      (D j).aF x ∂(g j).e6) atTop atTop) :
    letI (j : ℕ) := (g j).toMetricSpace
    let τ := 1 / (1 + δ ^ 2 / 8)
    let a := fun j i => aoR c b (q j i)
    let T := fun j => κ ⊕ {ir : ι × ℝ // 0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2}
    let center := fun j => Sum.elim (o j) (fun ir : {ir : ι × ℝ //
      0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => q j ir.val.1)
    let radius := fun j => Sum.elim s (fun ir : {ir : ι × ℝ //
      0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => ir.val.2)
    ∃ (f u : ∀ j, T j → M j → ℝ)
      (hf : ∀ j w, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ (f j w))
      (_hu : ∀ j w, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ (u j w)),
      (∀ j w, let r := radius j w
        let ε := δ ^ 4 * r / 1048576
        let s := τ * r / 1024
        let I := Ioo (9 * r / 16) (15 * r / 16)
      (∀ x, (f j w) x = (u j w) x / (2 * τ)) ∧
      IsProperMap (I.restrictPreimage (f j w)) ∧
      (∀ x : (M j), (f j w) x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) (f j w) x ≠ 0) ∧
      (∀ x : (M j), (f j w) x ∈ I →
        r < ((g j).edist (center j w) x).toReal ∧ ((g j).edist (center j w) x).toReal < 2 * r) ∧
      (∀ x : (M j), r < ((g j).edist (center j w) x).toReal → ((g j).edist (center j w) x).toReal < 2 * r →
        |(f j w) x - ((g j).edist (center j w) x).toReal / 2| ≤ ε / 2 ∧
        (1 / 4 : ℝ) ≤ (g j).cV x ((D j).gradient (f j w) x) ∧
        (g j).cV x ((D j).gradient (f j w) x) ≤ 1 ∧
        (∀ v : TangentSpace (𝓡 (m + 2)) x,
          (D j).k8 (f j w) x v v ≤ (5 / r) * (g j).inner x v v) ∧
        1 - δ ^ 2 ≤ (g j).cV x ((D j).gradient (u j w) x) ∧
        (g j).cV x ((D j).gradient (u j w) x) ≤ 1 ∧
        ∀ v : TangentSpace (𝓡 (m + 2)) x,
          (D j).k8 (u j w) x v v ≤ (5 / r) * (g j).inner x v v) ∧
      (f j w) ⁻¹' Icc (55 * r / 96) (9 * r / 10) ⊆ (g j).ball (center j w) (2 * r) ∧
      {x : (M j) | ((g j).edist (center j w) x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)} ⊆
        (f j w) ⁻¹' Icc (7 * r / 12) (3 * r / 5) ∧
      ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
        IsCompact ((f j w) ⁻¹' {t}) ∧
        ∃ h : (M j) → ℝ, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ h ∧
          let U := (u j w) ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
          (∀ x : (M j), (f j w) x = t → Metric.closedBall x (s / 16) ⊆ U) ∧
          ∀ x ∈ U,
            (1 / 2 : ℝ) ≤ (g j).cV x ((D j).gradient (u j w) x) ∧
            (g j).cV x ((D j).gradient (u j w) x) ≤ 1 ∧
            (1 / 2 : ℝ) ≤ (g j).cV x ((D j).gradient h x) ∧
            (g j).cV x ((D j).gradient h x) ≤ 1 ∧
            (g j).inner x ((D j).gradient (u j w) x) ((D j).gradient h x) ≤ -1 + 128 * δ ∧
            ∀ v : TangentSpace (𝓡 (m + 2)) x,
              (D j).k8 (u j w) x v v ≤ (3 / s) * (g j).inner x v v ∧
              (D j).k8 h x v v ≤ (3 / s) * (g j).inner x v v) ∧
      ∀ C : ℝ, 0 ≤ C →
        (∀ᶠ j in atTop, ∀ w : T j,
          let r := radius j w
          let U := (g j).ahS (hf j w)
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI (t : ℝ) := ahu (hf j w) U
            ((g j).atu (hf j w)) (m + 1) t
          letI (t : ℝ) := alx (hf j w) U
            ((g j).atu (hf j w)) (m + 1) t
          let DL := fun t => (RiemannianMetric.arI
            (hf j w) U ((g j).atu (hf j w)) t (g j)).abj
          ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
            (∫ z, max 0 ((DL t).aF z)
              ∂(g j).awL (hf j w) U ((g j).atu (hf j w)) t) ≤
            C * (r ^ (m - 1) + ∫ z,
              (D j).bVD (f j w) (fun _ => 1)
                (d2A m / t) (aai (f j w) U t z)
              ∂(g j).awL (hf j w) U ((g j).atu (hf j w)) t)) →
        ∃ i : ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ j, 0 < a (φ j) i) ∧
          Tendsto (fun j => ∫ x in (g (φ j)).ball (q (φ j) i) (4 * a (φ j) i),
            (D (φ j)).aF x ∂(g (φ j)).e6) atTop atTop := by
  classical
  let (j : ℕ) := (g j).toMetricSpace
  dsimp only
  let τ := 1 / (1 + δ ^ 2 / 8)
  let a := fun j i => aoR c b (q j i)
  let T := fun j => κ ⊕ {ir : ι × ℝ // 0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2}
  let center := fun j => Sum.elim (o j) (fun ir : {ir : ι × ℝ //
    0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => q j ir.val.1)
  let radius := fun j => Sum.elim s (fun ir : {ir : ι × ℝ //
    0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => ir.val.2)
  have hr (j : ℕ) (w : T j) : 0 < radius j w ∧ radius j w ≤ 1 := by
    cases w with
    | inl i => exact hs i
    | inr ir =>
      exact ⟨ir.property.1, ir.property.2.1.trans (by linarith)⟩
  have hasc (j : ℕ) (w : T j) :
      ∀ x : M j, radius j w / 2 < dist (center j w) x →
        dist (center j w) x < 3 * radius j w →
          aNs (1 - δ ^ 2 / 8) (center j w) x := by
    cases w with
    | inl i => exact aLC j i
    | inr ir =>
      exact st6
        hc ir.property.2.2 ir.property.2.1 (by linarith : 3 * (b / 6) ≤ b)
  have abC := fun (j : ℕ) (w : T j) =>
    (g j).st7
      (D j) (hcomplete j) (hsec j) (center j w) (hr j w).1 (hr j w).2
      hδ aqC (hasc j w)
  choose f u hf hu aro kZ hreg sW lP hball ads g6v using abC
  have hbound (j : ℕ) (w : T j) :=
    (g j).st8 hm
      (D j) (hcomplete j) (hsec j) (center j w) (hr j w).1 (hr j w).2
      (hf j w) (kZ j w) (hreg j w)
      (fun x hx => ⟨(lP j w x (sW j w x hx).1 (sW j w x hx).2).2.1,
        (lP j w x (sW j w x hx).1 (sW j w x hx).2).2.2.1⟩)
      (fun x hx => (lP j w x (sW j w x hx).1 (sW j w x hx).2).2.2.2.1)
      (hball j w) (ads j w)
  refine ⟨f, u, hf, hu, ?_, ?_⟩
  · intro j w
    exact ⟨aro j w, kZ j w, hreg j w, sW j w, lP j w,
      hball j w, ads j w, g6v j w⟩
  · intro C hC oW
    apply PoincareMT.stU
      g D p o s (fun i => g6F m C * s i ^ m)
      q a (fun _ => b / 6) (fun _ => b / 12) (fun _ => g6F m C)
      (by omega) hm hcomplete hsec hb
      (fun j i => djB c b (q j i))
      (fun j i => kGD hb.le (q j i))
      (fun _ => by positivity) (fun _ => by linarith)
      (fun _ => (st9 m hC).le) ?_ abo
    filter_upwards [oW] with j hj
    refine ⟨hcover j, ?_, ?_⟩
    · intro i
      exact hbound j (.inl i) C hC (hj (.inl i))
    · intro i r hrpos hinner o9
      let w : T j := .inr ⟨(i, r), hrpos, o9, hinner⟩
      exact hbound j w C hC (hj w)
end PoincareMT.RiemannianMetric
end
end
section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology BigOperators
universe u
theorem PoincareMT.RiemannianMetric.swm
    {m k : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 1) + k))) M] [IsManifold (𝓡 ((m + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((m + 1) + k) M) (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 ((m + 1) + k)) x,
      -1 ≤ D.oH x v w)
    (p : M) (f h : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (h i))
    {b4p C q : ℝ} (e8W : 0 ≤ b4p) (hC : 0 ≤ C) (hq : 0 < q)
    (hpair : ∀ i x, x ∈ U →
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1 ∧
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * b4p)
    (agQ : ∀ i x, x ∈ U → ∀ v : TangentSpace (𝓡 ((m + 1) + k)) x,
      D.k8 (f i) x v v ≤ C * g.inner x v v ∧
      D.k8 (h i) x v v ≤ C * g.inner x v v)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    {r Δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hΔ : 0 < Δ) (cqQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1)))
    (hball : ∀ x, g.edist p x ≤ ENNReal.ofReal (4 * r) → x ∈ U) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε ^ (2 : ℕ) / 2048
    (4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + σ ^ (2 : ℕ) / 8 ≤ ε / 2) →
    (∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ ε) →
    (∀ y : M, r / 2 < (g.edist p y).toReal →
      (g.edist p y).toReal < 3 * r → ∀ a : ℝ, 0 < a →
        ∃ z : M, (g.edist y z).toReal < a ∧
          (1 - σ ^ (2 : ℕ) / 8) * (g.edist y z).toReal <
            (g.edist p z).toReal - (g.edist p y).toReal) →
    let τ := 1 / (1 + σ ^ (2 : ℕ) / 8)
    let ε₀ := σ ^ (4 : ℕ) * r / 1048576
    let s := τ * r / 1024
    let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
    let a := Δ / 4
    let β := a / ((k : ℝ) + 1)
    ∃ u F : M → ℝ, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ u ∧
      ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x, F x = (1 - a) * u x + β * ∑ i, h i x) ∧
      IsProperMap (I.restrictPreimage u) ∧
      (∀ x : M, u x ∈ I → mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      (∀ x : M, u x ∈ I →
        r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r) ∧
      (∀ x : M, r < (g.edist p x).toReal → (g.edist p x).toReal < 2 * r →
        |u x - τ * (g.edist p x).toReal| ≤ τ * ε₀ ∧
        1 - σ ^ (2 : ℕ) ≤ g.cV x (D.gradient u x) ∧
        g.cV x (D.gradient u x) ≤ 1 ∧
        (∀ v : TangentSpace (𝓡 ((m + 1) + k)) x,
          D.k8 u x v v ≤ (5 / r) * g.inner x v v) ∧
        ((∀ i, |f i x - f i p| ≤ q) → ∀ i,
          |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε / 2 ∧
          |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε / 2)) ∧
      ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
        IsCompact (u ⁻¹' Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)) ∧
        ∃ v : M → ℝ, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ v ∧
          let V := u ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
          let S := {x : M | x ∈ V ∧ ∀ i, |f i x - f i p| < q}
          let H := max C (3 / s)
          let G := fun x => (1 - a) * v x + β * ∑ i, h i x
          let f' : Fin (k + 1) → M → ℝ := Fin.cons F f
          let h' : Fin (k + 1) → M → ℝ := Fin.cons G h
          ∃ (hS : IsOpen S)
            (je3 : ∀ x ∈ S, Function.Surjective
              (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) (fun y i => f i y) x)),
          (∀ x : M, u x = 2 * τ * t → (∀ i, f i x = f i p) →
            ∀ y, g.edist x y ≤ ENNReal.ofReal (min (s / 16) (q / 2)) → y ∈ S) ∧
          (∀ x : M, u x = 2 * τ * t → ∀ y, g.edist x y ≤ ENNReal.ofReal (s / 16) → y ∈ V) ∧
          (∀ x ∈ V,
            r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r ∧
            (1 / 2 : ℝ) ≤ g.cV x (D.gradient u x) ∧
            g.cV x (D.gradient u x) ≤ 1 ∧
            (1 / 2 : ℝ) ≤ g.cV x (D.gradient v x) ∧
            g.cV x (D.gradient v x) ≤ 1 ∧
            g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + ε ^ (2 : ℕ) / 8 ∧
            ∀ w : TangentSpace (𝓡 ((m + 1) + k)) x,
              D.k8 u x w w ≤ (3 / s) * g.inner x w w ∧
              D.k8 v x w w ≤ (3 / s) * g.inner x w w) ∧
          (∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f' i)) ∧
          (∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (h' i)) ∧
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
            ∀ w : TangentSpace (𝓡 ((m + 1) + k)) x, ∀ i,
              D.k8 (f' i) x w w ≤ H * g.inner x w w ∧
              D.k8 (h' i) x w w ≤ H * g.inner x w w) ∧
          (∀ x ∈ S, Function.Surjective
            (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun y i => f' i y) x)) ∧
          let b := (1 - a) * (2 * τ * t) + β * ∑ i, h i p
          let J := Ioo (b - s / 16) (b + s / 16)
          let W : TopologicalSpace.Opens M := ⟨S, hS⟩
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
            (m + 1) + k) := ⟨by simp⟩
          letI := Poincare.Geometry.Manifold.aEk.ajb
            (m := m + 1) (contMDiff_pi_space.mpr hf) W je3 (fun i => f i p)
          let incl := Poincare.Geometry.Manifold.aEk.abe
            (fun y i => f i y) W (fun i => f i p)
          ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (F ∘ incl) ∧
          IsProperMap (J.restrictPreimage (F ∘ incl)) ∧
          (∀ x, mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (F ∘ incl) x ≠ 0) ∧
          ∀ x, F (incl x) ∈ J →
            2 * τ * t - s / 6 < u (incl x) ∧
              u (incl x) < 2 * τ * t + s / 6 := by
  classical
  dsimp only
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε ^ 2 / 2048
  intro aed cF5 aLC
  let := g.toMetricSpace
  let τ := 1 / (1 + σ ^ 2 / 8)
  let ε₀ := σ ^ 4 * r / 1048576
  let s := τ * r / 1024
  let a := Δ / 4
  let β := a / ((k : ℝ) + 1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨ha, swn, hs, aby⟩ :=
    Poincare.apI.swo
      hΔ cqQ hC hq.le hr aed
  obtain ⟨u, hu, kZ, hreg, sW, lP, ao2⟩ :=
    g.swp
      D hc hsec p f h hU hf hh e8W hC hq hpair agQ aJw
      hr hr1 hΔ cqQ hball aed cF5 aLC
  let F := fun x => (1 - a) * u x + β * ∑ i, h i x
  have hF : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ F :=
    (contMDiff_const.mul hu).add (contMDiff_const.mul (ContMDiff.sum (fun i _ => hh i)))
  refine ⟨u, F, hu, hF, fun _ => rfl, kZ, hreg, sW, lP, ?_⟩
  intro t ht
  obtain ⟨hcompact, v, hv, nN6, d2M, kHi, je4,
    nN7, nN8, eHn, d2t⟩ := ao2 t ht
  let V := u ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
  let S := {x : M | x ∈ V ∧ ∀ i, |f i x - f i p| < q}
  have aa9 (x : M)
      (hx : u x ∈ Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)) :
      (g.edist p x).toReal < 2 * r := by
    exact (sW x (Poincare.apI.nN9 hr hτ ht hx)).2
  have aqI (i : Fin k) (x : M) (hx : g.edist p x ≤ ENNReal.ofReal (2 * r)) :
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1 ∧
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * b4p :=
    hpair i x (hball x (hx.trans (ENNReal.ofReal_le_ofReal (by linarith))))
  have hjoin :
      (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (F y) (fun i => f i y)) =
        (fun y i => (Fin.cons (α := fun _ : Fin (k + 1) => M → ℝ) F f i) y) := by
    funext y i
    exact Fin.cases rfl (fun _ => rfl) i
  obtain ⟨hS, je3, bZF⟩ :=
    D.swq hc f h u hf hh hu p
      hr hs hq ha swn e8W aby hcompact aa9 aqI
      (fun x hx bRQ => by
        change Function.Surjective (mfderiv (𝓡 ((m + 1) + k))
          𝓘(ℝ, Fin (k + 1) → ℝ)
          (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (F y) (fun i => f i y)) x)
        rw [hjoin]
        exact d2t x ⟨hx, bRQ⟩)
  have hmem (x y : M) {R : ℝ} (hR : 0 ≤ R)
      (hxy : g.edist x y ≤ ENNReal.ofReal R) : y ∈ Metric.closedBall x R := by
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    change (g.edist x y).toReal ≤ R
    calc
      _ ≤ (ENNReal.ofReal R).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hxy
      _ = R := ENNReal.toReal_ofReal hR
  refine ⟨hcompact, v, hv, hS, je3, ?_, ?_,
    je4, nN7, nN8, eHn, d2t, ?_⟩
  · intro x hx hxf y hxy
    exact d2M x hx hxf (hmem x y (le_min (by positivity) (by positivity)) hxy)
  · intro x hx y hxy
    exact kHi x hx (hmem x y (by positivity) hxy)
  · exact bZF
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
def b5y (H : Plane → ℝ) (z : Cover) : ℝ :=
  fderiv ℝ (H ∘ afM) z (1, 0) * aVH D H z (0, 1) -
    fderiv ℝ (H ∘ afM) z (0, 1) * aVH D H z (1, 0)
def bSC (H : Plane → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, H (afM (r, t)) * aVH D H (r, t) (0, 1)
private theorem oxe {U : Cover → ℝ} {beta : Cover → Cover →L[ℝ] ℝ}
    {z : Cover} (hU : DifferentiableAt ℝ U z) (aam : DifferentiableAt ℝ beta z)
    (a b : Cover) :
    fderiv ℝ (fun y => U y * beta y b) z a =
      fderiv ℝ U z a * beta z b + U z * fderiv ℝ beta z a b := by
  change fderiv ℝ (U * fun y => beta y b) z a = _
  rw [fderiv_mul hU (aam.clm_apply (differentiableAt_const b)),
    fderiv_clm_apply aam (differentiableAt_const b)]
  have hconst : fderiv ℝ (fun _ : Cover => b) z = 0 := (hasFDerivAt_const b z).fderiv
  rw [hconst]
  simp only [ContinuousLinearMap.comp_zero, zero_add,
    add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply]
  ring
theorem eq9 {H : Plane → ℝ}
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP) :
    Qo ℝ ∞ (H ∘ afM) ajY :=
  (contMDiffOn_iff_contDiffOn.mp hHs).comp bfx.contDiffOn
    (fun _ hz => bWw hz)
theorem k77 {H : Plane → ℝ}
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    {r s : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) (hs : s ∈ Ioo (1 : ℝ) 2) (hrs : r ≤ s) :
    (∫ z in Icc (r, (0 : ℝ)) (s, 1), b5y D H z) =
      bSC D H s - bSC D H r := by
  let U := H ∘ afM
  let beta := aVH D H
  let A : Cover → ℝ := fun z => U z * beta z (0, 1)
  let B : Cover → ℝ := fun z => -(U z * beta z (1, 0))
  have hUs : Qo ℝ ∞ U ajY := eq9 hHs
  obtain ⟨hbs, fKm⟩ := h7h D hHs ab7
  have hAs : Qo ℝ ∞ A ajY := hUs.mul (hbs.clm_apply contDiffOn_const)
  have hBs : Qo ℝ ∞ B ajY :=
    (hUs.mul (hbs.clm_apply contDiffOn_const)).neg
  have sW : Icc (r, (0 : ℝ)) (s, 1) ⊆ ajY := by
    intro z hz
    exact ⟨hr.1.trans_le hz.1.1, hz.2.1.trans_lt hs.2⟩
  have hinterior : Ioo r s ×ˢ Ioo (0 : ℝ) 1 ⊆ ajY := by
    intro z hz
    exact ⟨hr.1.trans hz.1.1, hz.1.2.trans hs.2⟩
  have hdiv (z : Cover) (hz : z ∈ ajY) :
      fderiv ℝ A z (1, 0) + fderiv ℝ B z (0, 1) = b5y D H z := by
    have hUd := (hUs.contDiffAt (bO2.mem_nhds hz)).differentiableAt
      (by simp)
    have hbd := (hbs.contDiffAt (bO2.mem_nhds hz)).differentiableAt
      (by simp)
    have hneg : fderiv ℝ (fun y => -(U y * beta y (1, 0))) z =
        -fderiv ℝ (fun y => U y * beta y (1, 0)) z := fderiv_neg
    change fderiv ℝ A z (1, 0) + fderiv ℝ (fun y => -(U y * beta y (1, 0))) z (0, 1) = _
    rw [hneg]
    change fderiv ℝ (fun y => U y * beta y (0, 1)) z (1, 0) -
      fderiv ℝ (fun y => U y * beta y (1, 0)) z (0, 1) = _
    rw [oxe hUd hbd, oxe hUd hbd,
      fKm z hz (1, 0) (0, 1)]
    dsimp only [b5y, U, beta]
    ring
  have hint : IntegrableOn
      (fun z => fderiv ℝ A z (1, 0) + fderiv ℝ B z (0, 1)) (Icc (r, (0 : ℝ)) (s, 1)) :=
    ((((hAs.continuousOn_fderiv_of_isOpen bO2 (by simp)).clm_apply
      continuousOn_const).add
      ((hBs.continuousOn_fderiv_of_isOpen bO2 (by simp)).clm_apply
        continuousOn_const)).mono sW).integrableOn_compact isCompact_Icc
  have alh := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    A B (fderiv ℝ A) (fderiv ℝ B) (r, (0 : ℝ)) (s, 1) ⟨hrs, zero_le_one⟩
    (hAs.continuousOn.mono sW) (hBs.continuousOn.mono sW)
    (fun z hz => ((hAs.contDiffAt
      (bO2.mem_nhds (hinterior hz))).differentiableAt (by simp)).hasFDerivAt)
    (fun z hz => ((hBs.contDiffAt
      (bO2.mem_nhds (hinterior hz))).differentiableAt (by simp)).hasFDerivAt)
    hint
  have kH : (fun t : ℝ => B (t, 1)) = fun t => B (t, 0) := by
    funext t
    have hp := d6s (t, 0)
    have hb := oxf D H (t, 0)
    norm_num only [Prod.mk_add_mk, add_zero, zero_add] at hp hb
    change -(H (afM (t, 1)) * aVH D H (t, 1) (1, 0)) =
      -(H (afM (t, 0)) * aVH D H (t, 0) (1, 0))
    rw [hp, hb]
  simp only [kH, sub_self, zero_add] at alh
  calc
    _ = ∫ z in Icc (r, (0 : ℝ)) (s, 1), fderiv ℝ A z (1, 0) + fderiv ℝ B z (0, 1) := by
      apply setIntegral_congr_fun measurableSet_Icc
      exact fun z hz => (hdiv z (sW hz)).symm
    _ = _ := alh
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ulq :
    ∃ φ : Plane → ℝ, Qt (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ x, 0 < φ x) ∧ ∀ x, 0 ≤ a2T x → 0 < D.laplacian φ x := by
  let f : Plane → ℝ := fun x => x 0
  have hf : Qt (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_iff_contDiff.mpr
      (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff
  let E : Plane → ℝ := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  have hEc : Qp E := D.bsj hf hf
  have hEp (x : Plane) : 0 < E x := by
    have h := q6.jh0 g D x
    rw [← q6.g9d g D x (q6.dkl g D x)] at h
    exact h
  let K := {x : Plane | 0 ≤ a2T x}
  have hK : Ql K := dAq
  have hKne : K.Nonempty := guk.nonempty
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hEc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKne (D.bir hf).continuousOn
  let alpha := (|D.laplacian f b| + 1) / E a
  have aal : 0 < alpha := div_pos (by positivity) (hEp a)
  have ulg : alpha * E a = |D.laplacian f b| + 1 := div_mul_cancel₀ _ (hEp a).ne'
  let F : ℝ → ℝ := fun r => Real.exp (-alpha * r)
  have hF : ContDiff ℝ ∞ F := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hdF (r : ℝ) : deriv F r = -alpha * Real.exp (-alpha * r) := by
    have h := (Real.hasDerivAt_exp (-alpha * r)).comp r
      ((hasDerivAt_id r).const_mul (-alpha))
    simpa only [F, Function.comp_def, mul_one, one_mul, mul_comm] using h.deriv
  have k8s (r : ℝ) : deriv (deriv F) r = alpha ^ 2 * Real.exp (-alpha * r) := by
    rw [show deriv F = fun s => -alpha * F s from funext hdF]
    rw [deriv_const_mul _ (hF.differentiable (by simp) r), hdF]
    ring
  refine ⟨F ∘ f, contMDiff_iff_contDiff.mpr
    (hF.comp (contMDiff_iff_contDiff.mp hf)), fun _ => Real.exp_pos _, ?_⟩
  intro x hx
  have hmin' : E a ≤ E x := hmin hx
  have cq8 : D.laplacian f x ≤ D.laplacian f b := hmax hx
  have mo : 0 < alpha * E x - D.laplacian f x := by
    have hmul := mul_le_mul_of_nonneg_left hmin' aal.le
    linarith [le_abs_self (D.laplacian f b)]
  rw [D.c7B hf hF, hdF, k8s]
  change 0 < -alpha * Real.exp (-alpha * f x) * D.laplacian f x +
    (alpha ^ 2 * Real.exp (-alpha * f x)) * E x
  have h := mul_pos (Real.exp_pos (-alpha * f x)) (mul_pos aal mo)
  nlinarith
theorem ov5 {H : Plane → ℝ} (hHc : Qp H)
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, 0 ≤ D.laplacian H x) {C : ℝ}
    (fq : ∀ x, a2T x = 0 → H x ≤ C) :
    ∀ x, 0 ≤ a2T x → H x ≤ C := by
  obtain ⟨φ, hφ, hφpos, g95⟩ := ulq D
  let K := {x : Plane | 0 ≤ a2T x}
  have hK : Ql K := dAq
  have hKne : K.Nonempty := guk.nonempty
  obtain ⟨p, hp, ulr⟩ := hK.exists_isMaxOn hKne hφ.continuous.continuousOn
  intro x hx
  by_contra aKA
  have hCx : C < H x := lt_of_not_ge aKA
  let epsilon := (H x - C) / (2 * φ p)
  have hepsilon : 0 < epsilon := div_pos (sub_pos.mpr hCx) (mul_pos (by norm_num) (hφpos p))
  have ae0Z : epsilon * φ p = (H x - C) / 2 := by
    dsimp [epsilon]
    field_simp [(hφpos p).ne']
  let P : Plane → ℝ := fun y => H y + epsilon * φ y
  have hPc : Qp P := hHc.add (continuous_const.mul hφ.continuous)
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hKne hPc.continuousOn
  have aB5 : y ∈ interior K := by
    by_contra aB5
    have hyA : y ∉ aaP := by
      simpa only [K, k8c] using aB5
    have hyzero : a2T y = 0 := by
      have csQ : ¬ 0 < a2T y :=
        fun h => hyA ((csL y).mp h)
      exact le_antisymm (le_of_not_gt csQ) hy
    have bpX := fq y hyzero
    have nXs := mul_le_mul_of_nonneg_left (ulr hy) hepsilon.le
    have hPx : P x ≤ P y := hmax hx
    have eMW := mul_pos hepsilon (hφpos x)
    dsimp only [P] at hPx
    linarith
  have hyA : y ∈ aaP := by
    simpa only [K, k8c] using aB5
  obtain ⟨U, hUs, -, -, hUH⟩ := dMM a5t hHs hyA
  have hlocal : IsLocalMax (fun z => U z + epsilon * φ z) y := by
    filter_upwards [isOpen_interior.mem_nhds aB5, hUH] with z hz hzU
    rw [hzU, hUH.self_of_nhds]
    exact hmax (interior_subset hz)
  have atw := D.laplacian_nonpos_of_isLocalMax
    (hUs.add (contMDiff_const.mul hφ)) hlocal
  change D.laplacian (fun z => U z + epsilon * φ z) y ≤ 0 at atw
  have cYs : Qt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z => epsilon * φ z) :=
    contMDiff_const.mul hφ
  rw [D.laplacian_add hUs cYs, D.beZ,
    D.aUf hUH] at atw
  have mo := mul_pos hepsilon (g95 y hy)
  linarith [ab7 y hyA]
end PoincareMT.agK
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem p5v
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) (v w : Qg (𝓡 n) x) :
    g.c7 (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x) v w =
      g.inner x v w := by
  have hd : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x) =
      ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  change g.inner ((extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x) v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x) w) = _
  erw [hd, (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)]
  rfl
end PoincareMT.RiemannianMetric
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
theorem yEp
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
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
    (f : G.f9.carrier → L.f9.carrier) (hf : Continuous f)
    (hconv : letI := (L.m4.w9 0).toMetricSpace
      ∀ Q : Set G.f9.carrier, IsCompact Q →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop Q)
    (t : ℝ) (hGt : t ∈ Ioo a b) (hLt : t ∈ Ioo c d)
    (gLa : ∀ k, (F (G.subsequence k)).w9 t = (H (L.subsequence k)).w9 t)
    (x : G.f9.carrier) (v w : TangentSpace (𝓡 n) x) :
    (L.m4.w9 t).inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x w) = (G.m4.w9 t).inner x v w := by
  let fc := fun y ↦ extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm y))
  have hx : extChartAt (𝓡 n) x x ∈ G.dF5 L f x (f x) := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    change f ((extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)) ∈
      (extChartAt (𝓡 n) (f x)).source
    rw [(extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source (f x)
  have hcoeff := yEd C F H G L aBC aET azO
    aHw hsource d7 hσ f hf hconv x (f x) t hGt hLt gLa _ hx v w
  have hfc : fc (extChartAt (𝓡 n) x x) = extChartAt (𝓡 n) (f x) (f x) := by
    dsimp only [fc]
    rw [(extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)]
  have hfd : mfderiv (𝓡 n) (𝓡 n) f x = fderiv ℝ fc (extChartAt (𝓡 n) x x) := by
    have hs := (mdp C F H G L aBC aET azO aHw
      hsource d7 hσ f hf hconv x).mdifferentiableAt (by simp)
    simp only [mfderiv, hs, if_true, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  change (L.m4.w9 t).c7 (extChartAt (𝓡 n) (f x)).symm
      (fc (extChartAt (𝓡 n) x x)) (fderiv ℝ fc (extChartAt (𝓡 n) x x) v)
      (fderiv ℝ fc (extChartAt (𝓡 n) x x) w) =
    (G.m4.w9 t).c7 (extChartAt (𝓡 n) x).symm
      (extChartAt (𝓡 n) x x) v w at hcoeff
  rw [hfc, RiemannianMetric.p5v,
    RiemannianMetric.p5v] at hcoeff
  rw [hfd]
  exact hcoeff
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
open RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qh M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M] {K : oz n M}
theorem yBE (S : afq K)
    (P : agf K) : 1 ≤ n := by
  have hp := P.cTU S.reference (S.base 0) (S.scale 0) (S.iO 0)
  have hb := S.f0y 0
  have hn : (0 : ℝ) < n := by linarith
  have : 0 < n := by exact_mod_cast hn
  omega
theorem p4v (S : afq K)
    (P : agf K) (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (p : M) {r : ℝ} (hr : 0 < r) :
    m7 ((S.rescaling k).flow.metric (-τ))
        (((S.rescaling k).flow.metric (-τ)).ball p r) ≤
      ENNReal.ofReal (axf n * r ^ n) := by
  let g := (S.rescaling k).flow.metric (-τ)
  let D := (S.rescaling k).flow.connection (-τ)
  have hc : mC g := (S.rescaling k).complete (-τ) (neg_neg_of_pos hτ)
  have m5 (x : M) (v : Qg (𝓡 n) x) : 0 ≤ D.e4 x v v :=
    (D.aH9 D.bRZ x
      ((S.rescaling k).au2 (-τ) (neg_neg_of_pos hτ) x) v).1
  have h := g.gqz D
    (S.yBE P) hc m5 p hr
  have hreal := (div_le_iff₀ (pow_pos hr n)).mp h
  rw [auP,
    ← ENNReal.ofReal_toReal (g.b44 hc p r)]
  exact ENNReal.ofReal_le_ofReal hreal
end PoincareMT.afq
end
section
noncomputable section
open Set Metric Function TopologicalSpace
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Riemannian.akh
variable {M : Type*} [Qb M] [T2Space M] [T3Space M]
  [Qm M] [NoncompactSpace M] [Qh M] [Qk M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem yGV
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ N : d9 g, N.epsilon ≤ ε₀ →
        2 ≤ a7u p N.center →
        p ∉ N.cO ''
          (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) →
        s₀ ≤ N.scale := by
  letI := g.toMetricSpace
  let f := a7u p
  obtain ⟨d, hd, nW⟩ :=
    g.p6z D hc hsec p
  obtain ⟨l, hl, hsmooth⟩ := g.yH2 D hc hsec p
  let W := (4 * Real.pi + 6) / l
  have hW : 0 < W := by dsimp [W]; positivity
  have hWl : l * W = 4 * Real.pi + 6 := by dsimp [W]; field_simp
  obtain ⟨ε₁, hε₁, _, aeF⟩ := hsmooth W hW.le
  let K := 4 * Real.pi * (1 + 8 / l)
  have hK : 0 < K := by dsimp [K]; positivity
  let s₀ := min (1 / (2 * (2 * Real.pi + 2 * W))) (d / K)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (div_pos hd hK)
  refine ⟨min ε₁ (1 / (W + 1)), lt_min hε₁ (by positivity), s₀, hs₀, ?_⟩
  intro N hN fC7 aKQ
  have dlq := N.iO
  by_contra! cQ
  have bXb := cQ.trans_le (min_le_left _ _)
  have yIz := cQ.trans_le (min_le_right _ _)
  have jg : (2 * Real.pi + 2 * W) * N.scale ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * (2 * Real.pi + 2 * W))).mp bXb
    nlinarith
  have fO4 : K * N.scale < d := by
    have hh := (lt_div_iff₀ hK).mp yIz
    nlinarith
  have c3w : W < N.epsilon⁻¹ := by
    have hh := hN.trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by positivity : 0 < W + 1)).mp hh
    rw [← one_div]
    apply (lt_div_iff₀ N.epsilon_pos).mpr
    nlinarith [N.epsilon_pos]
  obtain ⟨u, V, Q, hu, yJ, hcpos, hcb, hreg, sW, hV, hAV, hVU,
      hQ, hmaps, edR, hinj, bsX, abC⟩ :=
    aeF N (hN.trans (min_le_left _ _)) fC7 jg aKQ
  let U : Opens M := ⟨{x | 1 / 2 < f x ∧ f x < f N.center + 1 + 1 / 2},
    (isOpen_lt continuous_const (d3c p).continuous).inter
      (isOpen_lt (d3c p).continuous continuous_const)⟩
  have hdom {t : ℝ} (ht : t ∈ Icc (-W) W) :
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨(neg_lt_neg c3w).trans_le ht.1, ht.2.trans_lt c3w⟩
  have jU (q : _root_.PoincareMT.aZ) {t : ℝ} (ht : t ∈ Icc (-W) W) :
      (q, t) ∈ N.acG := ⟨mem_univ _, hdom ht⟩
  have hlocal (q : _root_.PoincareMT.aZ) {t : ℝ} (ht : t ∈ Icc (-W) W) :=
    abC (N.cO (q, t))
      (N.acj (jU q ht)) (by
        rw [N.aib (jU q ht)]
        exact abs_le.mpr ht)
  have z8 (q : _root_.PoincareMT.aZ) {t : ℝ} (ht : t ∈ Icc (-W) W) :
      (l / 2) * N.scale ≤ |mvfderiv (𝓡 3) u (N.cO (q, t))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, t) (0, 1))| := by
    have hh := (hlocal q ht).2.2
    rw [N.aib (jU q ht), map_smul, smul_eq_mul,
      abs_mul, abs_of_pos (inv_pos.mpr N.iO)] at hh
    have hmul := mul_le_mul_of_nonneg_right hh N.iO.le
    simpa only [mul_assoc, inv_mul_cancel₀ N.iO.ne', mul_one,
      mul_left_comm N.scale⁻¹] using hmul
  have hderiv (q : _root_.PoincareMT.aZ) (t : ℝ) (ht : t ∈ Icc (-W) W) :
      (l / 2) * N.scale ≤ |deriv (fun s : ℝ => u (N.cO (q, s))) t| := by
    rw [(N.p6E hu q (hdom ht)).deriv]
    exact z8 q ht
  have hU : N.region (-W) W ⊆ U := by
    intro x hx
    exact (abC x hx.1 (abs_le.mpr ⟨hx.2.1.le, hx.2.2.le⟩)).1
  have hcenter (q : _root_.PoincareMT.aZ) :
      |u (N.cO (q, 0)) - u N.center| < ((l / 2) * N.scale) * W := by
    let x := N.cO (q, 0)
    have hxU : x ∈ U := (hlocal q (show (0 : ℝ) ∈ Icc (-W) W by constructor <;> linarith)).1
    have hxC : x ∈ aDP p (f N.center + 2) := by
      apply (ceu (by linarith : 0 ≤ f N.center + 2)).mp
      linarith [hxU.2]
    have hpC : N.center ∈ aDP p (f N.center + 2) := by
      apply (ceu (by linarith : 0 ≤ f N.center + 2)).mp
      linarith
    have hex := (yJ x hxC (by linarith [hxU.1])).trans (min_le_left _ _)
    have hep := (yJ N.center hpC (by linarith)).trans (min_le_left _ _)
    have hxc : x ∈ N.lK := by
      rw [← N.bkT]
      exact mem_range_self q
    have hdist : dist x N.center ≤ (2 * Real.pi) * N.scale := by
      have hh := ENNReal.toReal_mono (by simp)
        (N.bR1 hxc N.aay)
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * Real.pi) * N.scale)] at hh
      exact hh
    have meg : |f x - f N.center| ≤ dist x N.center := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (d3c p).dist_le_mul x N.center
    have aE5 : |f x - f N.center| ≤ (2 * Real.pi) * N.scale := meg.trans hdist
    have hb : |u x - u N.center| ≤ (2 * Real.pi + 2) * N.scale := by
      apply abs_le.mpr
      constructor <;> nlinarith [(abs_le.mp hex).1, (abs_le.mp hex).2,
        (abs_le.mp hep).1, (abs_le.mp hep).2, (abs_le.mp aE5).1, (abs_le.mp aE5).2]
    have hw : ((l / 2) * N.scale) * W = (2 * Real.pi + 3) * N.scale := by
      nlinarith [congrArg (fun z : ℝ => z * N.scale) hWl]
    exact hb.trans_lt (by rw [hw]; nlinarith [N.iO])
  letI := ahu hu U hreg 2 (u N.center)
  letI := alx hu U hreg 2 (u N.center)
  obtain ⟨h, F, hh, ju, hinc, hF, _, xO⟩ :=
    N.yIo hu U hreg hW c3w
      (mul_pos (by positivity) N.iO) hU hderiv hcenter
  let P := aai u U (u N.center) ∘ F
  have aQg : P = fun q => N.cO (q, h q) := funext hinc
  have hP : ContMDiff (𝓡 2) (𝓡 3) ∞ P :=
    (aTb hu U hreg 2 (u N.center)).comp hF
  have oW (q : _root_.PoincareMT.aZ) : u (P q) = u N.center := (F q).2
  have yIA (q : _root_.PoincareMT.aZ) : u (N.cO (q, h q)) = u N.center := by
    rw [← hinc q]
    exact oW q
  have u7 (q : _root_.PoincareMT.aZ) (v : TangentSpace (𝓡 2) q) :
      g.cV (P q) (mfderiv (𝓡 2) (𝓡 3) P q v) ≤
        (2 * N.scale * (1 + 8 / l)) * (ady 2).cV q v := by
    rw [aQg]
    have c8J := N.yIn D hu hh
      (fun q => hdom ⟨(ju q).1.le, (ju q).2.le⟩)
      (by positivity : 0 < l / 2) (by norm_num : (0 : ℝ) ≤ 2) yIA
      (fun q => (hlocal q ⟨(ju q).1.le, (ju q).2.le⟩).2.1)
      (fun q => z8 q ⟨(ju q).1.le, (ju q).2.le⟩) q v
    have heq : 2 * (2 : ℝ) / (l / 2) = 8 / l := by ring
    simpa only [heq] using c8J
  let A := {x | x ∈ U ∧ u x = u N.center}
  let B := {x | x ∈ U ∧ u x = 1}
  have hA : IsCompact A := by
    have heq : A = {x | x ∈ U ∧ u x ∈ Icc 1 (u N.center)} ∩ u ⁻¹' {u N.center} := by
      ext x
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc]
      constructor
      · rintro ⟨hx, heq⟩
        exact ⟨⟨hx, heq ▸ hcpos.le, heq.le⟩, heq⟩
      · exact fun hx => ⟨hx.1.1, hx.2⟩
    rw [heq]
    exact sW.inter_right (isClosed_singleton.preimage hu.continuous)
  let q₀ := (N.dD N.center).1
  have hx : P q₀ ∈ A := ⟨(F q₀).1.2, (F q₀).2⟩
  have himage : range P = connectedComponentIn A (P q₀) :=
    yIs u U (u N.center) F q₀ (xO q₀)
  have es6 (x : M) (hx : x ∈ aDP p (f N.center + 1 + 1))
      (hpos : 0 < f x) : |u x - f x| ≤ 1 / 8 := by
    apply (yJ x ?_ hpos).trans (min_le_right _ _)
    simpa only [f, add_assoc, one_add_one_eq_two] using hx
  obtain ⟨y, hy, z, hz, hdiam⟩ := nW (f N.center + 1) (by linarith) u hu hreg
    es6 (Q (P q₀)) (hmaps hx)
  have j4 := g.p6r hu
    hA hV hAV hQ ⟨hmaps, hinj, edR⟩ hx hP himage oW
    (by norm_num : (0 : ℝ) < 2)
    (mul_pos (mul_pos (by norm_num) N.iO) (by positivity))
    (fun x hx v hv => bsX x hx.1 hx.2 v hv) u7 hy hz
  have bp0 : dist y z ≤ K * N.scale := by
    have ht := ENNReal.toReal_mono (by simp) j4
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    change dist y z ≤ _ at ht
    convert ht using 1 <;> dsimp [K] <;> ring
  exact (not_lt_of_ge (hdiam.trans bp0)) fO4
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.cvx
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
omit [Qd (𝓡 3) ∞ M] in
theorem mel {f : e8 → M} {s : ℝ}
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-s) s)) : IsOpen (f '' (univ ×ˢ Ioo (-s) s)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨z, hz, rfl⟩
  rw [← hf.isLocalHomeomorphOn.map_nhds_eq hz]
  exact Filter.image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
theorem men {g : RiemannianMetric 3 M}
    {U : Set M} (hU : IsOpen U) {a : M → ℝ}
    (ha : Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ a U)
    {γ : ℝ → M} {L : ℝ} (hγ : g.og γ (Icc 0 L))
    (hγU : ∀ t ∈ Icc 0 L, γ t ∈ U) {t : ℝ} (ht : t ∈ Icc 0 L) :
    Qr (a ∘ γ)
      (mvfderiv (𝓡 3) a (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) t := by
  have haa := ha.contMDiffAt (hU.mem_nhds (hγU t ht))
  have fO : Qr (a ∘ γ) (deriv (a ∘ γ) t) t := by
    apply DifferentiableAt.hasDerivAt
    apply (contMDiffAt_iff_contDiffAt.mp
      ((haa.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).comp t
        (hγ.contMDiffAt ht))).differentiableAt (by simp)
  have heq := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp t (haa.mdifferentiableAt (by simp))
      ((hγ.contMDiffAt ht).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at heq
  change deriv (a ∘ γ) t =
    mvfderiv (𝓡 3) a (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) at heq
  rwa [heq] at fO
theorem yI6 {α : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qh M] [Qk M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (f : e8 → M) {ε r : ℝ},
        0 < ε → ε ≤ ε₀ → 0 < r →
        IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
          (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) →
        acF ε 0
          (fun z v w => r⁻¹ ^ 2 * oP g f z v w) →
        ∀ (a : M → ℝ),
        Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) →
        (∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, a (f z) = z.2) →
        ∀ {γ : ℝ → M} {L : ℝ}, r / (100 * ε) < L →
        g.og γ (Icc 0 L) →
        (∀ t ∈ Icc 0 L, γ t ∈ f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) →
        (∀ t ∈ Icc 0 L,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) →
        (∀ b ∈ Icc (0 : ℝ) L, ∀ c ∈ Icc (0 : ℝ) L, b ≤ c →
          ENNReal.ofReal (c - b) ≤
            adk g (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) (γ b) (γ c)) →
        ∀ {σ : ℝ}, |σ| = 1 → σ * a (γ 0) < σ * a (γ L) →
        ∀ t ∈ Icc 0 L, ∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, f z = γ t →
        g.cV (γ t)
          (σ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 -
            r⁻¹ • (show TangentSpace (𝓡 3) (γ t) from
              mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z (0, 1))) < α := by
  obtain ⟨K, hK⟩ := lGe.{u}
  let C := Real.sqrt 2 * (Real.pi + 1)
  obtain ⟨β, ε₀, _, hε₀, p6P, ko⟩ :=
    d9.pgs K C (half_pos hα)
  refine ⟨ε₀, hε₀, p6P, ?_⟩
  intro M _ _ _ _ _ _ _ g D f ε r hε jAK hr hf lZ a ha hvalue
    γ L hL hγ o7 hunit ahG σ hσ aAg t ht z hz heq
  have aHu := jAK.trans_lt p6P
  have hU := mel hf
  let F := a ∘ γ
  let acc := fun t => D.k8 a (γ t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
  have fO (t : ℝ) (ht : t ∈ Icc 0 L) : Qr F (deriv F t) t :=
    (men hU ha hγ o7 ht).differentiableAt.hasDerivAt
  have kJ (t : ℝ) (ht : t ∈ Icc 0 L) : Qr (deriv F) (acc t) t :=
    D.dMC hU ha hγ ht (o7 t ht)
  have hacc (t : ℝ) (ht : t ∈ Icc 0 L) : |σ * acc t| ≤ K * ε / r ^ 2 := by
    rw [abs_mul, hσ, one_mul]
    obtain ⟨z, hz, hzγ⟩ := o7 t ht
    have hh := hK g D f hε aHu hr hf lZ a ha hvalue hz.2
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
    rw [hzγ] at hh
    exact hh (hunit t ht)
  have hc (b : ℝ) (hb : b ∈ Icc 0 L) (c : ℝ) (hc : c ∈ Icc 0 L) (_ : b ≤ c) :
      adk g (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) (γ b) (γ c) ≤
        ENNReal.ofReal (r * Real.sqrt (1 + ε) * (|σ * F c - σ * F b| + C)) := by
    obtain ⟨zb, hzb, p6Q⟩ := o7 b hb
    obtain ⟨zc, hzc, p6R⟩ := o7 c hc
    have hh := md4 g f hε
      (sq_pos_of_pos (inv_pos.mpr hr)) hf.contMDiffOn lZ hzb.2 hzc.2
    have yT : Real.sqrt ((1 + ε) / r⁻¹ ^ 2) = r * Real.sqrt (1 + ε) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (inv_pos.mpr hr).le,
        div_inv_eq_mul, mul_comm]
    have hvb : F b = zb.2 := by simpa only [F, Function.comp_apply, p6Q] using hvalue zb hzb
    have hvc : F c = zc.2 := by simpa only [F, Function.comp_apply, p6R] using hvalue zc hzc
    rw [p6Q, p6R, yT] at hh
    simpa only [← mul_sub, abs_mul, hσ, one_mul, hvb, hvc, C] using hh
  have h := ko ε hε jAK r hr
  have abx := d9.pgv
    g (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) hr hε aHu hL h.1 h.2.1
    (fun t ht => (fO t ht).const_mul σ)
    (fun t ht => (kJ t ht).const_mul σ) hacc
    (show 0 ≤ C by dsimp [C]; positivity) ahG hc aAg t ht
  have hderiv := (men hU ha hγ o7 ht).deriv
  change deriv F t = _ at hderiv
  rw [hderiv] at abx
  have hv : g.cV (f z) (σ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1 := by
    rw [heq]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ with hσ | hσ
    · simpa only [hσ, one_smul] using hunit t ht
    · simpa only [hσ, neg_smul, one_smul, RiemannianMetric.cV,
        map_neg, neg_apply, neg_neg] using hunit t ht
  have dkS : 1 - β ≤ r * mvfderiv (𝓡 3) a (f z)
      (σ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) := by
    rw [heq]
    simpa only [map_smul, smul_eq_mul] using abx
  have aRQ := yI7
    g hε.le aHu hr hf lZ ha hvalue hz.2 _ hv
    (half_pos hα).le dkS h.2.2.le
  rw [heq] at aRQ
  exact aRQ.trans_lt (half_lt_self hα)
end PoincareMT.cvx
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.oz
theorem pcU
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [Qh M] [Qk M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qm M] [CompactSpace M]
    (K : oz 3 M) (t : ℝ)
    (hsec : (K.flow.connection t).bR0) :
    aRm K :=
  (K.flow.metric t).yEw
    (K.flow.connection t) hsec
end PoincareMT.oz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl
theorem wgf
    (P : aJL.{u})
    {kappa epsilon C : ℝ} (aaS : 0 < kappa)
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [Qh M] [Qk M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qm M]
    (K : oz 3 M) (p : M)
    (hnc : aBl K.flow kappa)
    (hcompact : Ql (univ : Set M))
    (hno : aRm K)
    (ach : ¬ ∃ N : amh K 0 epsilon, N.center = p)
    (hcap : ¬ ∃ A : nJ (K.flow.metric 0),
      A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core) :
    ∃ B : awl kappa,
      Ql (univ : Set B.carrier.carrier) ∧
      aRm B.flow ∧
      au4 (B.flow.flow.metric 0) univ =
        Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ ∧
      (¬ ∃ N : amh B.flow 0 epsilon, N.center = B.base) ∧
      (¬ ∃ A : nJ (B.flow.flow.metric 0),
        A.epsilon = epsilon ∧ A.aan ≤ C ∧ B.base ∈ A.core) := by
  let L : oz 3 M := {
    K with kappa := kappa, aqS := aaS, asd := hnc }
  obtain ⟨N⟩ := P.normalization M L p 0 le_rfl
  have htarget : aBl N.target.flow kappa := by
    have hk : N.target.kappa = kappa := N.dTi
    rw [← hk]
    exact N.target.asd
  let B := N.target.toSmallBased p aaS htarget N.bk0
  refine ⟨B, N.target.toSmallBased_isCompact p aaS htarget
    N.bk0 hcompact,
    N.target.toSmallBased_noEmbeddedTrivialNormalProjectivePlane p aaS htarget
      N.bk0 hno, ?_, ?_, ?_⟩
  · change au4 (N.target.flow.shrink.metric 0) univ = _
    rw [bY.jKQ, N.jKU, N.baS]
  · intro h
    obtain ⟨A, hA⟩ := N.target.inw p aaS htarget N.bk0 h
    let A' := N.gCB le_rfl A hA
    exact ach ⟨{ A' with }, rfl⟩
  · intro h
    obtain ⟨A, hε, hC, hp⟩ := N.target.wc6 p aaS htarget N.bk0 h
    exact hcap ⟨N.bTB A, by simpa using hε,
      by simpa using hC, by simpa using hp⟩
theorem wgg
    (P : aJL.{u})
    {kappa epsilon C : ℝ} (aaS : 0 < kappa)
    (hbad : ¬ ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qh M] [Qk M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qm M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa → Ql (univ : Set M) →
        aRm K →
        D < Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ →
        (∃ N : amh K 0 epsilon, N.center = p) ∨
        (∃ A : nJ (K.flow.metric 0),
          A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core)) :
    ∃ S : ami kappa,
      (∀ k, Ql (univ : Set (S.term k).carrier.carrier)) ∧
      (∀ k, aRm (S.term k).flow) ∧
      Tendsto (fun k => au4 ((S.term k).flow.flow.metric 0) univ) atTop atTop ∧
      (∀ k, ¬ ∃ N : amh (S.term k).flow 0 epsilon,
        N.center = (S.term k).base) ∧
      (∀ k, ¬ ∃ A : nJ ((S.term k).flow.flow.metric 0),
        A.epsilon = epsilon ∧ A.aan ≤ C ∧ (S.term k).base ∈ A.core) := by
  classical
  have cQ (D : ℝ) (hD : 0 < D) : ∃ B : awl kappa,
      Ql (univ : Set B.carrier.carrier) ∧
      aRm B.flow ∧
      D < au4 (B.flow.flow.metric 0) univ ∧
      (¬ ∃ N : amh B.flow 0 epsilon, N.center = B.base) ∧
      (¬ ∃ A : nJ (B.flow.flow.metric 0),
        A.epsilon = epsilon ∧ A.aan ≤ C ∧ B.base ∈ A.core) := by
    by_contra h
    apply hbad
    refine ⟨D, hD, ?_⟩
    intro M _ _ _ _ _ _ _ _ _ K p hnc hcompact hno hdiam
    by_contra hnone
    rw [not_or] at hnone
    obtain ⟨B, hB, inG, jg, ach, hcap⟩ :=
      wgf P aaS K p hnc hcompact hno hnone.1 hnone.2
    exact h ⟨B, hB, inG, jg ▸ hdiam, ach, hcap⟩
  choose B hcompact hno hdiam ach hcap using
    (fun k : ℕ => cQ ((k : ℝ) + 1) (by positivity))
  let S : ami kappa := ⟨aaS, B⟩
  refine ⟨S, hcompact, hno, ?_, ach, hcap⟩
  apply tendsto_atTop_mono (fun k : ℕ =>
    (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith).trans (hdiam k).le)
  exact tendsto_natCast_atTop_atTop
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
namespace bY
variable {M : Type v} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [T3Space M] [Qh M] [Qk M]
  {J : Set ℝ}
local instance : Qc (Qa ℝ (Fin 3)) (ULift.{u} M) :=
  Poincare.Manifold.aMS _ M
local instance : Qd (𝓡 3) ∞ (ULift.{u} M) :=
  Poincare.Manifold.aTa (𝓡 3) M
@[simp] theorem pdp (F : bY 3 M J)
    (t : ℝ) (x : ULift.{u} M) :
    aje (F.ulift.metric t) (F.ulift.connection t) x =
      aje (F.metric t) (F.connection t) x.down := by
  let e := Poincare.Manifold.bdh (𝓡 3) M
  have he : ame (F.ulift.metric t) (F.metric t) e 1 := by
    intro y a b
    rw [one_mul]
    rfl
  let H := Homothety.b4U (F.ulift.metric t) (F.metric t) e 1
    zero_lt_one he
  exact H.lER he (F.ulift.connection t) (F.connection t) x
@[simp] theorem pdq (F : bY 3 M J)
    (t : ℝ) (x : ULift.{u} M) :
    (F.ulift.connection t).laplacian (F.ulift.connection t).aF x +
        2 * (F.ulift.connection t).z6 x =
      (F.connection t).laplacian (F.connection t).aF x.down +
        2 * (F.connection t).z6 x.down := by
  let e := Poincare.Manifold.bdh (𝓡 3) M
  have he : ame (F.ulift.metric t) (F.metric t) e 1 := by
    intro y a b
    rw [one_mul]
    rfl
  let H := Homothety.b4U (F.ulift.metric t) (F.metric t) e 1
    zero_lt_one he
  exact H.lES he (F.ulift.connection t) (F.connection t) x
end bY
attribute [local instance] oz.cbE
  oz.dDq
theorem wey
    (P : aJL.{u}) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qh M] [Qk M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M],
        ∀ K : oz 3 M,
          ∃ B : ℝ, 0 ≤ B ∧ B < D ∧ ∀ t : ℝ, t ≤ 0 → ∀ x : M,
            aje (K.flow.metric t) (K.flow.connection t) x ≤
              B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ) ∧
            |(K.flow.connection t).laplacian (K.flow.connection t).aF x +
                2 * (K.flow.connection t).z6 x| ≤
              B * (K.flow.connection t).aF x ^ 2 := by
  obtain ⟨D, hD, hbound⟩ := wer P
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K
  let : Qc (Qa ℝ (Fin 3)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  let : Qd (𝓡 3) ∞ (ULift.{u} M) :=
    Poincare.Manifold.aTa (𝓡 3) M
  let L : oz 3 (ULift.{u} M) := K.ulift
  obtain ⟨B, hB, hBD, cZ0⟩ := hbound L
  refine ⟨B, hB, hBD, ?_⟩
  intro t ht x
  simpa only [L, oz.pdo, bY.pdp,
    bY.pdq, bY.bWR] using
    cZ0 t ht (ULift.up.{u} x)
theorem wez
    (P : aJL.{u}) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qh M] [Qk M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M],
        ∀ (K : oz 3 M) (t C : ℝ) (U : Set M),
          t ≤ 0 → D ≤ C →
          (∃ B : ℝ, B < C ∧ ∀ x ∈ U,
            aje (K.flow.metric t) (K.flow.connection t) x ≤
              B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ)) ∧
          (∃ B : ℝ, B < C ∧ ∀ x ∈ U,
            |(K.flow.connection t).laplacian (K.flow.connection t).aF x +
                2 * (K.flow.connection t).z6 x| ≤
              B * (K.flow.connection t).aF x ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := wey P
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K t C U ht hDC
  obtain ⟨B, _, hBD, hB⟩ := hbound K
  exact ⟨⟨B, hBD.trans_le hDC, fun x _ => (hB t ht x).1⟩,
    ⟨B, hBD.trans_le hDC, fun x _ => (hB t ht x).2⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
section Transport
variable {M : Type u} {N : Type v}
  [Qb M] [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M]
  [Qb N] [Qc (Qa ℝ (Fin 3)) N]
  [Qd (𝓡 3) ∞ N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞) (he : ame g h e 1)
include he in
theorem ame.symm_one : ame h g e.symm 1 := by
  intro y v w
  have hcomp : e ∘ e.symm = id := by funext z; exact e.apply_symm_apply z
  have hd := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (e.symm y))
    (e.symm.contMDiff.mdifferentiable (by simp) y)
  rw [hcomp, mfderiv_id] at hd
  have hv (z : Qg (𝓡 3) y) :
      mfderiv (𝓡 3) (𝓡 3) e (e.symm y)
        (mfderiv (𝓡 3) (𝓡 3) e.symm y z) = z :=
    (congrArg (fun A => A z) hd).symm
  have hm := he (e.symm y)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y v) (mfderiv (𝓡 3) (𝓡 3) e.symm y w)
  rw [hv v, hv w, e.apply_symm_apply, one_mul] at hm
  simpa only [one_mul] using hm.symm
def RiemannianMetric.aHG.mapIsometry (P : RiemannianMetric.aHG g) :
    RiemannianMetric.aHG h where
  center := e P.center
  jgh := by
    intro curve a b aak ha hb
    change curve a = e P.center at ha
    change curve b = e P.center at hb
    have hi := ame.symm_one e he
    have eHN := aak.gly isOpen_univ
      e.symm.contMDiff.contMDiffOn
      (fun x _ v w => by simpa only [one_mul] using (hi x v w).symm)
      (fun _ _ => mem_univ _)
    have ha' : (e.symm ∘ curve) a ∈ ({P.center} : Set M) := by
      simp only [Function.comp_apply, mem_singleton_iff, ha, e.symm_apply_apply]
    have hb' : (e.symm ∘ curve) b ∈ ({P.center} : Set M) := by
      simp only [Function.comp_apply, mem_singleton_iff, hb, e.symm_apply_apply]
    intro t ht
    have hp := P.jgh (e.symm ∘ curve) a b eHN ha' hb' ht
    have hpt := congrArg e (show e.symm (curve t) = P.center from hp)
    simpa only [mem_singleton_iff, e.apply_symm_apply] using hpt
  euclidean := P.euclidean.trans e
  jgi := by
    change e (P.euclidean 0) = e P.center
    exact congrArg e P.jgi
  radial := {
    toHomeomorph := P.radial.toHomeomorph.trans
      (e.toHomeomorph.subtype (fun x => by
        change x ≠ P.center ↔ e x ≠ e P.center
        exact not_congr e.injective.eq_iff.symm))
    djX := by
      intro z
      change (h.edist (e P.center) (e (P.radial.toHomeomorph z))).toReal = z.2.val
      rw [Homothety.b0d g h e 1 zero_lt_one he,
        Real.sqrt_one, ENNReal.ofReal_one, one_mul]
      exact P.radial.djX z }
@[simp] theorem RiemannianMetric.aHG.v9u
    (P : RiemannianMetric.aHG g) :
    (P.mapIsometry e he).center = e P.center := rfl
end Transport
namespace oz
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  (K : oz 3 M) (q : M) {kappa : ℝ}
  (aaS : 0 < kappa) (aUG : aBl K.flow kappa)
  (aiA : (K.flow.connection 0).aF q = 1)
def lDv (P : RiemannianMetric.aHG (K.flow.metric 0)) :
    RiemannianMetric.aHG
      ((K.toSmallBased q aaS aUG aiA).flow.flow.metric 0) :=
  P.mapIsometry (Poincare.Manifold.buK (𝓡 3) M)
    (K.flow.gCX 0)
@[simp] theorem ae5n
    (P : RiemannianMetric.aHG (K.flow.metric 0)) :
    (K.lDv q aaS aUG aiA P).center =
      equivShrink M P.center := rfl
end oz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
noncomputable def b1P (epsilon : ℝ) : ℝ :=
  6 * epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1) + 1
theorem dS8 {epsilon : ℝ} (hε : 0 < epsilon) :
    0 < b1P epsilon := by
  unfold b1P
  positivity
noncomputable def bXt
    (P : aJL.{u}) (epsilon : ℝ) : ℝ :=
  4 + b1P epsilon +
    RiemannianMetric.axf 3 * b1P epsilon ^ (3 : ℕ) +
      P.boU.choose⁻¹
theorem fSv (P : aJL.{u})
    {epsilon : ℝ} (hε : 0 < epsilon) :
    3 < bXt P epsilon ∧
      b1P epsilon < bXt P epsilon ∧
      RiemannianMetric.axf 3 * b1P epsilon ^ (3 : ℕ) <
        bXt P epsilon ∧
      P.boU.choose⁻¹ < bXt P epsilon := by
  have hA := dS8 hε
  have hω := RiemannianMetric.bzK 3
  have hκ := inv_pos.mpr P.boU.choose_spec.1
  have hV := mul_pos hω (pow_pos hA 3)
  unfold bXt
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem fSs (P : aJL.{u})
    {epsilon : ℝ} (hε : 0 < epsilon) : 0 < bXt P epsilon :=
  (by norm_num : (0 : ℝ) < 3).trans (fSv P hε).1
namespace ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
  {K : oz 3 M}
theorem lCI (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    (K.flow.connection t).aF x ^ (-1 / 2 : ℝ) =
      (Real.sqrt ((K.flow.connection t).aF x))⁻¹ := by
  rw [neg_div, Real.rpow_neg (C.cbB ht x).le, Real.sqrt_eq_rpow]
theorem pax (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (q : aZ) :
    C.aEA (t := t) (epsilon := epsilon) q = epsilon⁻¹ *
      (K.flow.connection t).aF (C.cover (q, 0)) ^ (-1 / 2 : ℝ) := by
  rw [C.lCI ht]
  rfl
theorem paz (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (q : aZ) :
    2 * (3 * C.aEA (t := t) (epsilon := epsilon) q) +
      Real.sqrt 2 * (Real.pi + 1) /
        Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))) <
      b1P epsilon *
        (K.flow.connection t).aF (C.cover (q, 0)) ^ (-1 / 2 : ℝ) := by
  have yT := Real.sqrt_pos.mpr (C.cbB ht (C.cover (q, 0)))
  rw [C.lCI ht, ← div_eq_mul_inv]
  calc
    _ = (6 * epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1)) /
        Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))) := by
      dsimp [aEA]
      ring
    _ < _ := div_lt_div_of_pos_right (by unfold b1P; linarith) yT
theorem paA (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (q : aZ) :
    interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q)) ⊆
      (K.flow.metric t).ball (C.cover (q, 0)) (b1P epsilon *
        (K.flow.connection t).aF (C.cover (q, 0)) ^ (-1 / 2 : ℝ)) :=
  C.lCE ht q
    (mul_pos (by norm_num) (C.b6t ht hε q))
    (C.paz ht q)
theorem pam
    (C : ais K)
    {t epsilon D : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (q : aZ)
    (hD : b1P epsilon < D) :
    aog (K.flow.metric t)
      (interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q))) <
      ENNReal.ofReal (D * aem (K.flow.metric t) (K.flow.connection t)
        (interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q))) ^
          (-1 / 2 : ℝ)) := by
  rw [C.fSu ht
    (C.eu5 (mul_pos (by norm_num) (C.b6t ht hε q)))
    (C.cover (q, 0))]
  apply (C.pak ht q _).trans_lt
  have hR := C.cSq ht (C.cover (q, 0))
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos
    ((dS8 hε).trans hD) hR)).mpr
  exact (C.paz ht q).trans
    (mul_lt_mul_of_pos_right hD hR)
theorem lCH (C : ais K)
    (P : aJL.{u})
    {t epsilon D : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (q : aZ)
    (hD : RiemannianMetric.axf 3 *
      b1P epsilon ^ (3 : ℕ) < D) :
    m7 (K.flow.metric t)
      (interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q))) <
      ENNReal.ofReal D * ENNReal.ofReal
        (aem (K.flow.metric t) (K.flow.connection t)
          (interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q))) ^
            (-3 / 2 : ℝ)) := by
  rw [C.fSu ht
    (C.eu5 (mul_pos (by norm_num) (C.b6t ht hε q)))
    (C.cover (q, 0))]
  apply (C.imH P ht (C.cover (q, 0))
    (dS8 hε) (C.paA ht hε q)).trans_lt
  have jg := Real.rpow_pos_of_pos (C.cbB ht (C.cover (q, 0)))
    (-3 / 2 : ℝ)
  apply ENNReal.mul_lt_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr jg))
    ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_pos
    (RiemannianMetric.bzK 3)
    (pow_pos (dS8 hε) 3)).trans hD)).mpr hD
theorem pan
    (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (q : aZ) {y : M}
    (hy : y ∈ interior (C.au5 (C.aEA (t := t) (epsilon := epsilon) q))) :
    closure ((K.flow.metric t).ball y
      ((K.flow.connection t).aF y ^ (-1 / 2 : ℝ))) ⊆
      interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q)) := by
  apply C.pal ht (C.cSq ht y).le
    (interior_subset hy)
  rw [C.aMm ht y (C.cover (q, 0)), C.pax ht q]
  have hR := C.cSq ht (C.cover (q, 0))
  have hinv : 1 < epsilon⁻¹ := (one_lt_inv₀ hε).mpr (by linarith)
  nlinarith
end ais
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
  {K : oz 3 M}
  (C : ais K)
  {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (kF : epsilon < 1 / 2)
  (q : aZ)
  (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
  (ha : ∀ (x : aZ) (v w : Qg (𝓡 2) x),
    (K.flow.connection t).aF (C.cover (q, 0)) *
      (C.sphere.metric t).inner (a x)
        (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
private theorem lCM (i : ℤ) (hi : 0 ≤ i) (p : aZ × ℝ) :
    C.cover p ∈ (C.a5K ht hε kF q a ha i).adU.carrier ↔
      ((i : ℝ) + 1) * C.aEA (t := t) (epsilon := epsilon) q < |p.2| ∧
      |p.2| < ((i : ℝ) + 3) * C.aEA (t := t) (epsilon := epsilon) q := by
  rw [C.v66 ht hε kF q a ha i hi]
  apply C.dS9
  have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
  exact mul_nonneg (by linarith) (C.b6t ht hε q).le
private theorem v67 (i : ℤ) (hi : 0 ≤ i) {b c : ℝ}
    (hb : -1 ≤ b) (hc : c ≤ 1) (p : aZ × ℝ) :
    C.cover p ∈ (C.a5K ht hε kF q a ha i).adU.region
        (b * epsilon⁻¹) (c * epsilon⁻¹) ↔
      ((i : ℝ) + 2 + b) * C.aEA (t := t) (epsilon := epsilon) q < |p.2| ∧
      |p.2| < ((i : ℝ) + 2 + c) * C.aEA (t := t) (epsilon := epsilon) q := by
  rw [C.v68 ht hε kF q a ha i hi hb hc]
  apply C.dS9
  have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
  exact mul_nonneg (by linarith) (C.b6t ht hε q).le
theorem v69 (i : ℤ) (hi : 0 ≤ i) :
    (K.flow.metric t).edist
      (C.a5K ht hε kF q a ha i).adU.center
      (C.a5K ht hε kF q a ha (i + 1)).adU.center =
      ENNReal.ofReal (C.aEA (t := t) (epsilon := epsilon) q) := by
  have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
  have hL := C.b6t ht hε q
  rw [C.jJ6 ht hε kF q a ha i hi,
    C.jJ6 ht hε kF q a ha (i + 1) (by omega),
    C.v6S ht q (by positivity) (by positivity)]
  congr 1
  rw [Int.cast_add, Int.cast_one]
  have hdiff : ((i : ℝ) + 2) * C.aEA (t := t) (epsilon := epsilon) q -
      ((i : ℝ) + 1 + 2) * C.aEA (t := t) (epsilon := epsilon) q =
      -C.aEA (t := t) (epsilon := epsilon) q := by ring
  rw [hdiff, abs_neg, abs_of_pos hL]
noncomputable def gCJ : aaz (K.flow.metric t) epsilon := by
  let L := C.aEA (t := t) (epsilon := epsilon) q
  let N := fun i => (C.a5K ht hε kF q a ha i).adU
  have hL : 0 < L := C.b6t ht hε q
  have hmem (i : ℤ) (hi : 0 ≤ i) (p : aZ × ℝ) :
      C.cover p ∈ (N i).carrier ↔ ((i : ℝ) + 1) * L < |p.2| ∧ |p.2| < ((i : ℝ) + 3) * L :=
    C.lCM ht hε kF q a ha i hi p
  have wD (i : ℤ) (hi : 0 ≤ i) {b c : ℝ} (hb : -1 ≤ b) (hc : c ≤ 1)
      (p : aZ × ℝ) :
      C.cover p ∈ (N i).region (b * epsilon⁻¹) (c * epsilon⁻¹) ↔
        ((i : ℝ) + 2 + b) * L < |p.2| ∧ |p.2| < ((i : ℝ) + 2 + c) * L :=
    C.v67 ht hε kF q a ha i hi hb hc p
  have v7a (i : ℤ) (hi : 0 ≤ i) (p : aZ × ℝ) :
      C.cover p ∈ (N i).region (epsilon⁻¹ / 2) epsilon⁻¹ ↔
        ((i : ℝ) + 2 + 1 / 2) * L < |p.2| ∧ |p.2| < ((i : ℝ) + 3) * L := by
    simpa only [show (1 / 2 : ℝ) * epsilon⁻¹ = epsilon⁻¹ / 2 by ring, one_mul,
      show (i : ℝ) + 2 + 1 = (i : ℝ) + 3 by ring] using
      wD                                     i hi (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) p
  have paD (i : ℤ) (hi : 0 ≤ i) (p : aZ × ℝ) :
      C.cover p ∈ (N i).region (-epsilon⁻¹) (-epsilon⁻¹ / 2) ↔
        ((i : ℝ) + 1) * L < |p.2| ∧ |p.2| < ((i : ℝ) + 2 - 1 / 2) * L := by
    simpa only [show (-1 / 2 : ℝ) * epsilon⁻¹ = -epsilon⁻¹ / 2 by ring, neg_one_mul,
      show (i : ℝ) + 2 + -1 = (i : ℝ) + 1 by ring,
      show (i : ℝ) + 2 + -1 / 2 = (i : ℝ) + 2 - 1 / 2 by ring] using
      wD                                                  i hi (b := -1) (c := -1 / 2) (by norm_num) (by norm_num) p
  have fSw (i : ℤ) (hi : 0 ≤ i) (p : aZ × ℝ) :
      C.cover p ∈ (N i).region (-epsilon⁻¹ / 2) epsilon⁻¹ ↔
        ((i : ℝ) + 2 - 1 / 2) * L < |p.2| ∧ |p.2| < ((i : ℝ) + 3) * L := by
    simpa only [show (-1 / 2 : ℝ) * epsilon⁻¹ = -epsilon⁻¹ / 2 by ring, one_mul,
      show (i : ℝ) + 2 + 1 = (i : ℝ) + 3 by ring,
      show (i : ℝ) + 2 + -1 / 2 = (i : ℝ) + 2 - 1 / 2 by ring] using
      wD                                                  i hi (b := -1 / 2) (c := 1) (by norm_num) (by norm_num) p
  have v7b (i : ℤ) (hi : 0 ≤ i) (p : aZ × ℝ) :
      C.cover p ∈ (N i).region (-epsilon⁻¹) (epsilon⁻¹ / 2) ↔
        ((i : ℝ) + 1) * L < |p.2| ∧ |p.2| < ((i : ℝ) + 2 + 1 / 2) * L := by
    simpa only [show (1 / 2 : ℝ) * epsilon⁻¹ = epsilon⁻¹ / 2 by ring, neg_one_mul,
      show (i : ℝ) + 2 + -1 = (i : ℝ) + 1 by ring] using
      wD                                      i hi (b := -1) (c := 1 / 2) (by norm_num) (by norm_num) p
  refine {
    shape := .forward 0
    b9 := N
    axq := range N
    selected := ?_
    aBj := ⟨0, by change (0 : ℤ) ≤ 0; exact le_rfl⟩
    aaX := fun _ _ => rfl
    boJ := ?_
    aX5 := ?_
    aBY := ?_
    aGi := ?_
    bcp := ?_
    bkI := ?_ }
  · intro i hi
    refine ⟨N i, ⟨i, rfl⟩, rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
    intro z hz
    simp
  · intro i hi j hj hij heq
    change 0 ≤ i at hi
    change 0 ≤ j at hj
    change (C.a5K ht hε kF q a ha i).adU.center =
      (C.a5K ht hε kF q a ha j).adU.center at heq
    rw [C.jJ6 ht hε kF q a ha i hi,
      C.jJ6 ht hε kF q a ha j hj] at heq
    have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
    have ju := congrArg C.height heq
    simp only [C.jJ3] at ju
    change |((i : ℝ) + 2) * L| = |((j : ℝ) + 2) * L| at ju
    rw [abs_of_nonneg (by positivity : 0 ≤ ((i : ℝ) + 2) * L),
      abs_of_nonneg (by positivity : 0 ≤ ((j : ℝ) + 2) * L)] at ju
    apply hij
    have heq' : (i : ℝ) = j := by nlinarith
    exact_mod_cast heq'
  · intro i hi hi1
    change 0 ≤ i at hi
    change 0 ≤ i + 1 at hi1
    have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨C.cover (q, ((i : ℝ) + 5 / 2) * L), ?_, ?_⟩
    · rw [hmem i hi, abs_of_nonneg (by positivity : 0 ≤ ((i : ℝ) + 5 / 2) * L)]
      constructor <;> nlinarith
    · rw [hmem (i + 1) hi1, abs_of_nonneg (by positivity : 0 ≤ ((i : ℝ) + 5 / 2) * L),
        Int.cast_add, Int.cast_one]
      constructor <;> nlinarith
  · intro i hi hi1
    change 0 ≤ i at hi
    change 0 ≤ i + 1 at hi1
    constructor
    · intro x hx
      obtain ⟨p, rfl⟩ := C.a5J x
      rw [v7a i hi] at hx
      rw [hmem (i + 1) hi1, Int.cast_add, Int.cast_one]
      constructor <;> nlinarith [hx.1, hx.2]
    · intro x hx
      obtain ⟨p, rfl⟩ := C.a5J x
      rw [paD (i + 1) hi1, Int.cast_add, Int.cast_one] at hx
      rw [hmem i hi]
      constructor <;> nlinarith [hx.1, hx.2]
  · intro i hi hi1 x hx
    change 0 ≤ i at hi
    change 0 ≤ i + 1 at hi1
    obtain ⟨p, rfl⟩ := C.a5J x
    rcases hx with ⟨hx, hy⟩
    rw [hmem i hi] at hx
    rw [hmem (i + 1) hi1, Int.cast_add, Int.cast_one] at hy
    rw [mem_inter_iff, fSw i hi, v7b (i + 1) hi1, Int.cast_add, Int.cast_one]
    constructor <;> constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  · intro i hi j hj hij
    change 0 ≤ i at hi
    change 0 ≤ j at hj
    refine ⟨-epsilon⁻¹ / 2, ⟨by linarith [inv_pos.mpr hε], by linarith [inv_pos.mpr hε]⟩, ?_⟩
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, rfl⟩ := C.a5J x
    rw [hmem j hj] at hx
    rw [paD i hi] at hy
    have hij' : (i : ℝ) + 1 ≤ j := by
      have v7c : i + 1 ≤ j := by omega
      exact_mod_cast v7c
    nlinarith [hx.1, hy.2]
  · intro i hi hi1
    change 0 ≤ i at hi
    have hd := C.v69 ht hε kF q a ha i hi
    change (K.flow.metric t).edist (N i).center (N (i + 1)).center = ENNReal.ofReal L at hd
    rw [hd]
    have jg : (N i).scale * epsilon⁻¹ = L := C.v7d ht hε kF q a ha i
    rw [mul_assoc, jg, mul_assoc, jg]
    constructor <;> apply ENNReal.ofReal_le_ofReal <;> nlinarith
theorem paE :
    (⋃ i : {i // i ∈ (C.gCJ ht hε kF q a ha).shape.active},
      ((C.gCJ ht hε kF q a ha).b9 i.1).carrier) =
      (C.au5 (C.aEA (t := t) (epsilon := epsilon) q))ᶜ := by
  let L := C.aEA (t := t) (epsilon := epsilon) q
  have hL : 0 < L := C.b6t ht hε q
  change (⋃ i : {i : ℤ // 0 ≤ i},
    (C.a5K ht hε kF q a ha i.1).adU.carrier) = (C.au5 L)ᶜ
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  simp only [mem_iUnion, mem_compl_iff, C.dco, not_le]
  constructor
  · rintro ⟨i, hi⟩
    have hh := (C.lCM ht hε kF q a ha i.1 i.2 p).mp hi
    change ((i.1 : ℝ) + 1) * L < |p.2| ∧ |p.2| < ((i.1 : ℝ) + 3) * L at hh
    have hi' : (0 : ℝ) ≤ i.1 := by exact_mod_cast i.2
    nlinarith [hh.1]
  · intro hp
    let i : ℤ := ⌈|p.2| / L⌉ - 2
    have hi : 0 ≤ i := by
      have cOq : (1 : ℤ) < ⌈|p.2| / L⌉ := Int.lt_ceil.mpr
        ((lt_div_iff₀ hL).mpr (by simpa using hp))
      dsimp [i]
      omega
    refine ⟨⟨i, hi⟩, (C.lCM ht hε kF q a ha i hi p).mpr ?_⟩
    change ((i : ℝ) + 1) * L < |p.2| ∧ |p.2| < ((i : ℝ) + 3) * L
    constructor
    · apply (lt_div_iff₀ hL).mp
      dsimp [i]
      push_cast
      linarith [Int.ceil_lt_add_one (|p.2| / L)]
    · apply (div_lt_iff₀ hL).mp
      dsimp [i]
      push_cast
      linarith [Int.le_ceil (|p.2| / L)]
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure a6Q : Prop extends dS5.{u} where
  cSm :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
      [Qh M] [Qk M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [Qm M]
      (K : oz 2 M), Nonempty (bC7 K)
theorem aJL.fjP
    (P : aJL.{u}) : a6Q.{u} where
  todS5 := P.eR5
  cSm := P.cSm
theorem aXn.fjP
    (P : aXn.{u}) : a6Q.{u} where
  todS5 := P.eR5
  cSm := P.cSm
theorem a6Q.dDf
    (P : a6Q.{u}) : dS3.{u} :=
  ⟨P.normalization, P.cSm⟩
end PoincareMT
end
section
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.axa
open aaI aaI.Bootstrap
theorem qkb
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (axL : bvE.{0})
    {I : Set ℝ} (bF6 : IsCompact I) (hI : I ⊆ Ioo T' T)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ cover : axo F.w9 F.base T' T A R ρ a b N,
        ∀ i, ∀ t ∈ I, ∀ x ∈ Metric.closedBall 0 ρ,
          ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            (F.w9 z.1).c7 (cover.chart i) z.2) (t, x)‖ ≤ B := by
  classical
  let : ∀ k, TopologicalSpace (H.sequence.carrier k).carrier :=
    fun k => (H.sequence.carrier k).topologicalSpace
  let : ∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (H.sequence.carrier k).carrier :=
    fun k => (H.sequence.carrier k).chartedSpace
  let : ∀ k, IsManifold (𝓡 n) ∞ (H.sequence.carrier k).carrier :=
    fun k => (H.sequence.carrier k).isManifold
  let Cover := fun k => axo (H.sequence.flow k).w9
    (H.sequence.flow k).base T' T A R ρ a b N
  let α := (k : ℕ) × (Cover k × Fin (N + 1))
  let L : Filter α := Filter.comap Sigma.fst atTop
  let E := EuclideanSpace ℝ (Fin n)
  let f : α → ℝ × E → aaT n := fun w z =>
    ((H.sequence.flow w.1).w9 z.1).c7 (w.2.1.chart w.2.2) z.2
  let S : α → Set (ℝ × E) := fun _ => I ×ˢ Metric.closedBall 0 ρ
  have hxR {x : E} (hx : x ∈ Metric.closedBall 0 ρ) : x ∈ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (by linarith) hx
  have he (w : α) : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (w.2.1.chart w.2.2)
      (Metric.ball 0 R) := by
    simpa only [w.2.1.source w.2.2] using (w.2.1.chart w.2.2).contMDiffOn
  have hi (w : α) (x : E) (hx : x ∈ Metric.ball 0 R) :
      (mfderiv (𝓡 n) (𝓡 n) (w.2.1.chart w.2.2) x).IsInvertible :=
    ⟨((w.2.1.chart w.2.2).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      ((w.2.1.source w.2.2).symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hf (w : α) : ContDiffOn ℝ ∞ (f w) (Ioo T' T ×ˢ Metric.ball 0 R) :=
    (H.sequence.flow w.1).flow.cux
      isOpen_Ioo Metric.isOpen_ball (he w)
  have hrange (w : α) (z : ℝ × E) (hz : z ∈ Ioo T' T ×ˢ Metric.ball 0 R) :
      ah6 2 (f w) z ∈ boI n := by
    change ((aEy n (ah6 2 (f w) z)).1).IsInvertible
    rw [aRi]
    exact ((H.sequence.flow w.1).w9 z.1).aVi
      (hi w z.2 hz.2).injective
  have aoC (w : α) (z : ℝ × E) (hz : z ∈ Ioo T' T ×ˢ Metric.ball 0 R) :
      deriv (fun t => f w (t, z.2)) z.1 = a0J n (ah6 2 (f w) z) := by
    rw [a0J, Function.comp_apply, aRi]
    exact dRe (H.sequence.flow w.1).flow
      isOpen_Ioo Metric.isOpen_ball (he w) (hi w) hz.1 hz.2
  have hI0 : insert 0 I ⊆ Ioo T' T := insert_subset H.aTF hI
  obtain ⟨l, hl, hmin⟩ :=
    (bF6.insert 0).exists_isMinOn (insert_nonempty 0 I) continuousOn_id
  obtain ⟨r, hr, hmax⟩ :=
    (bF6.insert 0).exists_isMaxOn (insert_nonempty 0 I) continuousOn_id
  have h0 : (0 : ℝ) ∈ Icc l r := ⟨hmin (mem_insert 0 I), hmax (mem_insert 0 I)⟩
  have hIJ : I ⊆ Icc l r := fun t ht =>
    ⟨hmin (mem_insert_of_mem 0 ht), hmax (mem_insert_of_mem 0 ht)⟩
  have hJ : Icc l r ⊆ Ioo T' T := fun t ht =>
    ⟨(hI0 hl).1.trans_le ht.1, ht.2.trans_lt (hI0 hr).2⟩
  have hall (q : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in L, ∀ z ∈ S w, ∀ j ≤ q,
      ‖iteratedFDeriv ℝ j (fun x => f w (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ :=
      H.zmq
        axL h0 hJ (N := N) hA hρ hρR ha hb q
    refine ⟨B, hB, eventually_comap.mpr ?_⟩
    filter_upwards [hbound] with k hk w hw z hz j hj
    subst k
    exact hk w.2.1 w.2.2 z.1 (hIJ hz.1) z.2 hz.2 j hj
  have ag1 (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in L, ∀ z ∈ S w,
      ‖iteratedFDeriv ℝ j (fun x => f w (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ := hall j
    exact ⟨B, hB, hbound.mono (fun w hw z hz => hw z hz j le_rfl)⟩
  have hcompact (j : ℕ) : ∃ K : Set (Jet E (aaT n) (2 + j)),
      IsCompact K ∧ K ⊆ (aR2 2 j) ⁻¹' boI n ∧
      ∀ᶠ w in L, MapsTo (ah6 (2 + j) (f w)) (S w) K := by
    obtain ⟨B, hB, hbound⟩ := hall (2 + j)
    obtain ⟨K, hK, hKU, agg⟩ := da7 n j ha B
    refine ⟨K, hK, hKU, hbound.mono ?_⟩
    intro w hw z hz
    apply agg
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun d => hw z hz d (by omega))
    · intro v
      exact (w.2.1.coefficients w.2.2 z.1 (hI hz.1) z.2
        (Metric.closedBall_subset_closedBall (by linarith) hz.2) v).1
  obtain ⟨B, hB, hbound⟩ := eqP L
    (bAv n) (bIO n)
    f (fun _ => Ioo T' T) (fun _ => Metric.ball 0 R) S hf
    (fun _ => isOpen_Ioo) (fun _ => Metric.isOpen_ball)
    (fun _ _ hz => ⟨hI hz.1, hxR hz.2⟩) hrange aoC ag1 hcompact m
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_comap.mp hbound] with k hk
  dsimp only
  intro cover i t ht x hx
  exact hk ⟨k, cover, i⟩ rfl (t, x) ⟨ht, hx⟩
end PoincareMT.axa
end
section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.axo
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
local instance (k : ℕ) : Qb (S.carrier k).carrier :=
  (S.carrier k).topologicalSpace
local instance (k : ℕ) : Qc (Qa ℝ (Fin n)) (S.carrier k).carrier :=
  (S.carrier k).chartedSpace
local instance (k : ℕ) : Qd (𝓡 n) ∞ (S.carrier k).carrier :=
  (S.carrier k).isManifold
local instance (k : ℕ) : MetricSpace (S.carrier k).carrier :=
  (S.carrier k).aTE ((S.flow k).w9 0)
variable {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo ((S.flow k).flow.metric)
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j))
private def j4q (k j : ℕ) (hjk : j ≤ k) (l : ℕ)
    (x : ball (0 : Qa ℝ (Fin n)) 1) : (S.carrier k).carrier :=
  (cover k j hjk).a6I ⟨l % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ x
def blw (k i : ℕ)
    (x : ball (0 : Qa ℝ (Fin n)) 1) : (S.carrier k).carrier :=
  j4q cover k (min (Nat.unpair i).1 k) (min_le_right _ _)
    (Nat.unpair i).2 x
theorem j4l (k i : ℕ) (hik : (Nat.unpair i).1 ≤ k) :
    blw cover k i =
      (cover k (Nat.unpair i).1 hik).a6I
        ⟨(Nat.unpair i).2 % (N (Nat.unpair i).1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  funext x
  simp only [blw, min_eq_left hik]
  rfl
theorem qkn (k j : ℕ) (hjk : j ≤ k) (l : Fin (N j + 1)) :
    blw cover k (Nat.pair j l) = (cover k j hjk).a6I l := by
  funext x
  simp only [blw, Nat.unpair_pair, min_eq_left hjk]
  simp only [j4q, Nat.mod_eq_of_lt l.isLt]
theorem gLw (k : ℕ) :
    blw cover k 0 ⟨0, by simp⟩ = (S.flow k).base := by
  change blw cover k (Nat.pair 0 (0 : Fin (N 0 + 1))) ⟨0, by simp⟩ = _
  rw [qkn cover k 0 (Nat.zero_le k) (0 : Fin (N 0 + 1))]
  simp only [a6I, smul_zero]
  exact ((cover k 0 (Nat.zero_le k)).map_zero 0).trans
    (cover k 0 (Nat.zero_le k)).dRd
theorem mfF
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (k i : ℕ) :
    letI : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
    letI := (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (blw cover k i) :=
  (cover k _ (min_le_right _ _)).gxD (hρ _) (hρR _) _
theorem mfE
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (k i : ℕ) :
    Topology.IsOpenEmbedding (blw cover k i) :=
  (cover k _ (min_le_right _ _)).jA9 (hρ _) (hρR _) _
theorem mfD
    (hρ : ∀ j, 0 < ρ j) (ha : ∀ j, 0 < a j) (i : ℕ) :
    ∃ L : ℝ≥0, ∃ c : ℝ, 0 < c ∧
      (∀ k, LipschitzWith L (blw cover k i)) ∧
      ∀ k x y, c * dist x y ≤
        dist (blw cover k i x) (blw cover k i y) := by
  classical
  let s := Finset.range ((Nat.unpair i).1 + 1)
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  let upper := fun j => Real.sqrt (b j) * (ρ j / 2)
  let lower := fun j => Real.sqrt (a j) * (ρ j / 2)
  have j4 (j : ℕ) : 0 ≤ upper j := mul_nonneg (Real.sqrt_nonneg _) (half_pos (hρ j)).le
  have jG (j : ℕ) : 0 < lower j := mul_pos (Real.sqrt_pos.2 (ha j)) (half_pos (hρ j))
  let B := s.sup' hs upper
  have hB : 0 ≤ B := (j4 0).trans (Finset.le_sup' upper (by simp [s]))
  let c := s.inf' hs lower
  have hc : 0 < c := (Finset.lt_inf'_iff hs).2 (fun j _ => jG j)
  refine ⟨⟨B, hB⟩, c, hc, ?_, ?_⟩
  · intro k
    have hj : min (Nat.unpair i).1 k ∈ s :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let j := min (Nat.unpair i).1 k
    let l : Fin (N j + 1) := ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have h := ((cover k j (min_le_right _ _)).fNS
      (hρ j) l x y).2
    change dist (blw cover k i x) (blw cover k i y) ≤
      B * dist x y
    exact (show dist (blw cover k i x)
        (blw cover k i y) ≤ upper (min (Nat.unpair i).1 k) * dist x y by
      simpa only [d5.eWZ, anZ.w9,
        blw, j4q, upper, j, l] using h).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' upper hj) dist_nonneg)
  · intro k x y
    have hj : min (Nat.unpair i).1 k ∈ s :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le lower hj) dist_nonneg).trans
      ((cover k _ (min_le_right _ _)).zme
        _ (hρ _) (ha _) x y)
theorem mfG
    (L : ℕ → ℝ≥0) (hL : ∀ k i, LipschitzWith (L i) (blw cover k i))
    (i j : ℕ) (x y : ball (0 : Qa ℝ (Fin n)) 1) :
    ∃ B : ℝ, ∀ k,
      dist (blw cover k i x) (blw cover k j y) ≤ B := by
  have hbase (i k : ℕ) (x : ball (0 : Qa ℝ (Fin n)) 1) :
      dist (S.flow k).base (blw cover k i x) ≤
        ((Nat.unpair i).1 : ℝ) + 1 + L i := by
    let q := min (Nat.unpair i).1 k
    let l : Fin (N q + 1) := ⟨(Nat.unpair i).2 % (N q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let z : ball (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨0, by simp⟩
    have hz : blw cover k i z = (cover k q (min_le_right _ _)).centre l := by
      simp only [blw, j4q, a6I, z, smul_zero]
      exact (cover k q (min_le_right _ _)).map_zero l
    have bS1 : (cover k q (min_le_right _ _)).centre l ∈
        ball (S.flow k).base ((q : ℝ) + 1) := by
      rw [d5.dDV]
      exact (cover k q (min_le_right _ _)).cRo l
    have hx : dist z x ≤ 1 := by
      simpa only [Subtype.dist_eq, z, dist_zero_left] using
        (mem_ball_zero_iff.mp x.property).le
    calc
      dist (S.flow k).base (blw cover k i x) ≤
          dist (S.flow k).base (blw cover k i z) +
            dist (blw cover k i z) (blw cover k i x) :=
        dist_triangle _ _ _
      _ ≤ ((q : ℝ) + 1) + L i := by
        apply add_le_add
        · rw [hz, dist_comm]
          exact (mem_ball.mp bS1).le
        · exact ((hL k i).dist_le_mul z x).trans
            (by simpa using mul_le_mul_of_nonneg_left hx (L i).coe_nonneg)
      _ ≤ ((Nat.unpair i).1 : ℝ) + 1 + L i := by
        have hq : (q : ℝ) ≤ ((Nat.unpair i).1 : ℝ) := by
          exact_mod_cast min_le_left (Nat.unpair i).1 k
        linarith
  refine ⟨(((Nat.unpair i).1 : ℝ) + 1 + L i) + (((Nat.unpair j).1 : ℝ) + 1 + L j), ?_⟩
  intro k
  calc
    dist (blw cover k i x) (blw cover k j y) ≤
        dist (S.flow k).base (blw cover k i x) +
          dist (S.flow k).base (blw cover k j y) := dist_triangle_left _ _ _
    _ ≤ _ := add_le_add (hbase i k x) (hbase j k y)
theorem mfH (hρ : ∀ j, 0 < ρ j) :
    ∀ A : ℝ, 0 < A → ∃ s : Finset ℕ,
      ∃ K : ℕ → Set (ball (0 : Qa ℝ (Fin n)) 1),
        (∀ i ∈ s, Ql (K i)) ∧
          ∀ᶠ k in atTop, ball (S.flow k).base A ⊆
            ⋃ i ∈ s, blw cover k i '' K i := by
  classical
  intro A _hA
  obtain ⟨j, hj⟩ := exists_nat_gt A
  let K : Set (ball (0 : Qa ℝ (Fin n)) 1) :=
    {x | ‖(x : Qa ℝ (Fin n))‖ ≤ 1 / 2}
  have hK : Ql K := by
    rw [Subtype.isCompact_iff]
    have himage : Subtype.val '' K = closedBall (0 : Qa ℝ (Fin n)) (1 / 2) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_closedBall_zero_iff.mpr hy
      · intro hx
        refine ⟨⟨x, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num))⟩,
          mem_closedBall_zero_iff.mp hx, rfl⟩
    rw [himage]
    exact isCompact_closedBall _ _
  let s := Finset.univ.image (fun l : Fin (N j + 1) => Nat.pair j l)
  refine ⟨s, fun _ => K, fun _ _ => hK, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk
  intro y hy
  have hy' : y ∈ ((S.flow k).flow.metric 0).ball (S.flow k).base ((j : ℝ) + 1) := by
    have h := (ball_subset_ball (show A ≤ (j : ℝ) + 1 by linarith)) hy
    rw [d5.dDV] at h
    exact h
  obtain ⟨l, x, hx, hxy⟩ := mem_iUnion.mp ((cover k j hk).idL (hρ j) hy')
  refine mem_iUnion.mpr ⟨Nat.pair j l, mem_iUnion.mpr ⟨Finset.mem_image.mpr
    ⟨l, Finset.mem_univ _, rfl⟩, ?_⟩⟩
  refine ⟨x, hx, ?_⟩
  rw [qkn cover k j hk l]
  exact hxy
end PoincareMT.axo
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def u0e
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow}
    (aNP : cRb D.flow W)
    (B : aGH.{u})
    (c0F : eOr.{u})
    (G40 : d7E.{u})
    {K : aO9 D} (C : aRf D K)
    (hC : eOs G40 D C)
    (T : ℝ) (hT : T ∈ D.flow.vO) (x : (D.flow.slice T).carrier)
    (H : aUv D W (aNP.cAs T hT x) K C) :
    fMX D W aNP B T hT where
  fMZ := x
  K := K
  C := C
  H := H
  A := Classical.choice (c0F.transport B G40 D W aNP C hC T hT x H)
theorem u0f
    {M : Type u} [Qb M] [Qh M] [Qk M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M] [Qs M]
    {N : aPs (M := M)}
    (G : b5S N) :
    Qs (G.certificate.flow.slice 0).carrier := by
  exact
    (G.certificate.cH0.toHomeomorph.symm.toHomotopyEquiv).simplyConnectedSpace
set_option linter.style.haveILetI false in
theorem u0g
    {M : Type u} [Qb M] [Qh M] [Qk M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M] [Qs M]
    {N : aPs (M := M)}
    (G : b5S N) :
    ∀ x : (G.certificate.flow.slice 0).carrier,
      jzH
        (FundamentalGroup (G.certificate.flow.slice 0).carrier x) := by
  letI : Qs (G.certificate.flow.slice 0).carrier :=
    u0f G
  exact u0h
theorem u0i
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow}
    (aNP : cRb D.flow W)
    (S : aPQ.{u}) (B : aGH.{u})
    (initial : bWU S aNP.dBm (D.flow.metric 0))
    (ag7 : b5R.{u} S.quotient) (aoN : aLi.{u})
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (c0F : eOr.{u})
    (G40 : d7E.{u})
    {K : aO9 D} (C : aRf D K)
    (hC : eOs G40 D C)
    (mK : dBo D.flow Set.univ)
    (hscalar : esu D.flow Set.univ)
    (inputs : ∀ (T : ℝ) (hT : T ∈ D.flow.vO) (x : (D.flow.slice T).carrier),
      aUv D W (aNP.cAs T hT x) K C) :
    Nonempty (dBl D W aNP) := by
  refine ⟨{
    esp := S
    ff0 := B
    initial := initial
    ag7 := ag7
    aoN := aoN
    ari := ari
    aPI := aPI
    bAs := bAs
    ljN := mK
    clO := hscalar
    oL1 := ?_ }⟩
  intro T hT
  obtain ⟨n, points, hcover⟩ := u0j aNP T hT
  exact ⟨n, fun i => u0e aNP B c0F G40 C hC T hT
    (points i) (inputs T hT (points i)), hcover⟩
theorem uZ9
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow}
    (aNP : cRb D.flow W)
    (bWT : eOq.{u})
    (initial : bWU (Classical.choose bWT)
      aNP.dBm (D.flow.metric 0))
    (ag7 : b5R.{u} (Classical.choose bWT).quotient)
    (aoN : aLi.{u})
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (c0F : eOr.{u})
    (G40 : d7E.{u})
    {K : aO9 D}
    (C : aRf D K)
    (hC : eOs G40 D C)
    (mK : dBo D.flow Set.univ)
    (hscalar : esu D.flow Set.univ)
    (inputs : ∀ (T : ℝ) (hT : T ∈ D.flow.vO)
      (x : (D.flow.slice T).carrier),
      aUv D W
        (aNP.cAs T hT x) K C) :
    Nonempty (dBl D W aNP) := by
  exact u0i aNP (Classical.choose bWT)
    (Classical.choice (oL4 bWT)) initial ag7 aoN
    ari aPI bAs c0F G40 C hC mK hscalar inputs
def uZR
    {M : Type u} [Qb M] [Qh M] [Qk M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M] [Qs M]
    {N : aPs (M := M)}
    (G : b5S N)
    (L : bIG G.certificate.flow)
    (P : dBn (cHZ G).flow L)
    (Q : dBl (cHZ G) P.witness P.aNP) :
    jzA N G where
  g₀ := G.certificate.flow.n5
  D := cHZ G
  gwT := rfl
  W := P.witness
  aNP := P.aNP
  icC := isConnected_univ
  jzG := u0g G
  continuation := Q
end PoincareMT
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology NNReal ENNReal Manifold ContDiff Bundle
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X}
theorem wtO
    (hc : ap7 p) (α β : awm p)
    (hab : bMr α β = 2) {L : ℝ} (hL : 0 < L) :
    dist (ai6 α L) (ai6 β L) = 2 * L := by
  have nW := pkr hc α β hL
  rw [hab] at nW
  have tW := dist_triangle (ai6 α L) p (ai6 β L)
  have hd (γ : awm p) : dist p (ai6 γ L) = L := by
    simpa only [b6D, zero_sub, abs_neg, abs_of_pos hL] using
      cm4 γ (s := 0) le_rfl hL.le
  rw [dist_comm (ai6 α L) p, hd α, hd β] at tW
  have jG : 2 * L ≤ dist (ai6 α L) (ai6 β L) :=
    (le_div_iff₀ hL).mp nW
  linarith
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qm M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem wtP
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    (x m y z : M) {L : ℝ} (hL : 0 < L)
    (hxm : g.edist x m = ENNReal.ofReal L)
    (hmy : g.edist m y = ENNReal.ofReal L)
    (hxy : g.edist x y = ENNReal.ofReal (2 * L)) :
    (g.edist z x).toReal ^ 2 + (g.edist z y).toReal ^ 2 ≤
      2 * (g.edist z m).toReal ^ 2 + 2 * L ^ 2 := by
  obtain ⟨γ, hγ, hγ0, hγL, wtQ, oM, hmin⟩ :=
    g.lHT hc (by linarith : 0 < 2 * L)
      (show L ∈ Icc (0 : ℝ) (2 * L) from ⟨hL.le, by linarith⟩)
      hxm (by simpa only [show 2 * L - L = L by ring] using hmy) hxy
  have aUd := g.glQ D hc hsec z hγ oM hmin
  have hh := aUd.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) (2 * L) by constructor <;> linarith)
    (show 2 * L ∈ Icc (0 : ℝ) (2 * L) by constructor <;> linarith)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, show (1 / 2 : ℝ) * (2 * L) = L by ring,
    hγ0, hγL, wtQ, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at hh
  nlinarith [hh]
theorem wtR
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    ∀ α β ζ : awm p, bMr α β = 2 →
      bMr α ζ ^ 2 + bMr β ζ ^ 2 ≤ 4 := by
  let := g.toMetricSpace
  let hc := g.a4u D hcomplete hsec p
  intro α β ζ hab
  apply le_of_tendsto
    (((evG hc α ζ).pow 2).add
      ((evG hc β ζ).pow 2))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hd (γ : awm p) : dist p (ai6 γ L) = L := by
    simpa only [b6D, zero_sub, abs_neg, abs_of_pos hL] using
      cm4 γ (s := 0) le_rfl hL.le
  have c2i := wtO hc α β hab hL
  have h := g.wtP D hcomplete hsec
    (ai6 α L) p (ai6 β L) (ai6 ζ L) hL
    (by change EDist.edist (ai6 α L) p = _; rw [edist_dist, dist_comm, hd])
    (by change EDist.edist p (ai6 β L) = _; rw [edist_dist, hd])
    (by change EDist.edist (ai6 α L) (ai6 β L) = _; rw [edist_dist, c2i])
  change dist (ai6 ζ L) (ai6 α L) ^ 2 +
    dist (ai6 ζ L) (ai6 β L) ^ 2 ≤
      2 * dist (ai6 ζ L) p ^ 2 + 2 * L ^ 2 at h
  rw [dist_comm (ai6 ζ L) (ai6 α L),
    dist_comm (ai6 ζ L) (ai6 β L),
    dist_comm (ai6 ζ L) p, hd ζ] at h
  rw [div_pow, div_pow, ← add_div]
  apply (div_le_iff₀ (sq_pos_of_pos hL)).2
  nlinarith [h]
theorem wtS
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∀ x y z : a3f p hc, dist x y = 2 →
      dist x z ^ 2 + dist y z ^ 2 ≤ 4 := by
  let := g.toMetricSpace
  let hc := g.a4u D hcomplete hsec p
  dsimp only
  intro x y z hxy
  obtain ⟨α, rfl⟩ := dTB hc x
  obtain ⟨β, rfl⟩ := dTB hc y
  obtain ⟨ζ, rfl⟩ := dTB hc z
  simp only [gDV] at hxy ⊢
  exact g.wtR D hcomplete hsec p α β ζ hxy
theorem pjJ
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∀ x y z : at4 p hc, dist x y = 2 →
      dist x z ^ 2 + dist y z ^ 2 ≤ 4 := by
  let := g.toMetricSpace
  let hc := g.a4u D hcomplete hsec p
  dsimp only
  intro x y z hxy
  let e := lIr hc
  simpa only [e.symm.isometry.dist_eq] using
    g.wtS D hcomplete hsec p
      (e.symm x) (e.symm y) (e.symm z) (by simpa only [e.symm.isometry.dist_eq] using hxy)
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
theorem vNo : o3g n M := by
  intro T hT F hbound
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨gT, _, _, qO⟩ :=
    bY.Local.vNp hT F hC
  obtain ⟨δ, hδ, R, hR⟩ := o3e gT
  obtain ⟨G, hG⟩ := bY.Local.vNq hδ R T
  have hGT : G.metric T = gT := by rw [hG T, sub_self, hR]
  obtain ⟨H, hHF, _⟩ :=
    bY.Local.o3h hT hδ F G (by
      intro x0
      dsimp only
      intro q K hK hKU i j
      rw [hGT]
      exact (qO (T / 2) (by linarith) (by linarith) x0 q K hK hKU).2 i j)
  exact ⟨T + δ, by linarith, H, hHF⟩
theorem gAR : a6O n M := by
  exact ⟨o3e, vNm, vNo⟩
end PoincareMT
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
section Derivative
variable {E : Type*} [Qe E] [Qj ℝ E]
noncomputable local instance yXy : Qe (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXz : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afqf : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXA : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
end Derivative
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable local instance yXC : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXD : Qj ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance yXE :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yXF :
    Qj ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem a5H {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (s : ℝ) (v w : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y) v w =
      (F.metric (T - s ^ 2)).inner y (oX x v y) (oX x w y) := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  unfold ac9
  rw [(extChartAt (𝓡 n) x).left_inv hy']
  exact cCW _ hy v w
theorem iD1 (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) :
    Qv (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun p ↦ g.inner p (oX x v p) (oX x w p)) y := by
  let : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qa ℝ (Fin n))
      (Qg (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  exact ((aXO x v y hy).contMDiffAt
    ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).inner_bundle
      ((aXO x w y hy).contMDiffAt
        ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy))
set_option maxHeartbeats 800000 in
theorem fpQ {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) (z v w : Qa ℝ (Fin n)) :
    aAB (ac9 F T x) (s, extChartAt (𝓡 n) x y) z v w =
      mvfderiv (𝓡 n) (fun p ↦ (F.metric (T - s ^ 2)).inner p
        (oX x v p) (oX x w p)) y (oX x z y) := by
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hd := bPA (aTO F T x) _
    (bhO F T x) ⟨cUd ht, htarget⟩
  have heval := (hd.clm_apply (hasFDerivAt_const v (e y))).clm_apply
    (hasFDerivAt_const w (e y))
  have eea := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A z) heval.fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at eea
  let f : M → ℝ := fun p ↦ (F.metric (T - s ^ 2)).inner p
    (oX x v p) (oX x w p)
  have heq : (fun q ↦ ac9 F T x (s, q) v w) =ᶠ[𝓝 (e y)] f ∘ e.symm := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget] with q hq
    have hq' : e.symm q ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hq
    exact cCW (F.metric (T - s ^ 2)) hq' v w
  calc
    _ = fderiv ℝ (fun q ↦ ac9 F T x (s, q) v w) (e y) z := eea.symm
    _ = fderiv ℝ (f ∘ e.symm) (e y) z :=
      congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A z) (heq.fderiv_eq (𝕜 := ℝ))
    _ = _ := dGg hy f
      ((iD1 _ hy v w).mdifferentiableAt (by simp)) z
set_option maxHeartbeats 800000 in
theorem f1l {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    (aoS : Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (ht : T - s ^ 2 ∈ interior J) (w : Qa ℝ (Fin n)) :
    aAB (ay9 F T x) (s, extChartAt (𝓡 n) x y) w =
      2 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF y
        (oX x w y) := by
  let e := extChartAt (𝓡 n) x
  let f := (F.connection (T - s ^ 2)).aF
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hf : Qv (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f y :=
    (F.connection (T - s ^ 2)).atH.contMDiffAt
  have hinv : Qv (𝓡 n) (𝓡 n) ∞ e.symm (e y) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x _ htarget).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget)
  have hf' : Qv (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (e.symm (e y)) := by
    rwa [e.left_inv hy']
  have hc : DifferentiableAt ℝ (f ∘ e.symm) (e y) :=
    (hf'.comp (e y) hinv).contDiffAt.differentiableAt (by simp)
  have hd := bPA (aTO F T x) _
    (cKA F T aoS x) ⟨cUd ht, htarget⟩
  have heq := hd.unique (hc.hasFDerivAt.const_mul (2 * s ^ 2))
  have h := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A w) heq
  change aAB (ay9 F T x) (s, e y) w =
    2 * s ^ 2 * mvfderiv (𝓡 n) f y (oX x w y)
  calc
    _ = 2 * s ^ 2 * fderiv ℝ (f ∘ e.symm) (e y) w := by
      simpa only [smul_apply, smul_eq_mul] using h
    _ = _ := congrArg (fun a : ℝ ↦ 2 * s ^ 2 * a)
      (dGg hy f (hf.mdifferentiableAt (by simp)) w)
end PoincareMT.aaE.Variation.Geometry
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def aaf (p : M) (v : E) :
    (x : M) → Qg (𝓡 n) x :=
  VectorField.mpullback (𝓡 n) (𝓡 n) (chartAt E p) (fun _ ↦ v)
theorem biP (p : M) (v : E) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (aaf p v))
      (chartAt E p).source := by
  have hV : Qt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : E ↦ (⟨y, v⟩ : Qq (𝓡 n) E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : E ↦ v)).mpr contDiff_const
  intro x hx
  have hc : Qv (𝓡 n) (𝓡 n) ∞ (chartAt E p) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hx)
  have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) x).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hx, rfl⟩
  exact ((hV _).mpullback_vectorField_preimage hc hi (by simp)).contMDiffWithinAt
theorem aUn (p : M) (v : E) (y : E)
    (hy : y ∈ (chartAt E p).target) :
    aaf p v ((chartAt E p).symm y) =
      mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v := by
  let e := chartAt E p
  have hi : (mfderiv (𝓡 n) (𝓡 n) e (e.symm y)).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv (e.map_target hy), rfl⟩
  have hcomp := congrArg (fun L : E →L[ℝ] E ↦ L v)
    ((mdifferentiable_chart (I := 𝓡 n) p).comp_symm_deriv hy)
  change (mfderiv (𝓡 n) (𝓡 n) e (e.symm y)).inverse v = _
  change (mfderiv (𝓡 n) (𝓡 n) e (e.symm y))
    ((mfderiv (𝓡 n) (𝓡 n) e.symm y) v) = v at hcomp
  calc
    _ = (mfderiv (𝓡 n) (𝓡 n) e (e.symm y)).inverse
        ((mfderiv (𝓡 n) (𝓡 n) e (e.symm y))
          ((mfderiv (𝓡 n) (𝓡 n) e.symm y) v)) := congrArg _ hcomp.symm
    _ = _ := hi.inverse_apply_self _
set_option backward.isDefEq.respectTransparency false in
theorem cZw (p : M) (v w : E) (x : M)
    (hx : x ∈ (chartAt E p).source) :
    VectorField.mlieBracket (𝓡 n) (aaf p v) (aaf p w) x = 0 := by
  have horder : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  letI : Qd (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) horder
  have hV (a : E) : Qt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : E ↦ (⟨y, a⟩ : Qq (𝓡 n) E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : E ↦ a)).mpr contDiff_const
  have hc : Qv (𝓡 n) (𝓡 n) ∞ (chartAt E p) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hx)
  have h := VectorField.mpullback_mlieBracket
    ((hV v _).mdifferentiableAt (by simp)) ((hV w _).mdifferentiableAt (by simp))
    hc horder
  have hz : VectorField.mlieBracket (𝓡 n) (fun _ : E ↦ v) (fun _ : E ↦ w) = 0 := by
    change VectorField.mlieBracketWithin (𝓘(ℝ, E)) (fun _ : E ↦ v)
      (fun _ : E ↦ w) Set.univ = 0
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    ext y
    simp [VectorField.lieBracketWithin]
  change VectorField.mlieBracket (𝓡 n)
    (VectorField.mpullback (𝓡 n) (𝓡 n) (chartAt E p) (fun _ ↦ v))
    (VectorField.mpullback (𝓡 n) (𝓡 n) (chartAt E p) (fun _ ↦ w)) x = 0
  rw [← h, hz, VectorField.mpullback_zero]
  rfl
theorem fcA (p : M) (f : M → ℝ) (y v : E)
    (hy : y ∈ (chartAt E p).target)
    (hf : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) f ((chartAt E p).symm y)) :
    mvfderiv (𝓡 n) f ((chartAt E p).symm y)
        (aaf p v ((chartAt E p).symm y)) =
      fderiv ℝ (fun z ↦ f ((chartAt E p).symm z)) y v := by
  rw [aUn p v y hy]
  have h := mfderiv_comp y hf
    ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun L ↦ L v) h).symm
theorem bms (p x : M) (v : Qg (𝓡 n) x)
    (hx : x ∈ (chartAt E p).source) :
    aaf p (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) x v) x = v := by
  have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) x).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hx, rfl⟩
  exact hi.inverse_apply_self v
end PoincareMT.aaE.Variation.Geometry
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
noncomputable def bGz (p : M) (q : Qq (𝓡 n) M) : V × V :=
  ((chartAt V p) q.proj, (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) q.proj) q.2)
theorem hP9 (p : M) :
    Qn (bGz (n := n) p)
      {q : Qq (𝓡 n) M | q.proj ∈ (chartAt V p).source} := by
  have hc : Qf (𝓡 n) (𝓡 n) ∞ (chartAt V p) (chartAt V p).source :=
    contMDiffOn_chart
  have ht := hc.continuousOn_tangentMapWithin (by simp)
    (chartAt V p).open_source.uniqueMDiffOn
  have h := (tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous.comp_continuousOn ht
  apply h.congr
  intro q hq
  change ((chartAt V p) q.proj, (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) q.proj) q.2) =
    ((chartAt V p) q.proj,
      (mfderivWithin (𝓡 n) (𝓡 n) (chartAt V p) (chartAt V p).source q.proj) q.2)
  rw [mfderivWithin_of_isOpen (chartAt V p).open_source hq]
theorem eLQ (p : M) (q : Qq (𝓡 n) M)
    (hq : q.proj ∈ (chartAt V p).source) :
    (⟨(chartAt V p).symm (bGz p q).1,
      (mfderiv (𝓡 n) (𝓡 n) (chartAt V p).symm (bGz p q).1)
        (bGz p q).2⟩ : Qq (𝓡 n) M) = q := by
  rcases q with ⟨x, v⟩
  apply Bundle.TotalSpace.ext ((chartAt V p).left_inv hq)
  apply heq_of_eq
  exact congrArg (fun L : Qg (𝓡 n) x →L[ℝ] Qg (𝓡 n) x ↦ L v)
    ((mdifferentiable_chart (I := 𝓡 n) p).symm_comp_deriv hq)
end PoincareMT.aaE.Variation.Geometry
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.aun
section mjg
variable {E H : Type*} [Qe E] [Qj ℝ E]
  [Qe H] [Qj ℝ H]
theorem fip {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → H) (hf : Qo ℝ ∞ f Ω) :
    Qo ℝ ∞ (aAB f) Ω := by
  exact (hf.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
end mjg
section Force
variable {E : Type*} [Qe E] [InnerProductSpace ℝ E] [CompleteSpace E]
noncomputable local instance : Qe (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem fQu :
    ContDiff ℝ ∞ (fun z : ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) × E ↦
      aQC z.1.1 z.1.2 z.2) := by
  have hD : ContDiff ℝ ∞
      (fun z : ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) × E ↦ z.1.1) :=
    contDiff_fst.fst
  have hDf := (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp hD
  have hDq := hDf.clm_apply contDiff_snd
  have f1C := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.contDiff.comp hDq
  have f1D := f1C.clm_apply contDiff_snd
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (((contDiff_const (c := (1 / 2 : ℝ))).smul f1D).add contDiff_fst.snd)
theorem fQt {X : Type*} [Qb X] {S : Set X}
    {DG : X → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {DV : X → E →L[ℝ] ℝ} {q : X → E}
    (hDG : Qn DG S) (hDV : Qn DV S) (hq : Qn q S) :
    Qn (fun s ↦ aQC (DG s) (DV s) (q s)) S := by
  have hDf := (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).continuous.comp_continuousOn hDG
  have hDq := hDf.clm_apply hq
  have f1C := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hDq
  have f1D := f1C.clm_apply hq
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (((continuousOn_const (c := (1 / 2 : ℝ))).smul f1D).add hDV)
end Force
universe uM
variable {n : ℕ} {M : Type uM} [MetricSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable local instance : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qj ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance :
    Qj ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable def f1E {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (s : ℝ) (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
  let v := Ring.inverse (aGl F T x (s, z.1)) z.2
  (v, aQC (aAB (ac9 F T x) (s, z.1))
    (aAB (ay9 F T x) (s, z.1)) v)
set_option maxHeartbeats 800000 in
theorem mjh {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    (aoS : Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)) (x : M) {a b : ℝ}
    (htime : ∀ s ∈ Icc a b, s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    Qo ℝ ∞ (Function.uncurry (f1E F T x))
      (Icc a b ×ˢ ((extChartAt (𝓡 n) x).target ×ˢ univ)) := by
  let Ω := Icc a b ×ˢ ((extChartAt (𝓡 n) x).target ×ˢ
    (univ : Set (Qa ℝ (Fin n))))
  let k := fun z : ℝ × (Qa ℝ (Fin n) × Qa ℝ (Fin n)) ↦ (z.1, z.2.1)
  have hk : Qo ℝ ∞ k Ω := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hmap : MapsTo k Ω (aVU F T x) :=
    fun z hz ↦ ⟨htime z.1 hz.1, hz.2.1⟩
  have hB := (iEM F T x).comp hk hmap
  have hv := hB.clm_apply contDiffOn_snd.snd
  have hDG := (fip (aTO F T x) _
    (bhO F T x)).comp hk hmap
  have hDV := (fip (aTO F T x) _
    (cKA F T aoS x)).comp hk hmap
  have hQ := (fQu (E := Qa ℝ (Fin n))).comp_contDiffOn
    ((hDG.prodMk hDV).prodMk hv)
  exact hv.prodMk hQ
set_option maxHeartbeats 1200000 in
theorem j1J {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    (aoS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)) {a b : ℝ} (hab : a < b)
    (x : M) (γ : ℝ → M) (hγ : ContinuousOn γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J))
    (w : aKq (EuclideanSpace ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (hmin : deB F T x a b γ w) :
    let u : ℝ → EuclideanSpace ℝ (Fin n) := extChartAt (𝓡 n) x ∘ γ
    ContDiffOn ℝ ∞ u (Icc a b) ∧ ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ aPc (ac9 F T x (r, u r)) (deriv u r))
        (aQC (aAB (ac9 F T x) (s, u s))
          (aAB (ay9 F T x) (s, u s)) (deriv u s)) s := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → EuclideanSpace ℝ (Fin n) := e ∘ γ
  let q := derivWithin u (Icc a b)
  have hreg : ContDiffOn ℝ 1 u (Icc a b) :=
    j2b F T aoS hab x γ hγ hsrc htime w hw hmin
  have hq : ContinuousOn q (Icc a b) :=
    hreg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by rfl)
  have hud (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt u (q s) (Icc a b) s :=
    ((hreg.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hwq : (w : ℝ → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)] q := by
    filter_upwards [mb7 hab.le u w hw,
      ae_restrict_mem measurableSet_Icc] with s hs hmem
    exact (hs.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hmem)).symm
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hpair : ContinuousOn (fun s ↦ (s, u s)) (Icc a b) :=
    continuousOn_id.prodMk hreg.continuousOn
  have hdom : MapsTo (fun s ↦ (s, u s)) (Icc a b) (aVU F T x) :=
    fun s hs ↦ ⟨htime s hs, e.map_source (aG9 hs)⟩
  let G := fun s ↦ ac9 F T x (s, u s)
  let DG := fun s ↦ aAB (ac9 F T x) (s, u s)
  let DV := fun s ↦ aAB (ay9 F T x) (s, u s)
  let P := fun s ↦ aPc (G s) (q s)
  let Q := fun s ↦ aQC (DG s) (DV s) (q s)
  have hG : ContinuousOn G (Icc a b) :=
    (bhO F T x).continuousOn.comp hpair hdom
  have hDG : ContinuousOn DG (Icc a b) :=
    (cT5 (aTO F T x) _
      (bhO F T x)).comp hpair hdom
  have hDV : ContinuousOn DV (Icc a b) :=
    (cT5 (aTO F T x) _
      (cKA F T aoS x)).comp hpair hdom
  have hP : ContinuousOn P (Icc a b) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hG.clm_apply hq)
  have hQ : ContinuousOn Q (Icc a b) :=
    fQt hDG hDV hq
  have bLk : IntervalIntegrable P volume a b := hP.intervalIntegrable_of_Icc hab.le
  have bCh : IntervalIntegrable Q volume a b := hQ.intervalIntegrable_of_Icc hab.le
  have aaj : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • P s) =
        -(∫ s in a..b, φ s • Q s) := by
    intro φ hφ _ hsupp
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha ↦ (lt_irrefl a) (hsupp ha).1)
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb ↦ (lt_irrefl b) (hsupp hb).2)
    apply gAi P Q bLk bCh φ hφ
    intro z
    have a8G := iEN F T aoS hab x γ hγ hsrc htime w hw hmin
      (fun s ↦ φ s • z) (fun s ↦ deriv φ s • z)
      (hφ.continuous.continuousOn.smul continuousOn_const)
      ((hφ.continuous_deriv (by simp)).continuousOn.smul continuousOn_const)
      (fun s _ ↦ ((hφ.differentiable (by simp)) s).hasDerivAt.smul_const z)
      (by simp only [hφa, zero_smul]) (by simp only [hφb, zero_smul])
    calc
      _ = ∫ s in a..b, DG s (φ s • z) (q s) (q s) / 2 +
          G s (q s) (deriv φ s • z) + DV s (φ s • z) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only [P, Q]
        rw [dbM, dbN]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      _ = ∫ s in a..b, DG s (φ s • z) (w s) (w s) / 2 +
          G s (w s) (deriv φ s • z) + DV s (φ s • z) := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hab.le]
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hwq] with s hs
        rw [hs]
      _ = 0 := a8G
  obtain ⟨c, hc⟩ := eNe hab P Q bLk bCh aaj
  have hpc : ∀ s ∈ Icc a b, P s = c + ∫ r in a..s, Q r := by
    apply Measure.eqOn_Icc_of_ae_eq volume hab.ne hc hP
    have h := intervalIntegral.continuousOn_primitive_interval' bCh left_mem_uIcc
    rw [uIcc_of_le hab.le] at h
    exact continuousOn_const.add h
  have hca : c = P a := by
    simpa only [intervalIntegral.integral_same, add_zero] using (hpc a ⟨le_rfl, hab.le⟩).symm
  have ii7 (s : ℝ) (hs : s ∈ Icc a b) : P s = P a + ∫ r in a..s, Q r := by
    rw [hpc s hs, hca]
  obtain ⟨hPd, _⟩ := erq hab P Q hQ ii7
  have hinv (s : ℝ) (hs : s ∈ Icc a b) :
      Ring.inverse (aGl F T x (s, u s)) (P s) = q s :=
    cyC _ (f1F F T x (hdom hs)) (q s)
  have zW (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun r ↦ (u r, P r))
        (f1E F T x s (u s, P s)) (Icc a b) s := by
    simpa only [f1E, hinv s hs] using (hud s hs).prodMk (hPd s hs)
  have iD0 : MapsTo (fun s ↦ (u s, P s)) (Icc a b)
      ((extChartAt (𝓡 n) x).target ×ˢ univ) :=
    fun s hs ↦ ⟨(hdom hs).2, mem_univ _⟩
  have gIw := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
    (mjh F T aoS x htime) zW iD0
  refine ⟨gIw.fst, ?_⟩
  intro s hs
  have hqs : q s = deriv u s := derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  have heq : (fun r ↦ aPc (G r) (deriv u r)) =ᶠ[𝓝 s] P := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    dsimp only [P, q]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  have hd := ((hPd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq heq
  simpa only [Q, hqs] using hd
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.je
theorem xED
    {F : kW.{u}} {origin scale c d : ℝ}
    {U V : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (f : rJ F (F.slice origin) origin scale (Icc 0 d) V)
    (hc : 0 < c) (hcd : c < d) (y : (F.slice origin).carrier)
    (hyU : y ∈ U) (hyV : y ∈ V)
    (z5 : ∀ h x, x ∈ V → HEq (f.forward 0 h x) x) :
    ¬ dcM F e (origin + c / scale) := by
  let inner := f.restrict (Ico_subset_Icc_self : Ico 0 d ⊆ Icc 0 d)
    ordConnected_Ico (inter_subset_left : V ∩ U ⊆ V)
  exact rH.lL0 e inner hc hcd
    inter_subset_right ⟨y, hyV, hyU⟩ (fun h x hx => z5 _ x hx.1)
theorem iwm
    {F : kW.{u}} {t A : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (hA : F.n5.s9.radius + 5 < A) :
    ((F.event t hT).caps i).carrier ⊆
      (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) := by
  have agt : 0 < A := by linarith [F.n5.s9.radius_pos]
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  intro y hy
  have o9 := ((F.event t hT).caps i).bTI hy
  change (F.metric t).edist ((F.event t hT).caps i).tip y <
    ENNReal.ofReal (A * F.parameters.h t)
  apply o9.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos agt hh)).mpr
  nlinarith
theorem lXO
    {F : kW.{u}} (O : adG F)
    {t A eta theta : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (hA : F.n5.s9.radius + 5 < A)
    (V : Set (F.slice t).carrier)
    (f : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
      (Icc 0 ((O.H - t) / (F.parameters.h t) ^ 2)) V)
    (z5 : ∀ h x, x ∈ V → HEq (f.forward 0 h x) x)
    (y : (F.slice t).carrier) (hyV : y ∈ V)
    (bqO : y ∈ ((F.event t hT).caps i).carrier)
    (aSc : bJn F O t hT i A eta theta) :
    ∃ e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
        (Ico 0 (bXI t O.H (F.parameters.h t) theta))
        ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)),
      ∃ initial : asT F t hT i A,
        atT F O.anT A eta e initial.chart ∧
        ∀ h x, x ∈ (F.metric t).ball ((F.event t hT).caps i).tip
          (A * F.parameters.h t) → HEq (e.forward 0 h x) x := by
  rcases aSc with fO |
    ⟨top, cCu, _hTop, htop, e, _initial, _comparison, _based, ecC⟩
  · exact fO
  · have hh : 0 < F.parameters.h t :=
      F.parameters.h_pos t (F.ao7 (F.aiI hT))
    have hsq : 0 < (F.parameters.h t) ^ 2 := sq_pos_of_pos hh
    have hc : 0 < (top - t) / (F.parameters.h t) ^ 2 :=
      div_pos (sub_pos.mpr cCu) hsq
    have hcd : (top - t) / (F.parameters.h t) ^ 2 <
        (O.H - t) / (F.parameters.h t) ^ 2 :=
      (div_lt_div_iff_of_pos_right hsq).mpr
        (sub_lt_sub_right (htop.trans_le (min_le_left _ _)) t)
    have lB : t + ((top - t) / (F.parameters.h t) ^ 2) /
        ((F.parameters.h t)⁻¹ ^ 2) = top := by
      rw [dTP, div_mul_cancel₀ _ hsq.ne']
      ring
    have hnot := xED e f hc hcd y
      (iwm hT i hA bqO) hyV z5
    rw [lB] at hnot
    exact (hnot ecC).elim
end PoincareMT.je
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open M36 rH M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xAV (P : kD.{u})
    {zeta R K rho a b : ℝ} (axi : 0 < zeta) (dE7 : zeta ≤ 1 / 8)
    (hK : 0 < K) (jD : 0 < rho) (atx : 2 * rho < R) (ha : 0 < a) (hb : 0 ≤ b)
    (m : ℕ) :
    ∃ C L : ℝ, 0 < C ∧ 0 ≤ L ∧
      ∀ {M : Type u} [Qb M] [Qc E M]
      [Qd (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-(5 * zeta)) 0))
        (dQ : Qu (𝓡 3) (𝓡 3) E M ∞),
      dQ.source = Metric.ball 0 R →
      (∀ s ∈ Icc (-(5 * zeta)) 0, ∀ y ∈ dQ '' Metric.ball 0 R,
        (F.connection s).iQ y ≤ K) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
        a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 dQ x v v ∧
          (F.metric 0).c7 dQ x v v ≤ b * ‖v‖ ^ 2) →
      ∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ 1 / 2 → m ≤ ⌊epsilon⁻¹⌋₊ →
      ∀ (B : ℝ → abl) (z : e8),
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      (∀ s ∈ Ioc (-zeta) 0, acF epsilon (-1 + zeta + s) (B s)) →
      (∀ s ∈ Ioc (-zeta) 0,
        (F.metric s).c7 dQ =ᶠ[𝓝 (0 : E)] amj (B s) z.1 z.2) →
      ∀ {omega : ℝ}, 0 ≤ omega → omega ≤ zeta / 2 →
      ∀ s ∈ Icc (-zeta - omega) (-zeta),
        ‖iteratedFDeriv ℝ m ((F.metric s).c7 dQ) (0 : E) -
          iteratedFDeriv ℝ m (apG (-1 + zeta + s)) (0 : E)‖ ≤
            C * epsilon + L * omega := by
  classical
  choose Z hZ jT8 using xAW
  have kB : 0 < 5 * zeta := by positivity
  obtain ⟨lYS, pJx, aYI⟩ := xAX P kB hK
    jD atx ha hb Z m
  obtain ⟨C, hC, yJ⟩ := gHI m
  obtain ⟨_Zmodel, iwB, _hZmodel, lYT, _hmodel, pJy⟩ :=
    pJz m
  refine ⟨C, lYS + iwB, hC, add_nonneg pJx lYT, ?_⟩
  intro M _ _ _ _ _ F dQ hsource kq yP epsilon hepsilon cQ horder
    B z hz lZ hcoeff omega a5f iwC s hs
  let raw := fun t : ℝ => -1 + zeta + t
  let f := fun t => iteratedFDeriv ℝ m ((F.metric t).c7 dQ) (0 : E)
  let model := fun t => iteratedFDeriv ℝ m (apG t) (0 : E)
  have hzero : (0 : ℝ) ∈ Ioc (-zeta) 0 := ⟨by linarith only [axi], le_rfl⟩
  have htime (t : ℝ) (ht : t ∈ Ioc (-zeta) 0) : raw t ∈ Icc (-1 : ℝ) 0 := by
    dsimp only [raw]
    constructor <;> linarith only [ht.1, ht.2, dE7]
  have qO (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j ((F.metric 0).c7 dQ) (0 : E)‖ ≤ Z j := by
    rw [((hcoeff 0 hzero).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact jT8 j hepsilon cQ (htime 0 hzero) (lZ 0 hzero)
      (hj.trans horder) z hz
  have xAY := aYI F dQ hsource kq yP 0
    (Metric.mem_closedBall_self jD.le) qO
  have xAZ : LipschitzWith ⟨iwB, lYT⟩ model :=
    LipschitzWith.of_dist_le_mul fun u v => by
      change dist (model u) (model v) ≤ iwB * dist u v
      rw [dist_eq_norm, Real.dist_eq]
      exact pJy u v
  have hR : 0 < R := by linarith only [jD, atx]
  have hsmooth : Qf (𝓡 3) (𝓡 3) ∞ dQ (Metric.ball 0 R) := by
    simpa only [hsource] using dQ.contMDiffOn
  have hf : Qo ℝ 1 f (Icc (-(5 * zeta)) 0) :=
    (rH.fUW (by linarith only [axi] : -(5 * zeta) < 0)
      F Metric.isOpen_ball hsmooth m (Metric.mem_ball_self hR)).of_le (by simp)
  have pJA : -zeta ∈ Ioo (-(5 * zeta)) 0 := by
    constructor <;> linarith only [axi]
  have hcont : ContinuousAt (fun t => ‖f t - model (raw t)‖) (-zeta) := by
    apply ((hf.contDiffAt (Icc_mem_nhds pJA.1 pJA.2)).continuousAt.sub
      (xAZ.continuous.continuousAt.comp (by fun_prop : ContinuousAt raw (-zeta)))).norm
  have xA0 (t : ℝ) (ht : t ∈ Ioc (-zeta) 0) :
      ‖f t - model (raw t)‖ ≤ C * epsilon := by
    have zL := yJ hepsilon (htime t ht) (lZ t ht) horder z hz
    have hB := gFb (lZ t ht) z hz
    have hM := (b2f (raw t)).contDiffAt (x := (0 : E))
    rw [fun_iteratedFDeriv_sub_apply (hB.of_le (by exact_mod_cast le_top))
      (hM.of_le (by exact_mod_cast le_top))] at zL
    dsimp only [f, model]
    rw [((hcoeff t ht).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    exact zL
  have axB : ‖f (-zeta) - model (raw (-zeta))‖ ≤ C * epsilon := by
    apply le_of_tendsto (x := 𝓝[>] (-zeta))
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (by linarith only [axi] : -zeta < 0)] with t ht
    exact xA0 t ⟨ht.1, ht.2.le⟩
  have xA1 : -zeta ∈ Icc (-(5 * zeta / 2)) 0 := by
    constructor <;> linarith only [axi]
  have xA2 : s ∈ Icc (-(5 * zeta / 2)) 0 := by
    constructor <;> linarith only [hs.1, hs.2, iwC, axi]
  have azo : |s - -zeta| ≤ omega := by
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, a5f]
  have an1 : ‖f s - f (-zeta)‖ ≤ lYS * omega :=
    (xAY (-zeta) xA1 s xA2).trans
      (mul_le_mul_of_nonneg_left azo pJx)
  have xA3 : ‖model (raw (-zeta)) - model (raw s)‖ ≤ iwB * omega := by
    have h := pJy (raw (-zeta)) (raw s)
    have hdiff : raw (-zeta) - raw s = -(s - -zeta) := by dsimp only [raw]; ring
    rw [hdiff, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left azo lYT)
  change ‖f s - model (raw s)‖ ≤ _
  calc
    _ ≤ ‖f s - f (-zeta)‖ + ‖f (-zeta) - model (raw s)‖ := by
      rw [show f s - model (raw s) = (f s - f (-zeta)) + (f (-zeta) - model (raw s)) by abel]
      exact norm_add_le _ _
    _ ≤ ‖f s - f (-zeta)‖ +
        (‖f (-zeta) - model (raw (-zeta))‖ + ‖model (raw (-zeta)) - model (raw s)‖) := by
      apply add_le_add le_rfl
      rw [show f (-zeta) - model (raw s) =
        (f (-zeta) - model (raw (-zeta))) + (model (raw (-zeta)) - model (raw s)) by abel]
      exact norm_add_le _ _
    _ ≤ lYS * omega + (C * epsilon + iwB * omega) :=
      add_le_add an1 (add_le_add axB xA3)
    _ = _ := by ring
end PoincareMT.je
end
section
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.Proofs.je
open M36 rH aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
noncomputable local instance afee (n : ℕ) :
    Qe (aaT n) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afef (n : ℕ) :
    Qj ℝ (aaT n) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afeg (n : ℕ) :
    Qe (afh n) := Prod.normedAddCommGroup
noncomputable local instance afeh (n : ℕ) :
    Qj ℝ (afh n) := Prod.normedSpace
theorem xvQ
    (n : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : afh n, ‖J‖ ≤ H →
      (∀ v : E n, a * ‖v‖ ^ 2 ≤ J.1 v v) → |aFc J| ≤ C := by
  let : FiniteDimensional ℝ (aaT n) := by infer_instance
  let : FiniteDimensional ℝ (E n →L[ℝ] aaT n) := by infer_instance
  let : FiniteDimensional ℝ (E n →L[ℝ] E n →L[ℝ] aaT n) := by infer_instance
  let : FiniteDimensional ℝ (afh n) := by infer_instance
  let : ProperSpace (afh n) := FiniteDimensional.proper ℝ (afh n)
  let K : Set (afh n) :=
    {J | ‖J‖ ≤ H ∧ ∀ v : E n, a * ‖v‖ ^ 2 ≤ J.1 v v}
  have hK : Ql K := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · apply (isClosed_le continuous_norm continuous_const).inter
      change IsClosed {J : afh n | ∀ v : E n, a * ‖v‖ ^ 2 ≤ J.1 v v}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro v
      exact isClosed_le continuous_const
        ((continuous_fst.clm_apply continuous_const).clm_apply continuous_const)
    · exact isBounded_iff_forall_norm_le.mpr ⟨H, fun _ hJ => hJ.1⟩
  have hf : Qn (@aFc n) K := by
    intro J hJ
    have hi := aF4.bu6 ha hJ.2
    exact (ctD hi).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro J hJ hell
  exact (hC J ⟨hJ, hell⟩).trans (le_max_left _ _)
theorem xvR :
    ∃ C : ℝ, 0 < C ∧ ∀ {epsilon t : ℝ}, 0 < epsilon → epsilon ≤ 1 / 200 →
      t ∈ Icc (-1 : ℝ) 0 → ∀ {B : abl},
      acF epsilon t B → ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        |aFc (aax (amj B z.1 z.2) 0)| ≤ C := by
  obtain ⟨H, _hH, bpX⟩ := xvD
  obtain ⟨C, hC, hbound⟩ := xvQ 3
    (show 0 < (1 / 2 : ℝ) by norm_num) H
  refine ⟨C, hC, ?_⟩
  intro epsilon t hepsilon cQ ht B hB z hz
  exact hbound _ (bpX hepsilon cQ ht hB z hz)
    (pHC hepsilon cQ ht hB z hz)
theorem xvS :
    ∃ C : ℝ, 0 < C ∧ ∀ {epsilon t : ℝ}, 0 < epsilon → epsilon ≤ 1 / 200 →
      t ∈ Icc (-1 : ℝ) 0 → ∀ {B : abl},
      acF epsilon t B → ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ (g : RiemannianMetric 3 (E 3)) (D : aO g),
        g.jd =ᶠ[𝓝 0] amj B z.1 z.2 →
          |D.aF 0| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := xvR
  refine ⟨C, hC, ?_⟩
  intro epsilon t hepsilon cQ ht B hB z hz g D acP
  rw [← ev9 D, dnM acP]
  exact hbound hepsilon cQ ht hB z hz
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
namespace PoincareMT.je
open rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afjV :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afjW :
    Qj ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afjX :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afjY :
    Qj ℝ (afh 3) := Prod.normedSpace
def l2t (a : ℝ) :
    Set (afh 3 × (E × E)) :=
  {p | p.1 ∈ cS1 a p.2.1 p.2.2}
theorem xQF (a : ℝ) :
    IsOpen (l2t a) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨J, u, v⟩ hJ
  have acN : Qp (fun p : afh 3 × (E × E) =>
      bAU p.2.1 p.2.2 p.1) := by
    unfold bAU
    fun_prop
  have kq := lLP
    (continuousAt_fst (p := (J, (u, v)))) hJ.1
    continuousAt_snd.fst continuousAt_snd.snd
    continuousAt_snd.fst continuousAt_snd.snd
  have aby : 0 < aY3 J u v u v - a * bAU u v J :=
    sub_pos.mpr hJ.2.2
  filter_upwards [continuousAt_fst.eventually
    ((ebl 3).mem_nhds hJ.1),
    acN.continuousAt.eventually (lt_mem_nhds hJ.2.1),
    (kq.sub (continuousAt_const.mul acN.continuousAt)).eventually
      (lt_mem_nhds aby)] with p hinv hpos hbound
  exact ⟨hinv, hpos, sub_pos.mp hbound⟩
theorem xQk
    {X : Type*} [Qb X] {K : Set X} (hK : Ql K)
    {P : Set (E × E)} (hP : Ql P)
    (J0 : X → afh 3) (hJ0 : Qn J0 K) (a : ℝ)
    (aby : ∀ x ∈ K, ∀ p ∈ P,
      J0 x ∈ cS1 a p.1 p.2) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x ∈ K, ∀ p ∈ P,
      ∀ J : afh 3, ‖J - J0 x‖ ≤ delta →
        J ∈ cS1 a p.1 p.2 := by
  let L : Set (afh 3 × (E × E)) :=
    (fun p : X × (E × E) => (J0 p.1, p.2)) '' (K ×ˢ P)
  have hJ : Qn (fun p : X × (E × E) => J0 p.1) (K ×ˢ P) :=
    hJ0.comp continuousOn_fst (fun _ hp => hp.1)
  have hL : Ql L :=
    (hK.prod hP).image_of_continuousOn (hJ.prodMk continuousOn_snd)
  have hsub : L ⊆ l2t a := by
    rintro _ ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩
    exact aby x hx p hp
  obtain ⟨delta, hdelta, lU⟩ := hL.exists_cthickening_subset_open
    (xQF a) hsub
  refine ⟨delta, hdelta, ?_⟩
  intro x hx p hp J iJ
  change (J, p) ∈ l2t a
  apply lU
  apply Metric.mem_cthickening_of_dist_le (J, p) (J0 x, p) delta L
    (show (J0 x, p) ∈ L from ⟨(x, p), ⟨hx, hp⟩, rfl⟩)
  rw [dist_eq_norm]
  change max ‖J - J0 x‖ ‖p - p‖ ≤ delta
  simpa only [sub_self, norm_zero, max_eq_left (norm_nonneg _)] using iJ
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xLS
    {kappa r : ℝ} {V : ℝ≥0∞}
    (z9 : ∀ theta ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (kappa * theta ^ 9 * r ^ 3) ≤ V) :
    ENNReal.ofReal (kappa * r ^ 3) ≤ V :=
  xMM z9
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem alX.towI (P : alX.{u}) : aBn.{u} :=
  { m04 := P.m04
    m11 := P.m11
    m12 := P.m12
    m13 := P.m13
    m14 := P.m14
    m15 := P.m15
    dpz := P.dpz }
namespace Proofs.je
noncomputable def gHP (C : ℝ) : ℝ :=
  min wI.ixM (wI.fYw (max 1 C))
theorem pIv (C : ℝ) : 0 < gHP C :=
  lt_min wI.pM3
    (wI.pM4 (le_max_left _ _))
theorem xxT (P : alX.{u})
    {F : kW.{u}} {t rho s : ℝ} {x : (F.slice t).carrier}
    (ae8 : ajR F t x F.parameters.epsilon F.parameters.C)
    (mo : ¬ auT F t x)
    (jD : 0 < rho) (cll : rho ≤ 1 / 200)
    (tW : rho⁻¹ ^ 2 ≤ (F.connection t).aF x)
    (ab5 : aUJ (F.connection t) t)
    (hs : 0 < s) (hscalar : (F.connection t).aF x ≤ 9 * s⁻¹ ^ 2) :
    ENNReal.ofReal (gHP F.parameters.C * s ^ 3) ≤
      m7 (F.metric t) ((F.metric t).ball x s) := by
  rcases wI.pM5 ae8 mo with
    ⟨N, hx⟩ | ⟨N, _, hC, aeS, hx⟩
  · have dnX : N.b9.connection.aF N.b9.center ≤ 9 * s⁻¹ ^ 2 := by
      rw [N.a9U, hx]
      exact hscalar
    have jg := wI.l1f N.b9 hs dnX
    have z9 := wI.l1g N.b9 hs jg
    rw [hx] at z9
    rw [M15.auP]
    apply (ENNReal.ofReal_le_ofReal ?_).trans z9
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hs.le 3)
  · have dny : rho⁻¹ ^ 2 ≤ N.connection.aF x := by
      rw [aeS]
      exact tW
    have cQ : N.ajj x ≤ 1 / 200 :=
      (wI.l1h N hx jD dny).trans cll
    have l1i : aUJ N.connection t := by
      rw [aeS]
      exact ab5
    have dnX : N.connection.aF x ≤ 9 * s⁻¹ ^ 2 := by
      rw [aeS]
      exact hscalar
    have z9 := wI.l1j P.towI N hx
      (le_max_left 1 F.parameters.C) (hC.trans (le_max_right _ _)) hs
      l1i cQ dnX
    apply (ENNReal.ofReal_le_ofReal ?_).trans z9
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hs.le 3)
end Proofs.je
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pFB
    {ι : Type*} (S : ℕ → kW.{u}) (b t Q r : ℕ → ℝ)
    (hQ : ∀ k, 0 < Q k) (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤ Q k)
    {X : Type v} [Qb X] [Qc E X]
    [Qd (𝓡 3) ∞ X] [T2Space X]
    (g : RiemannianMetric 3 X) (D : aO g)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ)
    (phi : ∀ k, Qu (𝓡 3) (𝓡 3) X ((S k).slice (t k)).carrier ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qu (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i m K, Ql K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((ac3 ((S k).metric (t k)) (Q k) (hQ k)).c7
          (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 1 < D.aF x)
    {epsilon C : ℝ}
    (bm6 : ∀ k, (S k).parameters.epsilon = epsilon)
    (hC : ∀ k, (S k).parameters.C = C)
    (axr : ∀ k, apl (S k) (Ico 0 (b k)) (r k))
    (ivb : ∀ k, t k ∈ Ico 0 (b k))
    (ivc : ∀ k, t k ∈ (S k).vO) :
    ∀ᶠ k in atTop,
      (r k)⁻¹ ^ 2 ≤ ((S k).connection (t k)).aF (phi k x) ∧
      ajR (S k) (t k) (phi k x) epsilon C := by
  have jh : 0 < (D.aF x - 1) / 2 := by linarith
  have hscalar := gHl
    (fun k => ac3 ((S k).metric (t k)) (Q k) (hQ k))
    g D U hU hmono hcover phi hsource c aJM nQ x jh
  filter_upwards [hscalar] with k hk
  have zL := hk (asA ((S k).metric (t k))
    ((S k).connection (t k)) (Q k) (hQ k))
  rw [bnW] at zL
  have aiA : 1 ≤
      ((S k).connection (t k)).aF (phi k x) / Q k := by
    rw [div_eq_mul_inv, mul_comm]
    linarith [(abs_lt.mp zL).1]
  have aar : Q k ≤ ((S k).connection (t k)).aF (phi k x) := by
    simpa only [one_mul] using (le_div_iff₀ (hQ k)).mp aiA
  have ap3 := (hfloor k).trans aar
  refine ⟨ap3, ?_⟩
  simpa only [bm6 k, hC k] using
    axr k (t k) (ivb k) (ivc k) (phi k x) ap3
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M15
export PoincareMT.Generalized.asS (auP)
end PoincareMT.M15
namespace PoincareMT.Proofs.wI
noncomputable def jYD {K : agd}
    (p : afC K) : ℝ :=
  min ixM (fYw (max 1 p.setup.C))
theorem pZu {K : agd}
    (p : afC K) : 0 < jYD p :=
  lt_min pM3 (pM4 (le_max_left _ _))
theorem yk4 (P : aBn.{u})
    {K : agd} (p : afC K)
    {nO cutoff : ℝ} (aqL : 0 < nO)
    (akr : nO ≤ p.r ⟨p.i, Nat.lt_succ_self _⟩)
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O) (D : bcN F O)
    (tW : nO⁻¹ ^ 2 ≤ (F.connection D.time).aF D.center) :
    ENNReal.ofReal (jYD p * D.radius ^ 3) ≤
      m7 (F.metric D.time) ((F.metric D.time).ball D.center D.radius) := by
  have ae8 := inputs.canonical D.time D.agF D.vO D.center tW
  rcases pM5 ae8 D.gKh with
    ⟨N, hx⟩ | ⟨N, _, hC, aeS, hx⟩
  · have hscalar : N.b9.connection.aF N.b9.center ≤ 9 * D.radius⁻¹ ^ 2 := by
      rw [N.a9U, hx]
      exact D.pZl
    have jg := l1f N.b9 D.radius_pos hscalar
    have z9 := l1g N.b9 D.radius_pos jg
    rw [hx] at z9
    rw [M15.auP]
    apply le_trans (ENNReal.ofReal_le_ofReal _) z9
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg D.radius_pos.le 3)
  · have hB : N.aan ≤ max 1 p.setup.C := by
      rw [inputs.old.C_eq] at hC
      exact hC.trans (le_max_right _ _)
    have dny : nO⁻¹ ^ 2 ≤ N.connection.aF D.center := by
      rw [aeS]
      exact tW
    have cQ : N.ajj D.center ≤ 1 / 200 :=
      (l1h N hx aqL dny).trans
        ((akr.trans (p.bd5 _)).trans
          (p.setup.a3g.trans (min_le_left _ _)))
    have ab5 : aUJ N.connection D.time := by
      rw [aeS]
      exact inputs.amQ D.time D.vO
    have hscalar : N.connection.aF D.center ≤ 9 * D.radius⁻¹ ^ 2 := by
      rw [aeS]
      exact D.pZl
    have z9 := l1j P N hx (le_max_left 1 p.setup.C)
      hB D.radius_pos ab5 cQ hscalar
    apply le_trans (ENNReal.ofReal_le_ofReal _) z9
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg D.radius_pos.le 3)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (dFd)
end PoincareMT.M13
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem pMf
    {F : kW.{u}} {S : anL F.n5}
    {t : ℝ} {hT : t ∈ F.lG} [Nonempty (F.slice t).carrier]
    {i : Fin (F.event t hT).w6} {A eta mu : ℝ} {I : Set ℝ}
    {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ I) (hbase : ∀ y ∈ U, HEq (e.forward 0 hzero y) y)
    {s : ℝ} (hs : s ∈ I)
    (hbound : ∀ x ∈ F.n5.metric.ball 0 A, ∀ v : cZ,
      mu * a6Z e initial.chart 0 hzero x v v ≤
        a6Z e initial.chart s hs x v v)
    {y : (F.slice t).carrier} (hy : y ∈ U) (v : Qg (𝓡 3) y) :
    ((F.parameters.h t)⁻¹ ^ 2) * (mu * (F.metric t).inner y v v) ≤
      e.abL s hs y v v := by
  have hU : IsOpen U := by
    rw [← comparison.choose_spec.2.2.2.1]
    exact (aVT initial).open_target
  have h := yju e initial comparison hzero hs
    hbound hy v
  rw [fXA hU e hzero hbase hy v v] at h
  convert h using 1
  ring
theorem pMg
    {F : kW.{u}} {S : anL F.n5}
    {t : ℝ} {hT : t ∈ F.lG} [Nonempty (F.slice t).carrier]
    {i : Fin (F.event t hT).w6} {A eta bound : ℝ} {I : Set ℝ}
    {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    {s : ℝ} (hs : s ∈ I)
    (hbound : ∀ x ∈ F.n5.metric.ball 0 A,
      bound ≤ (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
        (e.forward s hs (initial.chart x)))
    {y : (F.slice t).carrier} (hy : y ∈ U) :
    bound ≤ (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
      (e.forward s hs y) := by
  obtain ⟨x, hx, rfl⟩ := comparison.choose_spec.2.2.2.1.symm ▸ hy
  exact hbound x hx
theorem jUD
    {F : kW.{u}} {W : al9 F}
    (H : apc W) (G : boH H.generalized)
    (acC : avd.{u} 3)
    {origin scale : ℝ} {I J : Set ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    (d : abI H.generalized (F.slice origin) origin scale J U)
    (hJI : J ⊆ I)
    (htime : ∀ s ∈ J, origin + s / scale ∈ H.generalized.interval)
    (yI : ∀ s hs x, x ∈ U →
      H.history.forward (origin + s / scale) (htime s hs) (d.forward s hs x) =
        e.forward s (hJI hs) x)
    {s : ℝ} (hs : s ∈ J) {x : (F.slice origin).carrier} (hx : x ∈ U) :
    afA G.toacL.wC (d.aaF s hs x) =
      (F.connection (origin + s / scale)).aF (e.forward s (hJI hs) x) := by
  change afA G.wC
    (⟨origin + s / scale, d.forward s hs x⟩ : H.generalized.point) = _
  rw [M13.dFd G acC, ← H.aBH _ (htime s hs),
    yI s hs x hx]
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
theorem lVD
    (P : aqZ.{u})
    (e : rJ F C origin scale I U)
    {x : C.carrier} (hx : x ∈ U) {a b : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (r : ℝ) (hr : r ∈ I) (hr' : origin + r / scale ∈ Icc a b)
    {V : Set ℝ} (hVI : V ⊆ I)
    (fdt : MapsTo (fun s => origin + s / scale) V (Icc a b)) :
    Qn (aUQ e x) V := by
  let S := F.am3 a b hab hJ hfree
  let z := (S.identify ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)
  have hf : Qn (fun t => (S.flow.connection t).aF z) (Icc a b) := by
    intro t ht
    exact (P.curvature.ay4 3 _ _ S.flow t ht z).continuousWithinAt
  have lB : Continuous (fun s : ℝ => origin + s / scale) := by fun_prop
  apply (hf.comp lB.continuousOn fdt).congr
  intro s hs
  exact pZC e hx hab hJ hfree r s hr (hVI hs) hr' (fdt hs)
theorem yln
    (P : aqZ.{u})
    (e : rJ F C origin scale I U)
    {x : C.carrier} (hx : x ∈ U) {a b : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    {s : ℝ} (hs : s ∈ interior I)
    (hs' : origin + s / scale ∈ Ioo a b) :
    Qr (aUQ e x) (cvb e x s / scale) s := by
  let S := F.am3 a b hab hJ hfree
  let z := (S.identify ⟨origin + s / scale, Ioo_subset_Icc_self hs'⟩).symm
    (e.forward s (interior_subset hs) x)
  have ay2 := (P.curvature.ay4 3 _ _ S.flow (origin + s / scale)
    (Ioo_subset_Icc_self hs') z).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  have lB : Qr (fun t : ℝ => origin + t / scale) (1 / scale) s :=
    ((hasDerivAt_id s).div_const scale).const_add origin
  have aYO := ay2.comp s lB
  have heq : (fun t => (S.flow.connection (origin + t / scale)).aF z) =ᶠ[𝓝 s]
      aUQ e x := by
    have hc : Continuous (fun t : ℝ => origin + t / scale) := by fun_prop
    have iJ := hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs'.1 hs'.2)
    filter_upwards [isOpen_interior.mem_nhds hs, iJ] with t ht ht'
    exact (pZC e hx hab hJ hfree s t (interior_subset hs)
      (interior_subset ht) (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht')).symm
  have apU := ylD P e hx hab hJ hfree s s
    (interior_subset hs) (interior_subset hs) (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self hs')
  have h := aYO.congr_of_eventuallyEq heq.symm
  simpa only [apU, div_eq_mul_inv, one_mul] using h
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
theorem ylm
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {C : l5.{u}} {origin scale c : ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) {s : ℝ} (hs : s ∈ Ioc c 0)
    (hT : origin + s / scale ∈ F.lG) :
    Tendsto (aUQ e x) (𝓝[<] s) (𝓝 (aUQ e x s)) := by
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  let : Nonempty (F.slice (origin + s / scale)).carrier :=
    ⟨e.forward s ⟨hs.1.le, hs.2⟩ x⟩
  let event := F.event (origin + s / scale) hT
  obtain ⟨v, hv, hvs⟩ := exists_between
    (max_lt (clock.strictMono hs.1) event.ag9)
  let r := clock.symm v
  have hcr : c < r := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using (le_max_left _ _).trans_lt hv
  have hrs : r < s := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using hvs
  have hr : r ∈ Icc c 0 := ⟨hcr.le, hrs.le.trans hs.2⟩
  have hr' : origin + r / scale ∈ Ico event.kQ (origin + s / scale) := by
    change clock r ∈ Ico event.kQ (clock s)
    simpa only [r, OrderIso.apply_symm_apply] using
      (show v ∈ Ico event.kQ (clock s) from ⟨((le_max_right _ _).trans_lt hv).le, hvs⟩)
  let z := (event.abr ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)
  have hz : z ∈ interior event.acu :=
    e.aVR s ⟨hs.1.le, hs.2⟩ hT r hr hr' x hx
  have hmap : event.abT.map z = e.forward s ⟨hs.1.le, hs.2⟩ x :=
    e.aY5 s ⟨hs.1.le, hs.2⟩ hT r hr hr' x hx
  have lB : Tendsto clock (𝓝[<] s) (𝓝[<] (clock s)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨clock.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact clock.strictMono ht
  have abE := (ylq event
    (F.connection (origin + s / scale)) hz).comp lB
  rw [hmap, ← byR e x s ⟨hs.1.le, hs.2⟩] at abE
  apply abE.congr'
  filter_upwards [Ioo_mem_nhdsLT hrs] with t ht
  have htI : t ∈ Icc c 0 := ⟨(hcr.trans ht.1).le, ht.2.le.trans hs.2⟩
  have ht' : origin + t / scale ∈ Ico event.kQ (origin + s / scale) :=
    ⟨hr'.1.trans (clock.monotone ht.1.le), clock.strictMono ht.2⟩
  exact (ylE P ab5 e hx hT r t hr htI hr' ht').symm
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def bec
    (e : rJ F C origin 1 I U) (x : C.carrier)
    (v : Qg (𝓡 3) x) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then e.abL s hs x v v else 0
theorem gHX (e : rJ F C origin 1 I U)
    (x : C.carrier) (v : Qg (𝓡 3) x) (s : ℝ) (hs : s ∈ I) :
    bec e x v s = (F.metric (origin + s / 1)).inner (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) := by
  classical
  simp only [bec, dif_pos hs, rJ.abL, one_mul]
theorem lVE
    (e : rJ F C origin 1 I U) (hU : IsOpen U)
    {x : C.carrier} (hx : x ∈ U) (v : TangentSpace (𝓡 3) x)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hfree : Disjoint F.lG (Ioc a b))
    (r s : ℝ) (hr : r ∈ I) (hs : s ∈ I)
    (hr' : origin + r / 1 ∈ Icc a b) (hs' : origin + s / 1 ∈ Icc a b) :
    let S := F.am3 a b hab hJ hfree
    let f := (S.identify ⟨origin + r / 1, hr'⟩).symm ∘ e.forward r hr
    bec e x v s = (S.flow.metric (origin + s / 1)).inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
  dsimp only
  let S := F.am3 a b hab hJ hfree
  let f := (S.identify ⟨origin + r / 1, hr'⟩).symm ∘ e.forward r hr
  have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x :=
    (S.identify ⟨origin + r / 1, hr'⟩).symm.contMDiff.contMDiffAt.comp x
      ((e.aa6 r hr).contMDiffAt (hU.mem_nhds hx))
  have hi : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (S.identify ⟨origin + s / 1, hs'⟩) (f x) :=
    (S.identify ⟨origin + s / 1, hs'⟩).contMDiff.contMDiffAt
  have iJ : e.forward s hs =ᶠ[𝓝 x] (S.identify ⟨origin + s / 1, hs'⟩) ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (e.aNd a b hab hJ hfree r hr s hs hr' hs' y hy).symm
  rw [gHX e x v s hs, iJ.mfderiv_eq, iJ.eq_of_nhds,
    mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact S.amg ⟨origin + s / 1, hs'⟩ (f x) _ _
theorem yl7
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin 1 I U) (hU : IsOpen U)
    {x : C.carrier} (hx : x ∈ U) (v : TangentSpace (𝓡 3) x)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (r s : ℝ) (hr : r ∈ I) (hs : s ∈ I)
    (hr' : origin + r / 1 ∈ Ico (F.event T hT).kQ T)
    (hs' : origin + s / 1 ∈ Ico (F.event T hT).kQ T) :
    let event := F.event T hT
    let f := (event.abr ⟨origin + r / 1, hr'⟩).symm ∘ e.forward r hr
    bec e x v s = (event.aiO.metric (origin + s / 1)).inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) := by
  dsimp only
  let event := F.event T hT
  let f := (event.abr ⟨origin + r / 1, hr'⟩).symm ∘ e.forward r hr
  have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x :=
    (event.abr ⟨origin + r / 1, hr'⟩).symm.contMDiff.contMDiffAt.comp x
      ((e.aa6 r hr).contMDiffAt (hU.mem_nhds hx))
  have hi : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (event.abr ⟨origin + s / 1, hs'⟩) (f x) :=
    (event.abr ⟨origin + s / 1, hs'⟩).contMDiff.contMDiffAt
  have iJ : e.forward s hs =ᶠ[𝓝 x] (event.abr ⟨origin + s / 1, hs'⟩) ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := rH.iqn P ab5 e
      hT s hs r hr hs' hr' y hy
    have hmap := congrArg (event.abr ⟨origin + s / 1, hs'⟩) h
    dsimp only [event] at hmap
    simpa only [Diffeomorph.apply_symm_apply, f, event, Function.comp_apply] using hmap
  rw [gHX e x v s hs, iJ.mfderiv_eq, iJ.eq_of_nhds,
    mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact event.bhk ⟨origin + s / 1, hs'⟩ (f x) _ _
theorem yl8
    (e : rJ F C origin 1 I U) (hU : IsOpen U)
    {x : C.carrier} (hx : x ∈ U) (v : TangentSpace (𝓡 3) x)
    (s : ℝ) (hs : s ∈ I) (hT : origin + s / 1 ∈ F.lG)
    [Nonempty (F.slice (origin + s / 1)).carrier]
    (r : ℝ) (hr : r ∈ I)
    (hr' : origin + r / 1 ∈ Ico (F.event (origin + s / 1) hT).kQ (origin + s / 1)) :
    let event := F.event (origin + s / 1) hT
    let f := (event.abr ⟨origin + r / 1, hr'⟩).symm ∘ e.forward r hr
    bec e x v s = event.ani.inner (event.aaA.map (f x))
      (mfderiv (𝓡 3) (𝓡 3) event.aaA.map (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v))
      (mfderiv (𝓡 3) (𝓡 3) event.aaA.map (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v)) := by
  dsimp only
  let event := F.event (origin + s / 1) hT
  let f := (event.abr ⟨origin + r / 1, hr'⟩).symm ∘ e.forward r hr
  have hret : f x ∈ interior event.acu :=
    e.aVR s hs hT r hr hr' x hx
  have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x :=
    (event.abr ⟨origin + r / 1, hr'⟩).symm.contMDiff.contMDiffAt.comp x
      ((e.aa6 r hr).contMDiffAt (hU.mem_nhds hx))
  have hi : ContMDiffAt (𝓡 3) (𝓡 3) ∞ event.abT.map (f x) :=
    (event.abT.agA.mono interior_subset).contMDiffAt
      (isOpen_interior.mem_nhds hret)
  have iJ : e.forward s hs =ᶠ[𝓝 x] event.abT.map ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (e.aY5 s hs hT r hr hr' y hy).symm
  rw [gHX e x v s hs, iJ.mfderiv_eq, iJ.eq_of_nhds,
    mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact event.bTJ (f x) (interior_subset hret) _ _
end PoincareMT.Proofs.wI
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
noncomputable local instance afmW :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmX :
    Qj ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afmY :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afmZ :
    Qj ℝ (afh 3) := Prod.normedSpace
set_option maxHeartbeats 800000 in
theorem p0v {t : ℝ} (ht : t < 1)
    (x : E) (i j : Fin 3) :
    byo (aax (apG t) x) (e i) (e j) =
      (16 / bUj x ^ 2) * H (e i) (e j) := by
  have htime : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hden : bUj x ≠ 0 := (iBp x).ne'
  change (∑ k, ∑ l,
    EuclideanSpace.proj l ((apG t x).inverse (EuclideanSpace.proj k)) *
      aY3 (aax (apG t) x) (e i) (e k) (e j) (e l)) = _
  simp only [p0r ht,
    ypi ht, dcP]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, gKp,
      byM, oK,
      EuclideanSpace.inner_single_left, PiLp.proj_apply] <;>
    field_simp [htime, hden] <;> ring
theorem ypD {t : ℝ} (ht : t < 1) (x : E) :
    bGa (aax (apG t) x) =
      (1 / 2 : ℝ) •
        (asv x - ahr.smulRight ahr) := by
  apply cg4
  intro i j
  have heval : bGa (aax (apG t) x)
      (e i) (e j) = byo (aax (apG t) x) (e i) (e j) := by
    simp only [bGa, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul,
      (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite]
    simp
  rw [heval, p0v ht, asv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    bv8, bUj]
  ring
theorem mao {t : ℝ} (ht : t < 1) (x : E) :
    aFc (aax (apG t) x) = (1 - t)⁻¹ := by
  have htime : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hden : bUj x ≠ 0 := (iBp x).ne'
  change (∑ i, ∑ j,
    EuclideanSpace.proj j ((apG t x).inverse (EuclideanSpace.proj i)) *
      byo (aax (apG t) x) (e i) (e j)) = _
  simp only [p0r ht,
    p0v ht, dcP]
  simp [Fin.sum_univ_three, gKp,
    byM, oK,
    PiLp.proj_apply]
  field_simp [htime, hden]
  ring
theorem ypl {t : ℝ} (ht : t < 1) (x : E) :
    eTC (a6Y (apG t) x) = 0 := by
  apply yoZ _ _
    (b2f t).contDiffAt
    (fo1 ht x) ((1 - t)⁻¹)
  funext y
  exact mao ht y
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M45
theorem yoU : Nonempty iz2.{u} := by
  obtain ⟨Cg, hCg, awQ⟩ :=
    p0i iBo
  obtain ⟨Ce, hCe, ay2⟩ := rH.jN3 3
    (show (0 : ℝ) < 1 / 2 by norm_num) iBo
  obtain ⟨Cr, hCr, aeV⟩ := yoV.{u}
  refine ⟨{
    dER := max Cg Ce
    x9k := lt_of_lt_of_le hCg (le_max_left _ _)
    dUE := Cr
    x9l := hCr
    b9 := ?_
    round := aeV
    x9m := ?_
  }⟩
  · intro M _ _ _ g D N cQ
    exact p0j hCg hCe
      (fun gE DE => awQ gE DE 0) (fun gE DE => ay2 gE DE 0) g D N cQ
  · intro atlas g₀ F t epsilon x I N cQ hzero
    exact p0j hCg hCe
      (fun gE DE => awQ gE DE 0) (fun gE DE => ay2 gE DE 0)
      (F.metric t) (F.connection t) (N.gHS hzero).tod9 cQ
noncomputable def pEr : iz2.{u} :=
  Classical.choice yoU
end PoincareMT.M45
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
open rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afmK :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmL :
    Qj ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {ι : Type*} {l : Filter ι}
theorem ypo {r t : ℝ}
    (hr : 0 < r) (ht : t < 1) (x : E) :
    (r • apG t x).IsInvertible := by
  have hB := fo1 ht x
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := r⁻¹ • (apG t x).inverse)
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      hB.self_apply_inverse, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
      ContinuousLinearMap.id_apply]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      hB.inverse_apply_self, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      ContinuousLinearMap.id_apply]
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.bm4
open M45
variable {atlas : a4w} {g₀ : k5}
  {F : anL g₀} {t epsilon C : ℝ} {x : cZ}
theorem ypE (N : bm4 atlas F t epsilon C x) :
    frontier N.vQ = N.carrier ∩ frontier N.j9.patch.carrier := by
  rw [N.b6I.isClosed.frontier_eq, N.dD9]
  simp only [sdiff_eq]
  rw [interior_inter, N.rO.interior_eq, interior_compl,
    N.j9.patch.rO.frontier_eq]
  ext y
  simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
  tauto
noncomputable def ypF (N : bm4 atlas F t epsilon C x)
    (p : akp) : aRl .euclidean p N.carrier where
  model := cZ
  az6 := inferInstance
  aEV := inferInstance
  aKT := inferInstance
  aXi := Homeomorph.ulift.symm
  aZO := ⟨Diffeomorph.refl (𝓡 3) cZ ∞⟩
  forward := N.fUw
  inverse := N.gEC
  auh := fun y => N.pn2 ▸ mem_range_self y
  tA := N.pn4
  z7 := N.pn3
  aa6 := N.pn6
  yF := N.pn5.contMDiffOn
theorem exists_refinement (N : bm4 atlas F t epsilon C x)
    (hepsilon : epsilon ≤ 1 / 200) : Nonempty (l6E N) := by
  classical
  obtain ⟨E, lpt, ivN, bXv, iBq⟩ :
      ∃ E : d9 (F.metric t), E.epsilon = epsilon ∧
        E.connection = F.connection t ∧ E.carrier = N.j9.patch.carrier ∧
        frontier N.vQ ⊆ closure (E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
    rcases N.ypG with h | h
    · exact ⟨N.j9.tod9, rfl, rfl, rfl, h⟩
    · refine ⟨p0w N.j9.tod9, rfl, rfl, rfl, ?_⟩
      rw [ypH]
      simpa only [neg_neg, neg_div] using h
  obtain ⟨radius, aao, ypI, hball, hcompact, bound, hbound, z9⟩ :=
    N.ypJ
  let p : akp := Quotient.mk'
    (Classical.choice (show Nonempty vG from
      (NormedSpace.sphere_nonempty.mpr (by norm_num : 0 ≤ (1 : ℝ))).coe_sort))
  let cap : nJ (F.metric t) :=
    { epsilon := epsilon
      epsilon_pos := N.epsilon_pos
      aBZ := hepsilon
      aan := C + 1
      axN := by linarith [N.an2]
      carrier := N.carrier
      rO := N.rO
      vQ := N.vQ
      aCB := N.b6I
      core := interior N.vQ
      aA1 := ⟨x, N.eu0⟩
      ar6 := rfl
      puncture := p
      aqJ := .euclidean
      aIN := N.ypF p
      connection := F.connection t
      j9 := E
      afa := lpt
      aoh := bXv ▸ N.eSd
      baK := ivN
      al8 := by rw [bXv]; exact N.dD9
      aa4 := frontier N.vQ
      tZ := N.tZ.tod9
      aA0 := rfl
      aEz := N.aEz
      bq1 := rfl
      ar5 := N.aa4
      a87 := by rw [bXv]; exact N.ypE
      aUy := iBq
      aoY := by
        intro y hy
        apply N.aEz
        apply N.tZ.tod9.abQ
        change y ∈ N.tZ.patch.fUu
        rwa [← N.aa4]
      aFw := rfl
      bdR := fun y hy =>
        ypK N.tZ.tod9
          N.b6I.isClosed ⟨x, N.eu0⟩ N.jYS
          N.aa4 N.aEz hy
      ahx := N.ahx
      aPT := N.ypL
      aKj := N.ypM
      aUB := N.ypN
      ajj := radius
      aOC := aao
      a28 := ypI
      aZP := hball
      boL := hcompact
      bkV := ⟨bound, hbound, z9⟩
      aND := N.ypO
      aUC := N.ypP }
  exact ⟨⟨cap, rfl, rfl, rfl, rfl, rfl, rfl, N.eu0⟩⟩
end PoincareMT.bm4
namespace PoincareMT.M45
theorem yoR : maq := by
  intro atlas g₀ F t epsilon C x hepsilon N
  exact N.exists_refinement hepsilon
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
open aaI
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
noncomputable def aHv (p : ℝ × cZ) : aaT 3 :=
  if p.1 ∈ Ioo 0 A.time then G.coefficients p else g0.metric.jd p.2
theorem ebL {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    G.aHv (t, x) = G.coefficients (t, x) := by
  simp only [aHv, ht, if_true]
theorem lQL (x : cZ) :
    G.aHv (0, x) = g0.metric.jd x := by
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
    G.dc8 m (0, x) = iteratedFDeriv ℝ m g0.metric.jd x := by
  simp only [dc8, G.lQL]
theorem lQM (m : ℕ) :
    Qo ℝ ∞ (G.dc8 m) (Ioo 0 A.time ×ˢ univ) := by
  apply (G.smooth.c2C isOpen_univ m).congr
  intro p hp
  exact G.eUb m hp.1 p.2
theorem isV (P : kD.{0}) (m : ℕ) :
    Qn (G.dc8 m) (Ico 0 A.time ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _hx⟩
  by_cases aBR : t = 0
  · subst t
    obtain ⟨C, _hC, hbound⟩ := G.lQN P
      (isCompact_closedBall x 1) m
    apply lPN
      (K := Metric.closedBall x 1) (C := C)
      (Metric.closedBall_mem_nhds x zero_lt_one)
      ((g0.metric.afL x).continuousAt_iteratedFDeriv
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
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.byP
open aaI aaI.Bootstrap
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S)
noncomputable def aHv (p : ℝ × cZ) : aaT 3 :=
  L.cB2 (S - p.1, p.2)
theorem pwN {t : ℝ} (ht : t < S) (x : cZ) :
    L.aHv (t, x) = (F.flow.metric t).jd x := by
  rw [aHv, L.isZ (sub_pos.mpr ht), sub_sub_cancel]
theorem wZX {t : ℝ} (ht : S ≤ t) (x : cZ) :
    L.aHv (t, x) = L.coefficients x := by
  simp only [aHv, cB2, not_lt.mpr (sub_nonpos.mpr ht), if_false]
variable (P : kD.{0}) (E0 : aHV g0)
  {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
include P E0 hS hSF hB kL
theorem w07 :
    Qo ℝ ∞ L.aHv (Ioc 0 S ×ˢ univ) := by
  have abf : ContDiff ℝ ∞ (fun p : ℝ × cZ => (S - p.1, p.2)) := by
    fun_prop
  apply (L.wZ4 P E0 hS hSF hB kL).comp abf.contDiffOn
  intro p hp
  exact ⟨⟨sub_nonneg.mpr hp.1.2, sub_lt_self S hp.1.1⟩, mem_univ _⟩
theorem isU :
    Qo ℝ ∞ L.aHv (Icc 0 S ×ˢ univ) := by
  intro p hp
  by_cases ht : p.1 < S
  · have iJ : {q : ℝ × cZ | q.1 < S} ∈ 𝓝[Icc 0 S ×ˢ univ] p :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds ht)
    have hprod : Ico 0 F.lifetime ×ˢ (univ : Set cZ) ∈
        𝓝[Icc 0 S ×ˢ univ] p := by
      filter_upwards [self_mem_nhdsWithin, iJ] with q hq hqt
      exact ⟨⟨hq.1.1, hqt.trans_le hSF⟩, mem_univ _⟩
    have hreg := ((lQd F) p
      ⟨⟨hp.1.1, ht.trans_le hSF⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hprod
    apply hreg.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [iJ] with q hq
    exact L.pwN hq q.2
  · have hpos : 0 < p.1 := hS.trans_le (not_lt.mp ht)
    have iJ : {q : ℝ × cZ | 0 < q.1} ∈ 𝓝[Icc 0 S ×ˢ univ] p :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds hpos)
    have hprod : Ioc 0 S ×ˢ (univ : Set cZ) ∈
        𝓝[Icc 0 S ×ˢ univ] p := by
      filter_upwards [self_mem_nhdsWithin, iJ] with q hq hqt
      exact ⟨⟨hqt, hq.1.2⟩, mem_univ _⟩
    exact ((L.w07 P E0 hS hSF hB kL) p
      ⟨⟨hpos, hp.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hprod
set_option synthInstance.maxHeartbeats 400000 in
theorem wZ0 {t : ℝ} (ht : t ∈ Ioc 0 S)
    (x : cZ) :
    HasDerivWithinAt (fun s => L.aHv (s, x))
      (a0J 3 (ah6 2 L.aHv (t, x))) (Ioc 0 S) t := by
  have hr : S - t ∈ Ico 0 S := ⟨sub_nonneg.mpr ht.2, sub_lt_self S ht.1⟩
  have hd := L.wZ5 P E0 hS hSF hB kL hr x
  have abf : HasDerivWithinAt (fun s : ℝ => S - s) (-1) (Ioc 0 S) t := by
    convert! (hasDerivWithinAt_id t (Ioc 0 S)).const_sub S using 1
  have hmaps : MapsTo (fun s : ℝ => S - s) (Ioc 0 S) (Ico 0 S) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_lt_self S hs.1⟩
  have h := hd.scomp t abf hmaps
  simp only [neg_smul, one_smul, neg_neg] at h
  convert! h using 1
end PoincareMT.nD.byP
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
open aaI aaI.Bootstrap
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qc cZ (aCD k)]
  [∀ k, Qd (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A)
set_option synthInstance.maxHeartbeats 400000 in
theorem isX (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x : cZ) :
    Tendsto (fun k => ah6 m
      (fun p : ℝ × cZ => A.coefficients (G.subsequence k) p.1 p.2) (t, x))
      atTop (𝓝 (ah6 m G.coefficients (t, x))) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact G.fVX j ht x
set_option synthInstance.maxHeartbeats 400000 in
theorem dp4 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    ah6 2 G.coefficients (t, x) ∈ boI 3 := by
  obtain ⟨L, hL, hLU, hrange⟩ := A.fVY P
    (isCompact_singleton (x := x)) 0
  apply hLU
  apply hL.isClosed.mem_of_tendsto (G.isX 2 ht x)
  filter_upwards [G.strictMono.tendsto_atTop.eventually
    (A.ewA _ (isCompact_singleton (x := x)))] with k hk
  exact hrange (G.subsequence k) t (Ioo_subset_Icc_self ht) x (mem_singleton x)
    (hk (mem_singleton x))
theorem lQb {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    Tendsto (fun k => deriv (fun s => A.coefficients (G.subsequence k) s x) t)
      atTop (𝓝 (deriv (fun s => G.coefficients (s, x)) t)) := by
  have yA (f : ℝ × cZ → aaT 3)
      (hf : DifferentiableAt ℝ f (t, x)) :
      iteratedFDeriv ℝ 1 f (t, x) (fun _ => (1, 0)) =
        deriv (fun s => f (s, x)) t := by
    rw [iteratedFDeriv_one_apply]
    exact (hf.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm
  have hconv := (G.eUf 1 {(t, x)} isCompact_singleton
    (singleton_subset_iff.mpr ⟨ht, mem_univ x⟩)).tendsto_at
      (x := (t, x)) (mem_singleton (t, x))
  have hev := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (𝕜 := ℝ) (F := aaT 3)
    (fun _ : Fin 1 => ((1 : ℝ), (0 : cZ)))).continuous.continuousAt
      (x := iteratedFDeriv ℝ 1 G.coefficients (t, x)) |>.tendsto
  have h := hev.comp hconv
  rw [yA G.coefficients
    ((G.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨ht, mem_univ x⟩)).differentiableAt (by simp))] at h
  apply h.congr'
  filter_upwards [G.strictMono.tendsto_atTop.eventually
    (A.ewA _ (isCompact_singleton (x := x)))] with k hk
  exact yA _ ((A.ebO (G.subsequence k)).contDiffAt
    ((isOpen_Ioo.prod (A.dEA (G.subsequence k))).mem_nhds
      ⟨ht, hk (mem_singleton x)⟩) |>.differentiableAt (by simp))
set_option synthInstance.maxHeartbeats 400000 in
theorem ebM (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    deriv (fun s => G.coefficients (s, x)) t =
      a0J 3 (ah6 2 G.coefficients (t, x)) := by
  apply tendsto_nhds_unique (G.lQb ht x)
  have hQ := ((bIO 3).contDiffAt
    ((bAv 3).mem_nhds
      (G.dp4 P ht x))).continuousAt.tendsto
  apply (hQ.comp (G.isX 2 ht x)).congr'
  filter_upwards [G.strictMono.tendsto_atTop.eventually
    (A.ewA _ (isCompact_singleton (x := x)))] with k hk
  exact (A.ebM (G.subsequence k) ht
    (hk (mem_singleton x))).symm
end PoincareMT.nD.bGf
end
section
set_option maxSynthPendingDepth 8
open Set Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
theorem puC :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J : Set ℝ} (F : bY n U J) {t : ℝ}, t ∈ interior J →
      ∀ (p x : U) (i j : Fin n),
        HasDerivAt (F := V n)
          (fun s => ((F.connection s).connection
            (fun _ : U => EuclideanSpace.single j 1) x
              (EuclideanSpace.single i 1) : V n))
          (dcY U hU (F.metric t) (F.connection t)
            p (x : V n) i j) t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J F t ht p x i j
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : U → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let E := fun v : V n => fun _ : U => v
  have hE (v : V n) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V n)) ∞
      (fun y : U => TotalSpace.mk' (V n) (E := TangentSpace (𝓡 n)) y (E v y)) univ :=
    (gFK (𝓡 n) (cBV hU) v).contMDiffOn
  let W := fun s => (F.connection s).connection (E (e j)) x (e i)
  let C := fun i j k : Fin n =>
    fderiv ℝ (fun z => (F.connection t).e4 ((extChartAt (𝓡 n) x).symm z)
      (e j) (e k)) ((extChartAt (𝓡 n) x) x) (e i) -
      (F.connection t).e4 x ((F.connection t).connection (E (e j)) x (e i)) (e k) -
      (F.connection t).e4 x (e j) ((F.connection t).connection (E (e k)) x (e i))
  have hW : HasDerivAt W (deriv W t) t := by
    exact (Proofs.M03.fiQ F ht isOpen_univ
      (E (e i)) (E (e j)) (E 0) (hE _) (hE _) (hE _) (mem_univ x)).1
  have hpair (k : Fin n) :
      (F.metric t).inner x (deriv W t) (e k) = -C i j k - C j k i + C k i j := by
    exact (Proofs.M03.fiQ F ht isOpen_univ
      (E (e i)) (E (e j)) (E (e k)) (hE _) (hE _) (hE _) (mem_univ x)).2
  let tr := trivializationAt (V n) (TangentSpace (𝓡 n)) p
  let L := tr.continuousLinearMapAt ℝ x
  have wTv : x ∈ tr.baseSet := by
    rw [fVu (𝓡 n) (cBV hU)]
    trivial
  have hL (v : TangentSpace (𝓡 n) x) : L v = (v : V n) := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ tr wTv]
    exact congrArg Prod.snd
      (puD (𝓡 n) (cBV hU) p x v)
  have oq : HasDerivAt (fun s => (W s : V n)) (L (deriv W t)) t := by
    have hh := L.hasFDerivAt.comp_hasDerivAt t hW
    simpa only [Function.comp_def, hL] using hh
  let G := (F.metric t).c7 (extChartAt (𝓡 n) p).symm (x : V n)
  have hxt : (x : V n) ∈ (extChartAt (𝓡 n) p).target := by
    rw [gFO (𝕜 := ℝ) hU p]
    exact x.property
  have baO : L (deriv W t) = G.inverse
      (∑ k : Fin n, (-C i j k - C j k i + C k i j) • EuclideanSpace.proj k) := by
    apply Proofs.M03.o5h
      ((F.metric t).aDh p hxt)
    intro k
    rw [RiemannianMetric.dx3 U hU, hL]
    exact hpair k
  have hrx : (extChartAt (𝓡 n) p).symm (x : V n) = x :=
    flO hU p x
  have hC (a b c : Fin n) : C a b c = ∑ l : Fin n,
      dUa U hU (F.metric t) (F.connection t)
        p (x : V n) a l l b c := by
    have hh := wRA U hU
      (F.metric t) (F.connection t) p (x : V n) x.property a b c
    rw [hrx] at hh
    exact hh.symm
  rw [baO] at oq
  simpa only [dcY, ← hC] using oq
theorem wRz :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') {t : ℝ},
      t ∈ interior J → t ∈ interior J' → ∀ (p x : U) (i j : Fin n),
        HasDerivAt (F := V n)
          (fun s => (CovariantDerivative.difference
            (F.connection s).connection (F'.connection s).connection x
              (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) : V n))
          (dcY U hU (F.metric t) (F.connection t)
              p (x : V n) i j -
            dcY U hU (F'.metric t) (F'.connection t)
              p (x : V n) i j) t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' t ht ht' p x i j
  have hd := HasDerivAt.sub (F := V n)
    (puC U hU F ht p x i j)
    (puC U hU F' ht' p x i j)
  apply hd.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  have hY := (gFK (𝓡 n) (cBV hU)
    (EuclideanSpace.single j (1 : ℝ))).mdifferentiableAt (x := x) (by simp)
  have hh := IsCovariantDerivativeOn.difference_apply
    (F.connection s).connection.isCovariantDerivativeOnUniv
    (F'.connection s).connection.isCovariantDerivativeOnUniv (mem_univ x) hY
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) hh
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem fVj
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
      (R R' : ℝ → U → FS n),
      (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
      (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
      ∀ p : U,
        let r := (extChartAt (𝓡 n) p).symm
        let H : ℝ × V n → FH n := fun z =>
          (F.metric z.1).inner (r z.2) - (F'.metric z.1).inner (r z.2)
        let A : ℝ × V n → FA n := fun z => CovariantDerivative.difference
          (F.connection z.1).connection (F'.connection z.1).connection (r z.2)
        let S := fun z : ℝ × V n => R z.1 (r z.2) - R' z.1 (r z.2)
        ContDiffOn ℝ ∞ (fun z => qH (H z)) ((J ∩ J') ×ˢ U) ∧
        ContDiffOn ℝ ∞ (fun z => qA (A z)) ((J ∩ J') ×ˢ U) ∧
        ContDiffOn ℝ ∞ (fun z => qS (S z)) ((J ∩ J') ×ˢ U) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' R R' hR hR' p r H A S
  have hH : ContDiffOn (F := FH n) ℝ ∞ H ((J ∩ J') ×ˢ U) :=
    ((irK U hU qH F p).mono
      (Set.prod_mono inter_subset_left subset_rfl)).sub
      ((irK U hU qH F' p).mono
        (Set.prod_mono inter_subset_right subset_rfl))
  have hA : ContDiffOn (F := FA n) ℝ ∞ A ((J ∩ J') ×ˢ U) :=
    lND U hU qA F F' p
  have hS : ContDiffOn (F := FS n) ℝ ∞ S ((J ∩ J') ×ˢ U) :=
    ((gFA U hU qS F R hR p).mono
      (Set.prod_mono inter_subset_left subset_rfl)).sub
      ((gFA U hU qS F' R' hR' p).mono
        (Set.prod_mono inter_subset_right subset_rfl))
  exact ⟨qH.contDiff.comp_contDiffOn hH, qA.contDiff.comp_contDiffOn hA,
    qS.contDiff.comp_contDiffOn hS⟩
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt Proofs.M03
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
theorem wTk
    {dH : ℕ} (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J : Set ℝ} (F : bY n U J) (p : U),
      ContDiffOn (F := (V n →L[ℝ] ℝ) →L[ℝ] V n) ℝ ∞
        (fun z : ℝ × V n =>
          ((F.metric z.1).inner ((extChartAt (𝓡 n) p).symm z.2) : FH n).inverse) (J ×ˢ U) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J F p
  have hg := irK U hU qH F p
  intro z hz
  have hi : ((F.metric z.1).inner ((extChartAt (𝓡 n) p).symm z.2) : FH n).IsInvertible :=
    d7Y (E := V n) ((F.metric z.1).pos _)
  have hinv : ContDiffAt ℝ ∞ (fun B : FH n => B.inverse)
      ((F.metric z.1).inner ((extChartAt (𝓡 n) p).symm z.2) : FH n) :=
    hi.contDiffAt_map_inverse
  exact hinv.comp_contDiffWithinAt z (hg z hz)
theorem wQB
    {dH : ℕ} (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J : Set ℝ} (F : bY n U J) (p : U) (i j : Fin n),
      ContDiffOn ℝ ∞ (fun z : ℝ × V n => EuclideanSpace.proj i
        (((F.metric z.1).inner ((extChartAt (𝓡 n) p).symm z.2) : FH n).inverse
          (EuclideanSpace.proj j))) (J ×ˢ U) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J F p i j
  exact (EuclideanSpace.proj i : V n →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((wTk U hU qH F p).clm_apply
      (contDiffOn_const (c := (EuclideanSpace.proj j : V n →L[ℝ] ℝ))))
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped ContDiff BigOperators
namespace PoincareMT.nD.aDt
open aaI aaI.Bootstrap
noncomputable def lOv {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    (J0 J1 : Jet (V n) (aaT n) 3)
    (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) : FA n :=
  gFQ qS (ebv n J0) (fVk n J0)
    (fVl n J1) (jPX n J1) d H A S
theorem wTI
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J0 J1 : Jet (V n) (aaT n) 3,
      ‖J0‖ ≤ M → ‖J1‖ ≤ M →
      (∀ v, a * ‖v‖ ^ 2 ≤
        (continuousMultilinearCurryFin0 ℝ (V n) (aaT n) (J0 0)) v v) →
      (∀ v, a * ‖v‖ ^ 2 ≤
        (continuousMultilinearCurryFin0 ℝ (V n) (aaT n) (J1 0)) v v) →
      ∀ (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) (ε : ℝ), 0 < ε →
        (∑ alpha : Fin dA, 2 * qA A alpha *
          qA (lOv qS J0 J1 d H A S) alpha) ≤
          ε * (∑ beta, d beta ^ 2) + (C / ε + C) *
            ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2)) := by
  obtain ⟨K, hK, hKU, agg⟩ := da7 n 1 ha M
  have hf : Qn
      (Prod.fst : Jet (V n) (aaT n) 3 × Jet (V n) (aaT n) 3 →
        Jet (V n) (aaT n) 3) (K ×ˢ K) := continuous_fst.continuousOn
  have hs : Qn
      (Prod.snd : Jet (V n) (aaT n) 3 × Jet (V n) (aaT n) 3 →
        Jet (V n) (aaT n) 3) (K ×ˢ K) := continuous_snd.continuousOn
  have hI := (gFE n).continuousOn.comp hf
    (fun _ hp => hKU hp.1)
  have hg := (lNN n).comp hf (fun _ hp => hKU hp.1)
  have hR := (lNO n).comp hs (fun _ hp => hKU hp.2)
  have hv := (wUr n).comp hs (fun _ hp => hKU hp.2)
  obtain ⟨C, hC, hbound⟩ := wUe (hK.prod hK)
    qH qA qS hI hg hR hv
  refine ⟨C, hC, fun J0 J1 h0 h1 he0 he1 => ?_⟩
  exact hbound (J0, J1) ⟨agg J0 h0 he0, agg J1 h1 he1⟩
end PoincareMT.nD.aDt
end
section
set_option maxSynthPendingDepth 8
open Set Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
set_option maxHeartbeats 8000000 in
theorem wQz
    {n dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
      (R R' : ℝ → U → FS n),
      (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
      (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
      ∀ p : U,
        let r := (extChartAt (𝓡 n) p).symm
        let G : ℝ × V n → FH n := fun z => (F.metric z.1).inner (r z.2)
        let G' : ℝ × V n → FH n := fun z => (F'.metric z.1).inner (r z.2)
        let H := fun z => G z - G' z
        let A : ℝ × V n → FA n := fun z => CovariantDerivative.difference
          (F.connection z.1).connection (F'.connection z.1).connection (r z.2)
        let bfS := fun z : ℝ × V n => R z.1 (r z.2)
        let aPU := fun z : ℝ × V n => R' z.1 (r z.2)
        let S := fun z => bfS z - aPU z
        let gamma := fun z : ℝ × V n =>
          (bXM U hU
            (F.metric z.1) (F.connection z.1) p z.2).1.2
        let gamma' := fun z : ℝ × V n =>
          (bXM U hU
            (F'.metric z.1) (F'.connection z.1) p z.2).1.2
        let kp := fun z : ℝ × V n => fun d l j k m =>
          fderiv ℝ (fun y => raw (aPU (z.1, y)) l j k m) z.2
            (EuclideanSpace.single d 1) + b2i (gamma' z) d (raw (aPU z)) l j k m
        let vp := fun z : ℝ × V n => fun i l j k m => ∑ d : Fin n,
          EuclideanSpace.proj i ((G' z).inverse (EuclideanSpace.proj d)) * kp z d l j k m
        let dS := fun z : ℝ × V n => fun beta : Fin dS × Fin n =>
          fderiv ℝ (fun y => qS (S (z.1, y)) beta.1) z.2 (EuclideanSpace.single beta.2 1)
        let asX := fun z : ℝ × V n => ewl
          (G z).inverse (G' z).inverse (gamma z) (raw (aPU z)) (kp z) (H z) (A z) (S z)
        let W := fun z : ℝ × V n => eTV qS
          (G z).inverse (G' z).inverse (gamma z) (raw (aPU z)) (kp z) (vp z)
          (dS z) (H z) (A z) (S z)
        let Q := fun z : ℝ × V n => cbW qS
          (ewm (G z) (G' z) (bfS z) (aPU z))
        ∀ t ∈ interior (J ∩ J'),
          (∀ alpha i, ContDiffOn ℝ 1
            (fun y => cbW qS (asX (t, y) i) alpha) U) ∧
          (∀ alpha, ContinuousOn (fun y => W (t, y) alpha + Q (t, y) alpha) U) ∧
          (∀ alpha, ∀ x ∈ U,
            fderiv ℝ (fun z => qS (S z) alpha) (t, x) (1, 0) =
              (∑ i : Fin n, fderiv ℝ (fun y => ∑ j : Fin n,
                EuclideanSpace.proj i ((G (t, y)).inverse (EuclideanSpace.proj j)) *
                  fderiv ℝ (fun z => qS (S (t, z)) alpha) y (EuclideanSpace.single j 1))
                x (EuclideanSpace.single i 1)) +
              (∑ i : Fin n, fderiv ℝ
                (fun y => cbW qS (asX (t, y) i) alpha)
                x (EuclideanSpace.single i 1)) + (W (t, x) alpha + Q (t, x) alpha)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' R R' hR hR' p r G G' H A bfS aPU S gamma gamma' kp vp dS asX W Q t ht
  have hsymm (x : U) (v : V n) :
      (trivializationAt (V n) (TangentSpace (𝓡 n)) p).symmL ℝ x v = v := by
    rw [fVt (𝓡 n) (cBV hU)]
    rfl
  have yI (x : U) (v : TangentSpace (𝓡 n) x) :
      (trivializationAt (V n) (TangentSpace (𝓡 n)) p).continuousLinearMapAt ℝ x v = v := by
    rw [ptS (𝓡 n) (cBV hU)]
    rfl
  have aXY := Proofs.M03.lyE
    qS J J' F F' R R' hR hR' p t ht
  simp +instances (config := { maxSteps := 2000000 }) only [
    lNQ (𝓡 n) (cBV hU),
    ptT (𝓡 n) (cBV hU),
    lNR (𝓡 n) (cBV hU),
    hsymm, yI,
    gFF hU] at aXY
  simp +instances (config := { maxSteps := 2000000 }) only
    [r, G, G', H, A, bfS, aPU, S, gamma, gamma', kp, vp, dS, asX, W, Q,
    bXM, ewl,
    eTV, cbW, flQ, irL,
    irM, b2i, ewm,
    fVo, irN, raw, ag, EuclideanSpace.coe_proj,
    LinearMap.coe_mk, AddHom.coe_mk,
    extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq,
    map_sub] at aXY ⊢
  constructor
  · exact aXY.1
  constructor
  · exact aXY.2.1
  · exact aXY.2.2
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
theorem wRN
    {n dS : ℕ} (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    (U : Set (V n)) (hU : IsOpen U) [Nonempty U] :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g0 : RiemannianMetric n U) (D0 : aO g0)
      (g1 : RiemannianMetric n U) (D1 : aO g1) (p : U) (x : V n), x ∈ U →
      ∀ (R0 R1 : V n → FS n),
        (∀ y ∈ U, raw (R0 y) = bMz U hU g0 D0 p y) →
        (∀ y ∈ U, raw (R1 y) = bMz U hU g1 D1 p y) →
        DifferentiableAt ℝ R0 x → DifferentiableAt ℝ R1 x →
        let C0 := fun i j k => ∑ l : Fin n,
          dUa U hU g0 D0 p x i l l j k
        let C1 := fun i j k => ∑ l : Fin n,
          dUa U hU g1 D1 p x i l l j k
        let A : FA n := CovariantDerivative.difference D0.connection D1.connection
          ((extChartAt (𝓡 n) p).symm x)
        C0 - C1 =
          fVs qS
            (fun beta => fderiv ℝ (fun y => qS (R0 y - R1 y) beta.1) x
              (EuclideanSpace.single beta.2 1)) +
          fVv (raw (R1 x)) A +
          fVw
            (bXM U hU g0 D0 p x).1.2 (R0 x - R1 x) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g0 D0 g1 D1 p x hx R0 R1 hR0 hR1 hd0 hd1 C0 C1 A
  let r := (extChartAt (𝓡 n) p).symm
  let S := fun y => R0 y - R1 y
  let B0 := bMz U hU g0 D0 p
  let B1 := bMz U hU g1 D1 p
  let ad9 := (bXM U hU g0 D0 p x).1.2
  let agM := (bXM U hU g1 D1 p x).1.2
  have jPE (y : V n) (hy : y ∈ U) : raw (S y) = B0 y - B1 y := by
    have hh : raw (S y) = raw (R0 y) - raw (R1 y) := by
      funext l j k m
      simp only [S, raw, map_sub, sub_apply, Pi.sub_apply]
    rw [hh, hR0 y hy, hR1 y hy]
  have hA : ag A = ad9 - agM := by
    funext i j l
    have hY := (gFK (𝓡 n) (cBV hU)
      (EuclideanSpace.single j (1 : ℝ))).mdifferentiableAt (x := r x) (by simp)
    have hh := IsCovariantDerivativeOn.difference_apply
      D0.connection.isCovariantDerivativeOnUniv D1.connection.isCovariantDerivativeOnUniv
      (mem_univ (r x)) hY
    have hv : A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        D0.connection (fun _ : U => EuclideanSpace.single j 1) (r x)
            (EuclideanSpace.single i 1) -
          D1.connection (fun _ : U => EuclideanSpace.single j 1) (r x)
            (EuclideanSpace.single i 1) :=
      congrArg (fun L => L (EuclideanSpace.single i 1)) hh
    change EuclideanSpace.proj l (A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) = _
    rw [hv, map_sub]
    rfl
  have hb0 := jPl U hU g0 D0 p x hx
  have hb1 := jPl U hU g1 D1 p x hx
  have lOe (l j k : Fin n) : DifferentiableAt ℝ (fun y => B0 y l l j k) x :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (differentiableAt_pi.mp (differentiableAt_pi.mp hb0 l) l) j) k
  have hcomp1 (l j k : Fin n) : DifferentiableAt ℝ (fun y => B1 y l l j k) x :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (differentiableAt_pi.mp (differentiableAt_pi.mp hb1 l) l) j) k
  have hder (i l j k : Fin n) :
      fderiv ℝ (fun y => B0 y l l j k) x (EuclideanSpace.single i 1) -
          fderiv ℝ (fun y => B1 y l l j k) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => raw (S y) l l j k) x (EuclideanSpace.single i 1) := by
    have acP : (fun y => raw (S y) l l j k) =ᶠ[𝓝 x]
        (fun y => B0 y l l j k - B1 y l l j k) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact congrFun (congrFun (congrFun (congrFun (jPE y hy) l) l) j) k
    rw [acP.fderiv_eq, fderiv_fun_sub (lOe l j k) (hcomp1 l j k)]
    rfl
  funext i j k
  have hd : (∑ l : Fin n,
      fderiv ℝ (fun y => B0 y l l j k) x (EuclideanSpace.single i 1)) -
        (∑ l : Fin n, fderiv ℝ (fun y => B1 y l l j k) x (EuclideanSpace.single i 1)) =
      fVs qS
        (fun beta => fderiv ℝ (fun y => qS (S y) beta.1) x
          (EuclideanSpace.single beta.2 1)) i j k := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hder]
    exact wRG qS (hd0.sub hd1) i j k
  have ha := wRO ad9 agM (B0 x) (B1 x)
    A (S x) hA (jPE x hx) i j k
  change (∑ l : Fin n, (fderiv ℝ (fun y => B0 y l l j k) x (EuclideanSpace.single i 1) +
      b2i ad9 i (B0 x) l l j k)) -
      (∑ l : Fin n, (fderiv ℝ (fun y => B1 y l l j k) x (EuclideanSpace.single i 1) +
        b2i agM i (B1 x) l l j k)) = _
  simp only [Finset.sum_add_distrib]
  change _ = fVs qS
      (fun beta => fderiv ℝ (fun y => qS (S y) beta.1) x
        (EuclideanSpace.single beta.2 1)) i j k +
    fVv (raw (R1 x)) A i j k + fVw ad9 (S x) i j k
  rw [show raw (R1 x) = B1 x from hR1 x hx]
  linarith only [hd, ha]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.nD
variable {g0 : k5} (F : anL g0)
  (P : byI)
  (R : asF F.base.flow.metric (aST F.base))
local notation "G" => aza
  (I := aST F.base) (F := F.base.flow) R
include P
theorem wN5 (E0 : aHV g0)
    (H : cSS F) {oB epsilon C A : ℝ}
    (long : eTw.{0} oB) (hepsilon : 0 < epsilon)
    (aQs : epsilon ≤ oB) (hC : 0 < C) (hA : 0 < A)
    (hbad : ∀ Q : ℝ, 0 < Q → ∃ p : (G).point, Q ≤ (G).scalar p ∧
      ¬ dT3 (G) epsilon C A p) :
    ∃ (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
      (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) (r0 : ℝ),
      0 < r0 ∧ (∀ k, ¬ dT3 (G) epsilon C A (p k)) ∧
      Nonempty (ewi
        (bo4 (G) p mo aG4) H.kappa r0 ⊤) := by
  obtain ⟨p, hp, aG4⟩ := wOy F.base P R
    (dT3 (G) epsilon C A) hbad
  have mo (k : ℕ) : 0 < (G).scalar (p k) :=
    lt_trans (by positivity) (hp k).1
  let r0 := min H.radius (Real.sqrt (F.base.lifetime / 4))
  have htail : 0 < F.base.lifetime / 4 := div_pos F.base.ayl (by norm_num)
  have hr0 : 0 < r0 := lt_min H.radius_pos (Real.sqrt_pos.mpr htail)
  have aao : r0 ≤ H.radius := min_le_left _ _
  have hrtime : r0 ^ 2 ≤ F.base.lifetime / 4 := calc
    r0 ^ 2 ≤ (Real.sqrt (F.base.lifetime / 4)) ^ 2 :=
      pow_le_pow_left₀ hr0.le (min_le_right _ _) _
    _ = F.base.lifetime / 4 := Real.sq_sqrt htail.le
  obtain ⟨controls⟩ := prI F P R E0
    p mo aG4 H hr0 aao hrtime hepsilon hC hA (fun k => (hp k).2.2)
  exact ⟨p, mo, aG4, r0, hr0, fun k => (hp k).2.1,
    long _ epsilon C H.kappa r0 1 ⊤ aQs controls⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem wO7 (epsilon tau eta : ℝ)
    (hepsilon : 0 < epsilon) (kB : 0 < tau) (jh : 0 < eta) :
    ∃ aeY : ℝ, 0 < aeY ∧ aeY ≤ epsilon / 4 ∧
      ∀ (M : Type u) [Qb M] [Qc E₃ M]
        [Qd (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (N : d9 g), N.epsilon < aeY →
        Nat.floor epsilon⁻¹ + 1 ≤ Nat.floor N.epsilon⁻¹ ∧
        (∀ (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
          ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y =>
              vh (fun z v w => N.scale⁻¹ ^ 2 *
                oP g N.cO z v w) (chartAt E₂ q) y a b -
                  ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ tau / 2) ∧
        (∀ x ∈ closure N.carrier,
          |N.scale ^ 2 * N.connection.aF x - 1| ≤ min (eta / 2) (1 / 10)) := by
  obtain ⟨d1, hd1, _hd1epsilon, yJ⟩ :=
    wOU epsilon tau hepsilon kB
  have cQ : 0 < min (eta / 2) (1 / 10 : ℝ) :=
    lt_min (div_pos jh (by norm_num)) (by norm_num)
  obtain ⟨d2, hd2, hscalar⟩ := wN0 cQ
  let aeY := min d1 (min d2 (epsilon / 4))
  have aPB : 0 < aeY :=
    lt_min hd1 (lt_min hd2 (div_pos hepsilon (by norm_num)))
  refine ⟨aeY, aPB, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro M _ _ _ _ g N hN
  have hN1 : N.epsilon < d1 := hN.trans_le (min_le_left _ _)
  have hN2 : N.epsilon < d2 :=
    hN.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hm, qO⟩ := yJ N.epsilon N.epsilon_pos hN1
  exact ⟨hm, qO _ N.aj0.close, (hscalar M g N hN2).2⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
namespace brh
theorem fkm : N.scale ^ 2 * N.connection.aF N.center = 1 := by
  rw [N.aye, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg N.aiy.le, ← Real.sqrt_eq_rpow, inv_pow,
    Real.sq_sqrt N.aiy.le, inv_mul_cancel₀ N.aiy.ne']
end brh
export brh (fkm)
end PoincareMT.d9
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qk M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wNW
    (hR : ∀ x ∈ N.aa4,
      |N.j9.scale ^ 2 * N.connection.aF x - 1| ≤ 1 / 10) :
    N.tZ.scale ≤ (9 / 8 : ℝ) * N.j9.scale := by
  have hx : N.tZ.center ∈ N.aa4 := by
    rw [N.ar5]
    exact N.tZ.aay
  have nW := (abs_le.mp (hR _ hx)).1
  have hnorm := N.tZ.fkm
  rw [N.bq1] at hnorm
  have hm := mul_le_mul_of_nonneg_right nW (sq_nonneg N.tZ.scale)
  have he : N.j9.scale ^ 2 *
      (N.tZ.scale ^ 2 * N.connection.aF N.tZ.center) =
        N.j9.scale ^ 2 := by rw [hnorm, mul_one]
  have hs : (9 / 10 : ℝ) * N.tZ.scale ^ 2 ≤ N.j9.scale ^ 2 := by
    nlinarith [hm, he]
  by_contra hnot
  have hd := sub_pos.mpr (lt_of_not_ge hnot)
  have hp := mul_pos hd (add_pos N.tZ.iO
    (mul_pos (by norm_num : (0 : ℝ) < 9 / 8) N.j9.iO))
  nlinarith [sq_pos_of_pos N.j9.iO]
end PoincareMT.nJ
namespace PoincareMT.nD
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
open aaI aaI.Bootstrap
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private theorem prW
    (g : RiemannianMetric 3 E₃) (f : E₃ → Fin 3 → Fin 3 → ℝ) (x : E₃)
    (hg : ∀ᶠ y in 𝓝 x, ∀ a b : Fin 3,
      g.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = f y a b) (m : ℕ) :
    ah6 m (fun z : ℝ × E₃ => g.jd z.2) (0, x) =
      ah6 m (fun z : ℝ × E₃ =>
        ContinuousLinearMap.a77 (p := 2) (q := 2) (𝕜 := ℝ)
          (f z.2)) (0, x) := by
  have hcoeff : g.jd =ᶠ[𝓝 x]
      (fun y => ContinuousLinearMap.a77
        (p := 2) (q := 2) (𝕜 := ℝ) (f y)) := by
    filter_upwards [hg] with y hy
    have hf : f y = fun a b => g.jd y
        (PiLp.single 2 a 1) (PiLp.single 2 b 1) := by
      funext a b
      simpa only [EuclideanSpace.basisFun_apply] using (hy a b).symm
    rw [hf, ContinuousLinearMap.fU2]
  funext j
  exact (hcoeff.iteratedFDeriv ℝ j).self_of_nhds
section Limit
variable {J : Set ℝ} (L : akC.{u} J)
private local instance : Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance : Qc E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance : Qd (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem prK
    (q : L.rS.carrier) (s : ℝ) (y : E₃)
    (hy : y ∈ (extChartAt (𝓡 3) q).target) :
    let B := ah6 4 (fun z : ℝ × E₃ => bJq L q s z.2) (0, y)
    let x := (extChartAt (𝓡 3) q).symm y
    B ∈ bTS 3 2 ∧
      cbV 3 B =
        ((L.flow.connection s).aF x,
          aje (L.flow.metric s) (L.flow.connection s) x,
          (L.flow.connection s).laplacian (L.flow.connection s).aF x +
            2 * (L.flow.connection s).z6 x) := by
  obtain ⟨g, D, V, hVo, hyV, _, heq⟩ := L.carrier.bDa
    (L.flow.metric s) q s y hy
  have hg : ∀ᶠ z in 𝓝 y, ∀ a b : Fin 3,
      g.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = L.carrier.ahT q
          (fun _ x v w => (L.flow.metric s).inner x v w) a b (s, z) :=
    Filter.Eventually.mono (hVo.mem_nhds hyV) heq
  have nQ := prW g _ y hg 4
  change ah6 4 (fun z : ℝ × E₃ => g.jd z.2) (0, y) =
    ah6 4 (fun z : ℝ × E₃ => bJq L q s z.2) (0, y) at nQ
  dsimp only
  rw [← nQ]
  refine ⟨fU3 g 2 y, ?_⟩
  rw [ire D, ← dEm]
  exact Prod.ext
    (L.carrier.prX (L.flow.metric s)
      (L.flow.connection s) q s y hy g D hg)
    (Prod.ext (L.carrier.irf (L.flow.metric s)
      (L.flow.connection s) q s y hy g D hg)
      (L.carrier.ird (L.flow.metric s)
        (L.flow.connection s) q s y hy g D hg))
end Limit
theorem wNO
    {J : Set ℝ} {L : akC.{u} J} {G : uO.{u}}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI G L.rS origin scale K U)
    (hU : IsOpen U) (q : L.rS.carrier) {s : ℝ} (hs : s ∈ K) (y : E₃)
    (hy : y ∈ (extChartAt (𝓡 3) q).target ∧ (extChartAt (𝓡 3) q).symm y ∈ U) :
    let z := e.aaF s hs ((extChartAt (𝓡 3) q).symm y)
    cbV 3
      (ah6 4 (fun w : ℝ × E₃ => bJp e q s w.2) (0, y)) =
        (G.scalar z / scale,
          aje (G.metric z.1) (G.connection z.1) z.2 / scale ^ (3 / 2 : ℝ),
          ((G.connection z.1).laplacian (G.connection z.1).aF z.2 +
            2 * (G.connection z.1).z6 z.2) / scale ^ 2) := by
  obtain ⟨g, D, V, hVo, hyV, _, heq⟩ :=
    e.bDa hU q hs y hy
  have hg : ∀ᶠ w in 𝓝 y, ∀ a b : Fin 3,
      g.jd w (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = azQ e q a b (s, w) :=
    Filter.Eventually.mono (hVo.mem_nhds hyV) heq
  have nQ := prW g _ y hg 4
  change ah6 4 (fun z : ℝ × E₃ => g.jd z.2) (0, y) =
    ah6 4 (fun z : ℝ × E₃ => bJp e q s z.2) (0, y) at nQ
  dsimp only
  rw [← nQ, ire D, ← dEm]
  exact Prod.ext (e.lMX hU q hs y hy g D hg).1
    (Prod.ext (e.irf hU q hs y hy g D hg)
      (e.ird hU q hs y hy g D hg))
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T3Space M] [Qh M] [Qk M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wQh
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) {A : ℝ}
    (awQ :
      letI := C.limit.carrier.topologicalSpace
      letI := C.limit.carrier.chartedSpace
      letI := C.limit.carrier.isManifold
      aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) C.limit.base < A)
    (ay2 :
      letI := C.limit.carrier.topologicalSpace
      letI := C.limit.carrier.chartedSpace
      letI := C.limit.carrier.isManifold
      |(C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF
        C.limit.base + 2 * (C.limit.flow.connection 0).z6 C.limit.base| < A) :
    ∀ᶠ k : ℕ in atTop,
      aje ((G).metric (p (C.subsequence k)).1)
        ((G).connection (p (C.subsequence k)).1) (p (C.subsequence k)).2 ≤
          A * ((G).scalar (p (C.subsequence k))) ^ (3 / 2 : ℝ) ∧
      |((G).connection (p (C.subsequence k)).1).laplacian
          ((G).connection (p (C.subsequence k)).1).aF (p (C.subsequence k)).2 +
        2 * ((G).connection (p (C.subsequence k)).1).z6 (p (C.subsequence k)).2| ≤
          A * ((G).scalar (p (C.subsequence k))) ^ 2 := by
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  let gradient : (G).point → ℝ := fun z =>
    aje ((G).metric z.1) ((G).connection z.1) z.2
  let evolution : (G).point → ℝ := fun z =>
    ((G).connection z.1).laplacian ((G).connection z.1).aF z.2 +
      2 * ((G).connection z.1).z6 z.2
  have hg := wNY R p mo aG4 C
    hJ C.limit.base
  have he := wNT R p mo aG4 C
    hJ C.limit.base
  filter_upwards [hg.eventually (eventually_lt_nhds awQ),
    he.abs.eventually (eventually_lt_nhds ay2)] with k hgk hek
  change gradient ((C.embedding k).aaF 0 (h0 k) C.limit.base) /
    ((G).scalar (p (C.subsequence k))) ^ (3 / 2 : ℝ) < A at hgk
  change |evolution ((C.embedding k).aaF 0 (h0 k) C.limit.base) /
    ((G).scalar (p (C.subsequence k))) ^ 2| < A at hek
  rw [C.ay7 k (h0 k)] at hgk hek
  have hq : 0 < ((G).scalar (p (C.subsequence k))) ^ 2 :=
    sq_pos_of_pos (mo (C.subsequence k))
  rw [abs_div, abs_of_pos hq] at hek
  exact ⟨((div_lt_iff₀ (Real.rpow_pos_of_pos (mo (C.subsequence k)) _)).mp hgk).le,
    ((div_lt_iff₀ hq).mp hek).le⟩
theorem wN7
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) {epsilon c A : ℝ}
    (awQ :
      letI := C.limit.carrier.topologicalSpace
      letI := C.limit.carrier.chartedSpace
      letI := C.limit.carrier.isManifold
      aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) C.limit.base < A)
    (ay2 :
      letI := C.limit.carrier.topologicalSpace
      letI := C.limit.carrier.chartedSpace
      letI := C.limit.carrier.isManifold
      |(C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF
        C.limit.base + 2 * (C.limit.flow.connection 0).z6 C.limit.base| < A)
    (ae8 : ∀ᶠ k : ℕ in atTop, Nonempty (aRg (F := G)
      (p (C.subsequence k)).1 (p (C.subsequence k)).2 epsilon c)) :
    ∀ᶠ k : ℕ in atTop, dT3 (G) epsilon c A (p (C.subsequence k)) := by
  filter_upwards [wQh R p mo aG4 C
    hJ awQ ay2, ae8] with k hk hc
  exact wOj (p (C.subsequence k)) hc hk.1 hk.2
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afaH :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaI :
    Qj ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afaJ :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afaK :
    Qj ℝ (afh 3) := Prod.normedSpace
theorem wJK (P : aqZ.{u})
    (C : ℝ) (u v : E) {model : Set (afh 3)} (oq : Ql model)
    (aby : model ⊆ bk6 C u v)
    {K H r alpha beta Z : ℝ} (hK : 0 < K) (hH : 0 < H) (hr : 0 < r)
    (aal : 0 < alpha) (aam : 0 ≤ beta) (hZ : 1 ≤ Z) :
    ∃ delta tau : ℝ, 0 < delta ∧ 0 < tau ∧
      ∀ (M : Type u) [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ {a T : ℝ}, 0 ≤ a → a < T → T ≤ H → T - a ≤ tau →
      ∀ F : bY 3 M (Icc 0 T),
      ∀ e : Qu (𝓡 3) (𝓡 3) E M ∞,
      (∀ j ≤ 2, ∀ y ∈ e.target, (F.connection 0).aah j y ≤ K) →
      ∀ {V : Set E}, IsOpen V → V ⊆ e.source →
      (∀ y ∈ V, Ql (closure ((F.metric 0).ball (e y) r))) →
      (∀ y ∈ V, closure ((F.metric 0).ball (e y) r) ⊆ e.target) →
      (∀ y ∈ V, ∀ w, alpha * ‖w‖ ^ 2 ≤ (F.metric 0).c7 e y w w) →
      (∀ y ∈ V, ∀ w, (F.metric 0).c7 e y w w ≤ beta * ‖w‖ ^ 2) →
      (∀ y ∈ V, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j ((F.metric 0).c7 e) y‖ ≤ Z) →
      ∀ x ∈ V, ∀ J ∈ model,
      ‖aax ((F.metric a).c7 e) x - J‖ ≤ delta →
      (∀ c ∈ Ioc a T,
        (∀ s ∈ Ico a c, ∃ p q : Qg (𝓡 3) (e x),
          aO.afl (F.metric s) (e x) p q ∧
          (F.connection s).oH (e x) p q <
            C⁻¹ * (F.connection s).aF (e x)) →
        ∀ s ∈ Icc (0 : ℝ) c, ∀ y ∈ e.target, (F.connection s).iQ y ≤ K) →
      (∀ t ∈ Icc a T,
        aax ((F.metric t).c7 e) x ∈ bk6 C u v) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ e.target, (F.connection t).iQ y ≤ K) := by
  obtain ⟨_, L, _, hL, hmod⟩ := lMe P 2 hK hH hr aal aam hZ
  obtain ⟨d, tau, hd, kB, bs7⟩ :=
    pqz C u v oq aby hL
  obtain ⟨d0, hd0, lMf⟩ := jOx C u v oq aby
  refine ⟨min d d0, tau, lt_min hd hd0, kB, ?_⟩
  intro M _ _ _ _ _ a T ha haT hTH b2c F e z5 V hV hsub hcompact lU
    jG j4 qO x hx J hJ iJ dcT
  let f : ℝ → afh 3 := fun t => aax ((F.metric t).c7 e) x
  have hinv : ∀ y ∈ e.source, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible := by
    intro y hy
    exact ⟨(e.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  have adH (s : ℝ) (hs : f s ∈ bk6 C u v) :
      ∃ p q : Qg (𝓡 3) (e x),
        aO.afl (F.metric s) (e x) p q ∧
        (F.connection s).oH (e x) p q <
          C⁻¹ * (F.connection s).aF (e x) :=
    jOy (F.metric s) (F.connection s)
      e.open_source e.contMDiffOn hinv (hsub hx) C u v hs
  have hcont : Qn f (Icc a T) :=
    (jOz (uniqueDiffOn_Icc (ha.trans_lt haT)) F
      e.open_source e.contMDiffOn (hsub hx)).mono (Icc_subset_Icc ha le_rfl)
  have hstart : f a ∈ bk6 C u v :=
    lMf J hJ _ (iJ.trans (min_le_right _ _))
  have aas : MapsTo f (Icc a T) (bk6 C u v) := by
    apply hcont.po4 (lMg C u v) hstart
    intro c hc bFZ
    have hc0 : 0 < c := ha.trans_lt hc.1
    have kq := dcT c hc (fun s hs => adH s (bFZ hs))
    let G := Poincare.Geometry.bY.ad8.asr F
      (Icc_subset_Icc le_rfl hc.2) ordConnected_Icc (Icc_infinite hc0).nontrivial
    have hshift : a + (c - a) = c := by ring
    have hlast := bs7 (fun s => (F.metric (a + s)).c7 e) x J hJ
      (by simpa only [add_zero] using iJ.trans (min_le_left _ _))
      (c - a) (sub_nonneg.mpr hc.1.le) (by linarith only [hc.2, b2c])
      (fun j hj => by
        have h := (hmod M hc0 (hc.2.trans hTH) G e kq z5 hV hsub hcompact
          lU jG j4 qO j hj x hx).2 a ⟨ha, hc.1.le⟩ c ⟨hc0.le, le_rfl⟩
        simpa only [G, Poincare.Geometry.bY.ad8.asr, add_zero,
          hshift, abs_of_nonneg (sub_nonneg.mpr hc.1.le)] using h)
    simpa only [hshift] using hlast
  refine ⟨fun t ht => aas ht, ?_⟩
  exact dcT T ⟨haT, le_rfl⟩ (fun s hs => adH s (aas ⟨hs.1, hs.2.le⟩))
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afaD : Qe Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaE : Qj ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta R : ℕ → ℝ)
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) (R n))
theorem wJo (jh : Tendsto eta atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ‖fderiv ℝ (D n).aMl 0‖ ≤ C := by
  obtain ⟨c, hc, hbound⟩ := azy.pqp
    g₀ (isCompact_singleton (x := (0 : E)))
  obtain ⟨delta, hdelta, hdomain⟩ := flw
    g₀ (isCompact_singleton (x := (0 : E))) 0
  refine ⟨Real.sqrt c⁻¹, Real.sqrt_pos.mpr (inv_pos.mpr hc), ?_⟩
  filter_upwards [jh.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    hdelta))] with n hn
  apply wGf hc
    (fun v => hbound (S n) (g n) (tip n) (scale n) (eta n) (Q n)
      (hn.le.trans (min_le_left _ _))
      ((hdomain (eta n) (Q n).aIP (hn.le.trans (min_le_right _ _))).2)
      0 (mem_singleton 0) v)
    (fderiv ℝ (D n).aMl 0) (D n).pqq
theorem wJp (jh : Tendsto eta atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ L₀ : E ≃L[ℝ] E,
      Tendsto (fun n => fderiv ℝ (D (φ n)).aMl 0) atTop
        (𝓝 L₀.toContinuousLinearMap) ∧
      ∀ v w, g₀.metric.inner 0 (L₀ v) (L₀ w) = inner ℝ v w := by
  have hzero : TendstoUniformlyOn (fun n => (Q n).a0U)
      g₀.metric.jd atTop ({0} : Set E) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → E)).comp_tendstoUniformlyOn
        (gE2 g₀ S g tip scale eta Q jh 0
          (isCompact_singleton (x := (0 : E))))
  obtain ⟨C, _, hC⟩ := wJo g₀ S g tip scale eta R Q D jh
  exact wGh (hzero.tendsto_at (mem_singleton 0))
    (fun n => fderiv ℝ (D n).aMl 0) (fun n => (D n).pqq) hC
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
theorem wE2
    {F : kW.{u}} {origin scale b0 B : ℝ}
    {U : Set (F.slice origin).carrier}
    (e0 : rJ F (F.slice origin) origin scale (Ico 0 b0) U)
    (hb0 : 0 < b0) (hbB : b0 ≤ B)
    (z5 : ∀ h x, x ∈ U → HEq (e0.forward 0 h x) x) :
    ∃ c : ℝ, 0 < c ∧ c ≤ B ∧
      ∃ E : rJ F (F.slice origin) origin scale (Ico 0 c) U,
        (∀ h x, x ∈ U → HEq (E.forward 0 h x) x) ∧
        (∀ s (hs : s ∈ Ico 0 b0) (hs' : s ∈ Ico 0 c), ∀ x ∈ U,
          E.forward s hs' x = e0.forward s hs x) ∧
        ∀ d : ℝ, c < d → d ≤ B →
          ¬ ∃ E' : rJ F (F.slice origin) origin scale (Ico 0 d) U,
            ∀ h x, x ∈ U → HEq (E'.forward 0 h x) x := by
  classical
  let S : Set ℝ := {b | 0 < b ∧ b ≤ B ∧
    ∃ e : rJ F (F.slice origin) origin scale (Ico 0 b) U,
      ∀ h x, x ∈ U → HEq (e.forward 0 h x) x}
  have lKT : b0 ∈ S := ⟨hb0, hbB, e0, z5⟩
  have hne : S.Nonempty := ⟨b0, lKT⟩
  have hbounded : BddAbove S := ⟨B, fun _ hb => hb.2.1⟩
  let c := sSup S
  have iqm : b0 ≤ c := le_csSup hbounded lKT
  have hc : 0 < c := hb0.trans_le iqm
  have hcB : c ≤ B := csSup_le hne (fun _ hb => hb.2.1)
  let family (i : S) : rJ F (F.slice origin) origin scale (Ico 0 i.1) U :=
    Classical.choose i.2.2.2
  have acg (i : S) : ∀ h x, x ∈ U → HEq ((family i).forward 0 h x) x :=
    Classical.choose_spec i.2.2.2
  have hcover : ∀ s ∈ Ico 0 c, ∃ i : S, s < i.1 := by
    intro s hs
    obtain ⟨b, hb, hsb⟩ := exists_lt_of_lt_csSup hne hs.2
    exact ⟨⟨b, hb⟩, hsb⟩
  have oC : ∀ i j : S, ∀ (hi : 0 < i.1) (hj : 0 < j.1), ∀ x ∈ U,
      (family i).forward 0 ⟨le_rfl, hi⟩ x = (family j).forward 0 ⟨le_rfl, hj⟩ x := by
    intro i j hi hj x hx
    exact eq_of_heq ((acg i _ x hx).trans (acg j _ x hx).symm)
  obtain ⟨E, hagree⟩ := wEO (fun i : S => i.1) family hc hcover oC
  have pom : ∀ h x, x ∈ U → HEq (E.forward 0 h x) x := by
    intro h x hx
    rw [hagree ⟨b0, lKT⟩ 0 ⟨le_rfl, hb0⟩ h x hx]
    exact acg _ _ x hx
  refine ⟨c, hc, hcB, E, pom, ?_, ?_⟩
  · intro s hs hs' x hx
    apply ebb E e0 hs.1
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hs'.2⟩)
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hs.2⟩) x hx hx
    exact eq_of_heq ((pom _ x hx).trans (z5 _ x hx).symm)
  · intro d hcd hdB hext
    have hdS : d ∈ S := ⟨hc.trans hcd, hdB, hext⟩
    exact (not_lt_of_ge (le_csSup hbounded hdS)) hcd
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" => cZ
noncomputable def bPW (g₀ : k5) (L : E ≃L[ℝ] E) :
    E → E := L.symm ∘ dEh g₀
theorem fUU (g₀ : k5) (L : E ≃L[ℝ] E) :
    ContDiff ℝ ∞ (bPW g₀ L) :=
  L.symm.contDiff.comp (wLe g₀)
theorem lL9
    (g₀ : k5) (L : E ≃L[ℝ] E) (v : E) :
    bPW g₀ L (bTQ g₀ L v) = v := by
  simp only [bPW, bTQ, Function.comp_apply,
    jOM, ContinuousLinearEquiv.symm_apply_apply]
theorem lMd
    (g₀ : k5) (L : E ≃L[ℝ] E) (v : E) :
    bTQ g₀ L (bPW g₀ L v) = v := by
  simp only [bPW, bTQ, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply, wLf]
theorem pqY (g₀ : k5) (L : E ≃L[ℝ] E)
    (hL : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w) (v : E) :
    g₀.metric.cV 0 (L v) = ‖v‖ := by
  rw [RiemannianMetric.cV, hL, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]
theorem pqw
    (g₀ : k5) (L : E ≃L[ℝ] E)
    (hL : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w)
    {r : ℝ} (hr : 0 < r) :
    bTQ g₀ L '' Metric.ball 0 r = g₀.metric.ball 0 r := by
  have hframe : L '' Metric.ball 0 r = {v | g₀.metric.cV 0 v < r} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      change g₀.metric.cV 0 (L v) < r
      rw [pqY g₀ L hL]
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    · intro hw
      refine ⟨L.symm w, ?_, L.apply_symm_apply w⟩
      rw [Metric.mem_ball, dist_zero_right, ← pqY g₀ L hL,
        L.apply_symm_apply]
      exact hw
  calc
    bTQ g₀ L '' Metric.ball 0 r =
        cbU g₀ '' (L '' Metric.ball 0 r) :=
      (image_image (cbU g₀) L (Metric.ball 0 r)).symm
    _ = g₀.metric.ball 0 r := by
      rw [hframe]
      exact wLg g₀ hr
theorem pqx
    (g₀ : k5) (L : E ≃L[ℝ] E)
    (hL : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w)
    {r : ℝ} (hr : 0 < r) :
    bPW g₀ L '' g₀.metric.ball 0 r = Metric.ball 0 r := by
  rw [← pqw g₀ L hL hr, image_image]
  simp only [lL9, image_id']
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem pqQ (F : kW.{u})
    {a b : ℝ} (S : az4 F.slice F.metric a b) :
    S.flow.metric a = F.metric a := by
  have h : (S.flow.metric a).inner = (F.metric a).inner := by
    funext x
    ext v w
    exact wKR F S x v w
  cases h1 : S.flow.metric a
  cases h2 : F.metric a
  rw [h1, h2] at h
  congr
theorem wKS
    (e : rJ F C origin scale I U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    (r0 : ℝ) (hr0 : r0 ∈ I)
    (c : ℝ) (hc : c ∈ I) (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (hfree : Disjoint F.lG
      (Ioo (F.event (origin + c / scale) hT).kQ (origin + c / scale)))
    (r : ℝ) (hr : r ∈ I)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    {b : ℝ} (hTb : origin + c / scale < b)
    (hJ : Icc (origin + c / scale) b ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc (origin + c / scale) b))
    {t : ℝ} (ht : scale * (t - origin) ∈ I)
    (ht' : t ∈ Ioo (F.event (origin + c / scale) hT).kQ b)
    {x : E} (hx : x ∈ V) :
    brf e f r0 hr0 (t, x) =
      cBS (F.event (origin + c / scale) hT)
        (F.am3 (origin + c / scale) b hTb hJ hNo).flow
        (((F.event (origin + c / scale) hT).abr
          ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f) (t, x) := by
  by_cases aeP : t < origin + c / scale
  · have bJj : origin + (scale * (t - origin)) / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale) := by
      rw [eTL e]
      exact ⟨ht'.1.le, aeP⟩
    simpa only [brf, dif_pos ht, cBS,
      if_pos aeP, eTL e] using
        lLV e hV hf hmap hT hfree r hr hr'
          _ ht bJj hx
  · have wKT : origin + (scale * (t - origin)) / scale ∈ Icc (origin + c / scale) b := by
      rw [eTL e]
      exact ⟨le_of_not_gt aeP, ht'.2.le⟩
    simpa only [brf, dif_pos ht, cBS,
      if_neg aeP, eTL e] using
        wKU e hV hf hmap c hc hT r hr hr'
          hTb hJ hNo _ ht wKT hx
theorem wKV
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (f : Qu (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U)
    (r0 : ℝ) (hr0 : r0 ∈ I)
    (c : ℝ) (hc : c ∈ I) (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (hfree : Disjoint F.lG
      (Ioo (F.event (origin + c / scale) hT).kQ (origin + c / scale)))
    (r : ℝ) (hr : r ∈ I)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    {b : ℝ} (hTb : origin + c / scale < b)
    (hJ : Icc (origin + c / scale) b ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc (origin + c / scale) b))
    {J : Set ℝ} (hJI : ∀ t ∈ J, scale * (t - origin) ∈ I)
    (lMq : J ⊆ Ioo (F.event (origin + c / scale) hT).kQ b) :
    Qo ℝ ∞ (brf e f r0 hr0) (J ×ˢ f.source) ∧
      ∀ t ∈ J, ∀ x ∈ f.source,
        HasDerivWithinAt (fun s => brf e f r0 hr0 (s, x))
          (aaI.a5C 3 (aaI.aax
            (fun y => brf e f r0 hr0 (t, y)) x)) J t := by
  let event := F.event (origin + c / scale) hT
  let S := F.am3 (origin + c / scale) b hTb hJ hNo
  let A := (event.abr ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f
  have aEP : MapsTo f f.source U := fun _ hx => hmap (f.map_source hx)
  have hA : Qf (𝓡 3) (𝓡 3) ∞ A f.source :=
    (event.abr ⟨origin + r / scale, hr'⟩).symm.contMDiff.comp_contMDiffOn
      ((e.aa6 r hr).comp f.contMDiffOn aEP)
  have hret : MapsTo A f.source (interior event.acu) :=
    fun x hx => e.aVR c hc hT r hr hr' (f x) (aEP hx)
  have hi : ∀ x ∈ f.source, (mfderiv (𝓡 3) (𝓡 3) A x).IsInvertible := by
    intro x hx
    let d := (f.trans (aWD e hU r hr)).trans
      (event.abr ⟨origin + r / scale, hr'⟩).symm.toPartialDiffeomorph
    have hxd : x ∈ d.source := ⟨⟨hx, aEP hx⟩, mem_univ _⟩
    exact ⟨(d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hxd).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  have ahL := pqQ F S
  have heq (t : ℝ) (ht : t ∈ J) (x : E) (hx : x ∈ f.source) :
      brf e f r0 hr0 (t, x) =
        cBS event S.flow A (t, x) :=
    wKS e f.open_source f.contMDiffOn aEP r0 hr0
      c hc hT hfree r hr hr' hTb hJ hNo (hJI t ht) (lMq ht) hx
  refine ⟨?_, ?_⟩
  · exact ((pqR event S.flow hTb ahL f.open_source hA hret).mono
      (prod_mono lMq Subset.rfl)).congr (fun p hp => heq p.1 hp.1 p.2 hp.2)
  · intro t ht x hx
    have acP : (fun y => brf e f r0 hr0 (t, y)) =ᶠ[𝓝 x]
        (fun y => cBS event S.flow A (t, y)) := by
      filter_upwards [f.open_source.mem_nhds hx] with y hy
      exact heq t ht y hy
    rw [aaI.dnM acP]
    exact (wKW event S.flow hTb ahL f.open_source hA hret hi
      (lMq ht) hx).hasDerivWithinAt.congr_of_mem (fun s hs => heq s hs x hx) ht
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH.aZ3
local notation "E" => cZ
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta R : ℝ}
  {Q : azy g₀ S g tip scale eta}
theorem jOQ (D : aZ3 Q R) (v : E) :
    Q.aOH.cV tip (D.frame v) = ‖v‖ := by
  have hframe := D.lMC v v
  rw [Q.aOH.bHH] at hframe
  rw [RiemannianMetric.cV, hframe, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]
theorem wMa (D : aZ3 Q R) (v : E) :
    Qr (fun t : ℝ => extChartAt (𝓡 3) tip (D.map (t • v))) (D.frame v) 0 := by
  have hd0 : HasFDerivAt (fun w => extChartAt (𝓡 3) tip (D.map w))
      D.frame.toContinuousLinearMap ((0 : ℝ) • v) := by
    simpa only [zero_smul] using D.doj
  have hd := hd0.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)
  simpa only [Function.comp_def, id_eq, one_smul, ContinuousLinearEquiv.coe_coe] using hd
private theorem wMb
    {v : E} (hv : v ∈ Metric.ball 0 R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • v ∈ Metric.ball 0 R := by
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt (by simpa using hvR)
theorem wMc (D : aZ3 Q R)
    (hcompact : Ql (closure (Q.aOH.ball tip R)))
    {q : S.carrier} (hq : q ∈ Q.aOH.ball tip R) :
    ∃ v : E, v ∈ Metric.ball 0 R ∧ D.map v = q ∧
      ENNReal.ofReal ‖v‖ = Q.aOH.edist tip q := by
  obtain ⟨epsilon, hepsilon, γ, hγ, hγ0, hγ1, hmin⟩ :=
    Q.aOH.cro tip q D.radius_pos hcompact hq
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) (1 + epsilon) := by constructor <;> linarith
  let a := deriv (fun t => extChartAt (𝓡 3) tip (γ t)) 0
  have hγa : Qr (fun t => extChartAt (𝓡 3) tip (γ t)) a 0 :=
    (hγ.aQV hzero tip
      (by simpa only [hγ0] using mem_extChartAt_source tip)).1
  have hnorm : ENNReal.ofReal (Q.aOH.cV tip a) =
      Q.aOH.edist tip q := hγ.bxn
        hepsilon hγ0 hγa hmin
  let v := D.frame.symm a
  have gFg : ENNReal.ofReal ‖v‖ = Q.aOH.edist tip q := by
    rw [← D.jOQ v, D.frame.apply_symm_apply]
    exact hnorm
  have hv : v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    apply (ENNReal.ofReal_lt_ofReal_iff D.radius_pos).mp
    rw [gFg]
    exact hq
  have jxD : Q.aOH.og γ (Icc (0 : ℝ) 1) :=
    fun t ht => hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have jOR : Q.aOH.og (fun t : ℝ => D.map (t • v))
      (Icc (0 : ℝ) 1) := fun t ht => D.geodesic v hv t (wMb hv ht)
  have asP : D.map ((0 : ℝ) • v) = tip := by rw [zero_smul, D.map_zero]
  have wMd : Qr (fun t : ℝ => extChartAt (𝓡 3) tip (D.map (t • v))) a 0 := by
    simpa only [v, D.frame.apply_symm_apply] using D.wMa v
  have j6 := RiemannianMetric.eKp
    jxD jOR hγ0 asP hγa wMd
  refine ⟨v, hv, ?_, gFg⟩
  simpa only [one_smul] using j6.symm.trans hγ1
theorem image_ball (D : aZ3 Q R)
    (hcompact : Ql (closure (Q.aOH.ball tip R)))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    D.map '' Metric.ball 0 r = Q.aOH.ball tip r := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hd := D.jzW v ((Metric.ball_subset_ball hrR) hv) 1 (by simp)
    simp only [one_smul, ENNReal.ofReal_one, mul_one] at hd
    apply hd.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  · intro q hq
    have hqR : q ∈ Q.aOH.ball tip R :=
      hq.trans_le (ENNReal.ofReal_le_ofReal hrR)
    obtain ⟨v, _, hev, hnorm⟩ := D.wMc hcompact hqR
    refine ⟨v, ?_, hev⟩
    rw [Metric.mem_ball, dist_zero_right]
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mp
    rw [hnorm]
    exact hq
end PoincareMT.rH.aZ3
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance ae9b :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9c :
    Qj ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem iqU
    {M : Type*} [Qb M] [Qc E M]
    [Qd (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : E} (hx : x ∈ U) (u w v z : E) :
    aY3 (aax (g.c7 f) x) u w v z =
      D.jW (f x) (mfderiv (𝓡 3) (𝓡 3) f x u)
        (mfderiv (𝓡 3) (𝓡 3) f x w) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x z) := by
  obtain ⟨gE, DE, V, hV, hxV, hVU, d7⟩ :=
    RiemannianMetric.aIZ hU hx (g.c7 f)
      (fun y hy => (g.aii
        (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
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
  rw [← htwo, dBT DE]
  exact DE.bdj D hV (hf.mono hVU)
    (fun y hy a b => congrArg (fun B => B a b) (d7 y hy)) hxV u w v z
theorem ppO
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : E} (hx : x ∈ U) (k : ℝ) (u v : E)
    (hJ : aax (g.c7 f) x ∈ cS1 k u v) :
    let L := mfderiv (𝓡 3) (𝓡 3) f x
    0 < g.inner (f x) (L u) (L u) * g.inner (f x) (L v) (L v) -
      (g.inner (f x) (L u) (L v)) ^ 2 ∧
      k < D.oH (f x) (L u) (L v) := by
  refine ⟨hJ.2.1, ?_⟩
  unfold aO.oH
  apply (lt_div_iff₀ hJ.2.1).mpr
  rw [← iqU g D hU hf hinv hx]
  exact hJ.2.2
theorem wHP
    {M : Type*} [Qb M] [Qc E M]
    [Qd (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    {u v p q : Qg (𝓡 3) x} {k : ℝ}
    (huv : 0 < g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)
    (jG : k < D.oH x u v)
    (hp : p ∈ Submodule.span ℝ ({u, v} : Set (Qg (𝓡 3) x)))
    (hq : q ∈ Submodule.span ℝ ({u, v} : Set (Qg (𝓡 3) x)))
    (hpq : 0 < g.inner x p p * g.inner x q q - (g.inner x p q) ^ 2) :
    k < D.oH x p q := by
  let : Bundle.RiemannianBundle (Qg (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply (lt_div_iff₀ hpq).mpr
  exact wGd (M13.crx D x)
    (fun a b c d => D.awa x a b c d)
    (fun a b c d => D.ayW x a b c d)
    ((lt_div_iff₀ huv).mp jG) hp hq hpq
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
theorem ppo
    (P : aqZ.{u}) (C : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (F : kW.{u}) (t : ℝ)
      (x : (F.slice t).carrier),
      ajR F t x F.parameters.epsilon C →
      (¬ ∃ N : aBD (F.metric t) (F.connection t) C, x ∈ N.carrier) →
        |(F.connection t).laplacian (F.connection t).aF x +
            2 * (F.connection t).z6 x| ≤
          L * (F.connection t).aF x ^ 2 := by
  obtain ⟨ppp, wHo, ach⟩ := wHh P
  obtain ⟨ppq, _, aeV⟩ := wG3 P
  let L := max C (max ppp ppq)
  have hC : C ≤ L := le_max_left _ _
  have hN : ppp ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hR : ppq ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L, wHo.trans_le hN, ?_⟩
  intro F t x ae8 xO
  cases ae8 with
  | b9 N hcenter =>
      have cQ : N.b9.epsilon ≤ 1 / 200 :=
        N.aaX.le.trans F.parameters.a3g
      obtain ⟨hepsilon, horder⟩ := wHj N.b9.epsilon_pos cQ
      have h := ach N.b9 hepsilon horder N.b9.center
        (N.b9.abQ N.b9.aay)
      rw [N.a9U, hcenter] at h
      exact h.trans (mul_le_mul_of_nonneg_right hN (sq_nonneg _))
  | cap N _ hconstant aeS hx =>
      obtain ⟨B, hB, hbound⟩ := N.aUC
      have h := hbound x (N.aWy hx)
      rw [aeS] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        ((hB.le.trans hconstant).trans hC) (sq_nonneg _))
  | component N hx => exact (xO ⟨N, hx⟩).elim
  | round N hx =>
      exact (aeV (F.connection t) N F.parameters.a3g x hx).trans
        (mul_le_mul_of_nonneg_right hR (sq_nonneg _))
end PoincareMT.rH
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
theorem tln
    {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
    [Qh M] [Qk M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    [PreconnectedSpace M] {g : RiemannianMetric n M}
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qg (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {η : M → ℝ} (hη : Qp η) (hηc : HasCompactSupport η)
    (a1o : ∀ x, η x ∈ Icc 0 1) {B : ℝ} (hB : 0 ≤ B)
    (hsupport : ∀ x, 0 < η x → ∃ (U : Set M) (σ : M → ℝ),
      IsOpen U ∧ x ∈ U ∧ Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U ∧
      σ x = η x ∧ (∀ y ∈ U, σ y ≤ η y) ∧ -B ≤ D.laplacian σ x)
    {t : ℝ} (ht : 0 < t) (x : M) :
    η x - B * t ≤ ∫ y, aDy
      (fun j => Dirichlet.aC1 D (S j)) t x y ∂g.e6 := by
  have hK := fun j => Dirichlet.crM D (S j)
  have hmono := fun (t : ℝ) (ht : 0 < t) x y =>
    D.dlb S amW ht x y
  have hbdd := fun (t : ℝ) (ht : 0 < t) x y => D.eKa
    (NeZero.pos n) hc hk m5 S amW hcover ht x y
  obtain ⟨j, hj⟩ := hηc.elim_directed_cover Ω (fun j => (S j).isOpen)
    (by rw [hcover]; exact subset_univ _) amW.directed_le
  apply (Dirichlet.tlp
    D (S j) hη hηc hj a1o hB hsupport ht x).trans
  apply integral_mono ((hK j).fbR ht x)
    (b40.mass hK hmono hbdd ht x).1
  intro y
  exact b40.hy7 hbdd j ht x y
theorem til
    {m : ℕ} (hm : 0 < m) {M : Type*} [Qb M] [T3Space M]
    [Qh M] [Qk M]
    [Qc (Qa ℝ (Fin (m + 1))) M]
    [Qd (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
    {g : RiemannianMetric (m + 1) M} (D : aO g)
    (hc : mC g) {κ : ℝ} (hκ : 0 ≤ κ)
    (m5 : ∀ x (v : Qg (𝓡 (m + 1)) x),
      -(m : ℝ) * κ * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    (∫ y, aDy
      (fun j => Dirichlet.aC1 D (S j)) t x y ∂g.e6) = 1 := by
  have hk : 0 ≤ (m : ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) hκ
  have cPw : ∀ z (v : Qg (𝓡 (m + 1)) z),
      -((m : ℝ) * κ) * g.inner z v v ≤ D.e4 z v v := by
    simpa only [neg_mul] using m5
  have hK := fun j => Dirichlet.crM D (S j)
  have hmono := fun (s : ℝ) (hs : 0 < s) z y =>
    D.dlb S amW hs z y
  have hbdd := fun (s : ℝ) (hs : 0 < s) z y => D.eKa
    (Nat.succ_pos m) hc hk cPw S amW hcover hs z y
  apply le_antisymm (b40.mass hK hmono hbdd ht x).2
  let : Qm M := ⟨⟨x⟩⟩
  have hsupport := g.kNF D hm hc
    (Real.sqrt_nonneg κ) (by simpa only [Real.sq_sqrt hκ] using m5)
  obtain ⟨χ, A, B, C, hA, hB, hC, hχ, hanti, c7u, hone, hzero, hdA, hdB, hdC⟩ :=
    Poincare.Analysis.kSS
  have hself : g.edist x x = 0 := by
    let : Bundle.RiemannianBundle (Qg (𝓡 (m + 1)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
  let E := fun R : ℝ => B / R ^ 2 + C * (2 * (m : ℝ) / R + (m : ℝ) * Real.sqrt κ) / R
  have hbound (R : ℝ) (hR : 0 < R) :
      1 - E R * t ≤ ∫ y, aDy
        (fun j => Dirichlet.aC1 D (S j)) t x y ∂g.e6 := by
    have hs := g.n8l D x hχ hanti hone
      hA.le hB.le hC.le (Nat.cast_nonneg m) (Real.sqrt_nonneg κ) hR hdA hdB hdC
      (fun z hz => hsupport x z (by
        intro he; subst z; rw [hself, ENNReal.toReal_zero] at hz; linarith))
    have he := D.tln hc hk cPw S amW hcover
      (hχ.continuous.comp ((g.aSv x).div_const R))
      (g.n8k hc x hR hzero) (fun z => c7u _)
      (B := E R) (by dsimp [E]; positivity)
      (fun z _ => by
        obtain ⟨U, σ, hU, hzU, hσ, jmV, d2R, _, ab7⟩ := hs z
        exact ⟨U, σ, hU, hzU, hσ, jmV, d2R, ab7⟩) ht x
    simpa only [Function.comp_apply, hself, ENNReal.toReal_zero, zero_div,
      hone 0 (by norm_num)] using he
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he : Tendsto E atTop (𝓝 0) := by
    simpa only [E, div_eq_mul_inv, inv_pow, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_add, add_zero] using
      (tendsto_const_nhds.mul (hi.pow 2)).add
        ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hi).add tendsto_const_nhds)).mul hi)
  have hlim : Tendsto (fun R => 1 - E R * t) atTop (𝓝 1) := by
    simpa using (he.mul_const t).const_sub 1
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨1, fun R hR => hbound R (by linarith)⟩)
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.aO
theorem hy6
    (m : ℕ) (κ : ℝ) (hm : 0 < m) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [Qh M] [Qk M]
        [Qc (Qa ℝ (Fin (m + 1))) M]
        [Qd (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
        (g : RiemannianMetric (m + 1) M), mC g →
        ∀ D : aO g,
          (∀ x (v : Qg (𝓡 (m + 1)) x),
            -(m : ℝ) * κ * g.inner x v v ≤ D.e4 x v v) →
          ∀ (Ω : ℕ → Set M)
            (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j)),
            Monotone Ω → (⋃ j, Ω j) = univ →
            (∀ x t, 0 < t → t ≤ 1 →
              Integrable
                  (fun y => (g.edist x y).toReal *
                    aDy
                      (fun j => Dirichlet.aC1 D (S j)) t x y)
                  g.e6 ∧
                (∫ y, (g.edist x y).toReal *
                    aDy
                      (fun j => Dirichlet.aC1 D (S j)) t x y
                    ∂g.e6) ≤ C) ∧
            Tendsto
              (fun t => ⨆ x,
                ∫ y, (g.edist x y).toReal *
                  aDy
                    (fun j => Dirichlet.aC1 D (S j)) t x y
                  ∂g.e6)
              (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, afr⟩ :=
    tlA m κ hm hκ
  obtain ⟨C, hC, b0k⟩ :=
    PoincareMT.RiemannianMetric.tjv
      (m + 1) κ A 192 (by omega) hκ hA (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hc D m5 Ω S amW hcover
  let K := fun j => Dirichlet.aC1 D (S j)
  let H := aDy K
  have hK : ∀ j, Dirichlet.ckS D (Ω j) (K j) :=
    fun j => Dirichlet.crM D (S j)
  have hbdd : ∀ t, 0 < t → ∀ x y,
      BddAbove (range (fun j => K j t x y)) := by
    intro t ht x y
    exact D.eKa (by omega) hc
      (k := (m : ℝ) * κ) (by positivity)
      (fun z v => by simpa [mul_assoc] using m5 z v) S amW hcover ht x y
  have hmeas : ∀ t, 0 < t →
      Measurable (fun p : M × M => H t p.1 p.2) := by
    intro t ht
    let : SecondCountableTopology M := g.secondCountableTopology
    exact kS1 hK hbdd ht
  have hnonneg : ∀ t, 0 < t → ∀ x y, 0 ≤ H t x y := by
    intro t ht x y
    exact b40.nonneg hK hbdd ht x y
  have hH : ∀ t, 0 < t → t ≤ 1 → ∀ x,
      Measurable (fun y => H t x y) ∧ (∀ y, 0 ≤ H t x y) ∧
        (∀ y, H t x y ≤ A / g.e6.real (g.ball x (Real.sqrt t)) *
          Real.exp (-(g.edist x y).toReal ^ 2 / (192 * t))) := by
    intro t ht ht1 x
    refine ⟨?_, hnonneg t ht x, ?_⟩
    · change Measurable ((fun p : M × M => H t p.1 p.2) ∘ fun y => (x, y))
      exact (hmeas t ht).comp measurable_prodMk_left
    · intro y
      exact afr M g hc D m5 Ω S amW hcover t ht ht1 x y
  have cPw : ∀ z (v : Qg (𝓡 (m + 1)) z),
      -((((m + 1 : ℕ) : ℝ) - 1) * κ) * g.inner z v v ≤ D.e4 z v v := by
    intro z v
    simpa [Nat.cast_add] using m5 z v
  exact b0k M g hc D cPw (fun x y t => H t x y) hH
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open Bundle
open VectorField
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Elliptic.aXR
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
def cfd (g : RiemannianMetric n M)
    (e : Qi E M) (x : E) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => as3 g e x i j / g.zR e x
def dyG (g : RiemannianMetric n M)
    (e : Qi E M) (j : Fin n) (x : E) : ℝ :=
  (∑ i, aeK i (fun y => as3 g e y i j) x) /
    g.zR e x
theorem n7N
    (e : Qi E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target) (i j : Fin n) :
    Qo ℝ ∞ (fun x => cfd g e x i j) e.source := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  intro x hx
  have hρ := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)
  exact (((b4z e he hei i j).contDiffAt
    (e.open_source.mem_nhds hx)).div hρ.1 hρ.2.ne').contDiffWithinAt
theorem n7P
    (e : Qi E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target) (j : Fin n) :
    Qo ℝ ∞ (dyG g e j) e.source := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  intro x hx
  have hρ := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)
  have hs : ContDiffAt ℝ ∞ (fun x =>
      ∑ i, aeK i (fun y => as3 g e y i j) x) x := by
    apply ContDiffAt.sum
    intro i _
    exact (((b4z e he hei i j).contDiffAt
      (e.open_source.mem_nhds hx)).fderiv_right
        (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact (hs.div hρ.1 hρ.2.ne').contDiffWithinAt
theorem tjQ
    (e : Qi E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) (i j : Fin n) :
    cfd g e x i j =
      cfd g e x j i := by
  unfold cfd
  rw [eIf e he hei hx i j]
theorem tjR
    (e : Qi E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) (v : E) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, cfd g e x i j * v i * v j := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ := (g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)).2
  have heq : (∑ i, ∑ j, cfd g e x i j * v i * v j) =
      (∑ i, ∑ j, as3 g e x i j * v i * v j) /
        g.zR e x := by
    simp only [cfd, div_mul_eq_mul_div, Finset.sum_div]
  rw [heq]
  exact div_pos (eIg e he hei hx v hv) hρ
private theorem g8B (F : E →L[ℝ] ℝ) :
    F = ∑ j, F (EuclideanSpace.single j 1) • EuclideanSpace.proj j := by
  ext v
  have h := congrArg F ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, sum_apply,
    smul_apply, PiLp.proj_apply, mul_comm] using h.symm
theorem tjS
    (D : aO g) (e : Qi E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u : M → ℝ} {x : E} (hx : x ∈ e.source)
    (hu : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (e x)) (i : Fin n) :
    g.zR e x *
      WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient u) x) i =
      ∑ j, as3 g e x i j * aeK j (u ∘ e) x := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hA : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := ⟨hD.mfderiv hx, rfl⟩
  have hB := g.aVi (hD.mfderiv_injective hx)
  have oR : g.c7 e x
      (mpullback (𝓡 n) (𝓡 n) e (D.gradient u) x) = fderiv ℝ (u ∘ e) x := by
    ext v
    change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x
      ((mfderiv (𝓡 n) (𝓡 n) e x).inverse (D.gradient u (e x))))
      (mfderiv (𝓡 n) (𝓡 n) e x v) = _
    rw [hA.self_apply_inverse, D.aha]
    have h := congrArg (fun L => L v) (mvfderiv_comp x
      (hu.mdifferentiableAt (by simp)) (hD.mdifferentiableAt hx))
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
      ContinuousLinearMap.comp_apply] at h
    exact h.symm
  have ckC := congrArg (g.c7 e x).inverse oR
  rw [hB.inverse_apply_self] at ckC
  rw [ckC, g8B (fderiv ℝ (u ∘ e) x)]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum, as3, aeK, PiLp.proj_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem kSK
    (D : aO g) (e : Qi E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U)
    {x : E} (hx : x ∈ e.source) (hxu : e x ∈ U) :
    a3V (cfd g e)
      (dyG g e) (u ∘ e) x = D.laplacian u (e x) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ := (g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)).2
  have eGT := hu.contMDiffAt (hU.mem_nhds hxu)
  have tjT : ContDiffAt ℝ ∞ (u ∘ e) x :=
    contMDiffAt_iff_contDiffAt.mp
      (eGT.comp x (he.contMDiffAt (e.open_source.mem_nhds hx)))
  have hA (i j : Fin n) :=
    ((b4z (g := g) e he hei i j).contDiffAt
      (e.open_source.mem_nhds hx))
  have hpartial (j : Fin n) : ContDiffAt ℝ ∞ (aeK j (u ∘ e)) x :=
    (tjT.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have ad7 (i j : Fin n) :
      aeK i (fun y => as3 g e y i j *
        aeK j (u ∘ e) y) x =
      as3 g e x i j * aeK i (aeK j (u ∘ e)) x +
        aeK i (fun y => as3 g e y i j) x *
          aeK j (u ∘ e) x := by
    have hp := fderiv_fun_mul ((hA i j).differentiableAt (by simp))
      ((hpartial j).differentiableAt (by simp))
    have hp' := congrArg (fun L : E →L[ℝ] ℝ =>
      L (EuclideanSpace.single i 1)) hp
    simpa only [aeK, add_apply, smul_apply, smul_eq_mul, mul_comm] using hp'
  have aqc (i : Fin n) : (fun y => g.zR e y *
      WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient u) y) i) =ᶠ[𝓝 x]
      (fun y => ∑ j, as3 g e y i j * aeK j (u ∘ e) y) := by
    filter_upwards [e.open_source.mem_nhds hx,
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).eventually
        (hU.mem_nhds hxu)] with y hys hyu
    exact tjS D e he hei hys
      (hu.contMDiffAt (hU.mem_nhds hyu)) i
  have hsum : g.zR e x * D.laplacian u (e x) =
      ∑ i, ∑ j, (as3 g e x i j *
        aeK i (aeK j (u ∘ e)) x +
          aeK i (fun y => as3 g e y i j) x *
            aeK j (u ∘ e) x) := by
    rw [D.e9Q e he hei hx eGT]
    apply Finset.sum_congr rfl
    intro i _
    rw [(aqc i).fderiv_eq, fderiv_fun_sum
      (fun j _ => ((hA i j).mul (hpartial j)).differentiableAt (by simp))]
    simp only [sum_apply, EuclideanSpace.basisFun_apply]
    exact Finset.sum_congr rfl (fun j _ => ad7 i j)
  apply (mul_left_cancel₀ hρ.ne')
  rw [hsum]
  unfold a3V cfd dyG
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← add_div]
  rw [mul_div_cancel₀ _ hρ.ne']
  simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i =>
    aeK i (fun y => as3 g e y i j) x *
      aeK j (u ∘ e) x)]
theorem tjU [T3Space M]
    (D : aO g) {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (D.laplacian u) U := by
  intro x hx
  obtain ⟨v, hv, -, -, hvu⟩ := dMM hU hu hx
  have hlocal : D.laplacian u =ᶠ[𝓝 x] D.laplacian v := by
    filter_upwards [hvu.eventually_nhds] with y hy
    have hy' : v =ᶠ[𝓝 y] u := hy
    exact D.aUf hy'.symm
  exact ((D.bBM hv x).congr_of_eventuallyEq hlocal).contMDiffWithinAt
theorem tjV [T3Space M]
    (D : aO g) {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U) (j : ℕ) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ ((D.laplacian)^[j] u) U := by
  induction j with
  | zero => exact hu
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact tjU D hU ih
theorem n7Q [T3Space M]
    (D : aO g) (e : Qi E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {U : Set M} (hU : IsOpen U) {u : M → ℝ}
    (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U)
    {V : Set E} (hV : IsOpen V) (hVs : V ⊆ e.source) (hVU : e '' V ⊆ U) (j : ℕ) :
    EqOn ((a3V (cfd g e)
      (dyG g e))^[j] (u ∘ e))
      (fun x => ((D.laplacian)^[j] u) (e x)) V := by
  induction j with
  | zero => intro x hx; rfl
  | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hlocal : ((a3V (cfd g e)
          (dyG g e))^[j] (u ∘ e)) =ᶠ[𝓝 x]
          (fun y => ((D.laplacian)^[j] u) (e y)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hx, ih⟩
      rw [g8T _ _ hlocal]
      exact kSK D e he hei hU
        (tjV D hU hu j) (hVs hx) (hVU (mem_image_of_mem e hx))
open MeasureTheory
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
namespace PoincareMT.q6
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
open scoped Bundle in
theorem nTO [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {k : ℕ} (e : M → Qa ℝ (Fin k))
    (he : Qt (𝓡 n) (𝓡 k) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 k) e x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x (v : Qg (𝓡 n) x),
      c * g.inner x v v ≤ ‖(show EuclideanSpace ℝ (Fin k) from
        mfderiv (𝓡 n) (𝓡 k) e x v)‖ ^ 2 := by
  classical
  let : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qg (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let S : Set (Qq (𝓡 n) M) := {v | v.1 ∈ (univ : Set M) ∧ ‖v.2‖ = 1}
  let F : Qq (𝓡 n) M → ℝ := fun v =>
    ‖(show EuclideanSpace ℝ (Fin k) from mfderiv (𝓡 n) (𝓡 k) e v.1 v.2)‖ ^ 2
  have hS : Ql S := Poincare.VectorBundle.kME isCompact_univ 1
  have hF : Qp F := by
    have h := ((tangentBundleModelSpaceHomeomorph (𝓡 k)).continuous.comp
      (he.continuous_tangentMap (by simp))).snd.norm.pow 2
    exact h
  have hpos (v : Qq (𝓡 n) M) (hv : v ∈ S) : 0 < F v := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro hzero
    have hz : v.2 = 0 := hi v.1 (by simpa only [map_zero] using hzero)
    have hn := hv.2
    rw [hz, norm_zero] at hn
    norm_num at hn
  let K := F '' S ∪ {1}
  have hK : Ql K := (hS.image hF).union isCompact_singleton
  obtain ⟨c, hc, faE⟩ := hK.exists_isMinOn ⟨1, Or.inr (mem_singleton 1)⟩
    continuous_id.continuousOn
  have hcpos : 0 < c := by
    rcases hc with ⟨v, hv, rfl⟩ | hc
    · exact hpos v hv
    · simpa only [mem_singleton_iff] using hc ▸ (show (0 : ℝ) < 1 by norm_num)
  refine ⟨c, hcpos, fun x v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hunit : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']
  have hb : c ≤ F ⟨x, (‖v‖⁻¹ : ℝ) • v⟩ :=
    faE (Or.inl ⟨⟨x, (‖v‖⁻¹ : ℝ) • v⟩, ⟨mem_univ x, hunit⟩, rfl⟩)
  dsimp only [F] at hb
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp), mul_pow,
    inv_pow] at hb
  have h := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)
  rw [mul_assoc, mul_comm (‖(show EuclideanSpace ℝ (Fin k) from
      mfderiv (𝓡 n) (𝓡 k) e x v)‖ ^ 2),
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hvp.ne'), one_mul] at h
  have hn : g.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [hn]
  exact h
private theorem sQ3 {g : RiemannianMetric n M}
    (D : _root_.PoincareMT.aO g) {s : M → ℝ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s)
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) (p : aW)
    (ai3 : let u := extChartAt (𝓡 n) (φ p) ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) (φ p)).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) p = 0) :
    (∑ i : Fin 2, fderiv ℝ (fderiv ℝ (s ∘ φ)) p (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
    ∑ i : Fin 2, D.k8 s (φ p)
      (mfderiv (𝓡 2) (𝓡 n) φ p (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderiv (𝓡 2) (𝓡 n) φ p (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let c := extChartAt (𝓡 n) (φ p)
  let u := c ∘ φ
  let r := s ∘ c.symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let Γ := abq.aaZ (g.c7 c.symm)
  have hx : u p ∈ c.target := c.map_source (mem_extChartAt_source _)
  have hcu : c.symm (u p) = φ p := c.left_inv (mem_extChartAt_source _)
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (φ p) := contMDiffAt_extChartAt
  have hcs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm (u p) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) (φ p) hx).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
  have hu : ContDiffAt ℝ 2 u p :=
    (contMDiffAt_iff_contDiffAt.mp (hc.comp p (hφ p))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hr : ContDiffAt ℝ 2 r (u p) :=
    (contMDiffAt_iff_contDiffAt.mp ((hs _).comp _ hcs)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdu : fderiv ℝ u p = mfderiv (𝓡 2) (𝓡 n) φ p := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv (𝓡 2) (𝓡 n) (c ∘ φ) p = _
    rw [mfderiv_comp p (hc.mdifferentiableAt (by simp)) ((hφ p).mdifferentiableAt (by simp))]
    change (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (φ p)) (φ p)).comp _ = _
    rw [mfderiv_extChartAt_self, ContinuousLinearMap.id_comp]
  have hci : mfderiv (𝓡 n) (𝓡 n) c.symm (u p) = ContinuousLinearMap.id ℝ _ := by
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := φ p)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  have hH (i : Fin 2) : D.k8 s (φ p) (fderiv ℝ u p (e i)) (fderiv ℝ u p (e i)) =
      fderiv ℝ (fderiv ℝ r) (u p) (fderiv ℝ u p (e i)) (fderiv ℝ u p (e i)) -
        fderiv ℝ r (u p) (Γ (u p) (fderiv ℝ u p (e i)) (fderiv ℝ u p (e i))) := by
    have hh := D.gmn (φ p) hx (hs _) (fderiv ℝ u p (e i)) (fderiv ℝ u p (e i))
    change D.k8 s (c.symm (u p))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (u p) (fderiv ℝ u p (e i)))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (u p) (fderiv ℝ u p (e i))) = _ at hh
    rw [hci] at hh
    change D.k8 s (c.symm (u p)) (fderiv ℝ u p (e i)) (fderiv ℝ u p (e i)) = _ at hh
    rw [hcu] at hh
    exact hh
  have hmem : ∀ᶠ x in 𝓝 p, φ x ∈ c.source := hφ.continuous.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  have heq : r ∘ u =ᶠ[𝓝 p] s ∘ φ := by
    filter_upwards [hmem] with x hx
    exact congrArg s (c.left_inv hx)
  have ht : (fderiv ℝ (fderiv ℝ u) p (e 0) (e 0) +
      Γ (u p) (fderiv ℝ u p (e 0)) (fderiv ℝ u p (e 0))) +
      (fderiv ℝ (fderiv ℝ u) p (e 1) (e 1) +
      Γ (u p) (fderiv ℝ u p (e 1)) (fderiv ℝ u p (e 1))) = 0 := by
    change (∑ i : Fin 2, ah8.aco Γ u
      (fun x => fderiv ℝ u x (e i)) (e i) p) = 0 at ai3
    simp only [ah8.aco, ckt hu, Fin.sum_univ_two] at ai3
    exact ai3
  have ht' := congrArg (fderiv ℝ r (u p)) ht
  simp only [map_add, map_zero] at ht'
  rw [← heq.fderiv.fderiv_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    dj9 hr hu, dj9 hr hu, ← hdu]
  erw [hH 0, hH 1]
  linarith only [ht']
theorem sQ4 [CompactSpace M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g)
    {s : M → ℝ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : aW → M), ContMDiff (𝓡 2) (𝓡 n) ∞ φ →
      ∀ p : aW,
      (let u := extChartAt (𝓡 n) (φ p) ∘ φ
       let Γ := abq.aaZ
         (g.c7 (extChartAt (𝓡 n) (φ p)).symm)
       ∑ i : Fin 2, ah8.aco Γ u
         (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ i))
           (EuclideanSpace.basisFun (Fin 2) ℝ i) p = 0) →
      |∑ i : Fin 2, fderiv ℝ (fderiv ℝ (s ∘ φ)) p (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ B * agl g φ p := by
  obtain ⟨B, hB, hbound⟩ := D.g72 hs isCompact_univ
  refine ⟨2 * B, by positivity, fun φ hφ p ai3 => ?_⟩
  rw [sQ3 D hs hφ p ai3]
  calc
    _ ≤ ∑ i : Fin 2, |D.k8 s (φ p)
        (mfderiv (𝓡 2) (𝓡 n) φ p (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 n) φ p (EuclideanSpace.basisFun (Fin 2) ℝ i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, B * xZ g φ p i i :=
      Finset.sum_le_sum fun i _ => hbound (φ p) (mem_univ _) _
    _ = _ := by
      simp only [agl, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      ring
theorem sQ5 [CompactSpace M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) {k : ℕ}
    {e : M → EuclideanSpace ℝ (Fin k)} (he : ContMDiff (𝓡 n) (𝓡 k) ∞ e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : aW → M), ContMDiff (𝓡 2) (𝓡 n) ∞ φ →
      ∀ p : aW,
      (let u := extChartAt (𝓡 n) (φ p) ∘ φ
       let Γ := abq.aaZ
         (g.c7 (extChartAt (𝓡 n) (φ p)).symm)
       ∑ i : Fin 2, ah8.aco Γ u
         (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 2) ℝ i))
           (EuclideanSpace.basisFun (Fin 2) ℝ i) p = 0) →
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ (e ∘ φ)) p (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ B * agl g φ p := by
  have hs (j : Fin k) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => e x j) :=
    (contMDiff_iff_contDiff.mpr (EuclideanSpace.proj j).contDiff).comp he
  choose B hB hbound using fun j : Fin k => sQ4 D (hs j)
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), fun φ hφ p ai3 => ?_⟩
  let U := e ∘ φ
  let W := ∑ i : Fin 2, fderiv ℝ (fderiv ℝ U) p (EuclideanSpace.basisFun (Fin 2) ℝ i)
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have hU : ContDiff ℝ ∞ U := contMDiff_iff_contDiff.mp (he.comp hφ)
  have hc (j : Fin k) : W j =
      ∑ i : Fin 2, fderiv ℝ (fderiv ℝ ((fun x => e x j) ∘ φ)) p
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    simp only [W, WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    let L := EuclideanSpace.proj (𝕜 := ℝ) j
    change _ = fderiv ℝ (fderiv ℝ (L ∘ U)) p _ _
    rw [dj9 (L.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (hU.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    have hL : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [hL]
    erw [fderiv_const]
    change _ = 0 + _
    exact (zero_add _).symm
  calc
    ‖W‖ = ‖∑ j, b.repr W j • b j‖ := congrArg norm (b.sum_repr W).symm
    _ ≤ ∑ j, ‖b.repr W j • b j‖ := norm_sum_le _ _
    _ = ∑ j, |W j| := by simp only [norm_smul, b, EuclideanSpace.basisFun_repr,
      Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one]
    _ ≤ ∑ j, B j * agl g φ p := by
      apply Finset.sum_le_sum
      intro j _
      rw [hc j]
      exact hbound j φ hφ p ai3
    _ = _ := (Finset.sum_mul _ _ _).symm
private theorem sQ6 {a c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {E H H' : ℝ → ℝ} (hE : Qp E) (hH : Qp H) (hH' : Qp H')
    (hEi : IntegrableOn E (Ioi a)) (hEn : ∀ t > a, 0 ≤ E t)
    (hder : ∀ t > a, Qr H (H' t) t)
    (jG : ∀ t > a, c * E t ≤ H' t)
    (hbound : ∀ t > a, |H t| ≤ C * E t) :
    ∀ s > a, ∀ t ≥ s, (∫ x in Ioi t, E x) ≤
      (∫ x in Ioi s, E x) * Real.exp (-(c / C) * (t - s)) := by
  have hHi : IntegrableOn H (Ioi a) := (hEi.const_mul C).mono'
    hH.aestronglyMeasurable.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs] using hbound t ht)
  have hmono : MonotoneOn H (Ioi a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a) hH.continuousOn
    · intro t ht
      exact (hder t (by simpa only [interior_Ioi, mem_Ioi] using ht)).hasDerivWithinAt
    · intro t ht
      have ht' : a < t := by simpa only [interior_Ioi, mem_Ioi] using ht
      exact (mul_nonneg hc.le (hEn t ht')).trans (jG t ht')
  have atw (s : ℝ) (hs : a < s) : H s ≤ 0 := by
    by_contra h
    have agR : 0 < H s := lt_of_not_ge h
    have hci : IntegrableOn (fun _ : ℝ => H s) (Ioi s) :=
      (hHi.mono_set (Ioi_subset_Ioi hs.le)).mono' aestronglyMeasurable_const (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_pos agR]
        exact hmono hs (hs.trans ht) ht.le)
    rcases integrable_const_iff.mp hci with hz | hf
    · exact agR.ne' hz
    · have hh := hf.measure_univ_lt_top
      simp only [Measure.restrict_apply_univ, Real.volume_Ioi, lt_self_iff_false] at hh
  let F := fun t => ∫ x in Ioi t, E x
  have htail (s : ℝ) (hs : a < s) : c * F s ≤ C * E s := by
    have hfinite (t : ℝ) (hst : s ≤ t) : c * (∫ x in s..t, E x) ≤ -H s := by
      have h := intervalIntegral.integral_mono_on hst
        ((hE.intervalIntegrable (μ := volume) s t).const_mul c)
        (hH'.intervalIntegrable (μ := volume) s t)
        (fun x hx => jG x (hs.trans_le hx.1))
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_)
          (hH'.intervalIntegrable s t)] at h
      · linarith only [h, atw t (hs.trans_le hst)]
      · rw [uIcc_of_le hst] at hx
        exact hder x (hs.trans_le hx.1)
    have ht : c * F s ≤ -H s := le_of_tendsto
      ((intervalIntegral_tendsto_integral_Ioi s (hEi.mono_set (Ioi_subset_Ioi hs.le))
        tendsto_id).const_mul c)
      ((eventually_ge_atTop s).mono fun t ht => hfinite t ht)
    exact ht.trans ((neg_le_abs _).trans (hbound s hs))
  have hFeq (s : ℝ) (hs : a ≤ s) : F s = F a - ∫ x in a..s, E x := by
    have h := intervalIntegral.integral_interval_add_Ioi hEi
      (hEi.mono_set (Ioi_subset_Ioi hs))
    change (∫ x in a..s, E x) + F s = F a at h
    linarith only [h]
  have ceH (s : ℝ) (hs : a < s) : Qr F (-E s) s := by
    have hp := (intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable a s)
      hE.aestronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt).const_sub (F a)
    apply hp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hFeq t ht.le
  intro s hs t hst
  have hf : Qn (fun x => -F x) (Icc s t) := by
    intro x hx
    exact (ceH x (hs.trans_le hx.1)).continuousAt.neg.continuousWithinAt
  have h := Poincare.ODE.jim hst hf
    (q := fun _ => c / C) (f' := E) continuousOn_const intervalIntegrable_const
    (fun x hx => by
      have h := (ceH x (hs.trans hx.1)).neg
      simp only [neg_neg] at h
      exact h)
    (by
      intro x hx
      have hh := htail x (hs.trans hx.1)
      have heq : (C * E x - c * F x) / C = E x + c / C * -F x := by
        field_simp
        ring
      rw [← heq]
      exact div_nonneg (sub_nonneg.mpr hh) hC.le)
  have he : -(∫ _ in s..t, c / C) = -(c / C) * (t - s) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [he, neg_mul, neg_le_neg_iff] at h
  exact h
private def eIP : (ℝ × ℝ) ≃ᵐ aW :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
private theorem kMF (x : ℝ × ℝ) :
    eIP x = ahY x.1 x.2 := by
  ext i
  fin_cases i <;> simp [eIP, ahY, EuclideanSpace.basisFun_apply]
private theorem sQ7 : MeasurePreserving eIP :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
private theorem sQ8 {q : aW → ℝ} (hq : Qp q)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in eIP '' (Icc a b ×ˢ Icc c d), q x) =
      ∫ t in a..b, ∫ θ in c..d, q (ahY t θ) := by
  rw [sQ7.setIntegral_image_emb
    eIP.measurableEmbedding q]
  have hp : Qp (fun x : ℝ × ℝ => ahY x.1 x.2) := by
    unfold ahY
    fun_prop
  simp_rw [kMF]
  erw [setIntegral_prod _ (((hq.comp hp).continuousOn).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc))]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  exact (intervalIntegral.integral_of_le hab).symm
private theorem sQ9 {q : aW → ℝ} (hq : Qp q)
    (hqn : ∀ x, 0 ≤ q x) {T : ℝ} (hT : 2 ≤ T)
    (p8 : ∀ x, q (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = q x)
    (t θ : ℝ) :
    (∫ x in Metric.closedBall (ahY t θ) 1, q x) ≤
      ∫ s in (t - 1)..(t + 1), ∫ r in 0..T, q (ahY s r) := by
  let K := Icc (t - 1) (t + 1) ×ˢ Icc (θ - 1) (θ - 1 + T)
  have hp : Qp (fun x : ℝ × ℝ => ahY x.1 x.2) := by
    unfold ahY
    fun_prop
  have hK : Ql (eIP '' K) := by
    have he : (eIP : ℝ × ℝ → aW) =
        (fun x => ahY x.1 x.2) := funext kMF
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).image hp
  have hsub : Metric.closedBall (ahY t θ) 1 ⊆ eIP '' K := by
    intro x hx
    have hn : ‖x - ahY t θ‖ ≤ 1 := Metric.mem_closedBall.mp hx
    have jU (i : Fin 2) : |x i - ahY t θ i| ≤ 1 := by
      exact (PiLp.norm_apply_le (x - ahY t θ) i).trans hn
    have h0 := abs_le.mp (jU 0)
    have h1 := abs_le.mp (jU 1)
    simp only [ahY, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul] at h0 h1
    norm_num at h0 h1
    refine ⟨(x 0, x 1), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [kMF]
    ext i
    fin_cases i <;> simp [ahY, EuclideanSpace.basisFun_apply]
  calc
    _ ≤ ∫ x in eIP '' K, q x :=
      setIntegral_mono_set (hq.continuousOn.integrableOn_compact hK)
        (Eventually.of_forall hqn) hsub.eventuallyLE
    _ = ∫ s in (t - 1)..(t + 1), ∫ r in (θ - 1)..(θ - 1 + T),
        q (ahY s r) :=
      sQ8 hq (by linarith) (by linarith)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      have hper : Function.Periodic (fun r => q (ahY s r)) T := by
        intro r
        have he : ahY s (r + T) =
            ahY s r + T • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
          simp only [ahY, add_smul]
          abel
        change q (ahY s (r + T)) = q (ahY s r)
        rw [he, p8]
      simpa only [zero_add] using hper.intervalIntegral_add_eq (θ - 1) 0
private theorem kMG (g : RiemannianMetric n M)
    {φ : aW → M} (hφ : Qt (𝓡 2) (𝓡 n) ∞ φ) (a x : aW) :
    agl g (fun y => φ (a + y)) x = agl g φ (a + x) := by
  have hs : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y : aW => a + y) x
      (ContinuousLinearMap.id ℝ aW) :=
    ((hasFDerivAt_id x).const_add a).hasMFDerivAt
  have hd := mfderiv_comp x ((hφ (a + x)).mdifferentiableAt (by simp)) hs.mdifferentiableAt
  rw [hs.mfderiv] at hd
  unfold agl xZ
  change (1 / 2 : ℝ) * Matrix.trace (fun i j => g.inner _
    (mfderiv (𝓡 2) (𝓡 n) (φ ∘ (fun y => a + y)) x _)
    (mfderiv (𝓡 2) (𝓡 n) (φ ∘ (fun y => a + y)) x _)) = _
  rw [hd]
  rfl
private theorem sRa [CompactSpace M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (φ : aW → M),
      ContMDiff (𝓡 2) (𝓡 n) ∞ φ → ∀ p : aW,
      (∀ b : M, ∀ x ∈ Metric.ball p 1, φ x ∈ (extChartAt (𝓡 n) b).source →
        let u := extChartAt (𝓡 n) b ∘ φ
        let Γ := abq.aaZ
          (g.c7 (extChartAt (𝓡 n) b).symm)
        ∑ i : Fin 2, ah8.aco Γ u
          (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
            (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0) →
      (∫ x in Metric.closedBall p 1, agl g φ x) ≤ ε →
      agl g φ p ≤ C * (∫ x in Metric.closedBall p 1, agl g φ x) := by
  obtain ⟨ε, C, hε, hC, hest⟩ := sQ0 D
  refine ⟨ε / 2, C, by positivity, hC, fun φ hφ p ai3 cQ => ?_⟩
  let ψ := fun x => φ (p + x)
  have hψ : ContMDiff (𝓡 2) (𝓡 n) ∞ ψ :=
    hφ.comp (contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id))
  have hm : (∫ x in Metric.closedBall 0 1, 2 * agl g ψ x / 1) =
      2 * (∫ x in Metric.closedBall p 1, agl g φ x) := by
    simp only [div_one, ψ, kMG g hφ]
    rw [integral_const_mul, nVk]
  have heq (b : M) (x : aW) (hx : x ∈ Metric.ball 0 1)
      (hb : ψ x ∈ (extChartAt (𝓡 n) b).source) :
      let u := extChartAt (𝓡 n) b ∘ ψ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => (1 ^ 2 + 2 * agl g ψ y / 1) ^ ((1 : ℝ) - 1) •
          fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
            (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0 := by
    have hpx : p + x ∈ Metric.ball p 1 := by simpa only [Metric.mem_ball, dist_self_add_left,
      dist_zero_right] using hx
    have h := ai3 b (p + x) hpx hb
    simp only [sub_self, Real.rpow_zero, one_smul]
    simp only [ah8.aco] at h ⊢
    let u := extChartAt (𝓡 n) b ∘ φ
    change (∑ i : Fin 2, (fderiv ℝ
      (fun y => fderiv ℝ (fun z => u (p + z)) y (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) +
      abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm) (u (p + x))
          (fderiv ℝ (fun z => u (p + z)) x (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ (fun z => u (p + z)) x (EuclideanSpace.basisFun (Fin 2) ℝ i)))) = 0
    simp only [fderiv_comp_add_left]
    have hc (i : Fin 2) : fderiv ℝ
        (fun y => fderiv ℝ u (p + y) (EuclideanSpace.basisFun (Fin 2) ℝ i)) x =
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i)) (p + x) :=
      fderiv_comp_add_left (f := fun y => fderiv ℝ u y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) p
    simp only [hc]
    exact h
  have h := hest 1 1 1 (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl ψ hψ
    (fun _ => 1) contDiff_const (fun _ => zero_lt_one)
    (by
      intro x hx
      norm_num [fderiv_const]) heq (by rw [hm]; linarith only [cQ])
  rw [hm] at h
  simp only [one_pow, one_mul, div_one, ψ, kMG g hφ, add_zero] at h
  linarith only [h]
theorem nVB [CompactSpace M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) {φ : aW → M}
    (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) {T : ℝ} (hT : 2 ≤ T)
    (p8 : ∀ x, φ (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = φ x)
    (ai3 : ∀ b : M, ∀ x : aW, 0 < x 0 → φ x ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0)
    (hfinite : IntegrableOn (fun t => ∫ θ in 0..T,
      agl g φ (ahY t θ)) (Ioi 0)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ t in atTop, ∀ θ : ℝ, agl g φ (ahY t θ) ≤
        C * ∫ s in Ioi (t - 1), ∫ r in 0..T, agl g φ (ahY s r)) ∧
      Tendsto (fun t => ∫ θ in 0..T, agl g φ (ahY t θ)) atTop (𝓝 0) := by
  let q := agl g φ
  let E := fun t => ∫ θ in 0..T, q (ahY t θ)
  let F := fun t => ∫ s in Ioi (t - 1), E s
  have hq : Continuous q := by
    change Continuous (fun x => (1 / 2 : ℝ) * Matrix.trace (xZ g φ x))
    simp only [Matrix.trace_fin_two]
    exact continuous_const.mul ((cOQ g hφ 0 0).continuous.add
      (cOQ g hφ 1 1).continuous)
  have hqn := ckr g φ
  have sRb (x : aW) : q (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = q x := by
    have he : (fun y => φ (T • EuclideanSpace.basisFun (Fin 2) ℝ 1 + y)) = φ := by
      funext y
      rw [add_comm, p8]
    have h := kMG g hφ (T • EuclideanSpace.basisFun (Fin 2) ℝ 1) x
    rw [he] at h
    simpa only [add_comm] using h.symm
  have hEn (t : ℝ) : 0 ≤ E t :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => hqn _)
  have hF : Tendsto F atTop (𝓝 0) := by
    apply tendsto_integral_Ioi_zero
    exact tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun t ht => by linarith⟩
  have al5 (t θ : ℝ) (ht : 1 < t) : (∫ x in Metric.closedBall (ahY t θ) 1, q x)
      ≤ F t := by
    apply (sQ9 hq hqn hT sRb t θ).trans
    rw [intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t + 1)]
    apply setIntegral_mono_set (hfinite.mono_set (Ioi_subset_Ioi (by linarith)))
      (Eventually.of_forall hEn) Ioc_subset_Ioi_self.eventuallyLE
  obtain ⟨ε, C, hε, hC, hest⟩ := sRa D
  have cQ : ∀ᶠ t in atTop, F t ≤ ε :=
    (hF.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  have hpoint : ∀ᶠ t in atTop, ∀ θ : ℝ, q (ahY t θ) ≤ C * F t := by
    filter_upwards [cQ, eventually_gt_atTop (1 : ℝ)] with t ht ht1
    intro θ
    apply (hest φ hφ (ahY t θ) (fun b x hx hb => ai3 b x ?_ hb)
      ((al5 t θ ht1).trans ht)).trans
    · exact mul_le_mul_of_nonneg_left (al5 t θ ht1) hC.le
    · have hn : ‖x - ahY t θ‖ < 1 := Metric.mem_ball.mp hx
      have hc := (PiLp.norm_apply_le (x - ahY t θ) 0).trans_lt hn
      change |x 0 - ahY t θ 0| < 1 at hc
      rw [c7P, abs_lt] at hc
      linarith only [hc.1, ht1]
  have j4 : ∀ᶠ t in atTop, E t ≤ T * C * F t := hpoint.mono fun t ht => by
    have hi := (hq.comp (show Continuous (ahY t) by
      unfold ahY; fun_prop)).intervalIntegrable (μ := volume) 0 T
    have h := intervalIntegral.integral_mono (by linarith : 0 ≤ T) hi intervalIntegrable_const ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h.trans_eq (by ring)
  have ht := hF.const_mul (T * C)
  rw [mul_zero] at ht
  exact ⟨C, hC, hpoint, squeeze_zero' (Eventually.of_forall hEn) j4 ht⟩
theorem sRc [CompactSpace M] [T2Space M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) {k : ℕ}
    {e : M → EuclideanSpace ℝ (Fin k)} (he : ContMDiff (𝓡 n) (𝓡 k) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 k) e x))
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) {T : ℝ} (hT : 2 ≤ T)
    (p8 : ∀ x, φ (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = φ x)
    (ai3 : ∀ b : M, ∀ x : aW, 0 < x 0 → φ x ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0)
    (hfinite : IntegrableOn (fun t => ∫ θ in 0..T,
      agl g φ (ahY t θ)) (Ioi 0)) :
    ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ ∀ s > a, ∀ t ≥ s,
      (∫ r in Ioi t, ∫ θ in 0..T, agl g φ (ahY r θ)) ≤
      (∫ r in Ioi s, ∫ θ in 0..T, agl g φ (ahY r θ)) *
        Real.exp (-κ * (t - s)) := by
  obtain ⟨c, hc, jG⟩ := nTO g e he hi
  obtain ⟨B, hB, ab7⟩ := sQ5 D he
  obtain ⟨A, hA, j4⟩ := gmM g e (he.of_le (by simp))
  let U := e ∘ φ
  let Y := be3 U 0
  let Z := be3 U 1
  let w := b9f U T
  let v := b9f Y T
  let L := fun x => be3 Y 0 x + be3 Z 1 x
  let Q := agl g φ
  let E := fun t => ∫ θ in 0..T, Q (ahY t θ)
  let H := fun t => ∫ θ in 0..T, inner ℝ (w (ahY t θ)) (Y (ahY t θ))
  let S := fun x => ‖v x‖ ^ 2 + ‖Z x‖ ^ 2 + inner ℝ (w x) (L x)
  let H' := fun t => ∫ θ in 0..T, S (ahY t θ)
  have hTp : 0 < T := by linarith
  have hU : ContDiff ℝ ∞ U := contMDiff_iff_contDiff.mp (he.comp hφ)
  have hY := dxQ hU 0
  have hZ := dxQ hU 1
  have hw := gnh hU T
  have hv := gnh hY T
  have hL := (dxQ hY 0).add (dxQ hZ 1)
  have hv2 : ContDiff ℝ ∞ (fun x => ‖v x‖ ^ 2) := hv.norm_sq ℝ
  have hZ2 : ContDiff ℝ ∞ (fun x => ‖Z x‖ ^ 2) := hZ.norm_sq ℝ
  have hS : ContDiff ℝ ∞ S := (hv2.add hZ2).add (hw.inner ℝ hL)
  have hQ : ContDiff ℝ ∞ Q := by
    change ContDiff ℝ ∞ (fun x => (1 / 2 : ℝ) * Matrix.trace (xZ g φ x))
    simp only [Matrix.trace_fin_two]
    exact contDiff_const.mul ((cOQ g hφ 0 0).add
      (cOQ g hφ 1 1))
  have hEn (t : ℝ) : 0 ≤ E t :=
    intervalIntegral.integral_nonneg hTp.le (fun θ _ => ckr g φ _)
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun t =>
    (gni hQ T t).continuousAt
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (gni (hw.inner ℝ hY) T t).continuousAt
  have hH' : Continuous H' := continuous_iff_continuousAt.mpr fun t =>
    (gni hS T t).continuousAt
  have hdu (x : aW) (i : Fin 2) : be3 U i x =
      mfderiv (𝓡 n) (𝓡 k) e (φ x)
        (mfderiv (𝓡 2) (𝓡 n) φ x (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    unfold be3 U
    rw [← mfderiv_eq_fderiv, mfderiv_comp x ((he _).mdifferentiableAt (by simp))
      ((hφ _).mdifferentiableAt (by simp))]
    rfl
  have hcol (x : aW) (i : Fin 2) : ‖be3 U i x‖ ^ 2 ≤ (A + 1) * Q x := by
    apply (j4 φ (hφ.of_le (by simp)) x i).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (ckr g φ x)
  have sRd (x : aW) : c * xZ g φ x 1 1 ≤ ‖Z x‖ ^ 2 := by
    change c * xZ g φ x 1 1 ≤ ‖be3 U 1 x‖ ^ 2
    rw [hdu]
    exact jG _ _
  have sRe (t : ℝ) (ht : 0 < t) :
      (∫ θ in 0..T, xZ g φ (ahY t θ) 1 1) = E t := by
    have h := sRf g hφ hTp p8
      (fun r hr θ => ai3 (φ (ahY r θ)) _
        (by simpa only [c7P] using hr) (mem_extChartAt_source _))
      (by
        simp only [intervalIntegral.integral_const_mul]
        exact hfinite.const_mul 2) t ht
    have h0 := ((cOQ g hφ 0 0).continuous.comp
      (show Continuous (ahY t) by unfold ahY; fun_prop)).intervalIntegrable
        (μ := volume) 0 T
    have h1 := ((cOQ g hφ 1 1).continuous.comp
      (show Continuous (ahY t) by unfold ahY; fun_prop)).intervalIntegrable
        (μ := volume) 0 T
    change _ = ∫ θ in 0..T, (1 / 2 : ℝ) * Matrix.trace (xZ g φ (ahY t θ))
    simp only [Matrix.trace_fin_two]
    rw [intervalIntegral.integral_const_mul]
    erw [intervalIntegral.integral_add h0 h1, h]
    simp only [Function.comp_def]
    ring
  let η := c / (2 * (B + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have ceI : 0 < η ^ 2 / (4 * T * (A + 1)) := by positivity
  obtain ⟨_, _, _, hEt⟩ := nVB D hφ hT p8 ai3 hfinite
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp (hEt.eventually (gt_mem_nhds ceI))
  let a := max a₀ 1
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have aE5 (t : ℝ) (ht : a < t) (θ : ℝ) (hθ : θ ∈ Icc 0 T) :
      ‖w (ahY t θ)‖ ≤ η := by
    have hp : ContDiff ℝ ∞ (ahY t) := by unfold ahY; fun_prop
    have hh := nVC (hU.comp hp) hTp hθ
    have hd (r : ℝ) : deriv (U ∘ ahY t) r = Z (ahY t r) :=
      ((hU.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
        (gnj t r)).deriv
    simp_rw [hd] at hh
    have hh' : ‖w (ahY t θ)‖ ^ 2 ≤
        4 * T * (∫ r in 0..T, ‖Z (ahY t r)‖ ^ 2) := by
      simpa only [w, b9f, dM1, c7P,
        Function.comp_def] using hh
    have hb := intervalIntegral.integral_mono hTp.le
      ((hZ.continuous.norm.pow 2).comp hp.continuous |>.intervalIntegrable (μ := volume) 0 T)
      ((hQ.continuous.comp hp.continuous).intervalIntegrable 0 T |>.const_mul (A + 1))
      (fun r => hcol _ 1)
    rw [intervalIntegral.integral_const_mul] at hb
    change (∫ r in 0..T, ‖Z (ahY t r)‖ ^ 2) ≤ (A + 1) * E t at hb
    have hs := (lt_div_iff₀ (by positivity : 0 < 4 * T * (A + 1))).mp
      (ha₀ t ((le_max_left _ _).trans ht.le))
    change E t * (4 * T * (A + 1)) < η ^ 2 at hs
    apply le_of_sq_le_sq _ hη.le
    nlinarith only [hh', mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * T), hs.le]
  have hder (t : ℝ) : HasDerivAt H (H' t) t :=
    sRg hU hTp t (fun x => congrArg e (p8 x))
  have sRh (t : ℝ) (ht : a < t) : c / 2 * E t ≤ H' t := by
    have hp : Continuous (ahY t) := by unfold ahY; fun_prop
    have a2z (θ : ℝ) (hθ : θ ∈ Icc 0 T) :
        -(c / 2) * Q (ahY t θ) ≤
          inner ℝ (w (ahY t θ)) (L (ahY t θ)) := by
      have hl := ab7 φ hφ (ahY t θ)
        (ai3 (φ (ahY t θ)) _
          (by rw [c7P]; exact hap.trans ht) (mem_extChartAt_source _))
      have he : L (ahY t θ) = ∑ i : Fin 2,
          fderiv ℝ (fderiv ℝ U) (ahY t θ) (EuclideanSpace.basisFun (Fin 2) ℝ i)
            (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
        simp only [L, Y, Z, be3]
        unfold be3
        rw [ckt (hU.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
          ckt (hU.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), Fin.sum_univ_two]
      rw [← he] at hl
      have hh := (abs_real_inner_le_norm (w (ahY t θ))
        (L (ahY t θ))).trans (mul_le_mul (aE5 t ht θ hθ) hl
          (norm_nonneg _) hη.le)
      have hb : η * B ≤ c / 2 := by dsimp only [η]; field_simp; nlinarith only [hc, hB]
      have hq := ckr g φ (ahY t θ)
      nlinarith only [(abs_le.mp hh).1, mul_le_mul_of_nonneg_right hb hq]
    have hgi := ((cOQ g hφ 1 1).continuous.comp hp).intervalIntegrable
      (μ := volume) 0 T
    have hqi := (hQ.continuous.comp hp).intervalIntegrable (μ := volume) 0 T
    have hcmp := intervalIntegral.integral_mono_on hTp.le
      ((hgi.const_mul c).sub (hqi.const_mul (c / 2)))
      ((hS.continuous.comp hp).intervalIntegrable 0 T)
      (fun θ hθ => by
        dsimp only [S, Function.comp_def]
        have h1 := sRd (ahY t θ)
        have h2 := a2z θ hθ
        have h3 := sq_nonneg ‖v (ahY t θ)‖
        nlinarith only [h1, h2, h3])
    simp only [Function.comp_def] at hcmp
    erw [intervalIntegral.integral_sub (hgi.const_mul c) (hqi.const_mul (c / 2)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, sRe t (hap.trans ht)] at hcmp
    change c * E t - c / 2 * E t ≤ H' t at hcmp
    linarith only [hcmp]
  have bpX (t : ℝ) : |H t| ≤ (2 * T * (A + 1)) * E t := by
    apply (sRi hU hTp t).trans
    have hp : Continuous (ahY t) := by unfold ahY; fun_prop
    have hb := intervalIntegral.integral_mono hTp.le
      (((hY.continuous.norm.pow 2).add (hZ.continuous.norm.pow 2)).comp hp
        |>.intervalIntegrable (μ := volume) 0 T)
      ((hQ.continuous.comp hp).intervalIntegrable 0 T |>.const_mul (2 * (A + 1)))
      (fun θ => by
        dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply]
        nlinarith only [hcol (ahY t θ) 0, hcol (ahY t θ) 1])
    rw [intervalIntegral.integral_const_mul] at hb
    exact (mul_le_mul_of_nonneg_left hb hTp.le).trans_eq (by
      dsimp only [E, Function.comp_def]
      ring)
  refine ⟨a, (c / 2) / (2 * T * (A + 1)), hap, by positivity, ?_⟩
  exact sQ6 (by positivity) (by positivity) hE hH hH'
    (hfinite.mono_set (Ioi_subset_Ioi hap.le)) (fun t _ => hEn t) (fun t _ => hder t)
    sRh (fun t _ => bpX t)
end PoincareMT.q6
end
end
section
open Set Filter ContinuousLinearMap
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
theorem buW :
    ContDiff ℝ ∞ alG ∧ ∀ z, 0 < alG z := by
  constructor
  · exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
      (fun _ => by positivity)
  · intro z
    unfold alG
    positivity
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Pointwise ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
def gmR (a : Plane) {s : ℝ} (hs : 0 < s) : Plane ≃ₜ Plane :=
  (Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft a)
theorem g8P (a : Plane) {s : ℝ} (hs : 0 < s) (R : ℝ) :
    (fun z : Plane => a + s • z) '' Metric.ball 0 R = Metric.ball a (s * R) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw) hs
  · intro hz
    refine ⟨s⁻¹ • (z - a), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      have h := mul_lt_mul_of_pos_left
        (show ‖z - a‖ < s * R by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
        (inv_pos.mpr hs)
      simpa only [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] using h
    · change a + s • (s⁻¹ • (z - a)) = z
      rw [smul_inv_smul₀ hs.ne']
      abel
theorem enD (a : Plane) {s : ℝ} (hs : 0 < s) (R : ℝ) :
    (fun z : Plane => a + s • z) ⁻¹' Metric.ball a (s * R) = Metric.ball 0 R := by
  rw [← g8P a hs R]
  exact Set.preimage_image_eq _ (gmR a hs).injective
theorem sMu (a : Plane) {s : ℝ} (hs : 0 < s) :
    (volume : Measure Plane).map (fun x => a + s • x) =
      ENNReal.ofReal ((s ^ 2)⁻¹) • volume := by
  change Measure.map ((fun x : Plane => a + x) ∘ (fun x : Plane => s • x)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hs.ne',
    Measure.map_smul, (measurePreserving_add_left (volume : Measure Plane) a).map_eq]
  have hdim : Module.finrank ℝ Plane = 2 := by simp
  rw [hdim, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
theorem jhH (a : Plane) {s : ℝ} (hs : 0 < s) (O : Set Plane) :
    (volume.restrict ((fun x : Plane => a + s • x) ⁻¹' O)).map
      (fun x => a + s • x) = ENNReal.ofReal ((s ^ 2)⁻¹) • volume.restrict O := by
  have h := (gmR a hs).toMeasurableEquiv.restrict_map volume O
  change ((volume : Measure Plane).map (fun x => a + s • x)).restrict O =
    (volume.restrict ((fun x : Plane => a + s • x) ⁻¹' O)).map (fun x => a + s • x) at h
  rw [sMu a hs, Measure.restrict_smul] at h
  exact h.symm
theorem dxB {E : Type*} [Qe E]
    {O : Set Plane} {u : Plane → E} {p : ℝ≥0∞}
    (hu : MemLp u p (volume.restrict O)) (a : Plane) {s : ℝ} (hs : 0 < s) :
    MemLp (fun x => u (a + s • x)) p
      (volume.restrict ((fun x : Plane => a + s • x) ⁻¹' O)) := by
  have h : MemLp u p ((volume.restrict ((fun x : Plane => a + s • x) ⁻¹' O)).map
      (fun x => a + s • x)) := by
    rw [jhH a hs O]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (by fun_prop)
theorem e92 {O : Set Plane} {u p : Plane → ℝ} {i : Fin 2}
    (hw : aaK i p u O) (a : Plane) {s : ℝ} (hs : 0 < s) :
    aaK i (fun x => s * p (a + s • x))
      (fun x => u (a + s • x)) ((fun x : Plane => a + s • x) ⁻¹' O) := by
  intro φ hφ hφc hφO
  let e := gmR a hs
  let S := (fun x : Plane => a + s • x) ⁻¹' O
  let ψ : Plane → ℝ := φ ∘ e.symm
  have hψ : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (fun x => φ (s⁻¹ • (-a + x)))
    exact hφ.comp ((contDiff_const.add contDiff_id).const_smul s⁻¹)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm
  have hψO : tsupport ψ ⊆ O := by
    rw [show ψ = φ ∘ e.symm from rfl, tsupport_comp_eq_preimage]
    intro x hx
    have h := hφO hx
    change e (e.symm x) ∈ O at h
    simpa using h
  have hcomp : (fun y => ψ (a + s • y)) = φ := by
    ext y
    exact congrArg φ (e.symm_apply_apply y)
  have hd (y : Plane) : s * fderiv ℝ ψ (a + s • y) (EuclideanSpace.single i 1) =
      fderiv ℝ φ y (EuclideanSpace.single i 1) := by
    have h := dxz ψ a s y
    rw [hcomp] at h
    exact (congrArg (fun A : Plane →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) h).symm
  have himage : (fun y : Plane => a + s • y) '' S = O := by
    exact Set.image_preimage_eq _ e.surjective
  have hleft : s * (∫ y in S,
      u (a + s • y) * fderiv ℝ φ y (EuclideanSpace.single i 1)) =
      ∫ x in O, u x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    calc
      _ = ∫ y in S, s ^ 2 *
          (u (a + s • y) * fderiv ℝ ψ (a + s • y) (EuclideanSpace.single i 1)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by dsimp only; rw [← hd y]; ring
      _ = _ := by
        simpa only [himage] using gmD
          (fun x => u x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) a hs S
  have hright : s * (∫ y in S, (s * p (a + s • y)) * φ y) =
      ∫ x in O, p x * ψ x := by
    calc
      _ = ∫ y in S, s ^ 2 * (p (a + s • y) * ψ (a + s • y)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by dsimp only; rw [congrFun hcomp y]; ring
      _ = _ := by
        simpa only [himage] using gmD (fun x => p x * ψ x) a hs S
  apply (mul_left_cancel₀ hs.ne')
  rw [mul_neg, hleft, hright]
  exact hw ψ hψ hψc hψO
end PoincareMT.q6
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem sEE
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qm M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (p x : M) (hpx : p ≠ x) {κ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρd : ρ ≤ (3 / 4) * (g.edist p x).toReal)
    (hball : ∀ y, (g.edist y x).toReal ≤ ρ → ∀ u z,
      κ * (g.inner y u u * g.inner y z z - (g.inner y u z) ^ 2) ≤
        D.jW y u z u z) :
    ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧
      f x = (g.edist p x).toReal ∧
      (∀ y ∈ U, (g.edist p y).toReal ≤ f y) ∧
      g.inner x (D.gradient f x) (D.gradient f x) = 1 ∧
      ∀ w : Qg (𝓡 n) x,
        D.k8 f x w w ≤
          (1 / ((3 / 4) * (g.edist p x).toReal) -
            κ * ((3 / 4) * (g.edist p x).toReal) *
              ((1 - (1 - ρ / ((3 / 4) * (g.edist p x).toReal)) ^ 3) / 3)) *
            (g.inner x w w - (mvfderiv (𝓡 n) f x w) ^ 2) := by
  obtain ⟨ε, γ, R, L, e, v, B, hε, hγ, hγ0, hγ1, bgH, hR, hdR,
      hL, hnorm, he, he0, hed, ads, hv, hv0, hx, aB7, hsplit,
      hleft, hmin, hi, hvB, hBU, heB, hB, hBi, hzero, ceo, arJ⟩ :=
    g.jfC D hcomplete p x hpx
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  have hxB : B v = x := (heB hvB).symm.trans hx
  have hxmem : x ∈ B.target := hxB ▸ B.map_source hvB
  have eHR := ceo.contMDiffAt (B.open_target.mem_nhds hxmem)
  have fDv : ‖v‖ = (3 / 4) * (g.edist p x).toReal := by
    rw [aB7]
    ring
  have kJl : ‖B.symm x‖ = (3 / 4) * (g.edist p x).toReal := by
    rw [show B.symm x = v by rw [← hxB, B.left_inv hvB]]
    exact fDv
  refine ⟨B.target, (fun y => (1 / 4) * (g.edist p x).toReal + ‖B.symm y‖),
    B.open_target, hxmem, contMDiffOn_const.add ceo, ?_, arJ, ?_, ?_⟩
  · dsimp only
    rw [kJl]
    ring
  · rw [D.d2Q (eHR.mdifferentiableAt (by simp))]
    have h := g.jgk D B heB hB hBi hvB hv0
      (g.djP D he hnorm (fun w hw => (ads w hw).1) v hv)
    rw [hx] at h
    exact h
  · intro w
    have hd : mvfderiv (𝓡 n)
        (fun y => (1 / 4) * (g.edist p x).toReal + ‖B.symm y‖) x w =
        mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) x w := by
      rw [← D.aha,
        D.d2Q (eHR.mdifferentiableAt (by simp)), D.aha]
    rw [D.e82 eHR, hd]
    have h := g.sEG D hsec he hnorm
      (fun z hz => (ads z hz).1) B heB hB hBi hv hvB hv0 hmin hρ
      (hρd.trans_eq fDv.symm) (by simpa only [hx] using hball)
      (show TangentSpace (𝓡 n) (e v) from w)
    rw [hx, fDv] at h
    exact h
end PoincareMT.RiemannianMetric
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
private theorem tbJ {I E : Type*} [Fintype I] [Fintype E]
    (slot : I → Fin 3 → E) (hinj : ∀ i, Function.Injective (slot i))
    (adjacent : E → I × I) (aDj : ∀ e, (adjacent e).1 ≠ (adjacent e).2)
    (aJE : ∀ e i, (∃ k, slot i k = e) ↔
      i = (adjacent e).1 ∨ i = (adjacent e).2)
    (term : I → Fin 3 → ℝ)
    (hpair : ∀ i j k l, i ≠ j → slot i k = slot j l → term i k + term j l = 0) :
    (∑ i, ∑ k : Fin 3, term i k) = 0 := by
  let f : I × Fin 3 → E := fun p => slot p.1 p.2
  have aiS (e : E) : (∑ p : {p : I × Fin 3 // f p = e}, term p.1.1 p.1.2) = 0 := by
    obtain ⟨k, hk⟩ := (aJE e (adjacent e).1).mpr (Or.inl rfl)
    obtain ⟨l, hl⟩ := (aJE e (adjacent e).2).mpr (Or.inr rfl)
    let a : {p : I × Fin 3 // f p = e} := ⟨((adjacent e).1, k), hk⟩
    let b : {p : I × Fin 3 // f p = e} := ⟨((adjacent e).2, l), hl⟩
    have hab : a ≠ b := fun h => aDj e (congrArg (fun p => p.1.1) h)
    have huniv : (Finset.univ : Finset {p : I × Fin 3 // f p = e}) = {a, b} := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (aJE e p.1.1).mp ⟨p.1.2, p.2⟩ with hp | hp
      · left
        apply Subtype.ext
        apply Prod.ext hp
        apply hinj (adjacent e).1
        have he : slot p.1.1 p.1.2 = e := p.2
        rw [hp] at he
        exact he.trans hk.symm
      · right
        apply Subtype.ext
        apply Prod.ext hp
        apply hinj (adjacent e).2
        have he : slot p.1.1 p.1.2 = e := p.2
        rw [hp] at he
        exact he.trans hl.symm
    rw [huniv, Finset.sum_pair hab]
    exact hpair _ _ k l (aDj e) (hk.trans hl.symm)
  have h := (Equiv.sigmaFiberEquiv f).sum_comp (fun p : I × Fin 3 => term p.1 p.2)
  change (∑ p : (e : E) × {p : I × Fin 3 // f p = e}, term p.2.1.1 p.2.1.2) =
    ∑ p : I × Fin 3, term p.1 p.2 at h
  simpa only [Fintype.sum_sigma, Fintype.sum_prod_type, aiS, Finset.sum_const_zero] using h.symm
variable {S : Type*} [Qb S] [Qh S] [Qk S]
  [T3Space S] [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
  {I : Type*} [Fintype I]
  (face : I → auq S)
  (F : I → Qi (Qa ℝ (Fin 2)) S)
  (b : I → AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
  (hF : ∀ i, Qf (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
  (hFi : ∀ i, Qf (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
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
  (cW : ∀ i j, i ≠ j →
    (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
  (hcover : (⋃ i, (face i).carrier) = univ)
include hF hFi hsource o7 fq hinj hinter cW hcover
theorem tbK
    {g : RiemannianMetric 2 S} (D : aO g)
    (Q : ∀ i, RiemannianMetric.a5j g (awf (F i) (b i))) :
    (∑ i, ∑ k : Fin 3, a31 D (F i) (b i) (Q i) k (k + 1)) = 0 := by
  let _ := Fintype.ofFinite (aSA face)
  obtain ⟨adjacent, aDj, aJE⟩ := Euler.kQZ
    face F b hsource o7 fq hinj hinter cW hcover
  let term := fun i k => a31 D (F i) (b i) (Q i) (k + 1) ((k + 1) + 1)
  have himage (i : I) (k : Fin 3) :
      (fun t : ℝ => F i (AffineMap.lineMap (b i (k + 1)) (b i ((k + 1) + 1)) t)) '' Icc (0 : ℝ) 1 =
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 := by
    rw [go5, fq, image_comp]
    congr 1
    unfold affineSegment
    apply image_congr
    intro t _
    simp only [adz, AffineMap.lineMap_apply_module]
    module
  have hpair (i j : I) (k l : Fin 3) (hij : i ≠ j)
      (he : au9 face i k = au9 face j l) : term i k + term j l = 0 := by
    apply n3x D (F i) (F j) (b i) (b j)
      (hF i) (hFi i) (hF j) (hFi j) (hsource i) (hsource j) (Q i) (Q j) (k + 1) (l + 1)
    · rw [himage, himage]
      exact (dkW face i j k l).mp he
    · rw [← o7, ← o7]
      apply disjoint_iff_inter_eq_empty.mpr
      rw [← interior_inter]
      exact g.e6.interior_eq_empty_of_null
        (measure_mono_null (cW i j hij) ((face i).kRc g))
  have h := tbJ (au9 face)
    (Euler.gpo face F b hsource fq)
    adjacent aDj aJE term hpair
  have eoQ (i : I) : (∑ k : Fin 3, term i k) =
      ∑ k : Fin 3, a31 D (F i) (b i) (Q i) k (k + 1) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 3))
      (fun k => a31 D (F i) (b i) (Q i) k (k + 1))
  simpa only [eoQ] using h
theorem tbL [CompactSpace S]
    {g : RiemannianMetric 2 S} (D : aO g) :
    letI := Fintype.ofFinite (Euler.ali F b)
    (∫ x, D.aF x ∂g.e6) =
      2 * (∑ v : Euler.ali F b, avo g F b v.1) -
        2 * Real.pi * Nat.card I := by
  let _ := Fintype.ofFinite (Euler.ali F b)
  let Q := fun i => g.fbu (awf (F i) (b i))
    (ce0 (F i) (b i) (hFi i))
    (cyV (F i) (b i) (hF i))
  have u6 := tbK face F b hF hFi hsource
    o7 fq hinj hinter cW hcover D Q
  have hdisjoint : Pairwise (fun i j => AEDisjoint g.e6
      (face i).carrier (face j).carrier) := fun i j hij =>
    measure_mono_null (cW i j hij) ((face i).kRc g)
  have hint : (∑ i, ∫ x in F i '' convexHull ℝ (range (b i)),
      D.aF x ∂g.e6) = ∫ x, D.aF x ∂g.e6 := by
    have h := integral_iUnion_ae
      (fun i => (face i).fF9.measurableSet.nullMeasurableSet)
      hdisjoint (D.kQm.integrableOn (s := ⋃ i, (face i).carrier))
    rw [hcover, Measure.restrict_univ] at h
    simpa only [tsum_fintype, o7] using h.symm
  have hsum : (∑ i,
      ((∫ x in F i '' convexHull ℝ (range (b i)), D.aF x ∂g.e6) +
        2 * (∑ k : Fin 3, a31 D (F i) (b i) (Q i) k (k + 1)) +
        2 * (∑ k : Fin 3, (Real.pi - au8 g (F i) (b i) k)))) =
      ∑ _i : I, 4 * Real.pi :=
    Finset.sum_congr rfl (fun i _ =>
      n2G D (F i) (b i) (hF i) (hFi i) (hsource i) (Q i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [hint, u6, mul_zero, add_zero] at hsum
  have aCa : (∑ i, ∑ k : Fin 3, (Real.pi - au8 g (F i) (b i) k)) =
      3 * Real.pi * Fintype.card I - ∑ i, ∑ k : Fin 3, au8 g (F i) (b i) k := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [aCa] at hsum
  rw [n2R, Nat.card_eq_fintype_card]
  linarith
theorem n3L [CompactSpace S]
    {g : RiemannianMetric 2 S} (D : aO g) :
    letI := Fintype.ofFinite (Euler.ali F b)
    (∫ x, D.aF x ∂g.e6) =
      4 * Real.pi * ((Nat.card (Euler.ali F b) : ℝ) -
        Nat.card (aSA face) + Nat.card I) +
      2 * (∑ v : Euler.ali F b,
        (avo g F b v.1 - 2 * Real.pi)) := by
  let _ := Fintype.ofFinite (Euler.ali F b)
  have hi := tbL face F b hF hFi hsource
    o7 fq hinj hinter cW hcover D
  have hc : (3 : ℝ) * Nat.card I = 2 * Nat.card (aSA face) := by
    exact_mod_cast taE
      face F b hsource o7 fq hinj hinter cW hcover
  rw [hi, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  nlinarith [congrArg (fun x : ℝ => Real.pi * x) hc]
theorem s9o
    [CompactSpace S] [ConnectedSpace S]
    {g : RiemannianMetric 2 S} (D : aO g) :
    letI := Fintype.ofFinite (Euler.ali F b)
    (∫ x, D.aF x ∂g.e6) ≤ 8 * Real.pi +
      2 * (∑ v : Euler.ali F b,
        (avo g F b v.1 - 2 * Real.pi)) := by
  let _ := Fintype.ofFinite (Euler.ali F b)
  rw [n3L face F b hF hFi hsource
    o7 fq hinj hinter cW hcover D]
  have hχ : (Nat.card (Euler.ali F b) : ℝ) -
      Nat.card (aSA face) + Nat.card I ≤ 2 := by
    exact_mod_cast Euler.tbM
      face F b hsource o7 fq hinj hinter cW hcover
  have abK := mul_le_mul_of_nonneg_left hχ (show 0 ≤ 4 * Real.pi by positivity)
  nlinarith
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
theorem s8q
    (g : RiemannianMetric 2 S) (M : vE) (F : Qi Plane S)
    (q : S) (hq : afF g F M q ≠ 0) :
    ∃ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 ∧ F (M.position v) = q := by
  classical
  by_contra hnone
  apply hq
  unfold afF
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  intro heq
  exact hnone ⟨t, M.akA t k, M.bbU t k, heq⟩
theorem tap (M : vE) (F : Qi Plane S)
    (hsource : M.tobzA.support ⊆ F.source) {z : Plane} (hz : z ∈ F.source)
    (aTk : ∃ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 ∧ F (M.position v) = F z) :
    ∃ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 ∧ M.position v = z := by
  obtain ⟨t, v, hv, heq⟩ := aTk
  refine ⟨t, v, hv, F.injOn (hsource ?_) hz heq⟩
  rw [vE.toPlaneComplex_support]
  exact mem_iUnion₂.mpr ⟨t.1, t.2, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
theorem s9n {I : Type*}
    (M : I → vE) (F : I → Qi Plane S)
    (face : ((i : I) × (M i).Triangle) → auq S)
    (hsource : ∀ i, (M i).tobzA.support ⊆ (F i).source)
    (o7 : ∀ a, (face a).carrier =
      F a.1 '' convexHull ℝ (range (acE (M a.1) a.2)))
    (fq : ∀ a k, ((face a).boundary k).map = F a.1 ∘
      adz (acE (M a.1) a.2 (k.succAbove 0))
        (acE (M a.1) a.2 (k.succAbove 1)))
    (hinj : ∀ a k, InjOn ((face a).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ a c, a ≠ c →
      (∃ k l : Fin 3, (face a).carrier ∩ (face c).carrier =
          ((face a).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face a).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face c).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face a).carrier ∩ (face c).carrier ⊆
        {F a.1 (acE (M a.1) a.2 w)})
    (q : Euler.ali (fun a : (i : I) × (M i).Triangle => F a.1)
      (fun a : (i : I) × (M i).Triangle => acE (M a.1) a.2))
    (i : I) (hq : q.1 ∈ F i '' (M i).tobzA.support) :
    ∃ (t : (M i).Triangle) (v : (M i).Vertex), v ∈ t.1 ∧ F i ((M i).position v) = q.1 := by
  obtain ⟨z, hz, hzq⟩ := hq
  rw [vE.toPlaneComplex_support] at hz
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
  let a : (i : I) × (M i).Triangle := ⟨i, ⟨t, ht⟩⟩
  have hqa : q.1 ∈ (face a).carrier := by
    rw [o7 a]
    refine ⟨z, ?_, hzq⟩
    rw [aJD]
    exact hzt
  obtain ⟨k, hk, _⟩ := (jlq face
    (fun a => F a.1) (fun a => acE (M a.1) a.2)
    (fun a => (aMZ (M a.1) a.2).trans (hsource a.1))
    o7 fq hinj hinter q a).mp hqa
  exact ⟨a.2, (M i).akA a.2 k, (M i).bbU a.2 k, hk⟩
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem gpA (M : vE)
    (t u : M.Triangle) {v : M.Vertex} (hv : v ∈ u.1)
    (hvt : M.position v ∈ convexHull ℝ (range (acE M t))) :
    v ∈ t.1 := by
  by_contra hnot
  have eoV : ({v} : Finset M.Vertex) ∈ M.tobzA.bxK :=
    M.cPp.mpr ⟨Finset.singleton_nonempty _, u.1, u.2,
      Finset.singleton_subset_iff.mpr hv⟩
  have cPq : t.1 ∈ M.tobzA.bxK :=
    M.cPp.mpr ⟨Finset.card_pos.mp (by rw [M.bkc t.1 t.2]; norm_num),
      t.1, t.2, subset_rfl⟩
  have h := M.tobzA.dNR {v} eoV t.1 cPq
  change convexHull ℝ (M.position '' (({v} : Finset M.Vertex) : Set M.Vertex)) ∩
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) =
      convexHull ℝ (M.position '' (({v} ∩ t.1 : Finset M.Vertex) : Set M.Vertex)) at h
  have hmem : M.position v ∈
      convexHull ℝ (M.position '' (({v} : Finset M.Vertex) : Set M.Vertex)) ∩
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
    refine ⟨by simp, ?_⟩
    simpa only [aJD] using hvt
  rw [h] at hmem
  have hempty : ({v} ∩ t.1 : Finset M.Vertex) = ∅ := by
    simp [hnot]
  simp [hempty] at hmem
theorem kRk (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (u : M.Triangle) (v : M.Vertex) (hv : v ∈ u.1) : q ≠ M.position v := by
  intro heq
  have ad5 := eJX M f t hq
  have hclosed : IsClosed (convexHull ℝ (range (acE M t))) :=
    (Set.finite_range _).isClosed_convexHull ℝ
  have hmem := hclosed.frontier_subset ad5.1
  rw [heq] at hmem
  have hvt := gpA M t u hv hmem
  apply ad5.2.1
  rw [aJD, heq]
  exact ⟨v, hvt, rfl⟩
theorem n5N (f : Plane →ᵃ[ℝ] ℝ)
    (a b : Plane) (mD : f a * f b < 0) :
    auZ f a b ∈ openSegment ℝ a b := by
  rcases mul_neg_iff.mp mD with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [openSegment_eq_image_lineMap]
    exact ⟨f a / (f a - f b),
      ⟨auZ.cPn f a b ha hb,
        auZ.cPo f a b ha hb⟩, rfl⟩
  · rw [← auZ.neg]
    rw [openSegment_eq_image_lineMap]
    exact ⟨(-f) a / ((-f) a - (-f) b),
      ⟨auZ.cPn (-f) a b (neg_pos.mpr ha) (neg_neg_of_pos hb),
        auZ.cPo (-f) a b (neg_pos.mpr ha) (neg_neg_of_pos hb)⟩,
      rfl⟩
theorem n5M (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t) :
    ∃ a ∈ t.1, ∃ b ∈ t.1,
      f (M.position a) * f (M.position b) < 0 ∧
      q = auZ f (M.position a) (M.position b) := by
  unfold bmd at hq
  split_ifs at hq with hp hn hep hen
  · let o := Classical.choice hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨_, M.bbU t _, _, M.bbU t _,
        mul_neg_of_pos_of_neg o.positive o.dNQ, rfl⟩
    · exact ⟨_, M.bbU t _, _, M.bbU t _,
        mul_neg_of_pos_of_neg o.positive o.eoS, rfl⟩
  · let o := Classical.choice hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨_, M.bbU t _, _, M.bbU t _,
        mul_neg_of_neg_of_pos o.negative o.cY0, rfl⟩
    · exact ⟨_, M.bbU t _, _, M.bbU t _,
        mul_neg_of_neg_of_pos o.negative o.dkZ, rfl⟩
  · let o := Classical.choice hep
    simp only [List.mem_singleton] at hq
    subst q
    exact ⟨_, M.bbU t _, _, M.bbU t _,
      mul_neg_of_pos_of_neg o.positive o.negative, rfl⟩
  · let o := Classical.choice hen
    simp only [List.mem_singleton] at hq
    subst q
    exact ⟨_, M.bbU t _, _, M.bbU t _,
      mul_neg_of_neg_of_pos o.negative o.positive, rfl⟩
  · exact False.elim (List.not_mem_nil hq)
theorem jl2 (M : vE)
    (t u : M.Triangle) {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1)
    (hab : a ≠ b) {q : Plane} (hq : q ∈ openSegment ℝ (M.position a) (M.position b))
    (hu : q ∈ convexHull ℝ (range (acE M u))) :
    a ∈ u.1 ∧ b ∈ u.1 := by
  have u6 : ({a, b} : Finset M.Vertex) ∈ M.tobzA.bxK :=
    M.cPp.mpr ⟨by simp, t.1, t.2, by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ha
      · exact hb⟩
  have kRF : u.1 ∈ M.tobzA.bxK :=
    M.cPp.mpr ⟨Finset.card_pos.mp (by rw [M.bkc u.1 u.2]; norm_num),
      u.1, u.2, subset_rfl⟩
  have hinter := M.tobzA.dNR {a, b} u6 u.1 kRF
  change convexHull ℝ (M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex)) ∩
    convexHull ℝ (M.position '' (u.1 : Set M.Vertex)) =
      convexHull ℝ (M.position '' (({a, b} ∩ u.1 : Finset M.Vertex) : Set M.Vertex)) at hinter
  have jmf : q ∈ convexHull ℝ (M.position '' (({a, b} ∩ u.1 : Finset M.Vertex) : Set _)) := by
    rw [← hinter]
    refine ⟨?_, ?_⟩
    · simpa only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, convexHull_pair] using openSegment_subset_segment ℝ _ _ hq
    · simpa only [aJD] using hu
  have hleft (hnot : a ∉ u.1) : q = M.position b := by
    have hsub : ({a, b} ∩ u.1 : Finset M.Vertex) ⊆ {b} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv, hvu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · exact False.elim (hnot hvu)
      · rfl
    have h := convexHull_mono (Set.image_mono hsub) jmf
    simpa using h
  have hright (hnot : b ∉ u.1) : q = M.position a := by
    have hsub : ({a, b} ∩ u.1 : Finset M.Vertex) ⊆ {a} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv, hvu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · rfl
      · exact False.elim (hnot hvu)
    have h := convexHull_mono (Set.image_mono hsub) jmf
    simpa using h
  constructor
  · by_contra hnot
    rw [hleft hnot, right_mem_openSegment_iff] at hq
    exact hab (M.be9 hq)
  · by_contra hnot
    rw [hright hnot, left_mem_openSegment_iff] at hq
    exact hab (M.be9 hq)
theorem n5R (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t) :
    ∃ a ∈ t.1, ∃ b ∈ t.1, a ≠ b ∧
      f (M.position a) * f (M.position b) < 0 ∧
      q ∈ openSegment ℝ (M.position a) (M.position b) ∧
      ∀ u : M.Triangle,
        q ∈ convexHull ℝ (range (acE M u)) ↔ a ∈ u.1 ∧ b ∈ u.1 := by
  obtain ⟨a, ha, b, hb, mD, rfl⟩ := n5M M f t hq
  have hab : a ≠ b := by
    intro heq
    subst b
    exact (not_lt_of_ge (mul_self_nonneg _)) mD
  have ahG := n5N f _ _ mD
  refine ⟨a, ha, b, hb, hab, mD, ahG, fun u => ⟨?_, ?_⟩⟩
  · exact jl2 M t u ha hb hab ahG
  · rintro ⟨hau, hbu⟩
    rw [aJD]
    apply convexHull_mono (show {M.position a, M.position b} ⊆
      M.position '' (u.1 : Set M.Vertex) from by
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨⟨a, hau, rfl⟩, ⟨b, hbu, rfl⟩⟩)
    rw [convexHull_pair]
    exact openSegment_subset_segment ℝ _ _ ahG
theorem tdE (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (aEo : q ∈ interior M.tobzA.support) :
    ∃ u : M.Triangle, u ≠ t ∧ q ∈ convexHull ℝ (range (acE M u)) := by
  by_contra hnone
  push Not at hnone
  let A : Set Plane := ⋃ u : M.Triangle, ⋃ (_ : u ≠ t),
    convexHull ℝ (range (acE M u))
  have hclosed : IsClosed A := isClosed_iUnion_of_finite fun u =>
    isClosed_iUnion_of_finite fun (_ : u ≠ t) => (finite_range _).isClosed_convexHull ℝ
  have hqA : q ∉ A := by
    simp only [A, mem_iUnion]
    rintro ⟨u, hut, hqu⟩
    exact hnone u hut hqu
  have hnhds : M.tobzA.support ∩ Aᶜ ∈ 𝓝 q :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp aEo) (hclosed.isOpen_compl.mem_nhds hqA)
  have hsub : M.tobzA.support ∩ Aᶜ ⊆
      convexHull ℝ (range (acE M t)) := by
    rintro z ⟨hz, hzA⟩
    rw [← dNN] at hz
    obtain ⟨u, hzu⟩ := mem_iUnion.mp hz
    by_cases hut : u = t
    · exact hut ▸ hzu
    · exact False.elim (hzA (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hut, hzu⟩⟩))
  have hint : q ∈ interior (convexHull ℝ (range (acE M t))) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsub)
  exact (eJX M f t hq).1.2 hint
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
theorem tdF
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (hM : M.tobzA.support ⊆ F.source) :
    afF g F M (F q) = 0 := by
  have aWh : q ∈ F.source := hM (aMZ M t
    (((finite_range _).isClosed_convexHull ℝ).frontier_subset
      (eJX M f t hq).1))
  unfold afF
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  intro heq
  have hsource : acE M u k ∈ F.source := hM
    (aMZ M u (subset_convexHull ℝ _ (mem_range_self k)))
  have hpoint := F.injOn hsource aWh heq
  exact kRk M f t hq u (M.akA u k)
    (M.bbU u k) hpoint.symm
theorem n5T
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source) :
    afF g F (M.aQn f) (F q) =
      ((Finset.univ.filter fun u : M.Triangle =>
        q ∈ bmd M f u).card : ℝ) * Real.pi := by
  have hsource (u : M.Triangle) {r : Plane}
      (hr : r ∈ bmd M f u) : r ∈ F.source :=
    hM (aMZ M u
      (((finite_range _).isClosed_convexHull ℝ).frontier_subset
        (eJX M f u hr).1))
  rw [n5w g F M f hF hFi hM,
    tdF g F M f t hq hM, zero_add]
  have hinner (u : M.Triangle) :
      (∑ r ∈ (bmd M f u).toFinset,
        if F r = F q then Real.pi else 0) =
      if q ∈ bmd M f u then Real.pi else 0 := by
    calc
      _ = ∑ r ∈ (bmd M f u).toFinset,
          if r = q then Real.pi else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        have heq : F r = F q ↔ r = q :=
          ⟨F.injOn (hsource u (List.mem_toFinset.mp hr)) (hsource t hq), congrArg F⟩
        simp only [heq]
      _ = _ := by simp
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]
end PoincareMT.Topology.Surface
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem zPe
    {v : E3} (hv : ‖v‖ = 1) (b w : Real) (hw : 0 < w)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {y : E3}
    (hy : y ∈ agE hv b w hw.ne' A '' ah3 v)
    (hp : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' ball 0 1) :
    b + w ≤ inner Real v y := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [dxg] at hp
  obtain ⟨q, hq, heq⟩ := hp
  have hn : ‖(Hemisphere.Plane v).orthogonalProjectionOnto z‖ < 1 := by
    rw [← A.injective heq]
    exact mem_ball_zero_iff.mp hq
  have hh := (j79 hv hn).mp hz
  have hsq : ‖(Hemisphere.Plane v).orthogonalProjectionOnto z‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto z)]
  have hge := j8a
    (sq_nonneg ‖(Hemisphere.Plane v).orthogonalProjectionOnto z‖) hsq
  rw [bKP, hh]
  nlinarith
theorem qxO
    {v : E3} (hv : ‖v‖ = 1) (b u w : Real) (hu : 0 < u) (hw : 0 < w)
    (A B : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hAB : Disjoint (A '' closedBall 0 1) (B '' closedBall 0 1)) :
    Disjoint
      (agE hv b u hu.ne' A '' ah3 v)
      (agE hv b w hw.ne' B '' ah3 v) := by
  apply disjoint_left.mpr
  intro y hyA hyB
  exact disjoint_left.mp hAB
    (Reverse.dWF hv b u hu.ne' A hyA).2.1
    (Reverse.dWF hv b w hw.ne' B hyB).2.1
theorem mvB
    {v : E3} (hv : ‖v‖ = 1) (b u w : Real) (hu : 0 < u) (hw : 0 < w)
    (A B : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hAB : A '' closedBall 0 1 ⊆ B '' ball 0 1) (jg : 2 * u < w) :
    Disjoint
      (agE hv b u hu.ne' A '' ah3 v)
      (agE hv b w hw.ne' B '' ah3 v) := by
  apply disjoint_left.mpr
  intro y hyA hyB
  have hA := Reverse.dWF hv b u hu.ne' A hyA
  have hB := zPe hv b w hw B hyB
    (hAB hA.2.1)
  have j4 := (abs_le.mp hA.2.2).2
  rw [abs_of_pos hu] at j4
  linarith
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zA0 :
    ∃ p : Fin 3 → S2, ∀ i, p i ∈ fq2 i ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) height (p i)=0 ∧
      ∀ q ∈ fq2 i, mfderiv (𝓡 2) 𝓘(Real, Real) height q=0 → q=p i := by
  classical
  choose p hp hpc using zKD
  obtain ⟨p₀, hp₀, hc₀, _⟩ := zKE
  let C := {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) height p=0}
  let : Fintype C := qvo.fintype
  have hsub (i : Fin 3) : fq2 i ⊆ fq3ᶜ :=
    fun q hq => qqK.subset (mem_iUnion_of_mem i hq)
  let f : Option (Fin 3) → C
    | none => ⟨p₀, hc₀⟩
    | some i => ⟨p i, hpc i⟩
  have hf : Injective f := by
    intro i j hij
    have heq := congrArg Subtype.val hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        change p₀=p j at heq
        exact (hsub j (hp j) (heq ▸ hp₀)).elim
    | some i =>
      cases j with
      | none =>
        change p i=p₀ at heq
        exact (hsub i (hp i) (heq.symm ▸ hp₀)).elim
      | some j =>
        change p i=p j at heq
        have he : i=j := by
          by_contra hne
          exact disjoint_left.mp (qvp hne) (hp i) (heq.symm ▸ hp j)
        exact congrArg some he
  have hsurj : Surjective f :=
    (hf.bijective_of_nat_card_le (by simpa [C] using qvq)).2
  refine ⟨p, fun i => ⟨hp i, hpc i, ?_⟩⟩
  intro q hq hqc
  obtain ⟨j, hj⟩ := hsurj ⟨q, hqc⟩
  have heq := congrArg Subtype.val hj
  cases j with
  | none =>
    change p₀=q at heq
    exact (hsub i hq (heq ▸ hp₀)).elim
  | some j =>
    change p j=q at heq
    have hji : j=i := by
      by_contra hne
      exact disjoint_left.mp (qvp hne) (hp j) (heq.symm ▸ hq)
    exact heq.symm.trans (congrArg p hji)
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace beu
variable {v : E3} {A : Finset Real}
def a4M : {f : S2 -> E3} -> beu v A f -> Prop
  | _, .leaf _ _ => True
  | _, .branch _ _ S minus plus =>
      minus.aIS S.dGX ∧ plus.aIS S.dGW ∧
        minus.a4M ∧ plus.a4M
theorem aIS.mono {B C : Set Real} {f : S2 -> E3}
    {tree : beu v A f} (h : tree.aIS B) (hCB : C ⊆ B) :
    tree.aIS C := by
  induction tree with
  | leaf => trivial
  | branch hc hsep S minus plus ihM ihP =>
    exact ⟨fun k hk => h.1 k (hCB hk), ihM h.2.1, ihP h.2.2⟩
end beu
theorem zVh
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (A : Finset Real)
    (l7 : ∀ c ∈ A, ∀ p, inner Real v (f p) = c ->
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p ≠ 0)
    (B : Set Real) (hB : Ql B) (hdisj : Disjoint (A : Set Real) B) :
    ∃ tree : beu v A f, tree.aIS B ∧ tree.a4M := by
  classical
  have main : ∀ n : Nat, ∀ g : S2 -> E3,
      _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g ->
      (∀ c ∈ A, ∀ p, inner Real v (g p) = c ->
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) ->
      f38 v A g = n ->
      ∀ B : Set Real, Ql B -> Disjoint (A : Set Real) B ->
        ∃ tree : beu v A g, tree.aIS B ∧ tree.a4M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hg hreg hn B hB hdisj
      by_cases hav : ∀ c ∈ A, ∀ p, inner Real v (g p) ≠ c
      · exact ⟨.leaf hg hav, trivial, trivial⟩
      push Not at hav
      obtain ⟨c, hc, p, hp⟩ := hav
      obtain ⟨R, hR, hsep, auI⟩ :=
        Poincare.Analysis.Calculus.Morse.zVi
          A.finite_toSet hB.isClosed c (fun h => Set.disjoint_left.mp hdisj hc h)
      have hh : Qt (𝓡 2) 𝓘(Real, Real) ∞ (fun p => inner Real v (g p)) :=
        (innerSL Real v).contMDiff.comp hg.contMDiff
      obtain ⟨S⟩ := zTp hg hh hv (fun _ => rfl)
        c (hreg c hc) ⟨p, hp⟩ hR
      obtain ⟨zVj, zVk⟩ := S.zU9 (A := (A : Set Real)) hsep hreg
      have bqZ := S.zVl A hc hsep hreg
      have hM : f38 v A S.ayM < n := by omega
      have hP : f38 v A S.ay8 < n := by omega
      obtain ⟨tM, htM, b2Q⟩ := ih _ hM S.ayM S.fqX zVj rfl
        (B ∪ S.dGX) (hB.union S.zVa)
        (disjoint_union_right.mpr ⟨hdisj, S.zVc hsep⟩)
      obtain ⟨tP, htP, cLb⟩ := ih _ hP S.ay8 S.fqY zVk rfl
        (B ∪ S.dGW) (hB.union S.zVb)
        (disjoint_union_right.mpr ⟨hdisj, S.zVd hsep⟩)
      refine ⟨.branch hc hsep S tM tP, ?_, ?_⟩
      · exact ⟨auI, htM.mono subset_union_left, htP.mono subset_union_left⟩
      · exact ⟨htM.mono subset_union_right, htP.mono subset_union_right, b2Q, cLb⟩
  exact main _ f hf l7 rfl B hB hdisj
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E3 := Qa Real (Fin 3)
theorem zUy
    {v : E3} (hv : ‖v‖ = 1) (b c : Real) (hc : 0 ≤ c)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (B : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (fq : ∀ y ∈ B '' sphere (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 ∧
        |inner Real v y - b| ≤ c) :
    ∀ y ∈ B '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 ∧
        |inner Real v y - b| ≤ c := by
  let P := (Hemisphere.Plane v).orthogonalProjectionOnto
  have hsurj : Surjective P := fun x => ⟨x, by simp [P]⟩
  have r8 := mvH B.toHomeomorph
    (fun y => A.symm (P y)) (A.symm.continuous.comp P.continuous)
    (A.symm.toHomeomorph.isOpenMap.comp (P.isOpenMap hsurj)) zero_le_one (by
      intro y hy
      obtain ⟨q, hq, he⟩ := (fq y hy).1
      rw [← he, A.symm_apply_apply]
      exact mem_closedBall_zero_iff.mp hq)
  have zUE : Surjective (innerSL Real v) := by
    intro t
    refine ⟨t • v, ?_⟩
    simp [hv]
  have hopen : IsOpenMap (fun y : E3 => inner Real v y - b) := by
    convert! (Homeomorph.addRight (-b)).isOpenMap.comp
      ((innerSL Real v).isOpenMap zUE) using 1
  have ju := mvH B.toHomeomorph
    (fun y => inner Real v y - b) ((innerSL Real v).continuous.sub continuous_const)
    hopen hc (by
      intro y hy
      rw [Real.norm_eq_abs]
      exact (fq y hy).2)
  intro y hy
  refine ⟨⟨A.symm (P y), mem_closedBall_zero_iff.mpr (r8 y hy),
    A.apply_symm_apply (P y)⟩, ?_⟩
  simpa only [Real.norm_eq_abs] using ju y hy
end Poincare.Manifold.kG.Reverse
end
end
