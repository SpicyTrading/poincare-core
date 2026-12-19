/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Topology.Order.LeftRight
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PoincareCore.Part224
import PoincareCore.Part225
import PoincareCore.Part228
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => ConnectedSpace
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => IsCompact
local notation:max "Qo" => HasDerivAt
local notation:max "Qp" => Diffeomorph
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => MDifferentiableAt
local notation:max "Qs" => ContDiff
local notation:max "Qt" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Filter MeasureTheory
open Poincare.apI Poincare.Geometry.Manifold.ahV
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.RiemannianMetric
private theorem nMP
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    (h : aVe X Y) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) :
    aVe (fun j => X (φ j)) Y := by
  intro r hr
  obtain ⟨δ, hδ, hpos, ⟨⟨C, hC⟩, hdist⟩⟩ := h r hr
  exact ⟨fun j => δ (φ j), hδ.comp hφ, fun j => hpos (φ j),
    ⟨C, fun j => hC (φ j)⟩, hdist.comp hφ⟩
theorem sr8
    {m : ℕ} (hm : 1 ≤ m) {M : ℕ → Type}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) (M j)]
    [∀ j, IsManifold (𝓡 (m + 2)) ∞ (M j)] [∀ j, PreconnectedSpace (M j)]
    (g : ∀ j, RiemannianMetric (m + 2) (M j)) (D : ∀ j, aO (g j))
    (hcomplete : ∀ j, mC (g j))
    (hsec : ∀ j x (v w : TangentSpace (𝓡 (m + 2)) x),
      -1 ≤ (D j).oH x v w)
    (p : ∀ j, M j)
    {Y : axe.{0}} [ProperSpace Y.carrier]
    (hconv : aVe (fun j => (g j).toBasedMetricSpace (p j)) Y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    {δ aMd c aJv cap : ℝ}
    (hδ : 0 < δ) (aqC : δ ≤ 1 / 256)
    (iJ : 1 - δ ^ 2 / 8 < aMd) (aec : aMd < c)
    (aeB : c < aJv) (cx1 : aJv < 1) (hcap : 0 < cap) (cj8 : cap ≤ 1)
    {R : ℝ} (hR : 1 < R)
    (abo : ∀ K : ℝ, ∃ j,
      K < ∫ x in (g j).ball (p j) 1, (D j).aF x ∂(g j).e6) :
    ∃ (B : Y.carrier → ℝ) (S : Finset Y.carrier) (b ρ : ℝ)
      (φ : ℕ → ℕ) (ref : ∀ j, Y.carrier → M (φ j))
      (q : ∀ j, S → M (φ j)) (A : Finset (Y.carrier × ℝ)),
      (∀ x, 0 < B x ∧ 2 * B x ≤ cap) ∧
      (∀ x y : Y.carrier, 0 < dist x y → dist x y < 2 * B x →
        aNs aMd x y) ∧
      (∀ x : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
        (∀ y : Y.carrier, 0 < dist x y → dist x y < 2 * a →
          aNs aMd x y) → a ≤ B x) ∧
      (S : Set Y.carrier) =
        {x | x ∈ Metric.closedBall Y.base R ∧ ∀ y : Y.carrier, y ≠ x → B y / 4 ≤ dist y x} ∧
      0 < b ∧ b ≤ cap ∧ 0 < ρ ∧ ρ < b / 8 ∧
      (∀ i : S, ∀ y : Y.carrier, 0 < dist i.val y → dist i.val y ≤ b →
        aNs aJv i.val y) ∧
      StrictMono φ ∧
      (∀ y : Y.carrier,
        Tendsto (fun j => ((g (φ j)).edist (p (φ j)) (ref j y)).toReal)
          atTop (𝓝 (dist Y.base y))) ∧
      (∀ y : Y.carrier,
        aVe
          (fun j => (g (φ j)).toBasedMetricSpace (ref j y)) (Y.bsk y)) ∧
      (∀ j, ∀ i : S, letI := (g (φ j)).toMetricSpace
        dist (ref j i.val) (q j i) ≤ ρ ∧
        aoR c b (q j i) ≤ aoR c b (ref j i.val) ∧
        ∀ z : M (φ j), dist (ref j i.val) z ≤ ρ →
          aoR c b (q j i) ≤ 2 * aoR c b z) ∧
      (∀ i : S,
        Tendsto (fun j => letI := (g (φ j)).toMetricSpace
          aoR c b (ref j i.val)) atTop (𝓝 0) ∧
        Tendsto (fun j => letI := (g (φ j)).toMetricSpace
          aoR c b (q j i)) atTop (𝓝 0) ∧
        Tendsto (fun j => ((g (φ j)).edist (ref j i.val) (q j i)).toReal)
          atTop (𝓝 0)) ∧
      (∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ 1 / 2 ∧ 3 * z.2 < 2 * B z.1) ∧
      (∀ j, (g (φ j)).ball (p (φ j)) 1 ⊆
        (⋃ z : A, {x : M (φ j) | ((g (φ j)).edist (ref j z.val.1) x).toReal ∈
          Icc (113 * z.val.2 / 96) (19 * z.val.2 / 16)}) ∪
            ⋃ i : S, (g (φ j)).ball (q j i) (b / 12)) ∧
      Tendsto (fun j => ∫ x in (g (φ j)).ball (p (φ j)) 1,
        (D (φ j)).aF x ∂(g (φ j)).e6) atTop atTop ∧
    letI (j : ℕ) := (g (φ j)).toMetricSpace
    let τ := 1 / (1 + δ ^ 2 / 8)
    let a := fun j i => aoR c b (q j i)
    let T := fun j => A ⊕ {ir : S × ℝ // 0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2}
    let center := fun j => Sum.elim (fun z : A => ref j z.val.1) (fun ir : {ir : S × ℝ //
      0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => q j ir.val.1)
    let radius := fun j => Sum.elim (fun z : A => z.val.2) (fun ir : {ir : S × ℝ //
      0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => ir.val.2)
    ∃ (f u : ∀ j, T j → M (φ j) → ℝ)
      (hf : ∀ j w, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ (f j w))
      (_hu : ∀ j w, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ (u j w)),
      (∀ j w, let r := radius j w
        let ε := δ ^ 4 * r / 1048576
        let s := τ * r / 1024
        let I := Ioo (9 * r / 16) (15 * r / 16)
      (∀ x, (f j w) x = (u j w) x / (2 * τ)) ∧
      IsProperMap (I.restrictPreimage (f j w)) ∧
      (∀ x : (M (φ j)), (f j w) x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) (f j w) x ≠ 0) ∧
      (∀ x : (M (φ j)), (f j w) x ∈ I →
        r < ((g (φ j)).edist (center j w) x).toReal ∧ ((g (φ j)).edist (center j w) x).toReal < 2 * r) ∧
      (∀ x : (M (φ j)), r < ((g (φ j)).edist (center j w) x).toReal → ((g (φ j)).edist (center j w) x).toReal < 2 * r →
        |(f j w) x - ((g (φ j)).edist (center j w) x).toReal / 2| ≤ ε / 2 ∧
        (1 / 4 : ℝ) ≤ (g (φ j)).cV x ((D (φ j)).gradient (f j w) x) ∧
        (g (φ j)).cV x ((D (φ j)).gradient (f j w) x) ≤ 1 ∧
        (∀ v : TangentSpace (𝓡 (m + 2)) x,
          (D (φ j)).k8 (f j w) x v v ≤ (5 / r) * (g (φ j)).inner x v v) ∧
        1 - δ ^ 2 ≤ (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ∧
        (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ≤ 1 ∧
        ∀ v : TangentSpace (𝓡 (m + 2)) x,
          (D (φ j)).k8 (u j w) x v v ≤ (5 / r) * (g (φ j)).inner x v v) ∧
      (f j w) ⁻¹' Icc (55 * r / 96) (9 * r / 10) ⊆ (g (φ j)).ball (center j w) (2 * r) ∧
      {x : (M (φ j)) | ((g (φ j)).edist (center j w) x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)} ⊆
        (f j w) ⁻¹' Icc (7 * r / 12) (3 * r / 5) ∧
      ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
        IsCompact ((f j w) ⁻¹' {t}) ∧
        ∃ h : (M (φ j)) → ℝ, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ h ∧
          let U := (u j w) ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
          (∀ x : (M (φ j)), (f j w) x = t → Metric.closedBall x (s / 16) ⊆ U) ∧
          ∀ x ∈ U,
            (1 / 2 : ℝ) ≤ (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ∧
            (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ≤ 1 ∧
            (1 / 2 : ℝ) ≤ (g (φ j)).cV x ((D (φ j)).gradient h x) ∧
            (g (φ j)).cV x ((D (φ j)).gradient h x) ≤ 1 ∧
            (g (φ j)).inner x ((D (φ j)).gradient (u j w) x) ((D (φ j)).gradient h x) ≤ -1 + 128 * δ ∧
            ∀ v : TangentSpace (𝓡 (m + 2)) x,
              (D (φ j)).k8 (u j w) x v v ≤ (3 / s) * (g (φ j)).inner x v v ∧
              (D (φ j)).k8 h x v v ≤ (3 / s) * (g (φ j)).inner x v v) ∧
      ∀ C : ℝ, 0 ≤ C →
        (∀ᶠ j in atTop, ∀ w : T j,
          let r := radius j w
          let U := (g (φ j)).ahS (hf j w)
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI (t : ℝ) := ahu (hf j w) U
            ((g (φ j)).atu (hf j w)) (m + 1) t
          letI (t : ℝ) := alx (hf j w) U
            ((g (φ j)).atu (hf j w)) (m + 1) t
          let DL := fun t => (RiemannianMetric.arI
            (hf j w) U ((g (φ j)).atu (hf j w)) t (g (φ j))).abj
          ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
            (∫ z, max 0 ((DL t).aF z)
              ∂(g (φ j)).awL (hf j w) U ((g (φ j)).atu (hf j w)) t) ≤
            C * (r ^ (m - 1) + ∫ z,
              (D (φ j)).bVD (f j w) (fun _ => 1)
                (d2A m / t) (aai (f j w) U t z)
              ∂(g (φ j)).awL (hf j w) U ((g (φ j)).atu (hf j w)) t)) →
        ∃ i : S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          (∀ j, 0 < a (ψ j) i) ∧
          Tendsto (fun j => ∫ x in (g (φ (ψ j))).ball (q (ψ j) i) (4 * a (ψ j) i),
            (D (φ (ψ j))).aF x ∂(g (φ (ψ j))).e6) atTop atTop := by
  classical
  let (j : ℕ) := (g j).toMetricSpace
  obtain ⟨ψ, hψ, sr9⟩ := nMQ
    (fun j => ∫ x in (g j).ball (p j) 1, (D j).aF x ∂(g j).e6)
    (fun j => (j : ℝ)) abo
  have al5 : Tendsto (fun j => ∫ x in (g (ψ j)).ball (p (ψ j)) 1,
      (D (ψ j)).aF x ∂(g (ψ j)).e6) atTop atTop :=
    tendsto_atTop_mono (fun j => (sr9 j).le) tendsto_natCast_atTop_atTop
  have ssa := nMP hconv ψ hψ.tendsto_atTop
  obtain ⟨B, F, S, b, ρ, χ, ref, q, hB, dw0, hBmax, hS, _,
      hb, bBN, hρ, hρb, awx, hχ, _, gkI, dL2, hq, hzero, hcover⟩ :=
    ssb
      (fun j => g (ψ j)) (fun j => D (ψ j)) (fun j => hcomplete (ψ j))
      (fun j => hsec (ψ j)) (fun j => p (ψ j)) ssa cj7
      iJ (by nlinarith : 0 ≤ aMd) aec aeB cx1 hcap
      (cj8.trans (by norm_num)) hR
  obtain ⟨A, hA, _, ae3⟩ := hcover (fun _ => b / 12) (fun _ => by positivity)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ae3
  let φ := fun j => ψ (χ (j + J))
  have hφ : StrictMono φ :=
    hψ.comp (hχ.comp (fun x y hxy => Nat.add_lt_add_right hxy J))
  have nMR : Tendsto (fun j => ∫ x in (g (φ j)).ball (p (φ j)) 1,
      (D (φ j)).aF x ∂(g (φ j)).e6) atTop atTop :=
    (al5.comp hχ.tendsto_atTop).comp (tendsto_add_atTop_nat J)
  have hcov (j : ℕ) : (g (φ j)).ball (p (φ j)) 1 ⊆
      (⋃ z : A, {x : M (φ j) | ((g (φ j)).edist (ref (j + J) z.val.1) x).toReal ∈
        Icc (113 * z.val.2 / 96) (19 * z.val.2 / 16)}) ∪
          ⋃ i : S, (g (φ j)).ball (q (j + J) i) (b / 12) := by
    intro x hx
    have hx' : x ∈ Metric.ball (p (φ j)) 1 := by
      simpa only [(g (φ j)).toMetricSpace_ball] using hx
    rcases (hJ (j + J) (by omega)).1 hx' with hord | aqb
    · obtain ⟨z, hz, hlo, hhi⟩ := mem_iUnion₂.mp hord
      apply Or.inl
      refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_, ?_⟩
      · change 113 * z.2 / 96 ≤ dist (ref (j + J) z.1) x
        convert hlo using 1
        ring
      · change dist (ref (j + J) z.1) x ≤ 19 * z.2 / 16
        convert hhi using 1
        ring
    · apply Or.inr
      simpa only [(g (φ j)).toMetricSpace_ball] using aqb
  have hasc (j : ℕ) (z : A) :
      ∀ x : M (φ j), z.val.2 / 2 < dist (ref (j + J) z.val.1) x →
        dist (ref (j + J) z.val.1) x < 3 * z.val.2 →
          aNs (1 - δ ^ 2 / 8) (ref (j + J) z.val.1) x := by
    intro x hlo hhi
    exact (hJ (j + J) (by omega)).2 z.val z.property x hlo.le hhi.le
  refine ⟨B, S, b, ρ, φ, fun j => ref (j + J), fun j => q (j + J), A,
    hB, dw0, hBmax, hS, hb, bBN, hρ, hρb, awx, hφ,
    (fun y => (gkI y).comp (tendsto_add_atTop_nat J)),
    (fun y => nMP (dL2 y)
      (fun j => j + J) (tendsto_add_atTop_nat J)),
    (fun j i => hq (j + J) i), ?_,
    (fun z hz => ⟨(hA z hz).2.1, by
      have hzB := (hA z hz).2.2.2
      have fCB := (hB z.1).2
      linarith, (hA z hz).2.2.2⟩), hcov, nMR, ?_⟩
  · intro i
    exact ⟨(hzero i).1.comp (tendsto_add_atTop_nat J),
      (hzero i).2.1.comp (tendsto_add_atTop_nat J),
      (hzero i).2.2.comp (tendsto_add_atTop_nat J)⟩
  · exact ssc hm
      (fun j => g (φ j)) (fun j => D (φ j)) (fun j => hcomplete (φ j))
      (fun j => hsec (φ j)) (fun j => p (φ j))
      (fun j (z : A) => ref (j + J) z.val.1) (fun z : A => z.val.2)
      (fun j => q (j + J)) hδ aqC hb
      (bBN.trans (cj8.trans (by norm_num)))
      (iJ.trans aec).le
      (fun z : A => ⟨(hA z.val z.property).2.1, (hA z.val z.property).2.2.1⟩)
      hasc hcov nMR
end PoincareMT.RiemannianMetric
end
end
section
open Set Function TopologicalSpace MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology BigOperators
set_option maxHeartbeats 2000000
universe u
theorem PoincareMT.RiemannianMetric.sxG
    (m k : ℕ) (hm : 1 ≤ m) {Δ : ℝ}
    (hΔ : 0 < Δ) (cqQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1)))
    (syv : Δ ≤ 1 / (256 * ((k : ℝ) + 2)^2))
    (hind : ∀ H η : ℝ, 0 ≤ H → 0 < η → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [T3Space M]
        [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 2) + k))) M]
        [IsManifold (𝓡 ((m + 2) + k)) ∞ M],
        PoincareMT.dxd ((m + 2) + k) (m + 1) (k + 1)
          (by omega) M Δ H η C₀) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε^2 / 2048
    let v := 1 - σ^2 / 8
    0 < v ∧ v < 1 ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ r₀ B : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 < B ∧
        ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
          [MeasurableSpace M] [BorelSpace M]
          [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 2) + k))) M]
          [IsManifold (𝓡 ((m + 2) + k)) ∞ M]
          (g : RiemannianMetric ((m + 2) + k) M) (D : aO g),
          mC g →
          (∀ x (z w : TangentSpace (𝓡 ((m + 2) + k)) x),
            -1 ≤ D.oH x z w) →
          ∀ (f h : Fin k → M → ℝ)
            (hf : ∀ i, ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ,ℝ) ∞ (f i))
            (hh : ∀ i, ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ,ℝ) ∞ (h i))
            (U : Opens M) (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
            (∀ x ∈ U, ∀ i,
              g.cV x (D.gradient (f i) x) ≤ 1 ∧
              g.cV x (D.gradient (h i) x) ≤ 1 ∧
              g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2*δ) →
            (∀ x ∈ U, ∀ i j, i ≠ j →
              |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
              |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
              |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
              |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ) →
            (∀ x ∈ U, ∀ i j, i ≠ j →
              g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0) →
            (∀ x ∈ U, ∀ i z,
              D.k8 (f i) x z z ≤ C*g.inner x z z ∧
              D.k8 (h i) x z z ≤ C*g.inner x z z) →
            let P := fun x i => f i x
            let hP : ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ,Fin k → ℝ) ∞ P :=
              contMDiff_pi_space.mpr hf
            ∀ (hreg : ∀ x ∈ U, Surjective
                (mfderiv (𝓡 ((m + 2) + k)) 𝓘(ℝ,Fin k → ℝ) P x))
              (c : Fin k → ℝ),
              letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+2)+k))) =
                  (m+2)+k) := ⟨finrank_euclideanSpace_fin⟩
              letI := ajb (m := m+2) hP U hreg c
              letI := akU (m := m+2) hP U hreg c
              let L := afj P U c
              let incl := abe P U c
              let gL := g.aoz hP U hreg c
              ∀ (p : L) (K : L → ℝ), Continuous K → (∀ x, 0 ≤ K x) →
                (∀ x (z w : TangentSpace (𝓡 (m+2)) x),
                  -K x ≤ gL.abj.oH x z w) →
                ∀ r : ℝ, 0 < r → r ≤ r₀ →
                  (∀ y, g.edist (incl p) y ≤ ENNReal.ofReal (4*r) → y ∈ U) →
                  (∀ y : M, r/2 < (g.edist (incl p) y).toReal →
                    (g.edist (incl p) y).toReal < 3*r →
                    ∀ a : ℝ, 0 < a → ∃ z : M, (g.edist y z).toReal < a ∧
                      v*(g.edist y z).toReal <
                        (g.edist (incl p) z).toReal - (g.edist (incl p) y).toReal) →
                  (∫ x in {x : L | (g.edist (incl p) (incl x)).toReal ∈
                      Icc (113*r/96) (19*r/16)},
                    max 0 (gL.abj.aF x) ∂gL.e6) ≤
                    B*(r^m + ∫ x in {x : L | (g.edist (incl p) (incl x)).toReal ∈
                      Icc (r/2) (3*r)}, K x ∂gL.e6) := by
  classical
  dsimp only
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε^2 / 2048
  let τ := 1 / (1 + σ^2 / 8)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have cyd : ε * (8 * ((k : ℝ) + 1)) = Δ := by
    dsimp [ε]; exact div_mul_cancel₀ _ (by positivity)
  have g60 : Δ ≤ 1 / 16 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16 * ((k : ℝ) + 1))).mp cqQ
    nlinarith [mul_nonneg hk hΔ.le]
  have nOs : ε ≤ 1 / 128 := by nlinarith [mul_nonneg hk hε.le]
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ1 : σ ≤ 1 := by dsimp [σ]; nlinarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    apply (div_le_one (by positivity)).mpr
    nlinarith only [sq_nonneg σ]
  have hv : 0 < 1 - σ^2 / 8 := by nlinarith
  have hv1 : 1 - σ^2 / 8 < 1 := by nlinarith
  obtain ⟨δ₀, μ, η, hδ₀, hμ, hη, azl⟩ :=
    Poincare.apI.syf hΔ cqQ
  refine ⟨hv, hv1, δ₀, hδ₀, ?_⟩
  intro C hC
  obtain ⟨r₁, H, hr₁, nOK, hH, biy⟩ := azl C hC
  let ρ := min 1 (η / 80)
  let A := 9 * Real.exp (256 * H * ρ)
  let q := ρ / (4 * A ^ (k + 1))
  let N := ⌈RiemannianMetric.akE ((m + 2) + k) 1 3 /
    RiemannianMetric.akE ((m + 2) + k) 1 (q / 2)⌉₊
  let Λ := max 1 ((N : ℝ) * ρ)
  let β := min (40 * ρ) (q / 4)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨C₀, hC₀, kHM⟩ := hind (Λ*H) (β/Λ) (mul_nonneg hΛ.le hH) (div_pos hβ hΛ)
  have hℓ : 0 < τ/1024 := by positivity
  have hℓ1 : τ/1024 ≤ 1 := by linarith
  obtain ⟨B, hB, abC⟩ :=
    RiemannianMetric.syl
      m k hm hΔ.le syv hℓ hℓ1 hH hη hC₀
  let T := Poincare.apI.gli
  refine ⟨min r₁ (1/Λ), ((T.card:ℝ)+1)*B, by positivity,
    (min_le_left _ _).trans nOK, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g D hc hsec f h hf hh U δ hδ aqC
    hpair mD aJw agQ hreg c
  let P := fun x i => f i x
  let hP : ContMDiff (𝓡 ((m+2)+k)) 𝓘(ℝ,Fin k → ℝ) ∞ P := contMDiff_pi_space.mpr hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+2)+k))) =
      (m+2)+k) := ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m+2) hP U hreg c
  let := akU (m := m+2) hP U hreg c
  let L := afj P U c
  let incl := abe P U c
  let gL := g.aoz hP U hreg c
  intro p K hKc hK cee r hr azm adr aLC
  let p₀ := incl p
  let : ConnectedSpace M := { toNonempty := ⟨p₀⟩ }
  have hrr₁ : r ≤ r₁ := azm.trans (min_le_left _ _)
  have a9N : r ≤ 1/2 := hrr₁.trans nOK
  have bn5 : Λ*r ≤ 1 := by
    have hh := (le_div_iff₀ hΛ).mp (azm.trans (min_le_right _ _))
    nlinarith
  obtain ⟨syw, hδε, aed, hcenter, b8W, bpX⟩ :=
    biy δ hδ aqC r hr hrr₁
  have cF5 : ∀ x∈U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ ε := by
    intro x hx i j hij
    exact ⟨(mD x hx i j hij).1.trans hδε,
      (mD x hx i j hij).2.2.1.trans hδε,
      (mD x hx i j hij).2.2.2.trans hδε⟩
  obtain ⟨u, F, hu, hF, syx, fCY, c61, sW, lP, ao2⟩ :=
    g.swm (m := m+1)
      D hc hsec p₀ f h U.isOpen hf hh hδ hC (mul_pos hμ hr)
      (fun i x hx => hpair x hx i)
      (fun i x hx z => agQ x hx i z) aJw hr (by linarith)
      hΔ cqQ adr aed cF5 aLC
  have zL : σ^4*r/1048576 ≤ r/65536 := by
    have hpow : σ^4 ≤ 1 := pow_le_one₀ hσ.le hσ1
    have hh := mul_le_mul_of_nonneg_right hpow hr.le
    nlinarith
  have akM : ∀ x, (g.edist p₀ x).toReal∈Icc (113*r/96) (19*r/16) →
      |u x-τ*(g.edist p₀ x).toReal|≤τ*(r/65536) := by
    intro x hx
    exact (lP x (by linarith [hx.1]) (by linarith [hx.2])).1.trans
      (mul_le_mul_of_nonneg_left zL hτ.le)
  have hFeq : F = fun x => (1-Δ/4)*u x+((Δ/4)/((k:ℝ)+1))*∑ i, h i x := funext syx
  have syy :
      let s := τ*r/1024
      let center := fun t : Icc (7/12:ℝ) (3/5) =>
        (1-Δ/4)*(2*τ*((t:ℝ)*r))+((Δ/4)/((k:ℝ)+1))*∑ i, h i p₀
      let S := fun (t : Icc (7/12:ℝ) (3/5)) (b : ℝ) =>
        {x : L | u (incl x)∈Ioo (2*τ*((t:ℝ)*r)-s/4) (2*τ*((t:ℝ)*r)+s/4) ∧
          F (incl x)-center t+s/16∈Icc (3*s/64) b}
      ∀ t∈T, (∫ x in S t (5*s/64), max 0 (gL.abj.aF x)
        ∂gL.e6) ≤
          B*(r^m+∫ x in S t (15*s/128), K x ∂gL.e6) := by
    dsimp only
    intro t ht
    let s := τ*r/1024
    let z := 2*τ*((t:ℝ)*r)
    let b := (1-Δ/4)*z+((Δ/4)/((k:ℝ)+1))*∑ i, h i p₀
    have hs : 0 < s := by dsimp [s]; positivity
    have htR : (t:ℝ)*r ∈ Icc (7*r/12) (9*r/10) := by
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_right t.property.1 hr.le,
        mul_le_mul_of_nonneg_right t.property.2 hr.le, hr]
    obtain ⟨hcompact, w, hw, hS, je3, agO, aeWQ,
      je4, nN7, nN8, eHn, aeWR, bZF⟩ := ao2 ((t:ℝ)*r) htR
    let S : Opens M :=
      ⟨{x : M | u x∈Ioo (z-s/4) (z+s/4) ∧ ∀ i, |f i x-f i p₀|<μ*r},hS⟩
    have hSU : (S:Set M)⊆U := by
      intro x hx
      have cOc := (je4 x hx.1).2.1
      apply adr x
      rw [←ENNReal.ofReal_toReal (g.edist_ne_top p₀ x)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let G := fun x => (1-Δ/4)*w x+((Δ/4)/((k:ℝ)+1))*∑ i, h i x
    have hG : ContMDiff (𝓡 ((m+2)+k)) 𝓘(ℝ,ℝ) ∞ G :=
      (contMDiff_const.mul hw).add
        (contMDiff_const.mul (ContMDiff.sum (fun i _ => hh i)))
    obtain ⟨bKK, kHN⟩ := abC M (kHM M) g D hc hsec f h F G hf hh hF hG
      S p₀ r b hr a9N bn5
      (fun x hx i => ⟨((eHn x hx).1 i).1.2,
        ((eHn x hx).1 i).2.1.2⟩)
      (fun x hx i => ((eHn x hx).1 i).2.2)
      (by
        intro x hx i j hij
        have hij' := (eHn x hx).2.1 i j hij
        have hji' := (eHn x hx).2.1 j i hij.symm
        refine ⟨hij'.1, ?_, hij'.2.1, hij'.2.2.1⟩
        let : Bundle.RiemannianBundle (TangentSpace (𝓡 ((m+2)+k)) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        change |inner ℝ (D.gradient (Fin.cons (α := fun _ : Fin (k+1) => M → ℝ) F f i) x)
          (D.gradient (Fin.cons (α := fun _ : Fin (k+1) => M → ℝ) G h j) x)| ≤ Δ
        have hji := hji'.2.1
        change |inner ℝ (D.gradient (Fin.cons (α := fun _ : Fin (k+1) => M → ℝ) G h j) x)
          (D.gradient (Fin.cons (α := fun _ : Fin (k+1) => M → ℝ) F f i) x)| ≤ Δ at hji
        simpa only [real_inner_comm] using hji)
      (fun x hx i j hij => ((eHn x hx).2.1 i j hij).2.2.2)
      (by
        intro x hx i v
        let : Bundle.RiemannianBundle (TangentSpace (𝓡 ((m+2)+k)) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        have hv : 0 ≤ g.inner x v v := by
          change 0 ≤ inner ℝ v v
          exact real_inner_self_nonneg
        have hb := (eHn x hx).2.2.2 v i
        exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right bpX hv),
          hb.2.trans (mul_le_mul_of_nonneg_right bpX hv)⟩)
    let := ajb (m := m+2) hP S bKK c
    let := akU (m := m+2) hP S bKK c
    let LS := afj P S c
    let djK := abe P S c
    let gS := g.aoz hP S bKK c
    let j : LS → L := fun x => ⟨⟨djK x,hSU x.1.2⟩,x.2⟩
    have azf : (fun i => f i p₀) = c := p.2
    have nOL : IsProperMap
        ((Ioo (b-s/16) (b+s/16)).restrictPreimage (F ∘ djK)) := by
      have hp := bZF.2.1
      change IsProperMap ((Ioo (b-s/16) (b+s/16)).restrictPreimage
        (F ∘ abe P S (fun i => f i p₀))) at hp
      rw [azf] at hp
      exact hp
    have hinner (x : LS) (hx : F (djK x)∈Ioo (b-s/16) (b+s/16)) :
        u (djK x)∈Ioo (z-s/6) (z+s/6) := by
      have hh := bZF.2.2.2
      change ∀ x : afj P S (fun i => f i p₀),
        F (abe P S (fun i => f i p₀) x)∈Ioo (b-s/16) (b+s/16) →
          u (abe P S (fun i => f i p₀) x)∈Ioo (z-s/6) (z+s/6) at hh
      rw [azf] at hh
      exact hh x hx
    have d2M (x : M) (hx : x∈S) (hxc : P x=c)
        (hxF : F x∈Ioo (b-s/16) (b+s/16)) :
        ∀ y, g.edist x y≤ENNReal.ofReal (η*r) → y∈S := by
      let xx : LS := ⟨⟨x,hx⟩,hxc⟩
      have hxi : u x∈Ioo (z-s/6) (z+s/6) := hinner xx hxF
      have bEx : ∀ i, f i x=f i p₀ := fun i => congrFun (hxc.trans azf.symm) i
      have hb := g.sxw
        hc f hf hu p₀ hr hτ hτ1 zL (mul_pos hμ hr) htR sW
        (fun y hy hy' => ⟨(lP y hy hy').1,(lP y hy hy').2.2.1⟩)
        (fun i y hy => (hpair y (adr y hy) i).1) x bEx hxi
      intro y hy
      apply hb y
      change min (s/96) ((μ*r)/2)=η*r at b8W
      change g.edist x y≤ENNReal.ofReal (min (s/96) ((μ*r)/2))
      rw [b8W]
      exact hy
    obtain ⟨hj, _, d7, _, _⟩ :=
      g.nOF hP U S hSU hreg c
    have hjc : Continuous j := hj.continuous
    have syA (x : LS) (v w : TangentSpace (𝓡 (m+2)) x) :
        -K (j x)≤gS.abj.oH x v w := by
      rw [gS.abj.cyk
        gL.abj isOpen_univ hj.contMDiffOn
        (fun y _ => d7 y) (mem_univ x)]
      exact cee _ _ _
    have hsℓ : (τ/1024)*r=s := by dsimp [s]; ring
    dsimp only at kHN
    rw [hsℓ] at kHN
    have hbound := kHN c nOL
      (by
        intro x hx hxc hxF
        have hh := (je4 x hx.1).2.1
        rw [←ENNReal.ofReal_toReal (g.edist_ne_top p₀ x)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hh)
      d2M (K ∘ j) (hKc.comp hjc).continuousOn
      (fun x _ => hK (j x)) (fun x _ => syA x)
    let ψ := fun x : M => F x-b+s/16
    have syC : IsProperMap
        ((Ioo (0:ℝ) (s/8)).restrictPreimage (ψ ∘ djK)) :=
      nOL.nOJ
    have nOM (b' : ℝ) (hb' : b'<s/8) :
        (∫ x in (ψ ∘ djK) ⁻¹' Icc (3*s/64) b',
          max 0 (gS.abj.aF x) ∂gS.e6) =
        (∫ x in {x:L | u (incl x)∈Ioo (z-s/4) (z+s/4) ∧
            ψ (incl x)∈Icc (3*s/64) b'},
          max 0 (gL.abj.aF x) ∂gL.e6) ∧
        (∫ x in (ψ ∘ djK) ⁻¹' Icc (3*s/64) b', K (j x) ∂gS.e6) =
        (∫ x in {x:L | u (incl x)∈Ioo (z-s/4) (z+s/4) ∧
            ψ (incl x)∈Icc (3*s/64) b'}, K x ∂gL.e6) := by
      obtain ⟨hR,hW⟩ := g.syd
        hP U S hSU hreg c ψ syC (3*s/64) b'
        (fun t ht => ⟨by linarith [ht.1],ht.2.trans_lt hb'⟩)
      have hset : {x:L | incl x∈S ∧ ψ (incl x)∈Icc (3*s/64) b'} =
          {x:L | u (incl x)∈Ioo (z-s/4) (z+s/4) ∧
            ψ (incl x)∈Icc (3*s/64) b'} := by
        ext x
        constructor
        · exact fun hx => ⟨hx.1.1,hx.2⟩
        · intro hx
          refine ⟨⟨hx.1,?_⟩,hx.2⟩
          intro i
          have hh : f i (incl x)=f i p₀ := congrFun (x.2.trans azf.symm) i
          simp only [hh,sub_self,abs_zero]
          positivity
      refine ⟨?_,?_⟩
      · have hh := hR (fun x => max 0 x)
        change (∫ x in (ψ ∘ djK) ⁻¹' Icc (3*s/64) b',
            max 0 (gS.abj.aF x) ∂gS.e6) =
          ∫ x in {x:L | incl x∈S ∧ ψ (incl x)∈Icc (3*s/64) b'},
            max 0 (gL.abj.aF x) ∂gL.e6 at hh
        rw [hset] at hh
        exact hh
      · have hh := hW K
        change (∫ x in (ψ ∘ djK) ⁻¹' Icc (3*s/64) b', K (j x) ∂gS.e6) =
          ∫ x in {x:L | incl x∈S ∧ ψ (incl x)∈Icc (3*s/64) b'}, K x ∂gL.e6 at hh
        rw [hset] at hh
        exact hh
    have hi := nOM (5*s/64) (by linarith)
    have ho := nOM (15*s/128) (by linarith)
    change (∫ x in (ψ ∘ djK) ⁻¹' Icc (3*s/64) (5*s/64),
        max 0 (gS.abj.aF x) ∂gS.e6) ≤
      B*(r^m+∫ x in (ψ ∘ djK) ⁻¹' Icc (3*s/64) (15*s/128), K (j x) ∂gS.e6) at hbound
    rw [hi.1,ho.2] at hbound
    exact hbound
  have hsum := g.syh
    D hc f h u hf hh hu U hreg c p hΔ cqQ hδ syw hr adr
    (fun i x hx => hpair x hx i) sW akM K hKc hK B hB.le
    (by simpa only [hFeq, Nat.add_sub_cancel] using syy)
  refine hsum.trans ?_
  have hnonneg : 0 ≤ r^m+∫ x in {x:L | (g.edist p₀ (incl x)).toReal∈Icc (r/2) (3*r)},
      K x ∂gL.e6 := add_nonneg (pow_nonneg hr.le _) (integral_nonneg hK)
  apply mul_le_mul_of_nonneg_right _ hnonneg
  nlinarith
end
section
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
open abq ah8
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem uhH {g : RiemannianMetric n M}
    (D : aO g) {s : M → ℝ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s)
    (q : M) {u : aW → Qa ℝ (Fin n)} {f : aW → M}
    {p : aW} (hu : Ql ℝ 2 u p)
    (hut : u p ∈ (extChartAt (𝓡 n) q).target)
    (hmap : ((extChartAt (𝓡 n) q).symm ∘ u) =ᶠ[𝓝 p] f)
    (ai3 : (∑ i : Fin 2, aco
      (aaZ (g.c7 (extChartAt (𝓡 n) q).symm)) u
      (fun x => fderiv ℝ u x (b i)) (b i) p) = 0) :
    (∑ i : Fin 2, fderiv ℝ (fderiv ℝ (s ∘ f)) p (b i) (b i)) =
      ∑ i : Fin 2, D.k8 s (f p)
        (mfderiv (𝓡 2) (𝓡 n) f p (b i)) (mfderiv (𝓡 2) (𝓡 n) f p (b i)) := by
  let c := extChartAt (𝓡 n) q
  let r := s ∘ c.symm
  let Gamma := aaZ (g.c7 c.symm)
  have hcs : Qt (𝓡 n) (𝓡 n) ∞ c.symm (u p) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hut)
  have hr : Ql ℝ 2 r (u p) :=
    (contMDiffAt_iff_contDiffAt.mp ((hs _).comp _ hcs)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hdu : mfderiv (𝓡 2) (𝓡 n) f p =
      (mfderiv (𝓡 n) (𝓡 n) c.symm (u p)).comp (fderiv ℝ u p) := by
    have hd := mfderiv_comp p (hcs.mdifferentiableAt (by simp))
      (hu.contMDiffAt.mdifferentiableAt (by norm_num))
    rw [mfderiv_eq_fderiv] at hd
    exact hmap.mfderiv_eq.symm.trans hd
  have hvalue : c.symm (u p) = f p := hmap.self_of_nhds
  have hH (i : Fin 2) : D.k8 s (f p)
      (mfderiv (𝓡 2) (𝓡 n) f p (b i)) (mfderiv (𝓡 2) (𝓡 n) f p (b i)) =
      fderiv ℝ (fderiv ℝ r) (u p) (fderiv ℝ u p (b i)) (fderiv ℝ u p (b i)) -
        fderiv ℝ r (u p) (Gamma (u p) (fderiv ℝ u p (b i)) (fderiv ℝ u p (b i))) := by
    have hh := D.gmn q hut (hs _)
      (fderiv ℝ u p (b i)) (fderiv ℝ u p (b i))
    change D.k8 s (c.symm (u p))
      (((mfderiv (𝓡 n) (𝓡 n) c.symm (u p)).comp (fderiv ℝ u p)) (b i))
      (((mfderiv (𝓡 n) (𝓡 n) c.symm (u p)).comp (fderiv ℝ u p)) (b i)) = _ at hh
    rw [← hdu, hvalue] at hh
    exact hh
  have heq : r ∘ u =ᶠ[𝓝 p] s ∘ f := by
    filter_upwards [hmap] with x hx
    exact congrArg s hx
  have ht : (fderiv ℝ (fderiv ℝ u) p (b 0) (b 0) +
      Gamma (u p) (fderiv ℝ u p (b 0)) (fderiv ℝ u p (b 0))) +
      (fderiv ℝ (fderiv ℝ u) p (b 1) (b 1) +
      Gamma (u p) (fderiv ℝ u p (b 1)) (fderiv ℝ u p (b 1))) = 0 := by
    change (∑ i : Fin 2, aco Gamma u
      (fun x => fderiv ℝ u x (b i)) (b i) p) = 0 at ai3
    simp only [aco, q6.ckt hu, Fin.sum_univ_two] at ai3
    exact ai3
  have ht' := congrArg (fderiv ℝ r (u p)) ht
  simp only [map_add, map_zero] at ht'
  rw [← heq.fderiv.fderiv_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    q6.dj9 hr hu, q6.dj9 hr hu]
  rw [hH 0, hH 1]
  linarith only [ht']
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem oxp {H K : Plane → ℝ}
    (hHc : Continuous H) (hKc : Continuous K)
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hKs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ K aaP)
    (gum : ∀ x ∈ aaP, D.laplacian H x = 0)
    (gul : ∀ x ∈ aaP, D.laplacian K x = 0)
    (fq : ∀ x, a2T x = 0 → H x ≤ K x) :
    ∀ x, 0 ≤ a2T x → H x ≤ K x := by
  have h := ov5 D (hHc.sub hKc) (hHs.sub hKs)
    (C := 0) (by
      intro x hx
      obtain ⟨U, hUs, -, -, hUH⟩ := dMM a5t hHs hx
      obtain ⟨V, hVs, -, -, hVK⟩ := dMM a5t hKs hx
      have heq : (fun y => U y - V y) =ᶠ[𝓝 x] (fun y => H y - K y) := by
        filter_upwards [hUH, hVK] with y hy hy'
        rw [hy, hy']
      change 0 ≤ D.laplacian (fun y => H y - K y) x
      rw [← D.aUf heq, D.laplacian_sub hUs hVs,
        D.aUf hUH, D.aUf hVK,
        gum x hx, gul x hx, sub_self])
    (fun x hx => sub_nonpos.mpr (fq x hx))
  intro x hx
  exact sub_nonpos.mp (h x hx)
theorem ujp {H K : Plane → ℝ}
    (hHc : Continuous H) (hKc : Continuous K)
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hKs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ K aaP)
    (gum : ∀ x ∈ aaP, D.laplacian H x = 0)
    (gul : ∀ x ∈ aaP, D.laplacian K x = 0)
    (fq : ∀ x, a2T x = 0 → H x = K x) :
    EqOn H K {x : Plane | 0 ≤ a2T x} := by
  have hHK := oxp D hHc hKc hHs hKs gum gul
    (fun x hx => (fq x hx).le)
  have hKH := oxp D hKc hHc hKs hHs gul gum
    (fun x hx => (fq x hx).ge)
  intro x hx
  exact le_antisymm (hHK x hx) (hKH x hx)
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
private theorem ju6 :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x : Plane => ‖x‖ ^ 2) :=
  contMDiff_iff_contDiff.mpr (contDiff_id.norm_sq ℝ)
theorem ulf {x : Plane} (hx : x ≠ 0) :
    0 < g.inner x (D.gradient (fun y : Plane => ‖y‖ ^ 2) x)
      (D.gradient (fun y : Plane => ‖y‖ ^ 2) x) := by
  apply g.pos x
  intro hzero
  have h := D.aha (fun y : Plane => ‖y‖ ^ 2) x x
  rw [hzero] at h
  have hd : fderiv ℝ (fun y : Plane => ‖y‖ ^ 2) x x = 2 * ‖x‖ ^ 2 := by
    have heq := congrArg (fun L : Plane →L[ℝ] ℝ => L x)
      ((hasFDerivAt_id x).norm_sq).fderiv
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      add_apply, ContinuousLinearMap.comp_id,
      smul_apply, id_eq, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      two_smul, two_mul] using heq
  have hdf : mvfderiv (𝓡 2) (fun y : Plane => ‖y‖ ^ 2) x x =
      fderiv ℝ (fun y : Plane => ‖y‖ ^ 2) x x := by
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  rw [hdf, hd] at h
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinner : g.inner x 0 x = 0 := by simp
  rw [hinner] at h
  nlinarith [sq_pos_of_pos hn]
theorem oxb (c : ℝ) (x : Plane) :
    D.laplacian (fun y : Plane => Real.exp (c * ‖y‖ ^ 2)) x =
      Real.exp (c * ‖x‖ ^ 2) *
        (c * D.laplacian (fun y : Plane => ‖y‖ ^ 2) x +
          c ^ 2 * g.inner x (D.gradient (fun y : Plane => ‖y‖ ^ 2) x)
            (D.gradient (fun y : Plane => ‖y‖ ^ 2) x)) := by
  let F : ℝ → ℝ := fun r => Real.exp (c * r)
  have hF : Qs ℝ ∞ F := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hdF (r : ℝ) : deriv F r = c * Real.exp (c * r) := by
    have h := (Real.hasDerivAt_exp (c * r)).comp r ((hasDerivAt_id r).const_mul c)
    simpa only [F, Function.comp_def, mul_one, one_mul, mul_comm] using h.deriv
  have k8s (r : ℝ) : deriv (deriv F) r = c ^ 2 * Real.exp (c * r) := by
    rw [show deriv F = fun s => c * F s from funext hdF]
    rw [deriv_const_mul _ (hF.differentiable (by simp) r), hdF]
    ring
  have h := D.c7B ju6 hF x
  rw [hdF, k8s] at h
  change D.laplacian (fun y : Plane => Real.exp (c * ‖y‖ ^ 2)) x = _ at h
  rw [h]
  ring
theorem ov6 :
    ∃ alpha : ℝ, 0 < alpha ∧
      ∀ x, 0 ≤ a2T x →
        0 < D.laplacian (fun y : Plane => Real.exp (alpha * ‖y‖ ^ 2)) x ∧
        0 < D.laplacian (fun y : Plane => Real.exp (-alpha * ‖y‖ ^ 2)) x := by
  let f : Plane → ℝ := fun x => ‖x‖ ^ 2
  let E : Plane → ℝ := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  let K := {x : Plane | 0 ≤ a2T x}
  have hK : Qn K := dAq
  have hKne : K.Nonempty := guk.nonempty
  have hEc : Continuous E := D.bsj ju6 ju6
  have hEp (x : Plane) (hx : x ∈ K) : 0 < E x := by
    apply ulf D
    intro hz
    have h := ((dPU x).mp hx).1
    norm_num [hz] at h
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hEc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKne
    (D.bir ju6).abs.continuousOn
  let alpha := (|D.laplacian f b| + 1) / E a
  have aal : 0 < alpha := div_pos (by positivity) (hEp a ha)
  have ulg : alpha * E a = |D.laplacian f b| + 1 :=
    div_mul_cancel₀ _ (hEp a ha).ne'
  refine ⟨alpha, aal, ?_⟩
  intro x hx
  have hbound : |D.laplacian f x| < alpha * E x := by
    have hmul := mul_le_mul_of_nonneg_left (hmin hx) aal.le
    have cq8 : |D.laplacian f x| ≤ |D.laplacian f b| := hmax hx
    linarith
  have hp : 0 < alpha * E x + D.laplacian f x := by
    linarith [neg_abs_le (D.laplacian f x)]
  have hm : 0 < alpha * E x - D.laplacian f x := by
    linarith [le_abs_self (D.laplacian f x)]
  constructor
  · rw [oxb]
    apply mul_pos (Real.exp_pos _)
    have h := mul_pos aal hp
    change 0 < alpha * D.laplacian f x + alpha ^ 2 * E x
    nlinarith
  · rw [oxb]
    apply mul_pos (Real.exp_pos _)
    have h := mul_pos aal hm
    change 0 < -alpha * D.laplacian f x + (-alpha) ^ 2 * E x
    nlinarith
end PoincareMT.agK
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
theorem yEu
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (f : G.f9.carrier → L.f9.carrier)
    (hconv : Tendsto (fun k ↦ ((L.embedding (σ k)).inverse
      (0, ((G.embedding (σ k)).toFun (0, G.m4.base)).2)).2) atTop
        (𝓝 (f G.m4.base))) :
    f G.m4.base = L.m4.base := by
  let := (G.m4.w9 0).toMetricSpace
  let := (L.m4.w9 0).toMetricSpace
  apply tendsto_nhds_unique hconv
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hr : 0 < ε / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually
    (eyI C F H G L aBC aET azO aHw hsource hr))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hp : G.m4.base ∈ G.m4.awj 0 (ε / 4) := by
    change G.m4.base ∈ (G.m4.w9 0).ball G.m4.base (ε / 4)
    rw [← (G.m4.w9 0).toMetricSpace_ball]
    exact Metric.mem_ball_self hr
  have hball := (hN k hk).1 hp
  change _ ∈ (L.m4.w9 0).ball L.m4.base (4 * (ε / 4)) at hball
  rw [← (L.m4.w9 0).toMetricSpace_ball, Metric.mem_ball] at hball
  simpa only [show (4 : ℝ) * (ε / 4) = ε by ring] using hball
theorem yD1
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k t, t ∈ Ioo a b → t ∈ Ioo c d →
      (F (G.subsequence k)).w9 t = (H (L.subsequence k)).w9 t) :
    letI := (L.m4.w9 0).toMetricSpace
    letI := (G.m4.w9 0).toMetricSpace
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ e : Diffeomorph (𝓡 n) (𝓡 n) G.f9.carrier L.f9.carrier ∞,
        e G.m4.base = L.m4.base ∧
        (∀ t, t ∈ Ioo a b → t ∈ Ioo c d → ∀ x (v w : TangentSpace (𝓡 n) x),
          (L.m4.w9 t).inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
            (mfderiv (𝓡 n) (𝓡 n) e x w) = (G.m4.w9 t).inner x v w) ∧
        (∀ Q : Set G.f9.carrier, IsCompact Q →
          TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
            (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) e atTop Q) ∧
        (∀ Q : Set L.f9.carrier, IsCompact Q →
          TendstoUniformlyOn (fun k y ↦ ((G.embedding (σ k)).inverse
            (0, ((L.embedding (σ k)).toFun (0, y)).2)).2) e.symm atTop Q) := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  have hm0 := fun k ↦ d7 k 0 aBC aET
  obtain ⟨σ, hσ, e, _, hconv, hinv⟩ := yEt C F H G L aBC aET
    azO aHw hsource hm0
  refine ⟨σ, hσ, e, ?_, ?_, hconv, hinv⟩
  · exact yEu C F H G L aBC aET azO aHw hsource hσ e
      ((hconv {G.m4.base} isCompact_singleton).tendsto_at (mem_singleton _))
  · intro t hGt hLt x v w
    exact yEp C F H G L aBC aET azO aHw
      hsource hm0 hσ e e.contMDiff.continuous hconv t hGt hLt
      (fun k ↦ d7 k t hGt hLt) x v w
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.afq
open Poincare.Analysis RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M] {K : oz n M}
theorem p4w
    (S : afq K) (P : agf K)
    (k : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R) :
    ∫⁻ q in (((S.rescaling k).flow.metric (-τ)).ball (S.base k) R)ᶜ,
      ENNReal.ofReal (Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)))
        ∂m7 ((S.rescaling k).flow.metric (-τ)) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹ + 1) *
        (Real.exp (-(16 * (2 * (n : ℝ) + 604) ^ 2 * τ)⁻¹ / 2 * R ^ 2) *
          (axf n *
            edM n ((16 * (2 * (n : ℝ) + 604) ^ 2 * τ)⁻¹ / 2)))) := by
  let g := (S.rescaling k).flow.metric (-τ)
  let := g.toMetricSpace
  let d : M → ℝ := fun q => (g.edist (S.base k) q).toReal
  let a := (16 * (2 * (n : ℝ) + 604) ^ 2 * τ)⁻¹
  let A := Real.exp ((n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : Measurable d := (continuous_const.dist continuous_id).measurable
  have hd0 (q : M) : 0 ≤ d q := ENNReal.toReal_nonneg
  have hvol (m : ℕ) : m7 g {q | d q < (m : ℝ) + 1} ≤
      ENNReal.ofReal (axf n * ((m : ℝ) + 1) ^ n) := by
    have heq : {q | d q < (m : ℝ) + 1} = g.ball (S.base k) ((m : ℝ) + 1) := by
      ext q
      exact (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top (S.base k) q)).symm
    rw [heq]
    exact S.p4v P k hτ (S.base k) (by positivity)
  have hcomp : (g.ball (S.base k) R)ᶜ = {q | R ≤ d q} := by
    ext q
    change ¬ g.edist (S.base k) q < ENNReal.ofReal R ↔ R ≤ d q
    rw [ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top (S.base k) q), not_lt]
  have htail := p4x hd hd0 ha
    (cF1 n) hR hvol
  change (∫⁻ q in (g.ball (S.base k) R)ᶜ,
    ENNReal.ofReal (Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)))
      ∂m7 g) ≤ _
  rw [hcomp]
  calc
    (∫⁻ q in {q | R ≤ d q},
        ENNReal.ofReal (Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)))
          ∂m7 g) ≤
        ∫⁻ q in {q | R ≤ d q}, ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-a * (d q) ^ 2)) ∂m7 g := by
      apply lintegral_mono
      intro q
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      convert! S.yBI P k hτ q using 1
      dsimp [A, a, d, g]
      congr 2
      ring
    _ = ENNReal.ofReal A * (∫⁻ q in {q | R ≤ d q},
        ENNReal.ofReal (Real.exp (-a * (d q) ^ 2)) ∂m7 g) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal
        (Real.exp (-a / 2 * R ^ 2) * (axf n * edM n (a / 2))) := by
      gcongr
    _ = _ := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
theorem yBT {t : ℝ} (ht : t < 0)
    (x : G.limit.carrier.carrier) :
    ∀ᶠ k in atTop,
      ((G.limit.flow.metric t).edist G.limit.base x).toReal ≤
        2 * (((S.rescaling (G.subsequence k)).flow.metric t).edist
          (S.base (G.subsequence k)) (G.bUo k x)).toReal := by
  let g := G.limit.flow.metric t
  let d := (g.edist G.limit.base x).toReal
  let : PreconnectedSpace G.limit.carrier.carrier :=
    ⟨G.limit.carrier.connected.isPreconnected⟩
  by_cases hd : d = 0
  · exact Filter.Eventually.of_forall fun k => by
      change d ≤ _
      rw [hd]
      positivity
  have akF : 0 < d := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hd)
  have hc := g.aLd
    (G.limit.complete t ht) G.limit.base d
  obtain ⟨j, hj⟩ := G.aoZ hc
  have bci : x ∈ ⋃ j, G.exhaustion j := by rw [G.aR6]; trivial
  obtain ⟨j', hj'⟩ := mem_iUnion.mp bci
  filter_upwards [G.p4z ht
    (show 0 < d / 2 by positivity) (by norm_num : (1 : ℝ) < 2),
    bq5 ht, eventually_ge_atTop j,
    eventually_ge_atTop j'] with k hball hkt hjk hjk'
  let h := (S.rescaling (G.subsequence k)).flow.metric t
  change d ≤ 2 * (h.edist (S.base (G.subsequence k)) (G.bUo k x)).toReal
  by_contra hbad
  have iJ : G.bUo k x ∈ h.ball (S.base (G.subsequence k)) (d / 2) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      (h.edist_ne_top (S.base (G.subsequence k)) (G.bUo k x))).mpr
    linarith
  obtain ⟨y, hy, hxy⟩ := hball iJ
  have azk : y ∈ g.ball G.limit.base d := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hy
  have p4A : y ∈ G.exhaustion k :=
    G.auQ hjk (hj (subset_closure azk))
  have p4B : x ∈ G.exhaustion k := G.auQ hjk' hj'
  let e := (G.embedding k).baT (G.ae9 k) hkt
  have hyx : y = x := e.injOn p4A p4B (by
    change ((G.embedding k).toFun (t, y)).2 = ((G.embedding k).toFun (t, x)).2
    rw [← G.fpn k (mem_of_mem_nhds hkt) p4A,
      ← G.fpn k (mem_of_mem_nhds hkt) p4B]
    exact hxy)
  subst y
  have hlt : d < d := (ENNReal.lt_ofReal_iff_toReal_lt
    (g.edist_ne_top G.limit.base x)).mp azk
  exact (lt_irrefl d) hlt
theorem yBQ
    (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {τ : ℝ} (hτ : 0 < τ) (x : G.limit.carrier.carrier) :
    ((G.limit.flow.metric (-τ)).edist G.limit.base x).toReal ^ 2 /
        (4 * (16 * (2 * (n : ℝ) + 604) ^ 2 * τ)) -
          (n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹ - 1 ≤ l (x, τ) := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hlim.tendsto_at (show (x, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ x, hτ⟩))
  filter_upwards [G.yBT
    (neg_neg_of_pos hτ) x] with k hk
  have hsource := S.p4C P (G.subsequence k) hτ
    (G.bUo k x)
  let d := ((G.limit.flow.metric (-τ)).edist G.limit.base x).toReal
  let D := (((S.rescaling (G.subsequence k)).flow.metric (-τ)).edist
    (S.base (G.subsequence k)) (G.bUo k x)).toReal
  let A := 16 * (2 * (n : ℝ) + 604) ^ 2 * τ
  have hA : 0 < A := by dsimp [A]; positivity
  have hsq : d ^ 2 ≤ 4 * D ^ 2 := by
    have h := (sq_le_sq₀ (show 0 ≤ d from ENNReal.toReal_nonneg)
      (show 0 ≤ 2 * D by dsimp [D]; positivity)).mpr hk
    nlinarith
  have hdist : d ^ 2 / (4 * A) ≤ D ^ 2 / A := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * A) hA).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsq hA.le]
  change d ^ 2 / (4 * A) - _ - 1 ≤ _
  exact (sub_le_sub_right (sub_le_sub_right hdist _) 1).trans hsource
theorem yBS
    (P : agf K) {τ : ℝ} (hτ : 0 < τ)
    (p : G.limit.carrier.carrier) {r : ℝ} (hr : 0 < r) :
    m7 (G.limit.flow.metric (-τ))
        ((G.limit.flow.metric (-τ)).ball p r) ≤
      ENNReal.ofReal (RiemannianMetric.axf n * r ^ n) := by
  apply le_of_tendsto (G.p4D (neg_neg_of_pos hτ) p hr)
  exact Filter.Eventually.of_forall fun k =>
    S.p4v P (G.subsequence k) hτ
      ((G.embedding k).toFun (-τ, p)).2 hr
end PoincareMT.ahf
end
section
noncomputable section
open Set
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.cvx
private theorem lFK
    {M : Type*} [Qb M] {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K)
    (hγ : ContinuousOn γ (Icc 0 L)) (hstart : γ 0 ∈ U) (hout : γ L ∉ K) :
    ∃ t ∈ Ioc 0 L, γ t ∈ K ∧ γ t ∉ U ∧ MapsTo γ (Ico 0 t) U := by
  let S : Set ℝ := Icc 0 L ∩ γ ⁻¹' Uᶜ
  have aNE : IsClosed S :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl
  have hSne : S.Nonempty := ⟨L, ⟨⟨hL, le_rfl⟩, fun h => hout (hUK h)⟩⟩
  have bqa : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  let t := sInf S
  have htS : t ∈ S := aNE.csInf_mem hSne bqa
  have ht : t ∈ Ioc 0 L := ⟨lt_of_le_of_ne htS.1.1 (by
    intro heq
    exact htS.2 (heq ▸ hstart)), htS.1.2⟩
  have aeP : MapsTo γ (Ico 0 t) U := by
    intro s hs
    by_contra hnot
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hnot⟩
    exact (not_le_of_gt hs.2) (csInf_le bqa hsS)
  have htK : γ t ∈ K := by
    have hpre : IsClosed (Icc 0 L ∩ γ ⁻¹' K) :=
      hγ.preimage_isClosed_of_isClosed isClosed_Icc hK
    have hsub : Ico 0 t ⊆ Icc 0 L ∩ γ ⁻¹' K :=
      fun s hs => ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hUK (aeP hs)⟩
    have hmem : t ∈ Icc 0 L ∩ γ ⁻¹' K := by
      apply hpre.closure_subset_iff.mpr hsub
      rw [closure_Ico (ne_of_lt ht.1)]
      exact ⟨ht.1.le, le_rfl⟩
    exact hmem.2
  exact ⟨t, ht, htK, htS.2, aeP⟩
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
theorem iok
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε r : ℝ}
    (hε : 0 < ε) (aHu : ε < 1 / 2) (hr : 0 < r)
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g f z v w))
    {a : M → ℝ}
    (ha : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)))
    (hvalue : ∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, a (f z) = z.2)
    {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L) (hγ : g.og γ (Icc 0 L))
    (o7 : MapsTo γ (Icc 0 L) (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)))
    (oM : ∀ t ∈ Icc 0 L,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) :
    |a (γ L) - a (γ 0)| ≤ (2 / r) * L := by
  let F := a ∘ γ
  let v := fun t => mvfderiv (𝓡 3) a (γ t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 L) : Qo F (v t) t :=
    men (mel hf) ha hγ (fun t ht => o7 ht) ht
  have hbound (t : ℝ) (ht : t ∈ Ico 0 L) : ‖v t‖ ≤ 2 / r := by
    have ht' : t ∈ Icc 0 L := ⟨ht.1, ht.2.le⟩
    obtain ⟨z, hz, heq⟩ := o7 ht'
    let V : Qe (𝓡 3) (f z) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1
    obtain ⟨w, hw⟩ := ((hf ⟨z, hz⟩).mfderivToContinuousLinearEquiv
      (by simp)).surjective V
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z w = V at hw
    have hunit : g.cV (f z) V = 1 := by rw [heq]; exact oM t ht'
    have hpull : oP g f z w w = 1 := by
      have hnonneg : 0 ≤ g.inner (f z) V V := by
        by_cases hV : V = 0
        · simp [hV]
        · exact (g.pos (f z) V hV).le
      have hsq := congrArg (fun x : ℝ => x ^ 2) hunit
      dsimp only [RiemannianMetric.cV] at hsq
      rw [Real.sq_sqrt hnonneg, one_pow] at hsq
      simpa only [oP, hw] using hsq
    have hax : v t = w.2 := by
      have hh := p6K hf ha hvalue hz w
      rw [hw, heq] at hh
      exact hh
    have oq : w.2 ^ 2 ≤ ada 0 z w w := by
      dsimp only [ada]
      nlinarith [real_inner_self_nonneg (x := mfderiv (𝓡 2) (𝓡 3)
        (fun q : aZ => q.1) z.1 w.1)]
    have yI8 : |w.2| ≤ Real.sqrt (ada 0 z w w) :=
      (Real.sqrt_sq_eq_abs w.2).symm.trans_le (Real.sqrt_le_sqrt oq)
    rw [Real.norm_eq_abs, hax]
    apply (le_div_iff₀ hr).mpr
    have hh := p6S g f hε.le aHu hr lZ
      hz.2 w hpull
    nlinarith [mul_le_mul_of_nonneg_left yI8 hr.le]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound L ⟨hL, le_rfl⟩
  simpa only [F, Function.comp_apply, Real.norm_eq_abs, sub_zero] using hh
omit [Qd (𝓡 3) ∞ M] [Qf M] [Qh M] [T3Space M] in
theorem yI9
    {f : e8 → M} {ε : ℝ} (hε : 0 < ε)
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    {a : M → ℝ} (hvalue : ∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, a (f z) = z.2)
    {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    (hγ : ContinuousOn γ (Icc 0 L))
    (hstart : γ 0 ∈ f '' (univ ×ˢ Ioo (-ε⁻¹ / 2) (ε⁻¹ / 2)))
    (hout : γ L ∉ f '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2))) :
    ∃ t ∈ Ioc 0 L, MapsTo γ (Icc 0 t) (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) ∧
      |a (γ t)| = ε⁻¹ / 2 := by
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hsub : univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2) ⊆
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ : Set e8) := by
    rintro z ⟨_, hz⟩
    exact ⟨mem_univ _, by linarith [hz.1], by linarith [hz.2]⟩
  have meo : univ ×ˢ Ioo (-ε⁻¹ / 2) (ε⁻¹ / 2) ⊆
      (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2) : Set e8) := by
    rintro z ⟨_, hz⟩
    exact ⟨mem_univ _, hz.1.le, hz.2.le⟩
  have yJa : IsOpen (f '' (univ ×ˢ Ioo (-ε⁻¹ / 2) (ε⁻¹ / 2))) := by
    have hh := mel (s := ε⁻¹ / 2) (f := f) (fun z =>
      hf ⟨z.val, hsub (meo (by simpa only [neg_div] using z.property))⟩)
    simpa only [neg_div] using hh
  have yJb : Qn (f '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2))) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (hf.contMDiffOn.continuousOn.mono hsub)
  obtain ⟨t, ht, htK, htU, aeP⟩ := lFK
    hL yJa yJb.isClosed (image_mono meo) hγ hstart hout
  obtain ⟨z, hz, hzγ⟩ := htK
  refine ⟨t, ht, ?_, ?_⟩
  · intro s hs
    rcases hs.2.eq_or_lt with rfl | hst
    · exact ⟨z, hsub hz, hzγ⟩
    · exact image_mono (meo.trans hsub) (aeP ⟨hs.1, hst⟩)
  · have fq : z.2 = -ε⁻¹ / 2 ∨ z.2 = ε⁻¹ / 2 := by
      by_contra hn
      push Not at hn
      exact htU ⟨z, ⟨mem_univ _, lt_of_le_of_ne hz.2.1 hn.1.symm,
        lt_of_le_of_ne hz.2.2 hn.2⟩, hzγ⟩
    rw [← hzγ, hvalue z (hsub hz)]
    rcases fq with he | he
    · rw [he, abs_of_neg (by linarith)]
      ring
    · rw [he, abs_of_pos (by positivity)]
end PoincareMT.cvx
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wbZ
    (P : aXn.{u}) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qf M] [Qh M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M],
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
attribute [local instance] oz.cbE
  oz.dDq
theorem wb0
    (P : aXn.{u}) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qf M] [Qh M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M],
        ∀ K : oz 3 M,
          ∃ B : ℝ, 0 ≤ B ∧ B < D ∧ ∀ t : ℝ, t ≤ 0 → ∀ x : M,
            aje (K.flow.metric t) (K.flow.connection t) x ≤
              B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ) ∧
            |(K.flow.connection t).laplacian (K.flow.connection t).aF x +
                2 * (K.flow.connection t).z6 x| ≤
              B * (K.flow.connection t).aF x ^ 2 := by
  obtain ⟨D, hD, hbound⟩ := wbZ P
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
theorem wbW
    (P : aXn.{u}) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qf M] [Qh M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M],
        ∀ (K : oz 3 M) (t C : ℝ) (U : Set M),
          t ≤ 0 → D ≤ C →
          (∃ B : ℝ, B < C ∧ ∀ x ∈ U,
            aje (K.flow.metric t) (K.flow.connection t) x ≤
              B * (K.flow.connection t).aF x ^ (3 / 2 : ℝ)) ∧
          (∃ B : ℝ, B < C ∧ ∀ x ∈ U,
            |(K.flow.connection t).laplacian (K.flow.connection t).aF x +
                2 * (K.flow.connection t).z6 x| ≤
              B * (K.flow.connection t).aF x ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := wb0 P
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K t C U ht hDC
  obtain ⟨B, _, hBD, hB⟩ := hbound K
  exact ⟨⟨B, hBD.trans_le hDC, fun x _ => (hB t ht x).1⟩,
    ⟨B, hBD.trans_le hDC, fun x _ => (hB t ht x).2⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.cbG
noncomputable def bXt (P : cbG.{u}) (epsilon : ℝ) : ℝ :=
  4 + b1P epsilon +
    RiemannianMetric.axf 3 * b1P epsilon ^ (3 : ℕ) +
      P.boU.choose⁻¹
theorem fSv (P : cbG.{u})
    {epsilon : ℝ} (hε : 0 < epsilon) :
    3 < P.bXt epsilon ∧
      b1P epsilon < P.bXt epsilon ∧
      RiemannianMetric.axf 3 * b1P epsilon ^ (3 : ℕ) <
        P.bXt epsilon ∧
      P.boU.choose⁻¹ < P.bXt epsilon := by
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
theorem fSs (P : cbG.{u})
    {epsilon : ℝ} (hε : 0 < epsilon) : 0 < P.bXt epsilon :=
  (by norm_num : (0 : ℝ) < 3).trans (P.fSv hε).1
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qf M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
  {K : oz 3 M}
theorem eR9 (P : cbG.{u})
    (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    |(K.flow.connection t).laplacian (K.flow.connection t).aF x +
      2 * (K.flow.connection t).z6 x| ≤
        2 * (K.flow.connection t).aF x ^ 2 := by
  have hD := P.acO M (K.flow.metric t) (K.flow.connection t)
  have m5 : ∀ v : Qe (𝓡 3) x,
      0 ≤ (K.flow.connection t).e4 x v v := fun v =>
    ((K.flow.connection t).aH9 hD x
      (K.au2 t ht x) v).1
  have hnorm :=
    (K.flow.connection t).dDg hD x m5
  have bz3 : 0 ≤ (K.flow.connection t).z6 x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [C.pae ht x, zero_add,
    abs_of_nonneg (mul_nonneg (by norm_num) bz3)]
  linarith
theorem imG (P : cbG.{u})
    (C : ais K)
    {kappa : ℝ} (hnc : aBl K.flow kappa)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    ENNReal.ofReal (kappa *
      ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ)) ^ (3 : ℕ)) ≤
      m7 (K.flow.metric t) ((K.flow.metric t).ball x
        ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ))) := by
  apply hnc _ (C.cSq ht x) t ht x _ (C.cSq ht x) le_rfl
  intro s hs y _
  rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ y from
    Real.sqrt_nonneg _), C.lCD ht x]
  exact (P.bmQ M K s t hs.2 ht y).trans_eq
    (C.aMm ht y x)
theorem jJ0 (P : cbG.{u})
    {t : ℝ} (ht : t ≤ 0) (x : M) {r : ℝ} (hr : 0 < r)
    {U : Set M} (hU : U ⊆ (K.flow.metric t).ball x r) :
    m7 (K.flow.metric t) U ≤
      ENNReal.ofReal (RiemannianMetric.axf 3 * r ^ (3 : ℕ)) := by
  have m5 (y : M) (v : Qe (𝓡 3) y) :
      0 ≤ (K.flow.connection t).e4 y v v :=
    ((K.flow.connection t).aH9
      (P.acO M (K.flow.metric t) (K.flow.connection t)) y
      (K.au2 t ht y) v).1
  have j4 := (K.flow.metric t).gqz
    (K.flow.connection t) (by norm_num) (K.complete t ht) m5 x hr
  apply (MeasureTheory.measure_mono hU).trans
  rw [auP,
    ← ENNReal.ofReal_toReal ((K.flow.metric t).b44
      (K.complete t ht) x r)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hr 3)).mp j4)
theorem imH (P : cbG.{u})
    (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) {A : ℝ} (hA : 0 < A)
    {U : Set M} (hU : U ⊆ (K.flow.metric t).ball x
      (A * (K.flow.connection t).aF x ^ (-1 / 2 : ℝ))) :
    m7 (K.flow.metric t) U ≤
      ENNReal.ofReal (RiemannianMetric.axf 3 * A ^ (3 : ℕ)) *
        ENNReal.ofReal ((K.flow.connection t).aF x ^ (-3 / 2 : ℝ)) := by
  have hvol := P.jJ0 ht x
    (mul_pos hA (C.cSq ht x)) hU
  have heq : (A * (K.flow.connection t).aF x ^ (-1 / 2 : ℝ)) ^ (3 : ℕ) =
      A ^ (3 : ℕ) * (K.flow.connection t).aF x ^ (-3 / 2 : ℝ) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (C.cbB ht x).le]
    norm_num
  rw [heq, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg
    (RiemannianMetric.cF1 3) (pow_nonneg hA.le 3))] at hvol
  exact hvol
theorem lCH (P : cbG.{u})
    (C : ais K)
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
  apply (P.imH C ht (C.cover (q, 0))
    (dS8 hε) (C.paA ht hε q)).trans_lt
  have jg := Real.rpow_pos_of_pos (C.cbB ht (C.cover (q, 0)))
    (-3 / 2 : ℝ)
  apply ENNReal.mul_lt_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr jg))
    ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_pos
    (RiemannianMetric.bzK 3)
    (pow_pos (dS8 hε) 3)).trans hD)).mpr hD
end PoincareMT.cbG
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
namespace a0P
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
def cbF (K : oz 3 M) (epsilon C : ℝ) (p : M) : Prop :=
  ∃ A : nJ (K.flow.metric 0),
    A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core ∧
      ∀ x ∈ A.carrier, x ∉ A.core →
        ∃ N : amh K 0 epsilon, N.center = x
theorem pcX
    (K : oz 3 M) (p : M) {kappa epsilon C : ℝ}
    (aaS : 0 < kappa) (hnc : aBl K.flow kappa)
    (aiA : (K.flow.connection 0).aF p = 1)
    (hcap : cbF (K.toSmallBased p aaS hnc aiA).flow
      epsilon C (K.toSmallBased p aaS hnc aiA).base) :
    cbF K epsilon C p := by
  obtain ⟨A, hepsilon, hconstant, hp, ad6⟩ := hcap
  refine ⟨K.flow.fS5 0 A, hepsilon, hconstant, hp, ?_⟩
  intro x hx aj8
  obtain ⟨N, hN⟩ := ad6 (equivShrink M x) hx aj8
  refine ⟨N.fS3 (K := K)
    (Poincare.Manifold.buK (𝓡 3) M) rfl, ?_⟩
  change (equivShrink M).symm N.center = x
  rw [hN, Equiv.symm_apply_apply]
theorem pcY
    {K : oz 3 M} {p q : M} {epsilon C : ℝ}
    (A : aFS K p 0)
    (hcap : cbF A.target epsilon C q) :
    cbF K epsilon C q := by
  obtain ⟨B, hepsilon, hconstant, hq, ad6⟩ := hcap
  refine ⟨A.bTB B, by simpa using hepsilon,
    by simpa using hconstant, by simpa using hq, ?_⟩
  intro x hx aj8
  obtain ⟨N, hN⟩ := ad6 x (by simpa using hx) (by simpa using aj8)
  exact ⟨A.pdK le_rfl N, hN⟩
end a0P
open a0P
theorem wgb
    (P : aJL.{u})
    {kappa epsilon C : ℝ} (aaS : 0 < kappa)
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [Qf M] [Qh M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qi M]
    (K : oz 3 M) (p : M)
    (hnc : aBl K.flow kappa)
    (hcompact : Qn (univ : Set M))
    (hno : aRm K)
    (ach : ¬ ∃ N : amh K 0 epsilon, N.center = p)
    (hcap : ¬ cbF K epsilon C p) :
    ∃ B : awl kappa,
      Qn (univ : Set B.carrier.carrier) ∧
      aRm B.flow ∧
      au4 (B.flow.flow.metric 0) univ =
        Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ ∧
      (¬ ∃ N : amh B.flow 0 epsilon, N.center = B.base) ∧
      ¬ cbF B.flow epsilon C B.base := by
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
    obtain ⟨A, hA⟩ := N.target.inw p aaS htarget
      N.bk0 h
    let A' := N.gCB le_rfl A hA
    exact ach ⟨{ A' with }, rfl⟩
  · intro h
    have ht := pcX N.target p aaS htarget
      N.bk0 h
    obtain ⟨A, hε, hC, hp, ad6⟩ := pcY N ht
    apply hcap
    refine ⟨A, hε, hC, hp, ?_⟩
    intro x hx aj8
    obtain ⟨Q, hQ⟩ := ad6 x hx aj8
    exact ⟨{ Q with }, hQ⟩
theorem wgc
    (P : aJL.{u})
    {kappa epsilon C : ℝ} (aaS : 0 < kappa)
    (hbad : ¬ ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qf M] [Qh M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qi M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa → Qn (univ : Set M) →
        aRm K →
        D < Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ →
        (∃ N : amh K 0 epsilon, N.center = p) ∨
        cbF K epsilon C p) :
    ∃ S : ami kappa,
      (∀ k, Qn (univ : Set (S.term k).carrier.carrier)) ∧
      (∀ k, aRm (S.term k).flow) ∧
      Tendsto (fun k => au4 ((S.term k).flow.flow.metric 0) univ) atTop atTop ∧
      (∀ k, ¬ ∃ N : amh (S.term k).flow 0 epsilon,
        N.center = (S.term k).base) ∧
      (∀ k, ¬ cbF (S.term k).flow epsilon C (S.term k).base) := by
  classical
  have cQ (D : ℝ) (hD : 0 < D) : ∃ B : awl kappa,
      Qn (univ : Set B.carrier.carrier) ∧
      aRm B.flow ∧
      D < au4 (B.flow.flow.metric 0) univ ∧
      (¬ ∃ N : amh B.flow 0 epsilon, N.center = B.base) ∧
      ¬ cbF B.flow epsilon C B.base := by
    by_contra h
    apply hbad
    refine ⟨D, hD, ?_⟩
    intro M _ _ _ _ _ _ _ _ _ K p hnc hcompact hno hdiam
    by_contra hnone
    rw [not_or] at hnone
    obtain ⟨B, hB, inG, jg, ach, hcap⟩ :=
      wgb P aaS K p hnc
        hcompact hno hnone.1 hnone.2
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
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M] {K : oz 3 M}
theorem pc9 (C : ais K)
    {t epsilon : ℝ} (q : aZ) :
    C.aEA (t := t) (epsilon := epsilon / 2) q =
      2 * C.aEA (t := t) (epsilon := epsilon) q := by
  dsimp [aEA]
  rw [inv_div]
  ring
theorem lEl
    (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (q : aZ) :
    2 * (4 * C.aEA (t := t) (epsilon := epsilon) q) +
      Real.sqrt 2 * (Real.pi + 1) /
        Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))) <
      b1P (epsilon / 2) *
        (K.flow.connection t).aF (C.cover (q, 0)) ^ (-1 / 2 : ℝ) := by
  have yT := Real.sqrt_pos.mpr (C.cbB ht (C.cover (q, 0)))
  rw [C.lCI ht, ← div_eq_mul_inv]
  calc
    _ = (8 * epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1)) /
        Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))) := by
      dsimp [aEA]
      ring
    _ < _ := div_lt_div_of_pos_right (by
      unfold b1P
      simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
      nlinarith [inv_pos.mpr hε]) yT
theorem pcZ
    (C : ais K)
    {t epsilon D : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (q : aZ)
    (hD : b1P (epsilon / 2) < D) :
    aog (K.flow.metric t)
      (interior (C.au5 (4 * C.aEA (t := t) (epsilon := epsilon) q))) <
      ENNReal.ofReal (D * aem (K.flow.metric t) (K.flow.connection t)
        (interior (C.au5 (4 * C.aEA (t := t) (epsilon := epsilon) q))) ^
          (-1 / 2 : ℝ)) := by
  rw [C.fSu ht
    (C.eu5 (mul_pos (by norm_num) (C.b6t ht hε q)))
    (C.cover (q, 0))]
  apply (C.pak ht q _).trans_lt
  have hR := C.cSq ht (C.cover (q, 0))
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos
    ((dS8 (half_pos hε)).trans hD) hR)).mpr
  exact (C.lEl ht hε q).trans
    (mul_lt_mul_of_pos_right hD hR)
theorem lEj (C : ais K)
    (P : aJL.{u})
    {t epsilon D : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (q : aZ)
    (hD : RiemannianMetric.axf 3 *
      b1P (epsilon / 2) ^ (3 : ℕ) < D) :
    m7 (K.flow.metric t)
      (interior (C.au5 (4 * C.aEA (t := t) (epsilon := epsilon) q))) <
      ENNReal.ofReal D * ENNReal.ofReal
        (aem (K.flow.metric t) (K.flow.connection t)
          (interior (C.au5 (4 * C.aEA (t := t) (epsilon := epsilon) q))) ^
            (-3 / 2 : ℝ)) := by
  rw [C.fSu ht
    (C.eu5 (mul_pos (by norm_num) (C.b6t ht hε q)))
    (C.cover (q, 0))]
  have hball := C.lCE ht q
    (mul_pos (by norm_num) (C.b6t ht hε q))
    (C.lEl ht hε q)
  apply (C.imH P ht (C.cover (q, 0))
    (dS8 (half_pos hε)) hball).trans_lt
  have jg := Real.rpow_pos_of_pos (C.cbB ht (C.cover (q, 0)))
    (-3 / 2 : ℝ)
  apply ENNReal.mul_lt_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr jg))
    ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_pos
    (RiemannianMetric.bzK 3)
    (pow_pos (dS8 (half_pos hε)) 3)).trans hD)).mpr hD
theorem pc0
    (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (q : aZ) {y : M}
    (hy : y ∈ interior (C.au5
      (2 * C.aEA (t := t) (epsilon := epsilon) q))) :
    closure ((K.flow.metric t).ball y
      ((K.flow.connection t).aF y ^ (-1 / 2 : ℝ))) ⊆
      interior (C.au5 (4 * C.aEA (t := t) (epsilon := epsilon) q)) := by
  apply C.pal ht (C.cSq ht y).le
    (interior_subset hy)
  rw [C.aMm ht y (C.cover (q, 0)), C.pax ht q]
  have hR := C.cSq ht (C.cover (q, 0))
  have hinv : 1 < epsilon⁻¹ := (one_lt_inv₀ hε).mpr (by linarith)
  nlinarith
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
theorem pb0
    (P : a6Q.{u})
    {kappa r : ℝ} (aaS : 0 < kappa) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qf M] [Qh M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa →
        (K.flow.connection 0).aF p = 1 →
        ∀ x ∈ (K.flow.metric 0).ball p r,
          (K.flow.connection 0).aF x ≤ C := by
  obtain ⟨C, hC, hbound⟩ := cBs.lDB
    P.todS5 aaS r hr
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hnc aiA x hx
  have hb := hbound
    (cBs.eu9 K p kappa aaS hnc aiA)
    (equivShrink M x)
    ((cBs.lDC K p kappa aaS hnc aiA
      0 r x).mpr hx)
  change (K.flow.shrink.connection 0).aF (equivShrink M x) ≤ C at hb
  simpa only [K.flow.dw6, Equiv.symm_apply_apply] using hb
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
section Carrier
variable {M : Type u} {N : Type v}
  [Qb M] [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [T3Space M] [Qf M] [Qh M]
  [Qb N] [Qc (Qa ℝ (Fin 3)) N]
  [Qd (𝓡 3) ∞ N] [T3Space N] [Qf N] [Qh N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
def d9.mapIsometry (A : d9 g)
    (e : Qp (𝓡 3) (𝓡 3) M N ∞) (he : ame g h e 1)
    (D : aO h) : d9 h :=
  A.boV (ame.symm_one e he)
    (Homothety.b4U h g e.symm 1 zero_lt_one
      (ame.symm_one e he)) D
@[simp] theorem d9.ae5i (A : d9 g)
    (e : Qp (𝓡 3) (𝓡 3) M N ∞) (he : ame g h e 1)
    (D : aO h) : (A.mapIsometry e he D).epsilon = A.epsilon := rfl
@[simp] theorem d9.ae5j (A : d9 g)
    (e : Qp (𝓡 3) (𝓡 3) M N ∞) (he : ame g h e 1)
    (D : aO h) : (A.mapIsometry e he D).scale = A.scale := rfl
@[simp] theorem d9.v9u (A : d9 g)
    (e : Qp (𝓡 3) (𝓡 3) M N ∞) (he : ame g h e 1)
    (D : aO h) : (A.mapIsometry e he D).center = e A.center := rfl
end Carrier
namespace aFS
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz 3 M} {q : M}
theorem v9v (A : aFS K q 0) :
    A.target.flow.metric 0 = ac3 (K.flow.metric 0) A.scale A.iO := by
  have hi : (A.target.flow.metric 0).inner =
      (ac3 (K.flow.metric 0) A.scale A.iO).inner := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simpa only [zero_div, zero_add, a0l] using A.ahN 0 x v w
  generalize A.target.flow.metric 0 = g at hi ⊢
  generalize ac3 (K.flow.metric 0) A.scale A.iO = h at hi ⊢
  cases g
  cases h
  cases hi
  rfl
theorem v9w (A : aFS K q 0)
    (N : d9 (K.flow.metric 0)) :
    ∃ N' : d9 (A.target.flow.metric 0),
      N'.epsilon = N.epsilon ∧ N'.scale = Real.sqrt A.scale * N.scale ∧
        N'.center = N.center := by
  obtain ⟨N', oQ, jg, hcenter, _, _, _, _⟩ :=
    d9.gCW A.v9v.symm
      (N.rescale A.scale A.iO)
  exact ⟨N', oQ, jg, hcenter⟩
end aFS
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
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  (K : oz 3 M) (q : M) {kappa : ℝ}
  (aaS : 0 < kappa) (aUG : aBl K.flow kappa)
  (aiA : (K.flow.connection 0).aF q = 1)
def jKv (N : d9 (K.flow.metric 0)) :
    d9 ((K.toSmallBased q aaS aUG aiA).flow.flow.metric 0) :=
  N.mapIsometry (Poincare.Manifold.buK (𝓡 3) M)
    (K.flow.gCX 0) (K.flow.shrink.connection 0)
@[simp] theorem ae5k (N : d9 (K.flow.metric 0)) :
    (K.jKv q aaS aUG aiA N).epsilon = N.epsilon := rfl
@[simp] theorem ae5l (N : d9 (K.flow.metric 0)) :
    (K.jKv q aaS aUG aiA N).scale = N.scale := rfl
@[simp] theorem ae5m (N : d9 (K.flow.metric 0)) :
    (K.jKv q aaS aUG aiA N).center =
      equivShrink M N.center := rfl
end oz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qf M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
  {K : oz 3 M}
  (C : ais K)
  (P : aJL.{u})
  {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
  (q : aZ)
  (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
  (ha : ∀ (x : aZ) (v w : Qe (𝓡 2) x),
    (K.flow.connection t).aF (C.cover (q, 0)) *
      (C.sphere.metric t).inner (a x)
        (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
noncomputable def lCF {kappa D : ℝ} (aaS : 0 < kappa)
    (hnc : aBl K.flow kappa)
    (hD : 3 < D ∧ b1P epsilon < D ∧
      RiemannianMetric.axf 3 * b1P epsilon ^ (3 : ℕ) < D ∧
      kappa⁻¹ < D) : nJ (K.flow.metric t) := by
  let L := C.aEA (t := t) (epsilon := epsilon) q
  have hL : 0 < L := C.b6t ht hε q
  have h3L : 0 < 3 * L := mul_pos (by norm_num) hL
  have kF : epsilon < 1 / 2 := by linarith
  have aNG : 0 < D := by linarith [hD.1]
  let E := C.cmS ht hε kF q a ha (2 * L) (by change L ≤ 2 * L; linarith)
  let B := C.cmS ht hε kF q a ha L le_rfl
  have hE : E.adU.carrier = C.cover '' (univ ×ˢ Ioo L (3 * L)) := by
    dsimp only [E]
    rw [C.d99]
    congr 3 <;> dsimp [L, aEA] <;> ring
  have hB : B.adU.carrier = C.cover '' (univ ×ˢ Ioo 0 (2 * L)) := by
    dsimp only [B]
    rw [C.d99]
    congr 3 <;> dsimp [L, aEA] <;> ring
  have wD : E.adU.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) =
      C.cover '' (univ ×ˢ Ioo L (3 * L / 2)) := by
    dsimp only [E]
    rw [C.imO _ _ _ _ _ _ _ _ le_rfl (by
      have hi := inv_pos.mpr hε
      linarith)]
    congr 3 <;> dsimp [L, aEA] <;> ring
  have fq : frontier (C.au5 L) ⊆ interior (C.au5 (3 * L)) :=
    ((frontier_subset_iff_isClosed.mpr (C.do9 L).isClosed).trans
      (C.lCG hL))
  refine {
    epsilon := epsilon
    epsilon_pos := hε
    aBZ := cQ
    aan := D
    axN := aNG
    carrier := interior (C.au5 (3 * L))
    rO := isOpen_interior
    vQ := C.au5 L
    aCB := C.do9 L
    core := interior (C.au5 L)
    aA1 := C.eu5 hL
    ar6 := rfl
    puncture := C.puncture
    aqJ := .bcw
    aIN := ?_
    connection := K.flow.connection t
    j9 := E.adU
    afa := rfl
    aoh := ?_
    baK := E.bPO
    al8 := ?_
    aa4 := frontier (C.au5 L)
    tZ := B.adU
    aA0 := rfl
    aEz := ?_
    bq1 := B.bPO
    ar5 := ?_
    a87 := ?_
    aUy := ?_
    aoY := fq
    aFw := rfl
    bdR := fun x hx =>
      C.jJV hL isOpen_interior hx (fq hx)
    ahx := fun x _ => C.cbB ht x
    aPT := C.pam ht hε q hD.2.1
    aKj := ?_
    aUB := C.lCH P ht hε q hD.2.2.1
    ajj := fun y => (K.flow.connection t).aF y ^ (-1 / 2 : ℝ)
    aOC := fun y _ => C.cSq ht y
    a28 := fun y _ => C.jJY ht y
    aZP := fun _ hy => C.pan ht hε cQ q hy
    boL := fun y _ => C.jJZ ht y
    bkV := ?_
    aND := ?_
    aUC := ?_ }
  · simpa only [C.imD] using C.jJX h3L
  · rw [hE]
    exact C.pao hL
  · rw [hE]
    exact C.paq hL
  · rw [hB]
    exact C.pau hL
  · rw [C.fSt hL.le]
    exact (C.imP ht hε kF q a ha L le_rfl).symm
  · rw [hE]
    exact (C.pav hL).symm
  · rw [wD]
    exact C.paw hL
  · refine ⟨1, by linarith [hD.1], fun x _ y _ => ?_⟩
    rw [one_mul, C.aMm ht y x]
  · exact ⟨kappa, (inv_lt_comm₀ aNG aaS).mpr hD.2.2.2,
      fun y _ => C.imG P hnc ht y⟩
  · refine ⟨0, aNG, fun x _ => ?_⟩
    rw [C.jJ2 ht x, zero_mul]
  · exact ⟨2, by linarith [hD.1], fun x _ => C.eR9 P ht x⟩
noncomputable def c1W : nJ (K.flow.metric t) :=
  C.lCF P ht hε cQ q a ha P.boU.choose_spec.1
    (P.boU.choose_spec.2 K
      (K.dDh C.fjR))
    (fSv P hε)
@[simp] theorem ae4C :
    (C.c1W P ht hε cQ q a ha).epsilon = epsilon := rfl
@[simp] theorem ae4D :
    (C.c1W P ht hε cQ q a ha).aan = bXt P epsilon := rfl
@[simp] theorem lCz :
    (C.c1W P ht hε cQ q a ha).carrier =
      interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q)) := rfl
@[simp] theorem ae4E :
    (C.c1W P ht hε cQ q a ha).vQ =
      C.au5 (C.aEA (t := t) (epsilon := epsilon) q) := rfl
@[simp] theorem v6Y :
    (C.c1W P ht hε cQ q a ha).core =
      interior (C.au5 (C.aEA (t := t) (epsilon := epsilon) q)) := rfl
@[simp] theorem ae4F :
    (C.c1W P ht hε cQ q a ha).connection = K.flow.connection t := rfl
theorem v6Z :
    (C.c1W P ht hε cQ q a ha).j9 =
      (C.cmS ht hε (by linarith) q a ha
        (2 * C.aEA (t := t) (epsilon := epsilon) q)
        (by
          change C.aEA (t := t) (epsilon := epsilon) q ≤ _
          have hL := C.b6t ht hε q
          linarith)).adU := rfl
theorem lCA :
    (C.c1W P ht hε cQ q a ha).j9.carrier =
      C.cover '' (univ ×ˢ Ioo (C.aEA (t := t) (epsilon := epsilon) q)
        (3 * C.aEA (t := t) (epsilon := epsilon) q)) := by
  rw [C.v6Z, C.d99]
  congr 3 <;> dsimp [aEA] <;> ring
end PoincareMT.ais
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qf M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
  {K : oz 3 M}
def lCN (C : ais K)
    {g : RiemannianMetric 3 M} {epsilon r : ℝ} (hr : 0 ≤ r)
    (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (chain : aaz g epsilon)
    (hunion : (⋃ i : {i // i ∈ chain.shape.active}, (chain.b9 i.1).carrier) =
      (C.au5 r)ᶜ)
    (cOi : ∀ i ∈ chain.shape.active, ∃ h : ℝ, r < h ∧
      (chain.b9 i).lK = range (fun q => C.cover (q, h))) :
    auu g ∅ where
  epsilon := epsilon
  epsilon_pos := hε
  aBZ := cQ
  carrier := (C.au5 r)ᶜ
  rO := (C.do9 r).isClosed.isOpen_compl
  aCA := empty_subset _
  chain := chain
  aCZ_chain_union := hunion.symm
  cylinder := C.fSx hr
  bTb := by
    intro i hi
    obtain ⟨h, hh, hS⟩ := cOi i hi
    rw [hS]
    exact C.v7e hr hh
theorem v7f (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    interior (C.au5 (3 * L)) ∩ (C.au5 L)ᶜ =
      C.cover '' (univ ×ˢ Ioo L (3 * L)) := by
  ext x
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [mem_inter_iff, mem_compl_iff, C.c1X,
    C.dco, C.dS9 hL.le, not_le]
  exact and_comm
theorem v7g (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    interior (C.au5 (3 * L)) ∪ (C.au5 L)ᶜ = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ C.au5 L
  · exact Or.inl (C.lCG hL hx)
  · exact Or.inr hx
theorem v7h (C : ais K)
    {L : ℝ} (hL : 0 < L) :
    ∃ a ∈ Ioo (0 : ℝ) 1, (C.fSx hL.le).tail false a ⊆
      interior (C.au5 (3 * L)) := by
  let a : ℝ := L / (1 + L)
  have hden : 0 < 1 + L := by linarith
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hL hden, (div_lt_one hden).mpr (by linarith)⟩
  have hratio : a / (1 - a) = L := by
    dsimp only [a]
    field_simp
    ring
  refine ⟨a, ha, ?_⟩
  rw [C.v7i hL.le ha, hratio]
  intro x hx
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.c1X]
  have hp := ((C.dS9 hL.le p).mp hx).2
  linarith
section imQ
variable (C : ais K)
  {g : RiemannianMetric 3 M} {epsilon L : ℝ} (hL : 0 < L)
  (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
  (chain : aaz g epsilon)
  (hunion : (⋃ i : {i // i ∈ chain.shape.active}, (chain.b9 i.1).carrier) =
    (C.au5 L)ᶜ)
  (cOi : ∀ i ∈ chain.shape.active, ∃ h : ℝ, L < h ∧
    (chain.b9 i).lK = range (fun q => C.cover (q, h)))
  (cap : nJ g)
  (hcap : cap.carrier = interior (C.au5 (3 * L)))
  (j6 : cap.j9.carrier = C.cover '' (univ ×ˢ Ioo L (3 * L)))
def v7j :
    baL cap
      (C.lCN hL.le hε cQ chain hunion cOi) false where
  b1q := by
    change ae2 (cap.carrier ∩ (C.au5 L)ᶜ)
    rw [hcap, C.v7f hL, ← j6]
    exact cap.j9.fSy
  iG_tail := by
    change ∃ a ∈ Ioo (0 : ℝ) 1, (C.fSx hL.le).tail false a ⊆ cap.carrier
    rw [hcap]
    exact C.v7h hL
  cl8 := by
    have hinv : 0 < cap.epsilon⁻¹ := inv_pos.mpr cap.epsilon_pos
    refine ⟨cap.epsilon⁻¹ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro x hx
    have v7k : x ∈ C.cover '' (univ ×ˢ Ioo L (3 * L)) := j6 ▸ hx.1
    obtain ⟨p, rfl⟩ := C.a5J x
    change C.cover p ∉ C.au5 L
    rw [C.dco]
    exact not_le.mpr ((C.dS9 hL.le p).mp v7k).1
def v7l : aKh g where
  carrier := univ
  cap := cap
  iG := C.lCN hL.le hε cQ chain hunion cOi
  dbn := subset_univ _
  iG_subset := subset_univ _
  aCZ_union := by
    change univ = cap.carrier ∪ (C.au5 L)ᶜ
    rw [hcap, C.v7g hL]
  connected := isConnected_univ
  aJb_side := false
  aJb := C.v7j hL hε cQ chain hunion cOi cap hcap j6
end imQ
section v7m
variable (C : ais K)
  {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
  (q : aZ)
  (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
  (ha : ∀ (x : aZ) (v w : Qe (𝓡 2) x),
    (K.flow.connection t).aF (C.cover (q, 0)) *
      (C.sphere.metric t).inner (a x)
        (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
private theorem paF :
    ∀ i ∈ (C.gCJ ht hε (by linarith) q a ha).shape.active,
      ∃ h : ℝ, C.aEA (t := t) (epsilon := epsilon) q < h ∧
        ((C.gCJ ht hε (by linarith) q a ha).b9 i).lK =
          range (fun z => C.cover (z, h)) := by
  intro i hi
  change 0 ≤ i at hi
  refine ⟨((i : ℝ) + 2) * C.aEA (t := t) (epsilon := epsilon) q, ?_, ?_⟩
  · have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
    have hL := C.b6t ht hε q
    nlinarith
  · change (C.a5K ht hε (by linarith) q a ha i).adU.lK = _
    rw [C.v7n ht hε (by linarith) q a ha i hi]
    ext x
    constructor
    · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, he⟩
      have hs' : s = ((i : ℝ) + 2) * C.aEA (t := t) (epsilon := epsilon) q := hs
      subst s
      exact ⟨z, he⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, _), ⟨mem_univ _, rfl⟩, rfl⟩
def lCO : auu (K.flow.metric t) ∅ :=
  C.lCN (C.b6t ht hε q).le hε cQ
    (C.gCJ ht hε (by linarith) q a ha)
    (C.paE ht hε (by linarith) q a ha)
    (C.paF ht hε cQ q a ha)
@[simp] theorem ae4H :
    (C.lCO ht hε cQ q a ha).epsilon = epsilon := rfl
@[simp] theorem ae4I :
    (C.lCO ht hε cQ q a ha).carrier =
      (C.au5 (C.aEA (t := t) (epsilon := epsilon) q))ᶜ := rfl
variable (cap : nJ (K.flow.metric t))
  (o7 : cap.carrier =
    interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q)))
  (j6 : cap.j9.carrier = C.cover '' (univ ×ˢ Ioo
    (C.aEA (t := t) (epsilon := epsilon) q)
    (3 * C.aEA (t := t) (epsilon := epsilon) q)))
def fSr : aKh (K.flow.metric t) :=
  C.v7l (C.b6t ht hε q) hε cQ
    (C.gCJ ht hε (by linarith) q a ha)
    (C.paE ht hε (by linarith) q a ha)
    (C.paF ht hε cQ q a ha) cap o7 j6
@[simp] theorem ae4J :
    (C.fSr ht hε cQ q a ha cap o7 j6).cap = cap := rfl
@[simp] theorem ae4K :
    (C.fSr ht hε cQ q a ha cap o7 j6).iG =
      C.lCO ht hε cQ q a ha := rfl
@[simp] theorem ae4L :
    (C.fSr ht hε cQ q a ha cap o7 j6).carrier = univ := rfl
@[simp] theorem ae4M :
    (C.fSr ht hε cQ q a ha cap o7 j6).iG.epsilon = epsilon := rfl
@[simp] theorem ae4N :
    (C.fSr ht hε cQ q a ha cap o7 j6).iG.carrier =
      (C.au5 (C.aEA (t := t) (epsilon := epsilon) q))ᶜ := rfl
end v7m
end PoincareMT.ais
end
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.axa
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
theorem mdM
    {n : ℕ} {T' T S' S : ℝ} (H : axa n T' T)
    (hS : S' < 0 ∧ 0 < S)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 < b) :
    ∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧ ∀ᶠ k in atTop,
      ∀ cover : axo (H.sequence.flow k).w9
          (H.sequence.flow k).base S' S A R ρ a b N,
        ∃ wide : axo (H.sequence.flow k).w9
            (H.sequence.flow k).base T' T A R ρ a' b' N,
          wide.chart = cover.chart := by
  have hR : 0 < R := by linarith
  obtain ⟨K, hK, kq⟩ := H.j4k
    (A + R) (add_pos hA hR)
  let a' := Real.exp (-(2 * ((n : ℝ) ^ 3 * K)) * (T - T')) * a
  let b' := Real.exp ((2 * ((n : ℝ) ^ 3 * K)) * (T - T')) * b
  refine ⟨a', b', mul_pos (Real.exp_pos _) ha, mul_pos (Real.exp_pos _) hb, ?_⟩
  filter_upwards [kq] with k hk
  intro cover
  exact ⟨cover.qka hS H.aTF (Subset.refl _)
    hA.le hR.le hρR ha.le hb.le hK hk, rfl⟩
theorem gDH
    {n : ℕ} {T' T S' S : ℝ} (H : axa n T' T)
    (hS : S' < 0 ∧ 0 < S)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 < b) :
    ∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧ ∀ᶠ k in atTop,
      ∀ cover : axo (H.sequence.flow k).w9
          (H.sequence.flow k).base S' S A R ρ a b N,
        ∀ i, ∀ t ∈ Ioo T' T, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v,
          a' * ‖v‖ ^ 2 ≤ ((H.sequence.flow k).w9 t).c7
              (cover.chart i) x v v ∧
          ((H.sequence.flow k).w9 t).c7 (cover.chart i) x v v ≤
            b' * ‖v‖ ^ 2 := by
  obtain ⟨a', b', ha', hb', hext⟩ :=
    H.mdM hS (N := N) hA hρ hρR ha hb
  refine ⟨a', b', ha', hb', ?_⟩
  filter_upwards [hext] with k hk
  intro cover
  obtain ⟨wide, lC⟩ := hk cover
  simpa only [lC] using wide.coefficients
theorem lHt
    {n : ℕ} {T' T S' S : ℝ} (H : axa n T' T)
    (axL : bvE.{0}) (hS : S' < 0 ∧ 0 < S)
    {I : Set ℝ} (bF6 : Qn I) (hI : I ⊆ Ioo T' T)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ cover : axo (H.sequence.flow k).w9
          (H.sequence.flow k).base S' S A R ρ a b N,
        ∀ i, ∀ t ∈ I, ∀ x ∈ Metric.closedBall 0 ρ,
          ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
            ((H.sequence.flow k).w9 z.1).c7
              (cover.chart i) z.2) (t, x)‖ ≤ B := by
  obtain ⟨a', b', ha', hb', hext⟩ :=
    H.mdM hS (N := N) hA hρ hρR ha hb
  obtain ⟨B, hB, qO⟩ :=
    H.qkb
      axL bF6 hI (N := N) hA hρ hρR ha' hb'.le m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hext, qO] with k mdN mdO
  intro cover
  obtain ⟨wide, lC⟩ := mdN cover
  simpa only [lC] using mdO wide
theorem gDI
    {n : ℕ} {T' T S' S : ℝ} (H : axa n T' T)
    {A R ρ a b : ℝ} {N : ℕ} (k : ℕ)
    (cover : axo (H.sequence.flow k).w9
      (H.sequence.flow k).base S' S A R ρ a b N) (i : Fin (N + 1)) :
    Qq ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) =>
      ((H.sequence.flow k).w9 z.1).c7 (cover.chart i) z.2)
      (Ioo T' T ×ˢ Metric.ball 0 R) := by
  apply (H.sequence.flow k).flow.cux
    isOpen_Ioo Metric.isOpen_ball
  simpa only [cover.source i] using (cover.chart i).contMDiffOn
end PoincareMT.axa
end
section
noncomputable section
open Set Filter Metric Poincare.Gluing
open scoped Topology Manifold ContDiff
namespace PoincareMT.axo
variable {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {p : M} {T' T A R ρ a b : ℝ} {N : ℕ}
local instance : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
theorem fgA
    (C : axo g p T' T A R ρ a b N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1)) (t : ℝ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 1)
    (v w : Qa ℝ (Fin n)) :
    (g t).c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := 0) (C.a6I i)) x v w =
      (ρ / 2) ^ 2 * (g t).c7 (C.chart i) ((ρ / 2) • x) v w := by
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    (ρ / 2) • ContinuousLinearMap.id ℝ _
  let f := adN.aeT (fun _ : ℕ => ball 0 1)
    (fun _ => isOpen_ball) (i := 0) (C.a6I i)
  have heq : (C.chart i) ∘ L =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    change C.chart i ((ρ / 2) • y) = f (⟨y, hy⟩ : ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    exact (adN.a6H (fun _ : ℕ => ball 0 1)
      (fun _ => isOpen_ball) (i := 0) (C.a6I i) ⟨y, hy⟩).symm
  have ax7 : L x ∈ (C.chart i).source := by
    rw [C.source]
    exact (ball_subset_ball hρR) (b1f hρ ⟨x, hx⟩)
  have he := ((C.chart i).contMDiffOn.contMDiffAt
    ((C.chart i).open_source.mem_nhds ax7)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x he L.differentiableAt.mdifferentiableAt
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv, L.fderiv] at hd
  change (g t).inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x w) =
    (ρ / 2) ^ 2 * (g t).inner (C.chart i (L x))
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) (L x) v)
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) (L x) w)
  rw [hd]
  have hpoint := heq.self_of_nhds
  change C.chart i (L x) = f x at hpoint
  rw [← hpoint]
  simp only [ContinuousLinearMap.comp_apply, L, smul_apply, map_smul, smul_eq_mul]
  change (ρ / 2) * ((ρ / 2) * (g t).inner (C.chart i ((ρ / 2) • x))
    (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) v)
    (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) w)) =
    (ρ / 2) ^ 2 * (g t).inner (C.chart i ((ρ / 2) • x))
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) v)
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) w)
  ring
theorem jA6
    (C : axo g p T' T A R ρ a b N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1))
    {t : ℝ} (ht : t ∈ Ioo T' T) {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 1)
    (v : Qa ℝ (Fin n)) :
    (a * (ρ / 2) ^ 2) * ‖v‖ ^ 2 ≤
      (g t).c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := 0) (C.a6I i)) x v v := by
  rw [fgA C hρ hρR i t hx]
  have hx' : (ρ / 2) • x ∈ closedBall 0 (2 * ρ) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (b1f hρ ⟨x, hx⟩)
  have h := mul_le_mul_of_nonneg_left (C.coefficients i t ht _ hx' v).1 (sq_nonneg (ρ / 2))
  nlinarith only [h]
section Sequence
variable {S : auw n T' T}
local instance (k : ℕ) : Qb (S.carrier k).carrier :=
  (S.carrier k).topologicalSpace
local instance (k : ℕ) : Qc (Qa ℝ (Fin n)) (S.carrier k).carrier :=
  (S.carrier k).chartedSpace
local instance (k : ℕ) : Qd (𝓡 n) ∞ (S.carrier k).carrier :=
  (S.carrier k).isManifold
variable {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo ((S.flow k).flow.metric)
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j))
theorem zna
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (ha : ∀ j, 0 < a j)
    (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ t ∈ Ioo T' T,
      ∀ x ∈ ball (0 : Qa ℝ (Fin n)) 1, ∀ v,
        c * ‖v‖ ^ 2 ≤ ((S.flow k).flow.metric t).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (blw cover k i)) x v v := by
  let j := (Nat.unpair i).1
  refine ⟨a j * (ρ j / 2) ^ 2,
    mul_pos (ha j) (sq_pos_of_pos (half_pos (hρ j))), ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk t ht x hx v
  rw [j4l cover k i hk]
  exact jA6 (cover k j hk) (hρ j) (hρR j) _ ht hx v
end Sequence
end PoincareMT.axo
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Elliptic.aXR
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qk (Qa ℝ (Fin n)) M)
  (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem pgY {z : l9 n}
    (hx : z.1 ∈ e.source) (i j : Fin n) :
    principal F e i j z =
      aO.Dirichlet.cfd
        (F.metric (-z.2)) e z.1 i j := by
  change principal F e i j z =
    (density F e z * principal F e i j z) / density F e z
  exact (eq_div_iff (dpl F e he hei hx).ne').2 (mul_comm _ _)
theorem pgZ {z : l9 n} (hz : z ∈ domain J e)
    (i : Fin n) :
    drift F e i z =
      aO.Dirichlet.dyG
        (F.metric (-z.2)) e i z.1 := by
  change (density F e z)⁻¹ *
      ∑ j, Canonical.wW j (bMp F e j i) z =
    (∑ j, aeK j (fun y => bMp F e j i (y, z.2)) z.1) /
      density F e z
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact (evq
    (((evr F e he hei j i).contDiffAt
      ((cyL e).mem_nhds hz)).differentiableAt (by simp)) j).symm
theorem pg7 {φ : l9 n → ℝ}
    (hφ : Qs ℝ ∞ φ) {z : l9 n} (hz : z ∈ domain J e) :
    (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1) =
      (∑ i, ∑ j, principal F e i j z *
        Canonical.wW i (Canonical.wW j φ) z) +
      ∑ i, drift F e i z * Canonical.wW i φ z := by
  have hs : Qs ℝ ∞ (fun x => φ (x, z.2)) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hu : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => φ (e.symm y, z.2)) e.target := by
    intro y hy
    have hs' : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun x => φ (x, z.2)) (e.symm y) :=
      contMDiffAt_iff_contDiffAt.mpr hs.contDiffAt
    exact (hs'.comp y (hei.contMDiffAt
      (e.open_target.mem_nhds hy))).contMDiffWithinAt
  have hL := aO.Dirichlet.kSK
    (F.connection (-z.2)) e he hei e.open_target hu hz.1 (e.map_source hz.1)
  have heq : ((fun y => φ (e.symm y, z.2)) ∘ e) =ᶠ[𝓝 z.1]
      (fun x => φ (x, z.2)) := by
    filter_upwards [e.open_source.mem_nhds hz.1] with x hx
    simp only [Function.comp_apply, e.left_inv hx]
  rw [← hL, g8T _ _ heq]
  unfold a3V
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← pgY F e he hei hz.1 i j,
      wlW hφ]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pgZ F e he hei hz i,
      evq (hφ.differentiable (by simp) z)]
end PoincareMT.bY.aAD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
set_option linter.style.haveILetI false in
theorem uZ7
    (P02 : bLV.{u})
    (bWT : eOq.{u})
    (F : kW.{u}) (L : bIG F)
    (P : dBn F L) :
    Nonempty (bWU (Classical.choose bWT)
      P.aNP.dBm (F.metric 0)) := by
  let C := P.aNP.dBm
  letI : SimplyConnectedSpace C.carrier.carrier :=
    P.jzE 0 F.zero_mem C
  letI : CompactSpace C.carrier.carrier := ⟨C.compact⟩
  obtain ⟨topology⟩ := P02 (M := C.carrier.carrier)
  obtain ⟨metric, bEK⟩ := ljS C (F.metric 0)
  exact uZ8 (Classical.choose bWT)
    (Classical.choice (oL4 bWT))
    C (F.metric 0) metric bEK topology
theorem uZN
    (P02 : bLV.{u})
    (bWT : eOq.{u})
    {g₀ : k5} (D : ayb.{u} g₀)
    (L : bIG D.flow)
    (P : dBn D.flow L)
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
      aUv D P.witness
        (P.aNP.cAs T hT x) K C) :
    Nonempty (dBl D P.witness P.aNP) := by
  obtain ⟨initial⟩ := uZ7 P02 bWT D.flow L P
  exact uZ9 P.aNP bWT initial ag7 aoN ari aPI bAs
    c0F G40 C hC mK hscalar inputs
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem uZ6
    : u0k.{u} := by
  intro M _ _ _ _ _ _ _ _ _ N G input bhg d7F fMW
  have hT := uZY input
  have hempty := uZS input.continuation bhg d7F fMW
    (esv input.continuation) hT
    (oL3 input.continuation)
    (uZ3 input.continuation bhg)
  rw [input.gwT] at hT hempty
  obtain ⟨E, _hET, _hfirst⟩ := u0a G.certificate
    (esv input.continuation) hT hempty
  exact ⟨E⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (bGz hP9 eLQ)
end PoincareMT.xT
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
set_option backward.isDefEq.respectTransparency false in
theorem bWa (p : M) (γ : ℝ → M) (s : ℝ)
    (hq : γ s ∈ (chartAt E p).source)
    (hγ : Qr (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    Qo (fun t ↦ (chartAt E p) (γ t))
      (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ s) (jV γ s)) s := by
  have he := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hq
  convert! (he.hasMFDerivAt.comp s hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt using 1
set_option backward.isDefEq.respectTransparency false in
theorem dy6 (p : M) (v : ℝ → E) (U : Set ℝ)
    (hv : Qq ℝ ∞ v U) :
    Qg ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' E z.2 (aaf p (v z.1) z.2))
      (U ×ˢ (chartAt E p).source) := by
  have hp : Qg ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ ((chartAt E p) z.2, v z.1))
      (U ×ˢ (chartAt E p).source) :=
    (contMDiffOn_chart.comp contMDiff_snd.contMDiffOn (fun z hz ↦ hz.2)).prodMk
      (hv.contMDiffOn.comp contMDiff_fst.contMDiffOn (fun z hz ↦ hz.1))
  have htv : Qg ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (⟨(chartAt E p) z.2, v z.1⟩ : TangentBundle (𝓡 n) E))
      (U ×ˢ (chartAt E p).source) := by
    have oq : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun q : E × E ↦ (⟨q.1, q.2⟩ : TangentBundle (𝓡 n) E)) := by
      convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 n) (n := ∞)) using 1
      rw [chartedSpaceSelf_prod]
      rfl
    exact oq.comp_contMDiffOn hp
  have hc : Qg (𝓡 n) (𝓡 n) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm
  have ht := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt E p).open_target.uniqueMDiffOn
  have h := ht.comp htv (fun z hz ↦ (chartAt E p).map_source hz.2)
  apply h.congr
  intro z hz
  change Bundle.TotalSpace.mk' E z.2 (aaf p (v z.1) z.2) =
    Bundle.TotalSpace.mk' E ((chartAt E p).symm ((chartAt E p) z.2))
      (mfderivWithin (𝓡 n) (𝓡 n) (chartAt E p).symm (chartAt E p).target
        ((chartAt E p) z.2) (v z.1))
  rw [mfderivWithin_of_isOpen (chartAt E p).open_target ((chartAt E p).map_source hz.2)]
  have heq := aUn p (v z.1) ((chartAt E p) z.2)
    ((chartAt E p).map_source hz.2)
  rw [(chartAt E p).left_inv hz.2] at heq ⊢
  exact congrArg (Bundle.TotalSpace.mk' E z.2) heq
set_option backward.isDefEq.respectTransparency false in
theorem ep9 (p : M) (a : ℝ → E) (I : Set ℝ)
    (s : ℝ) (v : E) (hI : UniqueDiffWithinAt ℝ I s) (ha : Qo a v s)
    (hy : a s ∈ (chartAt E p).target) :
    acy (n := n) (fun r ↦ (chartAt E p).symm (a r)) I s =
      mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm (a s) v := by
  have hc := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm hy
  have haM := ha.differentiableAt.mdifferentiableAt
  have ars := mfderivWithin_eq_mfderiv hI.uniqueMDiffWithinAt (hc.comp s haM)
  have hcomp := mfderiv_comp s hc haM
  have h := congrArg (fun L : ℝ →L[ℝ] Qe (𝓡 n) ((chartAt E p).symm (a s)) ↦ L 1)
    (ars.trans hcomp)
  have hA : fderiv ℝ a s 1 = v := by
    exact (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) ha.hasFDerivAt.fderiv).trans
      (ContinuousLinearMap.toSpanSingleton_apply_one ℝ v)
  have hAm : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) a s 1 = v := by
    exact (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1)
      (mfderiv_eq_fderiv (f := a) (x := s))).trans hA
  exact h.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm (a s)) hAm)
noncomputable def iFz (p : M) (a v : ℝ → E)
    (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U) (hI : UniqueDiffOn ℝ I)
    (hv : Qq ℝ ∞ v U) (ha : ∀ s ∈ I, Qo a (v s) s)
    (hy : ∀ s ∈ I, a s ∈ (chartAt E p).target) :
    agB (n := n) I (fun r ↦ (chartAt E p).symm (a r))
      (acy (n := n) (fun r ↦ (chartAt E p).symm (a r)) I) where
  extension := fun s ↦ aaf p (v s)
  domain := U ×ˢ (chartAt E p).source
  acq := hU.prod (chartAt E p).open_source
  arY := fun s hs ↦ ⟨hIU hs, (chartAt E p).map_target (hy s hs)⟩
  smooth := dy6 p v U hv
  agrees := by
    intro s hs
    rw [ep9 p a I s (v s) (hI s hs) (ha s hs) (hy s hs)]
    exact aUn p (v s) (a s) (hy s hs)
set_option backward.isDefEq.respectTransparency false in
theorem qfB {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (p : M) (a v : ℝ → E)
    (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U) (hI : UniqueDiffOn ℝ I)
    (hv : Qq ℝ ∞ v U) (ha : ∀ s ∈ I, Qo a (v s) s)
    (hy : ∀ s ∈ I, a s ∈ (chartAt E p).target)
    (s : ℝ) (hs : s ∈ I) (w : E) (hdv : Qo v w s) :
    ajM F time (fun r ↦ (chartAt E p).symm (a r))
      (acy (n := n) (fun r ↦ (chartAt E p).symm (a r)) I) I
      (iFz p a v U I hU hIU hI hv ha hy) s =
        mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm (a s) w +
          (F.connection (time s)).connection (aaf p (v s))
            ((chartAt E p).symm (a s))
            (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm (a s) (v s)) := by
  letI : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨(F.metric (time s)).toRiemannianMetric⟩
  have u7 : Qo
      (fun r ↦ aaf p (v r) ((chartAt E p).symm (a s)))
      (aaf p w ((chartAt E p).symm (a s))) s := by
    let L : E →L[ℝ] Qe (𝓡 n) ((chartAt E p).symm (a s)) :=
      (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) ((chartAt E p).symm (a s))).inverse
    change HasDerivAt (fun r ↦ L (v r)) (L w) s
    simpa only [zero_apply, zero_add] using (hasDerivAt_const s L).clm_apply hdv
  change deriv (fun r ↦ aaf p (v r) ((chartAt E p).symm (a s))) s +
    (F.connection (time s)).connection (aaf p (v s)) ((chartAt E p).symm (a s))
      (acy (n := n) (fun r ↦ (chartAt E p).symm (a r)) I s) = _
  exact congrArg₂ (· + ·)
    (u7.deriv.trans (aUn p w (a s) (hy s hs)))
    (congrArg ((F.connection (time s)).connection (aaf p (v s))
      ((chartAt E p).symm (a s)))
      (ep9 p a I s (v s) (hI s hs) (ha s hs) (hy s hs)))
end PoincareMT.aaE.Variation.Geometry
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
omit [Qd (𝓡 n) ∞ M] in
theorem f1p (H : ℝ × M → ℝ) {α : ℝ → M} {s : ℝ}
    (hH : Qr ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) H (s, α s))
    (hα : Qr (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    Qo (fun r ↦ H (r, α r))
      (deriv (fun r ↦ H (r, α s)) s +
        mvfderiv (𝓡 n) (fun y ↦ H (s, y)) (α s) (jV (n := n) α s)) s := by
  have r7 := mdifferentiableAt_id.prodMk hα
  have hcomp := (hH.comp s r7).differentiableAt.hasDerivAt
  have h := mfderiv_comp_apply s hH r7 (1 : ℝ)
  rw [mfderiv_prodMk mdifferentiableAt_id hα, mfderiv_id] at h
  change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r ↦ H (r, α r)) s 1 =
    mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) H (s, α s)
      (1, jV (n := n) α s) at h
  rw [mfderiv_prod_eq_add_apply hH] at h
  have hscalar (f : ℝ → ℝ) : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) f s 1 = deriv f s := by
    have hf := congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1)
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := s))
    exact hf.trans fderiv_apply_one_eq_deriv
  dsimp only [Prod.fst, Prod.snd] at h
  rw [hscalar, hscalar] at h
  convert hcomp using 1 <;> first | rfl | exact h.symm
section Bilinear
variable {E : Type*} [Qj E] [Qm ℝ E]
noncomputable local instance yWr : Qj (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWs : Qm ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance yWt : Qj (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWu : Qm ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem mhS {G : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {v : ℝ → E} {s d : ℝ} {a : E} (w : E)
    (hG : DifferentiableAt ℝ G s) (hv : Qo v a s)
    (nT : Qo (fun r ↦ G r (v s) w) d s) :
    Qo (fun r ↦ G r (v r) w) (d + G s a w) s := by
  have h₁ := (hG.hasDerivAt.clm_apply (hasDerivAt_const s (v s))).clm_apply
    (hasDerivAt_const s w)
  have hd : deriv G s (v s) w = d := by
    simpa only [map_zero, add_zero] using h₁.unique nT
  have h₂ := (hG.hasDerivAt.clm_apply hv).clm_apply (hasDerivAt_const s w)
  simpa only [add_apply, map_zero, add_zero, hd] using h₂
end Bilinear
noncomputable local instance yWv : Qj (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWw : Qm ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance yWx :
    Qj (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance yWy :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem iD5 {I : Set ℝ} {α : ℝ → M}
    {Y : ∀ s, Qe (𝓡 n) (α s)}
    (E : agB I α Y) {x y : M} {s : ℝ}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hE : (s, y) ∈ E.domain) :
    Qt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
      (fun z : ℝ × M ↦
        (trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) x).continuousLinearMapAt
          ℝ z.2 (E.extension z.1 z.2)) (s, y) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) x
  have h := (e.contMDiffAt_iff (x₀ := (s, y)) (f := fun z : ℝ × M ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) z.2 (E.extension z.1 z.2))
      (e.mem_source.mpr hy)).mp
    ((E.smooth _ hE).contMDiffAt (E.acq.mem_nhds hE))
  apply h.2.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt (e.open_baseSet.mem_nhds hy)] with z hz
  exact e.continuousLinearMapAt_apply_of_mem ℝ hz _
set_option synthInstance.maxHeartbeats 800000 in
theorem mhT {J I : Set ℝ} (F : bY n M J)
    (T : ℝ) {α : ℝ → M} {Y : ∀ s, Qe (𝓡 n) (α s)}
    (E : agB I α Y) {x y : M} {s : ℝ}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hE : (s, y) ∈ E.domain) (ht : T - s ^ 2 ∈ interior J)
    (w : Qa ℝ (Fin n)) :
    Qt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M ↦ (F.metric (T - z.1 ^ 2)).inner z.2
        (E.extension z.1 z.2) (oX x w z.2)) (s, y) := by
  have hmap : Qt ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (T - z.1 ^ 2, z.2)) (s, y) :=
    (contMDiffAt_const.sub (contMDiffAt_fst.pow 2)).prodMk contMDiffAt_snd
  have d7 := ((F.smooth (T - s ^ 2, y) ⟨interior_subset ht, mem_univ y⟩).contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem)).comp (s, y) hmap
  have aaL := (E.smooth (s, y) hE).contMDiffAt (E.acq.mem_nhds hE)
  have hframe : Qt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) z.2
        (oX x w z.2)) (s, y) :=
    ((aXO x w y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).comp (s, y)
        contMDiffAt_snd
  have h : Qt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.2
        ((F.metric (T - z.1 ^ 2)).inner z.2
          (E.extension z.1 z.2) (oX x w z.2))) (s, y) := by
    apply ContMDiffAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    · exact d7
    · exact aaL
    · exact hframe
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
theorem mhU {J I : Set ℝ} (F : bY n M J)
    (T : ℝ) {α : ℝ → M} {Y : ∀ s, Qe (𝓡 n) (α s)}
    (E : agB I α Y) {x y : M} {s : ℝ}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hE : (s, y) ∈ E.domain) (ht : T - s ^ 2 ∈ interior J)
    (w : Qa ℝ (Fin n)) :
    Qo (fun r ↦ (F.metric (T - r ^ 2)).inner y
        (E.extension r y) (oX x w y))
      (4 * s * (F.connection (T - s ^ 2)).e4 y (E.extension s y) (oX x w y) +
        (F.metric (T - s ^ 2)).inner y
          (deriv (fun r ↦ E.extension r y) s) (oX x w y)) s := by
  let : Qj (Qe (𝓡 n) y) :=
    inferInstanceAs (Qj (Qa ℝ (Fin n)))
  let : Qm ℝ (Qe (𝓡 n) y) :=
    inferInstanceAs (Qm ℝ (Qa ℝ (Fin n)))
  let e := trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) x
  let v := fun r ↦ e.continuousLinearMapAt ℝ y (E.extension r y)
  let a := e.continuousLinearMapAt ℝ y (deriv (fun r ↦ E.extension r y) s)
  have hv : Qo v a s := (e.continuousLinearMapAt ℝ y).hasFDerivAt.comp_hasDerivAt s
    (dVR E hE).hasDerivAt
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have hdom : (s, extChartAt (𝓡 n) x y) ∈ aVU F T x :=
    ⟨cUd ht, (extChartAt (𝓡 n) x).map_source hy'⟩
  have hG : DifferentiableAt ℝ (ac9 F T x) (s, extChartAt (𝓡 n) x y) :=
    (((bhO F T x) _ hdom).contDiffAt
      ((aTO F T x).mem_nhds hdom)).differentiableAt (by simp)
  have hGt := hG.comp (f := fun r : ℝ ↦ (r, extChartAt (𝓡 n) x y)) s
    (differentiableAt_id.prodMk (differentiableAt_const _))
  have nT := gMc F T hy ht (v s) w
  have h := mhS w hGt hv nT
  have heq (r : ℝ) : oX x (v r) y = E.extension r y :=
    e.symmL_continuousLinearMapAt hy _
  have hea : oX x a y = deriv (fun r ↦ E.extension r y) s :=
    e.symmL_continuousLinearMapAt hy _
  simpa only [Function.comp_apply, a5H F T hy, heq, hea] using h
theorem mhV (g : RiemannianMetric n M) (D : aO g)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) :
    g.inner y (oX x v y) (D.connection (oX x w) y (oX x v y)) =
      mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x v p)) y
        (oX x w y) / 2 := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiff (z : Qa ℝ (Fin n)) :=
    ((aXO x z y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
  have mD : D.connection (oX x w) y (oX x v y) =
      D.connection (oX x v) y (oX x w y) := by
    have h := D.connection.torsion_eq_zero_iff.mp D.aTg (hdiff v) (hdiff w)
    rw [dbP hy v w] at h
    exact sub_eq_zero.mp h
  have h := D.a7t.mvfderiv_inner_eq (oX x w) (hdiff v) (hdiff v)
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x v p)) y
      (oX x w y) =
      g.inner y (D.connection (oX x v) y (oX x w y)) (oX x v y) +
      g.inner y (oX x v y) (D.connection (oX x v) y (oX x w y)) at h
  rw [g.symm y (D.connection (oX x v) y (oX x w y)) (oX x v y)] at h
  rw [mD]
  linarith
set_option maxHeartbeats 800000 in
theorem iD6 {J I : Set ℝ} (F : bY n M J)
    (T : ℝ) (hI : IsOpen I) {α : ℝ → M}
    (E : agB I α (acy (n := n) α I))
    {x : M} {s : ℝ} (hs : s ∈ I)
    (hy : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qr (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (ht : T - s ^ 2 ∈ interior J) (w : Qa ℝ (Fin n)) :
    Qo (fun r ↦ (F.metric (T - r ^ 2)).inner (α r)
        (E.extension r (α r)) (oX x w (α r)))
      ((F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α
            (acy (n := n) α I) I E s) (oX x w (α s)) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α I s) (oX x w (α s)) +
        aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s))
          w (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
            (deriv ((extChartAt (𝓡 n) x) ∘ α) s) / 2) s := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v := deriv ((extChartAt (𝓡 n) x) ∘ α) s
  have abx : oX x v (α s) = acy (n := n) α I s := by
    rw [show acy (n := n) α I s = jV (n := n) α s by
      simp only [acy, jV, mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]]
    unfold v oX
    rw [dGf hy hα]
    exact Bundle.Trivialization.symmL_continuousLinearMapAt
      (trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) x) hy _
  have dkS : jV (n := n) α s = oX x v (α s) := by
    rw [abx]
    simp only [acy, jV, mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]
  have hE := (deA E (E.arY s hs)).mdifferentiableAt
    (by simp)
  have hw := ((aXO x w (α s) hy).contMDiffAt
    ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have oD := D.a7t.mvfderiv_inner_eq (oX x v) hE hw
  change mvfderiv (𝓡 n) (fun y ↦ g.inner y (E.extension s y) (oX x w y)) (α s)
      (oX x v (α s)) =
      g.inner (α s) (D.connection (E.extension s) (α s) (oX x v (α s)))
        (oX x w (α s)) +
      g.inner (α s) (E.extension s (α s))
        (D.connection (oX x w) (α s) (oX x v (α s))) at oD
  rw [E.agrees s hs, ← abx, mhV g D hy v w,
    ← fpQ F T hy ht w v v] at oD
  have htime := mhU F T E hy (E.arY s hs) ht w
  have h := f1p _
    ((mhT F T E hy (E.arY s hs) ht w).mdifferentiableAt
      (by simp)) hα
  rw [htime.deriv, dkS, oD, E.agrees s hs, abx] at h
  convert h using 1
  unfold ajM
  simp only [map_add, add_apply]
  ring
end PoincareMT.aaE.Variation.Geometry
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem cP9 (p : M) :
    Qg ((𝓡 n).prod (𝓡 n)) (𝓘(ℝ, V × V)) ∞ (bGz (n := n) p)
      {q : TangentBundle (𝓡 n) M | q.proj ∈ (chartAt V p).source} := by
  have hc : Qg (𝓡 n) (𝓡 n) ∞ (chartAt V p) (chartAt V p).source :=
    contMDiffOn_chart
  have ht := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt V p).open_source.uniqueMDiffOn
  have oq : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓘(ℝ, V × V)) ∞
      (fun q : TangentBundle (𝓡 n) V ↦ (q.proj, q.2)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓡 n) (n := ∞)) using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have h := oq.comp_contMDiffOn ht
  apply h.congr
  intro q hq
  change ((chartAt V p) q.proj, (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) q.proj) q.2) =
    ((chartAt V p) q.proj,
      (mfderivWithin (𝓡 n) (𝓡 n) (chartAt V p) (chartAt V p).source q.proj) q.2)
  rw [mfderivWithin_of_isOpen (chartAt V p).open_source hq]
end PoincareMT.aaE.Variation.Geometry
end
section
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.oz
open aaE.aun
variable {M : Type*} [MetricSpace M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qf M] [Qh M] [SecondCountableTopology M] [Qi M]
theorem mlY (K : oz 2 M)
    {a b : ℝ} (hab : a < b) (x : M) (γ : ℝ → M)
    (hγ : ContinuousOn γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin 2)) x).source)
    (w : aKq (Qa ℝ (Fin 2)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 2) x (γ s) =
      extChartAt (𝓡 2) x (γ a) + ∫ r in a..s, w r)
    (hmin : deB K.flow 0 x a b γ w) :
    Qg (𝓘(ℝ, ℝ)) (𝓡 2) ∞ γ (Icc a b) := by
  have hpre : ((fun r : ℝ => 0 - r ^ 2) ⁻¹' Iic (0 : ℝ)) = univ := by
    ext r
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    nlinarith [sq_nonneg r]
  have htime (s : ℝ) (_hs : s ∈ Icc a b) :
      s ∈ interior ((fun r : ℝ => 0 - r ^ 2) ⁻¹' Iic (0 : ℝ)) := by
    rw [hpre, interior_univ]
    exact mem_univ s
  have lC := (j1J K.flow 0
    K.fqd hab x γ hγ hsrc htime w hw hmin).1
  let e := extChartAt (𝓡 2) x
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have htarget : MapsTo (e ∘ γ) (Icc a b) e.target :=
    fun s hs => e.map_source (aG9 hs)
  have hcomp := (contMDiffOn_extChartAt_symm (I := 𝓡 2) x).comp
    lC.contMDiffOn htarget
  apply hcomp.congr
  intro s hs
  exact (e.left_inv (aG9 hs)).symm
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (aaf biP aUn cZw fcA)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem y4M {g : RiemannianMetric n M}
    (D : aO g) (p : M) (v w : E) (x : M)
    (hx : x ∈ (chartAt E p).source) :
    2 * g.inner x
        (D.connection (aaf p v) x (aaf p v x))
        (aaf p w x) =
      2 * mvfderiv (𝓡 n)
        (fun q ↦ g.inner q (aaf p v q) (aaf p w q)) x
        (aaf p v x) -
      mvfderiv (𝓡 n)
        (fun q ↦ g.inner q (aaf p v q) (aaf p v q)) x
        (aaf p w x) := by
  have hV (a : E) := ((biP p a).contMDiffAt
    ((chartAt E p).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := qex D x (aaf p v) (aaf p v)
    (aaf p w) (hV v) (hV v) (hV w)
  rw [cZw p v v x hx, cZw p v w x hx] at h
  simpa only [map_zero, ContinuousLinearMap.zero_apply, add_zero, sub_zero, two_mul] using h
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.je
theorem xA7
    {F : kW.{u}} (O : adG F)
    {t A eta azj aIQ c Q T D : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (hA : F.n5.s9.radius + 5 < A)
    (htH : t < O.H) (hQ : 0 < Q) (hD : 0 ≤ D)
    (a4a : 1 / 2 < azj) (exd : azj < aIQ)
    (er0 : aIQ < 1)
    (apU : 2 * T * D < c / (2 * (1 - (2 * azj - 1))))
    (lYU : Q * (O.H - t) ≤ T)
    (V : Set (F.slice t).carrier)
    (f : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
      (Icc 0 ((O.H - t) / (F.parameters.h t) ^ 2)) V)
    (z5 : ∀ h x, x ∈ V → HEq (f.forward 0 h x) x)
    (y : (F.slice t).carrier) (hyV : y ∈ V)
    (bqO : y ∈ ((F.event t hT).caps i).carrier)
    (hscalar : ∀ s (hs : s ∈ Icc 0 ((O.H - t) / (F.parameters.h t) ^ 2)),
      (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
        (f.forward s hs y) ≤ D * Q)
    (hbound : ∀ (J : Set ℝ) (U : Set (F.slice t).carrier)
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
      (initial : asT F t hT i A),
      atT F O.anT A eta e initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ aIQ →
      ∀ x ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x)))
    (aSc : bJn F O t hT i A eta aIQ) :
    Q * (O.H - t) < azj * (Q * (F.parameters.h t) ^ 2) := by
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have hsq : 0 < (F.parameters.h t) ^ 2 := sq_pos_of_pos hh
  have gIa : (0 : ℝ) ∈ Icc 0 ((O.H - t) / (F.parameters.h t) ^ 2) :=
    ⟨le_rfl, (div_pos (sub_pos.mpr htH) hsq).le⟩
  obtain ⟨e, initial, comparison, based⟩ :=
    lXO O hT i hA V f z5 y hyV bqO aSc
  have hyU := iwm hT i hA bqO
  apply xD2 hD (mul_pos hQ hsq) lYU a4a apU
  intro atN
  let sigma := 2 * azj - 1
  have oO : 0 < sigma := by dsimp only [sigma]; linarith
  have bCk : sigma < azj := by dsimp only [sigma]; linarith
  have hbase : azj * (F.parameters.h t) ^ 2 ≤ O.H - t := by
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith only [atN]
  have aeP : sigma * (F.parameters.h t) ^ 2 < O.H - t :=
    (mul_lt_mul_of_pos_right bCk hsq).trans_le hbase
  have lZS : sigma ∈ Ico 0 (bXI t O.H (F.parameters.h t) aIQ) := by
    refine ⟨oO.le, (lt_div_iff₀ hsq).mpr ?_⟩
    have j6 : t + sigma * (F.parameters.h t) ^ 2 <
        min O.H (t + aIQ * (F.parameters.h t) ^ 2) :=
      lt_min (by linarith only [aeP])
        (by linarith only [mul_lt_mul_of_pos_right (bCk.trans exd) hsq])
    change sigma * (F.parameters.h t) ^ 2 <
      min O.H (t + aIQ * (F.parameters.h t) ^ 2) - t
    linarith only [j6]
  have jUq : sigma ∈ Icc 0 ((O.H - t) / (F.parameters.h t) ^ 2) :=
    ⟨oO.le, ((lt_div_iff₀ hsq).mpr aeP).le⟩
  have heq : e.forward sigma lZS y = f.forward sigma jUq y := by
    apply rH.ebb e f oO.le
      (fun _ hz => ⟨hz.1, hz.2.trans_lt lZS.2⟩)
      (fun _ hz => ⟨hz.1, hz.2.trans jUq.2⟩) y hyU hyV
    exact eq_of_heq ((based _ y hyU).trans (z5 gIa y hyV).symm)
  have himage : initial.chart '' F.n5.metric.ball 0 A =
      (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) :=
    comparison.choose_spec.2.2.2.1
  obtain ⟨z, hz, hzy⟩ := himage.symm ▸ hyU
  have jG := hbound _ _ e initial comparison sigma lZS
    (bCk.trans exd).le z hz
  rw [hzy, heq] at jG
  let R := (F.connection (t + sigma / ((F.parameters.h t)⁻¹ ^ 2))).aF
    (f.forward sigma jUq y)
  have hR : R / Q ≤ D := (div_le_iff₀ hQ).mpr (hscalar sigma jUq)
  have erX : c / (2 * (1 - sigma)) ≤ (F.parameters.h t) ^ 2 * R := by
    rw [div_mul_eq_div_div] at jG
    have h := (div_le_iff₀ hsq).mp jG
    simpa only [mul_comm] using h
  refine ⟨R / Q, hR, ?_⟩
  change c / (2 * (1 - sigma)) ≤ (Q * (F.parameters.h t) ^ 2) * (R / Q)
  have aC5 : (Q * (F.parameters.h t) ^ 2) * (R / Q) =
      (F.parameters.h t) ^ 2 * R := by
    field_simp
  rw [aC5]
  exact erX
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.Proofs.je
theorem pHR
    {F : kW.{u}} {C : l5.{u}}
    {origin scale a : ℝ} {U : Set C.carrier}
    (E : rJ F C origin scale (Icc a 0) U)
    (hU : IsOpen U) (ha : a < 0) (h : ℝ) (hh : 0 < h)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) :
    let t := origin + a / scale
    let V := E.forward a ⟨le_rfl, ha.le⟩ '' U
    let d := (origin - t) / h ^ 2
    0 < d ∧
      ∃ f : rJ F (F.slice t) t (h⁻¹ ^ 2) (Icc 0 d) V,
        (∀ hs x, x ∈ V → HEq (f.forward 0 hs x) x) ∧
        ∀ hd x, x ∈ U →
          HEq (f.forward d hd (E.forward a ⟨le_rfl, ha.le⟩ x)) x := by
  dsimp only
  have jg : 0 < scale := E.iO
  have hd : 0 < (origin - (origin + a / scale)) / h ^ 2 := by
    apply div_pos _ (sq_pos_of_pos hh)
    linarith only [div_neg_of_neg_of_pos ha jg]
  obtain ⟨hmem, f, based, hpoint⟩ :=
    PoincareMT.je.jTK E hU ha h hh
  refine ⟨hd, f, based, ?_⟩
  intro htop x hx
  let d := (origin - (origin + a / scale)) / h ^ 2
  have apA : a + scale * d * h ^ 2 = 0 := by
    dsimp only [d]
    field_simp [jg.ne', hh.ne']
    ring
  have yP (s : ℝ) (hs : s ∈ Icc a 0) (hs0 : s = 0) :
      HEq (E.forward s hs x) x := by
    subst s
    exact agZ hs x hx
  exact (Sigma.mk.inj (hpoint d htop x hx)).2.trans
    (yP _ (hmem htop) apA)
theorem lXN
    {F : kW.{u}} (O : adG F)
    {t A eta theta : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (hA : F.n5.s9.radius + 5 < A)
    (V : Set (F.slice t).carrier)
    (f : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
      (Icc 0 ((O.H - t) / (F.parameters.h t) ^ 2)) V)
    (agZ : ∀ hs x, x ∈ V → HEq (f.forward 0 hs x) x)
    (y : (F.slice t).carrier) (hyV : y ∈ V)
    (bqO : y ∈ ((F.event t hT).caps i).carrier)
    (aby : (O.H - t) / (F.parameters.h t) ^ 2 < theta)
    (aSc : bJn F O t hT i A eta theta) :
    ∃ e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
        (Ico 0 ((O.H - t) / (F.parameters.h t) ^ 2))
        ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)),
      ∃ initial : asT F t hT i A,
        atT F O.anT A eta e initial.chart ∧
        ∀ hs x, x ∈ (F.metric t).ball ((F.event t hT).caps i).tip
          (A * F.parameters.h t) → HEq (e.forward 0 hs x) x := by
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have a1V : bXI t O.H (F.parameters.h t) theta =
      (O.H - t) / (F.parameters.h t) ^ 2 := by
    have j4 := (div_lt_iff₀ (sq_pos_of_pos hh)).mp aby
    unfold bXI fk8
    rw [min_eq_left (by linarith only [j4])]
  have hp := PoincareMT.je.lXO
    O hT i hA V f agZ y hyV bqO aSc
  rw [a1V] at hp
  exact hp
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.dpH
variable {M : Type u} [Qb M] [Qf M] [Qh M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [CompactSpace M] [Nonempty M]
theorem wCw (S : afB.{u})
    (N : aKm S) (C : a0R S N)
    (I : aPs (M := M))
    (hRP : dnf (M := M))
    (delta : ℝ → ℝ) (hmono : AntitoneOn delta (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < delta t)
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    ∃ F : kW.{u},
      F.n5 = S.setup.n5 ∧
      F.aj5 = S.constants ∧
      F.parameters = (auj.schedule S N C).parameters delta hmono hpos ∧
      F.slice = (fun _ => carrier M) ∧ F.lG = ∅ ∧
      ayj F ∧ ai7 F ∧
      (F.vO = Ici 0 ∨ ∃ T : ℝ, 1 / 16 < T ∧ F.vO = Ico 0 T ∧
        ∃ L : aRq F T, L.start = 0) ∧
      (∃ e : Qp (𝓡 3) (𝓡 3) M (F.slice 0).carrier ∞,
        ∀ x v w, (F.metric 0).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
            I.metric.inner x v w) ∧
      ∃ O : adG F, O.H = 1 / 16 ∧
        HEq O.anT S.setup.anT ∧
        apF S.dpC F O := by
  obtain ⟨J, G, asM, h0, hshape⟩ :=
    dD2.wBo (gAR (n := 3) (M := M))
      I.metric
  let P := (auj.schedule S N C).parameters delta hmono hpos
  have hmax := maximality G hshape
  let F := jNj S.setup.n5 S.constants P I hRP G h0 asM hmax
  have hAd : ayj F := wCy F rfl
  have b5o : ai7 F := by
    apply wCz I G h0
    rcases hshape with hJ | ⟨T, hT, hJ, _⟩
    · exact Or.inl hJ
    · exact Or.inr ⟨T, hT, hJ⟩
  have awR : Icc 0 (1 / 16 : ℝ) ⊆ F.vO := by
    rcases hshape with hJ | ⟨T, hT, hJ, _⟩
    · intro t ht
      change t ∈ J
      exact hJ ▸ ht.1
    · have wCA := S.lJ2 F T hT hJ
      intro t ht
      change t ∈ J
      exact hJ ▸ ⟨ht.1, ht.2.trans_lt wCA⟩
  let O : adG F := {
    H := 1 / 16
    bMv := by norm_num
    adn := Ico_subset_Icc_self.trans awR
    anT := S.setup.anT }
  refine ⟨F, rfl, rfl, rfl, rfl, rfl, hAd, b5o, ?_, ?_, O, rfl, HEq.rfl, ?_⟩
  · rcases hshape with hJ | ⟨T, hT, hJ, _⟩
    · exact Or.inl hJ
    · exact Or.inr ⟨T, S.lJ2 F T hT hJ, hJ,
        pnk S.setup.n5 S.constants P I hRP G h0 asM hmax T hT hJ,
        rfl⟩
  · refine ⟨Diffeomorph.refl (𝓡 3) M ∞, ?_⟩
    intro x v w
    change (G.metric 0).inner (id x)
      (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x v)
      (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x w) = _
    simp only [mfderiv_id, ContinuousLinearMap.id_apply, h0, id_eq]
  · exact wCB S N C delta hmono hpos j8 F rfl rfl rfl hAd b5o O rfl
end PoincareMT.dpH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M04
end PoincareMT.M04
open PoincareMT.aaH
namespace PoincareMT.Proofs.wI
open aaI M04 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afma :
    Qj (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmb :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afmc :
    Qj (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afmd :
    Qm ℝ (afh 3) := Prod.normedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
set_option maxHeartbeats 1800000 in
theorem ykN
    (event : amG g0 K P slice metric T)
    {q : (slice event.kQ).carrier} (hq : q ∈ event.aBF)
    {k : ℝ} (hbound : ∀ᶠ t in 𝓝[<] T,
      ∀ u v : Qe (𝓡 3) q,
        k * aj1 (event.aiO.metric t) q u v ≤
          (event.aiO.connection t).jW q u v u v) :
    ∀ u v : Qe (𝓡 3) (event.aaA.map q),
      k * aj1 event.ani (event.aaA.map q) u v ≤
        event.aZZ.jW (event.aaA.map q) u v u v := by
  let c := extChartAt (𝓡 3) q
  let U := c.target ∩ c.symm ⁻¹' event.aBF
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) event.aBF_open
  have lC : U ⊆ c.target := inter_subset_left
  have l7 : c.symm '' U ⊆ event.aBF := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hc : Qg (𝓡 3) (𝓡 3) ∞ c.symm U :=
    (contMDiffOn_extChartAt_symm q).mono lC
  have hf : Qg (𝓡 3) (𝓡 3) ∞ (event.aaA.map ∘ c.symm) U :=
    event.aaA.agA.comp hc (fun x hx => hx.2)
  have hi (x : E) (hx : x ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (lC hx)
  have hj (x : E) (hx : x ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) (event.aaA.map ∘ c.symm) x).IsInvertible := by
    have hreg : c.symm x ∈ interior event.aBF :=
      event.aBF_open.interior_eq.symm ▸ hx.2
    have hl := (dTQ event.aaA).isLocalDiffeomorphAt
      (𝓡 3) (𝓡 3) ∞ hreg
    have hli : (mfderiv (𝓡 3) (𝓡 3) event.aaA.map (c.symm x)).IsInvertible :=
      ⟨hl.mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hd := event.aaA.agA.contMDiffAt
      (event.aBF_open.mem_nhds hx.2)
    rw [mfderiv_comp x (hd.mdifferentiableAt (by simp))
      ((hc.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact hli.comp (hi x hx)
  have hcx : c.symm (c q) = q := c.left_inv (mem_extChartAt_source q)
  have hx : c q ∈ U := ⟨c.map_source (mem_extChartAt_source q), by
    change c.symm (c q) ∈ event.aBF
    rwa [hcx]⟩
  have hconv := lLS event.cm7 q hq
    hU lC l7 hf hx
  let f := event.aaA.map ∘ c.symm
  let JT := aax (event.ani.c7 f) (c q)
  have hinv : JT.1.IsInvertible :=
    event.ani.aVi (hj (c q) hx).injective
  have apV (u v : E) :
      k * bAU u v JT ≤ aY3 JT u v u v := by
    have hleft : Tendsto (fun t => k * bAU u v
        (aax ((event.aiO.metric t).c7 c.symm) (c q)))
        (𝓝[<] T) (𝓝 (k * bAU u v JT)) :=
      ((continuous_const.mul (iqS u v)).continuousAt.tendsto).comp hconv
    have hright : Tendsto (fun t => aY3
        (aax ((event.aiO.metric t).c7 c.symm) (c q)) u v u v)
        (𝓝[<] T) (𝓝 (aY3 JT u v u v)) :=
      (d8l hinv u v u v).continuousAt.tendsto.comp hconv
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [hbound] with t ht
    rw [iqU (event.aiO.metric t)
      (event.aiO.connection t) hU hc hi hx]
    change k * aj1 (event.aiO.metric t) (c.symm (c q))
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c q) u)
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c q) v) ≤ _
    have ykO : ∀ z : (slice event.kQ).carrier, z = q →
        ∀ a b : Qe (𝓡 3) z,
          k * aj1 (event.aiO.metric t) z a b ≤
            (event.aiO.connection t).jW z a b a b := by
      intro z hz
      subst z
      exact ht
    exact ykO _ hcx _ _
  have hall : ∀ u v : Qe (𝓡 3) (f (c q)),
      k * aj1 event.ani (f (c q)) u v ≤
        event.aZZ.jW (f (c q)) u v u v := by
    intro u v
    obtain ⟨a, ha⟩ := (hj (c q) hx).surjective u
    obtain ⟨b, hb⟩ := (hj (c q) hx).surjective v
    have h := apV a b
    rw [iqU event.ani event.aZZ
      hU hf hj hx] at h
    change k * aj1 event.ani (f (c q))
      (mfderiv (𝓡 3) (𝓡 3) f (c q) a) (mfderiv (𝓡 3) (𝓡 3) f (c q) b) ≤ _ at h
    have ha' : mfderiv (𝓡 3) (𝓡 3) f (c q) a = u := ha
    have hb' : mfderiv (𝓡 3) (𝓡 3) f (c q) b = v := hb
    rw [ha', hb'] at h
    simpa only [ha, hb] using h
  have hfq : f (c q) = event.aaA.map q := congrArg event.aaA.map hcx
  exact hfq ▸ hall
theorem ykP
    (event : amG g0 K P slice metric T)
    {q : (slice event.kQ).carrier} (hq : q ∈ event.aBF)
    {k : ℝ} (hk : 0 < k) (hbound : ∀ᶠ t in 𝓝[<] T,
      ∀ u v : Qe (𝓡 3) q,
        k * aj1 (event.aiO.metric t) q u v ≤
          (event.aiO.connection t).jW q u v u v)
    (u v : Qe (𝓡 3) (event.aaA.map q))
    (hpair : aO.afl event.ani
      (event.aaA.map q) u v) :
    0 < event.aZZ.oH (event.aaA.map q) u v := by
  have h := ykN event hq hbound u v
  simp only [aj1, hpair.1, hpair.2.1, hpair.2.2,
    zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] at h
  simpa only [aO.oH, hpair.1, hpair.2.1, hpair.2.2, one_mul,
    zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] using hk.trans_le h
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.wI
def l9A {K : agd}
    (p : afC K) (nO cutoff rho auO l0 V : ℝ) : Prop :=
  ∀ (F : kW.{u}) (O : adG F),
    a4C p nO cutoff F O →
    ∀ D : bcN F O, wO p.i ≤ D.time →
      (F.connection D.time).aF D.center < nO⁻¹ ^ 2 →
      rho ≤ D.radius →
      ∃ H : ccb D, Nonempty (eyo H auO l0 V)
def foT {K : agd}
    (p : afC K) (nO cutoff rho : ℝ) : Prop :=
  ∀ (F : kW.{u}) (O : adG F),
    a4C p nO cutoff F O →
    ∀ D : bcN F O, wO p.i ≤ D.time →
      (F.connection D.time).aF D.center < nO⁻¹ ^ 2 →
      Nonempty (eWh D rho)
theorem yk6 (P : aBn.{u})
    {K : agd} (p : afC K)
    {auO l0 V : ℝ} (U : bvJ.{u} 3 auO l0 V)
    {nO cutoff rho : ℝ} (aqL : 0 < nO)
    (akr : nO ≤ p.r (Fin.last p.i)) (jD : 0 < rho) (eds : rho ≤ nO)
    (regular : l9A.{u} p nO cutoff rho auO l0 V)
    (cylinders : foT.{u} p nO cutoff rho)
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O) (D : bcN F O)
    (hnew : wO p.i ≤ D.time) :
    jYB p
      (jYE p U (jYD p) (pZu p))
      nO rho D := by
  by_cases tW : nO⁻¹ ^ 2 ≤ (F.connection D.time).aF D.center
  · refine Or.inl ⟨tW, ?_⟩
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (yk7 p U _ _) (pow_nonneg D.radius_pos.le 3))).trans
      (yk4 P p aqL akr inputs D tW)
  have nW := lt_of_not_ge tW
  by_cases abo : rho ≤ D.radius
  · exact Or.inr (Or.inr (regular F O inputs D hnew nW abo))
  obtain ⟨C⟩ := cylinders F O inputs D hnew nW
  have hepsilon : rho ≤ F.parameters.epsilon := by
    rw [inputs.old.aaX]
    exact eds.trans (akr.trans (p.bd5 _))
  obtain ⟨H, source⟩ := regular F O inputs (C.test jD hepsilon) hnew nW le_rfl
  obtain ⟨source⟩ := source
  refine Or.inr (Or.inl ⟨nW, lt_of_not_ge abo, ?_⟩)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (yk8 p U _ _) (pow_nonneg D.radius_pos.le 3))).trans
      (C.ykk P p U jD hepsilon (le_of_not_ge abo) source)
theorem ykq (P : aBn.{u})
    (S : afB.{u})
    (produce : ∀ (p : afC S.constants), S.avL p →
      ∃ auO l0 V : ℝ, ∃ _U : bvJ.{u} 3 auO l0 V,
        ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
          ∃ rho : ℝ, 0 < rho ∧ rho ≤ nO ∧
          ∃ delta : ℝ, 0 < delta ∧ delta ≤ p.Delta (Fin.last p.i) ∧
            l9A.{u} p nO delta rho auO l0 V ∧
            foT.{u} p nO delta rho) :
    Nonempty (aKm.{u} S) := by
  apply ykp P S
  intro p hp
  obtain ⟨auO, l0, V, U, hU⟩ := produce p hp
  refine ⟨auO, l0, V,
    jYE p U (jYD p) (pZu p), ?_⟩
  intro nO aqL akr
  obtain ⟨rho, jD, eds, delta, hdelta, lsE, regular, cylinders⟩ :=
    hU nO aqL akr
  refine ⟨rho, jD, eds, delta, hdelta, lsE, ?_⟩
  intro F O inputs D hnew
  exact yk6 P p U aqL akr jD eds
    regular cylinders inputs D hnew
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
theorem ylk
    (P : aqZ.{u})
    (e : rJ F C origin scale (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) {s : ℝ} (hs : s ∈ Ico c 0) :
    ContinuousWithinAt (aUQ e x) (Ici s) s := by
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  have hsI : s ∈ Icc c 0 := ⟨hs.1, hs.2.le⟩
  have h0I : 0 ∈ Icc c 0 := ⟨hs.1.trans hs.2.le, le_rfl⟩
  obtain ⟨b, hsb, hb0, hfree⟩ := rH.dpK F
    (e.afN (mem_image_of_mem _ hsI)) (clock.strictMono hs.2)
  change clock s < b at hsb
  let r := clock.symm b
  have hsr : s < r := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using hsb
  have hr0 : r < 0 := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using hb0
  have hJ : Icc (clock s) b ⊆ F.vO := by
    intro t ht
    exact F.aJc.out (e.afN (mem_image_of_mem _ hsI))
      (e.afN (mem_image_of_mem _ h0I)) ⟨ht.1, ht.2.trans hb0.le⟩
  have hVI : Icc s r ⊆ Icc c 0 := Icc_subset_Icc hs.1 hr0.le
  have fdt : MapsTo (fun t => origin + t / scale) (Icc s r) (Icc (clock s) b) := by
    intro t ht
    change clock t ∈ Icc (clock s) b
    refine ⟨clock.monotone ht.1, ?_⟩
    simpa only [r, OrderIso.apply_symm_apply] using (clock.monotone ht.2)
  have hc := lVD P e hx hsb hJ hfree s hsI
    ⟨le_rfl, hsb.le⟩ hVI fdt
  exact (hc s ⟨le_rfl, hsr.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hsr)
theorem yll
    (P : aqZ.{u})
    (e : rJ F C origin scale (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) {s : ℝ} (hs : s ∈ Ioc c 0)
    (hnot : origin + s / scale ∉ F.lG) :
    ContinuousWithinAt (aUQ e x) (Iic s) s := by
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  have hsI : s ∈ Icc c 0 := ⟨hs.1.le, hs.2⟩
  have hcI : c ∈ Icc c 0 := ⟨le_rfl, hs.1.le.trans hs.2⟩
  obtain ⟨u, v, hus, hsv, hlocal⟩ := rH.lKQ F
    (e.afN (mem_image_of_mem _ hsI))
  obtain ⟨a, ha, has⟩ := exists_between (max_lt (clock.strictMono hs.1) hus)
  have hca : clock c < a := (le_max_left _ _).trans_lt ha
  have hua : u < a := (le_max_right _ _).trans_lt ha
  have hJ : Icc a (clock s) ⊆ F.vO := by
    intro t ht
    exact F.aJc.out (e.afN (mem_image_of_mem _ hcI))
      (e.afN (mem_image_of_mem _ hsI)) ⟨hca.le.trans ht.1, ht.2⟩
  have hfree : Disjoint F.lG (Ioc a (clock s)) := by
    apply Set.disjoint_left.mpr
    intro t ht htI
    have heq := hlocal t ht ⟨hua.trans htI.1, htI.2.trans_lt hsv⟩
    exact hnot (heq ▸ ht)
  let r := clock.symm a
  have hcr : c < r := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using hca
  have hrs : r < s := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using has
  have hVI : Icc r s ⊆ Icc c 0 := Icc_subset_Icc hcr.le hs.2
  have fdt : MapsTo (fun t => origin + t / scale) (Icc r s) (Icc a (clock s)) := by
    intro t ht
    change clock t ∈ Icc a (clock s)
    refine ⟨?_, clock.monotone ht.2⟩
    simpa only [r, OrderIso.apply_symm_apply] using (clock.monotone ht.1)
  have hc := lVD P e hx has hJ hfree s hsI
    ⟨has.le, le_rfl⟩ hVI fdt
  exact (hc s ⟨hrs.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hrs)
theorem pOl
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) :
    ContinuousOn (aUQ e x) (Icc c 0) := by
  intro s hs
  apply continuousWithinAt_iff_continuous_left_right.mpr
  constructor
  · rcases lt_or_eq_of_le hs.1 with hcs | hcs
    · have hleft : ContinuousWithinAt (aUQ e x) (Iic s) s := by
        by_cases hT : origin + s / scale ∈ F.lG
        · exact continuousWithinAt_Iio_iff_Iic.mp
            (ylm P ab5 e hx ⟨hcs, hs.2⟩ hT)
        · exact yll
            P e hx ⟨hcs, hs.2⟩ hT
      exact hleft.mono inter_subset_right
    · apply continuousWithinAt_singleton.mono
      intro t ht
      exact mem_singleton_iff.mpr
        (le_antisymm ht.2 (by simpa only [hcs] using ht.1.1))
  · rcases lt_or_eq_of_le hs.2 with hs0 | hs0
    · exact (ylk P e hx ⟨hs.1, hs0⟩).mono
        inter_subset_right
    · apply continuousWithinAt_singleton.mono
      intro t ht
      exact mem_singleton_iff.mpr
        (le_antisymm (by simpa only [hs0] using ht.1.2) ht.2)
theorem pOm
    (P : aqZ.{u})
    (e : rJ F C origin scale (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) {s : ℝ} (hs : s ∈ Ioo c 0)
    (hnot : origin + s / scale ∉ F.lG) :
    Qo (aUQ e x) (cvb e x s / scale) s := by
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  obtain ⟨a, b, hca, has, hsb, hb0, hfree⟩ :=
    rH.gEE F
      (e.afN (mem_image_of_mem _ (Ioo_subset_Icc_self hs)))
      (clock.strictMono hs.1) (clock.strictMono hs.2) hnot
  have hc0 := hs.1.trans hs.2
  have hJ : Icc a b ⊆ F.vO := by
    intro t ht
    exact F.aJc.out
      (e.afN (mem_image_of_mem _ (show c ∈ Icc c 0 from ⟨le_rfl, hc0.le⟩)))
      (e.afN (mem_image_of_mem _ (show 0 ∈ Icc c 0 from ⟨hc0.le, le_rfl⟩)))
      ⟨hca.le.trans ht.1, ht.2.trans hb0.le⟩
  exact yln P e hx (has.trans hsb) hJ
    (hfree.mono_right Ioc_subset_Icc_self) (by simpa only [interior_Icc] using hs)
    ⟨has, hsb⟩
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
theorem ymv
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {C : l5.{u}} {origin c : ℝ} {U : Set C.carrier}
    (e : rJ F C origin 1 (Icc c 0) U) (hU : IsOpen U)
    {x : C.carrier} (hx : x ∈ U) (v : Qe (𝓡 3) x)
    {s : ℝ} (hs : s ∈ Ioc c 0) (hT : origin + s / 1 ∈ F.lG) :
    Tendsto (bec e x v) (𝓝[<] s) (𝓝 (bec e x v s)) := by
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ 1 e.iO).trans (OrderIso.addLeft origin)
  let : Nonempty (F.slice (origin + s / 1)).carrier :=
    ⟨e.forward s ⟨hs.1.le, hs.2⟩ x⟩
  let event := F.event (origin + s / 1) hT
  obtain ⟨b, hb, hbs⟩ := exists_between
    (max_lt (clock.strictMono hs.1) event.ag9)
  let r := clock.symm b
  have hcr : c < r := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using (le_max_left _ _).trans_lt hb
  have hrs : r < s := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using hbs
  have hr : r ∈ Icc c 0 := ⟨hcr.le, hrs.le.trans hs.2⟩
  have hr' : origin + r / 1 ∈ Ico event.kQ (origin + s / 1) := by
    change clock r ∈ Ico event.kQ (clock s)
    simpa only [r, OrderIso.apply_symm_apply] using
      (show b ∈ Ico event.kQ (clock s) from ⟨((le_max_right _ _).trans_lt hb).le, hbs⟩)
  let f := (event.abr ⟨origin + r / 1, hr'⟩).symm ∘ e.forward r hr
  have hret : f x ∈ interior event.acu :=
    e.aVR s ⟨hs.1.le, hs.2⟩ hT r hr hr' x hx
  have lB : Tendsto clock (𝓝[<] s) (𝓝[<] (clock s)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨clock.continuous.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact clock.strictMono ht
  have abE := (rH.pp6 event
    (event.bjp (interior_subset hret))
    (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v)).comp lB
  have ao4 := yl8 e hU hx v s
    ⟨hs.1.le, hs.2⟩ hT r hr hr'
  rw [← ao4] at abE
  apply abE.congr'
  filter_upwards [Ioo_mem_nhdsLT hrs] with t ht
  have htI : t ∈ Icc c 0 := ⟨(hcr.trans ht.1).le, ht.2.le.trans hs.2⟩
  have ht' : origin + t / 1 ∈ Ico event.kQ (origin + s / 1) :=
    ⟨hr'.1.trans (clock.monotone ht.1.le), clock.strictMono ht.2⟩
  exact (yl7 P ab5 e hU hx v hT r t hr htI hr' ht').symm
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M04
export PoincareMT.aaH (cz7)
end PoincareMT.M04
namespace PoincareMT.Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem ymd
    {F : kW.{u}} {C : l5.{u}}
    {origin : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin 1 I U) (hU : IsOpen U)
    {x : C.carrier} (hx : x ∈ U) (v : Qe (𝓡 3) x)
    {a b K : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hfree : Disjoint F.lG (Ioc (origin + a / 1) (origin + b / 1)))
    (hRm : ∀ t (ht : t ∈ Icc a b),
      (F.connection (origin + t / 1)).iQ
        (e.forward t (e.aJd.out ha hb ht) x) ≤ K) :
    Real.exp (-(6 * K) * (b - a)) * bec e x v a ≤
        bec e x v b ∧
      bec e x v b ≤
        Real.exp ((6 * K) * (b - a)) * bec e x v a := by
  have hab' : origin + a / 1 < origin + b / 1 := by
    simpa only [div_one] using add_lt_add_right hab origin
  have u7 (t : ℝ) (ht : t ∈ Icc (origin + a / 1) (origin + b / 1)) :
      ∃ s ∈ Icc a b, origin + s / 1 = t := by
    refine ⟨t - origin, ?_, by simp⟩
    simp only [div_one] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hJ : Icc (origin + a / 1) (origin + b / 1) ⊆ F.vO := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := u7 t ht
    exact e.afN (mem_image_of_mem _ (e.aJd.out ha hb hs))
  let S := F.am3 _ _ hab' hJ hfree
  let f := (S.identify ⟨origin + a / 1, ⟨le_rfl, hab'.le⟩⟩).symm ∘ e.forward a ha
  let V := mfderiv (𝓡 3) (𝓡 3) f x v
  have m5 (t : ℝ) (ht : t ∈ Icc (origin + a / 1) (origin + b / 1)) :
      |(S.flow.connection t).e4 (f x) V V| ≤ (3 * K) * (S.flow.metric t).inner (f x) V V := by
    obtain ⟨s, hs, rfl⟩ := u7 t ht
    have hsI := e.aJd.out ha hb hs
    have hmap := e.aNd _ _ hab' hJ hfree a ha s hsI
      ⟨le_rfl, hab'.le⟩ ht x hx
    change S.identify ⟨origin + s / 1, ht⟩ (f x) = e.forward s hsI x at hmap
    have hnorm := M13.b4W
      (S.flow.metric (origin + s / 1)) (F.metric (origin + s / 1))
      (S.identify ⟨origin + s / 1, ht⟩) 1 zero_lt_one
      (rH.ebh F S ⟨origin + s / 1, ht⟩)
      (S.flow.connection (origin + s / 1)) (F.connection (origin + s / 1)) (f x)
    have acn := hRm s hs
    rw [← hmap, hnorm, div_one] at acn
    have hq : 0 ≤ (S.flow.metric (origin + s / 1)).inner (f x) V V := by
      by_cases hV : V = 0
      · simp [hV]
      · exact ((S.flow.metric (origin + s / 1)).pos (f x) V hV).le
    have h := (M04.cz7
      (S.flow.connection (origin + s / 1)) (f x) V).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left acn
          (by norm_num : (0 : ℝ) ≤ 3)) hq)
    simpa only [Nat.cast_ofNat] using h
  have hbounds := S.flow.cHo (convex_Icc _ _) (Subset.refl _)
    (f x) V (3 * K) m5 ⟨le_rfl, hab'.le⟩ ⟨hab'.le, le_rfl⟩
  rw [lVE e hU hx v hab' hJ hfree a a ha ha
    ⟨le_rfl, hab'.le⟩ ⟨le_rfl, hab'.le⟩,
    lVE e hU hx v hab' hJ hfree a b ha hb
      ⟨le_rfl, hab'.le⟩ ⟨hab'.le, le_rfl⟩]
  have hconstant : 2 * (3 * K) = 6 * K := by ring
  simpa only [div_one, add_sub_add_left_eq_sub,
    abs_of_nonneg (sub_nonneg.mpr hab.le), hconstant] using hbounds
end PoincareMT.Proofs.wI
end
section
noncomputable section
set_option maxSynthPendingDepth 16
open Filter
open scoped ContDiff Topology
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Z" => ahr.smulRight ahr
def c3p (phi : E → E) (A : E → aaT 3) :
    E → aaT 3 := fun x =>
  (A (phi x)).bilinearComp (fderiv ℝ phi x) (fderiv ℝ phi x)
theorem yqf {phi : E → E} {A : E → aaT 3}
    {x : E} (hA : Ql ℝ ∞ A (phi x)) (jw : Ql ℝ ∞ phi x) :
    Ql ℝ ∞ (c3p phi A) x := by
  have hc := hA.comp x jw
  have hd := jw.fderiv_right (m := ∞) (by simp)
  have hf : Qs ℝ ∞ (fun B : aaT 3 => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  unfold c3p ContinuousLinearMap.bilinearComp
  exact hf.contDiffAt.comp x
    ((hf.contDiffAt.comp x (hc.clm_comp hd)).clm_comp hd)
theorem a9m.p0M {ι : Type*} {l : Filter ι}
    {A : ι → E → aaT 3} {s0 : ℝ} (hs0 : s0 < 1)
    (h : a9m A (fun _ => 0) (apG s0) 0 l)
    (hs : ∀ i, Ql ℝ ∞ (A i) 0) (hi : ∀ i, (A i 0).IsInvertible) :
    aSW (fun i x => bGa (aaI.aax (A i) x) -
      (1 / 2 : ℝ) • (asv x - Z)) (fun _ => 0) l := by
  let R : E → aaT 3 := fun x => (1 / 2 : ℝ) • (asv x - Z)
  have hR : Qs ℝ ∞ R :=
    (cmW.sub contDiff_const).const_smul _
  have he : bGa ∘ aaI.aax (apG s0) = R :=
    funext (ypD hs0)
  have hconv := h.e4 hs (b2f s0).contDiffAt hi
    (fo1 hs0 0)
  rw [he] at hconv
  exact hconv.yqg (fun _ => tendsto_const_nhds)
    (fun i => (fUH (hi i)).comp 0 (c2A (hs i)))
    (fun _ => hR.contDiffAt)
set_option maxHeartbeats 800000 in
theorem yqh {ι : Type*} {l : Filter ι}
    {A C D : ι → E → aaT 3} {phi : ι → E → E}
    {r s t tau : ι → ℝ} {s0 : ℝ} (hs0 : s0 < 1)
    (hAs : ∀ i, Ql ℝ ∞ (A i) 0) (hCs : ∀ i, Ql ℝ ∞ (C i) 0)
    (hDs : ∀ i, Ql ℝ ∞ (D i) 0) (bK0 : ∀ i, Ql ℝ ∞ (phi i) 0)
    (aW0 : ∀ i, phi i 0 = 0)
    (hAi : ∀ i, (A i 0).IsInvertible) (hCi : ∀ i, (C i 0).IsInvertible)
    (hA : a9m A (fun _ => 0) (apG s0) 0 l)
    (hC : a9m C (fun _ => 0) (apG 0) 0 l)
    (hE : aSW (fun i x => A i x - apG (s i) x)
      (fun _ => 0) l)
    (hH : aSW (fun i x => C i x - apG 0 x)
      (fun _ => 0) l)
    (hK : aSW (fun i x => D i x - apG (tau i) x)
      (fun _ => 0) l)
    (jw : ∀ m, blq m phi (fun _ => 0) l)
    (hr : l.IsBoundedUnder (· ≤ ·) (fun i => ‖r i‖))
    (hts : l.IsBoundedUnder (· ≤ ·) (fun i => ‖t i - s i‖))
    (kB : ∀ i, r i * tau i = t i - s i)
    (d7 : ∀ i, A i =ᶠ[𝓝 (0 : E)]
      fun x => r i • c3p (phi i) (C i) x)
    (asq : ∀ i, (fun x => bGa (aax (A i) x)) =ᶠ[𝓝 (0 : E)]
      c3p (phi i) (fun x => bGa (aax (C i) x))) :
    aSW (fun i x => r i • c3p (phi i) (D i) x -
      apG (t i) x) (fun _ => 0) l := by
  let R : E → aaT 3 := fun x => (1 / 2 : ℝ) • (asv x - Z)
  let S : E → aaT 3 := fun x => Z - asv x
  let RA := fun i x => bGa (aax (A i) x)
  let RC := fun i x => bGa (aax (C i) x)
  have hRs : Qs ℝ ∞ R :=
    (cmW.sub contDiff_const).const_smul _
  have hSs : Qs ℝ ∞ S := contDiff_const.sub cmW
  have p0N (i : ι) : Ql ℝ ∞ (RA i) 0 :=
    (fUH (hAi i)).comp 0 (c2A (hAs i))
  have maw (i : ι) : Ql ℝ ∞ (RC i) 0 :=
    (fUH (hCi i)).comp 0 (c2A (hCs i))
  have hpull {F : ι → E → aaT 3}
      (hF : aSW F (fun _ => 0) l)
      (hFs : ∀ i, Ql ℝ ∞ (F i) 0) :
      aSW (fun i => c3p (phi i) (F i)) (fun _ => 0) l := by
    apply aSW.lnR ?_ jw ?_ bK0
    · simpa only [aW0] using hF
    · intro i
      simpa only [aW0] using hFs i
  have eyr {F : E → aaT 3} (i : ι) (hF : Ql ℝ ∞ F 0) :
      Ql ℝ ∞ (c3p (phi i) F) 0 :=
    yqf (by simpa only [aW0] using hF) (bK0 i)
  have hRA : aSW (fun i x => RA i x - R x) (fun _ => 0) l :=
    hA.p0M hs0 hAs hAi
  have hRC : aSW (fun i x => RC i x - R x) (fun _ => 0) l :=
    hC.p0M (by norm_num) hCs hCi
  have yqi := hpull hRC (fun i => (maw i).sub hRs.contDiffAt)
  have hdiff := yqi.sub hRA
    (fun i => eyr i ((maw i).sub hRs.contDiffAt))
    (fun i => (p0N i).sub hRs.contDiffAt)
  have yqj (i : ι) := (eyr i ((maw i).sub hRs.contDiffAt)).sub
    ((p0N i).sub hRs.contDiffAt)
  have htwo : l.IsBoundedUnder (· ≤ ·) (fun _ : ι => ‖(2 : ℝ)‖) :=
    tendsto_const_nhds.isBoundedUnder_le
  have hS : aSW (fun i x => c3p (phi i) S x - S x)
      (fun _ => 0) l := by
    apply (hdiff.smul htwo yqj).congr
    intro i
    filter_upwards [asq i] with x hx
    ext v w
    have he := congrArg (fun B : aaT 3 => B v w) hx
    simp only [c3p, ContinuousLinearMap.bilinearComp_apply,
      sub_apply, smul_apply, smul_eq_mul, RA, RC, R, S] at he ⊢
    linear_combination -2 * he
  have p0O (i : ι) := (eyr i hSs.contDiffAt).sub hSs.contDiffAt
  have hEp (i : ι) := (hAs i).sub (b2f (s i)).contDiffAt
  have hHp (i : ι) := (hCs i).sub (b2f 0).contDiffAt
  have hKp (i : ι) := (hDs i).sub (b2f (tau i)).contDiffAt
  have hRH := (hpull hH hHp).smul hr (fun i => eyr i (hHp i))
  have hRK := (hpull hK hKp).smul hr (fun i => eyr i (hKp i))
  have hST := hS.smul hts p0O
  have fO := hE.sub hRH hEp (fun i => (eyr i (hHp i)).const_smul (r i))
  have gCe (i : ι) := ((hEp i).sub ((eyr i (hHp i)).const_smul (r i))).add
    ((eyr i (hKp i)).const_smul (r i))
  have kJ := fO.add hRK
    (fun i => (hEp i).sub ((eyr i (hHp i)).const_smul (r i)))
    (fun i => (eyr i (hKp i)).const_smul (r i))
  apply (kJ.add hST gCe (fun i => (p0O i).const_smul (t i - s i))).congr
  intro i
  filter_upwards [d7 i] with x hx
  ext v w
  have he := congrArg (fun B : aaT 3 => B v w) hx
  simp only [c3p, ContinuousLinearMap.bilinearComp_apply,
    apG, sub_apply, add_apply, smul_apply, smul_eq_mul, S] at he ⊢
  linear_combination he +
    (asv (phi i x) (fderiv ℝ (phi i) x v) (fderiv ℝ (phi i) x w) -
      Z (fderiv ℝ (phi i) x v) (fderiv ℝ (phi i) x w)) * kB i
end PoincareMT.M45
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
local notation "M08.scalarCurvature_abs_le_tensorNorm" => PoincareMT.acL.scalarCurvature_abs_le_tensorNorm
local notation "M13.homothety_ball_image" => PoincareMT.Homothety.homothety_ball_image
local notation "M13.homothety_volume_image" => PoincareMT.Homothety.homothety_volume_image
namespace PoincareMT.M45
theorem p1i (F : kW.{u})
    (hunique : cIT 3 (F.slice 0).carrier)
    (G : bY 3 (F.slice 0).carrier (Icc 0 (1 / 16 : ℝ)))
    (hG : G.metric 0 = F.metric 0) {b : ℝ} (hb : b ≤ 1 / 16)
    (S : az4 F.slice F.metric 0 b) :
    EqOn S.flow.metric G.metric (Icc 0 b) := by
  have heq := hunique (Icc 0 b) (Icc 0 (1 / 16 : ℝ)) S.flow G
    ⟨⟨le_rfl, S.ordered.le⟩, fun _ ht => ht.1⟩
    ⟨by norm_num, fun _ ht => ht.1⟩
    ((rH.pqQ F S).trans hG.symm)
  intro t ht
  exact heq ⟨ht, ht.1, ht.2.trans hb⟩
theorem yrO (F : kW.{u})
    (hunique : cIT 3 (F.slice 0).carrier)
    (G : bY 3 (F.slice 0).carrier (Icc 0 (1 / 16 : ℝ)))
    (hG : G.metric 0 = F.metric 0) {b : ℝ} (hb : b ≤ 1 / 16)
    (S : az4 F.slice F.metric 0 b) (t : Icc 0 b)
    (x : (F.slice 0).carrier) :
    (F.connection t.1).iQ (S.identify t x) =
      (G.connection t.1).iQ x := by
  have aeF := M13.b4W
    (S.flow.metric t.1) (F.metric t.1) (S.identify t) 1 zero_lt_one
    (rH.ebh F S t)
    (S.flow.connection t.1) (F.connection t.1) x
  simpa only [div_one,
    iBG (S.flow.connection t.1) (G.connection t.1)
      (p1i F hunique G hG hb S t.2)] using aeF
theorem yrP (F : kW.{u})
    (hunique : cIT 3 (F.slice 0).carrier)
    (G : bY 3 (F.slice 0).carrier (Icc 0 (1 / 16 : ℝ)))
    (hG : G.metric 0 = F.metric 0) {b : ℝ} (hb : b ≤ 1 / 16)
    (S : az4 F.slice F.metric 0 b) (t : Icc 0 b)
    (x : (F.slice 0).carrier) (r : ℝ) :
    m7 (F.metric t.1) ((F.metric t.1).ball (S.identify t x) r) =
      m7 (G.metric t.1) ((G.metric t.1).ball x r) := by
  have hhom := rH.ebh F S t
  have hball := M13.homothety_ball_image (S.flow.metric t.1) (F.metric t.1)
    (S.identify t) 1 zero_lt_one hhom x r
  have z9 := M13.homothety_volume_image (S.flow.metric t.1) (F.metric t.1)
    (S.identify t) 1 zero_lt_one hhom ((S.flow.metric t.1).ball x r)
  have jg : Real.rpow 1 (((3 : ℕ) : ℝ) / 2) = 1 := Real.one_rpow _
  rw [hball] at z9
  rw [jg, ENNReal.ofReal_one, one_mul] at z9
  simpa only [Real.sqrt_one, one_mul,
    p1i F hunique G hG hb S t.2] using z9
theorem yrQ
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    (h : D.iQ x ≤ 2) : |D.aF x| ≤ 18 := by
  have hs := M08.scalarCurvature_abs_le_tensorNorm D x
  norm_num at hs
  linarith
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 16
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
open rH aaI
noncomputable local instance afmF :
    Qj (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmG :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afmH :
    Qj (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afmI :
    Qm ℝ (afh 3) := Prod.normedSpace
noncomputable local instance afmJ :
    Qj (Fin 3 → afh 3) := Pi.normedAddCommGroup
noncomputable local instance marginJetArrayNormedSpace :
    Qm ℝ (Fin 3 → afh 3) := Pi.normedSpace
noncomputable local instance marginFourJetNormedGroup :
    Qj (byL 3) := Prod.normedAddCommGroup
noncomputable local instance marginFourJetNormedSpace :
    Qm ℝ (byL 3) := Prod.normedSpace
def mam : Set (byL 3) :=
  {J | J.1.1.IsInvertible ∧ (1 / 4 : ℝ) < aFc J.1 ∧
    |eTC J| < (1 / 100 : ℝ)}
theorem ypj : IsOpen mam := by
  rw [isOpen_iff_mem_nhds]
  intro J hJ
  have hinv := ((ebl 3).preimage continuous_fst).mem_nhds hJ.1
  have hscalar := ((ctD hJ.1).continuousAt.comp
    continuousAt_fst).eventually (lt_mem_nhds hJ.2.1)
  have ab7 := (ppk hJ.1).abs.eventually
    (gt_mem_nhds hJ.2.2)
  filter_upwards [hinv, hscalar, ab7] with J' hI hS hL
  exact ⟨hI, hS, hL⟩
theorem ypk {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    a6Y (apG t) 0 ∈ mam := by
  have htone : t < 1 := lt_of_le_of_lt ht.2 (by norm_num)
  refine ⟨fo1 htone 0, ?_, ?_⟩
  · change (1 / 4 : ℝ) < aFc (aax (apG t) 0)
    rw [mao htone, inv_eq_one_div]
    apply (lt_div_iff₀ (sub_pos.mpr htone)).2
    linarith [ht.1]
  · rw [ypl htone]
    norm_num
set_option synthInstance.maxHeartbeats 400000 in
theorem ypm :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t ∈ Icc (-1 : ℝ) 0, ∀ J : byL 3,
      ‖J - a6Y (apG t) 0‖ ≤ delta →
        J.1.1.IsInvertible ∧ (1 / 4 : ℝ) < aFc J.1 ∧
          |eTC J| < (1 / 100 : ℝ) := by
  let K : Set (byL 3) :=
    (fun t => a6Y (apG t) 0) '' Icc (-1 : ℝ) 0
  have hK : Qn K := isCompact_Icc.image (ypn 0)
  have hsub : K ⊆ mam := by
    rintro _ ⟨t, ht, rfl⟩
    exact ypk ht
  obtain ⟨delta, hdelta, lU⟩ :=
    hK.exists_cthickening_subset_open ypj hsub
  refine ⟨delta, hdelta, ?_⟩
  intro t ht J iJ
  apply lU
  exact Metric.mem_cthickening_of_dist_le J
    (a6Y (apG t) 0) delta K ⟨t, ht, rfl⟩
    (by simpa only [dist_eq_norm] using iJ)
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
open aaI aaI.Bootstrap
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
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
    (eUe g0 (isCompact_singleton (x := x)))] with k hk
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
    (eUe g0 (isCompact_singleton (x := x)))] with k hk
  exact yA _ ((A.ebO (G.subsequence k)).contDiffAt
    ((isOpen_Ioo.prod (dUg g0 (G.subsequence k))).mem_nhds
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
    (eUe g0 (isCompact_singleton (x := x)))] with k hk
  exact (A.ebM (G.subsequence k) ht
    (hk (mem_singleton x))).symm
end PoincareMT.nD.bAX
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
theorem isQ :
    Qq ℝ ∞ G.aHv (Ioo 0 A.time ×ˢ univ) := by
  apply G.smooth.congr
  intro p hp
  exact G.ebL hp.1 p.2
theorem lP4 (t : ℝ) :
    Qs ℝ ∞ (fun x => G.aHv (t, x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases ht : t ∈ Ioo 0 A.time
  · have h := (G.smooth.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    simpa only [aHv, ht, if_true, Function.comp_def, id_eq] using h
  · simpa only [aHv, ht, if_false] using
      aEB.afL x
set_option synthInstance.maxHeartbeats 400000 in
theorem isR (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x : cZ) :
    ah6 m G.aHv (t, x) = ah6 m G.coefficients (t, x) := by
  funext j
  exact G.eUb j ht x
set_option synthInstance.maxHeartbeats 400000 in
theorem isS (P : kD.{0})
    (t : ℝ) (x : cZ) :
    ah6 2 G.aHv (t, x) ∈ boI 3 := by
  by_cases ht : t ∈ Ioo 0 A.time
  · rw [G.isR 2 ht]
    exact G.dp4 P ht x
  · change ((aEy 3 (ah6 2 G.aHv (t, x))).1).IsInvertible
    rw [aRi]
    change (G.aHv (t, x)).IsInvertible
    simp only [aHv, ht, if_false]
    convert! aEB.akx x
set_option synthInstance.maxHeartbeats 400000 in
theorem isT (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    deriv (fun s => G.aHv (s, x)) t =
      a0J 3 (ah6 2 G.aHv (t, x)) := by
  have heq : (fun s => G.aHv (s, x)) =ᶠ[𝓝 t]
      (fun s => G.coefficients (s, x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact G.ebL hs x
  rw [heq.deriv_eq, G.isR 2 ht]
  exact G.ebM P ht x
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem isU (P : kD.{0}) :
    Qq ℝ ∞ G.aHv (Ico 0 A.time ×ˢ univ) :=
  lN0
    (bAv 3) (bIO 3)
    G.isQ (G.isV P)
    (fun p _ => G.isS P p.1 p.2)
    (fun p hp => G.isT P hp.1 p.2)
set_option synthInstance.maxHeartbeats 400000 in
theorem lP5 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    HasDerivWithinAt (fun s => G.aHv (s, x))
      (a0J 3 (ah6 2 G.aHv (t, x))) (Ico 0 A.time) t :=
  lN1
    (p := (t, x))
    (bAv 3) (bIO 3)
    G.isQ (G.isV P)
    (fun p _ => G.isS P p.1 p.2)
    (fun p hp => G.isT P hp.1 p.2) ⟨ht, mem_univ x⟩
end PoincareMT.nD.bGf
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.byP
open aaI aaI.Bootstrap
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S) (P : kD.{0})
  (E0 : aHV g0) {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
noncomputable def gF7 (t : ℝ) :
    Σ g : RiemannianMetric 3 cZ, aO g :=
  if t < S then ⟨F.flow.metric t, F.flow.connection t⟩ else
    let g := L.metric P E0 hS hSF hB kL
    ⟨g, g.a6k⟩
noncomputable def dqd (t : ℝ) : RiemannianMetric 3 cZ :=
  (L.gF7 P E0 hS hSF hB kL t).1
noncomputable def gF8 (t : ℝ) :
    aO (L.dqd P E0 hS hSF hB kL t) :=
  (L.gF7 P E0 hS hSF hB kL t).2
theorem lP3 {t : ℝ} (ht : t < S) :
    L.gF7 P E0 hS hSF hB kL t =
      ⟨F.flow.metric t, F.flow.connection t⟩ := by
  simp only [gF7, ht, if_true]
theorem isY {t : ℝ} (ht : t < S) :
    L.dqd P E0 hS hSF hB kL t = F.flow.metric t := by
  simp only [dqd, L.lP3 P E0 hS hSF hB kL ht]
theorem pwH :
    L.dqd P E0 hS hSF hB kL S = L.metric P E0 hS hSF hB kL := by
  simp only [dqd, gF7, lt_self_iff_false, if_false]
theorem lQc (t : ℝ) :
    (L.dqd P E0 hS hSF hB kL t).jd =
      fun x => L.aHv (t, x) := by
  by_cases ht : t < S
  · rw [L.isY P E0 hS hSF hB kL ht]
    funext x
    exact (L.pwN ht x).symm
  · simp only [dqd, gF7, ht, if_false]
    rw [L.dnv]
    funext x
    exact (L.wZX (not_lt.mp ht) x).symm
theorem wZY :
    RiemannianMetric.ahF (L.dqd P E0 hS hSF hB kL) (Icc 0 S) := by
  apply RiemannianMetric.evC (fun _ _ => rfl)
    (L.dqd P E0 hS hSF hB kL) L.aHv
  · have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × cZ) ∞
        (fun p : ℝ × cZ => (p.1, p.2)) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact (L.isU P E0 hS hSF hB kL).contMDiffOn.comp
      hmap.contMDiffOn (fun _ hp => hp)
  · intro t _ht x u v
    exact congrArg (fun A => A x u v) (L.lQc P E0 hS hSF hB kL t)
set_option synthInstance.maxHeartbeats 400000 in
theorem wZZ {t : ℝ} (ht : t ∈ Ioc 0 S) (x u v : cZ) :
    HasDerivWithinAt (fun s => (L.dqd P E0 hS hSF hB kL s).inner x u v)
      (-2 * (L.gF8 P E0 hS hSF hB kL t).e4 x u v) (Ioc 0 S) t := by
  have h := ((L.wZ0 P E0 hS hSF hB kL ht x).clm_apply
    (hasDerivWithinAt_const t (Ioc 0 S) u)).clm_apply
      (hasDerivWithinAt_const t (Ioc 0 S) v)
  have hop : a0J 3 (ah6 2 L.aHv (t, x)) u v =
      -2 * (L.gF8 P E0 hS hSF hB kL t).e4 x u v := by
    rw [a0J, Function.comp_apply, aRi,
      ← L.lQc P E0 hS hSF hB kL t]
    exact jPw
      (L.gF8 P E0 hS hSF hB kL t) x u v
  have d6f : (fun s => (L.dqd P E0 hS hSF hB kL s).inner x u v) =
      (fun s => L.aHv (s, x) u v) :=
    funext (fun s => congrArg (fun A => A x u v)
      (L.lQc P E0 hS hSF hB kL s))
  rw [d6f]
  simpa only [map_zero, add_zero, zero_add, hop] using h
theorem wZ1 {t : ℝ} (ht : t ∈ Icc 0 S) (x u v : cZ) :
    HasDerivWithinAt (fun s => (L.dqd P E0 hS hSF hB kL s).inner x u v)
      (-2 * (L.gF8 P E0 hS hSF hB kL t).e4 x u v) (Icc 0 S) t := by
  by_cases hlt : t < S
  · have iJ : Iio S ∈ 𝓝[Icc 0 S] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
    have hdom : Ico 0 F.lifetime ∈ 𝓝[Icc 0 S] t := by
      filter_upwards [self_mem_nhdsWithin, iJ] with s hs hsS
      exact ⟨hs.1, hsS.trans_le hSF⟩
    rw [dUb (L.isY P E0 hS hSF hB kL hlt)
      (L.gF8 P E0 hS hSF hB kL t) (F.flow.connection t)]
    have hd := (F.flow.equation t ⟨ht.1, hlt.trans_le hSF⟩ x u v).mono_of_mem_nhdsWithin hdom
    apply hd.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [iJ] with s hs
    rw [L.isY P E0 hS hSF hB kL hs]
  · have hpos : 0 < t := hS.trans_le (not_lt.mp hlt)
    have iJ : Ioi 0 ∈ 𝓝[Icc 0 S] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)
    have hdom : Ioc 0 S ∈ 𝓝[Icc 0 S] t := by
      filter_upwards [self_mem_nhdsWithin, iJ] with s hs agR
      exact ⟨agR, hs.2⟩
    have hd := L.wZZ P E0 hS hSF hB kL ⟨hpos, ht.2⟩ x u v
    exact hd.mono_of_mem_nhdsWithin hdom
noncomputable def fl9 : bY 3 cZ (Icc 0 S) where
  metric := L.dqd P E0 hS hSF hB kL
  connection := L.gF8 P E0 hS hSF hB kL
  interval := ordConnected_Icc
  nontrivial := ⟨0, ⟨le_rfl, hS.le⟩, S, ⟨hS.le, le_rfl⟩, hS.ne⟩
  smooth := L.wZY P E0 hS hSF hB kL
  equation t ht x u v := L.wZ1 P E0 hS hSF hB kL (t := t) ht x u v
end PoincareMT.nD.byP
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
variable {n dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
noncomputable def gFP
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g0 : RiemannianMetric n U) (_D0 : aO g0)
      (g1 : RiemannianMetric n U) (_D1 : aO g1) (_p : U) (_x : V n),
      (Fin dS × Fin n → ℝ) → FH n → FA n → FS n → FA n := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g0 D0 g1 D1 p x d H A S
  exact gFQ qS
    (g0.c7 (extChartAt (𝓡 n) p).symm x).inverse
    (bXM U hU g0 D0 p x).1.2
    (bMz U hU g1 D1 p x)
    (dcY U hU g1 D1 p x) d H A S
theorem wSP
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g0 : RiemannianMetric n U) (D0 : aO g0)
      (g1 : RiemannianMetric n U) (D1 : aO g1) (p : U) (x : V n), x ∈ U →
      ∀ (R0 R1 : V n → FS n),
        (∀ y ∈ U, raw (R0 y) = bMz U hU g0 D0 p y) →
        (∀ y ∈ U, raw (R1 y) = bMz U hU g1 D1 p y) →
        DifferentiableAt ℝ R0 x → DifferentiableAt ℝ R1 x →
        ContinuousLinearMap.a77 (p := 2) (q := 2)
          (fun j i => dcY U hU g0 D0 p x i j -
            dcY U hU g1 D1 p x i j) =
          gFP U hU qS g0 D0 g1 D1 p x
            (fun beta => fderiv ℝ (fun y => qS (R0 y - R1 y) beta.1) x
              (EuclideanSpace.single beta.2 1))
            (g0.c7 (extChartAt (𝓡 n) p).symm x -
              g1.c7 (extChartAt (𝓡 n) p).symm x)
            (CovariantDerivative.difference D0.connection D1.connection
              ((extChartAt (𝓡 n) p).symm x)) (R0 x - R1 x) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g0 D0 g1 D1 p x hx R0 R1 hR0 hR1 hd0 hd1
  have hxt : x ∈ (extChartAt (𝓡 n) p).target := by
    rw [gFO (𝕜 := ℝ) hU p]
    exact hx
  have hC := wRN qS U hU
    g0 D0 g1 D1 p x hx R0 R1 hR0 hR1 hd0 hd1
  have hf := wSQ qS
    (g0.c7 (extChartAt (𝓡 n) p).symm x)
    (g1.c7 (extChartAt (𝓡 n) p).symm x)
    (g0.aDh p hxt) (g1.aDh p hxt)
    _ _ _ _ _ _ _ hC
  rw [hR1 x hx] at hf
  let L : (Fin n → Fin n → V n) →L[ℝ] FA n :=
    ContinuousLinearMap.a77
  change L ((fun j i => dcY U hU g0 D0 p x i j) -
      (fun j i => dcY U hU g1 D1 p x i j)) = _
  rw [map_sub]
  exact hf
theorem wSR
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g0 : RiemannianMetric n U) (D0 : aO g0)
      (g1 : RiemannianMetric n U) (D1 : aO g1) (p : U) (x : V n), x ∈ U →
      ∀ (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n),
        lOv qS
          (ah6 3 (fun z : ℝ × V n =>
            g0.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x))
          (ah6 3 (fun z : ℝ × V n =>
            g1.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) d H A S =
          gFP U hU qS g0 D0 g1 D1 p x d H A S := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g0 D0 g1 D1 p x hx d H A S
  dsimp only [lOv, gFP]
  rw [flP U hU,
    lNF U hU g0 D0 p x hx,
    lNG U hU g1 D1 p x hx,
    wSS U hU g1 D1 p x hx]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
variable {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
  (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
noncomputable def bP1 :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ}, bY n U J → bY n U J' → U → ℝ → V n → ℝ :=
  letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  fun F F' p t x => b6O qH qA qS
    (F.connection t) (F'.connection t) ((extChartAt (𝓡 n) p).symm x)
theorem lOA :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
      (p : U) (t : ℝ) (x : U),
      bP1 U hU qH qA qS F F' p t x =
        b6O qH qA qS (F.connection t) (F'.connection t) x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' p t x
  dsimp only [bP1]
  rw [show (extChartAt (𝓡 n) p).symm (x : V n) = x from
    flO hU p x]
theorem flS :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
      (p : U) (t : ℝ) (x : V n), 0 ≤ bP1 U hU qH qA qS F F' p t x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' p t x
  exact fVA qH qA qS _ _ _
theorem wTo :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U),
      ContinuousOn (fun z : ℝ × V n => bP1 U hU qH qA qS
        F F' p z.1 z.2) ((J ∩ J') ×ˢ U) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' p
  dsimp only [bP1, b6O]
  obtain ⟨hH, hA, hS⟩ := fVj U hU qH qA qS
    F F' (fun t x => bcE (F.connection t) x)
    (fun t x => bcE (F'.connection t) x)
    (fun t x u v w => cuT (F.connection t) x u v w)
    (fun t x u v w => cuT (F'.connection t) x u v w) p
  have hsq {d : ℕ} (f : ℝ × V n → EuclideanSpace ℝ (Fin d))
      (hf : ContinuousOn f ((J ∩ J') ×ˢ U)) :
      ContinuousOn (fun z => ∑ i, f z i ^ 2) ((J ∩ J') ×ˢ U) :=
    continuousOn_finsetSum _ (fun i _ =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn
        hf).pow 2)
  intro z hz
  exact (((hsq _ hH.continuousOn) z hz).add ((hsq _ hA.continuousOn) z hz)).add
    ((hsq _ hS.continuousOn) z hz)
theorem fVp :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U)
      {t : ℝ}, t ∈ J ∩ J' → ContinuousOn (bP1 U hU qH qA qS F F' p t) U := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' p t ht x hx
  exact (wTo U hU qH qA qS F F' p (t, x) ⟨ht, hx⟩).comp
    (continuous_const.prodMk continuous_id).continuousWithinAt (fun _ hy => ⟨ht, hy⟩)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wO8 {C eta : ℝ}
    (hC : 0 < C) (jh : 0 < eta) :
    ∃ nu : ℝ, 0 < nu ∧
      ∀ {X : Type v} [Qb X]
        [Qc (Qa ℝ (Fin 3)) X] [Qd (𝓡 3) ∞ X]
        (h : RiemannianMetric 3 X) (D : aO h) (f : M → X),
        (∀ x ∈ closure N.j9.carrier,
          |N.j9.scale ^ 2 * N.connection.aF x - 1| ≤
            min (eta / 2) (1 / 10)) →
        (∀ x ∈ N.carrier,
          ‖(D.aF (f x), aje h D (f x),
              D.laplacian D.aF (f x) + 2 * D.z6 (f x)) -
            (N.connection.aF x, aje g N.connection x,
              N.connection.laplacian N.connection.aF x +
                2 * N.connection.z6 x)‖ ≤ nu) →
        (∀ x ∈ N.carrier,
          |D.aF (f x) - N.connection.aF x| ≤ (2 * C)⁻¹) ∧
        (∀ x ∈ N.carrier,
          |aje h D (f x) - aje g N.connection x| ≤ 1) ∧
        (∀ x ∈ N.carrier,
          |(D.laplacian D.aF (f x) + 2 * D.z6 (f x)) -
            (N.connection.laplacian N.connection.aF x +
              2 * N.connection.z6 x)| ≤ 1) ∧
        (∀ x ∈ N.j9.carrier,
          |N.j9.scale ^ 2 * D.aF (f x) - 1| ≤ eta) ∧
        |N.tZ.scale ^ 2 * D.aF (f N.tZ.center) - 1| ≤ eta ∧
        (∀ x ∈ N.aa4,
          (2 * N.j9.scale ^ 2)⁻¹ ≤ D.aF (f x)) := by
  let a := N.j9.scale ^ 2
  let b := N.tZ.scale ^ 2
  have ha : 0 < a := sq_pos_of_pos N.j9.iO
  have hb : 0 < b := sq_pos_of_pos N.tZ.iO
  let nu := min 1 (min (2 * C)⁻¹ (min (eta / (2 * a))
    (min (eta / (2 * b)) (10 * a)⁻¹)))
  have hnu : 0 < nu := by dsimp only [nu]; positivity
  have hn : nu ≤ 1 ∧ nu ≤ (2 * C)⁻¹ ∧ nu ≤ eta / (2 * a) ∧
      nu ≤ eta / (2 * b) ∧ nu ≤ (10 * a)⁻¹ := by
    have h1 := le_min_iff.mp (le_rfl : nu ≤
      min 1 (min (2 * C)⁻¹ (min (eta / (2 * a)) (min (eta / (2 * b)) (10 * a)⁻¹))))
    have h2 := le_min_iff.mp h1.2
    have h3 := le_min_iff.mp h2.2
    have h4 := le_min_iff.mp h3.2
    exact ⟨h1.1, h2.1, h3.1, h4.1, h4.2⟩
  have gFS : a * nu ≤ eta / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * a)).mp hn.2.2.1
    nlinarith
  have wTq : b * nu ≤ eta / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * b)).mp hn.2.2.2.1
    nlinarith
  have wTr : a * nu ≤ 1 / 10 := by
    have h := (le_div_iff₀ (by positivity : 0 < 10 * a)).mp
      (show nu ≤ 1 / (10 * a) by simpa only [one_div] using hn.2.2.2.2)
    nlinarith
  refine ⟨nu, hnu, ?_⟩
  intro X _ _ _ h D f hold aWX
  have zL (x : M) (hx : x ∈ N.carrier) :
      |D.aF (f x) - N.connection.aF x| ≤ nu ∧
      |aje h D (f x) - aje g N.connection x| ≤ nu ∧
      |(D.laplacian D.aF (f x) + 2 * D.z6 (f x)) -
        (N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x)| ≤ nu := by
    simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
      max_le_iff] using aWX x hx
  have aqO (x : M) (hx : x ∈ N.carrier) :
      |a * (D.aF (f x) - N.connection.aF x)| ≤ a * nu := by
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (zL x hx).1 ha.le
  refine ⟨fun x hx => (zL x hx).1.trans hn.2.1,
    fun x hx => (zL x hx).2.1.trans hn.1,
    fun x hx => (zL x hx).2.2.trans hn.1, ?_, ?_, ?_⟩
  · intro x hx
    calc
      _ = |a * (D.aF (f x) - N.connection.aF x) +
          (a * N.connection.aF x - 1)| := congrArg abs (by dsimp [a]; ring)
      _ ≤ |a * (D.aF (f x) - N.connection.aF x)| +
          |a * N.connection.aF x - 1| := abs_add_le _ _
      _ ≤ a * nu + eta / 2 := add_le_add (aqO x (N.aoh hx))
        ((hold x (subset_closure hx)).trans (min_le_left _ _))
      _ ≤ eta := by linarith
  · have hcenter : N.tZ.center ∈ N.aa4 := by
      rw [N.ar5]
      exact N.tZ.aay
    have hnormal := N.tZ.fkm
    rw [N.bq1] at hnormal
    calc
      _ = |b * (D.aF (f N.tZ.center) -
          N.connection.aF N.tZ.center)| := by
        congr 1
        dsimp only [b]
        nlinarith
      _ = b * |D.aF (f N.tZ.center) -
          N.connection.aF N.tZ.center| := by
        rw [abs_mul, abs_of_pos hb]
      _ ≤ b * nu := mul_le_mul_of_nonneg_left
        (zL _ (N.aoY hcenter)).1 hb.le
      _ ≤ eta := wTq.trans (by linarith)
  · intro x hx
    have arW : x ∈ closure N.j9.carrier :=
      (closure_mono (fun _ hy => hy.1)) (N.aUy hx)
    have hsource := (abs_le.mp ((hold x arW).trans (min_le_right _ _))).1
    have htarget := (abs_le.mp ((aqO x (N.aoY hx)).trans wTr)).1
    have nW : (1 / 2 : ℝ) ≤ a * D.aF (f x) := by
      change -(1 / 10 : ℝ) ≤ a * N.connection.aF x - 1 at hsource
      nlinarith
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 2 * N.j9.scale ^ 2)]
    change 1 ≤ D.aF (f x) * (2 * a)
    nlinarith
end PoincareMT.nJ
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
theorem wRy :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') {t : ℝ},
      t ∈ interior J → t ∈ interior J' → ∀ p x : U,
        HasDerivAt (F := FA n)
          (fun s => CovariantDerivative.difference
            (F.connection s).connection (F'.connection s).connection x)
          (ContinuousLinearMap.a77 (p := 2) (q := 2)
            (fun j i => dcY U hU (F.metric t) (F.connection t)
                p (x : V n) i j -
              dcY U hU (F'.metric t) (F'.connection t)
                p (x : V n) i j)) t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' t ht ht' p x
  let L : (Fin n → Fin n → V n) →L[ℝ] FA n :=
    ContinuousLinearMap.a77
  have hd : HasDerivAt (F := Fin n → Fin n → V n)
      (fun s j i => CovariantDerivative.difference
        (F.connection s).connection (F'.connection s).connection x
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
      (fun j i => dcY U hU (F.metric t) (F.connection t)
          p (x : V n) i j -
        dcY U hU (F'.metric t) (F'.connection t)
          p (x : V n) i j) t := by
    apply (hasDerivAt_pi (𝕜 := ℝ) (E' := fun _ : Fin n => Fin n → V n)).mpr
    intro j
    apply (hasDerivAt_pi (𝕜 := ℝ) (E' := fun _ : Fin n => V n)).mpr
    intro i
    exact wRz U hU F F' ht ht' p x i j
  have oq := L.hasFDerivAt.comp_hasDerivAt t hd
  apply oq.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  exact (ContinuousLinearMap.fU2
    (p := 2) (q := 2) (𝕜 := ℝ) (I := Fin n) (J := Fin n) (F := V n)
    (CovariantDerivative.difference (F.connection s).connection
      (F'.connection s).connection x : FA n)).symm
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
set_option maxHeartbeats 2400000 in
theorem wQt
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {φ : V n → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∃ lambda C : ℝ, 0 < lambda ∧ 0 ≤ C ∧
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
          ∀ t ∈ interior (J ∩ J'),
            let B0 := (F.metric t).c7 r
            let B1 := (F'.metric t).c7 r
            (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ M) →
            (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ M) →
            (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
            (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
            (∑ alpha : Fin dS, ∫ x, 2 * φ x ^ 2 * qS (S (t, x)) alpha *
              fderiv ℝ (fun z => qS (S z) alpha) (t, x) (1, 0)) ≤
              C * (∫ x in tsupport φ, (∑ i, qH (H (t, x)) i ^ 2) +
                (∑ i, qA (A (t, x)) i ^ 2) + (∑ i, qS (S (t, x)) i ^ 2)) -
                (5 * lambda / 8) * (∑ alpha : Fin dS, ∫ x, φ x ^ 2 *
                  ∑ j : Fin n, (fderiv ℝ (fun y => qS (S (t, y)) alpha) x
                    (EuclideanSpace.single j 1)) ^ 2) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  classical
  obtain ⟨lambda, CP, aaY, hCP, aCM⟩ :=
    wQu n ha M
  obtain ⟨CF, CW, hCF, hCW, wQv⟩ :=
    wQw qH qA qS ha M
  obtain ⟨CQ, hCQ, aQ9⟩ := wQx qH qS ha M
  let CR := CW / (lambda / 8) + CW + CQ
  have hCR : 0 ≤ CR := by dsimp [CR]; positivity
  obtain ⟨C, hC, hlocal⟩ := wQy
    (I := Fin dS) hU hφ hφc hφU aaY (zero_le_one.trans hCP) hCF hCR
  refine ⟨lambda, C, aaY, hC, ?_⟩
  intro J J' F F' R R' hR hR' p r H A S t ht B0 B1 hj0 hj1 he0 he1
  let G : ℝ × V n → FH n := fun z => (F.metric z.1).inner (r z.2)
  let G' : ℝ × V n → FH n := fun z => (F'.metric z.1).inner (r z.2)
  let bfS := fun z : ℝ × V n => R z.1 (r z.2)
  let aPU := fun z : ℝ × V n => R' z.1 (r z.2)
  let gamma := fun z : ℝ × V n =>
    (bXM U hU (F.metric z.1) (F.connection z.1) p z.2).1.2
  let gamma' := fun z : ℝ × V n =>
    (bXM U hU (F'.metric z.1) (F'.connection z.1) p z.2).1.2
  let kp := fun z : ℝ × V n => fun d l j k m =>
    fderiv ℝ (fun y => raw (aPU (z.1, y)) l j k m) z.2 (EuclideanSpace.single d 1) +
      b2i (gamma' z) d (raw (aPU z)) l j k m
  let vp := fun z : ℝ × V n => fun i l j k m => ∑ d : Fin n,
    EuclideanSpace.proj i ((G' z).inverse (EuclideanSpace.proj d)) * kp z d l j k m
  let jPj := fun z : ℝ × V n => fun beta : Fin dS × Fin n =>
    fderiv ℝ (fun y => qS (S (z.1, y)) beta.1) z.2 (EuclideanSpace.single beta.2 1)
  let asX := fun z : ℝ × V n => ewl
    (G z).inverse (G' z).inverse (gamma z) (raw (aPU z)) (kp z) (H z) (A z) (S z)
  let W := fun z : ℝ × V n => eTV qS
    (G z).inverse (G' z).inverse (gamma z) (raw (aPU z)) (kp z) (vp z)
    (jPj z) (H z) (A z) (S z)
  let Q := fun z : ℝ × V n => cbW qS
    (ewm (G z) (G' z) (bfS z) (aPU z))
  let f := fun alpha : Fin dS => fun x => qS (S (t, x)) alpha
  let Y := fun alpha : Fin dS => fun x i => cbW qS (asX (t, x) i) alpha
  let w := fun alpha : Fin dS => fun x => W (t, x) alpha + Q (t, x) alpha
  let rate := fun alpha : Fin dS => fun x => fderiv ℝ (fun z => qS (S z) alpha) (t, x) (1, 0)
  let rho := fun x => (∑ i, qH (H (t, x)) i ^ 2) +
    (∑ i, qA (A (t, x)) i ^ 2) + (∑ i, qS (S (t, x)) i ^ 2)
  let ac := fun x i j => EuclideanSpace.proj i ((G (t, x)).inverse (EuclideanSpace.proj j))
  have aXY := wQz U hU qS
    F F' R R' hR hR' p t ht
  change (∀ alpha i, ContDiffOn ℝ 1 (fun y => Y alpha y i) U) ∧
    (∀ alpha, ContinuousOn (w alpha) U) ∧
    (∀ alpha, ∀ x ∈ U, rate alpha x =
      (∑ i, fderiv ℝ (fun y => ∑ j, ac y i j *
        fderiv ℝ (f alpha) y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) +
      (∑ i, fderiv ℝ (fun y => Y alpha y i) x (EuclideanSpace.single i 1)) + w alpha x) at aXY
  have sO : ContDiffOn ℝ ∞ (fun x : V n => (t, x)) U :=
    contDiffOn_const.prodMk contDiffOn_id
  have hH : ContDiffOn (F := FH n) ℝ ∞ H ((J ∩ J') ×ˢ U) :=
    ((irK U hU qH F p).mono
      (Set.prod_mono inter_subset_left subset_rfl)).sub
      ((irK U hU qH F' p).mono
        (Set.prod_mono inter_subset_right subset_rfl))
  have hA := lND U hU qA F F' p
  have hS : ContDiffOn (F := FS n) ℝ ∞ S ((J ∩ J') ×ˢ U) :=
    ((gFA U hU qS F R hR p).mono
      (Set.prod_mono inter_subset_left subset_rfl)).sub
      ((gFA U hU qS F' R' hR' p).mono
        (Set.prod_mono inter_subset_right subset_rfl))
  have hsH := hH.comp sO (fun _ hx => ⟨interior_subset ht, hx⟩)
  have hsA := hA.comp sO (fun _ hx => ⟨interior_subset ht, hx⟩)
  have hsS := hS.comp sO (fun _ hx => ⟨interior_subset ht, hx⟩)
  have hhc (i : Fin dH) : ContDiffOn ℝ ∞ (fun x => qH (H (t, x)) i) U :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dH) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (qH.contDiff.comp_contDiffOn hsH)
  have hac (i : Fin dA) : ContDiffOn ℝ ∞ (fun x => qA (A (t, x)) i) U :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dA) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (qA.contDiff.comp_contDiffOn hsA)
  have hsc (i : Fin dS) : ContDiffOn ℝ ∞ (f i) U :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin dS) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (qS.contDiff.comp_contDiffOn hsS)
  have jD : ContinuousOn rho U :=
    ((continuousOn_finsetSum _ (fun i _ => (hhc i).continuousOn.pow 2)).add
      (continuousOn_finsetSum _ (fun i _ => (hac i).continuousOn.pow 2))).add
      (continuousOn_finsetSum _ (fun i _ => (hsc i).continuousOn.pow 2))
  have wQA (i j : Fin n) : ContDiffOn ℝ 1 (fun x => ac x i j) U :=
    ((wQB U hU qH F p i j).comp sO
      (fun _ hx => ⟨(interior_subset ht).1, hx⟩)).of_le (by simp)
  have hG (x : V n) (hx : x ∈ U) : G (t, x) = B0 x :=
    gFz U hU (F.metric t) p x hx
  have hG' (x : V n) (hx : x ∈ U) : G' (t, x) = B1 x :=
    gFz U hU (F'.metric t) p x hx
  have hpb (x : V n) (hx : x ∈ tsupport φ) := aCM U hU inferInstance
    (F.metric t) (F.connection t) p x (hφU hx) (hj0 x hx) (he0 x hx)
  have hell (x : V n) (hx : x ∈ tsupport φ) (z : Fin n → ℝ) :
      lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, ac x i j * z i * z j := by
    simpa only [ac, hG x (hφU hx)] using (hpb x hx).2 z
  have hab (x : V n) (hx : x ∈ tsupport φ) (i j : Fin n) : |ac x i j| ≤ CP := by
    simpa only [ac, hG x (hφU hx)] using (hpb x hx).1 i j
  have z8 (x : V n) : raw (aPU (t, x)) =
      bMz U hU (F'.metric t) (F'.connection t) p x :=
    jPk U hU F' R' hR' p t x
  have hkp (x : V n) : kp (t, x) =
      dUa U hU (F'.metric t) (F'.connection t) p x := by
    dsimp only [kp, dUa]
    simp only [z8, gamma']
  have hvp (x : V n) (hx : x ∈ U) : vp (t, x) =
      irJ U hU (F'.metric t) (F'.connection t) p x := by
    dsimp only [vp, irJ]
    rw [hG' x hx, hkp x]
  have aqc (x : V n) (hx : x ∈ U) : asX (t, x) =
      irH U hU (F.metric t) (F.connection t)
        (F'.metric t) (F'.connection t) p x (H (t, x)) (A (t, x)) (S (t, x)) := by
    dsimp only [asX, irH]
    rw [hG x hx, hG' x hx, z8 x, hkp x]
  have hW (x : V n) (hx : x ∈ U) : W (t, x) =
      irI U hU qS (F.metric t) (F.connection t)
        (F'.metric t) (F'.connection t) p x (jPj (t, x)) (H (t, x)) (A (t, x)) (S (t, x)) := by
    dsimp only [W, irI]
    rw [hG x hx, hG' x hx, z8 x, hkp x, hvp x hx]
  have hfb (x : V n) (hx : x ∈ tsupport φ) := wQv U hU inferInstance
    (F.metric t) (F.connection t) (F'.metric t) (F'.connection t) p x (hφU hx)
    (hj0 x hx) (hj1 x hx) (he0 x hx) (he1 x hx)
  have hYs (x : V n) (hx : x ∈ tsupport φ) : (∑ alpha, ∑ i, Y alpha x i ^ 2) ≤ CF * rho x := by
    simpa only [Y, aqc x (hφU hx), rho] using
      (hfb x hx).1 (H (t, x)) (A (t, x)) (S (t, x))
  have hWs (x : V n) (hx : x ∈ tsupport φ) : (∑ alpha, 2 * f alpha x * w alpha x) ≤
      lambda / 8 * (∑ alpha, ∑ j, (fderiv ℝ (f alpha) x (EuclideanSpace.single j 1)) ^ 2) +
        CR * rho x := by
    have hw := (hfb x hx).2 (jPj (t, x)) (H (t, x)) (A (t, x)) (S (t, x))
      (lambda / 8) (by positivity)
    rw [← hW x (hφU hx)] at hw
    have hq := aQ9 U hU inferInstance (F.metric t) (F.connection t)
      (F'.metric t) (F'.connection t) p x (hφU hx)
      (hj0 x hx) (hj1 x hx) (he0 x hx) (he1 x hx) (bfS (t, x)) (aPU (t, x))
      (jPk U hU F R hR p t x) (z8 x)
    have hg0 := hG x (hφU hx)
    have hg1 := hG' x (hφU hx)
    dsimp only [B0, r] at hg0
    dsimp only [B1, r] at hg1
    rw [← hg0, ← hg1] at hq
    have hq' : (∑ alpha, 2 * f alpha x * Q (t, x) alpha) ≤ CQ * rho x := by
      apply hq.trans
      apply mul_le_mul_of_nonneg_left _ hCQ
      have hn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (qA (A (t, x)) i))
      change (∑ i, qH (H (t, x)) i ^ 2) + (∑ i, qS (S (t, x)) i ^ 2) ≤ rho x
      dsimp only [rho]
      linarith
    have hsum := add_le_add hw hq'
    convert hsum using 1
    · rfl
    · simp only [f, w, mul_add, Finset.sum_add_distrib]
    · simp only [rho, f, jPj, CR, Fintype.sum_prod_type]
      ring
  have hfs (x : V n) (_hx : x ∈ tsupport φ) : (∑ i, f i x ^ 2) ≤ rho x := by
    exact le_add_of_nonneg_left (add_nonneg
      (Finset.sum_nonneg (fun i _ => sq_nonneg (qH (H (t, x)) i)))
      (Finset.sum_nonneg (fun i _ => sq_nonneg (qA (A (t, x)) i))))
  have hf2 (i : Fin dS) : ContDiffOn ℝ 2 (f i) U := (hsc i).of_le (by decide)
  have hb := hlocal ac wQA hell hab f hf2 Y aXY.1
    (lambda / 8) w rate aXY.2.1 rho jD
    (fun x _ => by dsimp [rho]; positivity) hfs hYs hWs aXY.2.2
  have hcoef : 3 * lambda / 4 - lambda / 8 = 5 * lambda / 8 := by ring
  simpa only [f, rate, rho, hcoef] using hb
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
variable {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
  (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
  {φ : V n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
  (hφU : tsupport φ ⊆ U)
include hφ hφc hφU
theorem ps7 :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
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
        ∀ t ∈ interior (J ∩ J'),
          HasDerivAt (fun s =>
            (∑ i, ∫ x, (φ x * qH (H (s, x)) i) ^ 2) +
            (∑ i, ∫ x, (φ x * qA (A (s, x)) i) ^ 2) +
            (∑ i, ∫ x, (φ x * qS (S (s, x)) i) ^ 2))
            ((∑ i, ∫ x, 2 * φ x ^ 2 * qH (H (t, x)) i *
              fderiv ℝ (fun z => qH (H z) i) (t, x) (1, 0)) +
            (∑ i, ∫ x, 2 * φ x ^ 2 * qA (A (t, x)) i *
              fderiv ℝ (fun z => qA (A z) i) (t, x) (1, 0)) +
            (∑ i, ∫ x, 2 * φ x ^ 2 * qS (S (t, x)) i *
              fderiv ℝ (fun z => qS (S z) i) (t, x) (1, 0))) t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' R R' hR hR' p r H A S t ht
  obtain ⟨hsH, hsA, hsS⟩ := fVj U hU
    qH qA qS F F' R R' hR hR' p
  have hd {d : ℕ} (C : ℝ × V n → EuclideanSpace ℝ (Fin d))
      (hC : ContDiffOn ℝ ∞ C ((J ∩ J') ×ˢ U)) :
      HasDerivAt (fun s => ∑ i, ∫ x, (φ x * C (s, x) i) ^ 2)
        (∑ i, ∫ x, 2 * φ x ^ 2 * C (t, x) i *
          fderiv ℝ (fun z => C z i) (t, x) (1, 0)) t := by
    exact wQn isOpen_interior hU
      ((hC.mono (Set.prod_mono interior_subset subset_rfl)).of_le (by decide)) hφ hφc hφU ht
  exact ((hd _ hsH).add (hd _ hsA)).add (hd _ hsS)
theorem wQo :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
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
        ∀ K : Set ℝ, IsCompact K → K ⊆ J ∩ J' →
          ContinuousOn (fun s =>
            (∑ i, ∫ x, (φ x * qH (H (s, x)) i) ^ 2) +
            (∑ i, ∫ x, (φ x * qA (A (s, x)) i) ^ 2) +
            (∑ i, ∫ x, (φ x * qS (S (s, x)) i) ^ 2)) K := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' R R' hR hR' p r H A S K hK hKJ
  obtain ⟨hsH, hsA, hsS⟩ := fVj U hU
    qH qA qS F F' R R' hR hR' p
  have hc {d : ℕ} (C : ℝ × V n → EuclideanSpace ℝ (Fin d))
      (hC : ContDiffOn ℝ ∞ C ((J ∩ J') ×ˢ U)) :
      ContinuousOn (fun s => ∑ i, ∫ x, (φ x * C (s, x) i) ^ 2) K := by
    exact wQp hK hU
      (hC.continuousOn.mono (Set.prod_mono hKJ subset_rfl)) hφ hφc hφU
  intro s hs
  exact ((hc _ hsH s hs).add (hc _ hsA s hs)).add (hc _ hsS s hs)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.nD
section wN3
variable {g0 : k5} (F : anL g0)
  (P : byI)
  (R : asF F.base.flow.metric (aST F.base))
local notation "G" => aza
  (I := aST F.base) (F := F.base.flow) R
include P
private theorem wN4 (E0 : aHV g0)
    (H : cSS F) {oB epsilon c A : ℝ}
    (long : eTw.{0} oB) (hepsilon : 0 < epsilon)
    (aQs : epsilon ≤ oB) (hc : 0 < c) (hA : 0 < A)
    (adX : ∀ (p : ℕ → (G).point) (hp : ∀ k, 0 < (G).scalar (p k))
      (hd : Tendsto (fun k => (G).scalar (p k)) atTop atTop)
      (C : ab9
        (bo4 (G) p hp hd) (acV ⊤))
      (_K : cS4 C.limit H.kappa),
      ∀ᶠ k : ℕ in atTop, dT3 (G) epsilon c A (p (C.subsequence k))) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ p : (G).point,
      Q ≤ (G).scalar p → dT3 (G) epsilon c A p := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hd, r0, _, hbad, ⟨D⟩⟩ := wN5 F P R E0 H
    long hepsilon aQs hc hA h
  obtain ⟨K⟩ := D.fU1 rfl
  obtain ⟨k, hk⟩ := (adX p hp hd D.convergence K).exists
  exact hbad (D.convergence.subsequence k) hk
end wN3
theorem wNJ
    (P : byI) :
    ∃ A : ℝ, 0 < A ∧ ∀ {g0 : k5} (F : anL g0)
      (R : asF F.base.flow.metric (aST F.base))
      (_E0 : aHV g0) (H : cSS F)
      {oB epsilon c : ℝ},
      let G := aza
        (I := aST F.base) (F := F.base.flow) R
      eTw.{0} oB → 0 < epsilon → epsilon ≤ oB → 0 < c →
      (∀ (p : ℕ → G.point) (hp : ∀ k, 0 < G.scalar (p k))
        (hd : Tendsto (fun k => G.scalar (p k)) atTop atTop)
        (C : ab9
          (bo4 G p hp hd) (acV ⊤))
        (_K : cS4 C.limit H.kappa),
        ∀ᶠ k : ℕ in atTop, Nonempty (aRg (F := G)
          (p (C.subsequence k)).1 (p (C.subsequence k)).2 epsilon c)) →
      ∃ Q : ℝ, 0 < Q ∧ ∀ p : G.point, Q ≤ G.scalar p → dT3 G epsilon c A p := by
  obtain ⟨A, hA, hbound⟩ := wN6 P.lKH
  refine ⟨A, hA, ?_⟩
  intro g0 F R E0 H oB epsilon c G long hepsilon aQs hc ae8
  apply wN4 F P R E0 H long hepsilon aQs hc hA
  intro p hp hd C K
  have hJ : UniqueDiffOn ℝ (acV ⊤) := by
    rw [K.domain_eq]
    exact uniqueDiffOn_Iic 0
  have eaA := hbound C.limit K
  exact wN7
    (I := aST F.base) (F := F.base.flow) R p hp hd C hJ
    eaA.1 eaA.2 (ae8 p hp hd C K)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
open aaI aaI.Bootstrap
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qc E₃ M] [Qd (𝓡 3) ∞ M]
  [T3Space M] [Qf M] [Qh M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wNK
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (q : C.limit.rS.carrier)
    {H : Set E₃} (hH : IsCompact H)
    (hHt : H ⊆ (extChartAt (𝓡 3) q).target) (eta : ℝ) (jh : 0 < eta) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    ∀ᶠ k : ℕ in atTop,
      (extChartAt (𝓡 3) q).symm '' H ⊆ C.exhaustion.space k ∧
      ∀ y ∈ H,
        ‖cbV 3 (ah6 4
            (fun z : ℝ × E₃ => bJp (C.embedding k) q 0 z.2) (0, y)) -
          cbV 3 (ah6 4
            (fun z : ℝ × E₃ => bJq C.limit q 0 z.2) (0, y))‖ < eta := by
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  let c := extChartAt (𝓡 3) q
  let B : E₃ → Jet E₃ (aaT 3) 4 := fun y => ah6 4
    (fun z : ℝ × E₃ => bJq C.limit q 0 z.2) (0, y)
  have hB : ContinuousOn B H := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact ContDiffAt.continuousAt_iteratedFDeriv
      (jO2 C.limit q C.limit.zero_mem (hHt hy))
      (by exact_mod_cast le_top)
  have hcompact : IsCompact (B '' H) := hH.image_of_continuousOn hB
  have yA : ∀ Z ∈ B '' H, ContinuousAt (cbV 3) Z := by
    rintro Z ⟨y, hy, rfl⟩
    exact (lMS 3).continuousAt
      ((dEk 3 2).mem_nhds
        (prK C.limit q 0 y (hHt hy)).1)
  obtain ⟨delta, hdelta, lZ⟩ := Metric.mem_uniformity_dist.mp
    (hcompact.uniformContinuousAt_of_continuousAt (cbV 3) yA
      (Metric.dist_mem_uniformity jh))
  have himage : IsCompact (c.symm '' H) :=
    hH.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hHt)
  obtain ⟨j, hj⟩ := C.aoZ himage
  have hdom : ({0} ×ˢ H) ⊆ {z | z ∈ aXr C.limit q ∧
      c.symm z.2 ∈ C.exhaustion.space j} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    rcases mem_singleton_iff.mp hs with rfl
    exact ⟨⟨C.limit.zero_mem, hHt hy⟩, hj ⟨y, hy, rfl⟩⟩
  obtain ⟨N, hjN, hN⟩ := lMT
    R p mo aG4 C hJ q j 4 ({0} ×ˢ H)
      (isCompact_singleton.prod hH) hdom delta hdelta
  filter_upwards [eventually_ge_atTop N] with k hk
  have w7 : c.symm '' H ⊆ C.exhaustion.space k :=
    hj.trans (C.exhaustion.avu (hjN.trans hk))
  refine ⟨w7, ?_⟩
  intro y hy
  let Bk : Jet E₃ (aaT 3) 4 := ah6 4
    (fun z : ℝ × E₃ => bJp (C.embedding k) q 0 z.2) (0, y)
  have hdist : dist (B y) Bk < delta := by
    rw [dist_comm, dist_eq_norm]
    apply (pi_norm_lt_iff hdelta).mpr
    intro r
    have hs := lMU R (C.embedding k)
      (C.exhaustion.ak0 k) (convex_Icc _ _).isPreconnected
      (show 0 ∈ Icc (-C.exhaustion.time k) 0 from
        ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩) q
      ⟨hHt hy, w7 ⟨y, hy, rfl⟩⟩
    have hl := jO2 C.limit q C.limit.zero_mem (hHt hy)
    change ‖iteratedFDeriv ℝ r (bJp (C.embedding k) q 0) y -
      iteratedFDeriv ℝ r (bJq C.limit q 0) y‖ < delta
    rw [← iteratedFDeriv_sub_apply (hs.of_le (by exact_mod_cast le_top))
      (hl.of_le (by exact_mod_cast le_top))]
    exact (hN k hk).2 (0, y) ⟨rfl, hy⟩ r (by omega)
  have hout := lZ hdist (show B y ∈ B '' H from ⟨y, hy, rfl⟩)
  change dist (cbV 3 (B y)) (cbV 3 Bk) < eta at hout
  rw [dist_comm, dist_eq_norm] at hout
  exact hout
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {origin scale c B : ℝ}
  {U : Set (F.slice origin).carrier}
theorem wEZ
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hc : 0 < c) (hcB : c < B)
    (htime : ∀ s ∈ Ico 0 B, origin + s / scale ∈ F.vO)
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (hstop : ∀ d : ℝ, c < d → d ≤ B →
      ¬ ∃ E : rJ F (F.slice origin) origin scale (Ico 0 d) U,
        ∀ h x, x ∈ U → HEq (E.forward 0 h x) x) :
    origin + c / scale ∈ F.lG := by
  classical
  by_contra hnot
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  have hTc : clock c ∈ F.vO := htime c ⟨hc.le, hcB⟩
  obtain ⟨a, b, h0a, haT, hTb, hbB, hfree⟩ :=
    gEE F hTc (clock.strictMono hc)
      (clock.strictMono hcB) hnot
  let r := clock.symm a
  let d := clock.symm b
  have hr0 : 0 < r := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using h0a
  have hrc : r < c := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [r, OrderIso.apply_symm_apply] using haT
  have hcd : c < d := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [d, OrderIso.apply_symm_apply] using hTb
  have hdB : d < B := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [d, OrderIso.apply_symm_apply] using hbB
  have hK : Ico (clock r) (clock d) ⊆ F.vO :=
    Ico_subset_Icc_self.trans (F.aJc.out
      (htime r ⟨hr0.le, hrc.trans hcB⟩) (htime d ⟨hc.le.trans hcd.le, hdB⟩))
  have hNo : Disjoint F.lG (Ioo (clock r) (clock d)) := by
    simpa only [r, d, OrderIso.apply_symm_apply] using hfree.mono_right Ioo_subset_Icc_self
  obtain ⟨E, hagree⟩ := poi e hU hcd
    r ⟨hr0.le, hrc⟩ hK hNo
  apply hstop d hcd hdB.le
  refine ⟨E, ?_⟩
  intro h x hx
  rw [hagree 0 ⟨le_rfl, hc⟩ h x]
  exact z5 _ x hx
theorem wE0
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hc : 0 < c) (hcB : c < B)
    (htime : ∀ s ∈ Ico 0 B, origin + s / scale ∈ F.vO)
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (hstop : ∀ d : ℝ, c < d → d ≤ B →
      ¬ ∃ E : rJ F (F.slice origin) origin scale (Ico 0 d) U,
        ∀ h x, x ∈ U → HEq (E.forward 0 h x) x)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier] :
    ∃ x ∈ U, ∀ s (hs : s ∈ Ico 0 c),
      ∀ ht : origin + s / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale),
        ((F.event (origin + c / scale) hT).abr
          ⟨origin + s / scale, ht⟩).symm (e.forward s hs x) ∉
            interior (F.event (origin + c / scale) hT).acu := by
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  obtain ⟨b, hcb, hbB, hfree⟩ := dpK F
    (htime c ⟨hc.le, hcB⟩) (clock.strictMono hcB)
  change clock c < b at hcb
  change Disjoint F.lG (Ioc (clock c) b) at hfree
  let d := clock.symm b
  have hcd : c < d := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [d, OrderIso.apply_symm_apply] using hcb
  have hdB : d < B := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [d, OrderIso.apply_symm_apply] using hbB
  have hJ : Ico (clock c) (clock d) ⊆ F.vO :=
    Ico_subset_Icc_self.trans (F.aJc.out
      (htime c ⟨hc.le, hcB⟩) (htime d ⟨hc.le.trans hcd.le, hdB⟩))
  have hNo : Disjoint F.lG (Ioo (clock c) (clock d)) := by
    simpa only [d, OrderIso.apply_symm_apply] using hfree.mono_right Ioo_subset_Ioc_self
  obtain ⟨r, hr, hr'⟩ := gEF e.iO hc
    (F.event (origin + c / scale) hT).ag9
  have hpre := fk9 P F ab5 hT
  apply wE1 e hT hpre r hr hr'
  intro hret
  obtain ⟨E, hagree, _⟩ := pob e hU hc hcd hT hpre
    hJ hNo r hr hr' hret
  apply hstop d hcd hdB.le
  refine ⟨E, ?_⟩
  intro h x hx
  rw [hagree 0 ⟨le_rfl, hc⟩ h x]
  exact z5 _ x hx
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
  {origin scale B : ℝ} {U : Set C.carrier}
theorem wKL
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 B) U) (hU : IsOpen U)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U)
    (r0 : ℝ) (hr0 : r0 ∈ Ico 0 B) (s : ℝ) (hs : s ∈ Ico 0 B) :
    ∃ K : Set ℝ, K ∈ 𝓝 (origin + s / scale) ∧ origin + s / scale ∈ K ∧
      Qq ℝ ∞ (brf e f r0 hr0)
        ((Ico origin (origin + B / scale) ∩ K) ×ˢ f.source) ∧
      ∀ t ∈ Ico origin (origin + B / scale) ∩ K, ∀ y ∈ f.source,
        HasDerivWithinAt (fun r => brf e f r0 hr0 (r, y))
          (aaI.a5C 3 (aaI.aax
            (fun z => brf e f r0 hr0 (t, z)) y))
          (Ico origin (origin + B / scale) ∩ K) t := by
  let J := Ico origin (origin + B / scale)
  have hJI (t : ℝ) (ht : t ∈ J) : scale * (t - origin) ∈ Ico 0 B :=
    (pqP e B t).mpr ht
  have hdomain (t : ℝ) (ht : t ∈ J) : t ∈ F.vO :=
    wK2 e (hJI t ht)
  have htime : origin + s / scale ∈ F.vO :=
    e.afN (mem_image_of_mem _ hs)
  have j6 : origin + s / scale < origin + B / scale := by
    linarith [(div_lt_div_iff_of_pos_right e.iO).mpr hs.2]
  by_cases hzero : s = 0
  · subst s
    simp only [zero_div, add_zero] at htime j6 ⊢
    obtain ⟨b, h0b, gFe, hNo⟩ := dpK F htime j6
    have abC : Icc origin b ⊆ F.vO :=
      fun t ht => hdomain t ⟨ht.1, ht.2.trans_lt gFe⟩
    have hr' : origin + 0 / scale ∈ Icc origin b := by simp [h0b.le]
    have akj := pqT e hU f hmap r0 hr0
      h0b abC hNo 0 hs hr'
      (J := J ∩ Iio b) (fun t ht => hJI t ht.1)
      (fun _ ht => ⟨ht.1.1, ht.2.le⟩)
    exact ⟨Iio b, Iio_mem_nhds h0b, h0b, akj⟩
  · have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hzero)
    have hstart : origin < origin + s / scale := by linarith [div_pos agR e.iO]
    by_cases hT : origin + s / scale ∈ F.lG
    · let : Nonempty (F.slice (origin + s / scale)).carrier := ⟨e.forward s hs (f 0)⟩
      let event := F.event (origin + s / scale) hT
      have hfree := fk9 P F ab5 hT
      obtain ⟨r, hr, hr'⟩ := gEF e.iO agR event.ag9
      have hrI : r ∈ Ico 0 B := ⟨hr.1, hr.2.trans hs.2⟩
      obtain ⟨b, hTb, gFe, hNo⟩ := dpK F htime j6
      have abC : Icc (origin + s / scale) b ⊆ F.vO :=
        fun t ht => hdomain t ⟨hstart.le.trans ht.1, ht.2.trans_lt gFe⟩
      let K := Ioo (max origin event.kQ) b
      have hK : K ∈ 𝓝 (origin + s / scale) :=
        Ioo_mem_nhds (max_lt hstart event.ag9) hTb
      have hsK : origin + s / scale ∈ K := ⟨max_lt hstart event.ag9, hTb⟩
      have akj := wKV e hU f hmap r0 hr0
        s hs hT hfree r hrI hr' hTb abC hNo
        (J := J ∩ K) (fun t ht => hJI t ht.1)
        (fun _ ht => ⟨(le_max_right _ _).trans_lt ht.2.1, ht.2.2⟩)
      exact ⟨K, hK, hsK, akj⟩
    · obtain ⟨a, b, hoa, hat, htb, hbe, hfree⟩ :=
        gEE F htime hstart j6 hT
      have abC : Icc a b ⊆ F.vO :=
        fun t ht => hdomain t ⟨hoa.le.trans ht.1, ht.2.trans_lt hbe⟩
      have hNo := hfree.mono_right Ioc_subset_Icc_self
      have hr' : origin + s / scale ∈ Icc a b := ⟨hat.le, htb.le⟩
      have akj := pqT e hU f hmap r0 hr0
        (hat.trans htb) abC hNo s hs hr'
        (J := J ∩ Ioo a b) (fun t ht => hJI t ht.1)
        (fun _ ht => ⟨ht.2.1.le, ht.2.2.le⟩)
      exact ⟨Ioo a b, Ioo_mem_nhds hat htb, ⟨hat, htb⟩, akj⟩
end PoincareMT.rH
end
section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
namespace aZ3
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta R : ℝ}
  {Q : azy g₀ S g tip scale eta}
theorem wL6 (D : aZ3 Q R) {v : E} {t : ℝ}
    (ht : t • v ∈ ball 0 R) : (D.phase (v, t)).1 ∈ g₀.metric.ball 0 eta⁻¹ :=
  Q.toPartialDiffeomorph.map_target (D.map_mem _ ht)
theorem pq7 (D : aZ3 Q R) {v : E} {t : ℝ}
    (ht : t • v ∈ ball 0 R) :
    Ql ℝ ∞ (aMY Q.a0U) (D.phase (v, t)) := by
  have hx := D.wL6 ht
  exact eog
    (Q.flx.contDiffAt
      (Q.toPartialDiffeomorph.open_source.mem_nhds hx))
    (Q.wLz hx)
theorem wL7 (D : aZ3 Q R) (p v : E) :
    bXJ D.phase (p, v) 0 =
      ((0, fderiv ℝ D.aMl 0 p), (0, fderiv ℝ D.aMl 0 v)) := by
  let L := fderiv ℝ D.aMl 0
  have heq : (fun q => D.phase (q, 0)) = fun q => (0, L q) :=
    funext D.lME
  have hd : HasFDerivAt (fun q => D.phase (q, 0)) ((0 : E →L[ℝ] E).prod L) p := by
    rw [heq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : E) p).prodMk L.hasFDerivAt
  rw [bXJ, hd.fderiv, D.lME]
  rfl
end aZ3
theorem wL8
    (g₀ : k5) (L : E ≃L[ℝ] E) (p v : E) :
    bXJ (cuP g₀ L) (p, v) 0 = ((0, L p), (0, L v)) := by
  have heq : (fun q => cuP g₀ L (q, 0)) = fun q => (0, L q) :=
    funext (lMF g₀ L)
  have hd : HasFDerivAt (fun q => cuP g₀ L (q, 0))
      ((0 : E →L[ℝ] E).prod L.toContinuousLinearMap) p := by
    rw [heq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : E) p).prodMk L.hasFDerivAt
  rw [bXJ, hd.fderiv, lMF]
  rfl
private theorem lMG {R : ℝ} {p : E} {t : ℝ}
    (hp : p ∈ ball 0 (R / 2)) (ht : t ∈ Ioo (-2 : ℝ) 2) :
    t • p ∈ ball 0 R := by
  have hpR : ‖p‖ < R / 2 := by simpa only [mem_ball, dist_zero_right] using hp
  have htR : |t| < 2 := abs_lt.mpr ht
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
  calc
    |t| * ‖p‖ ≤ 2 * ‖p‖ := mul_le_mul_of_nonneg_right htR.le (norm_nonneg p)
    _ < 2 * (R / 2) := mul_lt_mul_of_pos_left hpR (by norm_num)
    _ = R := by ring
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ) {R : ℝ}
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) R)
theorem wL9
    (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) {K V : Set E} (hK : Qn K) (hV : Qn V) :
    TendstoUniformlyOn (fun n z => bXJ (D n).phase z 0)
      (fun z => bXJ (cuP g₀ L) z 0) atTop (K ×ˢ V) := by
  have hp := ((hL.po5 hK).comp Prod.fst).mono
    (fun _ hz => hz.1 : K ×ˢ V ⊆ Prod.fst ⁻¹' K)
  have hv := ((hL.po5 hV).comp Prod.snd).mono
    (fun _ hz => hz.2 : K ×ˢ V ⊆ Prod.snd ⁻¹' V)
  have hzero : TendstoUniformlyOn (fun _ : ℕ => fun _ : E × E => (0 : E))
      (fun _ => 0) atTop (K ×ˢ V) := tendsto_const_nhds.tendstoUniformlyOn_const _
  have hboth := (hzero.eTA hp).eTA (hzero.eTA hv)
  rw [Metric.tendstoUniformlyOn_iff] at hboth ⊢
  intro epsilon hepsilon
  filter_upwards [hboth epsilon hepsilon] with n hn
  intro z hz
  rw [(D n).wL7 z.1 z.2,
    wL8 g₀ L z.1 z.2]
  exact hn z hz
theorem wJt
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) {K V : Set E} (hK : Qn K) (hV : Qn V)
    (hKR : K ⊆ ball 0 (R / 2)) :
    TendstoUniformlyOn (fun n (z : (E × E) × ℝ) => bXJ (D n).phase z.1 z.2)
      (fun z => bXJ (cuP g₀ L) z.1 z.2)
      atTop ((K ×ˢ V) ×ˢ Icc (0 : ℝ) 1) := by
  have hR : 0 < R := (D 0).radius_pos
  have cQ : ball (0 : E) (R / 2) ⊆ ball 0 R :=
    ball_subset_ball (by linarith)
  have oq : Qs ℝ ∞ (aMY g₀.metric.jd) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      eog (g₀.metric.afL z.1)
        (g₀.metric.akx z.1)
  apply wGv
    (U := ball 0 (R / 2)) (I := Ioo (-2 : ℝ) 2) isOpen_ball isOpen_Ioo zero_le_one
    (by intro t ht; constructor <;> linarith [ht.1, ht.2]) hK hV hKR oq
    (lMH g₀ L).contDiffOn
  · exact Eventually.of_forall fun n => (D n).lMD.mono
      (fun _ hz => lMG hz.1 hz.2)
  · exact Eventually.of_forall fun n p hp t ht =>
      (D n).pq6 (cQ hp) (lMG hp ht)
  · exact Eventually.of_forall fun n p hp t ht =>
      ((D n).pq7 (lMG hp ht)).differentiableAt
        (by simp)
  · exact fun p _ t _ => pq8 g₀ L p t
  · intro r
    rw [show (0 : E × E) = (0, 0) from rfl, ← closedBall_prod_same]
    exact wLX g₀ S g tip scale eta Q jh
      (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  · intro r
    rw [show (0 : E × E) = (0, 0) from rfl, ← closedBall_prod_same]
    exact wLY g₀ S g tip scale eta Q jh
      (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  · exact wL9 g₀ S g tip scale eta Q D L hL hK hV
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
def wIM
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I J : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U) (hJI : J ⊆ I)
    (hJ : OrdConnected J) : rJ F C origin scale J U where
  iO := e.iO
  aJd := hJ
  afN := (image_mono hJI).trans e.afN
  forward s hs := e.forward s (hJI hs)
  inverse s hs := e.inverse s (hJI hs)
  aa6 s hs := e.aa6 s (hJI hs)
  yF s hs := e.yF s (hJI hs)
  tA s hs := e.tA s (hJI hs)
  z7 s hs := e.z7 s (hJI hs)
  aNd a b hab hK hNo s hs t ht hs' ht' :=
    e.aNd a b hab hK hNo s (hJI hs) t (hJI ht) hs' ht'
  bcA s hs hT _ aeH :=
    e.bcA s (hJI hs) hT (by
      obtain ⟨t, ht, hts⟩ := aeH
      exact ⟨t, hJI ht, hts⟩)
  aVR s hs hT _ t ht ht' :=
    e.aVR s (hJI hs) hT t (hJI ht) ht'
  aY5 s hs hT _ t ht ht' :=
    e.aY5 s (hJI hs) hT t (hJI ht) ht'
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem wHQ
    (L : E2 →L[ℝ] E) (hL : Function.Injective L)
    (hP : ¬ Function.Injective (aDs.comp L)) :
    e 2 ∈ LinearMap.range L.toLinearMap ∧
      ∃ u : E, ‖u‖ = 1 ∧ ahr u = 0 ∧
        u ∈ LinearMap.range L.toLinearMap := by
  let L' : E2 →ₗ[ℝ] Qa ℝ (Fin 2) × ℝ :=
    aqK.toLinearMap.comp L.toLinearMap
  have hL' : Function.Injective L' := aqK.injective.comp hL
  have hP' : ¬ Function.Injective (fun v => (L' v).1) := hP
  obtain ⟨a, ha⟩ := L'.wF9 hL' hP'
  have mJ : (0, 1) ∈ LinearMap.range L' := ⟨a, ha⟩
  have haE : L a = e 2 := by
    apply aqK.injective
    rw [b1T]
    exact ha
  obtain ⟨y, hy, q, hq⟩ := L'.wGa hL' (by simp) mJ
  have hq0 : L q ≠ 0 := by
    intro hz
    have hp : (aqK (L q)).1 = y := congrArg Prod.fst hq
    rw [hz, map_zero] at hp
    exact hy hp.symm
  have hqh : ahr (L q) = 0 := congrArg Prod.snd hq
  refine ⟨⟨a, haE⟩, ‖L q‖⁻¹ • L q, norm_smul_inv_norm hq0, ?_, ?_⟩
  · rw [map_smul, hqh, smul_zero]
  · exact (LinearMap.range L.toLinearMap).smul_mem _ (LinearMap.mem_range_self L.toLinearMap q)
theorem wHR (L : E2 →L[ℝ] E) {v : E}
    (hv : v ∈ LinearMap.range L.toLinearMap) :
    v ∈ Submodule.span ℝ ({L (b 0), L (b 1)} : Set E) := by
  obtain ⟨w, rfl⟩ := hv
  apply Submodule.mem_span_pair.mpr
  refine ⟨w 0, w 1, ?_⟩
  change w 0 • L (b 0) + w 1 • L (b 1) = L w
  have h := congrArg L ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w)
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr, map_add, map_smul] using h
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance ae9d :
    Qj (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9e :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem wHW {k : ℝ} (hk : 0 < k) :
    ∃ oB : ℝ, 0 < oB ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
        [IsManifold (𝓡 3) ∞ M] [T2Space M]
        {g : RiemannianMetric 3 M} (N : d9 g), N.epsilon ≤ oB →
      ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ u : E, ‖u‖ = 1 → ahr u = 0 →
        let f := aku N z.1 z.2
        let L := mfderiv (𝓡 3) (𝓡 3) f 0
        let h := aZW N
        0 < h.inner (f 0) (L (e 2)) (L (e 2)) * h.inner (f 0) (L u) (L u) -
          (h.inner (f 0) (L (e 2)) (L u)) ^ 2 ∧
          |(cnj N).oH (f 0) (L (e 2)) (L u)| < k := by
  obtain ⟨oB, aQs, hbound⟩ := wHX hk
  refine ⟨oB, aQs, ?_⟩
  intro M _ _ _ _ g N cQ z hz u hu hh
  let f := aku N z.1 z.2
  let h := aZW N
  let D := cnj N
  have hzero := bmU N hz
  have hcoeff : h.c7 f =ᶠ[𝓝 (0 : E)]
      amj (fun q v w => byE N q v w) z.1 z.2 :=
    eventually_of_mem ((bjo N z.2).mem_nhds hzero)
      (fun _ hp => evk N z.1 z.2 hp)
  have htwo : aax (h.c7 f) 0 =
      aax (amj
        (fun q v w => byE N q v w) z.1 z.2) 0 := by
    simp only [aax, hcoeff.eq_of_nhds, hcoeff.fderiv_eq,
      (hcoeff.fderiv (𝕜 := ℝ)).fderiv_eq]
  obtain ⟨acN, kq⟩ := hbound N.epsilon N.epsilon_pos cQ
    (fun q v w => byE N q v w) N.aj0.close z hz u hu hh
  rw [← htwo] at acN kq
  have hR := iqU h D (bjo N z.2)
    (fun p hp => (a9g N z.1 z.2 hp).contMDiffWithinAt)
    (fun p hp => chv N z.1 z.2 hp)
    hzero (e 2) u (e 2) u
  refine ⟨acN, ?_⟩
  change |D.oH (f 0) (mfderiv (𝓡 3) (𝓡 3) f 0 (e 2))
    (mfderiv (𝓡 3) (𝓡 3) f 0 u)| < k
  unfold aO.oH
  rw [← hR, abs_div]
  change |aY3 (aax (h.c7 f) 0) (e 2) u (e 2) u| /
    |bAU (e 2) u (aax (h.c7 f) 0)| < k
  rw [abs_of_pos acN]
  exact (div_lt_iff₀ acN).mpr kq
theorem wHY
    {M : Type*} [Qb M] [Qc E M]
    [Qd (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
    (N : d9 g) (x : M) (u v : Qe (𝓡 3) x) :
    (cnj N).oH x u v =
      N.connection.oH x u v / N.connection.aF N.center := by
  unfold aO.oH
  rw [show (cnj N).jW x u v u v =
    N.connection.aF N.center * N.connection.jW x u v u v from
      ppI g N.connection _ N.aiy x u v u v]
  simp only [aZW, dpM]
  let Q := N.connection.aF N.center
  change Q * N.connection.jW x u v u v /
    ((Q * g.inner x u u) * (Q * g.inner x v v) - (Q * g.inner x u v) ^ 2) = _
  rw [show (Q * g.inner x u u) * (Q * g.inner x v v) - (Q * g.inner x u v) ^ 2 =
    Q * (Q * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)) by ring]
  rw [mul_div_mul_left _ _ N.aiy.ne', div_mul_eq_div_div, div_right_comm]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aO
theorem tin
    {m : ℕ} (hm : 0 < m) {M : Type u} [Qb M] [T3Space M]
    [Qf M] [Qh M]
    [Qc (Qa ℝ (Fin (m + 1))) M]
    [Qd (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
    {g : RiemannianMetric (m + 1) M} (D : aO g)
    (hc : mC g) {κ : ℝ} (hκ : 0 ≤ κ)
    (m5 : ∀ x (v : Qe (𝓡 (m + 1)) x),
      -(m : ℝ) * κ * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (fun y => (g.edist x y).toReal *
      aDy (fun j => Dirichlet.aC1 D (S j))
        t x y) g.e6 := by
  let : SecondCountableTopology M := g.secondCountableTopology
  let K := fun j => Dirichlet.aC1 D (S j)
  have hK : ∀ j, Dirichlet.ckS D (Ω j) (K j) :=
    fun j => Dirichlet.crM D (S j)
  have hmono := fun (s : ℝ) (hs : 0 < s) z y =>
    D.dlb S amW hs z y
  have hbdd : ∀ s, 0 < s → ∀ z y, BddAbove (range (fun j => K j s z y)) := by
    intro s hs z y
    exact D.eKa (by omega) hc
      (k := (m : ℝ) * κ) (by positivity)
      (fun w v => by simpa [mul_assoc] using m5 w v) S amW hcover hs z y
  obtain ⟨C, _, b0k⟩ := hy6 m κ hm hκ
  have cQ := (b0k M g hc D m5 Ω S amW hcover).1
  have hd : Measurable (fun p : M × M => (g.edist p.1 p.2).toReal) := by
    let : Bundle.RiemannianBundle (Qe (𝓡 (m + 1)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qa ℝ (Fin (m + 1)))
        (Qe (𝓡 (m + 1)) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) M
    change Measurable (fun p : M × M => (edist p.1 p.2).toReal)
    exact (measurable_fst.edist measurable_snd).ennreal_toReal
  exact Poincare.MeasureTheory.tlq
    hd (fun _ _ => ENNReal.toReal_nonneg) g.toReal_edist_triangle
    (fun s hs => by
      convert kS1 hK hbdd hs using 1 <;> rfl)
    (fun s hs => b40.nonneg hK hbdd hs)
    (fun s hs => b40.mass hK hmono hbdd hs)
    (fun s r hs hr => b40.semigroup hK hmono hbdd hs hr)
    (fun s hs hs1 z => cQ z s hs hs1) ht x
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.Elliptic.aXR
namespace PoincareMT.aO.Dirichlet
open Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qf M] [Qh M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
omit [NeZero n] [Qf M] [Qh M] [T3Space M] in
theorem n7O
    (e : Qk E M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) : (cfd g e x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change cfd g e x j i = cfd g e x i j
    exact tjQ e he hei hx j i
  · intro v hv
    have hv' : (WithLp.toLp 2 v : E) ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    have hp := tjR (g := g) e he hei hx (WithLp.toLp 2 v) hv'
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum, PiLp.toLp_apply, mul_left_comm, mul_comm, mul_assoc] using hp
theorem tkt
    (D : aO g)
    (e : Qk E M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {V K : Set E} (hV : IsOpen V) (hVc : Qn (closure V))
    (hVs : closure V ⊆ e.source) (hK : Qn K) (hKV : K ⊆ V)
    (k m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set M} (S : Poincare.Manifold.auB n Ω),
      e '' V ⊆ Ω → ∀ {t : ℝ} (hat : a ≤ t)
      (f : Lp ℝ 2 (g.e6.restrict Ω)), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m
        (fun z => av1 D S k t (ha.trans_le hat) f (e z)) x‖ ≤ C * ‖f‖ := by
  obtain ⟨P, hP, hKP, hPV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  have hPc : Qn (closure P) :=
    hVc.of_isClosed_subset isClosed_closure (hPV.trans subset_closure)
  have hPs : closure P ⊆ e.source := hPV.trans (subset_closure.trans hVs)
  have tku : P ⊆ V := subset_closure.trans hPV
  obtain ⟨q, A, hA, hbound⟩ := jhu
    hV hP hPc hPV hK hKP (cfd g e)
    (dyG g e)
    (fun i j => (n7N e he hei i j).mono
      (subset_closure.trans hVs))
    (fun x hx => n7O e he hei (hVs (subset_closure hx)))
    (fun i => (n7P e he hei i).mono
      (subset_closure.trans hVs)) m
  obtain ⟨B, hB, jU⟩ := g.n8g e he hei hP hPc hPs
  let T : ℝ := ∑ j ∈ Finset.range (q + 1), (((k + j).factorial : ℝ) / a ^ (k + j))
  have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => by positivity)
  refine ⟨A * B * (T + 1), mul_pos (mul_pos hA hB) (by positivity), ?_⟩
  intro Ω S hVΩ t hat f x hx
  have ht : 0 < t := ha.trans_le hat
  let u : M → ℝ := av1 D S k t ht f
  have hu : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Ω :=
    fbT D S k t ht f
  have huc : Qq ℝ ∞ (u ∘ e) V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hu.comp (he.mono (subset_closure.trans hVs)) (fun z hz => hVΩ ⟨z, hz, rfl⟩)
  have hPΩ : e '' P ⊆ Ω := (image_mono tku).trans hVΩ
  have aZv := e.isOpen_image_of_subset_source hP (subset_closure.trans hPs)
  have hnorm (j : ℕ) :
      (eLpNorm ((a3V (cfd g e)
        (dyG g e))^[j] (u ∘ e)) 2 (volume.restrict P)).toReal ≤
        B * ((((k + j).factorial : ℝ) / a ^ (k + j)) * ‖f‖) := by
    have heq := n7Q D e he hei
      S.isOpen hu hP (subset_closure.trans hPs) hPΩ j
    have hae : ((a3V (cfd g e)
        (dyG g e))^[j] (u ∘ e)) =ᵐ[volume.restrict P]
        (fun z => ((D.laplacian)^[j] u) (e z)) := by
      filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
      exact heq hz
    rw [eLpNorm_congr_ae hae]
    have hmem : MemLp ((D.laplacian)^[j] u) 2 (g.e6.restrict (e '' P)) := by
      have tkv := n8f D S j k t ht f
      have jmP : ((D.laplacian)^[j] u) =ᵐ[g.e6.restrict (e '' P)]
          (fun y => (-1 : ℝ)^j * av1 D S (k + j) t ht f y) := by
        filter_upwards [ae_restrict_mem aZv.measurableSet] with y hy
        exact tkv (hPΩ hy)
      apply (memLp_congr_ae jmP).mpr
      exact ((n8d D S (k + j) t ht f).mono_measure
        (Measure.restrict_mono hPΩ le_rfl)).const_mul _
    have hc := (jU ((D.laplacian)^[j] u) hmem).2
    apply hc.trans
    exact mul_le_mul_of_nonneg_left
      (tj3 D S
        aZv.measurableSet hPΩ j k ha hat f) hB.le
  have hj := hbound huc x hx
  apply hj.trans
  calc
    A * ∑ j ∈ Finset.range (q + 1),
        (eLpNorm ((a3V (cfd g e)
          (dyG g e))^[j] (u ∘ e)) 2 (volume.restrict P)).toReal
        ≤ A * ∑ j ∈ Finset.range (q + 1),
          B * ((((k + j).factorial : ℝ) / a ^ (k + j)) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hnorm j)) hA.le
    _ = A * B * T * ‖f‖ := by
      simp only [T, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ A * B * (T + 1) * ‖f‖ := by gcongr; exact le_add_of_nonneg_right zero_le_one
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
def bgO (x : aW) : aW :=
  Real.exp (-x 0) • Proofs.lT.lO (x 1)
theorem gnf : Qs ℝ ∞ bgO := by
  have h0 : ContDiff ℝ ∞ (fun x : aW => x 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun x : aW => x 1) := by fun_prop
  exact h0.neg.exp.smul (Proofs.lT.aDi.comp h1)
theorem kMu (x : aW) : ‖bgO x‖ = Real.exp (-x 0) := by
  rw [bgO, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Proofs.lT.amC, mul_one]
theorem kMv (x v : aW) :
    fderiv ℝ bgO x v = (-v 0 * Real.exp (-x 0)) • Proofs.lT.lO (x 1) +
      (v 1 * Real.exp (-x 0)) • Proofs.lT.aoc (x 1) := by
  have h0 : HasFDerivAt (𝕜 := ℝ) (fun y : aW => y 0)
      (EuclideanSpace.proj (0 : Fin 2)) x :=
    (show aW →L[ℝ] ℝ from EuclideanSpace.proj 0).hasFDerivAt
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun y : aW => y 1)
      (EuclideanSpace.proj (1 : Fin 2)) x :=
    (show aW →L[ℝ] ℝ from EuclideanSpace.proj 1).hasFDerivAt
  have hexp : HasFDerivAt (𝕜 := ℝ) (fun y : aW => Real.exp (-y 0)) _ x :=
    h0.neg.exp
  have hang := (Proofs.lT.b4w (x 1)).hasFDerivAt.comp x h1
  have hh := hexp.smul hang
  change HasFDerivAt bgO _ x at hh
  rw [hh.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, EuclideanSpace.coe_proj, Function.comp_def, Pi.neg_apply, smul_smul]
  module
theorem g9v (x : aW) (i j : Fin 2) :
    inner ℝ (fderiv ℝ bgO x (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (fderiv ℝ bgO x (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
      Real.exp (-x 0) ^ 2 * (if i = j then 1 else 0) := by
  rw [kMv, kMv]
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun_apply, Proofs.lT.lO, Proofs.lT.aoc,
      mul_pow, sq_abs] <;>
    nlinarith [congrArg (fun r : ℝ => Real.exp (-x 0) ^ 2 * r)
      (Real.sin_sq_add_cos_sq (x 1))]
theorem nVp (x : aW) :
    (fderiv ℝ bgO x).det = -(Real.exp (-x 0) ^ 2) := by
  change LinearMap.det (fderiv ℝ bgO x).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe]
  change (fderiv ℝ bgO x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
      (fderiv ℝ bgO x (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
    (fderiv ℝ bgO x (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 *
      (fderiv ℝ bgO x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = _
  simp only [kMv]
  simp [EuclideanSpace.basisFun_apply, Proofs.lT.lO, Proofs.lT.aoc]
  nlinarith [congrArg (fun r : ℝ => Real.exp (-x 0) ^ 2 * r)
    (Real.sin_sq_add_cos_sq (x 1))]
theorem sQK (x : aW) :
    fderiv ℝ (fderiv ℝ bgO) x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      fderiv ℝ (fderiv ℝ bgO) x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
  have hbij : Function.Bijective (fderiv ℝ bgO x) := by
    apply (Module.End.isUnit_iff _).mp
    apply (LinearMap.isUnit_iff_isUnit_det _).mpr
    rw [isUnit_iff_ne_zero]
    change (fderiv ℝ bgO x).det ≠ 0
    rw [nVp]
    exact neg_ne_zero.mpr (pow_ne_zero 2 (Real.exp_ne_zero _))
  apply jhf (gnf.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top))
    hbij.surjective
  · exact Eventually.of_forall (fun y => by dsimp only; rw [g9v, g9v]; rfl)
  · exact Eventually.of_forall (fun y => by dsimp only; rw [g9v]; simp)
theorem sQL (g : RiemannianMetric n M) (φ : aW → M) (x : aW)
    (hφ : Qr (𝓡 2) (𝓡 n) φ (bgO x)) :
    agl g (φ ∘ bgO) x =
      Real.exp (-x 0) ^ 2 * agl g φ (bgO x) := by
  let A := mfderiv (𝓡 2) (𝓡 n) φ (bgO x)
  let B : LinearMap.BilinForm ℝ aW :=
    (g.inner (φ (bgO x))).toBilinForm.compl₁₂ A.toLinearMap A.toLinearMap
  have hh := e9Y B (EuclideanSpace.basisFun (Fin 2) ℝ)
    (fun i => fderiv ℝ bgO x (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (by simp) (sq_pos_of_pos (Real.exp_pos _)) (g9v x)
  simp only [agl, Matrix.trace_fin_two, xZ]
  rw [mfderiv_comp x hφ (gnf.contMDiff.mdifferentiable (by simp) x),
    mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_def]
  simp only [B, A, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.compl₁₂_apply, Fin.sum_univ_two, ContinuousLinearMap.coe_coe] at hh
  erw [hh]
  ring_nf
  rfl
private def fEn (t : ℝ) : ℝ :=
  1 + (t + 1) * Real.smoothTransition (t + 1)
private theorem sQM (t : ℝ) : 0 < fEn t := by
  unfold fEn
  by_cases ht : 0 ≤ t + 1
  · have hs := Real.smoothTransition.nonneg (t + 1)
    positivity
  · rw [Real.smoothTransition.zero_of_nonpos (le_of_not_ge ht), mul_zero, add_zero]
    exact zero_lt_one
private theorem nVq (t : ℝ) (ht : 0 ≤ t) : fEn t = t + 2 := by
  unfold fEn
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  ring
def b4J (x : aW) : aW :=
  bgO (ahY (fEn (x 0)) (x 1))
private theorem sQN : Qs ℝ ∞ b4J := by
  apply gnf.comp
  unfold ahY fEn
  have hs : Qs ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop
private theorem kMw (x : aW) :
    b4J x ∈ Metric.ball (0 : aW) 1 \ {0} := by
  have hn : ‖b4J x‖ = Real.exp (-fEn (x 0)) := by
    rw [b4J, kMu, c7P]
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, hn, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (sQM _)
  · intro hx
    rw [mem_singleton_iff] at hx
    rw [hx, norm_zero] at hn
    exact (Real.exp_pos _).ne' hn.symm
private theorem sQO {q : aW → ℝ}
    (hq : IntegrableOn q (Metric.ball (0 : aW) 1 \ {0})) :
    IntegrableOn (fun x : aW => Real.exp (-x 0) ^ 2 * q (bgO x))
      {x | 0 < x 0 ∧ x 1 ∈ Ioo (-Real.pi) Real.pi} := by
  let S : Set aW := {x | 0 < x 0 ∧ x 1 ∈ Ioo (-Real.pi) Real.pi}
  have hS : MeasurableSet S := by
    have hc (i : Fin 2) : Continuous (fun x : aW => x i) := by fun_prop
    exact ((isOpen_lt continuous_const (hc 0)).inter
      ((hc 1).isOpen_preimage _ isOpen_Ioo)).measurableSet
  have hp (x : aW) : bgO x = Proofs.lT.bl5.symm
      (polarCoord.symm (Real.exp (-x 0), x 1)) := by
    exact (Proofs.lT.d3o (Real.exp (-x 0), x 1)).symm
  have hi : InjOn bgO S := by
    intro x hx y hy hxy
    rw [hp, hp] at hxy
    have fEo := Proofs.lT.bl5.symm.injective hxy
    have hx' : (Real.exp (-x 0), x 1) ∈ polarCoord.target := ⟨Real.exp_pos _, hx.2⟩
    have hy' : (Real.exp (-y 0), y 1) ∈ polarCoord.target := ⟨Real.exp_pos _, hy.2⟩
    have he := polarCoord.symm.injOn hx' hy' fEo
    have h0 := neg_injective (Real.exp_injective (congrArg Prod.fst he))
    have h1 := congrArg Prod.snd he
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hr : bgO '' S ⊆ Metric.ball (0 : aW) 1 \ {0} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, kMu, Real.exp_lt_one_iff]
      exact neg_neg_of_pos hx.1
    · intro hz
      have hh := kMu x
      rw [mem_singleton_iff] at hz
      rw [hz, norm_zero] at hh
      exact (Real.exp_pos _).ne' hh.symm
  have hh := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS
    (fun x _ => ((gnf.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
    hi q).mp (hq.mono_set hr)
  simp only [nVp, abs_neg, abs_pow, Real.abs_exp, smul_eq_mul] at hh
  exact hh
omit [Qd (𝓡 n) ∞ M] in
theorem jij {φ : aW → M}
    (hφ : Qg (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0})) :
    ContMDiff (𝓡 2) (𝓡 n) ∞ (φ ∘ b4J) := by
  intro x
  exact (hφ.contMDiffAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
    (kMw x))).comp x (sQN.contMDiff x)
private theorem kMx {x : aW} (hx : 0 < x 0) :
    b4J =ᶠ[𝓝 x]
      (fun y => bgO (2 • EuclideanSpace.basisFun (Fin 2) ℝ 0 + y)) := by
  have hc : Continuous (fun y : aW => y 0) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)] with y hy
  unfold b4J
  congr 1
  rw [nVq _ hy.le]
  ext i
  fin_cases i
  · simp [ahY, EuclideanSpace.basisFun_apply]
    ring
  · simp [ahY, EuclideanSpace.basisFun_apply]
theorem kMy (x : aW) :
    b4J (x + (2 * Real.pi) • EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      b4J x := by
  have hs (t θ : ℝ) : ahY t θ 1 = θ := by
    simp [ahY, EuclideanSpace.basisFun_apply]
  have h0 : (x + (2 * Real.pi) • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = x 0 := by
    simp [EuclideanSpace.basisFun_apply]
  have h1 : (x + (2 * Real.pi) • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = x 1 + 2 * Real.pi := by
    simp [EuclideanSpace.basisFun_apply]
  simp only [b4J, bgO, c7P, hs, h0, h1]
  have hp : Proofs.lT.lO (x 1 + 2 * Real.pi) = Proofs.lT.lO (x 1) := by
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [hp]
private theorem nVr (g : RiemannianMetric n M)
    {φ : aW → M} (a x : aW)
    (hφ : Qr (𝓡 2) (𝓡 n) φ (a + x)) :
    agl g (fun y => φ (a + y)) x = agl g φ (a + x) := by
  have hs : HasMFDerivAt (𝓡 2) (𝓡 2) (fun y : aW => a + y) x
      (ContinuousLinearMap.id ℝ aW) :=
    ((hasFDerivAt_id x).const_add a).hasMFDerivAt
  have hd := mfderiv_comp x hφ hs.mdifferentiableAt
  rw [hs.mfderiv] at hd
  unfold agl xZ
  change (1 / 2 : ℝ) * Matrix.trace (fun i j => g.inner _
    (mfderiv (𝓡 2) (𝓡 n) (φ ∘ (fun y => a + y)) x _)
    (mfderiv (𝓡 2) (𝓡 n) (φ ∘ (fun y => a + y)) x _)) = _
  rw [hd]
  rfl
theorem nVs (g : RiemannianMetric n M) {φ : aW → M}
    (hφ : Qg (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0}))
    {x : aW} (hx : 0 < x 0) :
    agl g (φ ∘ b4J) x =
      Real.exp (-(x 0 + 2)) ^ 2 * agl g φ (b4J x) := by
  let a := 2 • EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he := kMx hx
  have he0 : b4J x = bgO (a + x) := he.eq_of_nhds
  have hat : Qr (𝓡 2) (𝓡 n) φ (bgO (a + x)) := by
    rw [← he0]
    exact (hφ.contMDiffAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
      (kMw x))).mdifferentiableAt (by simp)
  have heφ : (φ ∘ b4J) =ᶠ[𝓝 x] (fun y => (φ ∘ bgO) (a + y)) :=
    he.mono (fun y hy => congrArg φ hy)
  rw [fEp g heφ,
    nVr g a x (hat.comp (a + x)
      (gnf.contMDiff.mdifferentiable (by simp) (a + x))),
    sQL g φ (a + x) hat, ← he0]
  have ha : (a + x) 0 = x 0 + 2 := by
    simp [a, EuclideanSpace.basisFun_apply, add_comm]
  rw [ha]
theorem nVt (g : RiemannianMetric n M) {φ : aW → M}
    (hφ : ContMDiffOn (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0}))
    (ai3 : ∀ b : M, ∀ z ∈ Metric.ball (0 : aW) 1 \ {0},
      φ z ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0)
    (b : M) (x : aW) (hx : 0 < x 0)
    (hb : φ (b4J x) ∈ (extChartAt (𝓡 n) b).source) :
    let U := extChartAt (𝓡 n) b ∘ (φ ∘ b4J)
    let Γ := abq.aaZ
      (g.c7 (extChartAt (𝓡 n) b).symm)
    ∑ i : Fin 2, ah8.aco Γ U
      (fun y => fderiv ℝ U y (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0 := by
  let a := 2 • EuclideanSpace.basisFun (Fin 2) ℝ 0
  let u := extChartAt (𝓡 n) b ∘ φ
  let U := extChartAt (𝓡 n) b ∘ (φ ∘ b4J)
  let w := u ∘ bgO
  let Γ := abq.aaZ
    (g.c7 (extChartAt (𝓡 n) b).symm)
  have he := kMx hx
  have he0 : b4J x = bgO (a + x) := he.eq_of_nhds
  have hr : bgO (a + x) ∈ Metric.ball (0 : aW) 1 \ {0} :=
    he0 ▸ kMw x
  have hbu : φ (bgO (a + x)) ∈ (extChartAt (𝓡 n) b).source := he0 ▸ hb
  have g9w := hφ.contMDiffAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hr)
  have hu : ContDiffAt ℝ 2 u (bgO (a + x)) :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (x := b) (n := ∞)
      (by simpa only [extChartAt_source] using hbu)).comp _ g9w)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hU : ContDiffAt ℝ 2 U x :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (x := b) (n := ∞)
      (by simpa only [extChartAt_source, Function.comp_def] using hb)).comp x
        (jij hφ x))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hτ := ai3 b (bgO (a + x)) hr hbu
  change (∑ i : Fin 2, ah8.aco Γ u
    (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (bgO (a + x))) = 0 at hτ
  simp only [Fin.sum_univ_two, ah8.aco, ckt hu] at hτ
  have hw := kK1 Γ hu
    (gnf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (sq_pos_of_pos (Real.exp_pos (-(a + x) 0))) (g9v (a + x))
    (sQK (a + x)) (by convert hτ using 1; abel)
  have heU : U =ᶠ[𝓝 x] (fun y => w (a + y)) :=
    he.mono (fun y hy => congrArg u hy)
  have hder : fderiv ℝ U x = fderiv ℝ w (a + x) :=
    heU.fderiv_eq.trans (fderiv_comp_add_left a)
  have eIO : fderiv ℝ (fderiv ℝ U) x = fderiv ℝ (fderiv ℝ w) (a + x) := by
    rw [heU.fderiv.fderiv_eq]
    have hf : fderiv ℝ (fun y => w (a + y)) = fun y => fderiv ℝ w (a + y) :=
      funext (fun _ => fderiv_comp_add_left a)
    rw [hf]
    exact fderiv_comp_add_left a
  change (∑ i : Fin 2, ah8.aco Γ U
    (fun y => fderiv ℝ U y (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (EuclideanSpace.basisFun (Fin 2) ℝ i) x) = 0
  simp only [Fin.sum_univ_two, ah8.aco, ckt hU,
    eIO, hder, heU.eq_of_nhds]
  convert hw using 1; abel
theorem nVu (g : RiemannianMetric n M) {φ : aW → M}
    (hφ : Qg (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0}))
    (hfinite : IntegrableOn (agl g φ) (Metric.ball (0 : aW) 1 \ {0})) :
    IntegrableOn (fun t => ∫ θ in 0..(2 * Real.pi),
      agl g (φ ∘ b4J) (ahY t θ)) (Ioi 0) := by
  let a := 2 • EuclideanSpace.basisFun (Fin 2) ℝ 0
  let S : Set aW := {x | 0 < x 0 ∧ x 1 ∈ Ioo (-Real.pi) Real.pi}
  let R := fun x : aW => Real.exp (-x 0) ^ 2 * agl g φ (bgO x)
  let Q := agl g (φ ∘ b4J)
  have hS : MeasurableSet S := by
    have hc (i : Fin 2) : Continuous (fun x : aW => x i) := by fun_prop
    exact ((isOpen_lt continuous_const (hc 0)).inter
      ((hc 1).isOpen_preimage _ isOpen_Ioo)).measurableSet
  have ha0 (x : aW) : (a + x) 0 = x 0 + 2 := by
    simp [a, EuclideanSpace.basisFun_apply, add_comm]
  have ha1 (x : aW) : (a + x) 1 = x 1 := by
    simp [a, EuclideanSpace.basisFun_apply]
  have hshift : (fun x => a + x) '' S ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    change 0 < (a + x) 0 ∧ (a + x) 1 ∈ Ioo (-Real.pi) Real.pi
    rw [ha0, ha1]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hiR : IntegrableOn (fun x => R (a + x)) S :=
    ((measurePreserving_add_left volume a).integrableOn_image (measurableEmbedding_addLeft a)).mp
      ((sQO hfinite).mono_set hshift)
  have hiQ : IntegrableOn Q S := hiR.congr (by
    filter_upwards [ae_restrict_mem hS] with x hx
    have he := (kMx hx.1).eq_of_nhds
    dsimp only [Q]
    rw [nVs g hφ hx.1]
    simp only [R, ha0, he, a])
  have hp (p : ℝ × ℝ) : Proofs.lT.bl5.symm p = ahY p.1 p.2 := by
    ext i
    fin_cases i <;> simp [Proofs.lT.bl5, ahY,
      EuclideanSpace.basisFun_apply]
  have hpre : Proofs.lT.bl5.symm ⁻¹' S =
      Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    rfl
  have hip := (Proofs.lT.d3n.symm.integrableOn_comp_preimage
    Proofs.lT.bl5.symm.measurableEmbedding).mpr hiQ
  rw [hpre] at hip
  change Integrable (Q ∘ Proofs.lT.bl5.symm)
    ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) at hip
  rw [← Measure.prod_restrict] at hip
  have hi := hip.integral_prod_left
  simp only [Function.comp_def, hp] at hi
  have hψ := jij hφ
  have hper (x : aW) :
      Q (x + (2 * Real.pi) • EuclideanSpace.basisFun (Fin 2) ℝ 1) = Q x := by
    let b := (2 * Real.pi) • EuclideanSpace.basisFun (Fin 2) ℝ 1
    have he : (fun y => (φ ∘ b4J) (b + y)) = φ ∘ b4J := by
      funext y
      dsimp only [Function.comp_def, b]
      rw [add_comm, kMy]
    have hh := nVr g b x ((hψ (b + x)).mdifferentiableAt (by simp))
    rw [he] at hh
    simpa only [Q, b, add_comm] using hh.symm
  have agL (t : ℝ) : (∫ θ in Ioo (-Real.pi) Real.pi, Q (ahY t θ)) =
      ∫ θ in 0..(2 * Real.pi), Q (ahY t θ) := by
    have sQP : Function.Periodic (fun θ => Q (ahY t θ)) (2 * Real.pi) := by
      intro θ
      have he : ahY t (θ + 2 * Real.pi) =
          ahY t θ + (2 * Real.pi) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        simp only [ahY, add_smul]
        abel
      dsimp only
      rw [he, hper]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have he : -Real.pi + 2 * Real.pi = Real.pi := by ring
    simpa only [he, zero_add] using sQP.intervalIntegral_add_eq (-Real.pi) 0
  simp_rw [agL] at hi
  exact hi
theorem nVv {z : aW} (hz : z ≠ 0)
    (cQ : ‖z‖ ≤ Real.exp (-2)) :
    ∃ θ ∈ Icc 0 (2 * Real.pi),
      b4J (ahY (-Real.log ‖z‖ - 2) θ) = z := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
  obtain ⟨θ, hθ, he⟩ := Proofs.lT.cOw ⟨(‖z‖⁻¹ : ℝ) • z, hn⟩
  refine ⟨θ, hθ, ?_⟩
  have ht : 0 ≤ -Real.log ‖z‖ - 2 := by
    have hh := (Real.log_le_iff_le_exp hzn).mpr cQ
    linarith only [hh]
  have hs (t : ℝ) : ahY t θ 1 = θ := by
    simp [ahY, EuclideanSpace.basisFun_apply]
  simp only [b4J, bgO, c7P, hs, nVq _ ht]
  rw [show -(-Real.log ‖z‖ - 2 + 2) = Real.log ‖z‖ by ring, Real.exp_log hzn, he]
  simp only [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Elliptic.aXR
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "L" => a3V (fun _ : Plane => (1 : Matrix (Fin 2) (Fin 2) ℝ))
  (fun _ : Fin 2 => fun _ : Plane => (0 : ℝ))
theorem sKF (u : Plane → ℝ) (a : Plane) (s : ℝ) (z : Plane) :
    L (fun y => u (a + s • y)) z = s ^ 2 * L u (a + s • z) := by
  have zF (f : Plane → ℝ) (x : Plane) : L f x =
      aeK 0 (aeK 0 f) x + aeK 1 (aeK 1 f) x := by
    simp [a3V, Matrix.one_apply, Fin.sum_univ_two]
  have jg (i : Fin 2) :
      aeK i (aeK i (fun y => u (a + s • y))) z =
        s ^ 2 * aeK i (aeK i u) (a + s • z) :=
    sJy u a s z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  rw [zF, zF]
  rw [jg, jg]
  ring
theorem sKn {u : Plane → ℝ} (hu : Qs ℝ ∞ u) (i : Fin 2) :
    L (aeK i u) = aeK i (L u) := by
  have zF (f : Plane → ℝ) : L f = fun x =>
      aeK 0 (aeK 0 f) x + aeK 1 (aeK 1 f) x := by
    ext x
    simp [a3V, Matrix.one_apply, Fin.sum_univ_two]
  rw [zF, zF]
  rw [fDY hu 0 i, fDY hu 1 i,
    fDY (aF7 hu 0) 0 i,
    fDY (aF7 hu 1) 1 i]
  funext x
  exact congrArg (fun A : Plane →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) (fderiv_fun_add
    ((aF7 (aF7 hu 0) 0).differentiable (by simp) x)
    ((aF7 (aF7 hu 1) 1).differentiable (by simp) x)).symm
theorem sKG :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Plane → ℝ},
      Qq ℝ ∞ u (Metric.ball 0 1) →
      EqOn (L u) (fun _ => 0) (Metric.ball 0 1) →
      MemLp u 2 (volume.restrict (Metric.ball 0 1)) →
      ∀ x ∈ Metric.closedBall 0 (1 / 2),
        u x ^ 2 ≤ C * ∫ y in Metric.ball 0 1, u y ^ 2 := by
  let O : Set Plane := Metric.ball 0 1
  let V : Set Plane := Metric.ball 0 (3 / 4)
  let K : Set Plane := Metric.closedBall 0 (1 / 2)
  have hVc : Qn (closure V) := by
    simpa only [V, closure_ball (0 : Plane) (by norm_num : (3 / 4 : ℝ) ≠ 0)] using
      isCompact_closedBall                       (0 : Plane) (3 / 4 : ℝ)
  have hVO : closure V ⊆ O :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hKV : K ⊆ V := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨q, C, hC, hbound⟩ := jhu
    Metric.isOpen_ball Metric.isOpen_ball hVc hVO (isCompact_closedBall _ _) hKV
    (fun _ : Plane => (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ : Fin 2 => fun _ : Plane => (0 : ℝ))
    (fun _ _ => contDiffOn_const) (fun _ _ => Matrix.PosDef.one)
    (fun _ => contDiffOn_const) 0
  refine ⟨C ^ 2, sq_pos_of_pos hC, ?_⟩
  intro u hu hzero hm x hx
  have hiter (j : ℕ) : EqOn (L^[j + 1] u) (fun _ => 0) O := by
    induction j with
    | zero => simpa using hzero
    | succ j ih =>
      have h := kLd (b := fun _ : Fin 2 => fun _ : Plane => (0 : ℝ))
        Metric.isOpen_ball
        (show EqOn (fun _ : Plane => (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ : Plane => (1 : Matrix (Fin 2) (Fin 2) ℝ)) O from fun _ _ => rfl)
        (fun _ _ _ => rfl) ih
      have hz : L (fun _ => 0) = fun _ => 0 := by
        have hp (i : Fin 2) : aeK i (fun _ : Plane => (0 : ℝ)) = fun _ => 0 := by
          ext z
          simp [aeK]
        ext y
        simp only [a3V, hp, mul_zero, Finset.sum_const_zero, zero_add]
      rw [hz] at h
      simpa only [Function.iterate_succ_apply'] using h
  have hsum : (∑ j ∈ Finset.range (q + 1),
      (eLpNorm (L^[j] u) 2 (volume.restrict V)).toReal) =
      (eLpNorm u 2 (volume.restrict V)).toReal := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have heq : (L^[k + 1] u) =ᵐ[volume.restrict V] fun _ => 0 := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
        exact hiter k (hVO (subset_closure hy))
      rw [eLpNorm_congr_ae heq]
      simp
    · simp
  have hb := hbound hu x hx
  rw [norm_iteratedFDeriv_zero, hsum] at hb
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le ENNReal.toReal_nonneg)).mpr hb
  have hmV := hm.mono_measure (Measure.restrict_mono (subset_closure.trans hVO) le_rfl)
  rw [mul_pow, cYk hmV, Real.norm_eq_abs, sq_abs] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
  exact integral_mono_measure (Measure.restrict_mono (subset_closure.trans hVO) le_rfl)
    (Eventually.of_forall fun y => sq_nonneg _) hm.integrable_sq
theorem sKH :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Plane → ℝ} (a : Plane) {R : ℝ}, 0 < R →
      Qq ℝ ∞ u (Metric.ball a R) →
      EqOn (L u) (fun _ => 0) (Metric.ball a R) →
      MemLp u 2 (volume.restrict (Metric.ball a R)) →
      ∀ x ∈ Metric.closedBall a (R / 2),
        R ^ 2 * u x ^ 2 ≤ C * ∫ y in Metric.ball a R, u y ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := sKG
  refine ⟨C, hC, ?_⟩
  intro u a R hR hu hzero hm x hx
  let A : Plane → Plane := fun y => a + R • y
  have hmap : MapsTo A (Metric.ball 0 1) (Metric.ball a R) := by
    intro y hy
    have h := mem_image_of_mem A hy
    rwa [g8P a hR, mul_one] at h
  have hpre : A ⁻¹' Metric.ball a R = Metric.ball 0 1 := by
    simpa only [mul_one] using enD a hR 1
  have hv : Qq ℝ ∞ (u ∘ A) (Metric.ball 0 1) :=
    hu.comp (contDiff_const.add (contDiff_id.const_smul R)).contDiffOn hmap
  have hz : EqOn (L (u ∘ A)) (fun _ => 0) (Metric.ball 0 1) := by
    intro y hy
    change L (fun w => u (a + R • w)) y = 0
    rw [sKF, hzero (hmap hy), mul_zero]
  have hvm : MemLp (u ∘ A) 2 (volume.restrict (Metric.ball 0 1)) := by
    have h := dxB hm a hR
    change MemLp (u ∘ A) 2 (volume.restrict (A ⁻¹' Metric.ball a R)) at h
    rwa [hpre] at h
  have him : A '' Metric.closedBall 0 (1 / 2) = Metric.closedBall a (R / 2) := by
    simpa only [mul_one_div] using jhm a hR (1 / 2)
  have aIa : x ∈ A '' Metric.closedBall 0 (1 / 2) := by rwa [him]
  obtain ⟨y, hy, hxy⟩ := aIa
  have hb := hbound hv hz hvm y hy
  have hi : R ^ 2 * (∫ y in Metric.ball 0 1, (u ∘ A) y ^ 2) =
      ∫ y in Metric.ball a R, u y ^ 2 := by
    rw [← integral_const_mul]
    simpa only [g8P a hR, mul_one, A, Function.comp_apply] using
      gmD (fun y => u y ^ 2) a hR (Metric.ball 0 1)
  have hs := mul_le_mul_of_nonneg_left hb (sq_nonneg R)
  change R ^ 2 * u (A y) ^ 2 ≤ R ^ 2 * (C * ∫ z in Metric.ball 0 1, (u ∘ A) z ^ 2) at hs
  rw [hxy, ← mul_assoc, mul_comm (R ^ 2) C, mul_assoc, hi] at hs
  exact hs
theorem sKv :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Plane → ℝ} (a : Plane) {R r : ℝ},
      0 < R → 0 < r → r ≤ R / 2 →
      Qq ℝ ∞ u (Metric.ball a R) →
      EqOn (L u) (fun _ => 0) (Metric.ball a R) →
      MemLp u 2 (volume.restrict (Metric.ball a R)) →
      (∫ y in Metric.ball a r, u y ^ 2) ≤
        C * (r / R) ^ 2 * ∫ y in Metric.ball a R, u y ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := sKH
  refine ⟨Real.pi * C, mul_pos Real.pi_pos hC, ?_⟩
  intro u a R r hR hr hrR hu hz hm
  let energy := ∫ y in Metric.ball a R, u y ^ 2
  have hpoint (x : Plane) (hx : x ∈ Metric.ball a r) :
      u x ^ 2 ≤ C * energy / R ^ 2 := by
    have hx' : x ∈ Metric.closedBall a (R / 2) :=
      Metric.closedBall_subset_closedBall hrR (Metric.ball_subset_closedBall hx)
    exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr
      (by simpa only [mul_comm (R ^ 2)] using hbound a hR hu hz hm x hx')
  have hsub : Metric.ball a r ⊆ Metric.ball a R :=
    Metric.ball_subset_ball (hrR.trans (by linarith))
  have hi := (hm.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_sq
  have hle := setIntegral_mono_on hi
    (integrableOn_const (μ := (volume : Measure Plane)) (measure_ball_lt_top.ne))
    Metric.isOpen_ball.measurableSet hpoint
  have hvol : volume.real (Metric.ball a r) = r ^ 2 * Real.pi := by
    simp only [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [setIntegral_const, hvol, smul_eq_mul] at hle
  exact hle.trans_eq (by dsimp only [energy]; rw [div_pow]; ring)
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem sKM (g : RiemannianMetric n M)
    {f : aZ → M} (hf : ContMDiff (𝓡 2) (𝓡 n) 1 f) :
    ∃ p : aZ, ∀ x : aZ,
      2 * aPv g f x ≤ 2 * aPv g f p := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set aZ).Nonempty from ⟨aF6, Set.mem_univ _⟩)
    (continuous_const.mul (g8N g hf)).continuousOn
  exact ⟨p, fun x => hp (Set.mem_univ x)⟩
theorem sKN (p : aZ) :
    (chartAt aW p).symm 0 = p := by
  rw [← M36.aVm p]
  exact (chartAt aW p).left_inv (mem_chart_source aW p)
theorem nTA (g : RiemannianMetric n M)
    {f : aZ → M} (hf : ContMDiff (𝓡 2) (𝓡 n) 1 f)
    (p : aZ) (s : ℝ) (z : aW) :
    agl g (fun y => f ((chartAt aW p).symm (s • y))) z =
      s ^ 2 * aPv g f ((chartAt aW p).symm (s • z)) *
        alG (s • z) := by
  have h := kLa g (f ∘ (chartAt aW p).symm)
    ((hf.comp ((aTh p).of_le (by simp))).mdifferentiable (by simp)) 0 s z
  simp only [zero_add, Function.comp_apply] at h
  rw [h, enC g f hf p]
  exact (mul_assoc _ _ _).symm
theorem jhv (g : RiemannianMetric n M)
    {f : aZ → M} (hf : ContMDiff (𝓡 2) (𝓡 n) 1 f)
    (p : aZ) {s : ℝ} (hs : 0 < s) :
    let v := fun z : aW => f ((chartAt aW p).symm (s • z))
    Integrable (agl g v) ∧
      (∫ z, agl g v z) = aOV g f := by
  intro v
  have hc := g8N g hf
  have hi := kLj p _ hc
  have sKO : Integrable (agl g (f ∘ (chartAt aW p).symm)) := by
    have heq : agl g (f ∘ (chartAt aW p).symm) =
        fun z => aPv g f ((chartAt aW p).symm z) *
          (16 / (‖z‖ ^ 2 + 4) ^ 2) := funext (enC g f hf p)
    rw [heq]
    exact hi
  have jg : agl g v = fun z =>
      s ^ 2 * agl g (f ∘ (chartAt aW p).symm) (s • z) := by
    funext z
    simpa only [zero_add, Function.comp_apply, v] using
      kLa g (f ∘ (chartAt aW p).symm)
        ((hf.comp ((aTh p).of_le (by simp))).mdifferentiable
          (by simp)) 0 s z
  constructor
  · rw [jg]
    exact (sKO.comp_smul hs.ne').const_mul _
  · rw [jg]
    have ht := gmD
      (agl g (f ∘ (chartAt aW p).symm)) 0 hs Set.univ
    have hsurj : Function.Surjective (fun z : aW => (0 : aW) + s • z) := by
      intro z
      refine ⟨s⁻¹ • z, ?_⟩
      simp only [zero_add, smul_inv_smul₀ hs.ne']
    rw [Set.image_univ_of_surjective hsurj, setIntegral_univ, setIntegral_univ] at ht
    simp only [zero_add] at ht
    rw [ht, kK4 g hf, kLk p _ hc]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => enC g f hf p z
theorem sKP (g : RiemannianMetric n M)
    {f : aZ → M} (hf : ContMDiff (𝓡 2) (𝓡 n) 1 f)
    (p : aZ)
    (hmax : ∀ x, 2 * aPv g f x ≤
      2 * aPv g f p)
    (hpos : 0 < 2 * aPv g f p) :
    let s := (Real.sqrt (2 * aPv g f p))⁻¹
    let v := fun z : aW => f ((chartAt aW p).symm (s • z))
    0 < s ∧
      (∀ z, 0 ≤ 2 * agl g v z / alG (s • z) ∧
        2 * agl g v z / alG (s • z) ≤ 1) ∧
      agl g v 0 = 1 / 2 ∧
      (∀ z, agl g v z ≤ 1 / 2) := by
  intro s v
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hnorm : s ^ 2 * (2 * aPv g f p) = 1 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hq (z : aW) :
      2 * agl g v z / alG (s • z) =
        s ^ 2 * (2 * aPv g f ((chartAt aW p).symm (s • z))) := by
    rw [nTA g hf p s z]
    field_simp [(buW.2 (s • z)).ne']
  have hbound (z : aW) :
      2 * agl g v z / alG (s • z) ≤ 1 := by
    rw [hq]
    exact (mul_le_mul_of_nonneg_left (hmax _) (sq_nonneg s)).trans_eq hnorm
  refine ⟨hs, fun z => ⟨?_, hbound z⟩, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) (ckr g v z))
      (buW.2 _).le
  · have h := hq 0
    simp only [smul_zero, sKN, alG, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add] at h
    norm_num at h
    nlinarith [hnorm]
  · intro z
    have xg : alG (s • z) ≤ 1 := by
      unfold alG
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg ‖s • z‖]
    have h := (div_le_iff₀ (buW.2 (s • z))).mp (hbound z)
    nlinarith
end PoincareMT.q6
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
private theorem sEC {κ ρ C : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hC : 0 < C) (hρC : ρ ≤ C)
    (abo : 6 / (κ * ρ) ≤ C) :
    1 / C - κ * C * ((1 - (1 - ρ / C) ^ 3) / 3) ≤ -(κ * ρ / 6) := by
  have hx0 : 0 ≤ ρ / C := div_nonneg hρ.le hC.le
  have hx1 : ρ / C ≤ 1 := (div_le_one hC).mpr hρC
  have hy0 : 0 ≤ 1 - ρ / C := sub_nonneg.mpr hx1
  have hy1 : 1 - ρ / C ≤ 1 := sub_le_self _ hx0
  have hy2 : (1 - ρ / C) ^ 2 ≤ 1 := by nlinarith
  have hy3 : (1 - ρ / C) ^ 3 ≤ 1 - ρ / C := by
    nlinarith [mul_le_mul_of_nonneg_right hy2 hy0]
  have am5 : ρ / C / 3 ≤ (1 - (1 - ρ / C) ^ 3) / 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left am5 (mul_nonneg hκ.le hC.le)
  have hcancel : κ * C * (ρ / C / 3) = κ * ρ / 3 := by field_simp
  rw [hcancel] at hmul
  have e8M : 6 ≤ C * (κ * ρ) := (div_le_iff₀ (mul_pos hκ hρ)).mp abo
  have yJ : 1 / C ≤ κ * ρ / 6 := by
    apply (div_le_div_iff₀ hC (by norm_num : (0 : ℝ) < 6)).mpr
    nlinarith only [e8M]
  linarith
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qi M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem sED
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (x : M) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hball : ∀ y, (g.edist y x).toReal ≤ ρ → ∀ u v,
      κ * (g.inner y u u * g.inner y v v - (g.inner y u v) ^ 2) ≤
        D.jW y u v u v)
    (p : M) (hp : max (4 * ρ / 3) (8 / (κ * ρ)) ≤ (g.edist p x).toReal) :
    ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧
      f x = (g.edist p x).toReal ∧
      (∀ y ∈ U, (g.edist p y).toReal ≤ f y) ∧
      g.inner x (D.gradient f x) (D.gradient f x) = 1 ∧
      ∀ w : Qe (𝓡 n) x,
        D.k8 f x w w ≤
          -(min (κ * ρ / 6) 1) * (g.inner x w w - (mvfderiv (𝓡 n) f x w) ^ 2) := by
  let a := min (κ * ρ / 6) 1
  let L := max (4 * ρ / 3) (8 / (κ * ρ))
  have hL : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hd : 0 < (g.edist p x).toReal := hL.trans_le hp
  have hpx : p ≠ x := by
    rintro rfl
    let := g.toMetricSpace
    change 0 < (EDist.edist p p).toReal at hd
    simp at hd
  have hρd : ρ ≤ (3 / 4) * (g.edist p x).toReal := by
    have h := (le_max_left _ _).trans hp
    change 4 * ρ / 3 ≤ (g.edist p x).toReal at h
    linarith
  have abo : 6 / (κ * ρ) ≤ (3 / 4) * (g.edist p x).toReal := by
    have h := (le_max_right _ _).trans hp
    change 8 / (κ * ρ) ≤ (g.edist p x).toReal at h
    have heq : 6 / (κ * ρ) = (3 / 4) * (8 / (κ * ρ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  obtain ⟨U, f, hU, hx, hf, ayF, arJ, hunit, agQ⟩ :=
    g.sEE
      D hcomplete hsec p x hpx hρ.le hρd hball
  refine ⟨U, f, hU, hx, hf, ayF, arJ, hunit, ?_⟩
  intro w
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have adx : 0 ≤ g.inner x w w - (mvfderiv (𝓡 n) f x w) ^ 2 := by
    have hcs := real_inner_mul_inner_self_le (D.gradient f x) w
    change g.inner x (D.gradient f x) w * g.inner x (D.gradient f x) w ≤
      g.inner x (D.gradient f x) (D.gradient f x) * g.inner x w w at hcs
    rw [hunit, one_mul, D.aha] at hcs
    nlinarith only [hcs]
  have hc := sEC hκ hρ
    (mul_pos (by norm_num) hd) hρd abo
  have hca : -(κ * ρ / 6) ≤ -a := neg_le_neg (min_le_left _ _)
  exact (agQ w).trans (mul_le_mul_of_nonneg_right (hc.trans hca) adx)
theorem sEw
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (x : M)
    (hpos : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∃ L : ℝ, 0 < L ∧ ∃ r : ℝ, 0 < r ∧
      ∀ y : M, (g.edist y x).toReal ≤ r →
        ∀ p : M, L ≤ (g.edist p x).toReal →
          ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ y ∈ U ∧
            Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧
            f y = (g.edist p y).toReal ∧
            (∀ z ∈ U, (g.edist p z).toReal ≤ f z) ∧
            g.inner y (D.gradient f y) (D.gradient f y) = 1 ∧
            ∀ w : Qe (𝓡 n) y,
              D.k8 f y w w ≤
                -a * (g.inner y w w - (mvfderiv (𝓡 n) f y w) ^ 2) := by
  obtain ⟨κ, hκ, R, hR, hball⟩ :=
    D.sEj x hpos
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  let L := max (4 * ρ / 3) (8 / (κ * ρ))
  have hL : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min (κ * ρ / 6) 1, lt_min (by positivity) zero_lt_one,
    min_le_right _ _, L + ρ, add_pos hL hρ, ρ, hρ, ?_⟩
  intro y hy p hp
  have sEF : ∀ z, (g.edist z y).toReal ≤ ρ → ∀ u v,
      κ * (g.inner z u u * g.inner z v v - (g.inner z u v) ^ 2) ≤
        D.jW z u v u v := by
    intro z hz u v
    apply hball z ?_ u v
    have ht := g.toReal_edist_triangle z y x
    change (g.edist y x).toReal ≤ R / 2 at hy
    change (g.edist z y).toReal ≤ R / 2 at hz
    linarith
  have hpy : L ≤ (g.edist p y).toReal := by
    have ht := g.toReal_edist_triangle p y x
    linarith
  exact g.sED
    D hcomplete hsec y hκ hρ sEF p hpy
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
theorem n4X {I : Type*}
    (M : I → vE) (F : I → Qk Plane S)
    (face : ((i : I) × (M i).Triangle) → auq S)
    (o7 : ∀ a, (face a).carrier =
      F a.1 '' convexHull ℝ (range (acE (M a.1) a.2))) (i : I) :
    F i '' (M i).tobzA.support = ⋃ t : (M i).Triangle, (face ⟨i, t⟩).carrier := by
  simp only [o7, ← image_iUnion, dNN]
variable [T2Space S]
theorem hoh {I J : Type*}
    (M : I → vE) (F : I → Qk Plane S)
    (face : ((i : I) × (M i).Triangle) → auq S)
    (hsource : ∀ i, (M i).tobzA.support ⊆ (F i).source)
    (o7 : ∀ a, (face a).carrier =
      F a.1 '' convexHull ℝ (range (acE (M a.1) a.2)))
    (cW : ∀ a b, a ≠ b → (face a).carrier ∩ (face b).carrier ⊆ frontier (face a).carrier)
    (ι : J → I) (i : I) (hi : ∀ j, i ≠ ι j) {q : S}
    (hq : q ∈ interior (⋃ j, F (ι j) '' (M (ι j)).tobzA.support)) :
    q ∉ F i '' (M i).tobzA.support := by
  rw [n4X M F face o7]
  intro hmem
  obtain ⟨t, ht⟩ := mem_iUnion.mp hmem
  have l7 : closure (interior (face ⟨i, t⟩).carrier) = (face ⟨i, t⟩).carrier := by
    rw [o7]
    exact ckN (F i) (acE (M i) t)
      ((aMZ (M i) t).trans (hsource i))
  have hdisj : Disjoint (interior (⋃ j, F (ι j) '' (M (ι j)).tobzA.support))
      (interior (face ⟨i, t⟩).carrier) := by
    apply disjoint_left.mpr
    intro z hz hzt
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (interior_subset hz)
    rw [n4X M F face o7] at hzj
    obtain ⟨u, hzu⟩ := mem_iUnion.mp hzj
    have hne : (⟨i, t⟩ : (i : I) × (M i).Triangle) ≠ ⟨ι j, u⟩ :=
      fun h => hi j (congrArg Sigma.fst h)
    exact (cW ⟨i, t⟩ ⟨ι j, u⟩ hne ⟨interior_subset hzt, hzu⟩).2 hzt
  have h := hdisj.closure_right isOpen_interior
  rw [l7] at h
  exact disjoint_left.mp h hq ht
end PoincareMT.Topology.Surface
end
section
open Set
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem kRu (f : Plane →ᵃ[ℝ] ℝ)
    (a b : Plane) (mD : f a * f b < 0) :
    auZ f a b = auZ f b a := by
  rcases mul_neg_iff.mp mD with h | h
  · exact auZ.jl5 f a b h.1 h.2
  · exact (auZ.jl5 f b a h.2 h.1).symm
private theorem n5K (f : Plane →ᵃ[ℝ] ℝ) (p : Fin 3 → Plane)
    (h01 : f (p 0) * f (p 1) < 0) (h02 : f (p 0) * f (p 2) < 0)
    (h12 : 0 ≤ f (p 1) * f (p 2))
    (i j : Fin 3) (mD : f (p i) * f (p j) < 0) :
    auZ f (p i) (p j) ∈
      [auZ f (p 0) (p 1), auZ f (p 0) (p 2)] := by
  have h10 := kRu f (p 0) (p 1) h01
  have h20 := kRu f (p 0) (p 2) h02
  fin_cases i <;> fin_cases j <;>
    norm_num only at mD <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
    first | exact Or.inl rfl | exact Or.inr rfl |
      exact Or.inl h10.symm | exact Or.inr h20.symm |
      exact False.elim (not_lt_of_ge h12 mD) |
      exact False.elim (not_lt_of_ge (by simpa [mul_comm] using h12) mD) | nlinarith
private theorem n5L (f : Plane →ᵃ[ℝ] ℝ) (p : Fin 3 → Plane)
    (h01 : f (p 0) * f (p 1) < 0) (h2 : f (p 2) = 0)
    (i j : Fin 3) (mD : f (p i) * f (p j) < 0) :
    auZ f (p i) (p j) ∈ [auZ f (p 0) (p 1)] := by
  have h10 := kRu f (p 0) (p 1) h01
  have h02 : 0 ≤ f (p 0) * f (p 2) := by rw [h2, mul_zero]
  have h12 : 0 ≤ f (p 1) * f (p 2) := by rw [h2, mul_zero]
  have h20 : 0 ≤ f (p 2) * f (p 0) := by rw [h2, zero_mul]
  have h21 : 0 ≤ f (p 2) * f (p 1) := by rw [h2, zero_mul]
  fin_cases i <;> fin_cases j <;> norm_num only at mD <;>
    simp only [List.mem_singleton] <;>
    first | rfl | exact h10.symm | nlinarith |
      exact False.elim (not_lt_of_ge h02 mD) |
      exact False.elim (not_lt_of_ge h12 mD) |
      exact False.elim (not_lt_of_ge h20 mD) |
      exact False.elim (not_lt_of_ge h21 mD)
private theorem tcx (M : vE) (f : Plane →ᵃ[ℝ] ℝ)
    (t : M.Triangle) (i j : Fin 3)
    (mD : f (M.position (M.akA t i)) *
      f (M.position (M.akA t j)) < 0) :
    Nonempty (M.gpB f t) ∨ Nonempty (M.gpC f t) ∨
      Nonempty (M.gpD f t) ∨ Nonempty (M.gpE f t) := by
  have aDj : i ≠ j := by
    rintro rfl
    exact (not_lt_of_ge (mul_self_nonneg _)) mD
  obtain ⟨e, he0, he1⟩ : ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by
    exact (by decide : ∀ i j : Fin 3, i ≠ j →
      ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j) i j aDj
  rw [← he0, ← he1] at mD
  rcases mul_neg_iff.mp mD with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rcases lt_trichotomy (f (M.position (M.akA t (e 2)))) 0 with h2 | h2 | h2
    · exact Or.inl ⟨⟨e, h0, h1, h2⟩⟩
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e, h0, h1, h2⟩⟩))
    · apply Or.inr ∘ Or.inl
      refine ⟨⟨(Equiv.swap 0 1).trans e, ?_, ?_, ?_⟩⟩
      · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h1
      · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h0
      · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h2
  · rcases lt_trichotomy (f (M.position (M.akA t (e 2)))) 0 with h2 | h2 | h2
    · apply Or.inl
      refine ⟨⟨(Equiv.swap 0 1).trans e, ?_, ?_, ?_⟩⟩
      · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h1
      · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h0
      · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h2
    · exact Or.inr (Or.inr (Or.inr ⟨⟨e, h0, h1, h2⟩⟩))
    · exact Or.inr (Or.inl ⟨⟨e, h0, h1, h2⟩⟩)
theorem tcy (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {a b : M.Vertex}
    (ha : a ∈ t.1) (hb : b ∈ t.1)
    (mD : f (M.position a) * f (M.position b) < 0) :
    auZ f (M.position a) (M.position b) ∈
      bmd M f t := by
  obtain ⟨i, rfl⟩ := (M.b0h t ▸ ha : a ∈ range (M.akA t))
  obtain ⟨j, rfl⟩ := (M.b0h t ▸ hb : b ∈ range (M.akA t))
  unfold bmd
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      n5K f (M.position ∘ M.akA t ∘ o.perm)
        (mul_neg_of_pos_of_neg o.positive o.dNQ)
        (mul_neg_of_pos_of_neg o.positive o.eoS)
        (mul_nonneg_of_nonpos_of_nonpos o.dNQ.le o.eoS.le)
        (o.perm.symm i) (o.perm.symm j) (by simpa using mD)
  · let o := Classical.choice hn
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      n5K f (M.position ∘ M.akA t ∘ o.perm)
        (mul_neg_of_neg_of_pos o.negative o.cY0)
        (mul_neg_of_neg_of_pos o.negative o.dkZ)
        (mul_nonneg o.cY0.le o.dkZ.le)
        (o.perm.symm i) (o.perm.symm j) (by simpa using mD)
  · let o := Classical.choice hep
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      n5L f (M.position ∘ M.akA t ∘ o.perm)
        (mul_neg_of_pos_of_neg o.positive o.negative) o.zero
        (o.perm.symm i) (o.perm.symm j) (by simpa using mD)
  · let o := Classical.choice hen
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      n5L f (M.position ∘ M.akA t ∘ o.perm)
        (mul_neg_of_neg_of_pos o.negative o.positive) o.zero
        (o.perm.symm i) (o.perm.symm j) (by simpa using mD)
  · exact False.elim ((tcx M f t i j mD).elim hp
      (fun h => h.elim hn (fun h => h.elim hep hen)))
theorem tcz (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t) (u : M.Triangle)
    (hu : q ∈ convexHull ℝ (range (acE M u))) :
    q ∈ bmd M f u := by
  obtain ⟨a, ha, b, hb, mD, rfl⟩ := n5M M f t hq
  have hab : a ≠ b := by
    rintro rfl
    exact (not_lt_of_ge (mul_self_nonneg _)) mD
  have acW := n5N f _ _ mD
  have gpF := jl2 M t u ha hb hab acW hu
  exact tcy M f u gpF.1 gpF.2 mD
theorem n5O (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t) (u : M.Triangle) :
    q ∈ bmd M f u ↔
      q ∈ convexHull ℝ (range (acE M u)) := by
  constructor
  · intro hqu
    exact ((finite_range _).isClosed_convexHull ℝ).frontier_subset
      (eJX M f u hqu).1
  · exact tcz M f t hq u
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem kRi (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) (v : M.Vertex) (hv : v ∈ t.1) :
    ∃ u : (M.aQn f).Triangle, M.bmc f v ∈ u.1 := by
  obtain ⟨i, rfl⟩ := (M.b0h t ▸ hv : v ∈ range (M.akA t))
  have hmem : M.position (M.akA t i) ∈
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) :=
    subset_convexHull ℝ _ ⟨_, M.bbU t i, rfl⟩
  rw [← M.jl0 f t] at hmem
  obtain ⟨s, hmem⟩ := mem_iUnion.mp hmem
  obtain ⟨hs, hmem⟩ := mem_iUnion.mp hmem
  exact ⟨⟨s, M.dkY f |>.mpr ⟨t, hs⟩⟩,
    M.kRj f t i hs hmem⟩
theorem n5v (M : vE)
    (lines : List (Plane →ᵃ[ℝ] ℝ)) (t : M.Triangle) (v : M.Vertex) (hv : v ∈ t.1) :
    ∃ u : (M.ac7 lines).Triangle,
      ∃ w : (M.ac7 lines).Vertex, w ∈ u.1 ∧
        (M.ac7 lines).position w = M.position v := by
  induction lines generalizing M with
  | nil => exact ⟨t, v, hv, rfl⟩
  | cons f fs ih =>
    obtain ⟨u, hu⟩ := kRi M f t v hv
    exact ih (M.aQn f) u (M.bmc f v) hu
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
theorem jlZ
    (g : RiemannianMetric 2 S) (F : Qk Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ)
    (hF : Qg (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qg (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (t : M.Triangle) (v : M.Vertex) (hv : v ∈ t.1) :
    afF g F (M.aQn f) (F (M.position v)) =
      afF g F M (F (M.position v)) := by
  have dNP : M.position v ∈ F.source := by
    apply hM
    apply aMZ M t
    rw [aJD]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  rw [n5w g F M f hF hFi hM, add_eq_left]
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro q hq
  have hqu := List.mem_toFinset.mp hq
  have aWh : q ∈ F.source := hM (aMZ M u
    (((finite_range _).isClosed_convexHull ℝ).frontier_subset
      (eJX M f u hqu).1))
  rw [if_neg]
  intro heq
  exact kRk M f u hqu t v hv
    (F.injOn aWh dNP heq)
theorem jl1
    (g : RiemannianMetric 2 S) (F : Qk Plane S)
    (M : vE) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qg (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qg (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (t : M.Triangle) (v : M.Vertex) (hv : v ∈ t.1) :
    afF g F (M.ac7 lines) (F (M.position v)) =
      afF g F M (F (M.position v)) := by
  induction lines generalizing M with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨u, hu⟩ := kRi M f t v hv
    have hsource : (M.aQn f).tobzA.support ⊆ F.source := by
      rw [M.eoR f]
      exact hM
    change afF g F ((M.aQn f).ac7 fs)
      (F ((M.aQn f).position (M.bmc f v))) = _
    rw [ih (M.aQn f) hsource u (M.bmc f v) hu]
    exact jlZ g F M f hF hFi hM t v hv
end PoincareMT.Topology.Surface
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qc Plane S] [Qd (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem cYO (g : RiemannianMetric 2 S) (q : S) :
    avo g T.refinement.coordinates T.refinement.basis q =
      ∑ i : T.Parent, afF g (T.a7z i)
        (T.refinement.mesh i) q :=
  s7N g T.a7z T.refinement.mesh q
omit [T2Space S] in
theorem fFO
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (i : T.Parent)
    (hq : q.1 ∈ T.a7z i '' (T.refinement.mesh i).tobzA.support) :
    ∃ (t : (T.refinement.mesh i).Triangle) (v : (T.refinement.mesh i).Vertex),
      v ∈ t.1 ∧ T.a7z i ((T.refinement.mesh i).position v) = q.1 :=
  s9n T.refinement.mesh T.a7z T.refinement.face
    (T.refinement.dyk T.dyl) T.refinement.aCZ
    T.refinement.amf T.refinement.bH3 T.refinement.intersections q i hq
variable [Qf S] [Qh S] [T3Space S] [CompactSpace S]
theorem s8d
    {g : RiemannianMetric 2 S} (D : aO g) :
    letI := Fintype.ofFinite (Euler.ali T.refinement.coordinates T.refinement.basis)
    (∫ x, D.aF x ∂g.e6) =
      4 * Real.pi * ((Nat.card (Euler.ali
        T.refinement.coordinates T.refinement.basis) : ℝ) -
          Nat.card (aSA T.refinement.face) + Nat.card T.refinement.Child) +
      2 * (∑ v : Euler.ali T.refinement.coordinates T.refinement.basis,
        ((∑ i : T.Parent, afF g (T.a7z i)
          (T.refinement.mesh i) v.1) - 2 * Real.pi)) := by
  have h := n3L T.refinement.face
    T.refinement.coordinates T.refinement.basis (fun a => T.n3M a.1)
    (fun a => T.n3N a.1) T.refinement.ayI T.refinement.aCZ
    T.refinement.amf T.refinement.bH3 T.refinement.intersections
    T.refinement.bmb T.refinement.cover D
  simpa only [T.cYO] using h
theorem s8e [ConnectedSpace S]
    {g : RiemannianMetric 2 S} (D : aO g) :
    letI := Fintype.ofFinite (Euler.ali T.refinement.coordinates T.refinement.basis)
    (∫ x, D.aF x ∂g.e6) ≤ 8 * Real.pi +
      2 * (∑ v : Euler.ali T.refinement.coordinates T.refinement.basis,
        ((∑ i : T.Parent, afF g (T.a7z i)
          (T.refinement.mesh i) v.1) - 2 * Real.pi)) := by
  have h := s9o T.refinement.face
    T.refinement.coordinates T.refinement.basis (fun a => T.n3M a.1)
    (fun a => T.n3N a.1) T.refinement.ayI T.refinement.aCZ
    T.refinement.amf T.refinement.bH3 T.refinement.intersections
    T.refinement.bmb T.refinement.cover D
  simpa only [T.cYO] using h
end PoincareMT.Topology.Surface.awe
namespace PoincareMT.Topology.Surface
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
theorem zPh
    {v : E3} (hv : ‖v‖ = 1) (b w : Real) (hw : 0 < w)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (B Q : Qp (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    {E : Set E3} (hE : ∀ y ∈ E, inner Real v y ≤ b)
    (hB : B '' sphere (0 : E3) 1 = E ∪
      Q.symm '' (agE hv b w hw.ne' A '' ah3 v)) :
    ∀ y ∈ B '' closedBall (0 : E3) 1, inner Real v y ≤ b + 2 * w := by
  have hsurj : Surjective (innerSL Real v) := by
    intro t
    refine ⟨t • v, ?_⟩
    simp [hv]
  apply Saddle.Wall.Side.zMB
    ((isCompact_closedBall (0 : E3) 1).image B.continuous)
    (innerSL Real v) (innerSL Real v).continuous ((innerSL Real v).isOpenMap hsurj)
  intro y hy
  change y ∈ frontier (B.toHomeomorph '' closedBall (0 : E3) 1) at hy
  rw [← B.toHomeomorph.image_frontier, frontier_closedBall _ one_ne_zero] at hy
  change y ∈ B '' sphere (0 : E3) 1 at hy
  rw [hB] at hy
  rcases hy with hy | ⟨z, hz, rfl⟩
  · have hh := hE y hy
    change inner Real v y ≤ _
    linarith
  · have hh := (abs_le.mp (Reverse.dWF hv b w hw.ne' A hz).2.2).2
    rw [abs_of_pos hw] at hh
    have hinv : inner Real v (Q.symm z) = inner Real v z := by
      rw [← hQ (Q.symm z), Q.apply_symm_apply]
    change inner Real v (Q.symm z) ≤ _
    rw [hinv]
    linarith
theorem qxV
    {v : E3}
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (B : Qp (𝓡 3) (𝓡 3) E3 E3 ∞)
    (fq : ∀ y ∈ B '' sphere (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1) :
    ∀ y ∈ B '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 := by
  let P := (Hemisphere.Plane v).orthogonalProjectionOnto
  have hsurj : Surjective P := fun x => ⟨x, by simp [P]⟩
  have hb := Reverse.mvH B.toHomeomorph
    (fun y => A.symm (P y)) (A.symm.continuous.comp P.continuous)
    (A.symm.toHomeomorph.isOpenMap.comp (P.isOpenMap hsurj)) zero_le_one (by
      intro y hy
      obtain ⟨q, hq, heq⟩ := fq y hy
      rw [← heq, A.symm_apply_apply]
      exact mem_closedBall_zero_iff.mp hq)
  intro y hy
  exact ⟨A.symm (P y), mem_closedBall_zero_iff.mpr (hb y hy), A.apply_symm_apply _⟩
theorem qxT
    {v : E3} {b : Real}
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (B N Q : Qp (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hN : EqOn N Q {y | b ≤ inner Real v y})
    (fq : ∀ y ∈ (B.trans N) '' sphere (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1)
    {y : E3} (hy : y ∈ B '' closedBall (0 : E3) 1) (ju : b ≤ inner Real v y) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (Q y) ∈ A '' closedBall 0 1 := by
  rw [← hN ju]
  apply qxV A (B.trans N) fq
  change N y ∈ (N ∘ B) '' closedBall (0 : E3) 1
  rw [image_comp]
  exact mem_image_of_mem N hy
theorem zPg
    {v : E3} {b c : Real}
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (B N Q : Qp (𝓡 3) (𝓡 3) E3 E3 ∞)
    {E Δ rE : Set E3}
    (hB : B '' sphere (0 : E3) 1 = E ∪ Δ)
    (hN : EqOn N Q {y | b ≤ inner Real v y})
    (aAx : ∀ y ∈ (B.trans N) '' sphere (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1)
    (ju : ∀ y ∈ B '' closedBall (0 : E3) 1, inner Real v y ≤ c)
    (sW : ∀ y ∈ rE, b ≤ inner Real v y)
    (kO : ∀ y ∈ rE, inner Real v y ≤ c →
      (Hemisphere.Plane v).orthogonalProjectionOnto (Q y) ∉ A '' ball 0 1)
    (aph : E ∩ rE ⊆ Δ) :
    (B '' closedBall (0 : E3) 1) ∩ rE ⊆ Δ := by
  rintro y ⟨hy, cDs⟩
  have zPy : y ∉ B '' ball (0 : E3) 1 := by
    intro eAy
    have b7c : N y ∈ (B.trans N) '' ball (0 : E3) 1 := by
      change N y ∈ (N ∘ B) '' ball (0 : E3) 1
      rw [image_comp]
      exact mem_image_of_mem N eAy
    have hp := Reverse.mvI A (B.trans N).toHomeomorph
      (qxV A (B.trans N) aAx) b7c
    rw [hN (sW y cDs)] at hp
    exact kO y cDs (ju y hy) hp
  have fq : y ∈ B '' sphere (0 : E3) 1 := by
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
    exact le_antisymm (mem_closedBall_zero_iff.mp hx)
      (le_of_not_gt (fun hh => zPy ⟨x, mem_ball_zero_iff.mpr hh, rfl⟩))
  rw [hB] at fq
  exact fq.elim (fun hh => aph ⟨hh, cDs⟩) id
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Qi S2 := isConnected_iff_connectedSpace.mp
  (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [E3])
    (0 : E3) zero_le_one)
private theorem zV3
    {X : Type*} [Qb X] {C U : Set X}
    (hC : IsPreconnected C) (hU : IsOpen U)
    (hUC : closure U ⊆ C) (hF : IsPreconnected (frontier U)) :
    IsPreconnected (C ∩ Uᶜ) := by
  apply isPreconnected_closed_iff.mpr
  intro t t' ht ht' hcover hCt qz7
  by_contra nZ
  have hFC : frontier U ⊆ C ∩ Uᶜ := by
    intro x hx
    rw [hU.frontier_eq] at hx
    exact ⟨hUC hx.1, hx.2⟩
  have c14 : frontier U ⊆ t ∪ t' := hFC.trans hcover
  have kH : frontier U ⊆ t ∨ frontier U ⊆ t' := by
    by_cases hFt : (frontier U ∩ t).Nonempty
    · left
      intro x hx
      by_contra hxt
      have hxt' := (c14 hx).resolve_left hxt
      obtain ⟨y, hy, hyt, hyt'⟩ := isPreconnected_closed_iff.mp hF
        t t' ht ht' c14 hFt ⟨x, hx, hxt'⟩
      exact nZ ⟨y, hFC hy, hyt, hyt'⟩
    · right
      intro x hx
      exact (c14 hx).resolve_left (fun hxt => hFt ⟨x, hx, hxt⟩)
  have hremove : ∀ (s s' : Set X), IsClosed s → IsClosed s' →
      C ∩ Uᶜ ⊆ s ∪ s' → (C ∩ Uᶜ ∩ s).Nonempty →
      (C ∩ Uᶜ ∩ s').Nonempty → frontier U ⊆ s →
      (C ∩ Uᶜ ∩ (s ∩ s')).Nonempty := by
    intro s s' hs hs' hcov hCs zV4 hFs
    have hcov' : C ⊆ (s ∪ closure U) ∪ (s' ∩ Uᶜ) := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl (Or.inr (subset_closure hxU))
      · rcases hcov ⟨hx, hxU⟩ with hxs | hxs'
        · exact Or.inl (Or.inl hxs)
        · exact Or.inr ⟨hxs', hxU⟩
    obtain ⟨x, hxC, hxs, hxs', hxU⟩ := isPreconnected_closed_iff.mp hC
      (s ∪ closure U) (s' ∩ Uᶜ) (hs.union isClosed_closure)
      (hs'.inter hU.isClosed_compl) hcov'
      (hCs.mono (fun _ hx => ⟨hx.1.1, Or.inl hx.2⟩))
      (zV4.mono (fun _ hx => ⟨hx.1.1, hx.2, hx.1.2⟩))
    refine ⟨x, ⟨hxC, hxU⟩, ?_, hxs'⟩
    exact hxs.elim id (fun an3 => hFs (by rw [hU.frontier_eq]; exact ⟨an3, hxU⟩))
  rcases kH with hFt | zV5
  · exact nZ (hremove t t' ht ht' hcover hCt qz7 hFt)
  · have asK : C ∩ Uᶜ ⊆ t' ∪ t := by simpa only [union_comm] using hcover
    obtain ⟨x, hx, hxt', hxt⟩ := hremove t' t ht' ht asK qz7 hCt zV5
    exact nZ ⟨x, hx, hxt, hxt'⟩
namespace amr
variable {v : E3}
def a4M : {f g : S2 → E3} → amr v f g → Prop
  | _, _, .refl _ => True
  | _, _, .minus S next => next.aIS S.dGX ∧ next.a4M
  | _, _, .plus S next => next.aIS S.dGW ∧ next.a4M
theorem aIS.mono {f g : S2 → E3} {P : amr v f g}
    {B C : Set Real} (hP : P.aIS B) (hCB : C ⊆ B) : P.aIS C := by
  induction P with
  | refl => trivial
  | minus S next ih => exact ⟨fun k hk => hP.1 k (hCB hk), ih hP.2⟩
  | plus S next ih => exact ⟨fun k hk => hP.1 k (hCB hk), ih hP.2⟩
theorem j8J
    {f g : S2 → E3} (P : amr v f g) {B : Set Real}
    (cLc : P.aIS B) {K : Set S2} (hK : IsPreconnected K)
    (ju : ∀ p ∈ K, inner Real v (f p) ∈ B) :
    (K ⊆ interior P.core ∧ ∀ p ∈ K, g =ᶠ[𝓝 p] f) ∨ Disjoint K P.core := by
  induction P with
  | refl => exact Or.inl ⟨by simp [core], fun _ _ => Filter.EventuallyEq.rfl⟩
  | minus S next ih =>
    rcases S.qzU hK
      (fun p hp => cLc.1 _ (ju p hp)) with ⟨hM, cix⟩ | ⟨hP, aQg⟩
    · have aGe : ∀ p ∈ K, inner Real v (S.ayM p) ∈ B := by
        intro p hp
        rw [(cix p hp).self_of_nhds]
        exact ju p hp
      rcases ih cLc.2 aGe with ⟨lP, heq⟩ | hdis
      · refine Or.inl ⟨?_, fun p hp => (heq p hp).trans (cix p hp)⟩
        intro p hp
        rw [core, interior_inter]
        exact ⟨lP hp, by
          rw [← S.ap9.cbD S.cDi rfl]
          exact hM hp⟩
      · exact Or.inr (hdis.mono_right inter_subset_left)
    · apply Or.inr
      apply S.eeW.symm.mono
        (hP.trans (image_mono ball_subset_closedBall)) inter_subset_right
  | plus S next ih =>
    rcases S.qzU hK
      (fun p hp => cLc.1 _ (ju p hp)) with ⟨hM, cix⟩ | ⟨hP, aQg⟩
    · apply Or.inr
      apply S.eeW.mono
        (hM.trans (image_mono ball_subset_closedBall)) inter_subset_right
    · have aGe : ∀ p ∈ K, inner Real v (S.ay8 p) ∈ B := by
        intro p hp
        rw [(aQg p hp).self_of_nhds]
        exact ju p hp
      rcases ih cLc.2 aGe with ⟨lP, heq⟩ | hdis
      · refine Or.inl ⟨?_, fun p hp => (heq p hp).trans (aQg p hp)⟩
        intro p hp
        rw [core, interior_inter]
        exact ⟨lP hp, by
          rw [← S.apw.cbD S.cDj rfl]
          exact hP hp⟩
      · exact Or.inr (hdis.mono_right inter_subset_left)
private theorem qz8
    {C : Set S2} (hC : IsConnected C) (d : Qk E2 S2)
    (hds : closedBall 0 1 ⊆ d.source)
    (hd : Qg (𝓡 2) (𝓡 2) ∞ d d.source)
    (hdi : Qg (𝓡 2) (𝓡 2) ∞ d.symm d.target)
    (arx : d '' closedBall 0 1 ⊆ interior C ∨ Disjoint (d '' closedBall 0 1) C) :
    IsConnected (C ∩ (d '' ball 0 1)ᶜ) := by
  rcases arx with hin | hout
  · have hopen := d.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hds)
    have cW : IsConnected (frontier (d '' ball 0 1)) := by
      rw [bBe.dcV zero_lt_one d hds hd hdi]
      exact (isConnected_sphere (E := E2)
        (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one).image d
        (d.continuousOn.mono (sphere_subset_closedBall.trans hds))
    have hclosure : closure (d '' ball 0 1) ⊆ C := by
      rw [bBe.cnm zero_lt_one d hds]
      exact hin.trans interior_subset
    refine ⟨?_, zV3 hC.isPreconnected hopen
      hclosure cW.isPreconnected⟩
    obtain ⟨p, hp⟩ := cW.nonempty
    rw [hopen.frontier_eq] at hp
    exact ⟨p, hclosure hp.1, hp.2⟩
  · have heq : C ∩ (d '' ball 0 1)ᶜ = C := by
      apply inter_eq_left.mpr
      intro p hp aj9
      exact Set.disjoint_left.mp hout (image_mono ball_subset_closedBall aj9) hp
    rwa [heq]
theorem cKi {f g : S2 → E3}
    (P : amr v f g) (adJ : P.a4M) : IsConnected P.core := by
  induction P with
  | refl => exact isConnected_univ
  | minus S next ih =>
    have hconn : IsPreconnected (S.aWH '' closedBall 0 1) :=
      ((isConnected_closedBall (by norm_num : (0 : Real) ≤ 1)).image S.aWH
        (S.aWH.continuousOn.mono S.eYE)).isPreconnected
    have ju : ∀ p ∈ S.aWH '' closedBall 0 1,
        inner Real v (S.ayM p) ∈ S.dGX := by
      rintro p ⟨x, hx, rfl⟩
      rw [S.dsd x hx]
      exact ⟨x, hx, rfl⟩
    have hpos := next.j8J adJ.1 hconn ju
    have hconnected := qz8 (ih adJ.2) S.aWH
      S.eYE S.iHY S.iH1 (hpos.imp And.left id)
    simpa only [core, S.f3s, compl_compl] using hconnected
  | plus S next ih =>
    have hconn : IsPreconnected (S.aWI '' closedBall 0 1) :=
      ((isConnected_closedBall (by norm_num : (0 : Real) ≤ 1)).image S.aWI
        (S.aWI.continuousOn.mono S.eYF)).isPreconnected
    have ju : ∀ p ∈ S.aWI '' closedBall 0 1,
        inner Real v (S.ay8 p) ∈ S.dGW := by
      rintro p ⟨x, hx, rfl⟩
      rw [S.dsf x hx]
      exact ⟨x, hx, rfl⟩
    have hpos := next.j8J adJ.1 hconn ju
    have hconnected := qz8 (ih adJ.2) S.aWI
      S.eYF S.iHZ S.iH2 (hpos.imp And.left id)
    simpa only [core, S.f3t, compl_compl] using hconnected
end amr
namespace beu
variable {v : E3} {A : Finset Real} {f g : S2 → E3} {B : Set Real}
theorem aIS.union {tree : beu v A f} {C : Set Real}
    (hB : tree.aIS B) (hC : tree.aIS C) : tree.aIS (B ∪ C) := by
  induction tree with
  | leaf => trivial
  | branch hc hsep S minus plus ihM ihP =>
    exact ⟨fun k hk => hk.elim (hB.1 k) (hC.1 k),
      ihM hB.2.1 hC.2.1, ihP hB.2.2 hC.2.2⟩
theorem zVC
    (tree : beu v A f) (hg : g ∈ tree.leaves)
    (cLc : tree.aIS B) (adJ : tree.a4M) :
    ∃ P : amr v f g, P.aIS B ∧ P.a4M := by
  induction tree generalizing B with
  | leaf hf hav =>
    simp only [leaves, List.mem_singleton] at hg
    subst g
    exact ⟨.refl _, trivial, trivial⟩
  | branch hc hsep S minus plus ihM ihP =>
    rcases List.mem_append.mp hg with hM | hP
    · obtain ⟨P, hPB, hPC⟩ := ihM hM (cLc.2.1.union adJ.1) adJ.2.2.1
      exact ⟨.minus S P, ⟨cLc.1, hPB.mono subset_union_left⟩,
        ⟨hPB.mono subset_union_right, hPC⟩⟩
    · obtain ⟨P, hPB, hPC⟩ := ihP hP (cLc.2.2.union adJ.2.1) adJ.2.2.2
      exact ⟨.plus S P, ⟨cLc.1, hPB.mono subset_union_left⟩,
        ⟨hPB.mono subset_union_right, hPC⟩⟩
end beu
end Poincare.Manifold.kG
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zT2
    {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
    (aG6 a8B : Qp (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aec : aG6 '' sphere (0 : E3) 1 = range S.ayM)
    (aeB : a8B '' sphere (0 : E3) 1 = range S.ay8) :
    Disjoint (aG6 '' closedBall (0 : E3) 1) (range S.ay8) ∨
      Disjoint (a8B '' closedBall (0 : E3) 1) (range S.ayM) := by
  have qzu (B : Qp (𝓡 3) (𝓡 3) E3 E3 ∞) :
      Disjoint (B '' ball (0 : E3) 1) (B '' sphere (0 : E3) 1) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
    have he' := B.injective he
    subst z
    exact (ne_of_lt (mem_ball_zero_iff.mp hx)) (mem_sphere_zero_iff_norm.mp hz)
  rw [← aec, ← aeB]
  rcases S.zTT aG6 a8B aec aeB with hd | hm | hp
  · exact Or.inl (hd.mono_right (image_mono sphere_subset_closedBall))
  · exact Or.inl ((qzu a8B).mono_left hm)
  · exact Or.inr ((qzu aG6).mono_left hp)
end Poincare.Manifold.kG.aAp
end
