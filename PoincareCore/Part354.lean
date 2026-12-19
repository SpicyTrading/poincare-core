/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PoincareCore.Part348
import PoincareCore.Part349
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => ContinuousOn
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => ContDiff
local notation:max "Qi" => TangentBundle
local notation:max "Qj" => ContMDiff
local notation:max "Ql" => Continuous
local notation:max "Qm" => IsCompact
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => ContMDiffAt
local notation:max "Qr" => BorelSpace
local notation:max "Qs" => AddCircle
local notation:max "Qt" => DifferentiableAt
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => LocallyCompactSpace
local notation:max "Qw" => NormedSpace
local notation:max "Qx" => HasCompactSupport
local notation:max "Qy" => IsContinuousRiemannianBundle
local notation:max "Qz" => OpenPartialHomeomorph
local notation:max "Ja" => ConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Filter MeasureTheory
open Poincare.apI Poincare.GromovHausdorff
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology BigOperators
theorem PoincareMT.RiemannianMetric.sq3
    {M : ℕ → Type}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M j)]
    [∀ j, IsManifold (𝓡 3) ∞ (M j)] [∀ j, PreconnectedSpace (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric 3 (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hcomplete : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j x (v w : TangentSpace (𝓡 3) x),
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
    ∃ (B : Y.carrier → ℝ) (y : Y.carrier) (b ρ : ℝ)
      (φ : ℕ → ℕ) (ref q : ∀ j, M (φ j)),
      (∀ x, 0 < B x ∧ 2 * B x ≤ cap) ∧
      (∀ x z : Y.carrier, 0 < dist x z → dist x z < 2 * B x →
        aNs aMd x z) ∧
      (∀ x : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
        (∀ z : Y.carrier, 0 < dist x z → dist x z < 2 * a →
          aNs aMd x z) → a ≤ B x) ∧
      y ∈ Metric.closedBall Y.base R ∧
      (∀ z : Y.carrier, z ≠ y → B z / 4 ≤ dist z y) ∧
      0 < b ∧ b ≤ cap ∧ 0 < ρ ∧ ρ < b / 8 ∧
      (∀ z : Y.carrier, 0 < dist y z → dist y z ≤ b →
        aNs aJv y z) ∧
      StrictMono φ ∧
      Tendsto (fun j => ((g (φ j)).edist (p (φ j)) (ref j)).toReal)
        atTop (𝓝 (dist Y.base y)) ∧
      aVe
        (fun j => (g (φ j)).toBasedMetricSpace (ref j)) (Y.bsk y) ∧
      (∀ j, letI := (g (φ j)).toMetricSpace
        dist (ref j) (q j) ≤ ρ ∧
        aoR c b (q j) ≤ aoR c b (ref j) ∧
        ∀ z : M (φ j), dist (ref j) z ≤ ρ →
          aoR c b (q j) ≤ 2 * aoR c b z) ∧
      (∀ j, letI := (g (φ j)).toMetricSpace
        0 < aoR c b (q j)) ∧
      Tendsto (fun j => letI := (g (φ j)).toMetricSpace
        aoR c b (ref j)) atTop (𝓝 0) ∧
      Tendsto (fun j => letI := (g (φ j)).toMetricSpace
        aoR c b (q j)) atTop (𝓝 0) ∧
      Tendsto (fun j => ((g (φ j)).edist (ref j) (q j)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun j => letI := (g (φ j)).toMetricSpace
        ∫ x in (g (φ j)).ball (q j) (4 * aoR c b (q j)),
          (D (φ j)).aF x ∂(g (φ j)).e6) atTop atTop := by
  classical
  obtain ⟨B, S, b, ρ, φ, ref, q, A, hB, dw0, hBmax, hS, hb, bBN, hρ, hρb,
      awx, hφ, href, eG8, hq, hzero, hA, hcover, al5, rest⟩ :=
    PoincareMT.RiemannianMetric.ssH
      (m := 1) le_rfl g D hcomplete hsec p hconv cj7 hδ aqC
      iJ aec aeB cx1 hcap cj8 hR abo
  let (j : ℕ) := (g (φ j)).toMetricSpace
  obtain ⟨f, u, hf, hu, apj, stO, kGL⟩ := rest
  let N := ⌈PoincareMT.RiemannianMetric.akE 3 1 3 /
    PoincareMT.RiemannianMetric.akE 3 1 (1 / 10485760)⌉₊
  let C : ℝ := 8 * Real.pi * N + 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hind := kGL C hC
  obtain ⟨i, ψ, hψ, hpos, hdiv⟩ := hind (by
    apply Filter.Eventually.of_forall
    intro j w
    dsimp only
    intro t ht
    let r := Sum.elim (fun z : A => z.val.2) (fun ir => ir.val.2) w
    have hr : 0 < r ∧ r ≤ 1 / 2 := by
      cases w with
      | inl z => exact ⟨(hA z.val z.property).1, (hA z.val z.property).2.1⟩
      | inr ir => exact ⟨ir.property.1, ir.property.2.1.trans (by linarith)⟩
    obtain ⟨hFu, kZ, hreg, sW, lP, hball, hrad, g6v⟩ := apj j w
    have oM := fun x hx =>
      let hd := sW x hx
      let h := lP x hd.1 hd.2
      And.intro h.2.1 h.2.2.1
    have agQ := fun x hx =>
      let hd := sW x hx
      (lP x hd.1 hd.2).2.2.2.1
    have azl := (D (φ j)).nNw
      (m := 1) (hcomplete (φ j)) (hsec (φ j)) (hf j w)
      (Sum.elim (fun z : A => ref j z.val.1) (fun ir => q j ir.val.1) w)
      hr.1 (by linarith [hr.2]) kZ oM agQ hball
    have hβ : 0 ≤ PoincareMT.RiemannianMetric.d2A 1 / t :=
      div_nonneg (PoincareMT.RiemannianMetric.jeM 1).le
        (by linarith [ht.1, hr.1])
    have hs := (D (φ j)).stQ
      (hf j w) t (g6v t ht).1
      (fun x hx => hreg x (by rw [hx]; exact ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.1]⟩))
      (K := fun _ => 1) continuousOn_const (fun _ _ => zero_le_one)
      (fun x _ v w => hsec (φ j) x v w) hβ (azl.2.1 t ht) N
      (stO j w t ht).2.2.1
    have hE : 0 ≤ ∫ z,
        (D (φ j)).bVD (f j w) (fun _ => 1)
          (PoincareMT.RiemannianMetric.d2A 1 / t)
          (aai (f j w) ((g (φ j)).ahS (hf j w)) t z)
        ∂(g (φ j)).awL (hf j w) ((g (φ j)).ahS (hf j w))
          ((g (φ j)).atu (hf j w)) t :=
      integral_nonneg (fun z =>
        (D (φ j)).kGV (f j w) (fun _ => 1) hβ zero_le_one)
    simp only [Nat.sub_self, pow_zero]
    apply hs.trans
    dsimp [C]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 8 * Real.pi * (N : ℝ)) hE])
  have hi : i.val ∈ Metric.closedBall Y.base R ∧
      ∀ z : Y.carrier, z ≠ i.val → B z / 4 ≤ dist z i.val := by
    have hi' : i.val ∈ (S : Set Y.carrier) := i.property
    rw [hS] at hi'
    exact hi'
  refine ⟨B, i.val, b, ρ, φ ∘ ψ, (fun j => ref (ψ j) i.val), (fun j => q (ψ j) i),
    hB, dw0, hBmax, hi.1, hi.2, hb, bBN, hρ, hρb, awx i, hφ.comp hψ,
    (href i.val).comp hψ.tendsto_atTop, ?_, (fun j => hq (ψ j) i), hpos,
    (hzero i).1.comp hψ.tendsto_atTop, (hzero i).2.1.comp hψ.tendsto_atTop,
    (hzero i).2.2.comp hψ.tendsto_atTop, hdiv⟩
  intro r hr
  obtain ⟨δ, hδ, mo, ⟨⟨C, hC⟩, hdist⟩⟩ := eG8 i.val r hr
  exact ⟨fun j => δ (ψ j), hδ.comp hψ.tendsto_atTop,
    fun j => mo (ψ j), ⟨C, fun j => hC (ψ j)⟩,
    hdist.comp hψ.tendsto_atTop⟩
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
open Set Function TopologicalSpace MeasureTheory
open PoincareMT
open scoped Manifold ContDiff Bundle
universe u
private def jfi (d k : ℕ) (δ : ℝ) : Prop :=
  ∀ H : ℝ, 0 ≤ H → ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type) [Qb M] [T3Space M] [Qn M] [Qr M]
      [Qc (Qa ℝ (Fin (d+k))) M] [Qd (𝓡 (d+k)) ∞ M],
      PoincareMT.dxd (d+k) d k rfl M δ H η C
private theorem nOw
    (n d k : ℕ) (hdim : n=d+k) (δ : ℝ) (h : jfi d k δ) :
    ∀ H : ℝ, 0 ≤ H → ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [Qb M] [T3Space M] [Qn M] [Qr M]
        [Qc (Qa ℝ (Fin n)) M]
        [Qd (𝓡 n) ∞ M],
        PoincareMT.dxd n d k hdim M δ H η C := by
  subst n
  exact h
private theorem sxq :
    ∀ j k : ℕ, ∃ δ : ℝ, 0 < δ ∧ jfi (j+2) k δ := by
  intro j
  induction j with
  | zero =>
    intro k
    refine ⟨1, zero_lt_one, ?_⟩
    intro H _ η _
    refine ⟨8*Real.pi+2, by positivity, ?_⟩
    intro M _ _ _ _ _ _
    exact PoincareMT.sv2 rfl M 1 H η
  | succ j ih =>
    intro k
    obtain ⟨δ, hδ, acg⟩ := ih (k+1)
    let Δ := min δ (min (1/(16*((k:ℝ)+1))) (1/(256*((k:ℝ)+2)^2)))
    have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
    have hΔδ : Δ ≤ δ := min_le_left _ _
    have hΔ₁ : Δ ≤ 1/(16*((k:ℝ)+1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hΔ₂ : Δ ≤ 1/(256*((k:ℝ)+2)^2) := (min_le_right _ _).trans (min_le_right _ _)
    have cej : jfi ((j+1)+1) (k+1) Δ := by
      intro H hH η hη
      obtain ⟨C,hC,bpU⟩ := acg H hH η hη
      refine ⟨C,hC,?_⟩
      intro M _ _ _ _ _ _
      exact (bpU M).mono hΔδ le_rfl le_rfl le_rfl
    obtain ⟨δ₀,hδ₀,oq⟩ :=
      PoincareMT.nOx
        (j+1) k (by omega) Δ hΔ hΔ₁ hΔ₂
        (nOw _ _ _ (by omega) Δ cej)
    refine ⟨δ₀,hδ₀,?_⟩
    intro H hH η hη
    obtain ⟨C,hC,cQ⟩ :=
      PoincareMT.sxr
        ((j+1)+2) k (by omega) δ₀ H η hH hη (by
          obtain ⟨B, _, hB⟩ := oq H hH
          exact ⟨B,hB⟩)
    refine ⟨C,hC,?_⟩
    intro M _ _ _ _ _ _
    exact PoincareMT.sw4
      (((j+1)+2)+k) ((j+1)+2) k rfl δ₀ H η C cQ M
theorem PoincareMT.sxs
    (m k : ℕ) (hm : 3 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : ℝ, 0 ≤ H →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ A : a2u m k δ H, A.cj9 ≤ B := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m=j+3 := ⟨m-3, by omega⟩
  obtain ⟨δ,hδ,acg⟩ := sxq j (k+1)
  let Δ := min δ (min (1/(16*((k:ℝ)+1))) (1/(256*((k:ℝ)+2)^2)))
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔδ : Δ ≤ δ := min_le_left _ _
  have hΔ₁ : Δ ≤ 1/(16*((k:ℝ)+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hΔ₂ : Δ ≤ 1/(256*((k:ℝ)+2)^2) := (min_le_right _ _).trans (min_le_right _ _)
  have cej : jfi ((j+1)+1) (k+1) Δ := by
    intro H hH η hη
    obtain ⟨C,hC,bpU⟩ := acg H hH η hη
    refine ⟨C,hC,?_⟩
    intro M _ _ _ _ _ _
    exact (bpU M).mono hΔδ le_rfl le_rfl le_rfl
  exact PoincareMT.nOx
    (j+1) k (by omega) Δ hΔ hΔ₁ hΔ₂
    (nOw _ _ _ (by omega) Δ cej)
theorem PoincareMT.srI
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [Qn M] [Qr M]
        [T3Space M] [Qc (Qa ℝ (Fin n)) M]
        [Qd (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g →
        (∀ (x : M) (v w : Qg (𝓡 n) x), -1 ≤ D.oH x v w) →
        ∀ p : M, (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  obtain ⟨δ,_,oq⟩ :=
    PoincareMT.sxs n 0 hn
  obtain ⟨B,_,hB⟩ := oq 0 le_rfl
  exact PoincareMT.sxl
    n (by omega) δ ⟨B,hB⟩
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
def cHF (g : RiemannianMetric n M) (f : aW → M)
    (p : aW) (i j : Fin 2) : ℝ :=
  g.inner (f p)
    (mfderivWithin (𝓡 2) (𝓡 n) f pJ p
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (mfderivWithin (𝓡 2) (𝓡 n) f pJ p
      (EuclideanSpace.basisFun (Fin 2) ℝ j))
theorem uuM (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qf (𝓡 2) (𝓡 n) 1 f pJ)
    (i j : Fin 2) :
    Qe (fun p => cHF g f p i j) pJ := by
  let : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (guU hf i).inner_bundle
    (guU hf j)
theorem lar (g : RiemannianMetric n M)
    (f : aW → M) {p : aW} (hp : p ∈ ay3) (i j : Fin 2) :
    cHF g f p i j = xZ g f p i j := by
  have hsub : ay3 ⊆ pJ := by
    rw [← dPK]
    exact subset_closure
  have hpi := (interior_maximal hsub a8W) hp
  unfold cHF xZ
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpi)]
theorem oAL
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1) (r : ℝ)
    (hAc : Qf (𝓡 2) (𝓡 n) 1 A.map pJ)
    (hAi : Qf (𝓡 2) (𝓡 n) ∞ A.map ay3)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0) :
    ∀ p ∈ pJ,
      r * cHF g A.map p 0 0 =
        r⁻¹ * cHF g A.map p 1 1 ∧
        cHF g A.map p 0 1 = 0 := by
  have hi := oui A r hAi aD2
  have hc := uuM g hAc
  have hsub : ay3 ⊆ pJ := by
    rw [← dPK]
    exact subset_closure
  have hclosure : pJ ⊆ closure ay3 := by
    rw [dPK]
  have hdiag : EqOn (fun p => r * cHF g A.map p 0 0)
      (fun p => r⁻¹ * cHF g A.map p 1 1) ay3 := by
    intro p hp
    dsimp only
    rw [lar g A.map hp 0 0,
      lar g A.map hp 1 1]
    exact (hi p hp).1
  have mD : EqOn (fun p => cHF g A.map p 0 1)
      (fun _ => (0 : ℝ)) ay3 := by
    intro p hp
    dsimp only
    rw [lar g A.map hp 0 1]
    exact (hi p hp).2
  exact fun p hp => ⟨hdiag.of_subset_closure (continuousOn_const.mul (hc 0 0))
    (continuousOn_const.mul (hc 1 1)) hsub hclosure hp,
    mD.of_subset_closure (hc 0 1) continuousOn_const hsub hclosure hp⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
def bCy (g : RiemannianMetric n M)
    (v : ℝ → aW → M) (i : Fin 2) (p : aW) : ℝ :=
  g.inner (v 0 p) (jV (fun s => v s p) 0)
    (mfderivWithin (𝓡 2) (𝓡 n) (v 0) pJ p
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
theorem oA2
    (g : RiemannianMetric n M) {v : ℝ → aW → M}
    (hbase : Qf (𝓡 2) (𝓡 n) 1 (v 0) pJ)
    (hV : Qe (fun p =>
      (⟨v 0 p, jV (fun s => v s p) 0⟩ : Qi (𝓡 n) M))
      pJ) (i : Fin 2) :
    Qe (bCy g v i) pJ := by
  let : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact hV.inner_bundle (guU hbase i)
theorem oAW
    (g : RiemannianMetric n M) (v : ℝ → aW → M) (i : Fin 2)
    {p : aW} (hp : p ∈ interior pJ) :
    bCy g v i p =
      g.inner (v 0 p) (jV (fun s => v s p) 0)
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  rw [bCy, mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)]
theorem oAZ
    (g : RiemannianMetric n M) {v : ℝ → aW → M} {p : aW}
    (hp : p ∈ interior pJ)
    (hbase : Qq (𝓡 2) (𝓡 n) ∞ (v 0) p)
    (hV : Qq (𝓡 2) ((𝓡 n).prod (𝓡 n)) 1 (fun q =>
      (⟨v 0 q, jV (fun s => v s q) 0⟩ : Qi (𝓡 n) M)) p)
    (i : Fin 2) : Qt ℝ (bCy g v i) p := by
  have hvec : Qq (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun q : aW => (⟨q, EuclideanSpace.basisFun (Fin 2) ℝ i⟩ :
        Qi (𝓡 2) aW)) p := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa using contMDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hcol := (hbase.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hvec hbase
  have hm := (((g.contMDiff (v 0 p)).comp p hbase).of_le (by simp)).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hV (hcol.of_le (by simp))
  have hs : ContDiffAt ℝ 1 (fun q => g.inner (v 0 q)
      (jV (fun s => v s q) 0)
      (mfderiv (𝓡 2) (𝓡 n) (v 0) q (EuclideanSpace.basisFun (Fin 2) ℝ i))) p :=
    contMDiffAt_iff_contDiffAt.mp (Bundle.contMDiffAt_totalSpace.mp hm).2
  apply (hs.congr_of_eventuallyEq ?_).differentiableAt one_ne_zero
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq
  exact oAW g v i hq
variable {E : Type*} [Qo E] [Qw ℝ E]
theorem oA1
    {dQ : ℝ × E → M} {T : Set ℝ} {O : Set E}
    (hT : IsOpen T) (hO : IsOpen O)
    (aaV : Qf 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ dQ (T ×ˢ O))
    {h : aW → E} (hh : Qp ℝ 1 h pJ)
    (hmap : MapsTo h pJ O) {t : ℝ} (ht : t ∈ T) :
    Qf (𝓡 2) ((𝓡 n).prod (𝓡 n)) 1 (fun p =>
      (⟨dQ (t, h p), jV (fun s => dQ (s, h p)) t⟩ :
        Qi (𝓡 n) M)) pJ := by
  intro p hp
  have hV := (jv1 (hT.prod hO) aaV
    (show (t, h p) ∈ T ×ˢ O from ⟨ht, hmap hp⟩)).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)
  exact hV.comp_contMDiffWithinAt p
    ((contDiffWithinAt_const.prodMk (hh p hp)).contMDiffWithinAt)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {k : ℕ} {N : Type*} [Qb N]
  [Qc (Qa ℝ (Fin k)) N] [Qd (𝓡 k) ∞ N]
  {a b : ℝ}
def d6F (F : bY k N (Icc a b))
    (time : ℝ) (dQ : ℝ × M → N) (w : ℝ × Qi (𝓡 n) M) : ℝ :=
  (1 / 2 : ℝ) * (F.metric (time + w.1)).inner (dQ (w.1, w.2.proj))
    (jv2 (n := n) dQ w).snd
    (jv2 (n := n) dQ w).snd
theorem oAR (F : bY k N (Icc a b))
    (time : ℝ) {T : Set ℝ} (hT : IsOpen T) {O : Set M} (hO : IsOpen O)
    (hTF : ∀ s ∈ T, time + s ∈ Ioo a b) (dQ : ℝ × M → N)
    (aaV : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) ∞ dQ (T ×ˢ O)) :
    Qf ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) 𝓘(ℝ, ℝ) ∞
      (d6F F time dQ)
      (T ×ˢ {v : Qi (𝓡 n) M | v.proj ∈ O}) := by
  intro w hw
  have hV : IsOpen {v : Qi (𝓡 n) M | v.proj ∈ O} :=
    hO.preimage (FiberBundle.continuous_proj (Qa ℝ (Fin n))
      (Qg (𝓡 n)))
  have hcol := (uu7 hT hO dQ aaV).contMDiffAt
    ((hT.prod hV).mem_nhds hw)
  have hbase := (Bundle.contMDiffAt_proj (Qg (𝓡 k))).comp w hcol
  have hm := (F.smooth.contMDiffAt
    (prod_mem_nhds (Icc_mem_nhds (hTF w.1 hw.1).1 (hTF w.1 hw.1).2) univ_mem)).comp w
      ((contMDiffAt_const.add contMDiffAt_fst).prodMk hbase)
  have hp := hm.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial N ℝ) hcol hcol
  have hh := (Bundle.contMDiffAt_totalSpace.mp hp).2
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] at hh
  exact (contMDiffAt_const.mul hh).contMDiffWithinAt
theorem uuY {T : Set ℝ} (hT : IsOpen T)
    {V : Set (Qi (𝓡 n) M)} (hV : IsOpen V)
    (H : ℝ × Qi (𝓡 n) M → ℝ)
    (hH : Qf ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) 𝓘(ℝ, ℝ) 1 H (T ×ˢ V)) :
    Qe (fun w : ℝ × Qi (𝓡 n) M => deriv (fun s => H (s, w.2)) w.1)
      (T ×ˢ V) := by
  intro w hw
  have hp : Qq
      (((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      (Function.uncurry (fun p : ℝ × Qi (𝓡 n) M => fun s => H (s, p.2)))
      (w, w.1) :=
    (hH.contMDiffAt ((hT.prod hV).mem_nhds hw)).comp (w, w.1)
      (contMDiffAt_snd.prodMk contMDiffAt_fst.snd)
  have hd := hp.mfderiv (fun p : ℝ × Qi (𝓡 n) M => fun s => H (s, p.2))
    Prod.fst (m := 0) contMDiffAt_fst (by norm_num)
  have hh := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  have akj : Qq ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) 𝓘(ℝ, ℝ) 0
      (fun p : ℝ × Qi (𝓡 n) M => deriv (fun s => H (s, p.2)) p.1) w := by
    simpa +instances only [inTangentCoordinates_model_space, mfderiv_eq_fderiv,
      fderiv_apply_one_eq_deriv] using! hh
  exact akj.continuousAt.continuousWithinAt
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
set_option maxSynthPendingDepth 3
open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uvg (D : aO g)
    {X : Type*} [Qb X] {S : Set X} {v : X → Qi (𝓡 n) M}
    (hv : Qe v S) :
    Qe (fun x => D.e4 (v x).proj (v x).snd (v x).snd) S := by
  let : RiemannianBundle (Qg (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro x hx
  let p := (v x).proj
  let : FiniteDimensional ℝ (Qg (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qg (𝓡 n) : M → Type _) p
  let e := trivializationAt (Qa ℝ (Fin n)) (Qg (𝓡 n)) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  obtain ⟨hbase, jU⟩ :=
    (FiberBundle.continuousWithinAt_totalSpace (Qa ℝ (Fin n)) v).mp (hv x hx)
  let z := fun y => e.symmL ℝ p (e (v y)).2
  have hz : ContinuousWithinAt z S x :=
    (e.symmL ℝ p).continuous.continuousAt.comp_continuousWithinAt jU
  have hR := M04.isSmoothCovariantTensor_ricciEvaluation D
  have bLL := Proofs.M09.jv4 g D.v9 hR p
  have hBc : Qe (Proofs.M09.d6G g D.v9 hR p)
      e.baseSet := bLL.continuousOn
  have hB := (hBc.continuousAt (e.open_baseSet.mem_nhds hp)).comp_continuousWithinAt hbase
  have heval := (hB.clm_apply hz).clm_apply hz
  apply heval.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [hbase (e.open_baseSet.mem_nhds hp)] with y hy
  have dAx : Proofs.M09.aO4 p (v y).proj (z y) = (v y).snd := by
    change e.symmL ℝ (v y).proj
      (e.continuousLinearMapAt ℝ p (e.symmL ℝ p (e (v y)).2)) = (v y).snd
    rw [e.continuousLinearMapAt_symmL hp, e.symmL_apply hy]
    exact e.symm_apply_apply_mk hy (v y).snd
  rw [Function.comp_apply, Proofs.M09.guW, dAx]
  rfl
theorem oAN (D : aO g) (r : ℝ)
    {f : aW → M} (hf : Qf (𝓡 2) (𝓡 n) 1 f pJ) :
    IntegrableOn (fun p =>
      r * D.e4 (f p)
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
      r⁻¹ * D.e4 (f p)
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)))
      pJ volume := by
  have hc (i : Fin 2) := uvg D
    (guU hf i)
  apply ((((hc 0).const_mul r).add ((hc 1).const_mul r⁻¹)).integrableOn_compact
    aR3).congr
  rw [dAh]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
  simp only [Pi.add_apply, cZ1,
    mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "D" => Set.ofPred (fun p : aW =>
  p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Icc (0 : ℝ) 1)
local notation "half" => c9 / 2
local notation "v" => g8 (c9 / 2) 0
local notation "T" => a6B
theorem oyQ (a b : ℝ) :
    {p : aW | p 0 ∈ Ioo a b ∧ p 1 ∈ Icc (0 : ℝ) 1} ⊆
      closure {p : aW | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo (0 : ℝ) 1} := by
  intro p hp
  have hc : Continuous (g8 (p 0)) := by unfold g8; fun_prop
  have hp1 : p 1 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hp.2
  have ht : MapsTo (g8 (p 0)) (Ioo (0 : ℝ) 1)
      {q : aW | q 0 ∈ Ioo a b ∧ q 1 ∈ Ioo (0 : ℝ) 1} :=
    fun t ht => ⟨hp.1, ht⟩
  have h := hc.continuousWithinAt.mem_closure hp1 ht
  have heq : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  rwa [heq] at h
theorem oyR {M : Type*} {f g : aW → M}
    (h : g =ᵐ[volume.restrict S] f ∘ T) :
    g ∘ T =ᵐ[volume.restrict S] f := by
  filter_upwards [eq5.quasiMeasurePreserving.ae h,
    oyS] with p hp hT
  simpa only [Function.comp_apply, hT] using hp
theorem ovE {M : Type*} [Qb M] [T2Space M]
    {f g : aW → M} (hf : Qe f D) (hg : Qe g D)
    (hae : g =ᵐ[volume.restrict S] f ∘ T) :
    EqOn f (fun p => g (p + v))
      {p : aW | p 0 ∈ Ioo (0 : ℝ) half ∧ p 1 ∈ Icc (0 : ℝ) 1} := by
  let O := csU
  let C : Set aW := {p | p 0 ∈ Ioo (0 : ℝ) half ∧ p 1 ∈ Icc (0 : ℝ) 1}
  have hP : 0 < c9 := by unfold c9; positivity
  have hCD : C ⊆ D := fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  have hOC : O ⊆ C := fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1.le, hp.2.2.2.le⟩
  have hm : MapsTo (fun p : aW => p + v) C D := by
    intro p hp
    change (p + v) 0 ∈ Ioo (0 : ℝ) c9 ∧ (p + v) 1 ∈ Icc (0 : ℝ) 1
    simp only [PiLp.add_apply, g8, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, add_zero]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hgc : Qe (fun p => g (p + v)) C :=
    hg.comp (continuous_id.add continuous_const).continuousOn hm
  have hOS : O ⊆ S := fun p hp => (aZJ p).mpr
    ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have hga : (fun p => g (p + v)) =ᵐ[volume.restrict O] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hOS
      (oyR hae),
      ae_restrict_mem jvv.measurableSet] with p hp hpO
    simpa only [Function.comp_apply, a6B, if_pos hpO.2.1] using hp
  have heq : EqOn f (fun p => g (p + v)) O :=
    (Measure.eqOn_open_of_ae_eq hga jvv
      (hgc.mono hOC) (hf.mono (hOC.trans hCD))).symm
  apply heq.of_subset_closure (hf.mono hCD) hgc hOC
  simpa only [O, csU, C, mem_Ioo, mem_Icc, and_assoc] using
    oyQ 0 half
theorem ovF {M : Type*} [Qb M] [T2Space M]
    {f g : aW → M} (hf : Qe f D) (hg : Qe g D)
    (hae : g =ᵐ[volume.restrict S] f ∘ T) :
    EqOn f (fun p => g (p - v))
      {p : aW | p 0 ∈ Ioo half c9 ∧ p 1 ∈ Icc (0 : ℝ) 1} := by
  let O := c94
  let C : Set aW := {p | p 0 ∈ Ioo half c9 ∧ p 1 ∈ Icc (0 : ℝ) 1}
  have hP : 0 < c9 := by unfold c9; positivity
  have hCD : C ⊆ D := fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hOC : O ⊆ C := fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1.le, hp.2.2.2.le⟩
  have hm : MapsTo (fun p : aW => p - v) C D := by
    intro p hp
    change (p - v) 0 ∈ Ioo (0 : ℝ) c9 ∧ (p - v) 1 ∈ Icc (0 : ℝ) 1
    simp only [PiLp.sub_apply, g8, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, sub_zero]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hgc : Qe (fun p => g (p - v)) C :=
    hg.comp (continuous_id.sub continuous_const).continuousOn hm
  have hOS : O ⊆ S := fun p hp => (aZJ p).mpr
    ⟨by linarith [hp.1], hp.2⟩
  have hga : (fun p => g (p - v)) =ᵐ[volume.restrict O] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hOS
      (oyR hae),
      ae_restrict_mem jvx.measurableSet] with p hp hpO
    simpa only [Function.comp_apply, a6B,
      if_neg (not_lt.mpr hpO.1.le)] using hp
  have heq : EqOn f (fun p => g (p - v)) O :=
    (Measure.eqOn_open_of_ae_eq hga jvx
      (hgc.mono hOC) (hf.mono (hOC.trans hCD))).symm
  apply heq.of_subset_closure (hf.mono hCD) hgc hOC
  simpa only [O, c94, C, mem_Ioo, mem_Icc, and_assoc] using
    oyQ half c9
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "I" => Icc (0 : ℝ) c9
private theorem oyG {x H t : ℝ}
    (hx : H < x) (hP : x + H < c9) (ht : H + t < 1)
    {z : aW} (hz : z ∈ closedBall 0 H)
    (hz1 : 0 < z 1 + t) : z + g8 x t ∈ S := by
  have hb (i : Fin 2) : |z i| ≤ H :=
    (PiLp.norm_apply_le z i).trans (mem_closedBall_zero_iff.mp hz)
  obtain ⟨h0l, h0r⟩ := abs_le.mp (hb 0)
  obtain ⟨_, h1r⟩ := abs_le.mp (hb 1)
  apply (aZJ _).mpr
  change 0 < z 0 + x ∧ z 0 + x < c9 ∧ 0 < z 1 + t ∧ z 1 + t < 1
  exact ⟨by linarith, by linarith, hz1, by linarith⟩
theorem guy {x H : ℝ}
    (hx : H < x) (hP : x + H < c9) (hH : H < 1) :
    ∀ᵐ z ∂volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}),
      z + g8 x 0 ∈ S := by
  have hK : MeasurableSet (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}) :=
    measurableSet_closedBall.inter
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have aag : ∀ᵐ z : aW ∂volume, z 1 ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using gtZ 0
  filter_upwards [ae_restrict_mem hK, ae_restrict_of_ae aag] with z hz hn
  exact oyG hx hP (by simpa using hH) hz.1
    (by simpa using lt_of_le_of_ne hz.2 (Ne.symm hn))
variable {E : Type*} [Qo E] [Qw ℝ E]
theorem uo3
    {u : aW → E} {b : ℝ → E}
    (hs : ContDiffOn ℝ 1 u S) (hu : MemLp u 2 (volume.restrict S))
    (hD : ∀ i : Fin 2, MemLp (fun z => fderiv ℝ u z (EuclideanSpace.single i 1))
      2 (volume.restrict S))
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, MemLp (fun y => u (g8 y t) - b y)
      2 (volume.restrict I))
    (htrace : Tendsto (fun t => eLpNorm (fun y => u (g8 y t) - b y)
      2 (volume.restrict I)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {x H : ℝ} (hH0 : 0 < H) (hx : H < x)
    (hP : x + H < c9) (hH : H < 1) :
    let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
    ∃ f : ℕ → aW → E, (∀ j, ContDiff ℝ 1 (f j)) ∧
      Tendsto (fun j => eLpNorm (fun z => f j z - u (z + g8 x 0))
        2 (volume.restrict K)) atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun j => eLpNorm (fun z =>
        fderiv ℝ (f j) z (EuclideanSpace.single i 1) -
          fderiv ℝ u (z + g8 x 0) (EuclideanSpace.single i 1))
            2 (volume.restrict K)) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (fun s => f j (g8 s 0) - b (s + x))
        2 (volume.restrict (Icc (-H) H))) atTop (𝓝 0) := by
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  have hK : IsClosed K := isClosed_closedBall.inter
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  let t (j : ℕ) := ((1 - H) / 2) * (1 / 2 : ℝ) ^ j
  have ht0 (j : ℕ) : 0 < t j := mul_pos (by linarith) (pow_pos (by norm_num) _)
  have htb (j : ℕ) : t j ≤ (1 - H) / 2 :=
    mul_le_of_le_one_right (by linarith)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have htI (j : ℕ) : t j ∈ Ioo (0 : ℝ) 1 := ⟨ht0 j, by linarith [htb j]⟩
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((1 - H) / 2)
  have htg : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall ht0⟩
  have hc : Continuous (fun s : ℝ => g8 x s) := by
    have hd : ContDiff ℝ 1 (fun s : ℝ => g8 x s) := by
      apply contDiff_euclidean.mpr
      intro i
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
    exact hd.continuous
  have hshift (j : ℕ) : MapsTo (fun z => z + g8 x (t j)) K S := by
    intro z hz
    exact oyG hx hP (by linarith [htb j]) hz.1
      (add_pos_of_nonneg_of_pos hz.2 (ht0 j))
  obtain ⟨f, hf, hmatch, hval, hcol⟩ := uo4
    isOpen_interior hK hs hu hD ((hc.tendsto 0).comp ht)
      (guy hx hP hH) hshift
  refine ⟨f, hf, hval, hcol, ?_⟩
  have hlim := htrace.comp htg
  have hbound (j : ℕ) :
      eLpNorm (fun s => f j (g8 s 0) - b (s + x))
        2 (volume.restrict (Icc (-H) H)) ≤
      eLpNorm (fun y => u (g8 y (t j)) - b y) 2 (volume.restrict I) := by
    have hmem : ∀ᵐ s ∂volume.restrict (Icc (-H) H), s + x ∈ I := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hpull := (h7L
      (measurePreserving_add_right volume x) measurableSet_Icc hmem (hb (t j) (htI j))).2
    calc
      _ = eLpNorm (fun s => u (g8 (s + x) (t j)) - b (s + x))
          2 (volume.restrict (Icc (-H) H)) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hnorm : ‖g8 s 0‖ = |s| := by
          have heq : g8 s 0 = EuclideanSpace.single (0 : Fin 2) s := by
            ext i
            fin_cases i <;> simp [g8]
          rw [heq, PiLp.norm_single, Real.norm_eq_abs]
        have hpoint : g8 s 0 ∈ K :=
          ⟨mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact abs_le.mpr hs),
            by simp [g8]⟩
        rw [(hmatch j _ hpoint).self_of_nhds]
        have heq : g8 s 0 + g8 x (t j) =
            g8 (s + x) (t j) := by
          ext i
          fin_cases i <;> simp [g8]
        change u (g8 s 0 + g8 x (t j)) - b (s + x) = _
        rw [heq]
      _ ≤ _ := hpull
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hbound
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT
theorem uo8 {x H : ℝ}
    (hx : H < x) (hP : x + H < c9) (hH : H < 1) :
    ∃ oF : aW → ℝ, Qh ℝ ∞ oF ∧ Qx oF ∧
      tsupport oF ⊆ bWu ∧
      ∀ z ∈ closedBall (0 : aW) H,
        oF =ᶠ[𝓝 (z + g8 x 0)] (fun _ => (1 : ℝ)) := by
  let a := g8 x 0
  let K := closedBall a H
  have hKO : K ⊆ bWu := by
    intro p hp
    have hb (i : Fin 2) : |(p - a) i| ≤ H :=
      (PiLp.norm_apply_le (p - a) i).trans (mem_closedBall_iff_norm.mp hp)
    have h0 : |p 0 - x| ≤ H := by simpa [a, g8] using hb 0
    have h1 : |p 1| ≤ H := by simpa [a, g8] using hb 1
    obtain ⟨h0l, h0r⟩ := abs_le.mp h0
    obtain ⟨h1l, h1r⟩ := abs_le.mp h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨delta, oF, hd, _, alb, hc, _, hone, hs⟩ :=
    Poincare.Analysis.Sobolev.Euclidean.gmA
      (isCompact_closedBall a H) k8X hKO
  refine ⟨oF, alb, hc, hs, ?_⟩
  intro z hz
  have hp : z + a ∈ K := by
    simpa only [K, mem_closedBall_iff_norm, add_sub_cancel_right]
      using mem_closedBall_zero_iff.mp hz
  filter_upwards [ball_mem_nhds (z + a) hd] with p a5s
  exact hone p (mem_cthickening_of_dist_le p (z + a) delta K hp
    (mem_ball.mp a5s).le)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Metric
namespace PoincareMT
theorem guz (p q : aW) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (p - q) i
theorem k83 (b : aW) :
    dist b (g8 (b 0) 0) = |b 1| := by
  have heq : b - g8 (b 0) 0 = EuclideanSpace.single (1 : Fin 2) (b 1) := by
    ext i
    fin_cases i <;> simp [g8]
  rw [dist_eq_norm, heq, PiLp.norm_single, Real.norm_eq_abs]
theorem uo5 {a b : aW} {rho : ℝ}
    (ha : a 1 = 0) (hb : b ∈ closedBall a rho) :
    |b 1| ≤ rho ∧ dist (g8 (b 0) 0) a ≤ 2 * rho := by
  have hba := mem_closedBall.mp hb
  have hrad : |b 1| ≤ rho := by
    simpa only [ha, sub_zero] using (guz b a 1).trans hba
  refine ⟨hrad, ?_⟩
  calc
    _ ≤ dist (g8 (b 0) 0) b + dist b a := dist_triangle _ _ _
    _ = |b 1| + dist b a := by rw [dist_comm, k83]
    _ ≤ 2 * rho := by linarith
theorem uo6 {b : aW} {r : ℝ}
    (hball : closedBall b r ⊆ bWu) (hr : r < b 1) :
    closedBall b r ⊆ interior pJ := by
  intro p hp
  have hpO := hball hp
  apply (aZJ p).mpr
  have hd := (guz p b 1).trans (mem_closedBall.mp hp)
  exact ⟨hpO.1, hpO.2.1, by linarith [neg_abs_le (p 1 - b 1)], hpO.2.2.2⟩
theorem uo7 {b : aW} {r : ℝ}
    (hball : closedBall b r ⊆ bWu) (hr : r < -b 1) :
    closedBall b r ⊆ cQz := by
  intro p hp
  have hpO := hball hp
  apply (guA p).mpr
  have hd := (guz p b 1).trans (mem_closedBall.mp hp)
  exact ⟨hpO.1, hpO.2.1, hpO.2.2.1, by linarith [le_abs_self (p 1 - b 1)]⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
namespace PoincareMT
def csJ {M : Type*} (f : aW → M) (c0 c1 : ℝ → M)
    (p : aW) : M :=
  if p 1 = 0 then c0 (p 0) else if p 1 = 1 then c1 (p 0) else f p
theorem k7O {M : Type*}
    (f : aW → M) (c0 c1 : ℝ → M) (x : ℝ) :
    csJ f c0 c1 (g8 x 0) = c0 x := by
  simp [csJ, g8]
theorem ovI {M : Type*}
    (f : aW → M) (c0 c1 : ℝ → M) (x : ℝ) :
    csJ f c0 c1 (g8 x 1) = c1 x := by
  simp [csJ, g8]
theorem h6X {M : Type*}
    (f : aW → M) (c0 c1 : ℝ → M) {p : aW}
    (hp : p 1 ∈ Ioo (0 : ℝ) 1) :
    csJ f c0 c1 p = f p := by
  simp only [csJ, if_neg hp.1.ne', if_neg hp.2.ne]
theorem upf {M : Type*}
    (f : aW → M) (c0 c1 : ℝ → M) :
    csJ (f ∘ a4b) c1 c0 =
      csJ f c0 c1 ∘ a4b := by
  funext p
  have h0 : a4b p 0 = p 0 := by
    simp [fKh, cOz, g8]
  have h1 : a4b p 1 = 1 - p 1 := by
    simp [fKh, cOz, g8, sub_eq_add_neg]
  simp only [Function.comp_apply, csJ, h0, h1]
  by_cases hp0 : p 1 = 0
  · simp [hp0]
  by_cases hp1 : p 1 = 1
  · simp [hp1]
  have hn0 : 1 - p 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hn1 : 1 - p 1 ≠ 1 := by intro h; exact hp0 (by linarith only [h])
  simp only [if_neg hp0, if_neg hp1, if_neg hn0, if_neg hn1]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "O" => bWu
local notation "v" => eMS
theorem h7C
    {E : Type*} [Qo E] {q : ENNReal} {f g : aW → E}
    (hf : MemLp f q (volume.restrict S)) (hg : MemLp g q (volume.restrict S)) :
    MemLp (cQt f g) q (volume.restrict O) := by
  classical
  let F := (interior pJ).indicator g +
    cQz.indicator (fun p => f (v + p))
  have acR : MemLp (fun p => f (v + p)) q (volume.restrict cQz) := by
    simpa only [Function.comp_def] using
      hf.comp_measurePreserving uoy
  have hF : MemLp F q volume :=
    ((memLp_indicator_iff_restrict isOpen_interior.measurableSet).mpr hg).add
      ((memLp_indicator_iff_restrict oyu.measurableSet).mpr acR)
  apply (hF.mono_measure (Measure.restrict_le_self (s := O))).ae_eq
  filter_upwards [ae_restrict_of_ae oyv,
    ae_restrict_mem k8X.measurableSet] with p hp hpO
  have hU : p ∈ S ∪ cQz := hp.mp hpO
  rcases hU with hs | hl
  · have hnl : p ∉ cQz :=
      fun hl => disjoint_left.mp k8Y hs hl
    simp only [F, Pi.add_apply, indicator_of_mem hs, indicator_of_notMem hnl, add_zero,
      guv f g hs]
  · have hns : p ∉ S := fun hs => disjoint_left.mp k8Y hs hl
    simp only [F, Pi.add_apply, indicator_of_notMem hns, indicator_of_mem hl, zero_add,
      oyw f g hl]
theorem uoz
    {E : Type*} [Qo E] [Qw ℝ E] [CompleteSpace E]
    (F : aW → E) (hF : IntegrableOn F O volume) :
    (∫ p in O, F p) = (∫ p in S, F p) + ∫ p in S, F (p - v) := by
  rw [setIntegral_congr_set oyv,
    setIntegral_union k8Y oyu.measurableSet
      (hF.mono_set jvt) (hF.mono_set oyx)]
  congr 1
  exact (uoA.integral_comp
    (by
      have hfun : (fun p : aW => p - v) = fun p => -v + p := by
        funext p
        abel
      rw [hfun]
      exact (MeasurableEquiv.addLeft (-v)).measurableEmbedding) F).symm
theorem jvh
    {E : Type*} [Qo E] [Qw ℝ E] [CompleteSpace E]
    {f g : aW → E} {phi : aW → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S))
    (hp : MemLp phi 2 (volume.restrict O)) :
    (∫ p in O, phi p • cQt f g p) =
      (∫ p in S, phi p • g p) + ∫ p in S, phi (p - v) • f p := by
  rw [uoz _
    (bLJ (h7C hf hg) hp)]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hpS
    rw [guv f g hpS]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hpS
    rw [uoB f g hpS]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "O" => bWu
local notation "v" => eMS
theorem feA (x s : ℝ) :
    g8 x s - v = g8 x (s - 1) := by
  ext i
  fin_cases i <;> simp [eMS, g8]
theorem oxK
    {E : Type*} [Qo E] [Qw ℝ E]
    {f : aW → E} (hf : Qh ℝ 1 f) (a p w : aW) :
    fderiv ℝ (fun q => f (q - a)) p w = fderiv ℝ f (p - a) w := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const a
  have hd := ((hf.differentiable (by norm_num) (p - a)).hasFDerivAt.comp p ht).fderiv
  have h := congrArg (fun L : aW →L[ℝ] E => L w) hd
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using h
theorem oxL {phi : aW → ℝ} (hs : tsupport phi ⊆ O) :
    (∀ x : ℝ, phi (g8 x 1) = 0) ∧
    (∀ x : ℝ, phi (g8 x (-1)) = 0) ∧
    (∀ s : ℝ, phi (g8 0 s) = 0) ∧
    (∀ s : ℝ, phi (g8 c9 s) = 0) := by
  have hz {p : aW} (hp : p ∉ O) : phi p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (hs h)
  refine ⟨fun x => hz ?_, fun x => hz ?_, fun s => hz ?_, fun s => hz ?_⟩ <;>
    simp [bWu, g8]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
theorem eM6
    {F : Type*} [Qo F] {u : aW → F}
    {a : aW} {R : ℝ} (hu : Qe u (Metric.closedBall a R))
    (p : ℝ≥0∞) : MemLp u p (volume.restrict (Metric.ball a R)) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball a R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hu
  apply MemLp.of_bound ((hu.mono Metric.ball_subset_closedBall).aestronglyMeasurable
    Metric.isOpen_ball.measurableSet) C
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
theorem oyN
    (e : M → EuclideanSpace ℝ (Fin m)) (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (b : M) {u : aW → EuclideanSpace ℝ (Fin n)}
    {W : Fin 2 → aW → EuclideanSpace ℝ (Fin n)}
    {a : aW} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hu : ContinuousOn u (Metric.closedBall a R))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (Metric.ball a R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j)
      (Metric.ball a R))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 n) b).target)
    (hrange : MapsTo u (Metric.closedBall a R) K) :
    let f := (extChartAt (𝓡 n) b).symm ∘ u
    let V := fun i p => fderiv ℝ (e ∘ (extChartAt (𝓡 n) b).symm) (u p) (W i p)
    MemLp (e ∘ f) 2 (volume.restrict (Metric.ball a r)) ∧
      (∀ i, MemLp (V i) 2 (volume.restrict (Metric.ball a r))) ∧
      (∀ i j, aaK i (fun p => V i p j) (fun p => e (f p) j)
        (Metric.ball a r)) ∧
      ∀ i, ∀ᵐ p ∂volume.restrict (Metric.ball a r),
        V i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f p)) := by
  let c := extChartAt (𝓡 n) b
  let F := e ∘ c.symm
  let f := c.symm ∘ u
  let V := fun i p => fderiv ℝ F (u p) (W i p)
  have htarget : IsOpen c.target := isOpen_extChartAt_target b
  have hF : ContDiffOn ℝ 1 F c.target := by
    intro y hy
    have hi := (contMDiffOn_extChartAt_symm (n := ∞) b _ hy).contMDiffAt
      (htarget.mem_nhds hy)
    exact (contMDiffAt_iff_contDiffAt.mp
      ((he _).comp y (hi.of_le (m := 1) (by simp)))).contDiffWithinAt
  have hmap : MapsTo u (Metric.closedBall a R) c.target := fun _ hp => hKt (hrange hp)
  have hFD : ContinuousOn (fderiv ℝ F) c.target :=
    hF.continuousOn_fderiv_of_isOpen htarget (by simp)
  have h7M : ContinuousOn (fun p => fderiv ℝ F (u p)) (Metric.closedBall a R) :=
    hFD.comp hu hmap
  have hFu : ContinuousOn (e ∘ f) (Metric.closedBall a R) :=
    hF.continuousOn.comp hu hmap
  have hsub : Metric.ball a r ⊆ Metric.ball a R := Metric.ball_subset_ball hrR.le
  have cQ : Metric.ball a r ⊆ Metric.closedBall a R :=
    hsub.trans Metric.ball_subset_closedBall
  have upg (p : aW) (hp : p ∈ Metric.closedBall a R) :
      DifferentiableAt ℝ F (u p) :=
    (hF.contDiffAt (htarget.mem_nhds (hmap hp))).differentiableAt (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn h7M
  have guB (i : Fin 2) : MemLp (V i) 2 (volume.restrict (Metric.ball a R)) := by
    have hmeas : AEStronglyMeasurable (fun p => fderiv ℝ F (u p))
        (volume.restrict (Metric.ball a R)) :=
      (h7M.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet
    have hm := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hmeas.prodMk (hW i).aestronglyMeasurable)
    apply ((hW i).norm.const_mul C).mono' hm
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    exact (fderiv ℝ F (u p)).le_opNorm (W i p) |>.trans
      (mul_le_mul_of_nonneg_right (hC p (Metric.ball_subset_closedBall hp)) (norm_nonneg _))
  refine ⟨(eM6 hFu 2).mono_measure
    (Measure.restrict_mono hsub le_rfl),
    (fun i => (guB i).mono_measure (Measure.restrict_mono hsub le_rfl)), ?_, ?_⟩
  · intro i j
    let P := EuclideanSpace.proj (𝕜 := ℝ) j
    have hFP : ContDiffOn ℝ 1 (P ∘ F) c.target := P.contDiff.comp_contDiffOn hF
    have hwF := q6.kK9 hr hrR
      (eM6 hu 4) hW hw htarget hK hKt hrange hFP i
    apply bWv (Eventually.of_forall fun _ => rfl) ?_ hwF
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    rw [fderiv_comp (u p) P.differentiableAt (upg p (cQ hp)), P.fderiv]
    rfl
  · intro i
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    have hci := (contMDiffOn_extChartAt_symm (n := ∞) b _ (hmap (cQ hp))).contMDiffAt
      (htarget.mem_nhds (hmap (cQ hp)))
    refine ⟨mfderiv (𝓡 n) (𝓡 n) c.symm (u p) (W i p), ?_⟩
    have hd := mfderiv_comp (u p) ((he _).mdifferentiableAt (by simp))
      (hci.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact (congrArg (fun T => T (W i p)) hd).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology BigOperators
namespace PoincareMT
def bAg (R : ℝ) (j : ℕ) : ℝ := R / 4 ^ j
theorem dmF {R : ℝ} (hR : 0 < R) (j : ℕ) :
    0 < bAg R j := by unfold bAg; positivity
theorem jvI {R : ℝ} (hR : 0 < R) :
    Antitone (bAg R) := by
  intro i j hij
  unfold bAg
  gcongr
  norm_num
theorem uue (R : ℝ) (j : ℕ) :
    bAg R (j + 1) = bAg R j / 4 := by
  simp only [bAg, pow_succ, div_mul_eq_div_div]
def bWA (a : aW) (R : ℝ) (N : ℕ) (p : aW) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
    bg6 a (bAg R j) p
theorem feE (a : aW) (R : ℝ) (N : ℕ) :
    Qh ℝ ∞ (bWA a R N) := by
  apply contDiff_const.mul
  exact ContDiff.sum (fun j _ => jvN a _)
theorem k9K (a : aW) (R : ℝ) (N : ℕ) (p : aW) :
    0 ≤ bWA a R N p := by
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg (fun j _ => ozX a _ p)
theorem k9L (a : aW) (R : ℝ)
    {N : ℕ} (hN : 0 < N) (p : aW) : bWA a R N p ≤ 1 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hsum : (∑ j ∈ Finset.range N,
      bg6 a (bAg R j) p) ≤ (N : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.range N)
      (g := fun _ => (1 : ℝ)) (fun j _ => ozY a _ p)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (inv_mul_cancel₀ hn)
theorem jvJ {a p q : aW} {R : ℝ}
    (hR : 0 < R) (N : ℕ) (hpq : ‖p - a‖ ≤ ‖q - a‖) :
    bWA a R N q ≤ bWA a R N p := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum (fun j _ =>
    usA (dmF hR j) hpq)
theorem k9M {a p : aW} {R : ℝ}
    (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (hp : ‖p - a‖ ≤ bAg R N / 2) :
    bWA a R N p = 1 := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
      bg6 a (bAg R j) p = 1 := by
    apply ozZ (dmF hR j)
    exact hp.trans (div_le_div_of_nonneg_right
      (jvI hR (Nat.le_of_lt (Finset.mem_range.mp hj)))
      (by norm_num))
  simp only [bWA, Finset.sum_congr rfl hterm,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
theorem fKy {a p : aW} {R : ℝ}
    (hR : 0 < R) (N : ℕ) (hp : R ≤ ‖p - a‖) :
    bWA a R N p = 0 := by
  have hterm (j : ℕ) (_hj : j ∈ Finset.range N) :
      bg6 a (bAg R j) p = 0 := by
    apply k9X (dmF hR j)
    have hj := jvI hR (Nat.zero_le j)
    simp only [bAg, pow_zero, div_one] at hj
    exact hj.trans hp
  simp only [bWA, Finset.sum_congr rfl hterm,
    Finset.sum_const_zero, mul_zero]
theorem uuf (a p : aW) (R : ℝ) (N : ℕ) (i : Fin 2) :
    fderiv ℝ (bWA a R N) p (EuclideanSpace.single i 1) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        fderiv ℝ (bg6 a (bAg R j)) p
          (EuclideanSpace.single i 1) := by
  have hd (j : ℕ) : Qt ℝ
      (bg6 a (bAg R j)) p :=
    (jvN a _).differentiable (by simp) p
  unfold bWA
  rw [fderiv_const_mul (DifferentiableAt.fun_sum (fun j _ => hd j)),
    fderiv_fun_sum (fun j _ => hd j)]
  simp
private theorem oAH {a p : aW} {R : ℝ}
    (hR : 0 < R) {j k : ℕ} (hjk : j < k) (i : Fin 2) :
    fderiv ℝ (bg6 a (bAg R j)) p
        (EuclideanSpace.single i 1) *
      fderiv ℝ (bg6 a (bAg R k)) p
        (EuclideanSpace.single i 1) = 0 := by
  by_cases hp : ‖p - a‖ ≤ bAg R j / 2
  · rw [oz0 (dmF hR j)
      (Or.inl hp)]
    simp
  · have hjk' := jvI hR (Nat.succ_le_of_lt hjk)
    rw [uue] at hjk'
    have hzero := oz0
      (dmF hR k) (p := p) (Or.inr (by
        linarith [dmF hR j]))
    rw [hzero]
    simp
private theorem uug {I : Type*} (s : Finset I) (f : I → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · exact (pow_two _).symm
  · intro j hj hji
    exact h i hi j hj hji.symm
  · exact fun hnot => (hnot hi).elim
theorem k9N (a : aW) {R : ℝ}
    (hR : 0 < R) {N : ℕ} (hN : 0 < N) (i : Fin 2) :
    (∫ p, (fderiv ℝ (bWA a R N) p
      (EuclideanSpace.single i 1)) ^ 2) =
      (∫ p, (fderiv ℝ (bg6 0 1) p
        (EuclideanSpace.single i 1)) ^ 2) / N := by
  have hpoint (p : aW) :
      (fderiv ℝ (bWA a R N) p (EuclideanSpace.single i 1)) ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range N,
        (fderiv ℝ (bg6 a (bAg R j)) p
          (EuclideanSpace.single i 1)) ^ 2 := by
    rw [uuf, mul_pow]
    congr 1
    apply uug
    intro j _ k _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact oAH hR h i
    · rw [mul_comm]
      exact oAH hR h i
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
    usC a (dmF hR j) i)]
  simp_rw [usE a (dmF hR _) i]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.aPG
namespace PoincareMT
def laq : aW ≃ₗᵢ[ℝ] aW :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
theorem oAJ (p : aW) (i : Fin 2) :
    laq p i = p (Equiv.swap (0 : Fin 2) 1 i) := rfl
theorem uuE (i : Fin 2) :
    laq (EuclideanSpace.single i 1) =
      EuclideanSpace.single (Equiv.swap (0 : Fin 2) 1 i) 1 :=
  LinearIsometryEquiv.piLpCongrLeft_single _ _ _
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "I" => Icc (0 : ℝ) c9
local notation "S" => interior pJ
local notation "a" => c9 / 2
def bfA (x : ℝ) : ℝ :=
  if x < c9 / 2 then x + c9 / 2 else x - c9 / 2
theorem k9R : Measurable bfA :=
  Measurable.ite measurableSet_Iio (measurable_id.add measurable_const)
    (measurable_id.sub measurable_const)
theorem guw :
    MeasurePreserving (fun p : aW => p 0) (volume.restrict S) (volume.restrict I) := by
  have hp : Measurable (fun p : aW => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable
  refine ⟨hp, ?_⟩
  rw [← bO0.map_eq,
    Measure.map_map hp bO0.measurable]
  change Measure.map Prod.fst
    ((volume.restrict I).prod (volume.restrict (Icc (0 : ℝ) 1))) = volume.restrict I
  rw [Measure.map_fst_prod]
  simp only [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, one_smul]
theorem fKs :
    MeasurePreserving bfA (volume.restrict I) (volume.restrict I) := by
  refine ⟨k9R, ?_⟩
  rw [← guw.map_eq,
    Measure.map_map k9R
      guw.measurable]
  have heq : (fun p : aW => bfA (p 0)) =
      fun p => a6B p 0 := by
    funext p
    simp only [bfA, a6B]
    split_ifs <;> rfl
  rw [show bfA ∘ (fun p : aW => p 0) =
    (fun p => a6B p 0) from heq]
  rw [guw.map_eq]
  exact (guw.comp
    eq5).map_eq
theorem usi :
    ∀ᵐ x ∂volume.restrict I, bfA (bfA x) = x := by
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ c9 := by
    apply ae_iff.mpr
    simp only [not_not]
    exact measure_singleton _
  filter_upwards [ae_restrict_of_ae hn, ae_restrict_mem measurableSet_Icc] with x hx hI
  by_cases hl : x < a
  · have hsum : ¬x + a < a := by linarith [hI.1]
    simp only [bfA, if_pos hl, if_neg hsum, add_sub_cancel_right]
  · have hsub : x - a < a := by
      have hlt : x < c9 := lt_of_le_of_ne hI.2 hx
      linarith
    simp only [bfA, if_neg hl, if_pos hsub, sub_add_cancel]
theorem ozP (x s : ℝ) :
    a6B (g8 x s) = g8 (bfA x) s := by
  simp only [a6B, bfA, g8, Matrix.cons_val_zero]
  split_ifs <;> ext i <;> fin_cases i <;> simp
theorem usj
    {E : Type*} [Qo E] [Qw ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict I)) :
    (∫ x in I, f (bfA x)) = ∫ x in I, f x := by
  have hh : AEStronglyMeasurable f (Measure.map bfA (volume.restrict I)) := by
    rw [fKs.map_eq]
    exact hf
  have h := integral_map k9R.aemeasurable hh
  rw [fKs.map_eq] at h
  exact h.symm
theorem ozQ
    {E : Type*} [Qo E] [Qw ℝ E] [CompleteSpace E]
    {phi : ℝ → ℝ} {f : ℝ → E}
    (hp : AEStronglyMeasurable phi (volume.restrict I))
    (hf : AEStronglyMeasurable f (volume.restrict I)) :
    (∫ x in I, phi x • f (bfA x)) =
      ∫ x in I, phi (bfA x) • f x := by
  have hpm := hp.comp_quasiMeasurePreserving
    fKs.quasiMeasurePreserving
  have hpair : AEStronglyMeasurable
      (fun x => phi (bfA x) • f x) (volume.restrict I) := hpm.smul hf
  rw [← usj hpair]
  apply integral_congr_ae
  filter_upwards [usi] with x hx
  rw [hx]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
theorem laj {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · apply IsLocalMin.deriv_eq_zero
    filter_upwards [] with y
    rw [Real.smoothTransition.zero_of_nonpos hx]
    exact Real.smoothTransition.nonneg y
  · apply IsLocalMax.deriv_eq_zero
    filter_upwards [] with y
    rw [Real.smoothTransition.one_of_one_le hx]
    exact Real.smoothTransition.le_one y
theorem utN :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Ql (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc : Qm (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_left _ _)
  · have hz : x ≤ 0 ∨ 1 ≤ x := by simp only [mem_Icc, not_and_or, not_le] at hx; grind
    rw [laj hz, abs_zero]
    exact le_max_right _ _
def cHG (j : ℕ) (p : aW) : ℝ :=
  Real.smoothTransition (((j : ℝ) + 1) / (c9 / 2) * (p 0 - c9 / 2))
theorem lae (j : ℕ) : Qh ℝ ∞ (cHG j) := by
  apply Real.smoothTransition.contDiff.comp
  exact contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const)
theorem utK (j : ℕ) (p : aW) :
    0 ≤ cHG j p ∧ cHG j p ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem oAx (j : ℕ) (s : ℝ) :
    cHG j (g8 0 s) = 0 ∧
      cHG j (g8 c9 s) = 1 := by
  have ha : 0 < c9 / 2 := by unfold c9; positivity
  have hj : 0 < (j : ℝ) + 1 := by positivity
  constructor
  · apply Real.smoothTransition.zero_of_nonpos
    change ((j : ℝ) + 1) / (c9 / 2) * (0 - c9 / 2) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos hj ha).le (by linarith)
  · apply Real.smoothTransition.one_of_one_le
    change 1 ≤ ((j : ℝ) + 1) / (c9 / 2) * (c9 - c9 / 2)
    have he : c9 - c9 / 2 = c9 / 2 := by ring
    rw [he, div_mul_cancel₀ _ ha.ne']
    linarith [Nat.cast_nonneg (α := ℝ) j]
theorem jvV (j : ℕ) (p : aW) (i : Fin 2) :
    fderiv ℝ (cHG j) p (EuclideanSpace.single i 1) =
      if i = 0 then ((j : ℝ) + 1) / (c9 / 2) *
        deriv Real.smoothTransition
          (((j : ℝ) + 1) / (c9 / 2) * (p 0 - c9 / 2)) else 0 := by
  let c := ((j : ℝ) + 1) / (c9 / 2)
  let L : aW →L[ℝ] ℝ := c • EuclideanSpace.proj (𝕜 := ℝ) 0
  have hF : HasFDerivAt (fun p : aW => c * (p 0 - c9 / 2)) L p := by
    simpa only [L, sub_mul, mul_sub, EuclideanSpace.coe_proj] using
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const
        (c9 / 2)).const_mul c)
  have hd := ((Real.smoothTransition.contDiff : Qh ℝ ∞ _).differentiable
    (by simp) _).hasDerivAt.comp_hasFDerivAt p hF
  change fderiv ℝ (Real.smoothTransition ∘
    (fun q : aW => c * (q 0 - c9 / 2))) p _ = _
  rw [hd.fderiv]
  fin_cases i <;> simp [L, c, mul_comm]
theorem oAw {p : aW} (hp : p 0 ≠ c9 / 2) :
    ∀ᶠ j : ℕ in atTop,
      cHG j p = if p 0 < c9 / 2 then 0 else 1 := by
  have ha : 0 < c9 / 2 := by unfold c9; positivity
  rcases lt_or_gt_of_ne hp with hl | hr
  · filter_upwards [] with j
    rw [if_pos hl]
    apply Real.smoothTransition.zero_of_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl.le)
  · obtain ⟨N, hN⟩ := exists_nat_gt ((c9 / 2) / (p 0 - c9 / 2))
    have hN' := (div_lt_iff₀ (sub_pos.mpr hr)).mp hN
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [if_neg (not_lt.mpr hr.le)]
    apply Real.smoothTransition.one_of_one_le
    change 1 ≤ ((j : ℝ) + 1) / (c9 / 2) * (p 0 - c9 / 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    have hNj : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith
theorem utJ {p : aW}
    (hp : p 0 ≠ c9 / 2) (i : Fin 2) :
    ∀ᶠ j : ℕ in atTop,
      fderiv ℝ (cHG j) p (EuclideanSpace.single i 1) = 0 := by
  filter_upwards [oAw hp] with j hj
  rw [jvV]
  split_ifs with hi
  · have hz : cHG j p = 0 ∨ cHG j p = 1 := by
      rw [hj]
      split_ifs <;> simp
    have harg : ((j : ℝ) + 1) / (c9 / 2) * (p 0 - c9 / 2) ≤ 0 ∨
        1 ≤ ((j : ℝ) + 1) / (c9 / 2) * (p 0 - c9 / 2) := by
      rcases hz with hz | hz
      · exact Or.inl (Real.smoothTransition.zero_iff_nonpos.mp hz)
      · exact Or.inr (Real.smoothTransition.eq_one_iff_one_le.mp hz)
    rw [laj harg, mul_zero]
  · rfl
theorem utO
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbound : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    (j : ℕ) (p : aW) {z : ℝ}
    (hz : |z| ≤ L * |p 0 - c9 / 2|) :
    |fderiv ℝ (cHG j) p (EuclideanSpace.single (0 : Fin 2) 1) * z| ≤
      C * L := by
  let a := c9 / 2
  let c := ((j : ℝ) + 1) / a
  have ha : 0 < a := by dsimp [a]; unfold c9; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  rw [jvV]
  simp only [ite_true]
  change |(c * deriv Real.smoothTransition (c * (p 0 - a))) * z| ≤ C * L
  by_cases hin : c * (p 0 - a) ∈ Ioo (0 : ℝ) 1
  · have hx : 0 ≤ p 0 - a := (pos_of_mul_pos_right hin.1 hc.le).le
    rw [abs_mul, abs_mul, abs_of_pos hc]
    calc
      _ ≤ (c * C) * (L * |p 0 - a|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbound _) hc.le) hz
          (abs_nonneg _) (mul_nonneg hc.le hC)
      _ = C * L * (c * (p 0 - a)) := by rw [abs_of_nonneg hx]; ring
      _ ≤ C * L := mul_le_of_le_one_right (mul_nonneg hC hL) hin.2.le
  · have hout : c * (p 0 - a) ≤ 0 ∨ 1 ≤ c * (p 0 - a) := by
      simp only [mem_Ioo, not_and_or, not_lt] at hin
      exact hin
    rw [laj hout, mul_zero, zero_mul, abs_zero]
    exact mul_nonneg hC hL
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT.amP
open Poincare.Analysis.Sobolev.Weak Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem usc
    (A : amP (n := n) e c0 c1)
    (R : E →L[ℝ] aW) (k : ℝ)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 mu) (hV : ∀ i, MemLp (V i) 2 mu)
    (hw : ∀ i, aaK i (V i) u S)
    (zW : (fun p => R (e (A.map p))) =ᵐ[mu] fun p => lO (k * u p)) :
    ∀ i, ∀ᵐ p ∂mu, ‖R (A.column i p)‖ ^ 2 = k ^ 2 * (V i p) ^ 2 :=
  ozs isOpen_interior hu hV hw
    (fun p => R (e (A.map p))) (fun i p => R (A.column i p))
    (fun i => R.comp_memLp' (Lp.memLp (A.column i)))
    (fun i j => k84 A.a5r (Lp.memLp (A.column i))
      (A.bIp i) R j) k zW
theorem ovM
    (A : amP (n := n) e c0 c1)
    (R : E →L[ℝ] aW) {k : ℝ} (hk : k ≠ 0)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 mu) (hV : ∀ i, MemLp (V i) 2 mu)
    (hw : ∀ i, aaK i (V i) u S)
    (zW : (fun p => R (e (A.map p))) =ᵐ[mu] fun p => lO (k * u p)) (i : Fin 2) :
    (∫ p in S, (V i p) ^ 2) ≤ (‖R‖ ^ 2 / k ^ 2) * ‖A.column i‖ ^ 2 := by
  have hsq : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hid := A.usc R k hu hV hw zW i
  have hi : Integrable (fun p => ‖A.column i p‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A.column i))).mp
      (Lp.memLp (A.column i))
  calc
    _ ≤ ∫ p in S, (‖R‖ ^ 2 / k ^ 2) * ‖A.column i p‖ ^ 2 := by
      apply integral_mono_ae (hV i).integrable_sq (hi.const_mul _)
      filter_upwards [hid] with p hp
      have hop := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R)
        (norm_nonneg (A.column i p)))).mpr (R.le_opNorm (A.column i p))
      rw [hp, mul_pow] at hop
      rw [div_mul_eq_mul_div, le_div_iff₀ hsq]
      nlinarith
    _ = _ := by rw [integral_const_mul, ← caw.eqZ]
end PoincareMT.amP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem ur4
    {E : Type*} [Qo E] [Qw ℝ E] [CompleteSpace E]
    {tau : ℝ ≃ₜ ℝ} (ht : Differentiable ℝ tau) (hmono : StrictMono tau)
    (h0 : tau 0 = 0) (hP : tau c9 = c9) (f : ℝ → E) :
    (∫ x in Icc (0 : ℝ) c9, deriv tau x • f (tau x)) =
      ∫ x in Icc (0 : ℝ) c9, f x := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := Icc (0 : ℝ) c9) measurableSet_Icc
    (fun x _ => (ht x).hasDerivAt.hasDerivWithinAt) (hmono.monotone.monotoneOn _) f
  rw [tau.continuous.image_Icc_of_strictMono hmono, h0, hP] at h
  exact h.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.bgM
open Poincare.Analysis.Sobolev.dMN
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem uuF
    (u V : aW → ℝ) (b : ℝ → ℝ)
    (hV : MemLp V 2 mu) (hb : MemLp b 2 nu)
    (alh : ∀ phi : aW → ℝ, Qh ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x))
    (f : aW → ℝ) (hf : Qh ℝ ∞ f) :
    (∫ p in S, f p * u p) ^ 2 ≤
      2 * (∫ p in S, (f p) ^ 2) *
        ((∫ p in S, (V p) ^ 2) + ∫ x in Icc (0 : ℝ) c9, (b x) ^ 2) := by
  let phi := cz3 f
  have jw : Qh ℝ ∞ phi := lah hf
  have hp : MemLp phi 2 mu := by
    apply (memLp_two_iff_integrable_sq jw.continuous.aestronglyMeasurable).mpr
    exact (jw.continuous.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  have acR : Ql (fun x => phi (g8 x 0)) :=
    jw.continuous.comp (by unfold g8; fun_prop)
  have ht : MemLp (fun x => phi (g8 x 0)) 2 nu :=
    (memLp_two_iff_integrable_sq acR.aestronglyMeasurable).mpr
      (acR.pow 2).integrableOn_Icc
  have hg := alh phi (jw.of_le (by simp)) (ut2 f)
  simp only [phi, ut3 hf, neg_mul,
    integral_neg] at hg
  have hbounds := ut4 hf
  have hv := (agK.dPO hp hV).trans
    (mul_le_mul_of_nonneg_right hbounds.1 (integral_nonneg (fun _ => sq_nonneg _)))
  have hb' := (agK.dPO ht hb).trans
    (mul_le_mul_of_nonneg_right hbounds.2 (integral_nonneg (fun _ => sq_nonneg _)))
  dsimp only [phi] at hv hb'
  have heq : (∫ p in S, f p * u p) = (∫ p in S, cz3 f p * V p) +
      ∫ x in Icc (0 : ℝ) c9, cz3 f (g8 x 0) * b x := by
    linarith
  rw [heq]
  nlinarith [sq_nonneg ((∫ p in S, cz3 f p * V p) -
    ∫ x in Icc (0 : ℝ) c9, cz3 f (g8 x 0) * b x)]
theorem us9
    (u V : aW → ℝ) (b : ℝ → ℝ)
    (hu : MemLp u 2 mu) (hV : MemLp V 2 mu) (hb : MemLp b 2 nu)
    (alh : ∀ phi : aW → ℝ, Qh ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x)) :
    (∫ p in S, (u p) ^ 2) ≤
      2 * ((∫ p in S, (V p) ^ 2) + ∫ x in Icc (0 : ℝ) c9, (b x) ^ 2) := by
  let U := (S).indicator u
  have hU : MemLp U 2 volume := (memLp_indicator_iff_restrict measurableSet_interior).mpr hu
  let r := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)
  have hr (j : ℕ) : 0 < r j := pow_pos (by norm_num) _
  have hrz : Tendsto r atTop (𝓝 0) := by
    simpa only [r, pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2)
  let f (j : ℕ) := aI1 (hr j) U
  have hf (j : ℕ) : Qh ℝ ∞ (f j) :=
    fER (hr j) (hU.locallyIntegrable (by norm_num))
  have hF (j : ℕ) : MemLp (f j) 2 mu := by
    apply (memLp_two_iff_integrable_sq (hf j).continuous.aestronglyMeasurable).mpr
    exact ((hf j).continuous.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  have hlim : Tendsto (fun j => eLpNorm (f j - u) 2 mu) atTop (𝓝 0) := by
    have ahv := jhl hr hrz (by norm_num) (by norm_num) hU
    have hbound (j : ℕ) : eLpNorm (f j - u) 2 mu ≤ eLpNorm (f j - U) 2 volume := by
      calc
        _ = eLpNorm (f j - U) 2 mu := eLpNorm_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_interior] with p hp
          simp only [Pi.sub_apply, U, indicator_of_mem hp])
        _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ahv
      (fun _ => bot_le) hbound
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hF u hu).mpr hlim
  have uuG (g : aW → ℝ) (hg : MemLp g 2 mu) :
      ‖hg.toLp g‖ ^ 2 = ∫ p in S, (g p) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with p hp
    simp only [real_inner_self_eq_norm_sq, hp, Real.norm_eq_abs, sq_abs]
  have hnorm : Tendsto (fun j => ∫ p in S, (f j p) ^ 2) atTop
      (𝓝 (∫ p in S, (u p) ^ 2)) := by
    simpa only [uuG] using hLp.norm.pow 2
  let A := bqv (F := ℝ) u hu
  have hpair : Tendsto (fun j => ∫ p in S, f j p * u p) atTop
      (𝓝 (∫ p in S, (u p) ^ 2)) := by
    have hh := (A.continuous.tendsto (hu.toLp u)).comp hLp
    simpa only [A, Function.comp_def, dPN, smul_eq_mul, mul_comm, ← sq] using hh
  have hsq : (∫ p in S, (u p) ^ 2) ^ 2 ≤
      2 * (∫ p in S, (u p) ^ 2) *
        ((∫ p in S, (V p) ^ 2) + ∫ x in Icc (0 : ℝ) c9, (b x) ^ 2) :=
    le_of_tendsto_of_tendsto' (hpair.pow 2) ((hnorm.const_mul 2).mul_const _)
      (fun j => uuF u V b hV hb alh (f j) (hf j))
  have hnonneg : 0 ≤ ∫ p in S, (u p) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have guT : 0 ≤ (∫ p in S, (V p) ^ 2) +
      ∫ x in Icc (0 : ℝ) c9, (b x) ^ 2 :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _))
  nlinarith
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.M64
open Proofs.lT
local notation "S" => interior pJ
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem ozB
    (x : ℝ) {rho : ℝ} (jD : 0 < rho) {F : aW → ℝ}
    (hF : IntegrableOn F (cQC x rho)) (hpos : ∀ p, 0 ≤ F p) :
    IntegrableOn (fun p => (rho * Real.exp (-p 1)) ^ 2 / 2 *
      F (bLK x rho p)) S ∧
    (∫ p in S, (rho * Real.exp (-p 1)) ^ 2 / 2 * F (bLK x rho p)) ≤
      ∫ p in cQC x rho, F p := by
  have hmap := (ozA x jD).image_subset
  have hw := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    isOpen_interior.measurableSet
    (fun p _ => ((k9H x rho).differentiable (by simp) p)
      |>.hasFDerivAt.hasFDerivWithinAt) (k9I x jD) F).mp
        (hF.mono_set hmap)
  have hdet (p : aW) : |(fderiv ℝ (bLK x rho) p).det| =
      (rho * Real.exp (-p 1)) ^ 2 / 2 := by
    rw [ozz, abs_of_nonneg (by positivity)]
  refine ⟨by simpa only [hdet, smul_eq_mul] using hw, ?_⟩
  calc
    _ = ∫ p in bLK x rho '' S, F p := by
      simpa only [hdet, smul_eq_mul] using
        (integral_image_eq_integral_abs_det_fderiv_smul volume
          isOpen_interior.measurableSet
          (fun p _ => ((k9H x rho).differentiable (by simp) p)
            |>.hasFDerivAt.hasFDerivWithinAt) (k9I x jD) F).symm
    _ ≤ _ := setIntegral_mono_set hF (Eventually.of_forall hpos) (Eventually.of_forall hmap)
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uf2
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    (hA : Qf (𝓡 2) (𝓡 (n + 1)) 1 A.map (interior pJ))
    (L0 L1 : ℝ → ℝ) (hL0 : Ql L0) (hL1 : Ql L1)
    (hzero : ∀ x ∈ Icc (0 : ℝ) c9, P.circle.quotient (L0 x) = (c0 x).2)
    (hone : ∀ x ∈ Icc (0 : ℝ) c9, P.circle.quotient (L1 x) = (c1 x).2)
    {D0 D1 : ℝ} (urM : L0 c9 = L0 0 + D0)
    (ae09 : L1 c9 = L1 0 + D1) : D0 = D1 := by
  obtain ⟨L, k, -, -, -, -, -, -, j4, ajN, -, -⟩ :=
    ovD P t A hA L0 L1 hL0 hL1 hzero hone urM
  have hP : 0 ≤ c9 := by unfold c9; positivity
  have hh := ajN 1 ⟨zero_le_one, le_rfl⟩
  rw [j4 c9 ⟨hP, le_rfl⟩, j4 0 ⟨le_rfl, hP⟩] at hh
  linarith
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
theorem up3
    {K : Set aW} (hK : IsClosed K) {u W : aW → ℝ} {i : Fin 2}
    (hW : MemLp W 2 volume) (hw : aaK i W u univ)
    (hu : ∀ p, p ∉ K → u p = 0) : ∀ᵐ p ∂volume, p ∉ K → W p = 0 := by
  have hueq : u =ᵐ[volume.restrict Kᶜ] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem hK.measurableSet.compl] with p hp
    exact hu p hp
  have hz : aaK i (fun _ : aW => (0 : ℝ)) (fun _ => 0) Kᶜ := by
    intro phi hp hc hs
    simp
  have hlocal := bWv hueq EventuallyEq.rfl
    (hw.restrict hK.isOpen_compl (subset_univ _))
  have heq := hlocal.ae_eq hK.isOpen_compl hz
    ((hW.restrict Kᶜ).locallyIntegrable (by norm_num))
    (locallyIntegrable_zero (μ := volume.restrict Kᶜ))
  exact (ae_restrict_iff' hK.measurableSet.compl).mp heq
theorem up4
    {K S : Set aW} (hK : Qm K) (hKS : K ⊆ S)
    {u W : aW → ℝ} {i : Fin 2}
    (hu : MemLp u 2 volume) (hW : MemLp W 2 volume)
    (hw : aaK i W u univ) (hsupport : ∀ p, p ∉ K → u p = 0)
    (phi : aW → ℝ) (jw : Qh ℝ 1 phi) :
    (∫ p in S, phi p * W p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) = 0 := by
  obtain ⟨oF, alb, hc, hrange, hone, -⟩ :=
    Poincare.Analysis.Sobolev.aOi.apg.bzR
      hK isOpen_univ (subset_univ _)
  let psi := fun p => oF p * phi p
  have hp : ContDiff ℝ 1 psi := (alb.of_le (by simp)).mul jw
  have hpc : Qx psi := hc.mul_right
  obtain ⟨L, zO⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hpc hp (by norm_num)
  have up5 (p : aW) (hpK : p ∈ K) : fderiv ℝ oF p = 0 := by
    have hmax : IsLocalMax oF p := Eventually.of_forall fun q => by
      rw [hone p hpK]
      exact (hrange (mem_range_self q)).2
    exact hmax.fderiv_eq_zero
  have hD (p : aW) (hpK : p ∈ K) :
      fderiv ℝ psi p = fderiv ℝ phi p := by
    dsimp only [psi]
    rw [fderiv_fun_mul (alb.differentiable (by simp) p) (jw.differentiable (by simp) p),
      hone p hpK, up5 p hpK]
    simp
  have hzero := up3 hK.isClosed hW hw hsupport
  have hleft : (∫ p, u p * fderiv ℝ psi p (EuclideanSpace.single i 1)) =
      ∫ p, u p * fderiv ℝ phi p (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards [] with p
    by_cases hpK : p ∈ K
    · rw [hD p hpK]
    · rw [hsupport p hpK, zero_mul, zero_mul]
  have hright : (∫ p, W p * psi p) = ∫ p, W p * phi p := by
    apply integral_congr_ae
    filter_upwards [hzero] with p hp
    by_cases hpK : p ∈ K
    · simp only [psi, hone p hpK, one_mul]
    · rw [hp hpK, zero_mul, zero_mul]
  have aqc := uoM hu hW hw zO hpc
  rw [hleft, hright] at aqc
  have hWI : (∫ p in S, phi p * W p) = ∫ p, phi p * W p := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hzero] with p hp hpS
    rw [hp (fun hpK => hpS (hKS hpK)), mul_zero]
  have huI : (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
      ∫ p, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hpS
    rw [hsupport p (fun hpK => hpS (hKS hpK)), mul_zero]
  rw [hWI, huI]
  calc
    _ = (∫ p, W p * phi p) +
        (∫ p, u p * fderiv ℝ phi p (EuclideanSpace.single i 1)) := by
      congr 1
      · exact integral_congr_ae (Eventually.of_forall fun p => mul_comm (phi p) (W p))
      · exact integral_congr_ae (Eventually.of_forall fun p =>
          mul_comm (fderiv ℝ phi p (EuclideanSpace.single i 1)) (u p))
    _ = 0 := by rw [aqc]; ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem uhU
    (g : RiemannianMetric n M) {gamma : ℝ → M}
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) c9) :
    (g.edist (gamma 0) (gamma x)).toReal ^ 2 ≤
      c9 * ∫ t in Icc (0 : ℝ) c9,
        (g.cV (gamma t) (jV gamma t)) ^ 2 := by
  let speed := M04.aPt g gamma
  have hc : Ql speed := M04.bR2 g kN
  have hd := g.crT kN.contMDiffOn
    (show x ∈ Icc (0 : ℝ) x from ⟨hx.1, le_rfl⟩)
  rw [M04.cey g kN hx.1] at hd
  have hI : 0 ≤ ∫ t in (0 : ℝ)..x, speed t :=
    intervalIntegral.integral_nonneg hx.1 (fun t _ => M04.cGn g gamma t)
  have hreal : (g.edist (gamma 0) (gamma x)).toReal ≤ ∫ t in (0 : ℝ)..x, speed t :=
    ENNReal.toReal_le_of_le_ofReal hI hd
  have hsq : (g.edist (gamma 0) (gamma x)).toReal ^ 2 ≤
      (∫ t in (0 : ℝ)..x, speed t) ^ 2 := by
    nlinarith [mul_self_le_mul_self ENNReal.toReal_nonneg hreal]
  have hcs := amv.fJ8 hx.1
    (hc.intervalIntegrable 0 x) ((hc.pow 2).intervalIntegrable 0 x)
  have hsub : (∫ t in (0 : ℝ)..x, speed t ^ 2) ≤
      ∫ t in Icc (0 : ℝ) c9, speed t ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.1]
    exact setIntegral_mono_set ((hc.pow 2).integrableOn_Icc)
      (Eventually.of_forall fun t => sq_nonneg (speed t))
      (Eventually.of_forall fun t ht => ⟨ht.1.le, ht.2.trans hx.2⟩)
  have hE : 0 ≤ ∫ t in Icc (0 : ℝ) c9, speed t ^ 2 :=
    integral_nonneg fun t => sq_nonneg (speed t)
  change _ ≤ c9 * ∫ t in Icc (0 : ℝ) c9, speed t ^ 2
  exact (hsq.trans hcs).trans
    ((mul_le_mul_of_nonneg_left hsub hx.1).trans
      (mul_le_mul_of_nonneg_right hx.2 hE))
theorem uhV
    (g : RiemannianMetric n M) {gamma : ℝ → M}
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (p8 : Function.Periodic gamma c9) (x : ℝ) :
    (g.edist (gamma 0) (gamma x)).toReal ^ 2 ≤
      c9 * ∫ t in Icc (0 : ℝ) c9,
        (g.cV (gamma t) (jV gamma t)) ^ 2 := by
  have hP : 0 < c9 := by unfold c9; positivity
  have heq : gamma (toIcoMod hP 0 x) = gamma x := by
    simpa only [toIcoMod, neg_smul, sub_eq_add_neg] using
      (p8.zsmul (-toIcoDiv hP 0 x)) x
  rw [← heq]
  exact uhU g kN
    (Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x))
theorem uhW
    (g : RiemannianMetric n M) {gamma : ℝ → M}
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (p8 : Function.Periodic gamma c9) :
    Function.Periodic (fun t => g.cV (gamma t) (jV gamma t))
      c9 := by
  let : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro t
  let a : ℝ → ℝ := fun s => s + c9
  have ha : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t :=
    ((contDiff_id.add contDiff_const).contDiffAt : ContDiffAt ℝ ∞ a t).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have hda : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t (1 : ℝ) = 1 := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      ((hasDerivAt_id t).add_const c9).deriv
  have heq : gamma ∘ a = gamma := funext p8
  have ht := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 n)
    (f := a) (g := gamma) (⟨t, 1⟩ : Qi 𝓘(ℝ, ℝ) ℝ)
    (kN.mdifferentiable one_ne_zero (a t)) ha
  rw [heq] at ht
  have anc : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a ⟨t, 1⟩ =
      (⟨t + c9, 1⟩ : Qi 𝓘(ℝ, ℝ) ℝ) := by
    change (⟨t + c9, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t 1⟩ :
      Qi 𝓘(ℝ, ℝ) ℝ) = _
    erw [hda]
  rw [anc] at ht
  exact (congrArg (fun v : Qi (𝓡 n) M => ‖v.2‖) ht).symm
theorem uhX
    (g : RiemannianMetric n M) {gamma : ℝ → M}
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (p8 : Function.Periodic gamma c9) :
    (∫ t in Ioo (-Real.pi) Real.pi,
      (g.cV (gamma t) (jV gamma t)) ^ 2) =
      ∫ t in Icc (0 : ℝ) c9,
        (g.cV (gamma t) (jV gamma t)) ^ 2 := by
  have hp : Function.Periodic
      (fun t => (g.cV (gamma t) (jV gamma t)) ^ 2) c9 :=
    fun t => congrArg (fun x : ℝ => x ^ 2) (uhW g kN p8 t)
  have h := hp.intervalIntegral_add_eq (-Real.pi) 0
  have rP : -Real.pi + c9 = Real.pi := by unfold c9; ring
  rw [rP, zero_add] at h
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le
      (by unfold c9; positivity), ← integral_Icc_eq_integral_Ioc] at h
  exact h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT
open Proofs.lT
def bIq {Y : Type*} (H : ℝ × (Y × Y) → Y)
    (center : Y) (gamma : ℝ → Y) (z : aW) : Y := by
  classical
  exact if z = 0 then center else
    H (1 - ay0 ‖z‖, center, gamma (cez z))
theorem k7S {Y : Type*} {gamma : ℝ → Y}
    (p8 : Function.Periodic gamma c9) {z : aW} (hz : z ≠ 0)
    {theta : ℝ} (aA8 : ‖z‖ • lO theta = z) :
    gamma (cez z) = gamma theta := by
  apply kKa p8
  have h := congrArg (fun w : aW => ‖z‖⁻¹ • w)
    ((fDG z).trans aA8.symm)
  simpa only [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul] using h
theorem juP {Y : Type*} (H : ℝ × (Y × Y) → Y)
    (center : Y) (gamma : ℝ → Y) (h0 : ∀ x, H (0, center, gamma x) = center)
    {z : aW} (hz : ‖z‖ ≤ 1 / 2) : bIq H center gamma z = center := by
  classical
  by_cases hz0 : z = 0
  · simp only [bIq, if_pos hz0]
  · rw [bIq, if_neg hz0,
      jgz (norm_nonneg z) hz, sub_self, h0]
theorem h7a {Y : Type*} (H : ℝ × (Y × Y) → Y)
    (center : Y) (gamma : ℝ → Y) (p8 : Function.Periodic gamma c9)
    {r : ℝ} (hr : 0 < r) (theta : ℝ) :
    bIq H center gamma (r • lO theta) =
      H (1 - ay0 r, center, gamma theta) := by
  classical
  have hn : ‖r • lO theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, amC, mul_one]
  have hz : r • lO theta ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  rw [bIq, if_neg hz,
    k7S p8 hz (by rw [hn]), hn]
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
omit [Qd (𝓡 n) ∞ M] in
theorem uhO
    (H : ℝ × (M × M) → M) (center : M) (gamma : ℝ → M)
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (p8 : Function.Periodic gamma c9)
    (h0 : ∀ x, H (0, center, gamma x) = center)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 H
        (t, center, gamma x)) :
    Qj (𝓡 2) (𝓡 n) 1 (bIq H center gamma) := by
  classical
  intro z
  by_cases hz : z = 0
  · subst z
    have hc : Qq (𝓡 2) (𝓡 n) 1 (fun _ : aW => center) 0 :=
      contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : aW)
      (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact juP H center gamma h0 (mem_ball_zero_iff.mp hw).le
  · obtain ⟨theta, lX, aA8⟩ := g8p hz
    have htime : Qq (𝓡 2) 𝓘(ℝ, ℝ) 1
        (fun w : aW => 1 - ay0 ‖w‖) z :=
      ((contDiffAt_const.sub (eHX.contDiffAt.comp z
        (contDiffAt_norm ℝ hz))).of_le (by simp)).contMDiffAt
    have ht : 1 - ay0 ‖z‖ ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hlo, hhi⟩ := d3l ‖z‖
      constructor <;> linarith
    have hmain := (hH _ ht (theta z)).comp z (htime.prodMk
      (contMDiffAt_const.prodMk (kN.contMDiffAt.comp z lX.contMDiffAt)))
    apply hmain.congr_of_eventuallyEq
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := hw
    rw [bIq, if_neg hw0,
      k7S p8 hw0 (aA8 w)]
    rfl
theorem ovQ {Y : Type*}
    (H : ℝ × (Y × Y) → Y) (center : Y) (gamma : ℝ → Y)
    (p8 : Function.Periodic gamma c9)
    (h1 : ∀ x, H (1, center, gamma x) = gamma x) (x : ℝ) :
    bIq H center gamma (lO x) = gamma x := by
  have h := h7a H center gamma p8 (r := 1) zero_lt_one x
  simpa only [one_smul, jgA, sub_zero, h1] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem uf3
    (g : RiemannianMetric n M) (hcompact : Qm (univ : Set M)) (S : ℝ) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (gamma beta : ℝ → M),
        Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma →
        Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 beta →
        Function.Periodic gamma c9 → Function.Periodic beta c9 →
        (∀ x ∈ Icc (0 : ℝ) c9,
          g.cV (gamma x) (jV gamma x) ≤ S) →
        (∀ x ∈ Icc (0 : ℝ) c9,
          g.cV (beta x) (jV beta x) ≤ S) →
        ∀ epsilon : ℝ, 0 ≤ epsilon → epsilon ≤ rho →
          (∀ x, g.edist (gamma x) (beta x) ≤ ENNReal.ofReal epsilon) →
          ∃ A : agw g gamma beta, A.area ≤ C * epsilon := by
  let : Qv M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin n))
      (Qg (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  obtain ⟨r, hr, H, hH, ad5, -, -⟩ :=
    u9.gq1 g hcompact
  obtain ⟨B, hB, hbound⟩ :=
    juo g hcompact hr H hH S
  refine ⟨r / 2, half_pos hr, B * volume.real pJ + 1,
    by positivity, ?_⟩
  intro gamma beta kN aam uf4 uf5 uf6 uf7
    epsilon hepsilon bxZ tO
  have kF (x : ℝ) : g.edist (gamma x) (beta x) ≤ ENNReal.ofReal (r / 2) :=
    (tO x).trans (ENNReal.ofReal_le_ofReal bxZ)
  have eqX (x : ℝ) : g.edist (gamma x) (beta x) < ENNReal.ofReal r :=
    (kF x).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  let input : aW → ℝ × (M × M) := fun p => (p 1, gamma (p 0), beta (p 0))
  let V : Set (ℝ × (M × M)) :=
    Ioo (-1 : ℝ) 2 ×ˢ {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}
  let U : Set aW := input ⁻¹' V
  let f : aW → M := H ∘ input
  have jU (i : Fin 2) : Qj (𝓡 2) 𝓘(ℝ, ℝ) 1
      (fun p : aW => p i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).contDiff.contMDiff
  have anc : Qj (𝓡 2) (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) 1 input :=
    (jU 1).prodMk ((kN.comp (jU 0)).prodMk (aam.comp (jU 0)))
  have hV : IsOpen V := isOpen_Ioo.prod (isOpen_lt continuous_edist continuous_const)
  have hU : IsOpen U := hV.preimage anc.continuous
  have hdom : pJ ⊆ U := by
    intro p hp
    exact ⟨⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩, eqX (p 0)⟩
  have hf : Qf (𝓡 2) (𝓡 n) 1 f U :=
    (hH.of_le (m := 1) (by simp)).comp anc.contMDiffOn (fun _ hp => hp)
  have aDY (x s : ℝ) : f (g8 (x + c9) s) =
      f (g8 x s) := by
    change H (s, gamma (x + c9), beta (x + c9)) =
      H (s, gamma x, beta x)
    rw [uf4 x, uf5 x]
  have jG (x : ℝ) : f (g8 x 0) = gamma x :=
    (ad5 _ _ (eqX x)).1
  have j4 (x : ℝ) : f (g8 x 1) = beta x :=
    (ad5 _ _ (eqX x)).2.1
  obtain ⟨A, hA⟩ := uc9 g hU hdom hf
    aDY jG j4
  refine ⟨A, ?_⟩
  have hdensity (p : aW) (hp : p ∈ pJ) :
      abV g A.map p ≤ B * epsilon := by
    rw [hA]
    have hfat := (hf.contMDiffAt (hU.mem_nhds (hdom hp))).mdifferentiableAt one_ne_zero
    have cHA := (hH.contMDiffAt (hV.mem_nhds (hdom hp))).mdifferentiableAt (by simp)
    have dAn : g.cV (f p)
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B := by
      dsimp only [f, input, Function.comp_def]
      rw [k6v p
        (kN.mdifferentiable one_ne_zero _) (aam.mdifferentiable one_ne_zero _) cHA]
      exact hbound (p 1) ⟨hp.2.2.1, hp.2.2.2⟩ _ _ (kF (p 0))
        _ (uf6 (p 0) ⟨hp.1, hp.2.1⟩)
        _ (uf7 (p 0) ⟨hp.1, hp.2.1⟩)
    have uf8 : g.cV (f p)
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤
          epsilon := by
      rw [uf9 hfat]
      change g.cV (H (p 1, gamma (p 0), beta (p 0)))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
          (fun s => H (s, gamma (p 0), beta (p 0))) (p 1) 1) ≤ epsilon
      rw [(ad5 _ _ (eqX (p 0))).2.2.2.1 (p 1)
        ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩]
      exact (ENNReal.toReal_le_toReal (ne_top_of_lt (eqX _)) ENNReal.ofReal_ne_top).mpr
        (tO _) |>.trans_eq (ENNReal.toReal_ofReal hepsilon)
    exact (ovh g f p).trans
      (mul_le_mul dAn uf8 (Real.sqrt_nonneg _) hB)
  have aeW := k6U
    dmp A.a2y
      ((ae_restrict_mem cZR).mono hdensity)
  change (∫ p in pJ, abV g A.map p) ≤ _
  exact aeW.trans (by nlinarith)
end PoincareMT.M64
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
theorem ui8 {F : Cover → ℝ}
    (hF : IntegrableOn F (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1))
    {a b : ℕ → ℝ} (ha : ∀ n, 1 < a n) (hb : ∀ n, b n < 2)
    (bEX : Tendsto a atTop (𝓝 1)) (c90 : Tendsto b atTop (𝓝 2)) :
    Tendsto (fun n => ∫ z in Icc (a n) (b n) ×ˢ Ioo (0 : ℝ) 1, F z) atTop
      (𝓝 (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, F z)) := by
  let B := Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1
  let K : ℕ → Set Cover := fun n => Icc (a n) (b n) ×ˢ Ioo (0 : ℝ) 1
  have hBm : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hKm (n : ℕ) : MeasurableSet (K n) := measurableSet_Icc.prod measurableSet_Ioo
  have hsub (n : ℕ) : K n ⊆ B :=
    fun z hz => ⟨⟨(ha n).trans_le hz.1.1, hz.1.2.trans_lt (hb n)⟩, hz.2⟩
  have hFi (n : ℕ) : Integrable ((K n).indicator F) :=
    (hF.mono_set (hsub n)).integrable_indicator (hKm n)
  have bEy : IntegrableOn (fun z => ‖F z‖) B := hF.norm
  have hbound : Integrable (B.indicator (fun z => ‖F z‖)) := bEy.integrable_indicator hBm
  have hlim (z : Cover) : Tendsto (fun n => (K n).indicator F z) atTop
      (𝓝 (B.indicator F z)) := by
    by_cases hz : z ∈ B
    · have har : ∀ᶠ n in atTop, a n < z.1 := (tendsto_order.mp bEX).2 _ hz.1.1
      have hbr : ∀ᶠ n in atTop, z.1 < b n := (tendsto_order.mp c90).1 _ hz.1.2
      apply tendsto_const_nhds.congr'
      filter_upwards [har, hbr] with n han hbn
      simp only [indicator_of_mem hz F,
        indicator_of_mem (show z ∈ K n from ⟨⟨han.le, hbn.le⟩, hz.2⟩) F]
    · have hzK (n : ℕ) : z ∉ K n := fun h => hz (hsub n h)
      simpa only [indicator_of_notMem hz F, indicator_of_notMem (hzK _) F]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hdom (n : ℕ) (z : Cover) : ‖(K n).indicator F z‖ ≤ B.indicator (fun y => ‖F y‖) z := by
    by_cases hz : z ∈ K n
    · simp only [indicator_of_mem hz F, indicator_of_mem (hsub n hz), le_refl]
    · rw [indicator_of_notMem hz F, norm_zero]
      by_cases hzB : z ∈ B
      · simpa only [indicator_of_mem hzB] using norm_nonneg (F z)
      · simp only [indicator_of_notMem hzB, le_refl]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (B.indicator (fun z => ‖F z‖)) (Eventually.of_forall fun n => (hFi n).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ (hdom n)) hbound (ae_of_all _ hlim)
  simpa only [integral_indicator (hKm _), integral_indicator hBm] using ht
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.agK
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {m n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem owQ
    (g : RiemannianMetric n M) {f : E → M} {U Q : Set E} (hU : IsOpen U)
    (hf : Qf (𝓡 m) (𝓡 n) 1 f U) (hQ : Qm Q) (hQU : Q ⊆ U)
    (L : ℝ≥0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Plane → E), LipschitzWith L u →
      ∀ x : Plane, u x ∈ Q → Qt ℝ u x →
        abV g (f ∘ u) x ≤ C := by
  let : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin n))
      (Qg (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let B := fun p : E × (E × E) =>
    g.inner (f p.1) (mfderiv (𝓡 m) (𝓡 n) f p.1 p.2.1)
      (mfderiv (𝓡 m) (𝓡 n) f p.1 p.2.2)
  let T := Q ×ˢ (Metric.closedBall (0 : E) L ×ˢ Metric.closedBall (0 : E) L)
  have hT : Qm T := hQ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hB : Qe B (U ×ˢ univ) := q6.kJS hU hf
  obtain ⟨C, hC⟩ := hT.bddAbove_image ((hB.mono
    (fun _ hp => ⟨hQU hp.1, mem_univ _⟩)).norm)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro u hu x hx hdx
  have hnorm (i : Fin 2) :
      fderiv ℝ u x (EuclideanSpace.single i 1) ∈ Metric.closedBall (0 : E) L := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((fderiv ℝ u x).le_opNorm _).trans (by
      simpa using (norm_fderiv_le_of_lipschitz ℝ hu : ‖fderiv ℝ u x‖ ≤ (L : ℝ)))
  have hdiag (i : Fin 2) : xZ g (f ∘ u) x i i ≤ max C 0 := by
    have hfd := (hf.contMDiffAt (hU.mem_nhds (hQU hx))).mdifferentiableAt one_ne_zero
    have hb := hC (mem_image_of_mem (fun p => ‖B p‖)
      (show (u x, fderiv ℝ u x (EuclideanSpace.single i 1),
        fderiv ℝ u x (EuclideanSpace.single i 1)) ∈ T from ⟨hx, hnorm i, hnorm i⟩))
    have hb' : |B (u x, fderiv ℝ u x (EuclideanSpace.single i 1),
        fderiv ℝ u x (EuclideanSpace.single i 1))| ≤ C := by
      simpa only [Real.norm_eq_abs] using hb
    have hle := (le_abs_self (B (u x, fderiv ℝ u x (EuclideanSpace.single i 1),
      fderiv ℝ u x (EuclideanSpace.single i 1)))).trans (hb'.trans (le_max_left C 0))
    simpa only [xZ, mfderiv_comp x hfd
      (mdifferentiableAt_iff_differentiableAt.mpr hdx), mfderiv_eq_fderiv,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply, B,
      Function.comp_apply] using! hle
  apply (fDD g (f ∘ u) x).trans
  simp only [agl, Matrix.trace_fin_two]
  linarith [hdiag 0, hdiag 1]
theorem uj8
    (g : RiemannianMetric n M) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qf (𝓡 m) (𝓡 n) 1 f U)
    {u : Plane → E} {L : ℝ≥0} (hu : LipschitzWith L u)
    {K : Set Plane} (hK : Qm K) (huK : MapsTo u K U) :
    IntegrableOn (abV g (f ∘ u)) K := by
  have hQ : Qm (u '' K) := hK.image hu.continuous
  have hQU : u '' K ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact huK hx
  obtain ⟨C, -, hbound⟩ := owQ g hU hf hQ hQU L
  let O := u ⁻¹' U
  have hO : IsOpen O := hU.preimage hu.continuous
  have hcont : Qe (f ∘ u) O :=
    hf.continuousOn.comp hu.continuous.continuousOn (fun _ hp => hp)
  have hKO : K ⊆ O := huK
  have hm := (jgu g hO hcont).mono_measure
    (Measure.restrict_mono hKO le_rfl)
  have hCI : Integrable (fun _ : Plane => C) (volume.restrict K) :=
    continuousOn_const.integrableOn_compact hK
  apply hCI.mono' hm
  filter_upwards [ae_restrict_mem hK.measurableSet,
    ae_restrict_of_ae (hu.ae_differentiableAt (μ := volume))] with x hx hdx
  rw [Real.norm_of_nonneg (ckn _ _ _)]
  exact hbound u hu x (mem_image_of_mem u hx) hdx
theorem uj9
    (g : RiemannianMetric n M) {f : E → M} {U Q : Set E} (hU : IsOpen U)
    (hf : Qf (𝓡 m) (𝓡 n) 1 f U) (hQ : Qm Q) (hQU : Q ⊆ U)
    {K : Set Plane} (hK : Qm K)
    {u : Plane → E} {v : ℕ → Plane → E} {L : ℝ≥0}
    (hu : LipschitzWith L u) (hv : ∀ j, LipschitzWith L (v j))
    (huQ : MapsTo u K Q) (hvQ : ∀ j, MapsTo (v j) K Q)
    (hval : ∀ x ∈ K, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hcol : ∀ᵐ x ∂volume, ∀ i : Fin 2, Tendsto
      (fun j => fderiv ℝ (v j) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1)))) :
    Tendsto (fun j => ∫ x in K, abV g (f ∘ v j) x) atTop
      (𝓝 (∫ x in K, abV g (f ∘ u) x)) := by
  obtain ⟨C, -, hbound⟩ := owQ g hU hf hQ hQU L
  have hdv : ∀ᵐ x ∂volume, ∀ j, Qt ℝ (v j) x :=
    ae_all_iff.mpr (fun j => (hv j).ae_differentiableAt (μ := volume))
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro j
    let O := (v j) ⁻¹' U
    have hO : IsOpen O := hU.preimage (hv j).continuous
    have hcont : Qe (f ∘ v j) O :=
      hf.continuousOn.comp (hv j).continuous.continuousOn (fun _ hp => hp)
    have hKO : K ⊆ O := fun _ hx => hQU (hvQ j hx)
    exact (jgu g hO hcont).mono_measure
      (Measure.restrict_mono hKO le_rfl)
  · exact continuousOn_const.integrableOn_compact hK
  · intro j
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae hdv] with x hx hdx
    rw [Real.norm_of_nonneg (ckn _ _ _)]
    exact hbound (v j) (hv j) x (hvQ j hx) (hdx j)
  · filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (hu.ae_differentiableAt (μ := volume)),
      ae_restrict_of_ae hdv, ae_restrict_of_ae hcol] with x hx hdu hdv hdc
    exact ujB g hU hf hdu hdv
      (hQU (huQ hx)) (fun j => hQU (hvQ j hx)) (hval x hx) hdc
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open Proofs.lT
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uls {H : Plane → ℝ} (hHc : Ql H)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {K : Set ℝ} (hK : Qm K) (hKsub : K ⊆ Ioo (0 : ℝ) 1) :
    Qm (aaP ∩ H ⁻¹' K) := by
  have heq : aaP ∩ H ⁻¹' K =
      {x : Plane | 0 ≤ a2T x} ∩ H ⁻¹' K := by
    ext x
    constructor
    · exact fun hx => ⟨((csL x).mpr hx.1).le, hx.2⟩
    · intro hx
      have hnorm := (dPU x).mp hx.1
      have hvalue := hKsub hx.2
      refine ⟨⟨lt_of_le_of_ne hnorm.1 ?_, lt_of_le_of_ne hnorm.2 ?_⟩, hx.2⟩
      · intro h
        have hz := hinner x h.symm
        linarith [hvalue.1]
      · intro h
        have ho := o9 x h
        linarith [hvalue.2]
  rw [heq]
  exact dAq.inter_right (hK.isClosed.preimage hHc)
theorem ulu {H : Plane → ℝ} (hHc : Ql H)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {K : Set ℝ} (hK : Qm K) (hKsub : K ⊆ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, 1 < a ∧ a ≤ b ∧ b < 2 ∧
      ∀ x ∈ aaP, H x ∈ K → ‖x‖ ∈ Icc a b := by
  let S := aaP ∩ H ⁻¹' K
  have hS : Qm S := uls hHc hinner o9 hK hKsub
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖p‖, ‖q‖, hp.1.1, hmin hq, hq.1.2, ?_⟩
    intro x hx hxK
    exact ⟨hmin ⟨hx, hxK⟩, hmax ⟨hx, hxK⟩⟩
  · refine ⟨3 / 2, 3 / 2, by norm_num, le_rfl, by norm_num, ?_⟩
    intro x hx hxK
    exact (hne ⟨x, hx, hxK⟩).elim
theorem ulv {H : Plane → ℝ} (hHc : Ql H)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    SurjOn H aaP (Ioo (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun r => H (r • lO 0)
  have hfc : Ql f := hHc.comp (continuous_id.smul continuous_const)
  have hf1 : f 1 = 0 := hinner _ (by rw [one_smul, amC])
  have hf2 : f 2 = 1 := o9 _ (by
    rw [norm_smul, amC, mul_one]
    norm_num)
  intro u hu
  obtain ⟨r, hr, hru⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    hfc.continuousOn (show u ∈ Icc (f 1) (f 2) from by rw [hf1, hf2]; exact ⟨hu.1.le, hu.2.le⟩)
  have hr1 : 1 < r := by
    apply lt_of_le_of_ne hr.1
    intro h
    rw [← h, hf1] at hru
    linarith [hu.1]
  have hr2 : r < 2 := by
    apply lt_of_le_of_ne hr.2
    intro h
    rw [h, hf2] at hru
    linarith [hu.2]
  refine ⟨r • lO 0, ?_, hru⟩
  have hnorm : ‖r • lO 0‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr1),
      amC, mul_one]
  change 1 < ‖r • lO 0‖ ∧ ‖r • lO 0‖ < 2
  rw [hnorm]
  exact ⟨hr1, hr2⟩
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 d0 d1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
theorem amP.und
    (A : amP (n := n) e c0 c1)
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : MeasurableSet K) (hKS : K ⊆ S)
    (f : aW → M) (V : Fin 2 → aW → E)
    (hf : MemLp (e ∘ f) 2 (volume.restrict K))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (ht : ∀ i, ∀ᵐ p ∂volume.restrict K,
      V i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f p)))
    (alh : ∀ (phi : aW → ℝ), Qh ℝ 1 phi → ∀ i : Fin 2,
      (∫ p in K, phi p • V i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (f p)) =
      (∫ p in K, phi p • A.column i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (A.map p)) +
      if i = 1 then
        (∫ x in I, phi (g8 x 1) • e (d1 x) -
          phi (g8 x 0) • e (d0 x)) -
        (∫ x in I, phi (g8 x 1) • e (c1 x) -
          phi (g8 x 0) • e (c0 x)) else 0) :
    ∃ B : amP (n := n) e d0 d1,
      B.map = K.piecewise f A.map ∧
      ∀ i, (B.column i : aW → E) =ᵐ[mu] K.piecewise (V i) (A.column i) := by
  classical
  let F := K.piecewise f A.map
  let D := fun i => K.piecewise (V i) (A.column i)
  have hFe : e ∘ F = K.piecewise (e ∘ f) (e ∘ A.map) := by
    funext p
    by_cases hp : p ∈ K <;> simp [F, hp]
  have hFl : MemLp (e ∘ F) 2 mu := by
    rw [hFe]
    exact eM4 hK hKS hf A.a5r
  have hDl (i : Fin 2) : MemLp (D i) 2 mu :=
    eM4 hK hKS (hV i) (Lp.memLp (A.column i))
  let column := fun i => (hDl i).toLp (D i)
  have hcoe (i : Fin 2) : (column i : aW → E) =ᵐ[mu] D i :=
    (hDl i).coeFn_toLp
  have aqc (phi : aW → ℝ) (jw : Qh ℝ 1 phi) (i : Fin 2) :
      (∫ p in S, phi p • column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (F p)) =
      (∫ p in S, phi p • A.column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (A.map p)) +
      if i = 1 then
        (∫ x in I, phi (g8 x 1) • e (d1 x) -
          phi (g8 x 0) • e (d0 x)) -
        (∫ x in I, phi (g8 x 1) • e (c1 x) -
          phi (g8 x 0) • e (c0 x)) else 0 := by
    have hc := (jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1))
    have hh := oxY hK hKS (e ∘ A.map) (e ∘ f)
      (A.column i) (V i) phi (fun p => fderiv ℝ phi p (EuclideanSpace.single i 1))
      _ A.a5r hf (Lp.memLp (A.column i)) (hV i)
      (biZ jw.continuous)
      (biZ hc) (alh phi jw i)
    have b9S : (∫ p in S, phi p • column i p) = ∫ p in S, phi p • D i p :=
      integral_congr_ae ((hcoe i).mono fun p hp => congrArg (fun v : E => phi p • v) hp)
    rw [b9S]
    rw [← hFe] at hh
    simpa +instances only [Function.comp_def, D] using! hh
  let B : amP (n := n) e d0 d1 := {
    map := F
    a5r := hFl
    column := column
    tangent := fun i => by
      have hlocal := (ae_restrict_iff' hK).mp (ht i)
      filter_upwards [hcoe i, ae_restrict_of_ae hlocal, A.tangent i] with p hp hl ha
      rw [hp]
      by_cases hpK : p ∈ K
      · have hFp : F p = f p := piecewise_eq_of_mem K f A.map hpK
        rw [hFp]
        simpa only [D, piecewise_eq_of_mem _ _ _ hpK] using hl hpK
      · have hFp : F p = A.map p := piecewise_eq_of_notMem K f A.map hpK
        rw [hFp]
        simpa only [D, piecewise_eq_of_notMem _ _ _ hpK] using ha
    bIp := fun i b => by
      intro phi jw hc hs
      have hz {p : aW} (h : p ∉ S) : phi p = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => h (hs ht))
      have hlo (x : ℝ) : phi (g8 x 0) = 0 := hz (by
        intro h
        exact lt_irrefl (0 : ℝ) ((aZJ _).mp h).2.2.1)
      have hhi (x : ℝ) : phi (g8 x 1) = 0 := hz (by
        intro h
        exact lt_irrefl (1 : ℝ) ((aZJ _).mp h).2.2.2)
      have hh := aqc phi (jw.of_le (by simp)) i
      simp only [hlo, hhi, zero_smul, sub_self, integral_zero, ite_self, add_zero] at hh
      have hp := biZ jw.continuous
      have hq := biZ
        ((jw.continuous_fderiv (by simp)).clm_apply
          (continuous_const (y := EuclideanSpace.single i 1)))
      let L := EuclideanSpace.proj (𝕜 := ℝ) b
      have r8 (v : aW → E) (hv : MemLp v 2 mu)
          (theta : aW → ℝ) (lX : MemLp theta 2 mu) :
          L (∫ p in S, theta p • v p) = ∫ p in S, theta p * v p b := by
        simpa only [map_smul, smul_eq_mul, L, EuclideanSpace.coe_proj] using
          (L.integral_comp_comm (bLJ hv lX)).symm
      have hscalar := congrArg L hh
      simp only [map_add] at hscalar
      rw [r8 (column i) (Lp.memLp (column i)) phi hp,
        r8 (fun p => e (F p)) hFl _ hq,
        r8 (A.column i) (Lp.memLp (A.column i)) phi hp,
        r8 (fun p => e (A.map p)) A.a5r _ hq] at hscalar
      have hold := A.bIp i b phi jw hc hs
      simp only [mul_comm] at hscalar hold ⊢
      linarith
    boundary := fun phi jw => by
      have hh := aqc phi jw 1
      simp only [ite_true] at hh
      rw [A.boundary phi jw] at hh
      exact hh.trans (by abel)
    aAh := fun phi jw hs => by
      have hh := aqc phi jw 0
      simpa using hh.trans (by simpa using A.aAh phi jw hs) }
  exact ⟨B, rfl, hcoe⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem eMN
    (g : RiemannianMetric n M) (e : M → E) (he : Qj (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qg (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    {f : aW → M} {p : aW} (hf : MDifferentiableAt (𝓡 2) (𝓡 n) f p)
    (i : Fin 2) :
    B (f p) (fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1))
      (fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1)) = xZ g f p i i := by
  have hh := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 n) (I'' := 𝓡 m)
    (f := f) (g := e) p (he.mdifferentiable (by simp) _) hf
  have hc := congrArg (fun L => L (EuclideanSpace.single i 1)) hh
  rw [mfderiv_eq_fderiv] at hc
  change fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1) =
    mfderiv (𝓡 n) (𝓡 m) e (f p)
      (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.single i 1)) at hc
  erw [hc, hdiag]
  simp only [xZ, EuclideanSpace.basisFun_apply]
theorem unr
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (e : M → E) (he : Qj (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qg (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (W : amP (n := n) e c0 c1) (hmap : W.map = A.map)
    (hcol : ∀ i, ∀ᵐ p ∂mu, W.column i p =
      fderiv ℝ (e ∘ A.map) p (EuclideanSpace.single i 1)) :
    ∀ᵐ p ∂mu, (B (W.map p) (W.column 0 p) (W.column 0 p) +
      B (W.map p) (W.column 1 p) (W.column 1 p)) / 2 = agl g A.map p := by
  filter_upwards [hcol 0, hcol 1, ae_restrict_of_ae A.beY,
    ae_restrict_mem isOpen_interior.measurableSet] with p h0 h1 hp hm
  rw [hmap, h0, h1]
  rw [eMN g e he B hdiag (hp (interior_subset hm)) 0,
    eMN g e he B hdiag (hp (interior_subset hm)) 1]
  simp only [agl, Matrix.trace_fin_two]
  ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.amP
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "T" => a4b
set_option maxHeartbeats 800000 in
theorem jvp (A : amP (n := n) e c0 c1) :
    ∃ W : amP (n := n) e c1 c0,
      W.map = A.map ∘ T ∧
      (∀ i, (W.column i : aW → E) =ᵐ[mu]
        fun p => (if i = 0 then (1 : ℝ) else -1) • A.column i (T p)) ∧
      ∀ (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ),
        W.anI Q r = A.anI Q r := by
  let sign := fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1
  let f := A.map ∘ T
  let V := fun i p => sign i • A.column i (T p)
  have hmp := dPZ
  have hf : MemLp (e ∘ f) 2 mu := A.a5r.comp_measurePreserving hmp
  have hV (i : Fin 2) : MemLp (V i) 2 mu :=
    ((Lp.memLp (A.column i)).comp_measurePreserving hmp).const_smul (sign i)
  let column := fun i => (hV i).toLp (V i)
  have hcoe (i : Fin 2) : column i =ᵐ[mu] V i := (hV i).coeFn_toLp
  have aaj (i : Fin 2) (b : Fin m) : aaK i
      (fun p => V i p b) (fun p => e (f p) b) S := by
    intro phi hp hc hs
    have hpc : Qh ℝ ∞ (phi ∘ T) := hp.comp eM1
    have hps : tsupport (phi ∘ T) ⊆ S := by
      rw [tsupport_comp_eq_preimage]
      intro p hpS
      have hTp : p ∈ T ⁻¹' S := hs hpS
      rwa [k7N] at hTp
    have hA := A.bIp i b (phi ∘ T) hpc (hc.comp_homeomorph T) hps
    have hz : (∫ p in S, (phi ∘ T) p • A.column i p b) +
        (∫ p in S, fderiv ℝ (phi ∘ T) p (EuclideanSpace.single i 1) • e (A.map p) b) = 0 := by
      simp only [smul_eq_mul, mul_comm] at hA ⊢
      linarith
    have ht := fey (fun p => e (A.map p) b)
      (fun p => A.column i p b) (hp.of_le (by simp)) i
    rw [hz, smul_zero] at ht
    simp only [smul_eq_mul] at ht
    change (∫ p in S, e (A.map (T p)) b * fderiv ℝ phi p (EuclideanSpace.single i 1)) =
      -(∫ p in S, (sign i • A.column i (T p)) b * phi p)
    simp only [PiLp.smul_apply, smul_eq_mul]
    dsimp only [sign] at *
    simp only [mul_comm] at ht ⊢
    linarith
  have fq (phi : aW → ℝ) (hp : Qh ℝ 1 phi) :
      (∫ p in S, phi p • V 1 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) • e (f p)) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) • e (c0 x) - phi (g8 x 0) • e (c1 x) := by
    have hpc : Qh ℝ 1 (phi ∘ T) :=
      hp.comp (eM1.of_le (by simp))
    have ht := fey (e ∘ A.map) (A.column 1) hp 1
    have hb := A.boundary (phi ∘ T) hpc
    simp only [Function.comp_apply] at ht hb
    rw [hb] at ht
    calc
      _ = -(∫ x in Icc (0 : ℝ) c9,
          (phi ∘ T) (g8 x 1) • e (c1 x) -
            (phi ∘ T) (g8 x 0) • e (c0 x)) := by simpa [V, f, sign] using ht
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [Function.comp_apply, cZX, sub_self, sub_zero, neg_sub]
  have ajN (phi : aW → ℝ) (hp : Qh ℝ 1 phi)
      (hs : ∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) :
      (∫ p in S, phi p • V 0 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) • e (f p)) = 0 := by
    have hpc : Qh ℝ 1 (phi ∘ T) :=
      hp.comp (eM1.of_le (by simp))
    have hs' : ∀ s ∈ Icc (0 : ℝ) 1,
        (phi ∘ T) (g8 c9 s) = (phi ∘ T) (g8 0 s) := by
      intro s hsI
      simp only [Function.comp_apply, cZX]
      exact hs (1 - s) ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
    have ht := fey (e ∘ A.map) (A.column 0) hp 0
    have hsA := A.aAh (phi ∘ T) hpc hs'
    simp only [Function.comp_apply] at ht hsA
    rw [hsA, smul_zero] at ht
    simpa only [V, sign, f, Function.comp_apply] using ht
  let W : amP (n := n) e c1 c0 := {
    map := f
    a5r := hf
    column := column
    tangent := fun i => by
      filter_upwards [hcoe i, hmp.quasiMeasurePreserving.ae (A.tangent i)] with p hp ht
      rw [hp]
      obtain ⟨v, hv⟩ := ht
      refine ⟨sign i • v, ?_⟩
      change mfderiv (𝓡 n) (𝓡 m) e (A.map (T p)) (sign i • v) = _
      rw [map_smul, hv]
    bIp := fun i b => bWv EventuallyEq.rfl
      ((hcoe i).symm.mono fun p hp => congrArg (fun v : E => v b) hp) (aaj i b)
    boundary := fun phi hp => by
      have hc : (∫ p in S, phi p • column 1 p) = ∫ p in S, phi p • V 1 p :=
        integral_congr_ae ((hcoe 1).mono fun p hp => congrArg (fun v : E => phi p • v) hp)
      rw [hc]
      exact fq phi hp
    aAh := fun phi hp hs => by
      have hc : (∫ p in S, phi p • column 0 p) = ∫ p in S, phi p • V 0 p :=
        integral_congr_ae ((hcoe 0).mono fun p hp => congrArg (fun v : E => phi p • v) hp)
      rw [hc]
      exact ajN phi hp hs }
  refine ⟨W, rfl, hcoe, ?_⟩
  intro Q r
  unfold anI
  calc
    _ = ∫ p in S, (r * Q (A.map (T p)) (A.column 0 (T p)) (A.column 0 (T p)) +
        r⁻¹ * Q (A.map (T p)) (A.column 1 (T p)) (A.column 1 (T p))) / 2 := by
      apply integral_congr_ae
      filter_upwards [hcoe 0, hcoe 1] with p hp0 hp1
      change (r * Q (f p) (column 0 p) (column 0 p) +
        r⁻¹ * Q (f p) (column 1 p) (column 1 p)) / 2 = _
      rw [hp0, hp1]
      simp [V, sign, f]
    _ = _ := k8G (fun p =>
      (r * Q (A.map p) (A.column 0 p) (A.column 0 p) +
        r⁻¹ * Q (A.map p) (A.column 1 p) (A.column 1 p)) / 2)
end PoincareMT.amP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem amP.replace
    (A : amP (n := n) e c0 c1)
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : MeasurableSet K) (hKS : K ⊆ S)
    (f : aW → M) (V : Fin 2 → aW → E)
    (hf : MemLp (e ∘ f) 2 (volume.restrict K))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (ht : ∀ i, ∀ᵐ p ∂volume.restrict K,
      V i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f p)))
    (alh : ∀ (phi : aW → ℝ), Qh ℝ 1 phi → ∀ i : Fin 2,
      (∫ p in K, phi p • V i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (f p)) =
      (∫ p in K, phi p • A.column i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (A.map p))) :
    ∃ B : amP (n := n) e c0 c1,
      B.map = K.piecewise f A.map ∧
      ∀ i, (B.column i : aW → E) =ᵐ[mu] K.piecewise (V i) (A.column i) := by
  classical
  let F := K.piecewise f A.map
  let D := fun i => K.piecewise (V i) (A.column i)
  have hFe : e ∘ F = K.piecewise (e ∘ f) (e ∘ A.map) := by
    funext p
    by_cases hp : p ∈ K <;> simp [F, hp]
  have hFl : MemLp (e ∘ F) 2 mu := by
    rw [hFe]
    exact eM4 hK hKS hf A.a5r
  have hDl (i : Fin 2) : MemLp (D i) 2 mu :=
    eM4 hK hKS (hV i) (Lp.memLp (A.column i))
  let column := fun i => (hDl i).toLp (D i)
  have hcoe (i : Fin 2) : (column i : aW → E) =ᵐ[mu] D i :=
    (hDl i).coeFn_toLp
  have aqc (phi : aW → ℝ) (jw : Qh ℝ 1 phi) (i : Fin 2) :
      (∫ p in S, phi p • column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (F p)) =
      (∫ p in S, phi p • A.column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (A.map p)) := by
    have hc := (jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1))
    have hh := oxV hK hKS (e ∘ A.map) (e ∘ f)
      (A.column i) (V i) phi (fun p => fderiv ℝ phi p (EuclideanSpace.single i 1))
      A.a5r hf (Lp.memLp (A.column i)) (hV i)
      (biZ jw.continuous)
      (biZ hc) (alh phi jw i)
    have b9S : (∫ p in S, phi p • column i p) = ∫ p in S, phi p • D i p :=
      integral_congr_ae ((hcoe i).mono fun p hp => congrArg (fun v : E => phi p • v) hp)
    rw [b9S]
    rw [← hFe] at hh
    simpa +instances only [Function.comp_def, D] using! hh
  let B : amP (n := n) e c0 c1 := {
    map := F
    a5r := hFl
    column := column
    tangent := fun i => by
      have hlocal := (ae_restrict_iff' hK).mp (ht i)
      filter_upwards [hcoe i, ae_restrict_of_ae hlocal, A.tangent i] with p hp hl ha
      rw [hp]
      by_cases hpK : p ∈ K
      · have hFp : F p = f p := piecewise_eq_of_mem K f A.map hpK
        rw [hFp]
        simpa only [D, piecewise_eq_of_mem _ _ _ hpK] using hl hpK
      · have hFp : F p = A.map p := piecewise_eq_of_notMem K f A.map hpK
        rw [hFp]
        simpa only [D, piecewise_eq_of_notMem _ _ _ hpK] using ha
    bIp := fun i b => by
      intro phi jw hc hs
      have hp := biZ jw.continuous
      have hq := biZ
        ((jw.continuous_fderiv (by simp)).clm_apply
          (continuous_const (y := EuclideanSpace.single i 1)))
      let L := EuclideanSpace.proj (𝕜 := ℝ) b
      have r8 (v : aW → E) (hv : MemLp v 2 mu)
          (theta : aW → ℝ) (lX : MemLp theta 2 mu) :
          L (∫ p in S, theta p • v p) = ∫ p in S, theta p * v p b := by
        simpa only [map_smul, smul_eq_mul, L, EuclideanSpace.coe_proj] using
          (L.integral_comp_comm (bLJ hv lX)).symm
      have hh := congrArg L (aqc phi (jw.of_le (by simp)) i)
      simp only [map_add] at hh
      rw [r8 (column i) (Lp.memLp (column i)) phi hp,
        r8 (fun p => e (F p)) hFl _ hq,
        r8 (A.column i) (Lp.memLp (A.column i)) phi hp,
        r8 (fun p => e (A.map p)) A.a5r _ hq] at hh
      have hold := A.bIp i b phi jw hc hs
      simp only [mul_comm] at hh hold ⊢
      linarith
    boundary := fun phi jw => (aqc phi jw 1).trans (A.boundary phi jw)
    aAh := fun phi jw ajN => (aqc phi jw 0).trans (A.aAh phi jw ajN) }
  exact ⟨B, rfl, hcoe⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ub8
    {M : Type u} [Qb M] [T2Space M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M]
    {a b : ℝ} {F : bY 3 M (Icc a b)}
    (G : bbY F) (hcompact : Qm (univ : Set M)) :
    k6r G := by
  intro Gamma mu hmu
  let e : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := e.compactSpace
  obtain ⟨epsilon, hepsilon, csG⟩ :=
    ucI F a hcompact Gamma Gamma.continuous hmu
  obtain ⟨k, nodes, ucJ⟩ :=
    ucH (F.metric a) Gamma Gamma.continuous hepsilon
  refine ⟨{
    k6q := k
    nodes := nodes
    gtJ := c9
    osp := Real.two_pi_pos
    covers := ?_ }⟩
  intro z
  obtain ⟨i, hi⟩ := ucJ z
  exact ⟨i, fun circumference h hc =>
    csG z (nodes i) hi circumference (G.product circumference h) hc.le⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uIg
    {gamma : ℝ → d6} (hg : Ql gamma) {A B a b : ℝ}
    (hinj : InjOn gamma (Icc A B)) (hab : a < b) (ha : A < a) (hb : b < B)
    {K U : Set d6} (hK : Qm K)
    (kO : ∀ t ∈ Icc a b, gamma t ∉ K) (hU : IsOpen U)
    (cW : frontier U = gamma '' Icc A B ∪ K)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Qz ℝ ℝ) {f : ℝ → ℝ}
    (hf : Qp ℝ ∞ f G.target)
    (hI : Icc a b ⊆ G.source) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    (htarget : Icc (G a) (G b) ⊆ G.target)
    {ua wa ub wb : ℝ} (P : aF9 f (G a) (G b) ua wa ub wb)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma a + r • L.symm (ua, wa) ∈ U) :
    ∃ delta > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) delta,
      (t, z) ∈ (P.aIh L.symm G.open_target hf).source ∧
      P.aIh L.symm G.open_target hf (t, z) ∈ closure U ∧
      (0 < z → P.aIh L.symm G.open_target hf (t, z) ∈ U) := by
  obtain ⟨rho, jD, H, hsource, hmap, _, _, w8⟩ :=
    uIl hg hinj hab ha hb hK kO
      L G hf hI hmono r7 himage htarget P
  have ffg : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0 := by
    simpa only [cW] using w8
  obtain ⟨epsilon, hepsilon, j8⟩ :=
    P.left.eNE (lt_min jD P.radius_pos)
  have cQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) epsilon :=
    Ioo_mem_nhdsGT hepsilon
  obtain ⟨r, hr, hrU⟩ := (cQ.and acX).exists
  have caE := j8 r hr
  let z := P.left.parameter r
  have hz : z ∈ Ioo (0 : ℝ) rho :=
    ⟨caE.2.1, caE.2.2.trans_le (min_le_left _ _)⟩
  have hzP : z ∈ Ioo (-P.radius) P.radius :=
    ⟨by linarith [caE.2.1, P.radius_pos], caE.2.2.trans_le (min_le_right _ _)⟩
  have hpoint : H (0, z) ∈ U := by
    rw [hmap, P.fLm L.symm G.open_target hf hzP,
      ← r7 a (hI (left_mem_Icc.mpr hab.le)), L.symm_apply_apply]
    change gamma a + P.left.parameter.symm (P.left.parameter r) • L.symm (ua, wa) ∈ U
    rw [P.left.parameter.left_inv caE.1]
    exact hrU
  let S := Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) rho
  have hS : S ⊆ H.source :=
    fun q hq => hsource ⟨hq.1, ⟨by linarith [hq.2.1, jD], hq.2.2⟩⟩
  have hconn : IsPreconnected (H '' S) :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image H (H.continuousOn.mono hS)
  have lU : H '' S ⊆ U := hconn.subset_of_closure_inter_subset hU
    ⟨H (0, z), ⟨(0, z), ⟨by simp, hz⟩, rfl⟩, hpoint⟩ (by
      rintro p ⟨hp, q, hq, rfl⟩
      by_contra hn
      have hpf : H q ∈ frontier U := ⟨hp, by simpa only [hU.interior_eq] using hn⟩
      exact hq.2.1.ne' ((ffg q (hS hq)).mp hpf))
  obtain ⟨eta, jh, fLt⟩ := fe0
    (P.aIh L.symm G.open_target hf)
    (fun t ht => P.d6L L.symm G.open_target hf
      (hmono (hI (left_mem_Icc.mpr hab.le)) (hI (right_mem_Icc.mpr hab.le)) hab)
      htarget ht)
  have hmin : 0 < min rho eta := lt_min jD jh
  refine ⟨min rho eta / 2, half_pos hmin, ?_⟩
  intro t ht s hs
  have dax : s < min rho eta := hs.2.trans_lt (half_lt_self hmin)
  have hsr : s < rho := dax.trans_le (min_le_left _ _)
  have hse : s < eta := dax.trans_le (min_le_right _ _)
  have hsH : (t, s) ∈ H.source := hsource ⟨ht, ⟨by linarith [hs.1], hsr⟩⟩
  have hpos : 0 < s → H (t, s) ∈ U :=
    fun hp => lU ⟨(t, s), ⟨ht, hp, hsr⟩, rfl⟩
  have hclosed : H (t, s) ∈ closure U := by
    rcases hs.1.eq_or_lt with hs0 | hp
    · exact frontier_subset_closure ((ffg (t, s) hsH).mpr hs0.symm)
    · exact subset_closure (hpos hp)
  exact ⟨fLt ⟨ht, ⟨by linarith [hs.1], hse⟩⟩,
    by simpa only [hmap] using hclosed,
    fun hp => by simpa only [hmap] using hpos hp⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uGO
    {gamma : ℝ → d6} (hg : Qh ℝ ∞ gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hab : a < b) (ha : 0 < a) (hb : b < T)
    (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) :
    ∃ (g : ℝ → d6) (l u : ℝ),
      (g = gamma ∨ g = fun t => gamma (T - t)) ∧
      Qh ℝ ∞ g ∧ g 0 = g T ∧ InjOn g (Ico 0 T) ∧
      g '' Icc 0 T = gamma '' Icc 0 T ∧
      0 < l ∧ l < u ∧ u < T ∧
      (∀ t ∈ Icc l u, deriv g t ≠ 0) ∧
      ∀ t ∈ Icc l u, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        g t + r • ajJ (deriv g t) ∈ U := by
  obtain ⟨delta, sigma, H, hdelta, oO, hmap, _, _, ad6⟩ :=
    uGP hg j6 hinj hab.le ha hb l7
      hU hV hdisj hfU hfV
  have azm : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) delta :=
    Ioo_mem_nhdsGT hdelta
  rcases oO with rfl | rfl
  · refine ⟨gamma, a, b, Or.inl rfl, hg, j6, hinj, rfl, ha, hab, hb, l7, ?_⟩
    intro t ht
    filter_upwards [azm] with r hr
    simpa only [hmap, bkz, one_mul] using
      (ad6 t ht r ⟨hr.1.le, hr.2.le⟩).2.2 hr.1
  · let g : ℝ → d6 := fun t => gamma (T - t)
    have hT : 0 < T := ha.trans hab |>.trans hb
    have hg' : Qh ℝ ∞ g := hg.comp (contDiff_const.sub contDiff_id)
    have hderiv (t : ℝ) : deriv g t = -deriv gamma (T - t) :=
      deriv_comp_const_sub gamma T t
    have hinj' : InjOn g (Ico 0 T) := by
      intro x hx y hy heq
      have hxy := oFc hT j6 hinj
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
        ⟨by linarith [hy.2], by linarith [hy.1]⟩ heq
      linarith
    have himage : g '' Icc 0 T = gamma '' Icc 0 T := by
      ext p
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
        simp only [g, sub_sub_cancel]
    have u7 {t : ℝ} (ht : t ∈ Icc (T - b) (T - a)) : T - t ∈ Icc a b :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨g, T - b, T - a, Or.inr rfl, hg', ?_, hinj', himage,
      by linarith, by linarith, by linarith, ?_, ?_⟩
    · simpa only [g, sub_zero, sub_self] using j6.symm
    · intro t ht
      rw [hderiv]
      exact neg_ne_zero.mpr (l7 _ (u7 ht))
    · intro t ht
      filter_upwards [azm] with r hr
      have h := (ad6 (T - t) (u7 ht) r ⟨hr.1.le, hr.2.le⟩).2.2 hr.1
      simpa only [hmap, bkz, g, hderiv, map_neg, smul_neg,
        neg_one_mul, neg_smul] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uOa
    (K : ℝ) {delta alpha : ℝ} (hdelta : 0 < delta) (bov : delta < 1)
    (aal : 0 ≤ alpha) :
    ∃ R : ℝ, 0 < R ∧ R < 1 / 10 ∧
      ∀ b : ℝ, 0 < b → b ≤ R → ∀ (N : ajz) (radius : ℝ), radius ≠ 0 →
        N.aW9 K →
        ∀ (u : ℝ × ℝ → d6) (S I : Set ℝ),
          IsOpen S → IsOpen I → Icc (0 : ℝ) b ⊆ I →
          Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ u (S ×ˢ I) →
          (∀ s ∈ S, N.metric.og (fun t => u (s, t)) I) →
          (∀ s ∈ S, u (s, 0) = r9 radius s) →
          ∀ normal : ℝ → d6, Qh ℝ ∞ normal →
            (∀ s, N.metric.inner (r9 radius s)
              (normal s) (normal s) = 1) →
            (∀ s, N.metric.inner (r9 radius s) (normal s)
              (jV (n := 2) (r9 radius) s) = 0) →
            (∀ s ∈ S, jV (n := 2) (fun t => u (s, t)) 0 = normal s) →
            ∀ a ∈ S,
              aD1 N.metric N.connection radius a ≤ alpha →
              (∀ t ∈ Ioo (0 : ℝ) b, u (a, t) ∈ ap4) →
              ∃ W : ℝ → d6, ∀ t ∈ Icc (0 : ℝ) b,
                ContDiffAt ℝ ∞ W t ∧
                N.metric.inner (u (a, t)) (W t) (W t) = 1 ∧
                N.metric.inner (u (a, t)) (W t)
                  (jV (n := 2) (fun r => u (a, r)) t) = 0 ∧
                (1 - delta) * aot N.metric radius a ≤
                  N.metric.inner (u (a, t))
                    (jV (n := 2) (fun s => u (s, t)) a) (W t) ∧
                (1 - delta) * aot N.metric radius a ≤
                  N.metric.cV (u (a, t))
                    (jV (n := 2) (fun s => u (s, t)) a) := by
  let kappa := Real.sqrt (max K 1)
  have hmax : 0 < max K 1 := zero_lt_one.trans_le (le_max_right K 1)
  have aaS : 0 < kappa := Real.sqrt_pos.mpr hmax
  have b0O : K ≤ kappa ^ 2 := by
    rw [Real.sq_sqrt hmax.le]
    exact le_max_left K 1
  obtain ⟨R, hR, a2H, hcomp⟩ :=
    uOb hdelta bov aaS aal
  refine ⟨R, hR, a2H, ?_⟩
  intro b hb hbR N radius aao hK u S I hS hI hsub hu ow fq
    normal hnormal hunit horth aev a ha aqn hmap
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hq : Qt ℝ (fun t => u (a, t)) 0 := by
    exact ((hu.contDiffOn.contDiffAt ((hS.prod hI).mem_nhds ⟨ha, hsub hz⟩)).comp 0
      (show ContDiffAt ℝ ∞ (fun t : ℝ => (a, t)) 0 from by fun_prop)).differentiableAt
        (by simp)
  have dAZ : Qu (fun t => u (a, t)) (normal a) 0 := by
    have h := hq.hasDerivAt
    rw [← a4e, aev a ha] at h
    exact h
  obtain ⟨W, j, v, aRb, cQ3, z4⟩ :=
    uOc N aao hS hI hu ow fq ha hb hsub
      (hunit a) (horth a) dAZ
  have z5 : -alpha ≤ v 0 := by
    obtain ⟨_, _, _, _, _, hv, _, _, _⟩ := z4 0 hz
    have hD := oHe N hS hI (hsub hz) hu
      fq hnormal aev ha
    rw [hD, aRb] at hv
    dsimp only at hv
    erw [fq a ha] at hv
    have nW := uOd N aao hnormal hunit horth a
    rw [hv]
    simpa only [div_eq_mul_inv, mul_comm] using (neg_le_neg aqn).trans nW
  have hj : ∀ t ∈ Icc (0 : ℝ) b, 1 - delta ≤ j t := by
    apply hcomp b hb hbR j v (fun t => -(N.connection.aF (u (a, t)) / 2) * j t)
      (fun t => N.connection.aF (u (a, t)) / 2)
    · intro t ht
      exact (z4 t ht).2.2.2.2.2.2.1
    · intro t ht
      exact (z4 t ht).2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt
    · intro t ht
      exact (z4 t ⟨ht.1.le, ht.2.le⟩).2.2.2.2.2.2.2.1
    · exact cQ3
    · exact z5
    · intro t _
      ring
    · intro t ht
      exact (hK (u (a, t)) (hmap t ht)).trans b0O
  refine ⟨W, ?_⟩
  intro t ht
  obtain ⟨hW, jye, lgE, _, hjeq, _, _, _, _⟩ := z4 t ht
  have hs := b5B N aao a
  have jG : (1 - delta) * aot N.metric radius a ≤
      N.metric.inner (u (a, t))
        (jV (n := 2) (fun s => u (s, t)) a) (W t) := by
    exact (le_div_iff₀ hs).mp (by simpa only [hjeq] using hj t ht)
  have hw9 : N.metric.cV (u (a, t)) (W t) = 1 := by
    change Real.sqrt (N.metric.inner (u (a, t)) (W t) (W t)) = 1
    rw [jye, Real.sqrt_one]
  have hpair := lfL N.metric (u (a, t))
    (jV (n := 2) (fun s => u (s, t)) a) (W t)
  rw [hw9, mul_one] at hpair
  exact ⟨hW, jye, lgE, jG, jG.trans ((le_abs_self _).trans hpair)⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open aOe ah8 abq RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uN6
    (N : ajz) {q X : ℝ → d6} {I : Set ℝ} {b : ℝ}
    (hb : 0 < b) (hI : IsOpen I)
    (hq : Qf 𝓘(ℝ, ℝ) (𝓡 2) ∞ q I)
    (ow : N.metric.og q I) (hsub : Icc (0 : ℝ) b ⊆ I)
    (hX : ∀ t ∈ I, ContDiffAt ℝ ∞ (af5 q (q t) X) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) b,
      afs N.metric q (afs N.metric q X 1) 1 t =
        -N.connection.curvature (q t) (X t)
          (jV (n := 2) q t) (jV (n := 2) q t))
    (horth : N.metric.inner (q 0) (jV (n := 2) q 0) (X 0) = 0)
    (uN7 : N.metric.inner (q 0) (jV (n := 2) q 0)
      (afs N.metric q X 1 0) = 0) :
    ∀ t ∈ Icc (0 : ℝ) b,
      N.metric.inner (q t) (jV (n := 2) q t) (X t) = 0 := by
  let V : ℝ → d6 := fun t => jV (n := 2) q t
  let A : ℝ → ℝ := fun t => N.metric.inner (q t) (V t)
    (afs N.metric q X 1 t)
  let B : ℝ → ℝ := fun t => N.metric.inner (q t) (V t) (X t)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hV (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ ∞ (af5 q (q t) V) t :=
    g7x hI hq ht (mem_extChartAt_source _)
  have hDV (t : ℝ) (ht : t ∈ I) : afs N.metric q V 1 t = 0 :=
    ow.kIb hI hq ht
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : Qu A 0 t := by
    have h := glU N.metric
      (hq.contMDiffAt (hI.mem_nhds (hsub ht))) (hV t (hsub ht))
      (djR N.metric hI hq hX (hsub ht) (mem_extChartAt_source _))
    change HasDerivAt A
      (N.metric.inner (q t) (afs N.metric q V 1 t)
        (afs N.metric q X 1 t) +
        N.metric.inner (q t) (V t)
          (afs N.metric q (afs N.metric q X 1) 1 t)) t at h
    rw [hDV t (hsub ht), hjac t ht, map_zero, zero_apply, zero_add, map_neg] at h
    have bgF := N.connection.ayW (q t) (X t) (V t) (V t) (V t)
    have kq : N.metric.inner (q t) (V t)
        (N.connection.curvature (q t) (X t) (V t) (V t)) = 0 := by
      rw [N.metric.symm]
      change N.connection.jW (q t) (X t) (V t) (V t) (V t) = 0
      linarith
    simpa only [V, kq, neg_zero] using h
  have a5e (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : A t = 0 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hA s hs).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp) (convex_Icc (0 : ℝ) b) hz ht
    have hA0 : A 0 = 0 := uN7
    simpa only [hA0, sub_zero, zero_mul, norm_le_zero_iff] using h
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : Qu B 0 t := by
    have h := glU N.metric
      (hq.contMDiffAt (hI.mem_nhds (hsub ht))) (hV t (hsub ht)) (hX t (hsub ht))
    change HasDerivAt B
      (N.metric.inner (q t) (afs N.metric q V 1 t) (X t) + A t) t at h
    simpa only [hDV t (hsub ht), map_zero, zero_apply, zero_add, a5e t ht] using h
  intro t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hB s hs).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) (convex_Icc (0 : ℝ) b) hz ht
  have hB0 : B 0 = 0 := horth
  simpa only [hB0, sub_zero, zero_mul, norm_le_zero_iff] using h
theorem uN8
    (N : ajz) {radius : ℝ} {normal : ℝ → d6}
    (hnormal : Qh ℝ ∞ normal)
    (hunit : ∀ s, N.metric.inner (r9 radius s)
      (normal s) (normal s) = 1) (a : ℝ) :
    N.metric.inner (r9 radius a) (normal a)
      (adf N.connection
        (r9 radius) normal a) = 0 := by
  have kN := bqB radius
  have aaL := iaK
    (x := a) kN.contDiffAt hnormal.contDiffAt
  have h := oY.bSs N.connection (x := a)
    ((contMDiff_iff_contDiff.mpr kN).mdifferentiableAt (by simp)) aaL aaL
  have heq : (fun s => N.metric.inner (r9 radius s)
      (normal s) (normal s)) = fun _ => (1 : ℝ) := funext hunit
  rw [heq] at h
  have hz := h.unique (hasDerivAt_const a (1 : ℝ))
  rw [N.metric.symm] at hz
  linarith
theorem uN9
    (N : ajz) {radius : ℝ}
    {u : ℝ × ℝ → d6} {S I : Set ℝ}
    (hS : IsOpen S) (hI : IsOpen I)
    (hu : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ u (S ×ˢ I))
    (ow : ∀ s ∈ S, N.metric.og (fun t => u (s, t)) I)
    (fq : ∀ s ∈ S, u (s, 0) = r9 radius s)
    {normal : ℝ → d6} (hnormal : Qh ℝ ∞ normal)
    (hunit : ∀ s, N.metric.inner (r9 radius s)
      (normal s) (normal s) = 1)
    (horth : ∀ s, N.metric.inner (r9 radius s) (normal s)
      (jV (n := 2) (r9 radius) s) = 0)
    (aev : ∀ s ∈ S, jV (n := 2) (fun t => u (s, t)) 0 = normal s)
    {a b : ℝ} (ha : a ∈ S) (hb : 0 < b) (hsub : Icc (0 : ℝ) b ⊆ I) :
    ∀ t ∈ Icc (0 : ℝ) b,
      N.metric.inner (u (a, t)) (jV (n := 2) (fun r => u (a, r)) t)
        (jV (n := 2) (fun s => u (s, t)) a) = 0 := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => u (a, t)) I := by
    intro t ht
    exact ((hu.contMDiffAt ((hS.prod hI).mem_nhds ⟨ha, ht⟩)).comp t
      (show ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r => (a, r)) t from
        contMDiffAt_iff_contDiffAt.mpr (by fun_prop))).contMDiffWithinAt
  apply uN6 N hb hI hq (ow a ha) hsub
  · intro t ht
    rw [lgD]
    exact lge hS hI hu.contDiffOn ha ht
  · intro t ht
    exact oHc N hS hI hu ow ha (hsub ht)
  · have heq : (fun s => u (s, 0)) =ᶠ[𝓝 a] r9 radius := by
      filter_upwards [hS.mem_nhds ha] with s hs
      exact fq s hs
    have hX0 : jV (n := 2) (fun s => u (s, 0)) a =
        jV (n := 2) (r9 radius) a := by
      rw [a4e, a4e]
      exact heq.deriv_eq
    erw [aev a ha, hX0, fq a ha]
    exact horth a
  · have hD := oHe N hS hI (hsub hz) hu
      fq hnormal aev ha
    rw [hD]
    erw [aev a ha, fq a ha]
    exact uN8 N hnormal hunit a
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
theorem oDc
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qm (univ : Set M))
    {Z : Type*} [Qb Z] [CompactSpace Z]
    (Gamma : Z → yW (M := M)) (ahj : Ql Gamma)
    {zeta : ℝ} (axi : 0 < zeta) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ z : Z,
      ∀ polygon : aO2 g D N,
        csF (Gamma z) polygon →
        ∃ A : agw g (qo (Gamma z)) polygon.map,
          eqT A ∧ eqU D A ∧
            0 ≤ A.area ∧ A.area < zeta := by
  obtain ⟨r, hr, H, hH, ad5, _hdiag, _hunique⟩ :=
    u9.gq1 g hcompact
  have aDX : ∀ p q : M, g.edist p q < ENNReal.ofReal r →
      H (0, p, q) = p ∧ H (1, p, q) = q ∧
      g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H (s, p, q)) t 1) =
            (g.edist p q).toReal) ∧
      g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q := by
    intro p q hpq
    obtain ⟨h0, h1, ow, hs, hlen, _⟩ := ad5 p q hpq
    exact ⟨h0, h1, ow, hs, hlen⟩
  obtain ⟨S, hS, oM⟩ := jun g Gamma ahj
  obtain ⟨B, hB, NH, hNH, dAn⟩ :=
    uCd g D hcompact hr H hH Gamma ahj
  have hdenom : 0 < B * volume.real pJ + 1 := by
    positivity
  obtain ⟨NA, hNA, aIG⟩ := jwM (S := S)
    (div_pos axi hdenom)
  refine ⟨max NH NA, hNH.trans_le (le_max_left _ _), ?_⟩
  intro N cfS z polygon bWD
  have oDh : NH ≤ N := (le_max_left _ _).trans cfS
  have h8O : NA ≤ N := (le_max_right _ _).trans cfS
  have hN : 0 < N := hNH.trans_le oDh
  obtain ⟨jup, c9y⟩ := dAn N oDh z polygon bWD
  have tO : ∀ x : ℝ,
      g.edist (qo (Gamma z) x) (polygon.map x) <
        ENNReal.ofReal r := by
    intro x
    exact (jup x).trans
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have hK1 : 0 ≤ 2 * S * agY N :=
    mul_nonneg (mul_nonneg (by norm_num) hS) (bve hN).le
  have hstrict : B * (2 * S * agY N) * volume.real pJ <
      zeta := by
    calc
      B * (2 * S * agY N) * volume.real pJ =
          (B * volume.real pJ) * (2 * S * agY N) := by ring
      _ ≤ (B * volume.real pJ + 1) * (2 * S * agY N) :=
        mul_le_mul_of_nonneg_right (by linarith) hK1
      _ < zeta := by
        simpa only [mul_comm] using (lt_div_iff₀ hdenom).mp (aIG N h8O)
  exact uBG g D hS hB H hH aDX hN
    (Gamma z) polygon bWD (oM z) tO c9y hstrict
theorem uB4
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qm (univ : Set M))
    (X : Set (yW (M := M))) (hX : Qm X)
    {zeta : ℝ} (axi : 0 < zeta) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ gamma : yW (M := M), gamma ∈ X →
        ∀ polygon : aO2 g D N,
          csF gamma polygon →
          ∃ A : agw g (qo gamma) polygon.map,
            eqT A ∧ eqU D A ∧
              0 ≤ A.area ∧ A.area < zeta := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  obtain ⟨N0, hN0, aYz⟩ := oDc
    g D hcompact (fun gamma : X => gamma.1) continuous_subtype_val axi
  exact ⟨N0, hN0, fun N hN gamma kN polygon bWD =>
    aYz N hN ⟨gamma, kN⟩ polygon bWD⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
  {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem oBB
    {e : M → W} (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qf 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {gamma : ℝ → M} (kN : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) gamma) (x : ℝ) :
    mfderiv 𝓘(ℝ, W) (𝓡 n) rho ((e ∘ gamma) x) (deriv (e ∘ gamma) x) =
      jV gamma x := by
  have hd := mfderiv_comp_apply (f := gamma) (g := e) x
    (he.mdifferentiable (by simp) _) (kN x) 1
  rw [mfderiv_eq_fderiv] at hd
  change deriv (e ∘ gamma) x =
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma x) (jV gamma x) at hd
  rw [hd]
  exact (u9.boq he hU heU jD hre).2.2 _ _
theorem jwb
    (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {time : ℝ} (htime : time ∈ Icc a b) :
    let O : Set (W × W × W) :=
      {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 z.2.1 ≠ 0}
    IsOpen O ∧ ∃ speed density : W × W × W → ℝ,
      ContinuousOn speed O ∧ ContinuousOn density O ∧
      ∀ gamma : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma →
        (∀ x, jV (n := n) gamma x ≠ 0) → ∀ x,
          let jet := ((e ∘ gamma) x, deriv (e ∘ gamma) x,
            deriv (deriv (e ∘ gamma)) x)
          jet ∈ O ∧ speed jet = oc F (fun y _ => gamma y) time x ∧
            density jet = ah2 F (fun y _ => gamma y) time x *
              oc F (fun y _ => gamma y) time x := by
  let O : Set (W × W × W) :=
    {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 z.2.1 ≠ 0}
  let Omega : Set (W × W) :=
    {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 z.2 ≠ 0}
  let alpha := fun z : W × W => u9.awC F rho time z.1 z.2
  let beta := fun z : W × W => u9.aHn F e rho time z.1 z.2
  let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
    (fderiv ℝ alpha z).comp (ContinuousLinearMap.inr ℝ W W)
  let eta := fun z : W × W => fderiv ℝ alpha z (z.2, 0) / 2
  let C : W × W → W →L[ℝ] W :=
    fun z => alpha z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
  let d : W × W → W := fun z => beta z + eta z • z.2
  obtain ⟨_hlam, _heta, hC, hd, oA⟩ :=
    u9.gq4 F he hU heU jD hre htime
  have hO : IsOpen O :=
    (u9.fcN F hU jD).preimage
      (continuous_fst.prodMk continuous_snd.fst)
  let push : W × W × W → W := fun z => C (z.1, z.2.1) z.2.2 + d (z.1, z.2.1)
  have hpush : ContinuousOn push O :=
    ((hC.comp (continuousOn_fst.prodMk continuousOn_snd.fst) (fun _ hz => hz)).clm_apply
      continuousOn_snd.snd).add
        (hd.comp (continuousOn_fst.prodMk continuousOn_snd.fst) (fun _ hz => hz))
  let square : W × W × W → ℝ := fun z => (F.metric time).inner (rho z.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 (push z))
    (mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 (push z))
  let laS : W × W × W → ℝ := fun z => (F.metric time).inner (rho z.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 z.2.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 z.2.1)
  have d7 := (u9.cG1 F hU jD
    (f := fun _ => 0) contMDiff_const).1.continuousOn
  have aek : ContinuousOn square O := d7.comp
    ((continuousOn_const.prodMk continuousOn_fst).prodMk hpush)
    (fun z hz => ⟨⟨htime, hz.1⟩, mem_univ _⟩)
  have oBC : ContinuousOn laS O := d7.comp
    ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd.fst)
    (fun z hz => ⟨⟨htime, hz.1⟩, mem_univ _⟩)
  let speed := fun z => Real.sqrt (laS z)
  let density := fun z => Real.sqrt (square z) * speed z
  refine ⟨hO, speed, density, oBC.sqrt,
    aek.sqrt.mul oBC.sqrt, ?_⟩
  intro gamma kN ajq
  let f := e ∘ gamma
  have hf : ContDiff ℝ 2 f :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp kN).contDiff
  have abx (x : ℝ) : mfderiv 𝓘(ℝ, W) (𝓡 n) rho (f x) (deriv f x) =
      jV gamma x :=
    oBB he hU heU jD hre
      (kN.mdifferentiable (by norm_num)) x
  have anG (x : ℝ) : (f x, deriv f x) ∈ Omega :=
    ⟨heU (mem_range_self _), by rw [abx]; exact ajq x⟩
  have nT (x : ℝ) : f x = e (rho (f x)) := by
    dsimp only [f, Function.comp_apply]
    rw [hre]
  have aqe := (u9.boq he hU heU jD hre).2.2
  have dAx : (fun y (_ : ℝ) => rho (f y)) = fun y _ => gamma y := by
    funext y t
    exact hre (gamma y)
  intro x
  have kq := (oA f hf anG nT x).2
  change mfderiv (𝓡 n) 𝓘(ℝ, W) e (rho (f x))
    (adK F (fun y (_ : ℝ) => rho (f y)) time x) =
      C (f x, deriv f x) (deriv (deriv f) x) + d (f x, deriv f x) at kq
  have wL : mfderiv 𝓘(ℝ, W) (𝓡 n) rho (f x)
      (C (f x, deriv f x) (deriv (deriv f) x) + d (f x, deriv f x)) =
      adK F (fun y (_ : ℝ) => gamma y) time x := by
    rw [← kq, dAx]
    change mfderiv 𝓘(ℝ, W) (𝓡 n) rho (e (gamma x))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (rho (e (gamma x)))
        (adK F (fun y (_ : ℝ) => gamma y) time x)) = _
    rw [hre]
    exact aqe (gamma x) (adK F (fun y (_ : ℝ) => gamma y) time x)
  have hs : speed (f x, deriv f x, deriv (deriv f) x) =
      oc F (fun y _ => gamma y) time x := by
    dsimp only [speed, laS]
    rw [abx]
    change Real.sqrt ((F.metric time).inner (rho (e (gamma x)))
      (jV gamma x) (jV gamma x)) = _
    rw [hre]
    rfl
  refine ⟨anG x, hs, ?_⟩
  dsimp only [density]
  rw [hs]
  congr 1
  congr 1
  dsimp only [square, push]
  rw [wL]
  change (F.metric time).inner (rho (e (gamma x)))
    (adK F (fun y (_ : ℝ) => gamma y) time x)
    (adK F (fun y (_ : ℝ) => gamma y) time x) = _
  rw [hre]
  rfl
theorem guZ
    (F : bY n M (Icc a b))
    {e : M → W} (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qf 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {time : ℝ} (htime : time ∈ Icc a b)
    {gamma : ℝ → M} (kN : Qj 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    Ql (oc F (fun y _ => gamma y) time) ∧
      Ql (fun x => ah2 F (fun y _ => gamma y) time x *
        oc F (fun y _ => gamma y) time x) := by
  obtain ⟨_hO, speed, density, oM, hdensity, adD⟩ :=
    jwb F he hU heU jD hre htime
  have hf : Qh ℝ 2 (e ∘ gamma) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp kN).contDiff
  have hf1 : Qh ℝ 1 (deriv (e ∘ gamma)) := hf.deriv' (n := 1)
  have nQ : Ql (fun x => ((e ∘ gamma) x, deriv (e ∘ gamma) x,
      deriv (deriv (e ∘ gamma)) x)) :=
    hf.continuous.prodMk (hf1.continuous.prodMk hf1.continuous_deriv_one)
  refine ⟨?_, ?_⟩
  · exact (oM.comp_continuous nQ (fun x => (adD gamma kN ajq x).1)).congr
      (fun x => (adD gamma kN ajq x).2.1)
  · exact (hdensity.comp_continuous nQ (fun x => (adD gamma kN ajq x).1)).congr
      (fun x => (adD gamma kN ajq x).2.2)
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexConjugate
namespace Complex
theorem t7j (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (hf : AnalyticAt ℂ (f : ℂ → ℂ) 0) (hd : deriv (f : ℂ → ℂ) 0 ≠ 0) :
    Tendsto (fderiv ℝ (b0G f)) (cocompact ℂ)
      (𝓝 ((conj (deriv (f : ℂ → ℂ) 0))⁻¹ • ContinuousLinearMap.id ℝ ℂ)) := by
  let c := deriv (f : ℂ → ℂ) 0
  let rho := fun z => conj (deriv (f : ℂ → ℂ) (aKd z)) /
    (conj (f (aKd z) / aKd z)) ^ 2
  have hc : conj c ≠ 0 := star_ne_zero.mpr hd
  have hdc : ContinuousAt (deriv (f : ℂ → ℂ)) 0 :=
    ((hf.contDiffAt (n := 2)).derivWithin (m := 0) (by norm_num)).continuousAt
  have hJ := k5K
  have hnum : Tendsto (fun z => conj (deriv (f : ℂ → ℂ) (aKd z)))
      (cocompact ℂ) (𝓝 (conj c)) := by
    exact continuous_conj.continuousAt.tendsto.comp
      (hdc.tendsto.comp (hJ.mono_right nhdsWithin_le_nhds))
  have hslope : Tendsto (fun z => f z / z) (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
    convert! hf.differentiableAt.hasDerivAt.tendsto_slope using 1
    funext z
    simp only [slope_def_field, hf0, sub_zero]
  have hden : Tendsto (fun z => conj (f (aKd z) /
      aKd z)) (cocompact ℂ) (𝓝 (conj c)) :=
    continuous_conj.continuousAt.tendsto.comp (hslope.comp hJ)
  have jD : Tendsto rho (cocompact ℂ) (𝓝 ((conj c)⁻¹)) := by
    have hh := hnum.div (hden.pow 2) (pow_ne_zero 2 hc)
    have heq : conj c / (conj c) ^ 2 = (conj c)⁻¹ := by field_simp
    simpa only [heq, Pi.div_apply] using! hh
  have iJ : ∀ᶠ z in cocompact ℂ,
      Qt ℂ (f : ℂ → ℂ) (aKd z) :=
    (hJ.mono_right nhdsWithin_le_nhds).eventually
      (analyticAt_iff_eventually_differentiableAt.mp hf)
  have hneq : ∀ᶠ z in cocompact ℂ, z ≠ 0 :=
    (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  have adD : ∀ᶠ z in cocompact ℂ,
      fderiv ℝ (b0G f) z = rho z • ContinuousLinearMap.id ℝ ℂ := by
    filter_upwards [iJ, hneq] with z hz hzne
    have hfn : f (aKd z) ≠ 0 := by
      intro hh
      exact hzne ((h6l z).mp (f.injective (hh.trans hf0.symm)))
    have hderiv := orA f hzne hz hfn
    rw [(hderiv.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext v
    change v * (conj (deriv (f : ℂ → ℂ) (aKd z)) /
        (z ^ 2 * conj (f (aKd z)) ^ 2)) = rho z * v
    have cOt : (conj (f (aKd z) / aKd z)) ^ 2 =
        z ^ 2 * conj (f (aKd z)) ^ 2 := by
      simp only [aKd, div_inv_eq_mul, map_mul, conj_conj, mul_pow]
      ring
    dsimp only [rho]
    rw [cOt]
    ring
  exact (jD.smul_const (ContinuousLinearMap.id ℝ ℂ)).congr'
    (adD.mono fun _ h => h.symm)
end Complex
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem t9C (ag7 : aVC.{u})
    (aoN : aLi.{u}) (compact : Qm (univ : Set M))
    (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta) (hab : a < b)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ n : ℕ, ∃ error : ℝ, 0 < error ∧
      ∀ circumference (h : 0 < circumference), circumference < 1 → ∀ z : abk,
        ∀ (time : ℕ → Icc a b) (good : Finset ℕ),
          (time 0 : ℝ) = a → (time n : ℝ) = b →
          (∀ i < n, (time i : ℝ) ≤ time (i + 1)) →
          (∀ i < n, i ∈ good →
            als (F.metric (time (i + 1)))
                ((C.solutions circumference h).projected (time (i + 1)) z) ≤
              cQh F (time i)
                (als (F.metric (time i))
                  ((C.solutions circumference h).projected (time i) z)) (time (i + 1)) + error) →
          (∑ i ∈ Finset.range n,
            if i ∈ good then 0 else (time (i + 1) : ℝ) - time i) ≤ delta →
          als (F.metric b)
              ((C.solutions circumference h).projected ⟨b, hab.le, le_rfl⟩ z) <
            aVD F (als (F.metric a)
              ((C.solutions circumference h).projected ⟨a, le_rfl, hab.le⟩ z)) b + eta := by
  obtain ⟨A, hA, L, hL, adD⟩ := tWn ag7 aoN compact V C hab
  obtain ⟨delta, hdelta, hscalar⟩ := t9J F compact hA.le hL.le jh
  refine ⟨delta, hdelta, ?_⟩
  intro n
  obtain ⟨error, yJ, acM⟩ := hscalar n
  refine ⟨error, yJ, ?_⟩
  intro circumference h hlt z time good hstart j6 aj4 adX o8
  let area : Icc a b → ℝ := fun t =>
    als (F.metric t) ((C.solutions circumference h).projected t z)
  let f : ℝ → ℝ := fun t => area (projIcc a b hab.le t)
  have hfun (t : Icc a b) : f t = area t := by dsimp [f]; rw [projIcc_val]
  obtain ⟨hbound, hlip⟩ := adD circumference h hlt z
  have aWT : ∀ t ∈ Icc a b, |f t| ≤ A := by
    intro t ht
    change |area (projIcc a b hab.le t)| ≤ A
    rw [projIcc_of_mem hab.le ht]
    exact (abs_of_nonneg (hbound ⟨t, ht⟩).1).trans_le (hbound ⟨t, ht⟩).2
  have h6A : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ L * |t - s| := by
    intro s hs t ht
    change |area (projIcc a b hab.le t) - area (projIcc a b hab.le s)| ≤ L * |t - s|
    rw [projIcc_of_mem hab.le ht, projIcc_of_mem hab.le hs]
    exact hlip ⟨s, hs⟩ ⟨t, ht⟩
  have akj := acM f (fun i => (time i : ℝ)) good aWT h6A hstart j6
    (fun i _ => (time i).property) aj4 (by
      intro i hi hg
      simpa only [hfun] using adX i hi hg) o8
  simpa only [f, area, projIcc_of_mem hab.le (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩),
    projIcc_of_mem hab.le (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)] using akj
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b))
noncomputable def bAd (p : M) (z : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  M04.aIf (F.metric z.1) (chartAt (Qa ℝ (Fin n)) p) z.2
noncomputable def fd9 (p : M) (z : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (-1 / 2 : ℝ) • fderiv ℝ (bAd F p) z (1, 0)
theorem gtQ (p : M) :
    Qp ℝ ∞ (bAd F p)
      (Ioo a b ×ˢ (chartAt (Qa ℝ (Fin n)) p).target) := by
  let E := Qa ℝ (Fin n)
  let e := chartAt E p
  let S := Ioo a b ×ˢ e.target
  have he : Qf (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hi : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hbase : Qf 𝓘(ℝ, ℝ × E) (𝓡 n) ∞
      (fun z : ℝ × E => e.symm z.2) S :=
    hi.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have u7 : Qf 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun z : ℝ × E => (z.1, e.symm z.2)) S :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hbase
  have d7 := F.smooth.comp u7
    (fun z hz => ⟨Ioo_subset_Icc_self hz.1, mem_univ (e.symm z.2)⟩)
  have aaL (v : E) : Qf 𝓘(ℝ, ℝ × E) (𝓡 n).tangent ∞
      (fun z : ℝ × E => (⟨e.symm z.2, M04.ayx e v (e.symm z.2)⟩ :
        Qi (𝓡 n) M)) S :=
    (M04.caj he hi v).comp hbase (fun _ hz => e.map_target hz.2)
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w z hz
  have hpair : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : ℝ × E => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (e.symm y.2)
        ((F.metric y.1).inner (e.symm y.2) (M04.ayx e v (e.symm y.2))
          (M04.ayx e w (e.symm y.2)))) S z :=
    (d7 z hz).clm_bundle_apply₂ (aaL v z hz) (aaL w z hz)
  have hscalar := (Bundle.contMDiffWithinAt_totalSpace.mp hpair).2.contDiffWithinAt
  apply hscalar.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin] with y hy
  change M04.aIf (F.metric y.1) e y.2 v w = _
  rw [M04.bvt he hi hy.2,
    M04.bvt he hi hy.2]
  rfl
theorem otb (p : M) :
    Qp ℝ ∞ (fd9 F p)
      (Ioo a b ×ˢ (chartAt (Qa ℝ (Fin n)) p).target) := by
  have hdiff : Qp ℝ ∞ (fderiv ℝ (bAd F p))
      (Ioo a b ×ˢ (chartAt (Qa ℝ (Fin n)) p).target) :=
    (gtQ F p).fderiv_of_isOpen
      (isOpen_Ioo.prod (chartAt (EuclideanSpace ℝ (Fin n)) p).open_target) (by simp)
  exact (contDiffOn_const (c := (-1 / 2 : ℝ))).smul
    (hdiff.clm_apply (contDiffOn_const (c := (1, (0 : Qa ℝ (Fin n))))))
theorem gtN (p : M) (t : ℝ) {q : M}
    (hq : q ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (V W : Qg (𝓡 n) q) :
    bAd F p (t, (chartAt (Qa ℝ (Fin n)) p) q)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) q V)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) q W) =
      (F.metric t).inner q V W := by
  change M04.aIf (F.metric t) (chartAt (EuclideanSpace ℝ (Fin n)) p)
    ((chartAt (Qa ℝ (Fin n)) p) q)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) q V)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) q W) = _
  rw [M04.gtG contMDiffOn_chart contMDiffOn_chart_symm hq]
  exact congrArg₂ (fun V W => (F.metric t).inner q V W)
    (Proofs.M09.bms p q V hq)
    (Proofs.M09.bms p q W hq)
theorem otg (p : M) {t : ℝ} (ht : t ∈ Ioo a b) {q : M}
    (hq : q ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (V W : Qg (𝓡 n) q) :
    fd9 F p (t, (chartAt (Qa ℝ (Fin n)) p) q)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) q V)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) q W) =
      (F.connection t).e4 q V W := by
  let e := chartAt (Qa ℝ (Fin n)) p
  let v := mfderiv (𝓡 n) (𝓡 n) e q V
  let w := mfderiv (𝓡 n) (𝓡 n) e q W
  have hz : (t, e q) ∈ Ioo a b ×ˢ e.target := ⟨ht, e.map_source hq⟩
  have d7 := ((gtQ F p).contDiffAt
    ((isOpen_Ioo.prod e.open_target).mem_nhds hz)).differentiableAt (by simp)
  have htime : Qu (fun r => bAd F p (r, e q))
      (fderiv ℝ (bAd F p) (t, e q) (1, 0)) t := by
    exact (d7.hasFDerivAt.comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (e q) t))).hasDerivAt
  have hpair := (htime.clm_apply (hasDerivAt_const t v)).clm_apply
    (hasDerivAt_const t w)
  have heq : (fun r => bAd F p (r, e q) v w) =
      fun r => (F.metric r).inner q V W := by
    funext r
    exact gtN F p r hq V W
  rw [heq] at hpair
  have an1 := (F.equation t (Ioo_subset_Icc_self ht) q V W).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have hvalue := hpair.unique an1
  change (-1 / 2 : ℝ) *
    (fderiv ℝ (bAd F p) (t, e q) (1, 0) v w) = _
  simp only [map_zero, add_zero] at hvalue
  rw [hvalue]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bSv
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M]
theorem tUp (g : RiemannianMetric 3 M)
    {f : aW → M} (hf : Qf (𝓡 2) (𝓡 3) 1 f n7) :
    IntegrableOn (agl g f) n7 volume := by
  let : Bundle.RiemannianBundle (Qg (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy lQ (Qg (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let A := fun z i => mfderivWithin (𝓡 2) (𝓡 3) f n7 z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hc (i : Fin 2) : Qe (fun z => g.inner (f z) (A z i) (A z i))
      n7 :=
    (fdI hf _).inner_bundle
      (fdI hf _)
  have hE : Qe (fun z => (1 / 2 : ℝ) * ∑ i : Fin 2,
      g.inner (f z) (A z i) (A z i)) n7 := by
    apply ((continuousOn_const (c := (1 / 2 : ℝ))).mul ((hc 0).add (hc 1))).congr
    intro z _
    simp only [Fin.sum_univ_two]
    rfl
  apply (hE.integrableOn_compact (isCompact_closedBall (0 : aW) 1)).congr
  filter_upwards [ep8] with z hz
  have hn : n7 ∈ 𝓝 z :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  simp only [agl, Matrix.trace, Matrix.diag_apply, xZ, A,
    mfderivWithin_of_mem_nhds hn]
def tUq {g : RiemannianMetric 3 M} {D : aO g}
    {gamma : yW (M := M)} (S : aAy g D gamma)
    (g' : RiemannianMetric 3 M) (gamma' : yW (M := M))
    (dQ : M → M) (aaV : Qj (𝓡 3) (𝓡 3) 1 dQ)
    (fq : ∀ x : ℝ, dQ (qo gamma x) = qo gamma' x) :
    aok g' gamma' := by
  let beta : q9 ≃ₜ q9 := {
    toFun := S.disk.reparameterization.map
    invFun := S.disk.reparameterization.inverse
    left_inv := S.disk.reparameterization.tA
    right_inv := S.disk.reparameterization.z7
    continuous_toFun := S.disk.reparameterization.continuous_map
    continuous_invFun := S.disk.reparameterization.bp3 }
  refine omH g' gamma' (dQ ∘ S.disk.map)
    (aaV.comp_contMDiffOn S.cQf) beta ?_
  intro z
  change dQ (S.disk.map z) = gamma' (beta z)
  rw [S.disk.aBy]
  change dQ (gamma (beta z)) = gamma' (beta z)
  obtain ⟨x, hx⟩ := dzI.2 (beta z)
  have h0 : gamma (beta z) = qo gamma x := by
    rw [← hx]
    exact (gamma.boundary (al7 x)).symm
  have h1 : gamma' (beta z) = qo gamma' x := by
    rw [← hx]
    exact (gamma'.boundary (al7 x)).symm
  rw [h0, h1]
  exact fq x
theorem tT4 {g : RiemannianMetric 3 M} {D : aO g}
    {gamma : yW (M := M)} (S : aAy g D gamma)
    (g' : RiemannianMetric 3 M) (gamma' : yW (M := M))
    (dQ : M → M) (aaV : Qj (𝓡 3) (𝓡 3) 1 dQ)
    (fq : ∀ x : ℝ, dQ (qo gamma x) = qo gamma' x) :
    als g' gamma' ≤ ∫ z in n7,
      agl g' (dQ ∘ S.disk.map) z := by
  let Q := tUq S g' gamma' dQ aaV fq
  have hbelow : BddBelow (range (fun Q' : aok g' gamma' => Q'.area)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨Q', rfl⟩
    exact Q'.bKV
  have hle : als g' gamma' ≤ Q.area := csInf_le hbelow (mem_range_self Q)
  exact hle.trans (tRm g' (dQ ∘ S.disk.map)
    Q.a2y (tUp g'
      (aaV.comp_contMDiffOn S.cQf)))
theorem tT3 {g : RiemannianMetric 3 M} {D : aO g}
    {gamma : yW (M := M)} (S : aAy g D gamma) :
    (∫ z in n7, agl g S.disk.map z) = als g gamma := by
  have he : S.disk.area = ∫ z in n7, agl g S.disk.map z := by
    apply tRn
    filter_upwards [ep8] with z hz
    exact S.dmb z hz
  exact he.symm.trans S.k20
end PoincareMT.bSv
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bSv
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M]
def dzK {g : RiemannianMetric 3 M} (D : aO g)
    (gamma : yW (M := M)) (x : ℝ) :
    Qg (𝓡 3) (qo gamma x) :=
  (g.cV (qo gamma x)
    (jV (n := 3) (qo gamma) x))⁻¹ •
    adf D (qo gamma)
      (fun y => (g.cV (qo gamma y)
        (jV (n := 3) (qo gamma) y))⁻¹ •
        jV (n := 3) (qo gamma) y) x
private theorem tUg {g : RiemannianMetric 3 M}
    (D : aO g) (gamma : yW (M := M)) :
    Function.Periodic (fun x => (dzK D gamma x : lQ)) acA := by
  let c := qo gamma
  have hp : Function.Periodic c acA := Proofs.lT.bEE gamma
  have hv : Function.Periodic (fun x => (jV (n := 3) c x : lQ))
      acA := by
    intro x
    have hh := fJa (gamma := c) (phi := fun y => y + acA) (x := x)
      ((Proofs.lT.bn9 gamma (x + acA)).mdifferentiableAt
        one_ne_zero) ((hasDerivAt_id x).add_const acA)
    have he : c ∘ (fun y => y + acA) = c := funext hp
    have hh0 : (jV (n := 3) c (x + acA) : lQ) =
        (jV (n := 3) (c ∘ (fun y => y + acA)) x : lQ) := by
      simpa only [one_smul] using hh.symm
    exact hh0.trans (congrArg (fun f : ℝ → M => (jV (n := 3) f x : lQ)) he)
  let speed := fun x => g.cV (c x) (jV (n := 3) c x)
  have hs : Function.Periodic speed acA := Proofs.lT.gl2 g gamma
  let Y := fun x => (speed x)⁻¹ • jV (n := 3) c x
  have hY : Function.Periodic (fun x => (Y x : lQ)) acA := by
    intro x
    dsimp only [Y]
    simp +instances only [hs x, hv x]
  intro x
  let e := trivializationAt lQ (Qg (𝓡 3) : M → Type _) (c x)
  let v := fun y => (e ⟨c y, Y y⟩).2
  have hvp : Function.Periodic v acA := by
    intro y
    dsimp only [v]
    simp +instances only [hY y]
    exact congrArg (fun p => (e ⟨p, (Y y : Qg (𝓡 3) p)⟩).2) (hp y)
  have hd : deriv v (x + acA) = deriv v x := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → lQ => deriv f x) (funext hvp)
  change (speed (x + acA))⁻¹ •
    adf D c Y (x + acA) =
      (speed x)⁻¹ • adf D c Y x
  rw [hs x]
  congr 1
  let B (p : M) (y w : lQ) (s : ℝ) : lQ :=
    let ep := trivializationAt lQ (Qg (𝓡 3) : M → Type _) p
    ep.symmL ℝ p (deriv (fun z => (ep ⟨c z, Y z⟩).2) s) +
      D.connection (FiberBundle.extend lQ (x := p) (y : Qg (𝓡 3) p)) p
        (w : Qg (𝓡 3) p)
  change B (c (x + acA)) (Y (x + acA)) (jV c (x + acA))
      (x + acA) = B (c x) (Y x) (jV c x) x
  exact (congrArg (fun p => B p (Y (x + acA))
    (jV c (x + acA)) (x + acA)) (hp x)).trans
    ((congrArg₂ (fun y w : lQ => B (c x) y w (x + acA))
      (hY x) (hv x)).trans
      (congrArg (fun w => (e.symmL ℝ (c x) w +
        D.connection (FiberBundle.extend lQ (Y x)) (c x) (jV c x) :
          lQ)) hd))
theorem tUh {g : RiemannianMetric 3 M} (D : aO g)
    (gamma : yW (M := M)) (hinj : Function.Injective (gamma : q9 → M)) :
    ∃ H : (p : M) → Qg (𝓡 3) p,
      ∀ x : ℝ, H (qo gamma x) = dzK D gamma x := by
  classical
  have aap (x y : ℝ) (he : qo gamma x = qo gamma y) :
      dzK D gamma x = dzK D gamma y := by
    have hangle : al7 x = al7 y := by
      apply hinj
      rw [← gamma.boundary (al7 x), ← gamma.boundary (al7 y)]
      exact he
    unfold al7 at hangle
    rw [← ep7 x, ← ep7 y] at hangle
    have hexp : Circle.exp x = Circle.exp y :=
      congrArg AddCircle.homeomorphCircle' (cQg.injective hangle)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    have hk' : x = y + (k : ℝ) * acA := by simpa only [acA] using hk
    rw [hk']
    exact (tUg D gamma).int_mul k y
  let H : (p : M) → Qg (𝓡 3) p := fun p =>
    if hp : ∃ x : ℝ, qo gamma x = p then
      dzK D gamma (Classical.choose hp) else 0
  refine ⟨H, ?_⟩
  intro x
  have hp : ∃ y : ℝ, qo gamma y = qo gamma x := ⟨x, rfl⟩
  dsimp only [H]
  rw [dif_pos hp]
  exact aap _ x (Classical.choose_spec hp)
end PoincareMT.bSv
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.ak2
open amO
def fdG {n : ℕ}
    (G : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (q : Fin n → ℂ) : ℝ :=
  (G (aM2 q) (aM2 q) +
    G (a7H q) (a7H q)) / 2
theorem tR7 {n : ℕ}
    (G : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hG : ∀ v, v ≠ 0 → 0 < G v v) {q : Fin n → ℂ} (hq : q ≠ 0) :
    0 < fdG G q := by
  have hnon (v : Qa ℝ (Fin n)) : 0 ≤ G v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hG v hv).le
  apply div_pos _ (by norm_num : (0 : ℝ) < 2)
  by_cases ha : aM2 q = 0
  · have hb : a7H q ≠ 0 := by
      intro hb
      apply hq
      rw [← ol1 q, ha, hb, map_zero, smul_zero, sub_zero]
    exact add_pos_of_nonneg_of_pos (hnon _) (hG _ hb)
  · exact add_pos_of_pos_of_nonneg (hG _ ha) (hnon _)
theorem tR8 {n : ℕ}
    (G : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (s : ℂ) (q : Fin n → ℂ) :
    fdG G (s • q) = ‖s‖ ^ 2 * fdG G q := by
  obtain ⟨ha, hb⟩ := fdH s q
  simp only [fdG, ha, hb, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply]
  ring
end PoincareMT.ak2
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tRr (S : aAy g connection gamma)
    {x : aW} (hx : x ∈ ball (0 : aW) 1) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let z0 := e.symm x
    ∃ (m : ℕ) (rho : ℂ → ℝ), ContDiffAt ℝ 1 rho z0 ∧ 0 < rho z0 ∧
      ∀ᶠ z in 𝓝 z0,
        S.aAf (e z) = ‖z - z0‖ ^ (2 * m) * rho z := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let z0 := e.symm x
  let chart := chartAt lQ (S.disk.map x)
  let G := chart ∘ S.disk.map
  let H := G ∘ e
  obtain ⟨gE, DE, V, hV, hxV, gsL, hsource, hG, d7, _heq⟩ :=
    S.jrP hx
  obtain ⟨m, Q, hQ, hQ0, hfac⟩ := S.olf hx
  have he0 : e z0 = x := e.apply_symm_apply x
  have hH : ContDiffAt ℝ ∞ H z0 := by
    have hGG : ContDiffAt ℝ ∞ G x := hG.contDiffAt (hV.mem_nhds hxV)
    exact (he0.symm ▸ hGG).comp z0 e.contDiff.contDiffAt
  let rho := fun z => fdG (gE.jd (H z)) (Q z)
  have hGc : ContDiffAt ℝ 1 (fun z => gE.jd (H z)) z0 :=
    ((gE.afL (H z0)).of_le (by simp)).comp z0
      (hH.of_le (by simp))
  have hRa := aM2.contDiff.contDiffAt.comp z0 hQ
  have hRb := a7H.contDiff.contDiffAt.comp z0 hQ
  have jD : ContDiffAt ℝ 1 rho z0 :=
    (((hGc.clm_apply hRa).clm_apply hRa).add
      ((hGc.clm_apply hRb).clm_apply hRb)).div_const 2
  refine ⟨m, rho, jD, tR7 _ (gE.pos (H z0)) hQ0, ?_⟩
  have hpre : ∀ᶠ z in 𝓝 z0, e z ∈ V := by
    have he : Tendsto e (𝓝 z0) (𝓝 x) := by
      have hh : Tendsto e (𝓝 z0) (𝓝 (e z0)) := e.continuous.continuousAt
      simpa only [ContinuousAt, he0] using hh
    exact he (hV.mem_nhds hxV)
  let K := ball (0 : ℂ) 1
  have hmap : MapsTo (orthonormalBasisOneI.repr ∘ (fun z : ℂ => z)) K n7 := by
    intro z hz
    rw [n7, mem_closedBall_zero_iff]
    change ‖orthonormalBasisOneI.repr z‖ ≤ 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact (mem_ball_zero_iff.mp hz).le
  filter_upwards [hpre, hfac] with z hzV jsb
  change amD H z = (z - z0) ^ m • Q z at jsb
  have hzK : z ∈ K := by
    have hz := gsL hzV
    rw [mem_ball_zero_iff] at hz ⊢
    change ‖orthonormalBasisOneI.repr z‖ < 1 at hz
    rwa [orthonormalBasisOneI.repr.norm_map] at hz
  have hnorm (v : ℂ) :
      gE.jd (H z) (fderiv ℝ H z v) (fderiv ℝ H z v) =
        S.aAf (e z) * ‖v‖ ^ 2 := by
    have hh := h4j g gE (S.disk.map x)
      S.cQf S.dmb (isOpen_ball.uniqueDiffOn z hzK) hzK
      (hasDerivAt_id z) hmap (hsource hzV) (d7 (e z) hzV) v
    dsimp only at hh
    rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hzK)] at hh
    simpa +instances only [Function.comp_id, id_eq, norm_one, one_pow, mul_one,
      H, G, chart, e, aAf, bLv, bLu, bow] using! hh
  have he : fdG (gE.jd (H z))
      (amD H z) = S.aAf (e z) := by
    rw [fdG, (b97 H z).1,
      (b97 H z).2, hnorm 1, hnorm I]
    simp only [norm_one, norm_I, one_pow, mul_one]
    ring
  calc
    S.aAf (e z) = fdG (gE.jd (H z))
        (amD H z) := he.symm
    _ = ‖(z - z0) ^ m‖ ^ 2 * rho z := by
      rw [jsb, tR8]
    _ = ‖z - z0‖ ^ (2 * m) * rho z := by rw [norm_pow, ← pow_mul, Nat.mul_comm m 2]
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff Manifold Bundle BigOperators
namespace PoincareMT.atB
open amO
variable {M : Type*} [Qb M] [T2Space M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
set_option maxHeartbeats 1600000 in
theorem tQZ (D : aO g)
    {f : aW → M}
    (hf : Qf (𝓡 2) (𝓡 3) ∞ f (ball (0 : aW) 1))
    (hb : Qf (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (ai3 : ∀ z ∈ ball (0 : aW) 1, b91 D f z = 0)
    {gamma : q9 → M} (kN : Ql gamma)
    (hinj : Function.Injective gamma)
    (hsmooth : Qj (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    (beta : q9 → q9) (htrace : ∀ z : q9, f z = gamma (beta z))
    {x : aW} (hx : ‖x‖ = 1) :
    (∀ᶠ y in 𝓝[n7] x, mfderivWithin (𝓡 2) (𝓡 3) f n7 y = 0) ∨
      ∀ᶠ y in 𝓝[n7] x,
        mfderivWithin (𝓡 2) (𝓡 3) f n7 y = 0 → y = x := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let q := chartAt lQ (f x)
  let G := q ∘ f
  let P := e ∘ awh p
  let H := G ∘ P
  have hp : ‖p‖ = 1 := by
    change ‖orthonormalBasisOneI.repr.symm x‖ = 1
    rw [orthonormalBasisOneI.repr.symm.norm_map, hx]
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  have hxK : x ∈ n7 := by
    rw [n7, mem_closedBall_zero_iff, hx]
  obtain ⟨gE, DE, O, hO, xQ, hsource, hG, hGi, d7, heq⟩ :=
    k2h D hf hb ai3 hxK
  let xC : q9 := ⟨x, hx⟩
  obtain ⟨s, hs⟩ := dzI.2 (beta xC)
  have c9u : gamma (al7 s) = f x := by
    rw [hs, ← htrace xC]
  have k2u : gamma (al7 s) ∈ q.source := by
    rw [c9u]
    exact mem_chart_source lQ (f x)
  obtain ⟨j, U, J, sigma, V, hI, hc, hU, hcs, hsig, hV, yQ, z4,
      ae0w, k2v⟩ := olx kN hinj hsmooth l7 (f x) k2u
  have hcenter : G (e p) ∈ U := by
    change q (f (e (e.symm x))) ∈ U
    rw [e.apply_symm_apply]
    simpa only [Function.comp_apply, c9u] using hcs
  obtain ⟨r, hr, a98, b0D, hHU, hH, hHi, aYL⟩ :=
    olt DE hO hp
      (by change e p ∈ O; simpa only [p, e.apply_symm_apply] using xQ)
      hG hGi heq hU hcenter
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have hPK : MapsTo P K n7 := fun _ hz => (a98 hz).1
  have fIW : UniqueDiffOn ℝ K := (bsY hr).2.2.1
  have ep5 (z : ℂ) (hz : z ∈ K) : f (P z) ∈ q.source := hsource (a98 hz)
  have b94 (z : ℂ) (hz : z ∈ K) (v : ℂ) :
      gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
        bLu g f (P z) * ‖Complex.I * awh p z‖ ^ 2 * ‖v‖ ^ 2 :=
    h4j g gE (f x) hb abP (fIW z hz) hz
      (d5X p z) hPK (ep5 z hz)
      ((d7 (P z) (a98 hz)).self_of_nhds) v
  have k2w (z : ℂ) (hz : z ∈ K) :
      let T := fderivWithin ℝ H K z
      gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T Complex.I) (T Complex.I) ∧
        gE.inner (H z) (T 1) (T Complex.I) = 0 := by
    let T := fderivWithin ℝ H K z
    have h1 := b94 z hz 1
    have hI' := b94 z hz Complex.I
    have hsum := b94 z hz (1 + Complex.I)
    have k2x : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    simp only [norm_one, norm_I, one_pow, mul_one] at h1 hI'
    rw [k2x, map_add] at hsum
    change gE.inner (H z) (T 1 + T Complex.I) (T 1 + T Complex.I) = _ at hsum
    simp only [map_add, add_apply] at hsum
    rw [gE.symm (H z) (T Complex.I) (T 1)] at hsum
    exact ⟨h1.trans hI'.symm, by linarith⟩
  have aPM (t : ℝ) (ht : ‖(t : ℂ)‖ ≤ r) :
      H (t : ℂ) ∈ (q ∘ gamma ∘ al7) '' J := by
    have htK : (t : ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr ht, by simp⟩
    apply k2v _ (hHU htK)
    change q.symm (q (f (P (t : ℂ)))) ∈ range gamma
    rw [q.left_inv (ep5 (t : ℂ) htK)]
    have hPt : ‖P (t : ℂ)‖ = 1 := by
      change ‖orthonormalBasisOneI.repr (awh p (t : ℂ))‖ = 1
      rw [orthonormalBasisOneI.repr.norm_map, fIU hp]
      simp
    exact ⟨beta ⟨P (t : ℂ), hPt⟩, (htrace ⟨P (t : ℂ), hPt⟩).symm⟩
  have c9v := tQW DE hr j hI hU hc hsig hV hH hHi hHU
    (fun y hy => (z4 y hy).1) yQ (fun y hy => (z4 y hy).2.1)
    (fun y hy => (z4 y hy).2.2) aPM k2w aYL
  have dzJ (z : ℂ) (hz : z ∈ K) : fderivWithin ℝ H K z = 0 ↔
      mfderivWithin (𝓡 2) (𝓡 3) f n7 (P z) = 0 :=
    ole (f x) hb (fIW z hz) hz
      (d5X p z)
      (mul_ne_zero Complex.I_ne_zero (mul_ne_zero hp0 (Complex.exp_ne_zero _))) hPK (ep5 z hz)
  let back := clk p ∘ e.symm
  have tQ0 : Tendsto e.symm (𝓝[n7] x) (𝓝[closedBall (0 : ℂ) 1] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(e.symm.continuous.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [mem_closedBall_zero_iff]
    change ‖orthonormalBasisOneI.repr.symm y‖ ≤ 1
    rw [orthonormalBasisOneI.repr.symm.norm_map]
    exact mem_closedBall_zero_iff.mp hy
  have wL : Tendsto back (𝓝[n7] x) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) :=
    (oly hp).comp tQ0
  have fIV : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, z ∈ K := by
    have hball : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball (0 : ℂ) r :=
      isOpen_ball.mem_nhds (mem_ball_self hr)
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hi
    exact ⟨ball_subset_closedBall hz, hi⟩
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have olz : ∀ᶠ y in 𝓝[n7] x, P (back y) = y := by
    filter_upwards [(continuous_id.continuousAt.eventually_ne hx0).filter_mono
      nhdsWithin_le_nhds] with y hy
    have hy0 : e.symm y ≠ 0 := by
      intro h
      apply hy
      change y = 0
      have hh := congrArg e h
      simpa only [e.apply_symm_apply, map_zero] using hh
    change e (awh p (clk p (e.symm y))) = y
    rw [k2y hp0 hy0, e.apply_symm_apply]
  have hP0 : P 0 = x := by simp [P, awh, p]
  rcases c9v with hlocal | c9w
  · left
    filter_upwards [wL.eventually hlocal, wL.eventually fIV, olz] with y hy hyK he
    exact Eq.mp (congrArg
      (fun w : aW => mfderivWithin (𝓡 2) (𝓡 3) f n7 w = 0) he)
      ((dzJ (back y) hyK).mp hy)
  · right
    filter_upwards [wL.eventually c9w, wL.eventually fIV, olz]
      with y hy hyK he hyzero
    have hDz : mfderivWithin (𝓡 2) (𝓡 3) f n7 (P (back y)) = 0 :=
      Eq.mpr (congrArg
        (fun w : aW => mfderivWithin (𝓡 2) (𝓡 3) f n7 w = 0) he) hyzero
    have hby := hy ((dzJ (back y) hyK).mpr hDz)
    rw [hby, hP0] at he
    exact he.symm
end PoincareMT.atB
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.atB
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem tQV
    {f : aW → M}
    (hb : Qf (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ Metric.ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {gamma : q9 → M} (beta : C(q9, q9))
    (aam : czF beta)
    (htrace : ∀ z : q9, f z = gamma (beta z))
    (hfinite : {z : aW | z ∈ n7 ∧
      mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0}.Finite) :
    Function.Injective beta := by
  classical
  by_contra hnot
  obtain ⟨p, a, b, hab, _hI, hsi, hconst⟩ := tQP beta aam hnot
  let c := fun t : ℝ => (aKb p t : aW)
  have hcK (t : ℝ) : c t ∈ n7 := by
    exact mem_closedBall_zero_iff.mpr (le_of_eq (aKb p t).property)
  have bfn (t : ℝ) (ht : t ∈ Ioo a b) :
      mfderivWithin (𝓡 2) (𝓡 3) f n7 (c t) = 0 := by
    obtain ⟨v, hv, hd⟩ := tQO p t
    have heq : f ∘ c =ᶠ[𝓝 t] fun _ => gamma (beta (aKb p a)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (htrace (aKb p s)).trans (congrArg gamma (hconst s ⟨hs.1.le, hs.2.le⟩))
    have hzero : mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) (f ∘ c) t = 0 := by
      rw [heq.mfderiv_eq, mfderiv_const]
    have hdc : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 2) c t :=
      hd.differentiableAt.mdifferentiableAt
    have hchain := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓡 3) t
      ((hb _ (hcK t)).mdifferentiableWithinAt (by decide))
      hdc.mdifferentiableWithinAt (show univ ⊆ c ⁻¹' n7 from fun s _ => hcK s)
      (uniqueMDiffWithinAt_univ (𝓘(ℝ, ℝ)))
    simp only [mfderivWithin_univ] at hchain
    have aev : mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) c t 1 = v := by
      simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hd.deriv
    have hap := congrArg (fun L : ℝ →L[ℝ] Qg (𝓡 3) (f (c t)) => L 1) hchain
    rw [hzero] at hap
    change 0 = mfderivWithin (𝓡 2) (𝓡 3) f n7 (c t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) c t 1) at hap
    rw [aev] at hap
    exact tQE g f hb abP (hcK t) hv hap.symm
  have hsub : c '' Ioo a b ⊆ {z : aW | z ∈ n7 ∧
      mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0} := by
    rintro z ⟨t, ht, rfl⟩
    exact ⟨hcK t, bfn t ht⟩
  have hi : InjOn c (Ioo a b) := by
    intro s hs t ht he
    exact hsi ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (Subtype.ext he)
  exact (Set.Ioo_infinite hab) ((hfinite.subset hsub).of_finite_image hi)
end PoincareMT.atB
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Complex
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.atB
open amO
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem tQF (p : M) {f : aW → M} {z : ℂ}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 3) f (orthonormalBasisOneI.repr z))
    (hsource : f (orthonormalBasisOneI.repr z) ∈ (chartAt lQ p).source) :
    amD ((chartAt lQ p) ∘ f ∘ orthonormalBasisOneI.repr) z = 0 ↔
      mfderiv (𝓡 2) (𝓡 3) f (orthonormalBasisOneI.repr z) = 0 := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let q := chartAt lQ p
  let G := q ∘ f
  let H := G ∘ e
  have hq := (mdifferentiable_chart (I := 𝓡 3) p).mdifferentiableAt hsource
  have hG : Qt ℝ G (e z) := (hq.comp (e z) hf).differentiableAt
  have hd := hG.hasFDerivAt.comp z e.hasFDerivAt
  change amD H z = 0 ↔ mfderiv (𝓡 2) (𝓡 3) f (e z) = 0
  rw [g9e]
  constructor
  · intro hH
    have jU (v : aW) : fderiv ℝ G (e z) v = 0 := by
      have hv := congrArg (fun L : ℂ →L[ℝ] lQ => L (e.symm v)) hd.fderiv
      change fderiv ℝ H z (e.symm v) = fderiv ℝ G (e z) (e (e.symm v)) at hv
      simpa only [hH, zero_apply, e.apply_symm_apply] using hv.symm
    apply ContinuousLinearMap.ext
    intro v
    have hv := h4k p hf hsource v
    change Proofs.M09.aaf p (fderiv ℝ G (e z) v) (f (e z)) = _ at hv
    rw [jU v] at hv
    simpa +instances only [Proofs.M09.aaf, VectorField.mpullback, map_zero,
      zero_apply, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hv.symm
  · intro hzero
    have hc := mfderiv_comp (e z) hq hf
    rw [mfderiv_eq_fderiv, hzero, ContinuousLinearMap.comp_zero] at hc
    change fderiv ℝ G (e z) = 0 at hc
    rw [hd.fderiv, hc, ContinuousLinearMap.zero_comp]
theorem olj (D : aO g)
    {f : aW → M}
    (hf : Qf (𝓡 2) (𝓡 3) ∞ f (Metric.ball (0 : aW) 1))
    (hb : Qf (𝓡 2) (𝓡 3) 1 f n7)
    (ai3 : ∀ z ∈ Metric.ball (0 : aW) 1, b91 D f z = 0)
    {x : aW} (hx : x ∈ Metric.ball (0 : aW) 1) :
    (∀ᶠ y in 𝓝 x, mfderiv (𝓡 2) (𝓡 3) f y = 0) ∨
      ∀ᶠ y in 𝓝 x, mfderiv (𝓡 2) (𝓡 3) f y = 0 → y = x := by
  by_cases hzero : ∀ᶠ y in 𝓝 x, mfderiv (𝓡 2) (𝓡 3) f y = 0
  · exact Or.inl hzero
  right
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let q := chartAt lQ (f x)
  let G := q ∘ f
  let H := G ∘ e
  let z0 := e.symm x
  obtain ⟨gE, DE, O, hO, xQ, hsource, _, hG, _, heq⟩ :=
    k2h D hf hb ai3 (Metric.ball_subset_closedBall hx)
  let W := Metric.ball (0 : aW) 1 ∩ O
  have hW : IsOpen W := Metric.isOpen_ball.inter hO
  let V := e ⁻¹' W
  have hV : IsOpen V := hW.preimage e.continuous
  have hz0 : z0 ∈ V := by
    change e (e.symm x) ∈ W
    simpa only [e.apply_symm_apply] using (show x ∈ W from ⟨hx, xQ⟩)
  have hH : Qp ℝ ∞ H V := hG.comp e.contDiff.contDiffOn (fun _ hz => hz)
  have a7E (z : ℂ) (hz : z ∈ V) :
      ahO (amD H) z = bfp DE H z (amD H z) :=
    jrQ DE (hG.contDiffAt (hW.mem_nhds hz)) (heq (e z) hz)
  have hiff (z : ℂ) (hz : z ∈ V) : amD H z = 0 ↔
      mfderiv (𝓡 2) (𝓡 3) f (e z) = 0 :=
    tQF (f x)
      ((hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hz.1)).mdifferentiableAt (by simp))
      (hsource ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩)
  have wL : Tendsto e.symm (𝓝 x) (𝓝 z0) := e.symm.continuous.tendsto x
  have hnot : ¬∀ᶠ z in 𝓝 z0, amD H z = 0 := by
    intro hn
    apply hzero
    filter_upwards [wL.eventually hn, wL.eventually (hV.mem_nhds hz0)] with y hy hyV
    exact Eq.mp (congrArg (fun w : aW => mfderiv (𝓡 2) (𝓡 3) f w = 0)
      (e.apply_symm_apply y)) ((hiff (e.symm y) hyV).mp hy)
  obtain ⟨m, K, hK, hK0, xg⟩ := olg hV hz0
    (k2f DE hV hH) (h4m hV hH) a7E hnot
  have iJ : ∀ᶠ z in 𝓝 z0, amD H z = 0 → z = z0 := by
    filter_upwards [xg, hK.continuousAt.eventually_ne hK0] with z hzf hzK hz
    by_contra hne
    have hp : (z - z0) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hne)
    exact (smul_ne_zero hp hzK) (hzf.symm.trans hz)
  filter_upwards [wL.eventually iJ, wL.eventually (hV.mem_nhds hz0)]
    with y hy hyV hyzero
  have hz : amD H (e.symm y) = 0 := (hiff _ hyV).mpr
    (Eq.mpr (congrArg (fun w : aW => mfderiv (𝓡 2) (𝓡 3) f w = 0)
      (e.apply_symm_apply y)) hyzero)
  exact e.symm.injective (hy hz)
end PoincareMT.atB
end
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.avb
open atB
private theorem t4l (p : q9) : bOT p p = Real.pi := by
  have hp : Complex.orthonormalBasisOneI.repr.symm (p : aW) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [LinearIsometryEquiv.norm_map, p.property]
    norm_num
  simp only [bOT, neg_div, div_self hp, Complex.arg_neg_one]
def gto (p : q9) : Qz q9 ℝ where
  toPartialEquiv := {
    toFun := bOT p
    invFun := aKb p
    source := {p}ᶜ
    target := Ioo (-Real.pi) Real.pi
    map_source' := fun _ hz => k2q hz
    map_target' := fun t ht => by
      change aKb p t ≠ p
      intro hh
      have h := ep4 p ht
      rw [hh, t4l] at h
      exact (ne_of_lt ht.2) h.symm
    left_inv' := fun z _ => fdB p z
    right_inv' := fun _ ht => ep4 p ht }
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_Ioo
  continuousOn_toFun := fun z hz =>
    ((js8 hz).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  continuousOn_invFun := (h4t p).continuousOn
private theorem t4m (p : q9) {r : ℝ}
    (hrπ : r < Real.pi)
    {z : q9} (hz : z ∈ frontier (aKb p '' Icc (-r) r)) :
    bOT p z = -r ∨ bOT p z = r := by
  let E := gto p
  let A := aKb p '' Icc (-r) r
  have hA : IsClosed A := (isCompact_Icc.image (h4t p)).isClosed
  obtain ⟨t, ht, rfl⟩ := hA.closure_eq ▸ frontier_subset_closure hz
  have htπ : t ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hrπ⟩
  rw [ep4 p htπ]
  by_contra h
  push Not at h
  have hti : t ∈ Ioo (-r) r := ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩
  let V := E.source ∩ E ⁻¹' Ioo (-r) r
  have hV : IsOpen V := E.continuousOn.isOpen_inter_preimage E.open_source isOpen_Ioo
  have hmem : aKb p t ∈ V :=
    ⟨E.map_target htπ, by
      change bOT p (aKb p t) ∈ Ioo (-r) r
      rwa [ep4 p htπ]⟩
  have hsub : V ⊆ A := by
    intro w hw
    exact ⟨E w, ⟨hw.2.1.le, hw.2.2.le⟩, E.left_inv hw.1⟩
  have eLY : aKb p t ∈ interior V := by rwa [hV.interior_eq]
  exact hz.2 (interior_mono hsub eLY)
theorem t3A
    (p : q9) {r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi)
    (E : Qz q9 ℝ) (hconv : Convex ℝ E.target)
    (beta : C(q9, q9)) (aam : czF beta)
    (hcap : MapsTo (beta ∘ aKb p) (Icc (-r) r) E.source) :
    ∃ B : C(q9, q9), czF B ∧
      (∀ t ∈ Icc (-r) r, B (aKb p t) =
        E.symm (AffineMap.lineMap (E (beta (aKb p (-r))))
          (E (beta (aKb p r))) ((t + r) / (2 * r)))) ∧
      ∀ z ∉ aKb p '' Icc (-r) r, B z = beta z := by
  let A := aKb p '' Icc (-r) r
  let q := fun z => (bOT p z + r) / (2 * r)
  let s := fun u => aKb p (-r + (2 * r) * u)
  have hA : IsClosed A := (isCompact_Icc.image (h4t p)).isClosed
  have htπ (t : ℝ) (ht : t ∈ Icc (-r) r) : t ∈ Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hrπ⟩
  have aZD : A ⊆ (gto p).source := by
    rintro _ ⟨t, ht, rfl⟩
    exact (gto p).map_target (htπ t ht)
  have hq : Qe q A :=
    (((gto p).continuousOn.mono aZD).add continuousOn_const).div_const _
  have hs : Ql s := (h4t p).comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have abR (t : ℝ) (ht : t ∈ Icc (-r) r) : q (aKb p t) = (t + r) / (2 * r) := by
    dsimp only [q]
    rw [ep4 p (htπ t ht)]
  have hqA : MapsTo q A (Icc (0 : ℝ) 1) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [abR t ht]
    exact ⟨div_nonneg (by linarith [ht.1]) (by linarith),
      (div_le_one (by linarith : 0 < 2 * r)).mpr (by linarith [ht.2])⟩
  have hst (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : -r + (2 * r) * u ∈ Icc (-r) r := by
    constructor <;> nlinarith [hu.1, hu.2]
  have hsA : MapsTo s (Icc (0 : ℝ) 1) A := fun u hu => ⟨_, hst u hu, rfl⟩
  have hqs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : q (s u) = u := by
    rw [show s u = aKb p (-r + (2 * r) * u) from rfl, abR _ (hst u hu)]
    field_simp [hr.ne']
    ring
  have hsq (z : q9) (hz : z ∈ A) : s (q z) = z := by
    obtain ⟨t, ht, rfl⟩ := hz
    rw [abR t ht]
    dsimp only [s]
    congr 1
    field_simp [hr.ne']
    ring
  have cW (z : q9) (hz : z ∈ frontier A) : q z = 0 ∨ q z = 1 := by
    rcases t4m p hrπ hz with he | he
    · left
      simp [q, he]
    · right
      dsimp only [q]
      rw [he]
      field_simp [hr.ne']
      ring
  have t4n : MapsTo beta A E.source := by
    rintro _ ⟨t, ht, rfl⟩
    exact hcap ht
  obtain ⟨B, hB, hval⟩ := t4o A hA q s hq hs.continuousOn
    hqA hsA hqs hsq cW E hconv beta aam t4n
  refine ⟨B, hB, ?_, ?_⟩
  · intro t ht
    rw [hval]
    have hmem : aKb p t ∈ A := mem_image_of_mem _ ht
    simp only [eMn, if_pos hmem, abR t ht, s, mul_zero, add_zero, mul_one,
      show -r + 2 * r = r by ring]
  · intro z hz
    rw [hval]
    exact if_neg hz
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.aqW
theorem k3W {v d : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v0 : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r ρ a b s : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hab : a < b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : IntervalIntegrable d volume a b)
    (hinc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, v u - v t = ∫ θ in t..u, d θ)
    (hs : s ∈ Icc 0 r) :
    let c := asZ r v0 v s
    AbsolutelyContinuousOnInterval (g ∘ c) a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (g ∘ c) (fderiv ℝ g (c t) ((s / r) • d t)) t) ∧
      IntervalIntegrable (fun t => fderiv ℝ g (c t) ((s / r) • d t)) volume a b ∧
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
        g (c u) - g (c t) = ∫ θ in t..u, fderiv ℝ g (c θ) ((s / r) • d θ) := by
  let c := asZ r v0 v s
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ ⊆ ball 0 (2 * ρ) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨K, hK⟩ := (hg.mono hball).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hc : MapsTo c (Icc a b) (closedBall 0 ρ) :=
    fun t ht => cfI hr h0 (hvb ht) hs
  have hgD (t : ℝ) (ht : t ∈ Icc a b) : DifferentiableAt ℝ g (c t) :=
    (hg.contDiffAt (isOpen_ball.mem_nhds (hball (hc ht)))).differentiableAt one_ne_zero
  exact jsM hab (oom hv r v0 s) hK
    (by simpa only [uIcc_of_le hab.le] using hc) hgD (hd.smul (s / r))
    (oon hinc r v0 s)
end PoincareMT.aqW
universe u
namespace PoincareMT
end PoincareMT
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.aLT
theorem tYN {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (a : Qa ℝ (Fin N)) :
    g.c7 (chartAt (Qa ℝ (Fin N)) a).symm =
      g.jd := by
  funext y
  ext v w
  simp [RiemannianMetric.c7, RiemannianMetric.jd]
  rfl
theorem tYO {N : ℕ} {U : Set aW}
    (X : atO (fun y : Qa ℝ (Fin N) => y) U)
    (i : Fin 2) (a : Fin N) (φ : aW → ℝ)
    (hφ : Qh ℝ ∞ φ) (hc : Qx φ) (hs : tsupport φ ⊆ U) :
    IntegrableOn (fun z => X.value z a * fderiv ℝ φ z (EuclideanSpace.single i 1)) U ∧
      IntegrableOn (fun z => X.derivative i z a * φ z) U ∧
      (∫ z in U, X.value z a * fderiv ℝ φ z (EuclideanSpace.single i 1)) =
        -(∫ z in U, X.derivative i z a * φ z) := by
  let ψ : 𝓢(aW, ℝ) := hc.toSchwartzMap hφ
  have hV := X.fJd ψ hc hs i a
  have hD := X.eL6 ψ hc hs i a
  have hw := X.aUg ψ hc hs i a
  change IntegrableOn (fun z =>
    fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * X.value z a) U at hV
  change IntegrableOn (fun z => φ z * X.derivative i z a) U at hD
  change (∫ z in U, φ z * X.derivative i z a) =
    -(∫ z in U, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * X.value z a) at hw
  refine ⟨?_, ?_, ?_⟩
  · simpa only [EuclideanSpace.basisFun_apply, mul_comm] using hV
  · simpa only [mul_comm] using hD
  · simpa only [neg_neg, EuclideanSpace.basisFun_apply, mul_comm] using
      (congrArg Neg.neg hw).symm
theorem tYP {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (d4b : h5l g)
    (x : aW) {R : ℝ} (hR : 0 < R)
    (X : atO (fun y : Qa ℝ (Fin N) => y) (ball x (8 * R)))
    (hX : Qe X.value (ball x (8 * R)))
    (a : Qa ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε)
    (csw : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (hcmp : ∀ (V : Qa ℝ (Fin N) → Qa ℝ (Fin N)), Qh ℝ 1 V →
      ∀ CV : NNReal, (∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ)) →
        ∀ (φ : 𝓢(aW, ℝ)), Qx φ → tsupport φ ⊆ ball x R →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
            (∫ z in closedBall x (2 * R), csx g X.value X.derivative z) ≤
              ∫ z in closedBall x (2 * R), csx g
                (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z) :
    ContDiffAt ℝ ∞ X.value x := by
  have hclosed : closedBall x R ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  have hball := ball_subset_closedBall.trans hclosed
  let Y := restrict_map X hball
  apply d4b a X.value X.derivative x R hR
  · intro z _
    simp
  · exact hX.mono hclosed
  · exact (X.bmw _ (isCompact_closedBall x R) hclosed).mono_measure
      (Measure.restrict_mono_set volume ball_subset_closedBall)
  · intro i
    exact (X.a0B i _ (isCompact_closedBall x R) hclosed).mono_measure
      (Measure.restrict_mono_set volume ball_subset_closedBall)
  · intro i k φ hφ hc hs
    exact tYO Y i k φ hφ hc hs
  · simp only [tYN]
    intro φ hφ hc hs
    exact tYf g x hR X a hε csw hcmp φ hφ hc hs
theorem tWW {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {N : ℕ} (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qj (𝓡 3) (𝓡 N) ∞ e) (cqH : Function.Injective e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (d4b : ∀ gE : RiemannianMetric 3 (Qa ℝ (Fin 3)),
      h5l gE)
    {U : Set aW} (hU : IsOpen U) (F : atO e U)
    (hmin : czI g F) (q : aW → M)
    (hqc : Qe q U) (hq : q =ᵐ[volume.restrict U] F.value) :
    Qf (𝓡 2) (𝓡 3) ∞ q U := by
  intro x hx
  obtain ⟨R, ε, hR, hε, hRU, gE, _DE, X, hX, hsource, hcap, _hmetric,
    _hfields, hcmp⟩ := on8 g e he cqH hinj hU F hmin q hqc hq hx
  have hXc : Qe X.value (ball x (8 * R)) := by
    have hh := (continuousOn_extChartAt (I := 𝓡 3) (q x)).comp
      (hqc.mono (ball_subset_closedBall.trans hRU)) hsource
    exact hh.congr (fun z _ => hX z)
  have hsmooth := tYP gE (d4b gE) x hR X hXc _ hε hcap hcmp
  have k32 : Qq (𝓡 2) (𝓡 3) ∞ q x := by
    apply contMDiffAt_iff_target.mpr
    refine ⟨hqc.continuousAt (hU.mem_nhds hx), ?_⟩
    apply contMDiffAt_iff_contDiffAt.mpr
    rwa [show X.value = extChartAt (𝓡 3) (q x) ∘ q from funext hX] at hsmooth
  exact k32.contMDiffWithinAt
end PoincareMT.aLT
end
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.aLT
theorem oob {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {N : ℕ} (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qj (𝓡 3) (𝓡 N) ∞ e) (cqH : Function.Injective e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    {U : Set aW} (hU : IsOpen U) (F : atO e U)
    (hmin : czI g F) (q : aW → M)
    (aVd : Qe q U) (hq : q =ᵐ[volume.restrict U] F.value)
    {x : aW} (hx : x ∈ U) :
    ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧ closedBall x (8 * R) ⊆ U ∧
      ∃ (gE : RiemannianMetric 3 (Qa ℝ (Fin 3))) (DE : aO gE)
        (X : atO (fun y : Qa ℝ (Fin 3) => y) (ball x (8 * R))),
        (∀ z, X.value z = extChartAt (𝓡 3) (q x) (q z)) ∧
        Qe X.value (ball x (8 * R)) ∧
        (∀ z ∈ ball x (8 * R), q z ∈ (extChartAt (𝓡 3) (q x)).source) ∧
        MapsTo X.value (ball x (8 * R))
          (ball (extChartAt (𝓡 3) (q x) (q x)) (ε / 2)) ∧
        (∀ y ∈ ball (extChartAt (𝓡 3) (q x) (q x)) ε,
          y ∈ (extChartAt (𝓡 3) (q x)).target ∧
            ∀ v w : Qa ℝ (Fin 3), gE.inner y v w =
              g.inner ((extChartAt (𝓡 3) (q x)).symm y)
                (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q x)).symm y v)
                (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q x)).symm y w)) ∧
        (∀ i, F.derivative i =ᵐ[volume.restrict (ball x (8 * R))] fun z =>
          fderiv ℝ (e ∘ (extChartAt (𝓡 3) (q x)).symm)
            (extChartAt (𝓡 3) (q x) (q z)) (X.derivative i z)) ∧
        ∀ (k : Fin 3) (φ : 𝓢(aW, ℝ)), Qx φ →
          tsupport φ ⊆ ball x R →
          IntegrableOn (fun z => ∑ i : Fin 2,
            (ak2.ajw DE (X.value z)
              (X.derivative i z) (X.derivative i z)) k) (closedBall x (2 * R)) ∧
          (∫ z in closedBall x (2 * R), ∑ i : Fin 2,
            fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (X.derivative i z) k) =
            ∫ z in closedBall x (2 * R), φ z * ∑ i : Fin 2,
              (ak2.ajw DE (X.value z)
                (X.derivative i z) (X.derivative i z)) k := by
  obtain ⟨R, ε, hR, hε, hRU, gE, DE, X, hX, hsource, hcap, d7, aaL, hcmp⟩ :=
    on8 g e he cqH hinj hU F hmin q aVd hq hx
  have hXc : Qe X.value (ball x (8 * R)) := by
    have hsub : ball x (8 * R) ⊆ U := ball_subset_closedBall.trans hRU
    apply ((continuousOn_extChartAt (I := 𝓡 3) (q x)).comp
      (aVd.mono hsub) hsource).congr
    intro z _
    exact hX z
  exact ⟨R, ε, hR, hε, hRU, gE, DE, X, hX, hXc, hsource, hcap, d7, aaL,
    tXN DE x hR X _ hε hcap hcmp⟩
end PoincareMT.aLT
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
universe u
namespace PoincareMT
private theorem t0b
    (b : C(q9, ℝ)) (B : Lp ℝ 2 aER)
    (hB : a5q B =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => b ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩) :
    ∃ f : C(aW, ℝ), (∀ z : q9, f z = b z) ∧
      B =ᵐ[aER] f := by
  have hs : IsClosed {z : aW | ‖z‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  obtain ⟨f, hf⟩ := ContinuousMap.exists_extension' hs.isClosedEmbedding_subtypeVal b
  have hA := Proofs.lT.aDi.continuous
  have hfa : MemLp (fun t => f (Proofs.lT.lO t)) 2
      (volume.restrict (Icc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq (f.continuous.comp hA).aestronglyMeasurable).mpr
      (((f.continuous.comp hA).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hfm : MemLp f 2 aER :=
    (memLp_map_measure_iff f.continuous.aestronglyMeasurable hA.measurable.aemeasurable).mpr hfa
  have hrep : a5q (hfm.toLp f) =ᵐ[
      volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => b ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ := by
    apply (d6a _).trans
    filter_upwards [ae_of_ae_map hA.measurable.aemeasurable hfm.coeFn_toLp] with t ht
    rw [ht]
    exact congrFun hf ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩
  have heq : B = hfm.toLp f := a5q.injective
    (Lp.ext (hB.trans hrep.symm))
  exact ⟨f, fun z => congrFun hf z, heq ▸ hfm.coeFn_toLp⟩
private theorem oo2
    (b : C(q9, ℝ)) (B : Lp ℝ 2 aER)
    (hB : a5q B =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => b ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)
    (θ : ℝ) {ε R σ : ℝ} (hε : 0 < ε) (hR : R ≤ 1) (hσ : σ = 1 ∨ σ = -1) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      fJt θ B (Proofs.lT.lO (σ * (2 * aUq r))) =
        b ⟨Proofs.lT.lO (θ + σ * (2 * aUq r)),
          Proofs.lT.amC _⟩ := by
  obtain ⟨f, hf, hBf⟩ := t0b b B hB
  have alH : fJt θ B =ᵐ[aER]
      f ∘ bAc θ :=
    (Lp.coeFn_compMeasurePreserving B (h5H θ)).trans
      ((h5H θ).quasiMeasurePreserving.ae hBf)
  have h := (js6 hε hR hσ (fJt θ B)).symm.trans
    (k37 hε hR hσ (fJt θ B)
      (f ∘ bAc θ) alH)
  filter_upwards [h] with r hr
  rw [hr, Function.comp_apply, gth]
  exact hf ⟨Proofs.lT.lO (θ + σ * (2 * aUq r)),
    Proofs.lT.amC _⟩
private theorem oo3 {N : ℕ}
    (u : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)) :
    (∑ j, ‖bmx u j‖ ^ 2) = ‖u‖ ^ 2 := by
  have hi (j : Fin N) : Integrable (fun z => (u z j) ^ 2)
      (volume.restrict n7) := ((Lp.memLp u).eval_piLp j).integrable_sq
  calc
    _ = ∑ j, ∫ z in n7, (u z j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Lp.dzQ]
      apply integral_congr_ae
      filter_upwards [cHp u j] with z hz
      simp only [hz, Real.norm_eq_abs, sq_abs]
    _ = ∫ z in n7, ∑ j, (u z j) ^ 2 :=
      (integral_finsetSum _ (fun j _ => hi j)).symm
    _ = ‖u‖ ^ 2 := by
      rw [Lp.dzQ]
      congr 1
      funext z
      exact (EuclideanSpace.real_norm_sq_eq (u z)).symm
set_option maxHeartbeats 1200000 in
theorem t0c
    {M : Type u} [Qb M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (he : Ql e) (hγ : Ql γ)
    (θ : ℝ) {ε R η : ℝ} (hε : 0 < ε) (hεR : ε < R) (hR : R ≤ 1)
    (aed : 2 * Real.pi * (‖F.derivative 0‖ ^ 2 + ‖F.derivative 1‖ ^ 2) <
      η ^ 2 * Real.log (R / ε)) :
    ∃ r ∈ Icc ε R,
      ‖e (γ (F.parameter ⟨Proofs.lT.lO (θ + 2 * aUq r),
          Proofs.lT.amC _⟩)) -
        e (γ (F.parameter ⟨Proofs.lT.lO (θ - 2 * aUq r),
          Proofs.lT.amC _⟩))‖ ^ 2 < η ^ 2 := by
  let b (j : Fin N) : C(q9, ℝ) :=
    ⟨fun z => e (γ (F.parameter z)) j,
      (EuclideanSpace.proj j).continuous.comp (he.comp (hγ.comp F.parameter.continuous))⟩
  let U (j : Fin N) : Lp ℝ 2 (volume.restrict n7) :=
    c9L θ (bmx F.bAb j)
  let D (j : Fin N) : Fin 2 → Lp ℝ 2 (volume.restrict n7) :=
    ![Real.cos θ • c9L θ (bmx (F.derivative 0) j) +
        Real.sin θ • c9L θ (bmx (F.derivative 1) j),
      -Real.sin θ • c9L θ (bmx (F.derivative 0) j) +
        Real.cos θ • c9L θ (bmx (F.derivative 1) j)]
  let B (j : Fin N) : Lp ℝ 2 aER :=
    fJt θ (F.boundary j)
  let P (r : ℝ) := ∀ j : Fin N,
    B j (Proofs.lT.lO (2 * aUq r)) =
      b j ⟨Proofs.lT.lO (θ + 2 * aUq r),
        Proofs.lT.amC _⟩ ∧
    B j (Proofs.lT.lO (-(2 * aUq r))) =
      b j ⟨Proofs.lT.lO (θ - 2 * aUq r),
        Proofs.lT.amC _⟩
  have hP : ∀ᵐ r ∂volume.restrict (Icc ε R), P r := by
    apply ae_all_iff.mpr
    intro j
    have hp := oo2 (b j) (F.boundary j)
      (F.eqq j) θ hε hR (Or.inl (rfl : (1 : ℝ) = 1))
    have hn := oo2 (b j) (F.boundary j)
      (F.eqq j) θ hε hR (Or.inr (rfl : (-1 : ℝ) = -1))
    filter_upwards [hp, hn] with r hp hn
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using And.intro hp hn
  have zQ : (∑ j, (‖D j 0‖ ^ 2 + ‖D j 1‖ ^ 2)) =
      ‖F.derivative 0‖ ^ 2 + ‖F.derivative 1‖ ^ 2 := by
    calc
      _ = ∑ j, (‖bmx (F.derivative 0) j‖ ^ 2 +
          ‖bmx (F.derivative 1) j‖ ^ 2) :=
        Finset.sum_congr rfl (fun j _ => t0d θ
          (fun i => bmx (F.derivative i) j))
      _ = _ := by rw [Finset.sum_add_distrib, oo3, oo3]
  have t0e (j : Fin N) : bvq (U j) (D j)
      (a5q (B j)) := by
    exact t0f θ
      (u := bmx F.bAb j)
      (d := fun i => bmx (F.derivative i) j)
      (b := F.boundary j) (F.d56 j)
  have t0g : 2 * Real.pi * (∑ j, (‖D j 0‖ ^ 2 + ‖D j 1‖ ^ 2)) <
      η ^ 2 * Real.log (R / ε) := by
    rw [zQ]
    exact aed
  obtain ⟨r, hr, hp, o8⟩ := t0h U D B
    t0e hε hεR hR t0g P hP
  refine ⟨r, hr, ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ j, (B j (Proofs.lT.lO (2 * aUq r)) -
      B j (Proofs.lT.lO (-(2 * aUq r)))) ^ 2) =
      ∑ j, (e (γ (F.parameter ⟨Proofs.lT.lO (θ + 2 * aUq r),
          Proofs.lT.amC _⟩)) j -
        e (γ (F.parameter ⟨Proofs.lT.lO (θ - 2 * aUq r),
          Proofs.lT.amC _⟩)) j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [(hp j).1, (hp j).2]
    rfl
  exact hsum ▸ o8
end PoincareMT
end
end
section
noncomputable section
open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
variable {M : Type u} {n : ℕ}
def bmA (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) :
    List (Fin n) → (Fin n → ℝ) → ℝ → M → M
  | [], _, _, y => y
  | i :: L, p, x, y => dQ i (bmA dQ beta L p x y, beta i x * p i)
theorem h6r
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ)
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (L : List (Fin n)) (p : Fin n → ℝ) (x : ℝ) (y : M)
    (hp : ∀ i ∈ L, p i = 0) : bmA dQ beta L p x y = y := by
  revert hp
  induction L with
  | nil => intro _; rfl
  | cons i L ih =>
    intro hp
    rw [bmA, ih (fun j hj => hp j (List.mem_cons_of_mem i hj)),
      hp i (List.mem_cons_self), mul_zero, hzero]
theorem t8c
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ)
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (L : List (Fin n)) (hL : L.Nodup) (j : Fin n) (hj : j ∈ L)
    (r x : ℝ) (y : M) :
    bmA dQ beta L (Pi.single j r) x y = dQ j (y, beta j x * r) := by
  revert hL hj
  induction L with
  | nil => simp
  | cons i L ih =>
    intro hL hj
    obtain ⟨hiL, hL⟩ := List.nodup_cons.mp hL
    by_cases hij : i = j
    · subst i
      have hrest : ∀ k ∈ L, (Pi.single j r : Fin n → ℝ) k = 0 := by
        intro k hk
        have hkj : k ≠ j := fun h => hiL (h ▸ hk)
        simp [hkj]
      rw [bmA, h6r dQ beta hzero L _ x y hrest]
      simp
    · have hjL : j ∈ L := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      rw [bmA, ih hL hjL]
      have hp : (Pi.single j r : Fin n → ℝ) i = 0 := by
        simp [hij]
      rw [hp, mul_zero, hzero]
theorem t8d
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ)
    (aam : ∀ i, Function.Periodic (beta i) c9)
    (L : List (Fin n)) (p : Fin n → ℝ) (y : M) :
    Function.Periodic (fun x => bmA dQ beta L p x y) c9 := by
  intro x
  induction L with
  | nil => rfl
  | cons i L ih => simp only [bmA, ih, aam i x]
variable [Qb M] [Qc lQ M]
set_option maxHeartbeats 600000 in
theorem orZ
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ)
    (aaV : ∀ i, Qf ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (aam : ∀ i, Qh ℝ ∞ (beta i))
    (hbound : ∀ i x, |beta i x| ≤ 1) (L : List (Fin n)) :
    Qf ((𝓘(ℝ, Fin n → ℝ)).prod ((𝓘(ℝ, ℝ)).prod (𝓡 3))) (𝓡 3) ∞
      (fun z : (Fin n → ℝ) × (ℝ × M) => bmA dQ beta L z.1 z.2.1 z.2.2)
      (ball 0 d ×ˢ univ) := by
  induction L with
  | nil => exact contMDiff_snd.snd.contMDiffOn
  | cons i L ih =>
    have aiL : Qj ((𝓘(ℝ, Fin n → ℝ)).prod ((𝓘(ℝ, ℝ)).prod (𝓡 3)))
        𝓘(ℝ, ℝ) ∞ (fun z : (Fin n → ℝ) × (ℝ × M) => beta i z.2.1 * z.1 i) :=
      ((aam i).contMDiff.comp contMDiff_snd.fst).mul
        ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp
          contMDiff_fst)
    have hmap : MapsTo (fun z : (Fin n → ℝ) × (ℝ × M) =>
        (bmA dQ beta L z.1 z.2.1 z.2.2, beta i z.2.1 * z.1 i))
        (ball 0 d ×ˢ univ) (univ ×ˢ Ioo (-d) d) := by
      intro z hz
      refine ⟨mem_univ _, ?_⟩
      have hp : ‖z.1‖ < d := by simpa only [mem_ball, dist_zero_right] using hz.1
      have hnorm : |beta i z.2.1 * z.1 i| < d := by
        calc
          |beta i z.2.1 * z.1 i| = |beta i z.2.1| * |z.1 i| := abs_mul _ _
          _ ≤ 1 * |z.1 i| := mul_le_mul_of_nonneg_right (hbound i z.2.1) (abs_nonneg _)
          _ ≤ ‖z.1‖ := by simpa only [one_mul, Real.norm_eq_abs] using norm_le_pi_norm z.1 i
          _ < d := hp
      exact abs_lt.mp hnorm
    exact (aaV i).comp (ih.prodMk aiL.contMDiffOn) hmap
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
open u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
theorem tJy
    (F : bY n M (Icc a b)) (ha : a ∈ Icc a b)
    {e : M → W} (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qf 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {f : ℝ → W} (hf : Qh ℝ 2 f) (hfp : Function.Periodic f L)
    (r : ℕ → ℝ → W) (hr : ∀ j, Qh ℝ 2 (r j))
    (hrp : ∀ j, Function.Periodic (r j) L)
    (dOI : ∀ x, f x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f x) (deriv f x) ≠ 0)
    (fIo : ∀ j x, r j x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r j x) (deriv (r j) x) ≠ 0)
    (jqi : ∀ j x, r j x = e (ρ (r j x)))
    (hconv : ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x,
      ‖r j x - f x‖ < eps ∧ ‖deriv (r j) x - deriv f x‖ < eps ∧
        ‖deriv (deriv (r j)) x - deriv (deriv f) x‖ < eps) :
    ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ j (κ : ℝ), 0 < κ → ∀ x,
      abB F (fun y (_ : ℝ) => ρ (r j (κ * y))) a x ≤ R0 := by
  classical
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let α := fun z : W × W => awC F ρ a z.1 z.2
  let β := fun z : W × W => aHn F e ρ a z.1 z.2
  let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
    (fderiv ℝ α z).comp (ContinuousLinearMap.inr ℝ W W)
  let η := fun z : W × W => fderiv ℝ α z (z.2, 0) / 2
  let C : W × W → W →L[ℝ] W :=
    fun z => α z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
  let d : W × W → W := fun z => β z + η z • z.2
  obtain ⟨_hLam, _hη, hC, hd, oA⟩ :=
    gq4 F he hU heU hρ hρe ha
  let D : Set ((W × W) × W) := {z | z.1 ∈ Ω}
  let P : (W × W) × W → W := fun z => C z.1 z.2 + d z.1
  let K : (W × W) × W → ℝ := fun z => (F.metric a).inner (ρ z.1.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.1 (P z))
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.1 (P z))
  have hP : Qe P D :=
    ((hC.comp continuous_fst.continuousOn (fun _ hz => hz)).clm_apply
      continuousOn_snd).add (hd.comp continuous_fst.continuousOn (fun _ hz => hz))
  have hK : Qe K D := by
    have d7 := (cG1 F hU hρ
      (f := fun _ => 0) contMDiff_const).1.continuousOn
    exact d7.comp
      ((continuousOn_const.prodMk continuousOn_fst.fst).prodMk hP)
      (fun z hz => ⟨⟨ha, hz.1⟩, mem_univ _⟩)
  have hleft := (boq he hU heU hρ hρe).2.2
  have ad5 (j : ℕ) (x : ℝ) :
      K ((r j x, deriv (r j) x), deriv (deriv (r j)) x) =
        abB F (fun y (_ : ℝ) => ρ (r j y)) a x := by
    have kq := (oA (r j) (hr j) (fIo j) (jqi j) x).2
    have aqe : mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r j x)
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (r j x))
          (adK F (fun y (_ : ℝ) => ρ (r j y)) a x)) =
        adK F (fun y (_ : ℝ) => ρ (r j y)) a x := by
      let dρ : W → W →L[ℝ] Qa ℝ (Fin n) :=
        fun z => mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z
      have heq : dρ (r j x) = dρ (e (ρ (r j x))) := congrArg dρ (jqi j x)
      change dρ (r j x)
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (r j x))
          (adK F (fun y (_ : ℝ) => ρ (r j y)) a x)) = _
      rw [heq]
      exact hleft (ρ (r j x)) (adK F (fun y (_ : ℝ) => ρ (r j y)) a x)
    change (F.metric a).inner (ρ (r j x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r j x)
        (C (r j x, deriv (r j) x) (deriv (deriv (r j)) x) + d (r j x, deriv (r j) x)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r j x)
        (C (r j x, deriv (r j) x) (deriv (deriv (r j)) x) + d (r j x, deriv (r j) x))) = _
    rw [← kq, aqe]
    rfl
  let hW5 (g : ℝ → W) (hg : Qh ℝ 2 g) (hp : Function.Periodic g L) :
      C(Qs L, (W × W) × W) := by
    have hg1 : Qh ℝ 1 (deriv g) := hg.deriv' (n := 1)
    have hp1 := hp.a2J (hg.differentiable (by norm_num))
    have hp2 := hp1.a2J (hg1.differentiable (by norm_num))
    have hper : Function.Periodic (fun x => ((g x, deriv g x), deriv (deriv g) x)) L := by
      intro x
      simp only [hp x, hp1 x, hp2 x]
    exact ⟨hper.lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
        ((hg.continuous.prodMk hg1.continuous).prodMk hg1.continuous_deriv_one)⟩
  let J0 := hW5 f hf hfp
  let J := fun j => hW5 (r j) (hr j) (hrp j)
  have hJ : Tendsto J atTop (𝓝 J0) := by
    apply Metric.tendsto_atTop.mpr
    intro eps oQ
    obtain ⟨N, hN⟩ := hconv (eps / 2) (by positivity)
    refine ⟨N, fun j hj => ?_⟩
    have hnorm : ‖J j - J0‖ ≤ eps / 2 := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      change max (max ‖r j x - f x‖ ‖deriv (r j) x - deriv f x‖)
        ‖deriv (deriv (r j)) x - deriv (deriv f) x‖ ≤ eps / 2
      exact max_le (max_le (hN j hj x).1.le (hN j hj x).2.1.le) (hN j hj x).2.2.le
    simpa only [dist_eq_norm] using hnorm.trans_lt (by linarith)
  have b0o (j : ℕ) (z : Qs L) : J j z ∈ D := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact fIo j x
  have kXX (z : Qs L) : J0 z ∈ D := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact dOI x
  let J' (j : ℕ) : C(Qs L, D) :=
    ⟨fun z => ⟨J j z, b0o j z⟩, (J j).continuous.subtype_mk _⟩
  let J0' : C(Qs L, D) :=
    ⟨fun z => ⟨J0 z, kXX z⟩, J0.continuous.subtype_mk _⟩
  let inc : C(D, (W × W) × W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hJ' : Tendsto J' atTop (𝓝 J0') := by
    apply (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    exact hJ
  let KS : C(D, ℝ) := ⟨fun z => K z, continuousOn_iff_continuous_domRestrict.mp hK⟩
  let k := fun j => KS.comp (J' j)
  have hk : Tendsto k atTop (𝓝 (KS.comp J0')) :=
    (KS.continuous_postcomp.tendsto J0').comp hJ'
  obtain ⟨B, hB⟩ := hk.isCompact_insert_range.exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  have hbound (j : ℕ) (x : ℝ) :
      abB F (fun y (_ : ℝ) => ρ (r j y)) a x ≤ max 1 B := by
    calc
      _ = k j (x : Qs L) := (ad5 j x).symm
      _ ≤ ‖k j‖ := (k j).apply_le_norm _
      _ ≤ B := hB (k j) (mem_insert_of_mem _ (mem_range_self j))
      _ ≤ max 1 B := le_max_right _ _
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro j κ hκ x
  let c := fun y (_ : ℝ) => ρ (r j y)
  have hc : Qj 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => c y a) :=
    (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
      (hr j).contMDiff (fun y => (fIo j y).1)
  have abx (y : ℝ) : jV (n := n) (fun z => c z a) y =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r j y) (deriv (r j) y) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ r j) y) 1 = _
    erw [mfderiv_comp y
      ((hρ.contMDiffAt (hU.mem_nhds (fIo j y).1)).mdifferentiableAt (by simp))
      (((hr j).contMDiff y).mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have ajq (y : ℝ) : jV (n := n) (fun z => c z a) y ≠ 0 := by
    rw [abx]
    exact (fIo j y).2
  have hS := b9M F c (t := a) hc ajq
  have hlin (y : ℝ) : Qu (fun z : ℝ => κ * z) κ y := by
    simpa +instances only [id_eq, mul_one] using! (hasDerivAt_id y).const_mul κ
  change abB F (fun y s => c (κ * y) s) a x ≤ max 1 B
  rw [fcZ F c (hc.mdifferentiable (by norm_num))
    (fun y => (hlin y).differentiableAt) (fun y => by rw [(hlin y).deriv]; exact hκ)
    ((hS (κ * x)).mdifferentiableAt (by norm_num))]
  exact hbound j (κ * x)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ojV [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (af6 : awg F K K K)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (kq : abB F c t x ≤ R)
    (bFf : ∀ v : Fin 5 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).wX (c x t) v| ≤ K)
    (aZC : ∀ v : Fin 4 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) (c x t) v| ≤ K) :
    let A := 14 * R + 10 * K + 1
    let G := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
    deriv (fun s => aiN F c 1 s x) t -
        am2 F c t (aiN F c 1 t) x ≤
      -aiN F c 2 t x + A * aiN F c 1 t x + G := by
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let Rm := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 Rm
  let S := afv F c t x
  let H := abb F c 0 t x
  let B := abb F c 1 t x
  let V := abb F c 2 t x
  let k := ah2 F c t x
  let q := abB F c t x
  let beta := aiN F c 1 t x
  let oF := aiN F c 2 t x
  let u := g.cV p B
  let w := g.cV p V
  let N := g.inner p H B
  let r := ajm F c t
  let E := J p ![S, H, S, B, S] + Rm p ![B, S, B, S] +
    2 * Rm p ![H, S, B, H] - 2 * U p ![S, S, S, B] +
    U p ![S, B, S, S] - 3 * T p ![H, S, B] -
    3 * T p ![S, H, B] + 3 * T p ![B, S, H]
  let L := deriv (fun s => aiN F c 1 s x) t -
    am2 F c t (aiN F c 1 t) x
  change L ≤ -oF + (14 * R + 10 * K + 1) * beta +
    (4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2)
  have ht' := Ioo_subset_Icc_self ht
  have hS : g.cV p S = 1 := bxQ F c hc ht' x
  have hH : g.cV p H = k := rfl
  have hB : g.cV p B = u := rfl
  have hV : g.cV p V = w := rfl
  have hk : 0 ≤ k := bIe F c t x
  have hq : 0 ≤ q := bOJ F c t x
  have aam : 0 ≤ beta := (g.toRiemannianMetric.toCore p).re_inner_nonneg B
  have alb : 0 ≤ oF := (g.toRiemannianMetric.toCore p).re_inner_nonneg V
  have hun : 0 ≤ u := Real.sqrt_nonneg _
  have hkq : k ^ 2 = q := bLo F c t x
  have hu : u ^ 2 = beta := Real.sq_sqrt aam
  have hw : w ^ 2 = oF := Real.sq_sqrt alb
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn (Z : TangentSpace (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hN : |N| ≤ k * u := by
    change |inner ℝ H B| ≤ k * u
    simpa only [hn, hH, hB] using abs_real_inner_le_norm H B
  have dl4 : N ^ 2 ≤ q * beta := by
    change (inner ℝ H B) ^ 2 ≤ inner ℝ H H * inner ℝ B B
    simpa only [pow_two] using real_inner_mul_inner_self_le H B
  have hVH : |g.inner p V H| ≤ w * k := by
    change |inner ℝ V H| ≤ w * k
    simpa only [hn, hV, hH] using abs_real_inner_le_norm V H
  have m5 (Y Z : TangentSpace (𝓡 n) p) :
      |D.e4 p Y Z| ≤ K * g.cV p Y * g.cV p Z := by
    have h := bz6 g D.v9
      (M04.isSmoothCovariantTensor_ricciEvaluation D) p
      (fun v hv => af6.e4 t ht' p (v 0) (v 1) (hv 0) (hv 1)) ![Y, Z]
    simpa [aO.v9, Fin.prod_univ_succ, mul_assoc] using h
  have k08 : |D.e4 p B B| ≤ K * beta := by
    simpa only [hB, mul_assoc, ← pow_two, hu] using m5 B B
  have hr : |r x| ≤ K := by
    change |D.e4 p S S| ≤ K
    simpa only [hS, mul_one] using m5 S S
  have afn := k0K F c hc hK af6 ht x aZC
  change |ab4 F c t r x| ≤ K * (1 + 2 * k) ∧
    |am2 F c t r x| ≤ K * (1 + 5 * k + 2 * u + 2 * q) at afn
  have hE := ojW F c hc hK af6 ht x bFf aZC
  change |E| ≤ K * beta + K * (2 * q + 10 * k + 3) * u at hE
  have heq := ojX F c hc ht x
  change L = -2 * oF - 2 * D.e4 p B B + (2 * q + 6 * r x) * beta +
    12 * N ^ 2 + 6 * ab4 F c t r x * N -
    4 * q * g.inner p V H - 2 * q * am2 F c t r x + 2 * E at heq
  have k09 : -2 * D.e4 p B B ≤ 2 * K * beta := by
    nlinarith only [(abs_le.mp k08).1]
  have k1a : (2 * q + 6 * r x) * beta ≤ (2 * q + 6 * K) * beta := by
    have h := mul_le_mul_of_nonneg_right (abs_le.mp hr).2 aam
    nlinarith only [h]
  have mD : 6 * ab4 F c t r x * N ≤
      6 * K * k * u + 12 * K * q * u := by
    have hmul : |ab4 F c t r x * N| ≤ K * (1 + 2 * k) * (k * u) := by
      rw [abs_mul]
      exact mul_le_mul afn.1 hN (abs_nonneg _) (by positivity)
    calc
      _ ≤ 6 * (K * (1 + 2 * k) * (k * u)) := by
        nlinarith only [le_abs_self (ab4 F c t r x * N), hmul]
      _ = _ := by rw [← hkq]; ring
  have k1b : -4 * q * g.inner p V H ≤ 4 * q * k * w := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hVH).1 (show 0 ≤ 4 * q by positivity)
    nlinarith only [h]
  have k1c : -2 * q * am2 F c t r x ≤
      2 * q * K * (1 + 5 * k + 2 * u + 2 * q) := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp afn.2).1
      (show 0 ≤ 2 * q by positivity)
    nlinarith only [h]
  have z8 : L ≤ -2 * oF + (14 * q + 10 * K) * beta +
      K * (20 * q + 26 * k + 6) * u + 4 * q * k * w +
      2 * q * K * (1 + 5 * k + 2 * q) := by
    nlinarith only [heq, k09, k1a, dl4, mD, k1b,
      k1c, (abs_le.mp hE).2]
  have hqR : q ≤ R := kq
  have hkR : k ≤ R + 1 := by
    nlinarith only [hkq, hqR, sq_nonneg (k - 1)]
  have hq3 : q ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hq hqR 3
  have fdk : 4 * q * k * w ≤ oF + 4 * q ^ 3 := by
    have hs : 0 ≤ 4 * q ^ 3 - 4 * q * k * w + oF := by
      calc
        _ = (2 * q * k - w) ^ 2 := by rw [← hkq, ← hw]; ring
        _ ≥ 0 := sq_nonneg _
    linarith only [hs]
  let A := 14 * R + 10 * K + 1
  let D0 := K * (46 * R + 32)
  let G := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + D0 ^ 2
  have hcoef : (14 * q + 10 * K) * beta ≤ (14 * R + 10 * K) * beta := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hqR]) aam
  have aj7 : K * (20 * q + 26 * k + 6) * u ≤ D0 * u := by
    apply mul_le_mul_of_nonneg_right _ hun
    apply mul_le_mul_of_nonneg_left _ hK
    linarith only [hqR, hkR]
  have hconstant : 2 * q * K * (1 + 5 * k + 2 * q) ≤
      2 * R * K * (7 * R + 6) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hqR (by norm_num)) hK
    · linarith only [hkR, hqR]
    · positivity
    · positivity
  have k1d : D0 * u ≤ beta + D0 ^ 2 := by
    nlinarith only [sq_nonneg (u - D0), hu, aam, sq_nonneg D0]
  have hbound : L ≤ -oF + A * beta + G := by
    dsimp only [A, G]
    nlinarith only [z8, fdk, hq3, hcoef, aj7, hconstant, k1d]
  exact hbound
theorem gq7 [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (af6 : awg F K K K)
    (bFf : ∀ s ∈ Icc a b, ∀ p : M, ∀ v : Fin 5 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric s).cV p (v i) ≤ 1) →
        |(F.connection s).j7
          (F.connection s).wX p v| ≤ K)
    (aZC : ∀ s ∈ Icc a b, ∀ p : M, ∀ v : Fin 4 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric s).cV p (v i) ≤ 1) →
        |(F.connection s).j7
          ((F.connection s).j7
            (F.connection s).v9) p v| ≤ K)
    (kq : ∀ s ∈ Ioo a b, ∀ y, abB F c s y ≤ R)
    {H : ℝ} (hH : 0 ≤ H) :
    let A := 14 * R + 10 * K + 1
    let G := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
    let lambda := 1 + A * H
    let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
    let D := H * G + lambda * D0
    ∀ x t, t ∈ Ioo a b → t - a ≤ H →
      aiN F c 1 t x ≤ lambda * R / (t - a) + D := by
  let A := 14 * R + 10 * K + 1
  let G := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
  let lambda := 1 + A * H
  let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
  let D := H * G + lambda * D0
  let q : ℝ → ℝ → ℝ := fun y s => abB F c s y
  let beta : ℝ → ℝ → ℝ := fun y s => aiN F c 1 s y
  let oF : ℝ → ℝ → ℝ := fun y s => aiN F c 2 s y
  have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have aaY : 0 ≤ lambda := by dsimp only [lambda]; positivity
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hq (y s : ℝ) : 0 ≤ q y s := bOJ F c s y
  have aam (y s : ℝ) : 0 ≤ beta y s :=
    ((F.metric s).toRiemannianMetric.toCore (c y s)).re_inner_nonneg _
  have alb (y s : ℝ) : 0 ≤ oF y s :=
    ((F.metric s).toRiemannianMetric.toCore (c y s)).re_inner_nonneg _
  have k1e (y s : ℝ) (hs : s ∈ Ioo a b) :
      deriv (beta y) s - am2 F c s (fun z => beta z s) y ≤
        -oF y s + A * beta y s + G :=
    ojV F c hc hK hR af6 hs y (kq s hs y)
      (bFf s (Ioo_subset_Icc_self hs) (c y s))
      (aZC s (Ioo_subset_Icc_self hs) (c y s))
  have gss (y s : ℝ) (hs : s ∈ Ioo a b) :
      deriv (q y) s - am2 F c s (fun z => q z s) y ≤
        -2 * beta y s + D0 := by
    have z8 := epX F c hc hK hK hK af6 hs y
    have hsplit := gsi F c hc hs y
    change beta y s = (F.metric s).inner (c y s)
      (bxT F c s y) (bxT F c s y) +
      q y s ^ 2 at hsplit
    have hqR : q y s ≤ R := kq s hs y
    have hkR : ah2 F c s y ≤ R + 1 := by
      nlinarith only [bLo F c s y, hqR,
        sq_nonneg (ah2 F c s y - 1)]
    have hsum : q y s + ah2 F c s y ≤ 2 * R + 1 := by
      linarith only [hqR, hkR]
    have hq2 : q y s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hq y s) hqR 2
    change deriv (q y) s ≤ am2 F c s (fun z => q z s) y -
      2 * (F.metric s).inner (c y s) (bxT F c s y)
        (bxT F c s y) + 2 * q y s ^ 2 +
        aPK K K K * (q y s + ah2 F c s y) at z8
    dsimp only [D0]
    nlinarith only [z8, hsplit, hq2, mul_le_mul_of_nonneg_left hsum hC0]
  have d5N : ContDiffOn ℝ ∞ (Function.uncurry q) (univ ×ˢ Ioo a b) :=
    cG9 F c hc
  have fIJ : ContDiffOn ℝ ∞ (Function.uncurry beta) (univ ×ˢ Ioo a b) :=
    k0S F c hc 1
  have hqs (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => q y s) :=
    d5N.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun _ => ⟨mem_univ _, hs⟩)
  have eLS (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => beta y s) :=
    fIJ.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun _ => ⟨mem_univ _, hs⟩)
  have hvs (s : ℝ) (hs : s ∈ Ioo a b) :
      ContDiff ℝ ∞ (fun y => (oc F c s y)⁻¹) :=
    ((bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hs⟩)).inv
        (fun y => (aDl F c hc (Ioo_subset_Icc_self hs) y).ne')
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hqt (y s : ℝ) (hs : s ∈ Ioo a b) : DifferentiableAt ℝ (q y) s :=
    ((d5N.contDiffAt (hopen.mem_nhds ⟨mem_univ y, hs⟩)).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have k1f (y s : ℝ) (hs : s ∈ Ioo a b) : DifferentiableAt ℝ (beta y) s :=
    ((fIJ.contDiffAt (hopen.mem_nhds ⟨mem_univ y, hs⟩)).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  change ∀ x t, t ∈ Ioo a b → t - a ≤ H → beta x t ≤ lambda * R / (t - a) + D
  intro x t ht tO
  have bql (sigma : ℝ) (oO : sigma ∈ Ioo a t) :
      (t - sigma) * beta x t ≤ lambda * R + D * (t - sigma) := by
    let Q : ℝ → ℝ → ℝ := fun y s => (s - sigma) * beta y s + lambda * q y s
    let V : ℝ → ℝ → ℝ := fun y s => beta y s + (s - sigma) * deriv (beta y) s +
      lambda * deriv (q y) s
    have hclosed (s : ℝ) (hs : s ∈ Icc sigma t) : s ∈ Ioo a b :=
      ⟨lt_of_lt_of_le oO.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hinner (s : ℝ) (hs : s ∈ Ioo sigma t) : s ∈ Ioo a b :=
      hclosed s (Ioo_subset_Icc_self hs)
    have fc3 : ContDiffOn ℝ ∞ (Function.uncurry Q) (univ ×ˢ Ioo a b) :=
      ((contDiff_snd.sub contDiff_const).contDiffOn.mul fIJ).add
        (contDiffOn_const.mul d5N)
    have hQs (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => Q y s) :=
      (contDiff_const.mul (eLS s hs)).add (contDiff_const.mul (hqs s hs))
    have cPx (y s : ℝ) (hs : s ∈ Ioo sigma t) : HasDerivAt (Q y) (V y s) s := by
      have hd : HasDerivAt (Q y)
          (1 * beta y s + (s - sigma) * deriv (beta y) s + lambda * deriv (q y) s) s :=
        (((hasDerivAt_id s).sub_const sigma).mul
          (k1f y s (hinner s hs)).hasDerivAt).add
            ((hqt y s (hinner s hs)).hasDerivAt.const_mul lambda)
      simpa only [one_mul] using hd
    have b0x (y s : ℝ) (hs : s ∈ Ioo a b) :
        am2 F c s (fun z => Q z s) y =
          (s - sigma) * am2 F c s (fun z => beta z s) y +
            lambda * am2 F c s (fun z => q z s) y := by
      have hba : ContDiff ℝ ∞ (ab4 F c s (fun z => beta z s)) :=
        (hvs s hs).mul (contDiff_infty_iff_deriv.mp (eLS s hs)).2
      have hqa : ContDiff ℝ ∞ (ab4 F c s (fun z => q z s)) :=
        (hvs s hs).mul (contDiff_infty_iff_deriv.mp (hqs s hs)).2
      have fO (z : ℝ) : ab4 F c s (fun w => Q w s) z =
          (s - sigma) * ab4 F c s (fun w => beta w s) z +
            lambda * ab4 F c s (fun w => q w s) z := by
        have hd : HasDerivAt (fun w => Q w s)
            ((s - sigma) * deriv (fun w => beta w s) z +
              lambda * deriv (fun w => q w s) z) z :=
          (((eLS s hs).differentiable (by simp) z).hasDerivAt.const_mul (s - sigma)).add
            (((hqs s hs).differentiable (by simp) z).hasDerivAt.const_mul lambda)
        rw [ab4, hd.deriv]
        dsimp only [ab4]
        ring
      have hd : HasDerivAt
          (fun z => (s - sigma) * ab4 F c s (fun w => beta w s) z +
            lambda * ab4 F c s (fun w => q w s) z)
          ((s - sigma) * deriv (ab4 F c s (fun w => beta w s)) y +
            lambda * deriv (ab4 F c s (fun w => q w s)) y) y :=
        ((hba.differentiable (by simp) y).hasDerivAt.const_mul (s - sigma)).add
          ((hqa.differentiable (by simp) y).hasDerivAt.const_mul lambda)
      change ab4 F c s
        (fun z => ab4 F c s (fun w => Q w s) z) y = _
      rw [show (fun z => ab4 F c s (fun w => Q w s) z) =
        (fun z => (s - sigma) * ab4 F c s (fun w => beta w s) z +
          lambda * ab4 F c s (fun w => q w s) z) from funext fO]
      rw [ab4, hd.deriv]
      dsimp only [am2, ab4]
      ring
    have acM := Poincare.acI.jqY
      (F := Q) (V := V) (w := fun y s => (oc F c s y)⁻¹)
      (B := fun _ _ => 0) (p := c9) (K := 0) (d := D) (R := lambda * R)
      (by unfold c9; positivity) oO.2 (by norm_num) hD
      (fc3.continuousOn.mono (fun z hz => ⟨hz.1, hclosed z.2 hz.2⟩))
      (fun s hs y => by
        have hb := h3i F c hc 1 (hclosed s hs) y
        have b9K := h3i F c hc 0 (hclosed s hs) y
        change beta (y + c9) s = beta y s at hb
        change q (y + c9) s = q y s at b9K
        dsimp only [Q]
        rw [hb, b9K])
      cPx
      (fun y s hs => (hvs s (hinner s hs)).differentiable (by simp) y)
      (fun y s hs => (contDiff_infty_iff_deriv.mp (hQs s (hinner s hs))).2.differentiable
        (by simp) y)
      (fun y s hs => by
        have hsn : 0 ≤ s - sigma := sub_nonneg.mpr hs.1.le
        have ojY : s - sigma ≤ H := by linarith only [hs.2, oO.1, tO]
        have hbm := mul_le_mul_of_nonneg_left (k1e y s (hinner s hs)) hsn
        have hqm := mul_le_mul_of_nonneg_left (gss y s (hinner s hs)) aaY
        have hcoef : 1 + (s - sigma) * A - 2 * lambda ≤ 0 := by
          dsimp only [lambda]
          nlinarith only [mul_le_mul_of_nonneg_right ojY hA, mul_nonneg hA hH]
        have bl4 := mul_nonpos_of_nonpos_of_nonneg hcoef (aam y s)
        have a9Y := mul_nonneg hsn (alb y s)
        have boc := mul_le_mul_of_nonneg_right ojY hG
        simp only [zero_mul, add_zero]
        change V y s ≤ am2 F c s (fun z => Q z s) y + D
        rw [b0x y s (hinner s hs)]
        dsimp only [V, D]
        nlinarith only [hbm, hqm, bl4, a9Y, boc])
      (fun y => by
        dsimp only [Q]
        simp only [sub_self, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left (kq sigma (hclosed sigma ⟨le_rfl, oO.2.le⟩) y)
          aaY)
    have h := acM x t ⟨oO.2.le, le_rfl⟩
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    have hnon := mul_nonneg aaY (hq x t)
    change (t - sigma) * beta x t + lambda * q x t ≤ lambda * R + D * (t - sigma) at h
    linarith only [h, hnon]
  have ae3 : ∀ᶠ sigma in 𝓝[>] a,
      (t - sigma) * beta x t ≤ lambda * R + D * (t - sigma) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with sigma oO
    exact bql sigma oO
  have hleft : Tendsto (fun sigma => (t - sigma) * beta x t) (𝓝[>] a)
      (𝓝 ((t - a) * beta x t)) :=
    (show Continuous (fun sigma : ℝ => (t - sigma) * beta x t) by fun_prop).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun sigma => lambda * R + D * (t - sigma)) (𝓝[>] a)
      (𝓝 (lambda * R + D * (t - a))) :=
    (show Continuous (fun sigma : ℝ => lambda * R + D * (t - sigma)) by
      fun_prop).continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds
  have abE := le_of_tendsto_of_tendsto hleft hright ae3
  calc
    beta x t ≤ (lambda * R + D * (t - a)) / (t - a) :=
      (le_div_iff₀ (sub_pos.mpr ht.1)).mpr (by simpa only [mul_comm] using abE)
    _ = lambda * R / (t - a) + D := by
      rw [add_div, mul_div_cancel_right₀ D (sub_pos.mpr ht.1).ne']
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set PoincareMT.amv
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem ohH (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {K : Set (W × W)} (hK : IsCompact K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (w : S) {tau : ℝ} (kB : 0 < tau) (cPP : tau < b - a) :
    let jet := fun (u : S) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x))
    (∀ x, jet w x ∈ K) →
    (∀ x, awC F ρ a (jet w x).1 (jet w x).2 = 1) →
    ∃ O : Set (ℝ × S), IsOpen O ∧ (0, w) ∈ O ∧
      (∀ z ∈ O, z.1 < tau ∧ ∀ x, (jet z.2 x).1 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet z.2 x).1 (jet z.2 x).2 ≠ 0) ∧
      ∃ (G : ℝ × S → lp (fun _ : ℤ => ℂ) 2) (Q : ℝ × S → S),
        ContDiff ℝ 1 G ∧ ContDiff ℝ 1 Q ∧ G (0, w) = 0 ∧
        (∀ R : ℝ, 0 ≤ R → ∃ KG KQ : NNReal, ∀ t u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
          ‖G (t, u) - G (t, v)‖ ≤ KG * ‖u - v‖ ∧
          ‖Q (t, u) - Q (t, v)‖ ≤ KQ * ‖u - v‖) ∧
        (∀ t u, 0 ≤ t → (t, u) ∈ O → ∀ x,
          aAw (L := L) 0 0 (by omega) (G (t, u)) x =
            ((1 - awC F ρ (a + t) (jet u x).1 (jet u x).2 : ℝ) : ℂ) ∧
          ∀ i, aAw (L := L) 0 0 (by omega)
              (aDm.symm (aC4 ℝ (Q (t, u)) i)) x =
            (aHn F e ρ (a + t) (jet u x).1 (jet u x).2 i : ℂ)) ∧
        ∀ k : ℕ, ∃ (Gk : ℝ × S → lp (fun _ : ℤ => ℂ) 2) (Qk : ℝ × S → S),
          ContDiff ℝ k Gk ∧ ContDiff ℝ k Qk ∧
          ∀ t u, 0 ≤ t → (t, u) ∈ O → G (t, u) = Gk (t, u) ∧ Q (t, u) = Qk (t, u) := by
  classical
  dsimp only
  intro nQ hunit
  let jet := fun (u : S) (x : AddCircle L) =>
    (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x))
  obtain ⟨K', hK', hKK', hZy⟩ :=
    exists_compact_between hK (fcN F hU hρ) hsub
  let E : (ι → ℝ) ≃L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let D0 : S →L[ℝ] C(AddCircle L, W) :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 0 (by omega))
  let D1 : S →L[ℝ] C(AddCircle L, W) :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 1 (by omega))
  let D : S → C(AddCircle L, W × W) := fun u => (D0 u).prodMk (D1 u)
  have hD : Continuous D := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_eval.comp ((D0.continuous.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_eval.comp ((D1.continuous.comp continuous_fst).prodMk continuous_snd))
  let H : ℝ × S → C(AddCircle L, ℝ × (W × W)) := fun z =>
    (ContinuousMap.const (AddCircle L) z.1).prodMk (D z.2)
  have hH : Continuous H := ContinuousMap.continuous_prodMk_const.comp
    (continuous_fst.prodMk (hD.comp continuous_snd))
  let O : Set (ℝ × S) := {z | ∀ x, (z.1, jet z.2 x) ∈ Iio tau ×ˢ interior K'}
  have hO : IsOpen O := by
    have heq : O = H ⁻¹' {f : C(AddCircle L, ℝ × (W × W)) |
        MapsTo f univ (Iio tau ×ˢ interior K')} := by
      ext z
      exact ⟨fun hz x _ => hz x, fun hz x => hz (mem_univ x)⟩
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
      (isOpen_Iio.prod isOpen_interior)).preimage hH
  have hw : (0, w) ∈ O := fun x => ⟨kB, hKK' (nQ x)⟩
  have a6w (t : ℝ) (u : S) (ht : 0 ≤ t) (hu : (t, u) ∈ O) (x : AddCircle L) :
      (t, jet u x) ∈ Icc 0 tau ×ˢ K' :=
    ⟨⟨ht, (hu x).1.le⟩, interior_subset (hu x).2⟩
  obtain ⟨O1, _hO1, hK1, _hO1U, G, Q, hG, hQ, aWj, zO⟩ :=
    tI5 (L := L) F he hU hρ hK' hZy kB.le cPP
  have jql (t : ℝ) (u : S) (ht : 0 ≤ t) (hu : (t, u) ∈ O) (x : AddCircle L) :=
    aWj t u x (hK1 (a6w t u ht hu x)) ht
  have aoQ : G (0, w) = 0 := by
    apply c9e (L := L)
    apply ContinuousMap.ext
    intro x
    rw [map_zero, ContinuousMap.zero_apply]
    simpa only [add_zero, hunit x, sub_self, Complex.ofReal_zero] using
      (jql 0 w le_rfl hw x).1
  refine ⟨O, hO, hw, ?_, G, Q, hG, hQ, aoQ, zO, jql, ?_⟩
  · intro z hz
    exact ⟨(hz 0).1, fun x => hZy (interior_subset (hz x).2)⟩
  · intro k
    obtain ⟨Ok, _hOk, hKk, _hOkU, Gk, Qk, hGk, hQk, oh0⟩ :=
      tI6 (L := L) F he hU hρ hK' hZy k kB.le cPP
    refine ⟨Gk, Qk, hGk, hQk, ?_⟩
    intro t u ht hu
    constructor
    · apply c9e (L := L)
      apply ContinuousMap.ext
      intro x
      exact (jql t u ht hu x).1.trans
        (oh0 t u x (hKk (a6w t u ht hu x)) ht).1.symm
    · apply (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).injective
      funext i
      apply aDm.symm.injective
      apply c9e (L := L)
      apply ContinuousMap.ext
      intro x
      exact ((jql t u ht hu x).2 i).trans
        ((oh0 t u x (hKk (a6w t u ht hu x)) ht).2 i).symm
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
theorem tEI
    (F : bY n M (Icc a b)) (ha : a ∈ Icc a b)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {f : ℝ → W} (hf : ContDiff ℝ 2 f) (hfp : Function.Periodic f L)
    (fn : ℕ → ℝ → W) (hfn : ∀ j, ContDiff ℝ 2 (fn j))
    (tEJ : ∀ j, Function.Periodic (fn j) L)
    (dOI : ∀ x, f x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f x) (deriv f x) ≠ 0)
    (ofN : ∀ j x, fn j x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (fn j x) (deriv (fn j) x) ≠ 0)
    (ofO : ∀ j x, fn j x = e (ρ (fn j x)))
    (hconv : ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x,
      ‖fn j x - f x‖ < eps ∧ ‖deriv (fn j) x - deriv f x‖ < eps ∧
        ‖deriv (deriv (fn j)) x - deriv (deriv f) x‖ < eps) :
    let κ := L / c9
    ∃ (Hn : ℕ → C(AddCircle c9, W)) (h0 : C(AddCircle c9, W)),
      Tendsto Hn atTop (𝓝 h0) ∧
      (∀ j (x : ℝ), Hn j (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (fn j (κ * x)))
          (adK F (fun y (_ : ℝ) => ρ (fn j (κ * y))) a x)) ∧
      ∀ x : ℝ, h0 (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (f (κ * x)))
          (adK F (fun y (_ : ℝ) => ρ (f (κ * y))) a x) := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  let κ := L / c9
  have hκ : 0 < κ := div_pos (Fact.out : 0 < L) (Fact.out : 0 < c9)
  have dMJ (x : ℝ) : Tendsto (fun j => fn j x) atTop (𝓝 (f x)) := by
    apply Metric.tendsto_atTop.mpr
    intro eps oQ
    obtain ⟨N, hN⟩ := hconv eps oQ
    exact ⟨N, fun j hj => by simpa only [dist_eq_norm] using (hN j hj x).1⟩
  have kXW (x : ℝ) : f x = e (ρ (f x)) := by
    have hmap : ContinuousAt (fun z : W => e (ρ z)) (f x) :=
      he.continuous.continuousAt.comp
        ((hρ.contMDiffAt (hU.mem_nhds (dOI x).1)).continuousAt)
    have hpost := hmap.tendsto.comp (dMJ x)
    have heq : (fun j => e (ρ (fn j x))) = fun j => fn j x :=
      funext fun j => (ofO j x).symm
    rw [Function.comp_def, heq] at hpost
    exact tendsto_nhds_unique (dMJ x) hpost
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let α := fun z : W × W => awC F ρ a z.1 z.2
  let β := fun z : W × W => aHn F e ρ a z.1 z.2
  let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
    (fderiv ℝ α z).comp (ContinuousLinearMap.inr ℝ W W)
  let η := fun z : W × W => fderiv ℝ α z (z.2, 0) / 2
  let C : W × W → W →L[ℝ] W :=
    fun z => α z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
  let d : W × W → W := fun z => β z + η z • z.2
  obtain ⟨_hLam, _hη, hC, hd, oA⟩ :=
    gq4 F he hU heU hρ hρe ha
  let D : Set ((W × W) × W) := {z | z.1 ∈ Ω}
  let dQ : (W × W) × W → W := fun z => C z.1 z.2 + d z.1
  have aaV : ContinuousOn dQ D :=
    ((hC.comp continuous_fst.continuousOn (fun _ hz => hz)).clm_apply
      continuousOn_snd).add (hd.comp continuous_fst.continuousOn (fun _ hz => hz))
  let hW5 (g : ℝ → W) (hg : ContDiff ℝ 2 g) (hp : Function.Periodic g L) :
      C(AddCircle L, (W × W) × W) := by
    have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv' (n := 1)
    have hp1 := hp.a2J (hg.differentiable (by norm_num))
    have hp2 := hp1.a2J (hg1.differentiable (by norm_num))
    have hper : Function.Periodic (fun x => ((g x, deriv g x), deriv (deriv g) x)) L := by
      intro x
      simp only [hp x, hp1 x, hp2 x]
    exact ⟨hper.lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
        ((hg.continuous.prodMk hg1.continuous).prodMk hg1.continuous_deriv_one)⟩
  let J0 := hW5 f hf hfp
  let J := fun j => hW5 (fn j) (hfn j) (tEJ j)
  have hJ : Tendsto J atTop (𝓝 J0) := by
    apply Metric.tendsto_atTop.mpr
    intro eps oQ
    obtain ⟨N, hN⟩ := hconv (eps / 2) (by positivity)
    refine ⟨N, fun j hj => ?_⟩
    have hnorm : ‖J j - J0‖ ≤ eps / 2 := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      change max (max ‖fn j x - f x‖ ‖deriv (fn j) x - deriv f x‖)
        ‖deriv (deriv (fn j)) x - deriv (deriv f) x‖ ≤ eps / 2
      exact max_le (max_le (hN j hj x).1.le (hN j hj x).2.1.le) (hN j hj x).2.2.le
    simpa only [dist_eq_norm] using hnorm.trans_lt (by linarith)
  have b0o (j : ℕ) (z : AddCircle L) : J j z ∈ D := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ofN j x
  have kXX (z : AddCircle L) : J0 z ∈ D := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact dOI x
  let J' (j : ℕ) : C(AddCircle L, D) :=
    ⟨fun z => ⟨J j z, b0o j z⟩, (J j).continuous.subtype_mk _⟩
  let J0' : C(AddCircle L, D) :=
    ⟨fun z => ⟨J0 z, kXX z⟩, J0.continuous.subtype_mk _⟩
  let inc : C(D, (W × W) × W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hJ' : Tendsto J' atTop (𝓝 J0') := by
    apply (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    exact hJ
  let kXY : C(D, W) := ⟨fun z => dQ z, continuousOn_iff_continuous_domRestrict.mp aaV⟩
  let G := fun j => kXY.comp (J' j)
  let g0 := kXY.comp J0'
  have hG : Tendsto G atTop (𝓝 g0) :=
    (kXY.continuous_postcomp.tendsto J0').comp hJ'
  let d5p := AddCircle.homeomorphAddCircle c9 L
    (Fact.out : 0 < c9).ne' (Fact.out : 0 < L).ne'
  let scale : C(AddCircle c9, AddCircle L) := ⟨d5p, d5p.continuous⟩
  have jg (x : ℝ) : scale (x : AddCircle c9) = ((κ * x : ℝ) : AddCircle L) := by
    change ((x * (c9⁻¹ * L) : ℝ) : AddCircle L) = _
    congr 1
    dsimp only [κ]
    ring
  have ad5 (g : ℝ → W) (hg : ContDiff ℝ 2 g)
      (anG : ∀ x, g x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (g x) (deriv g x) ≠ 0)
      (nT : ∀ x, g x = e (ρ (g x))) (x : ℝ) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (g (κ * x)))
          (adK F (fun y (_ : ℝ) => ρ (g (κ * y))) a x) =
        dQ ((g (κ * x), deriv g (κ * x)), deriv (deriv g) (κ * x)) := by
    let c := fun y (_ : ℝ) => ρ (g y)
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => c y a) :=
      (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
        hg.contMDiff (fun y => (anG y).1)
    have abx (y : ℝ) : jV (n := n) (fun z => c z a) y =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (g y) (deriv g y) := by
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ g) y) 1 = _
      erw [mfderiv_comp y
        ((hρ.contMDiffAt (hU.mem_nhds (anG y).1)).mdifferentiableAt (by simp))
        ((hg.contMDiff y).mdifferentiableAt (by norm_num)),
        ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      rfl
    have ajq (y : ℝ) : jV (n := n) (fun z => c z a) y ≠ 0 := by
      rw [abx]
      exact (anG y).2
    have hS := b9M F c (t := a) hc ajq
    have hlin (y : ℝ) : HasDerivAt (fun z : ℝ => κ * z) κ y := by
      simpa +instances only [id_eq, mul_one] using! (hasDerivAt_id y).const_mul κ
    have kq := dOy F c (hc.mdifferentiable (by norm_num))
      (fun y => (hlin y).differentiableAt) (fun y => by rw [(hlin y).deriv]; exact hκ)
      ((hS (κ * x)).mdifferentiableAt (by norm_num)) (x := x)
    change mfderiv (𝓡 n) 𝓘(ℝ, W) e (c (κ * x) a)
        (adK F (fun y s => c (κ * y) s) a x) = _
    rw [kq]
    exact (oA g hg anG nT (κ * x)).2
  refine ⟨fun j => (G j).comp scale, g0.comp scale,
    (scale.continuous_precomp.tendsto g0).comp hG, ?_, ?_⟩
  · intro j x
    change G j (scale (x : AddCircle c9)) = _
    rw [jg]
    exact (ad5 (fn j) (hfn j) (ofN j) (ofO j) x).symm
  · intro x
    change g0 (scale (x : AddCircle c9)) = _
    rw [jg]
    exact (ad5 f hf dOI kXW x).symm
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [T2Space M] {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
theorem tEl
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : IsCompact (univ : Set M)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {K R J m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    (af6 : awg F K K K) (hm0 : 0 < m0) (hmV : m0 ≤ V0) :
    let _ : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    ∃ D E : ℝ, (0 ≤ D ∧ 0 ≤ E) ∧
      ∀ (c : ℝ → ℝ → M) (_hc : aeE F c) (v0 : ℝ), v0 ∈ Icc m0 V0 →
      (∀ x, oc F c a x = v0) →
      (∀ t ∈ Ioo a b, ∀ x, abB F c t x ≤ R) →
      (∀ t ∈ Ioo a b, ∀ x,
        (F.metric t).cV (c x t) (abb F c 1 t x) ≤
          J / Real.sqrt (t - a)) →
      ∀ h : ℝ → X,
      (∀ t ∈ Icc a b, ∀ x : ℝ, h t (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)) →
      ∀ t ∈ Icc a b,
        ‖h t - aJI ((v0 ^ 2)⁻¹ * (t - a)) (h a)‖ ≤
          D * (t - a) + E * Real.sqrt (t - a) := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  obtain ⟨A, B, C, ⟨hA, hB, hC⟩, boc⟩ :=
    tEm F hab hcompact he hK hR hJ
      af6 hm0 hmV
  let K1 := ∫ z : ℝ, ‖(-2 * z) * aKa 1 z‖
  let D := K1 * V0 * A + B
  let E := 2 * C
  have hK1 : 0 ≤ K1 := integral_nonneg fun _ => norm_nonneg _
  have hV0 : 0 < V0 := hm0.trans_le hmV
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨D, E, ⟨hD, hE⟩, ?_⟩
  intro c hc v0 hv0 awR bdD cr2 h hrep
  let H : ℝ → ℝ → W := fun t x =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)
  let ν := (v0 ^ 2)⁻¹
  let η : ℝ → ℝ → ℝ := fun t x => (oc F c t x ^ 2)⁻¹ - ν
  have epG : 0 < v0 := hm0.trans_le hv0.1
  have hν : 0 < ν := inv_pos.mpr (sq_pos_of_pos epG)
  have ayH := boc c hc v0 hv0 awR bdD cr2
  obtain ⟨h₀, h₁, h₂, aFr, hh₀, hh₁, hh₂, dOF,
    tEn, hval₁, hval₂, ofx, hx, hxx, htime⟩ :=
    jpx F c hab hc he
  have aap (t : ℝ) (ht : t ∈ Icc a b) : h t = h₀ t := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (hrep t ht x).trans (tEn t ht x).symm
  have hh : ContinuousOn h (Icc a b) := hh₀.congr aap
  have bxM (t : ℝ) (ht : t ∈ Ioo a b) : ContDiff ℝ 1 (η t) :=
    (((oY.c8U F c hc (Ioo_subset_Icc_self ht)).pow 2).inv
      (fun x => pow_ne_zero 2 (oY.aDl F c hc (Ioo_subset_Icc_self ht) x).ne')).sub
        contDiff_const
  have ofy (t : ℝ) (ht : t ∈ Ioo a b) : Function.Periodic (η t) c9 := by
    intro x
    dsimp only [η]
    rw [oY.czl F c hc (Ioo_subset_Icc_self ht) x]
  have tEo (t : ℝ) (ht : t ∈ Ioo a b) :
      Function.Periodic (deriv (η t)) c9 :=
    (ofy t ht).a2J ((bxM t ht).differentiable (by norm_num))
  let ηc : ℝ → C(AddCircle c9, ℝ) := fun t =>
    if ht : t ∈ Ioo a b then
      ⟨(ofy t ht).lift,
        (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
          (bxM t ht).continuous⟩
    else 0
  let η₁c : ℝ → C(AddCircle c9, ℝ) := fun t =>
    if ht : t ∈ Ioo a b then
      ⟨(tEo t ht).lift,
        (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
          (bxM t ht).continuous_deriv_one⟩
    else 0
  have hηc (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      ηc t (x : AddCircle c9) = η t x := by
    simp only [ηc, dif_pos ht]
    rfl
  have ofz (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      η₁c t (x : AddCircle c9) = deriv (η t) x := by
    simp only [η₁c, dif_pos ht]
    rfl
  let F₀ : ℝ → X := fun t => ηc t • h₁ t
  let F₁ : ℝ → X := fun t => η₁c t • h₁ t + ηc t • h₂ t
  let G : ℝ → X := fun t =>
    (aFr t - (ηc t + ContinuousMap.const _ ν) • h₂ t) - η₁c t • h₁ t
  have ofA (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      F₀ t (x : AddCircle c9) = η t x • deriv (H t) x := by
    change ηc t (x : AddCircle c9) • h₁ t (x : AddCircle c9) = _
    rw [hηc t ht x, hval₁ t ht x]
  have ofB (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      F₁ t (x : AddCircle c9) =
        deriv (η t) x • deriv (H t) x + η t x • iteratedDeriv 2 (H t) x := by
    change η₁c t (x : AddCircle c9) • h₁ t (x : AddCircle c9) +
      ηc t (x : AddCircle c9) • h₂ t (x : AddCircle c9) = _
    rw [ofz t ht x, hηc t ht x, hval₁ t ht x, hval₂ t ht x]
  have axV (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      G t (x : AddCircle c9) =
        (deriv (fun r => H r x) t - (oc F c t x ^ 2)⁻¹ • iteratedDeriv 2 (H t) x) -
          deriv (η t) x • deriv (H t) x := by
    change (aFr t (x : AddCircle c9) -
      (ηc t (x : AddCircle c9) + ν) • h₂ t (x : AddCircle c9)) -
        η₁c t (x : AddCircle c9) • h₁ t (x : AddCircle c9) = _
    rw [ofx t ht x, hηc t ht x, hval₂ t ht x, ofz t ht x, hval₁ t ht x]
    simp only [η, sub_add_cancel]
    rfl
  have bxg (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun y : ℝ => F₀ t (y : AddCircle c9))
        (F₁ t (x : AddCircle c9)) x := by
    rw [show (fun y : ℝ => F₀ t (y : AddCircle c9)) =
      (fun y => η t y • deriv (H t) y) from funext (ofA t ht), ofB t ht x]
    exact (ayH t ht x).1
  have aVp (t : ℝ) (ht : t ∈ Ioo a b) : aFr t - ν • h₂ t = F₁ t + G t := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change aFr t (x : AddCircle c9) - ν • h₂ t (x : AddCircle c9) =
      F₁ t (x : AddCircle c9) + G t (x : AddCircle c9)
    rw [ofx t ht x, hval₂ t ht x, ofB t ht x, axV t ht x]
    exact (ayH t ht x).2.1
  have bEy (t : ℝ) (ht : t ∈ Ioo a b) : ‖F₀ t‖ ≤ A * Real.sqrt (t - a) := by
    apply (ContinuousMap.norm_le (F₀ t) (mul_nonneg hA (Real.sqrt_nonneg _))).mpr
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [ofA t ht x]
    exact (ayH t ht x).2.2.1
  have buS (t : ℝ) (ht : t ∈ Ioo a b) : ‖G t‖ ≤ B + C / Real.sqrt (t - a) := by
    apply (ContinuousMap.norm_le (G t)
      (add_nonneg hB (div_nonneg hC (Real.sqrt_nonneg _)))).mpr
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [axV t ht x]
    exact (ayH t ht x).2.2.2
  have yT : Real.sqrt ν = v0⁻¹ := by
    dsimp only [ν]
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos epG]
  have hcoef : 2 * (K1 / (2 * Real.sqrt ν)) * A + B ≤ D := by
    calc
      _ = K1 * v0 * A + B := by
        rw [yT]
        field_simp
      _ ≤ D := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv0.2 hK1) hA) le_rfl
  have bql (τ σ : ℝ) (hτ : 0 < τ) (hτb : τ < b - a)
      (hσ : 0 < σ) (hστ : σ ≤ τ) :
      ‖h₀ (a + τ) - aJI (ν * (τ - σ)) (h₀ (a + σ))‖ ≤
        D * τ + E * Real.sqrt τ := by
    have hmap (r : ℝ) (hr : r ∈ Icc σ τ) : a + r ∈ Ioo a b := by
      constructor <;> linarith [hr.1, hr.2]
    have hc₀ : ContinuousOn (fun r => h₀ (a + r)) (Icc σ τ) :=
      hh₀.comp (continuous_const.add continuous_id).continuousOn
        (fun r hr => Ioo_subset_Icc_self (hmap r hr))
    have hc₁ : ContinuousOn (fun r => h₁ (a + r)) (Icc σ τ) :=
      hh₁.comp (continuous_const.add continuous_id).continuousOn hmap
    have hc₂ : ContinuousOn (fun r => h₂ (a + r)) (Icc σ τ) :=
      hh₂.comp (continuous_const.add continuous_id).continuousOn hmap
    have hct : ContinuousOn (fun r => aFr (a + r)) (Icc σ τ) :=
      dOF.comp (continuous_const.add continuous_id).continuousOn hmap
    have htd (r : ℝ) (hr : r ∈ Ioo σ τ) (x : ℝ) :
        HasDerivAt (fun s => h₀ (a + s) (x : AddCircle c9))
          (aFr (a + r) (x : AddCircle c9)) r := by
      simpa only [Function.comp_def, one_smul] using
        (htime (a + r) (hmap r (Ioo_subset_Icc_self hr)) x).scomp r
          ((hasDerivAt_id r).const_add a)
    have hbound := tEp hσ hστ hν hA hB hC
      (fun r => h₀ (a + r)) (fun r => h₁ (a + r)) (fun r => h₂ (a + r))
      (fun r => aFr (a + r)) (fun r => F₀ (a + r)) (fun r => F₁ (a + r))
      (fun r => G (a + r)) hc₀ hc₁ hc₂ hct
      (fun r hr => hx (a + r) (hmap r hr))
      (fun r hr => hxx (a + r) (hmap r hr)) htd
      (fun r hr => bxg (a + r) (hmap r (Ioo_subset_Icc_self hr)))
      (fun r hr => aVp (a + r) (hmap r (Ioo_subset_Icc_self hr)))
      (fun r hr => by
        simpa only [add_sub_cancel_left] using
          bEy (a + r) (hmap r (Ioo_subset_Icc_self hr)))
      (fun r hr => by
        simpa only [add_sub_cancel_left] using
          buS (a + r) (hmap r (Ioo_subset_Icc_self hr)))
    exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef hτ.le) le_rfl)
  have z5 (τ : ℝ) (hτ : 0 < τ) (hτb : τ < b - a) :
      ‖h₀ (a + τ) - aJI (ν * τ) (h₀ a)‖ ≤
        D * τ + E * Real.sqrt τ := by
    let σ : ℕ → ℝ := fun k => τ * (1 / ((k : ℝ) + 1))
    have a6u (k : ℕ) : 0 < σ k := by dsimp only [σ]; positivity
    have hστ (k : ℕ) : σ k ≤ τ := by
      dsimp only [σ]
      apply mul_le_of_le_one_right hτ.le
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have ofC : Tendsto σ atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ
    have dOG : Tendsto (fun k => a + σ k) atTop (𝓝[Icc a b] a) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa only [add_zero] using ofC.const_add a
      · exact ⟨by linarith [a6u k], by linarith [hστ k]⟩
    have abf : Tendsto (fun k => h₀ (a + σ k)) atTop (𝓝 (h₀ a)) :=
      (hh₀ a ⟨le_rfl, hab.le⟩).tendsto.comp dOG
    have dzc : Tendsto (fun k => ν * (τ - σ k)) atTop (𝓝 (ν * τ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub ofC).const_mul ν
    have alz := hV9.continuousAt.tendsto.comp
      (dzc.prodMk_nhds abf)
    exact le_of_tendsto' (tendsto_const_nhds.sub alz).norm
      (fun k => bql τ (σ k) hτ hτb (a6u k) (hστ k))
  have hinterior (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖h t - aJI (ν * (t - a)) (h a)‖ ≤
        D * (t - a) + E * Real.sqrt (t - a) := by
    rw [aap t (Ioo_subset_Icc_self ht), aap a ⟨le_rfl, hab.le⟩]
    simpa only [add_sub_cancel] using
      z5 (t - a) (sub_pos.mpr ht.1) (sub_lt_sub_right ht.2 a)
  have hleft : ContinuousOn (fun t =>
      ‖h t - aJI (ν * (t - a)) (h a)‖) (Icc a b) :=
    (hh.sub (hV9.comp_continuousOn
      (((continuous_const.mul (continuous_id.sub continuous_const)).prodMk
        continuous_const).continuousOn))).norm
  have hright : Continuous (fun t : ℝ => D * (t - a) + E * Real.sqrt (t - a)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).add
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)))
  intro t ht
  exact le_on_closure hinterior (by simpa only [closure_Ioo hab.ne] using hleft)
    hright.continuousOn (by simpa only [closure_Ioo hab.ne] using ht)
theorem tEq
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : IsCompact (univ : Set M)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {K R J m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    (af6 : awg F K K K) (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    {ofD : Set X} (z5 : IsCompact ofD) {ε : ℝ} (hε : 0 < ε) :
    let _ : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    ∃ d : ℝ, 0 < d ∧
      ∀ (c : ℝ → ℝ → M) (_hc : aeE F c) (v0 : ℝ), v0 ∈ Icc m0 V0 →
      (∀ x, oc F c a x = v0) →
      (∀ t ∈ Ioo a b, ∀ x, abB F c t x ≤ R) →
      (∀ t ∈ Ioo a b, ∀ x,
        (F.metric t).cV (c x t) (abb F c 1 t x) ≤
          J / Real.sqrt (t - a)) →
      ∀ h : ℝ → X,
      (∀ t ∈ Icc a b, ∀ x : ℝ, h t (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)) →
      h a ∈ ofD → ∀ t ∈ Icc a b, t - a < d → ‖h t - h a‖ < ε := by
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  obtain ⟨D, E, _, yJ⟩ := tEl
    F hab hcompact he hK hR hJ af6 hm0 hmV
  have fHS : Continuous (fun τ : ℝ => D * τ + E * Real.sqrt τ) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sqrt)
  have hzero : D * (0 : ℝ) + E * Real.sqrt 0 < ε / 2 := by
    simpa only [mul_zero, Real.sqrt_zero, add_zero] using half_pos hε
  obtain ⟨tEr, tEs, iJ⟩ := Metric.mem_nhds_iff.mp
    (fHS.continuousAt.eventually (isOpen_Iio.mem_nhds hzero))
  obtain ⟨kXS, tEt, alz⟩ :=
    tEu z5 (half_pos hε)
  let d := min tEr (kXS * m0 ^ 2)
  have hd : 0 < d := lt_min tEs (mul_pos tEt (sq_pos_of_pos hm0))
  refine ⟨d, hd, ?_⟩
  intro c hc v0 hv0 awR bdD cr2 h hrep tEv t ht htd
  have hτ : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have epG : 0 < v0 := hm0.trans_le hv0.1
  have zL : D * (t - a) + E * Real.sqrt (t - a) < ε / 2 :=
    iJ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ]
      exact htd.trans_le (min_le_left _ _))
  have hsq : m0 ^ 2 ≤ v0 ^ 2 := by nlinarith [hv0.1]
  have dzc : |(v0 ^ 2)⁻¹ * (t - a)| < kXS := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hτ)]
    calc
      (v0 ^ 2)⁻¹ * (t - a) = (t - a) / v0 ^ 2 := by ring
      _ ≤ (t - a) / m0 ^ 2 := div_le_div_of_nonneg_left hτ (sq_pos_of_pos hm0) hsq
      _ < kXS := (div_lt_iff₀ (sq_pos_of_pos hm0)).mpr
        (htd.trans_le (min_le_right _ _))
  have ae0h := alz ((v0 ^ 2)⁻¹ * (t - a)) dzc (h a) tEv
  have ae0i := yJ c hc v0 hv0 awR bdD cr2 h hrep t ht
  have adp := norm_add_le
    (h t - aJI ((v0 ^ 2)⁻¹ * (t - a)) (h a))
    (aJI ((v0 ^ 2)⁻¹ * (t - a)) (h a) - h a)
  rw [sub_add_sub_cancel] at adp
  exact adp.trans_lt (by linarith)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ogK
    (F : bY n M (Icc a b))
    (hcompact : Qm (univ : Set M))
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (c : ℕ → ℝ → ℝ → M)
    (hc : ∀ j, bxP F (c j) (Icc a T))
    {R0 : ℝ} (hR0 : 0 ≤ R0)
    (oC : ∀ j x, abB F (c j) a x ≤ R0) :
    ∃ delta : ℝ, 0 < delta ∧ a + 2 * delta ≤ T ∧
      2 * delta ≤ 1 ∧ ∃ R J : ℝ, 0 ≤ R ∧ 0 ≤ J ∧
        (∀ j t, t ∈ Icc a (a + 2 * delta) → ∀ x,
          abB F (c j) t x ≤ R) ∧
        (∀ j t, t ∈ Ioc a (a + delta) → ∀ x,
          (F.metric t).cV (c j x t)
            (abb F (c j) 1 t x) ≤ J / Real.sqrt (t - a)) := by
  obtain ⟨K0, K1, K2, ⟨h0, h1, h2⟩, af6⟩ := oY.jqo F hcompact
  let Q := R0 + 1
  let A := 2 + aPK K0 K1 K2
  have hQ : 0 < Q := by dsimp only [Q]; linarith only [hR0]
  have hC : 0 ≤ aPK K0 K1 K2 := by unfold aPK; positivity
  have hA : 0 < A := by dsimp only [A]; linarith only [hC]
  let delta := min ((T - a) / 2) (min (1 / 2) (1 / (4 * A * Q)))
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min (div_pos (sub_pos.mpr haT) (by norm_num))
      (lt_min (by norm_num) (one_div_pos.mpr (by positivity)))
  have csb : delta ≤ (T - a) / 2 := min_le_left _ _
  have b9Q : delta ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have aGb : delta ≤ 1 / (4 * A * Q) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hT : a + 2 * delta ≤ T := by linarith only [csb]
  have hone : 2 * delta ≤ 1 := by linarith only [b9Q]
  have tO : A * Q * ((a + 2 * delta) - a) ≤ 1 / 2 := by
    have hmul := (le_div_iff₀ (show 0 < 4 * A * Q by positivity)).mp aGb
    nlinarith only [hmul]
  have haD : a < a + 2 * delta := by linarith only [hdelta]
  have hsubT : Icc a (a + 2 * delta) ⊆ Icc a T := Icc_subset_Icc_right hT
  have fH8 : Icc a (a + 2 * delta) ⊆ Icc a b :=
    Icc_subset_Icc_right (hT.trans hTb)
  let F' := bkh F a (a + 2 * delta) fH8 haD
  have hc' (j : ℕ) : aeE F' (c j) :=
    bLl (hc j) a (a + 2 * delta) hsubT haD
  have eLE : awg F' K0 K1 K2 :=
    dlF af6 a (a + 2 * delta) fH8 haD
  have hcap (j : ℕ) (t : ℝ) (ht : t ∈ Icc a (a + 2 * delta)) (x : ℝ) :
      abB F (c j) t x ≤ 2 * Q := by
    have hE := oY.fIs F' (c j) (hc' j) h0 h1 h2 eLE
    have z5 (y : ℝ) : abB F' (c j) a y + 1 ≤ Q := by
      change abB F (c j) a y + 1 ≤ R0 + 1
      linarith only [oC j y]
    have hbar := tJu F' (c j) (hc' j)
      h0 h1 h2 hE hQ tO z5 x t ht
    have hbound := hbar.1.trans hbar.2
    change abB F (c j) t x + 1 ≤ 2 * Q at hbound
    linarith only [hbound]
  have hR : 0 ≤ 2 * Q := by positivity
  obtain ⟨C0, hC0, nQ⟩ := kYk F' hcompact hR
  refine ⟨delta, hdelta, hT, hone, 2 * Q, Real.sqrt C0, hR,
    Real.sqrt_nonneg _, hcap, ?_⟩
  intro j t ht x
  have ht' : t ∈ Ioo a (a + 2 * delta) :=
    ⟨ht.1, by linarith only [ht.2, hdelta]⟩
  have htime : t - a ≤ 1 := by linarith only [ht.2, hone, hdelta]
  have hbound := nQ (c j) (hc' j)
    (fun s hs y => hcap j s (Ioo_subset_Icc_self hs) y) x t ht' htime
  change Real.sqrt (aiN F' (c j) 1 t x) ≤
    Real.sqrt C0 / Real.sqrt (t - a)
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_div hC0 _)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem jpR [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qm (univ : Set M))
    {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) (hi : bom F c J)
    {tau s : ℝ} (hat : a < tau) (hts : tau < s) (abC : Icc tau s ⊆ J) :
    ∃ (phi : ℝ → ℝ) (d : ℝ → ℝ → M),
      Qh ℝ 2 phi ∧ Function.Bijective phi ∧
      (∀ x, 0 < deriv phi x) ∧
      (∀ x, phi (x + c9) = phi x + c9) ∧
      bxP F d (Icc tau s) ∧
      (∀ t ∈ Icc tau s, Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => d x t)) ∧
      ∀ t ∈ Icc tau s, ∀ x, c x t = d (phi x) t := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Nonempty M := ⟨c 0 tau⟩
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  have kB : tau ∈ J := abC ⟨le_rfl, hts.le⟩
  obtain ⟨_hell, phi, _hformula, jw, aad, _hzero, hpos, ck6,
    hshift, c9c, _hperiod, _hregular, _himm, axB, _hprincipal⟩ :=
    grb F (fun x => c x tau) tau
      (hc.periodic tau kB) (hc.wA_regular tau kB) (hc.immersed tau kB)
  let d := fun x t => c (phi.symm x) t
  change ∀ x, oc F d tau x = _ at axB
  obtain ⟨_Q, _hQvalue, _hQ, sO, qO⟩ :=
    jpY F hc hi hat hts abC
      aad ck6 c9c axB he hU heU hρ hρe
  have hd : akG F d (Icc tau s) :=
    bsM (epL F hc aad ck6 c9c) abC
  have hsmooth : bxP F d (Icc tau s) :=
    jpM F hts hd he hU heU hρ hρe
      (fun t ht => (he.comp (sO t (Ioo_subset_Icc_self ht))).contDiff)
      (fun k => (qO k).mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
  refine ⟨phi, d, jw, phi.bijective, hpos, hshift, hsmooth, sO, ?_⟩
  intro t _ht x
  change c x t = c (phi.symm (phi x)) t
  rw [phi.symm_apply_apply]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem og8
    [T2Space M] (F : bY n M (Icc a b)) {T : ℝ} (_haT : a < T)
    {c : ℝ → ℝ → M} (hc : akG F c (Icc a T))
    {e : M → W} (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qf 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (ag1 : ∀ i t, a < t → t ≤ T →
      Qj 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x t, abb F c i t x⟩ : Qi (𝓡 n) M)))
    (hclosed : ∀ tau s, a < tau → tau ≤ s → s ≤ T → ∀ i,
      Qe (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : Qi (𝓡 n) M))
        (univ ×ˢ Icc tau s))
    (oM : ∀ tau t, a < tau → tau ≤ t → t ≤ T → ∀ x,
      oc F c t x = oc F c tau x * Real.exp
        (-∫ u in tau..t, ajm F c u x + abB F c u x)) :
    bom F c (Icc a T) := by
  have aiA (tau s : ℝ) (hat : a < tau) (hts : tau < s) (hsT : s ≤ T) :
      ∃ (phi : ℝ ≃ₜ ℝ) (d : ℝ → ℝ → M), Qh ℝ 2 (phi : ℝ → ℝ) ∧
        (∀ x, 0 < deriv phi x) ∧ (∀ x t, d (phi x) t = c x t) ∧
        bxP F d (Icc tau s) := by
    have abC : Icc tau s ⊆ Icc a T :=
      fun _ ht => ⟨hat.le.trans ht.1, ht.2.trans hsT⟩
    have kB : tau ∈ Icc a T := abC ⟨le_rfl, hts.le⟩
    obtain ⟨_hell, phi, _hformula, jw, aad, _hzero, hpos, ck6,
      _hshift, c9c, _hperiod, _hregular, _himm, axB, _hprincipal⟩ :=
      grb F (fun x => c x tau) tau
        (hc.periodic tau kB) (hc.wA_regular tau kB) (hc.immersed tau kB)
    let psi : ℝ → ℝ := phi.symm
    let d := fun x t => c (psi x) t
    let q := fun x t => e (d x t)
    let v := fun x t => oc F d t x
    let K := fun (i : ℕ) (t x : ℝ) => match i with
      | 0 => afv F c t x
      | i + 1 => abb F c i t x
    let R : ℕ → ℝ → ℝ → W :=
      fun i x t => mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t) (K i t (psi x))
    let A : (ℝ × W) × (W × W) → ℝ := fun z =>
      (F.connection z.1.1).e4 (ρ z.1.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1) +
        (F.metric z.1.1).inner (ρ z.1.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
    let B : (ℝ × W) × (W × W) → W := fun z =>
      auE (F.connection z.1.1) e (ρ z.1.2)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
    let L : ℝ × ℝ → ℝ × ℝ := fun z => (psi z.1, z.2)
    have hL : Ql L := (aad.continuous.comp continuous_fst).prodMk continuous_snd
    have hLJ : MapsTo L (univ ×ˢ Icc tau s) (univ ×ˢ Icc a T) :=
      fun _ hz => ⟨mem_univ _, abC hz.2⟩
    have hLS : MapsTo L (univ ×ˢ Icc tau s) (univ ×ˢ Icc tau s) :=
      fun _ hz => ⟨mem_univ _, hz.2⟩
    have z4 := b9I hc he
    have hq : Qe (fun z : ℝ × ℝ => q z.1 z.2) (univ ×ˢ Icc tau s) :=
      z4.2.2.1.comp hL.continuousOn hLJ
    have d5x : Qe (fun z : ℝ × ℝ => oc F c z.2 (psi z.1))
        (univ ×ˢ Icc tau s) :=
      (jpK F hc).1.comp hL.continuousOn hLJ
    have alA (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) : 0 < oc F c t x :=
      Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hc.immersed t (abC ht) x))
    have c9d (x : ℝ) : Qu psi (deriv psi x) x :=
      (aad.differentiable (by norm_num) x).hasDerivAt
    have epM (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
        v x t = deriv psi x * oc F c t (psi x) :=
      cr5 F c ((hc.wA_regular t (abC ht)).mdifferentiable
        (by norm_num) (psi x)) (c9d x) (ck6 x).le
    have hpush : Ql (fun p : Qi (𝓡 n) M =>
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).continuous.comp
        (he.continuous_tangentMap (by simp))
    have hR : ∀ i, Qe (fun z : ℝ × ℝ => R i z.1 z.2)
        (univ ×ˢ Icc tau s) := by
      intro i
      cases i with
      | zero =>
        have fO := z4.2.2.2.1.comp hL.continuousOn hLJ
        have hnorm := (d5x.inv₀ (fun z hz => (alA z.2 hz.2 (psi z.1)).ne')).smul fO
        apply hnorm.congr
        intro z hz
        change mfderiv (𝓡 n) 𝓘(ℝ, W) e (c (psi z.1) z.2)
            ((oc F c z.2 (psi z.1))⁻¹ •
              jV (n := n) (fun y => c y z.2) (psi z.1)) =
          (oc F c z.2 (psi z.1))⁻¹ • deriv (fun y => e (c y z.2)) (psi z.1)
        rw [map_smul, (z4.2.1 z.2 (abC hz.2) (psi z.1)).deriv]
      | succ i =>
        exact (hpush.comp_continuousOn (hclosed tau s hat hts.le hsT i)).comp
          hL.continuousOn hLS
    have hleft := (boq he hU heU hρ hρe).2.2
    have a2K (i : ℕ) (t x : ℝ) : B ((t, q x t), (R 0 x t, R i x t)) =
        auE (F.connection t) e (d x t) (K 0 t (psi x)) (K i t (psi x)) := by
      dsimp only [B, q, R]
      erw [hleft (d x t) (K 0 t (psi x)), hleft (d x t) (K i t (psi x)), hρe (d x t)]
    have aev (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
        jV (n := n) (fun y => c y t) x = oc F c t x • K 0 t x := by
      symm
      change oc F c t x • ((oc F c t x)⁻¹ •
        jV (n := n) (fun y => c y t) x) = _
      rw [smul_smul, mul_inv_cancel₀ (alA t ht x).ne', one_smul]
    have cG7 (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
        Qu (fun y => q y t) (v x t • R 0 x t) x := by
      have hd := (z4.2.1 t (abC ht) (psi x)).scomp x (c9d x)
      apply hd.congr_deriv
      change deriv psi x • (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c (psi x) t)
        (jV (n := n) (fun y => c y t) (psi x))) = v x t • R 0 x t
      rw [aev t ht (psi x), map_smul, smul_smul, ← epM t ht x]
    have fIi (i : ℕ) (t x : ℝ) : K (i + 1) t x =
        (oc F c t x)⁻¹ • adf (F.connection t)
          (fun y => c y t) (K i t) x := by
      cases i <;> rfl
    have kYZ (i : ℕ) (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
        adf (F.connection t) (fun y => c y t) (K i t) x =
          oc F c t x • K (i + 1) t x := by
      rw [fIi, smul_smul, mul_inv_cancel₀ (alA t ht x).ne', one_smul]
    have hKi (i : ℕ) (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
        Qq 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
          (fun y => (⟨c y t, K i t y⟩ : Qi (𝓡 n) M)) x := by
      cases i with
      | zero =>
        exact b9M F c (hc.wA_regular t (abC ht))
          (hc.immersed t (abC ht)) x
      | succ i => exact ag1 i t (hat.trans_le ht.1) (ht.2.trans hsT) x
    have jg (t : ℝ) (p : M) (X Y : Qg (𝓡 n) p) (r : ℝ) :
        auE (F.connection t) e p (r • X) Y =
          r • auE (F.connection t) e p X Y := by
      ext i
      have hei : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => e q i) :=
        (EuclideanSpace.proj i).contDiff.contMDiff.comp he
      obtain ⟨D, hD⟩ := (M04.cG3 (F.connection t) hei).1 p
      have hrep (v w : Qg (𝓡 n) p) :
          (F.connection t).k8 (fun q => e q i) p v w = D ![v, w] := hD ![v, w]
      change (F.connection t).k8 (fun q => e q i) p (r • X) Y =
        r * (F.connection t).k8 (fun q => e q i) p X Y
      rw [hrep, hrep]
      simpa only [Matrix.vecCons, smul_eq_mul] using D.cons_smul ![Y] r X
    have fH1 (i : ℕ) (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
        Qu (fun y => R i y t)
          (v x t • (B ((t, q x t), (R 0 x t, R i x t)) + R (i + 1) x t)) x := by
      have hYG : Qq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 psi x :=
        (aad.of_le (by norm_num)).contMDiff.contMDiffAt
      have hd : Qq 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun y => d y t) x :=
        (((hc.wA_regular t (abC ht)).comp aad.contMDiff).of_le (by norm_num)) x
      have hY : Qq 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
          (fun y => (⟨d y t, K i t (psi y)⟩ : Qi (𝓡 n) M)) x :=
        (hKi i t ht (psi x)).comp x hYG
      have abx : jV (n := n) (fun y => d y t) x = v x t • K 0 t (psi x) := by
        rw [b47
          ((hc.wA_regular t (abC ht)).mdifferentiable (by norm_num) (psi x))
          (c9d x), aev t ht (psi x), smul_smul, ← epM t ht x]
      have hcov : adf (F.connection t)
          (fun y => d y t) (fun y => K i t (psi y)) x = v x t • K (i + 1) t (psi x) := by
        rw [pullback_comp (F.connection t)
          ((hKi i t ht (psi x)).mdifferentiableAt (by norm_num)) (c9d x),
          kYZ i t ht (psi x), smul_smul, ← epM t ht x]
      have hp := hS8
        (F.connection t) he hd (fun y => K i t (psi y)) hY
      apply hp.congr_deriv
      change HAdd.hAdd (α := W) (β := W) (γ := W)
        (auE (F.connection t) e (d x t)
          (jV (n := n) (fun y => d y t) x) (K i t (psi x)))
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t)
          (adf (F.connection t)
            (fun y => d y t) (fun y => K i t (psi y)) x)) =
        v x t • (B ((t, q x t), (R 0 x t, R i x t)) + R (i + 1) x t)
      rw [abx, hcov, jg, map_smul, smul_add, a2K]
    have htime : Icc tau s ⊆ Icc a b := abC.trans hc.aIH
    have awc := jpD F hU hρ
    have d7 := (cG1 F hU hρ
      (contMDiff_const (c := (0 : ℝ)))).1
    have kY0 : Qh ℝ ∞
        (fun z : (ℝ × W) × (W × W) => (z.1, z.2.1)) := by fun_prop
    have kY1 : Qh ℝ ∞
        (fun z : (ℝ × W) × (W × W) => (z.1, z.2.2)) := by fun_prop
    have hYJ := awc.comp (s := (Icc tau s ×ˢ U) ×ˢ univ)
      kY0.contDiffOn (fun z hz => ⟨⟨htime hz.1.1, hz.1.2⟩, mem_univ _⟩)
    have hYM := d7.comp (s := (Icc tau s ×ˢ U) ×ˢ univ)
      kY1.contDiffOn (fun z hz => ⟨⟨htime hz.1.1, hz.1.2⟩, mem_univ _⟩)
    have hA : Qp ℝ ∞ A ((Icc tau s ×ˢ U) ×ˢ univ) := hYJ.add hYM
    have hB : Qp ℝ ∞ B ((Icc tau s ×ˢ U) ×ˢ univ) :=
      (epD F he hU hρ).mono
        (fun z hz => ⟨⟨htime hz.1.1, hz.1.2⟩, hz.2⟩)
    have czs (t x : ℝ) : A ((t, q x t), (R 0 x t, R 1 x t)) =
        ajm F c t (psi x) + abB F c t (psi x) := by
      dsimp only [A, q, R]
      erw [hleft (d x t) (K 0 t (psi x)), hleft (d x t) (K 1 t (psi x)), hρe (d x t)]
      rfl
    let v0 := (∫ x in (0 : ℝ)..c9, oc F c tau x) / c9
    change ∀ x, v x tau = v0 at axB
    have kY2 (x : ℝ) (t : ℝ) (ht : t ∈ Icc tau s) :
        v x t = v0 * Real.exp (-∫ u in tau..t, A ((u, q x u), (R 0 x u, R 1 x u))) := by
      have hInt : (∫ u in tau..t, A ((u, q x u), (R 0 x u, R 1 x u))) =
          ∫ u in tau..t, ajm F c u (psi x) +
            abB F c u (psi x) := by
        apply intervalIntegral.integral_congr
        intro u _hu
        exact czs u x
      rw [hInt, ← axB x, epM t ht x, epM tau ⟨le_rfl, hts.le⟩ x,
        oM tau t hat ht.1 (ht.2.trans hsT) (psi x)]
      ring
    obtain ⟨Q, _V, _Rpath, dOR, _hVvalue, _hRvalue, hQ, _hV, _hRp⟩ :=
      og9 hts hU A B hA hB
        q v R v0 hq hR (fun x t _ => heU (mem_range_self (d x t))) kY2 cG7 fH1
    have sO (t : Icc tau s) : Qh ℝ ∞ (fun x => q x t) := by
      let ev : C(Icc tau s, W) →L[ℝ] W := ContinuousMap.evalCLM ℝ t
      have heval := ev.contDiff.comp hQ
      change ContDiff ℝ ∞ (fun x => Q x t) at heval
      have heq : (fun x => Q x t) = fun x => q x t := funext fun x => dOR x t
      rwa [heq] at heval
    have nQ (k : ℕ) (t : Icc tau s) :
        iteratedDeriv k (fun x => q x t) = fun x => iteratedDeriv k Q x t := by
      induction k with
      | zero =>
        simp only [iteratedDeriv_zero]
        exact funext (fun x => (dOR x t).symm)
      | succ k ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
        funext x
        have hqd := (hQ.differentiable_iteratedDeriv k
          (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) x).hasDerivAt
        exact ((ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt x hqd).deriv
    have qO (k : ℕ) : Qe
        (fun z : ℝ × ℝ => iteratedDeriv k (fun x => q x z.2) z.1)
        (univ ×ˢ Icc tau s) := by
      have arf : Ql (fun z : ℝ × ℝ => iteratedDeriv k Q z.1) :=
        (hQ.continuous_iteratedDeriv k
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).comp continuous_fst
      have bqd : Ql (fun z : ℝ × ℝ => projIcc tau s hts.le z.2) :=
        continuous_projIcc.comp continuous_snd
      have hcont := continuous_eval.comp (arf.prodMk bqd)
      apply hcont.continuousOn.congr
      intro z hz
      change iteratedDeriv k (fun x => q x z.2) z.1 =
        iteratedDeriv k Q z.1 (projIcc tau s hts.le z.2)
      rw [projIcc_of_mem _ hz.2]
      exact congrFun (nQ k ⟨z.2, hz.2⟩) z.1
    have hd : akG F d (Icc tau s) :=
      bsM (epL F hc aad ck6 c9c) abC
    have hsmooth : bxP F d (Icc tau s) :=
      jpM F hts hd he hU heU hρ hρe
        (fun t ht => sO ⟨t, Ioo_subset_Icc_self ht⟩)
        (fun k => (qO k).mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
    refine ⟨phi, d, jw, hpos, ?_, hsmooth⟩
    intro x t
    change c (phi.symm (phi x)) t = c x t
    rw [phi.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · intro i
    rw [interior_Icc]
    apply contMDiffOn_of_locally_contMDiffOn
    intro z hz
    obtain ⟨tau, hat, htt⟩ := exists_between hz.2.1
    obtain ⟨s, hts', hsT⟩ := exists_between hz.2.2
    have hts : tau < s := htt.trans hts'
    obtain ⟨phi, d, jw, hpos, heq, hd⟩ := aiA tau s hat hts hsT.le
    have cZv : (fun x t => d (phi x) t) = c := funext fun x => funext (heq x)
    let F' := bkh F tau s hd.1.aIH hts
    have hd' : aeE F' d := bLl hd tau s Subset.rfl hts
    have arT (q : ℝ → ℝ → M) (j : ℕ) (t x : ℝ) :
        abb F' q j t x = abb F q j t x := by
      induction j generalizing x with
      | zero => rfl
      | succ j ih =>
        change (oc F' q t x)⁻¹ • adf
            (F'.connection t) (fun y => q y t) (fun y => abb F' q j t y) x =
          (oc F q t x)⁻¹ • adf
            (F.connection t) (fun y => q y t) (fun y => abb F q j t y) x
        rw [show (fun y => abb F' q j t y) =
          (fun y => abb F q j t y) from funext ih]
        rfl
    have hmap : Qh ℝ 1 (fun y : ℝ × ℝ => (phi y.1, y.2)) :=
      ((jw.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd
    have hji := ((bsO F' d hd' i).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp (s := univ ×ˢ Ioo tau s)
      hmap.contMDiff.contMDiffOn (fun _ hy => ⟨mem_univ _, hy.2⟩)
    have adD : Qf 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun y : ℝ × ℝ =>
          (⟨c y.1 y.2, abb F c i y.2 y.1⟩ : Qi (𝓡 n) M))
        (univ ×ˢ Ioo tau s) := by
      apply hji.congr
      intro y hy
      apply Bundle.TotalSpace.ext (heq y.1 y.2).symm
      apply heq_of_eq
      have adx := oha F' d hd'
        (jw.differentiable (by norm_num)) hpos hy.2 i y.1
      rw [cZv, arT c i y.2 y.1] at adx
      exact adx
    refine ⟨univ ×ˢ Ioo tau s, isOpen_univ.prod isOpen_Ioo,
      ⟨mem_univ _, htt, hts'⟩, ?_⟩
    exact adD.mono inter_subset_right
  · intro tau s hat hts abC i
    have hsT : s ≤ T := (abC ⟨hts, le_rfl⟩).2
    exact hclosed tau s hat hts hsT i
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem oe1
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) {U : Set W} (hU : IsOpen U)
    (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {L T S : ℝ} (hL : 0 < L) (hT : 0 < T) (hS : 0 < S)
    (hTb : a + T ≤ b) (hST : S ≤ T / 4) (hS1 : S ≤ 1 / 2)
    {q : ℝ → ℝ → W}
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Function.Periodic (q t) L)
    (anG : ∀ t ∈ Icc 0 T, ∀ x, q t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0)
    (nT : ∀ t ∈ Icc 0 T, ∀ x, q t x = e (ρ (q t x)))
    (htime : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => q s x)
      (awC F ρ (a + t) (q t x) (deriv (q t) x) •
          deriv (deriv (q t)) x +
        aHn F e ρ (a + t) (q t x) (deriv (q t) x)) t) :
    let A := fun t x => awC F ρ (a + t) (q t x) (deriv (q t) x)
    ∃ ψ : ℝ → ℝ → ℝ, (∀ x, ψ 0 x = x) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ψ t (x + L) = ψ t x + L) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc 0 S ×ˢ univ) ∧
      (∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => ψ s x)
        (deriv (A t) (ψ t x) / 2) (Icc 0 S) t) ∧
      (∀ t ∈ Icc 0 S, ∀ x, 0 < deriv (ψ t) x) ∧
      (∀ t ∈ Icc 0 S, Function.Bijective (ψ t)) ∧
      let c := fun x t => ρ (q (t - a) (ψ (t - a) ((L / c9) * x)))
      bxP F c (Icc a (a + S)) ∧
        (∀ x, c x a = ρ (q 0 ((L / c9) * x))) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
          (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a (a + S)) := by
  classical
  let A := fun t x => awC F ρ (a + t) (q t x) (deriv (q t) x)
  let w := fun t x => deriv (A t) x / 2
  obtain ⟨hw, kXE⟩ := kXF F hU hρ hT hTb hq hper anG
  let v := fun t x => if t ∈ Icc 0 T then w t x else 0
  have cPQ (t : ℝ) : Function.Periodic (v t) L := by
    intro x
    dsimp only [v]
    split_ifs with ht
    · exact kXE t ht x
    · rfl
  have hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Ico 0 T ×ˢ univ) := by
    apply (hw.mono (prod_mono Ico_subset_Icc_self Subset.rfl)).congr
    intro z hz
    exact if_pos ⟨hz.1.1, hz.1.2.le⟩
  obtain ⟨ψ, aV4, grc, eLf, fHO, dOz, kXG⟩ :=
    tDP hL hT hS hST hS1 v cPQ hv
  have dlJ : S < T := by linarith only [hST, hT]
  have jpm (t : ℝ) (ht : t ∈ Icc 0 S) (x : ℝ) :
      HasDerivWithinAt (fun s => ψ s x) (deriv (A t) (ψ t x) / 2) (Icc 0 S) t := by
    have hm : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans dlJ.le⟩
    simpa only [v, if_pos hm] using fHO t ht x
  let σ := fun x : ℝ => (L / c9) * x
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.mul contDiff_id
  have hp : 0 < c9 := Real.two_pi_pos
  have hκ : 0 < L / c9 := div_pos hL hp
  have hσd (x : ℝ) : HasDerivAt σ (L / c9) x := by
    simpa only [σ, mul_one, id_eq] using! (hasDerivAt_id x).const_mul (L / c9)
  have a6u (x : ℝ) : 0 < deriv σ x := by rw [(hσd x).deriv]; exact hκ
  have fHP (x : ℝ) : σ (x + c9) = σ x + L := by
    dsimp only [σ]
    rw [mul_add, div_mul_cancel₀ _ hp.ne']
  have hc := oe2 F he hU heU hρ hρe
    hT hTb hq hper anG nT htime hσ a6u fHP hS dlJ
      aV4 eLf grc dOz jpm
  exact ⟨ψ, aV4, grc, eLf, jpm, dOz, kXG, hc⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory AddCircle PoincareMT.amv
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "H" => State ((ℤ × Fin 2) × ι)
theorem ofi
    (F : bY n M (Icc a b)) {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : Qf 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {S L : ℝ} (hS : 0 < S) (hSb : S < b - a) [Fact (0 < L)]
    {K : Set (W × W)} (hK : Qm K)
    (hKU : K ⊆ {z : W × W | z.1 ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (Vn : ℕ → C(Icc (0 : ℝ) S, H)) (V : C(Icc (0 : ℝ) S, H))
    (hV : Tendsto Vn atTop (𝓝 V)) (qn : ℕ → ℝ → ℝ → W)
    (hq : ∀ j, Qp ℝ ∞ (Function.uncurry (qn j)) (Icc 0 S ×ˢ univ))
    (ajO : ∀ j (t : Icc (0 : ℝ) S) (x : ℝ), qn j t.1 x =
      WithLp.toLp 2 (akB (L := L) 1 0 (by omega)
        (Vn j t) (x : Qs L)))
    (zW : ∀ j (t : Icc (0 : ℝ) S), Qt ℝ
      (fun r : ℝ => arK (L := L) r (Vn j t)) 0)
    (qO : ∀ j (t : Icc (0 : ℝ) S) (x : Qs L),
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) (Vn j t) x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) (Vn j t) x)) ∈ K)
    (psi : ℕ → ℝ → ℝ → ℝ)
    (aad : ∀ j, Qp ℝ 1 (Function.uncurry (psi j)) (Icc 0 S ×ˢ univ))
    (hshift : ∀ j t, t ∈ Icc 0 S → ∀ x,
      psi j t (x + L) = psi j t x + L)
    (z5 : ∀ j x, psi j 0 x = x)
    (htime : ∀ j t, t ∈ Ioo 0 S → ∀ x,
      Qu (fun r => psi j r x)
        (deriv (fun y => awC F ρ (a + t)
          (qn j t y) (deriv (qn j t) y)) (psi j t x) / 2) t)
    {ell upper : ℝ} (hell : 0 < ell)
    (jG : ∀ j t, t ∈ Icc 0 S → ∀ x, ell ≤ deriv (psi j t) x)
    (j4 : ∀ j t, t ∈ Icc 0 S → ∀ x, deriv (psi j t) x ≤ upper) :
    ∃ (sigma : ℕ → ℕ)
      (Dn : ℕ → C(Icc (0 : ℝ) S, C(Qs L, ℝ)))
      (d : C(Icc (0 : ℝ) S, C(Qs L, ℝ))),
      StrictMono sigma ∧
      Tendsto (fun j => Vn (sigma j)) atTop (𝓝 V) ∧
      Tendsto Dn atTop (𝓝 d) ∧
      (∀ j (t : Icc (0 : ℝ) S) (x : ℝ),
        Dn j t (x : Qs L) = psi (sigma j) t x - x) ∧
      d ⟨0, le_rfl, hS.le⟩ = 0 := by
  classical
  obtain ⟨B, hB, w, hw, tD9, a8M⟩ :=
    tEa F hU hρ hS hSb hK hKU
      Vn V hV qn hq ajO zW qO
  have fHQ (j : ℕ) : Qe (w j) (Ioo 0 S) :=
    (hw j).mono Ioo_subset_Icc_self
  have azn (j : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 S) (x : ℝ) :
      Qu (fun r => psi j r x) (w j t (psi j t x : Qs L)) t := by
    rw [tD9 j t (Ioo_subset_Icc_self ht) (psi j t x)]
    exact htime j t ht x
  have hnorm (j : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 S) :
      ‖ContinuousMap.toLp 2 haarAddCircle ℝ (w j t)‖ ≤ B :=
    a8M j t (Ioo_subset_Icc_self ht)
  obtain ⟨D, _velocity, hDc, ck3, _hVc, _hVrep, _hDder, _hVbound, _hL2⟩ :=
    ofo (P := L) (a := 0) (b := S)
      hS psi w aad hshift fHQ azn hell hB jG hnorm
  obtain ⟨sigma, d0, oO, hdc, bV4, _hphic, _hperiod, _hinc, huniform⟩ :=
    tEb (P := L) (a := 0) (b := S)
      hS psi w aad hshift fHQ azn hell hB jG hnorm j4 z5
  let Dn : ℕ → C(Icc (0 : ℝ) S, C(Qs L, ℝ)) := fun j =>
    ⟨fun t => D (sigma j) t, (hDc (sigma j)).domRestrict⟩
  let d : C(Icc (0 : ℝ) S, C(Qs L, ℝ)) :=
    ⟨fun t => d0 t, hdc.domRestrict⟩
  have hconv : Tendsto Dn atTop (𝓝 d) := by
    apply Metric.tendsto_atTop.mpr
    intro eps oQ
    obtain ⟨N, hN⟩ := huniform (eps / 2) (half_pos oQ)
    refine ⟨N, ?_⟩
    intro j hj
    have hdist : dist (Dn j) d ≤ eps / 2 := by
      apply (ContinuousMap.dist_le (half_pos oQ).le).mpr
      intro t
      apply (ContinuousMap.dist_le (half_pos oQ).le).mpr
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      have hx : |psi (sigma j) t x - (x + d0 t (x : Qs L))| < eps / 2 :=
        hN j hj t t.property x
      change dist (D (sigma j) t (x : AddCircle L)) (d0 t (x : AddCircle L)) ≤ eps / 2
      rw [Real.dist_eq, ck3 (sigma j) t t.property x]
      simpa only [sub_sub] using hx.le
    exact hdist.trans_lt (half_lt_self oQ)
  refine ⟨sigma, Dn, d, oO, hV.comp oO.tendsto_atTop, hconv, ?_, ?_⟩
  · intro j t x
    exact ck3 (sigma j) t t.property x
  · change d0 0 = 0
    exact bV4
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L T : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem ofe (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (hT : 0 ≤ T) (hTb : a + T ≤ b) (w : S)
    (F0 : aiB ((ℤ × Fin 2) × ι) T) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let V := avR lambda w hT F0
    let q := bOL (L := L) hT w F0
    ContDiffAt ℝ ∞ (fun s : ℝ => avR lambda
      (arK (L := L) s w) hT
      ((arK (L := L) s).compLpL 2 (aeL T) F0)) 0 →
    (∀ t : Icc (0 : ℝ) T, ∀ x : AddCircle L,
      let z := WithLp.toLp 2 (akB (L := L) 1 0 (by omega) (V t) x)
      let v := WithLp.toLp 2 (akB (L := L) 1 1 (by omega) (V t) x)
      z ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z v ≠ 0) →
    (∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ x i,
      let z := WithLp.toLp 2
        (akB (L := L) 1 0 (by omega) (V ⟨t, ht⟩) x)
      let v := WithLp.toLp 2
        (akB (L := L) 1 1 (by omega) (V ⟨t, ht⟩) x)
      akB (L := L) 0 0 (by omega) (F0 t) x i =
        (awC F ρ (a + t) z v - 1) *
          akB (L := L) 2 2 (by omega)
            (aII lambda w t + awD hT lambda F0 t) x i +
          aHn F e ρ (a + t) z v i) →
    (∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ, HasDerivAt (fun s => q s x)
      (awC F ρ (a + t) (q t x) (deriv (q t) x) •
          iteratedDeriv 2 (q t) x +
        aHn F e ρ (a + t) (q t x) (deriv (q t) x)) t) ∧
      ContDiffOn ℝ 1 (Function.uncurry q) (Ioo (0 : ℝ) T ×ˢ univ) := by
  classical
  dsimp only
  intro amZ lU hsource
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := avR lambda w hT F0
  let E : (ι → ℝ) ≃L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let q := bOL (L := L) hT w F0
  let qx : ℝ → ℝ → W := fun t x => E
    (akB (L := L) 1 1 (by omega)
      (V (projIcc 0 T hT t)) (x : AddCircle L))
  obtain ⟨hqc, _hperiod, ajO, cyx⟩ :=
    grf (L := L) hT w F0
  obtain ⟨_hspace, qO⟩ :=
    kXJ (L := L) hT w F0 amZ
  obtain ⟨J2, hJ2⟩ := qO 2
  let qxx : ℝ → ℝ → W := fun t x => J2 (projIcc 0 T hT t) (x : AddCircle L)
  have hqx (t x : ℝ) : deriv (q t) x = qx t x := (cyx t x).deriv
  have jpp (t : Icc (0 : ℝ) T) (x : ℝ) :
      iteratedDeriv 2 (q (t : ℝ)) x = qxx (t : ℝ) x := by
    simpa only [qxx, projIcc_val] using hJ2 t x
  have c81 : Continuous (Function.uncurry qx) := by
    exact E.continuous.comp (continuous_eval.comp
      (((akB (L := L) (ι := ι) 1 1 (by omega)).continuous.comp
        (V.continuous.comp (continuous_projIcc.comp continuous_fst))).prodMk
          ((AddCircle.continuous_mk' L).comp continuous_snd)))
  have tDZ : Continuous (Function.uncurry qxx) :=
    continuous_eval.comp ((J2.continuous.comp
      (continuous_projIcc.comp continuous_fst)).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd))
  have c82 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
      q t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (qx t x) ≠ 0 := by
    change E (akB (L := L) 1 0 (by omega)
      (V (projIcc 0 T hT t)) (x : AddCircle L)) ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ
        (E (akB (L := L) 1 0 (by omega)
          (V (projIcc 0 T hT t)) (x : AddCircle L)))
        (E (akB (L := L) 1 1 (by omega)
          (V (projIcc 0 T hT t)) (x : AddCircle L))) ≠ 0
    rw [projIcc_of_mem hT ht]
    exact lU ⟨t, ht⟩ (x : AddCircle L)
  let param : ℝ × ℝ → (ℝ × W) × W := fun z => ((a + z.1, q z.1 z.2), qx z.1 z.2)
  have u7 : Continuous param :=
    ((continuous_const.add continuous_fst).prodMk hqc).prodMk c81
  have hmap : MapsTo param (Icc (0 : ℝ) T ×ˢ univ)
      {z : (ℝ × W) × W | z.1.1 ∈ Icc a b ∧ z.1.2 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2 ≠ 0} := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, c82 z.1 hz.1 z.2⟩
    · change a ≤ a + z.1
      linarith [hz.1.1]
    · change a + z.1 ≤ b
      linarith [hz.1.2]
  let R : ℝ → ℝ → W := fun t x =>
    awC F ρ (a + t) (q t x) (qx t x) • qxx t x +
      aHn F e ρ (a + t) (q t x) (qx t x)
  obtain ⟨hA, hB, _hpos⟩ := d5k F he hU hρ
  have hAc : ContinuousOn (fun z : ℝ × ℝ =>
      awC F ρ (a + z.1) (q z.1 z.2) (qx z.1 z.2))
      (Icc (0 : ℝ) T ×ˢ univ) := by
    change ContinuousOn ((fun z : (ℝ × W) × W =>
      awC F ρ z.1.1 z.1.2 z.2) ∘ param) _
    exact hA.continuousOn.comp u7.continuousOn hmap
  have hBc : ContinuousOn (fun z : ℝ × ℝ =>
      aHn F e ρ (a + z.1) (q z.1 z.2) (qx z.1 z.2))
      (Icc (0 : ℝ) T ×ˢ univ) := by
    change ContinuousOn ((fun z : (ℝ × W) × W =>
      aHn F e ρ z.1.1 z.1.2 z.2) ∘ param) _
    exact hB.continuousOn.comp u7.continuousOn hmap
  have hRc : ContinuousOn (Function.uncurry R) (Icc (0 : ℝ) T ×ˢ univ) :=
    (hAc.smul tDZ.continuousOn).add hBc
  let D := fun t => -bff lambda w t + a2M lambda F0 t
  have hD := (ofb lambda w hT F0).1
  have htime (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (x : ℝ) :
      HasDerivAt (fun s => q s x) (R t x) t := by
    let Dx : S →L[ℝ] W := E.toContinuousLinearMap.comp
      ((ContinuousMap.evalCLM ℝ (x : AddCircle L)).comp
        (akB (L := L) (ι := ι) 0 0 (by omega)))
    have hint : IntervalIntegrable (fun s => Dx (D s)) volume 0 T :=
      ⟨Dx.integrable_comp hD.1, Dx.integrable_comp hD.2⟩
    have hRx : ContinuousOn (fun s => R s x) (Icc (0 : ℝ) T) := by
      change ContinuousOn ((Function.uncurry R) ∘ (fun s : ℝ => (s, x))) _
      exact hRc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, mem_univ _⟩)
    have heq : (fun s => Dx (D s)) =ᵐ[aeL T] (fun s => R s x) := by
      filter_upwards [tDW (L := L) w hT F0,
        (dOA lambda w hT F0).2.2.2, hsource,
        ae_restrict_mem measurableSet_Ioc] with s aWj tW boc hs
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      let H := aII lambda w s + awD hT lambda F0 s
      have fcF : q s = E.toContinuousLinearMap ∘ (fun y : ℝ =>
          akB (L := L) 1 0 (by omega) (V ⟨s, hs'⟩) (y : AddCircle L)) := by
        funext y
        simp only [q, bOL, projIcc_of_mem hT hs']
        rfl
      have tD0 : ContDiff ℝ ∞ (fun y : ℝ =>
          akB (L := L) 1 0 (by omega) (V ⟨s, hs'⟩) (y : AddCircle L)) :=
        (ofa                    (L := L) hT w F0 amZ).1 ⟨s, hs'⟩
      have kJ : qxx s x = E
          (akB (L := L) 2 2 (by omega) H (x : AddCircle L)) := by
        rw [← jpp ⟨s, hs'⟩ x, fcF,
          kXK E.toContinuousLinearMap 2
            (tD0.contDiffAt.of_le
              (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
          (tDV (L := L) H (V ⟨s, hs'⟩)
            (tW hs') x).2]
        rfl
      change E (akB (L := L) 0 0 (by omega) (D s) (x : AddCircle L)) = _
      rw [show akB (L := L) 0 0 (by omega) (D s) =
          akB (L := L) 2 2 (by omega) H +
            akB (L := L) 0 0 (by omega) (F0 s) from aWj hs']
      change E (akB (L := L) 2 2 (by omega) H (x : AddCircle L) +
        akB (L := L) 0 0 (by omega) (F0 s) (x : AddCircle L)) = _
      dsimp only [R]
      rw [kJ]
      apply PiLp.ext
      intro i
      have hfi : akB (L := L) 0 0 (by omega) (F0 s) (x : AddCircle L) i =
        (awC F ρ (a + s) (q s x) (qx s x) - 1) *
          akB (L := L) 2 2 (by omega) H (x : AddCircle L) i +
          aHn F e ρ (a + s) (q s x) (qx s x) i := by
        dsimp only [q, qx, bOL]
        rw [projIcc_of_mem hT hs']
        exact boc hs' (x : AddCircle L) i
      change akB (L := L) 2 2 (by omega) H (x : AddCircle L) i +
          akB (L := L) 0 0 (by omega) (F0 s) (x : AddCircle L) i =
        awC F ρ (a + s) (q s x) (qx s x) *
          akB (L := L) 2 2 (by omega) H (x : AddCircle L) i +
          aHn F e ρ (a + s) (q s x) (qx s x) i
      rw [hfi]
      ring
    have anz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
        q s x = q 0 x + ∫ r in (0 : ℝ)..s, Dx (D r) := by
      have hp := tDY lambda w hT F0 Dx ⟨s, hs⟩
      have hDx (v : S) : Dx (aea lambda v) =
          E (akB (L := L) 1 0 (by omega) v (x : AddCircle L)) := by
        change E (akB (L := L) 0 0 (by omega)
          (aea lambda v) (x : AddCircle L)) = _
        rw [oe7]
      rw [hDx, hDx] at hp
      have hq0 : q 0 x = E (akB (L := L) 1 0 (by omega) w
          (x : AddCircle L)) := ajO x
      rw [hq0]
      dsimp only [q, bOL]
      rw [projIcc_of_mem hT hs]
      exact hp
    exact jpq hT hint hRx heq anz ht
  constructor
  · intro t ht x
    simpa only [R, ← hqx, ← jpp ⟨t, Ioo_subset_Icc_self ht⟩ x] using htime t ht x
  · let R' : ℝ → ℝ → ℝ →L[ℝ] W := fun t x =>
      ContinuousLinearMap.toSpanSingleton ℝ (R t x)
    let X' : ℝ → ℝ → ℝ →L[ℝ] W := fun t x =>
      ContinuousLinearMap.toSpanSingleton ℝ (qx t x)
    have hsub : Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Icc (0 : ℝ) T ×ˢ univ :=
      prod_mono Ioo_subset_Icc_self Subset.rfl
    apply ofg (isOpen_Ioo.prod isOpen_univ)
      (f₁ := R') (f₂ := X')
    · exact (ContinuousLinearMap.toSpanSingletonLIE ℝ W).continuous.comp_continuousOn
        (hRc.mono hsub)
    · exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ W).continuous.comp c81).continuousOn
    · intro p hp
      exact (htime p.1 hp.1 p.2).hasFDerivAt
    · intro p _hp
      exact (cyx p.1 p.2).hasFDerivAt
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ} {F : bY n M (Icc a b)}
local notation "W" => EuclideanSpace ℝ ι
local notation "G" => ℝ × (W × W)
theorem tKq
    {e : M → W} (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {N : Set W} (hN : IsOpen N) (heN : range e ⊆ N) {ρ : W → M}
    (hρ : Qf 𝓘(ℝ, W) (𝓡 n) ∞ ρ N) (hret : ∀ p, ρ (e p) = p)
    {s T : ℝ} (hsT : s < T) {c d : ℝ → ℝ → M}
    (hc : akG F c (Icc s T))
    (hd : akG F d (Icc s T))
    (oC : ∀ x, c x s = d x s) :
    ∃ tau : ℝ, s < tau ∧ tau ≤ T ∧ ∀ t ∈ Icc s tau, ∀ x, c x t = d x t := by
  classical
  have cqH : Function.Injective e := (show Function.LeftInverse ρ e from hret).injective
  have hs : s ∈ Icc s T := ⟨le_rfl, hsT.le⟩
  have hP : 0 < c9 := by unfold c9; positivity
  have hbase := b9I hc he
  have ajq (x : ℝ) : deriv (fun y => e (c y s)) x ≠ 0 := by
    intro hx
    have hv := (hbase.2.1 s hs x).deriv
    have hzero : mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x s)
        (jV (n := n) (fun y => c y s) x) = 0 := hv.symm.trans hx
    have hleft := (boq he hN heN hρ hret).2.2
      (c x s) (jV (n := n) (fun y => c y s) x)
    rw [hzero, map_zero] at hleft
    exact hc.immersed s hs x hleft.symm
  have p8 : Function.Periodic (fun x => e (c x s)) c9 :=
    fun x => congrArg e (hc.periodic s hs x)
  obtain ⟨r, m, M0, B0, radius, eps, eta, hr, b5d, hm, hM0, hB0,
    aao, oQ, jh, jG, j4, kJ, cQ, aby, adx,
    eLH, b5c⟩ :=
    tKh hP (hbase.1 s hs) p8 ajq
  let C : Bool → ℝ → ℝ → M := Bool.rec c d
  have hC (i : Bool) : akG F (C i) (Icc s T) := by
    cases i
    · exact hc
    · exact hd
  have jqw (i : Bool) : (fun x => e (C i x s)) = (fun x => e (c x s)) := by
    funext x
    cases i
    · rfl
    · exact congrArg e (oC x).symm
  have iJ (i : Bool) := tKp (hC i) he
    (hr.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) b5d hsT (Subset.refl _) oQ jh
    (fun x => by
      change ‖(fun y => e (C i y s)) x - r x‖ < eps
      rw [jqw i]
      exact (eLH x).trans (half_lt_self oQ))
    (fun x => by
      rw [jqw i]
      exact (b5c x).trans (half_lt_self jh))
  choose terminal yP tKr oiD using iJ
  let tau := min (terminal false) (terminal true)
  have gr2 : s < tau := lt_min (yP false) (yP true)
  have kZY (i : Bool) : tau ≤ terminal i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have b5j : tau ≤ T := (kZY false).trans (tKr false)
  have fIt (i : Bool) : akG F (C i) (Icc s tau) :=
    bsM (hC i) (fun _ ht => ⟨ht.1, ht.2.trans b5j⟩)
  have lZ (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      ‖e (C i x t) - r x‖ < eps :=
    (oiD i t ⟨ht.1, ht.2.trans (kZY i)⟩ x).1
  have fO (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      ‖deriv (fun y => e (C i y t)) x - deriv r x‖ ≤ eta :=
    (oiD i t ⟨ht.1, ht.2.trans (kZY i)⟩ x).2.le
  have bdH (i : Bool) := tKs
    he hN heN hρ hret gr2 (fIt i) hr hm hM0 hB0.le aao oQ
      jG j4 kJ cQ aby jh.le adx b5d (lZ i) (fO i)
  choose phi z4 acg using bdH
  let psi : Bool → ℝ → ℝ → ℝ := fun i y t => (phi i t).symm y
  let U : Bool → ℝ → ℝ → W := fun i y t => e (C i (psi i y t) t) - r y
  let P : Bool → ℝ → ℝ → W := fun i y t => deriv (fun z => U i z t) y
  let Q : Bool → ℝ → ℝ → W := fun i y t => deriv (deriv (fun z => U i z t)) y
  let V : Bool → ℝ → ℝ → W := fun i y t => deriv (fun z => e (C i (psi i z t) t)) y
  let A : Bool → ℝ → ℝ → ℝ := fun i y t =>
    awC F ρ t (r y + U i y t) (deriv r y + P i y t)
  let B : Bool → ℝ → ℝ → W := fun i y t => dzq (A i y t)
    (aHn F e ρ t (r y + U i y t) (deriv r y + P i y t))
    (deriv r y) (deriv (deriv r) y) (deriv (deriv (deriv r)) y) (U i y t) (P i y t)
  let D : Set (ℝ × ℝ) := univ ×ˢ Icc s tau
  have jqx (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) :
      Qh ℝ 2 (phi i t : ℝ → ℝ) := (z4 i t ht).2.1
  have eLI (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) :
      Qh ℝ 2 (fun y => psi i y t) := (z4 i t ht).2.2.1
  have kZZ (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      0 < deriv (phi i t) x := (z4 i t ht).2.2.2.2.1 x
  have h0G (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      0 < deriv (fun y => psi i y t) x := ((z4 i t ht).2.2.2.2.2.1 x).2
  have fc5 (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) :
      Qh ℝ 2 (fun y => U i y t) := (z4 i t ht).2.2.2.2.2.2.2.2.1
  have fIu (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      U i (x + c9) t = U i x t := (z4 i t ht).2.2.2.2.2.2.2.2.2.1 x
  have tKt (i : Bool) : Qe (Function.uncurry (psi i)) D := (acg i).1
  have tKu (i : Bool) : Qp ℝ 1 (Function.uncurry (psi i))
      (univ ×ˢ Ioo s tau) := (acg i).2.2.1
  have kZ0 (i : Bool) : Qe (Function.uncurry (U i)) D :=
    (acg i).2.2.2.1
  have tKv (i : Bool) : Qe (Function.uncurry (P i)) D :=
    (acg i).2.2.2.2.1
  have tKw (i : Bool) : Qe (Function.uncurry (Q i)) D :=
    (acg i).2.2.2.2.2.1
  have hpoint (i : Bool) (y t : ℝ) : r y + U i y t = e (C i (psi i y t) t) := by
    dsimp only [U]
    abel
  have hV (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (y : ℝ) :
      V i y t = deriv r y + P i y t := by
    have hsp := (b9I (fIt i) he).1 t ht
    have hdiff := (hsp.comp (eLI i t ht)).differentiable (by norm_num)
    have hder := deriv_sub (hdiff y) (hr.differentiable (by simp) y)
    change P i y t = V i y t - deriv r y at hder
    rw [hder]
    abel
  have htime (i : Bool) (t : ℝ) (ht : t ∈ Ioo s tau) (y : ℝ) :
      Qu (U i y) (A i y t • Q i y t + B i y t) t := by
    have b5b := (acg i).2.2.2.2.2.2.2.2 t ht y
    change HasDerivAt (U i y)
      (awC F ρ t (e (C i (psi i y t) t)) (V i y t) • Q i y t +
        dzq (awC F ρ t (e (C i (psi i y t) t)) (V i y t))
          (aHn F e ρ t (e (C i (psi i y t) t)) (V i y t))
          (deriv r y) (deriv (deriv r) y) (deriv (deriv (deriv r)) y)
          (U i y t) (P i y t)) t at b5b
    rw [hV i t (Ioo_subset_Icc_self ht) y, ← hpoint i y t] at b5b
    exact b5b
  let Ω : Set G := {z | r z.1 + z.2.1 ∈ N ∧
    mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r z.1 + z.2.1) (deriv r z.1 + z.2.2) ≠ 0 ∧
    ⟪deriv r z.1 + z.2.2, deriv r z.1⟫ ≠ 0}
  let state : Bool → ℝ × ℝ → G := fun i z => (z.1, U i z.1 z.2, P i z.1 z.2)
  have bB3 (i : Bool) (z : ℝ × ℝ) (hz : z ∈ D) : state i z ∈ Ω := by
    have hg := (acg i).2.2.2.2.2.2.2.1 z.2 hz.2 z.1
    change mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (C i (psi i z.1 z.2) z.2)) (V i z.1 z.2) ≠ 0 ∧
      ⟪V i z.1 z.2, deriv r z.1⟫ ≠ 0 at hg
    rw [hV i z.2 hz.2 z.1, ← hpoint i z.1 z.2] at hg
    exact ⟨by rw [hpoint]; exact heN (mem_range_self _), hg⟩
  let rectangle : Set (ℝ × ℝ) := Icc 0 c9 ×ˢ Icc s tau
  have bOP : Qm rectangle := isCompact_Icc.prod isCompact_Icc
  have h0X : rectangle ⊆ D := fun _ hz => ⟨mem_univ _, hz.2⟩
  have oiE (i : Bool) : Qe (state i) rectangle :=
    continuousOn_fst.prodMk (((kZ0 i).mono h0X).prodMk ((tKv i).mono h0X))
  let K : Set G := state false '' rectangle ∪ state true '' rectangle
  have hK : Qm K :=
    (bOP.image_of_continuousOn (oiE false)).union
      (bOP.image_of_continuousOn (oiE true))
  have hKsub : K ⊆ Ω := by
    rintro z (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact bB3 false w (h0X hw)
    · exact bB3 true w (h0X hw)
  obtain ⟨mu, _Lambda, hmu, _hLambda, LA, LB, hcoeff, hLA, hLB⟩ :=
    tKo F he hN hρ hr hK hKsub
  obtain ⟨R0, hR0⟩ := bOP.exists_bound_of_continuousOn ((tKw true).mono h0X)
  let R := max R0 0
  let L : ℝ := (LA : ℝ) + (LB : ℝ)
  have hR : 0 ≤ R := le_max_right _ _
  have hL : 0 ≤ L := add_nonneg LA.coe_nonneg LB.coe_nonneg
  have tKx : (LA : ℝ) ≤ L := le_add_of_nonneg_right LB.coe_nonneg
  have tKy : (LB : ℝ) ≤ L := le_add_of_nonneg_left LA.coe_nonneg
  have hcompact (y t : ℝ) (hy : y ∈ Icc 0 c9) (ht : t ∈ Icc s tau) :
      mu ≤ A false y t ∧ ‖Q true y t‖ ≤ R ∧
      |A false y t - A true y t| ≤
        L * (‖U false y t - U true y t‖ + ‖P false y t - P true y t‖) ∧
      ‖B false y t - B true y t‖ ≤
        L * (‖U false y t - U true y t‖ + ‖P false y t - P true y t‖) := by
    have htF := (fIt false).aIH ht
    have hfalse : state false (y, t) ∈ K := Or.inl ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    have aRU : state true (y, t) ∈ K := Or.inr ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    have hdist : dist (state false (y, t)) (state true (y, t)) ≤
        ‖U false y t - U true y t‖ + ‖P false y t - P true y t‖ := by
      change max (dist y y) (max (dist (U false y t) (U true y t))
        (dist (P false y t) (P true y t))) ≤ _
      rw [dist_self, max_eq_right (le_max_of_le_left dist_nonneg)]
      rw [dist_eq_norm, dist_eq_norm]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    refine ⟨(hcoeff t htF _ hfalse).1, (hR0 (y, t) ⟨hy, ht⟩).trans (le_max_left _ _), ?_, ?_⟩
    · have hh := (hLA t htF).dist_le_mul _ hfalse _ aRU
      change dist (A false y t) (A true y t) ≤ (LA : ℝ) *
        dist (state false (y, t)) (state true (y, t)) at hh
      rw [Real.dist_eq] at hh
      exact hh.trans (mul_le_mul tKx hdist dist_nonneg hL)
    · have hh := (hLB t htF).dist_le_mul _ hfalse _ aRU
      change dist (B false y t) (B true y t) ≤ (LB : ℝ) *
        dist (state false (y, t)) (state true (y, t)) at hh
      rw [dist_eq_norm] at hh
      exact hh.trans (mul_le_mul tKy hdist dist_nonneg hL)
  have hr₁ := (contDiff_infty_iff_deriv.mp hr).2
  have hr₂ := (contDiff_infty_iff_deriv.mp hr₁).2
  have kZ1 := b5d.a2J (hr.differentiable (by simp))
  have oiF := kZ1.a2J (hr₁.differentiable (by simp))
  have tKz := oiF.a2J (hr₂.differentiable (by simp))
  have fIv (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      P i (x + c9) t = P i x t :=
    (Function.Periodic.a2J (f := fun y => U i y t) (fIu i t ht)
      ((fc5 i t ht).differentiable (by norm_num))) x
  have tKA (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      Q i (x + c9) t = Q i x t :=
    (Function.Periodic.a2J (f := fun y => P i y t) (fIv i t ht)
      (fc5 i t ht).differentiable_deriv_two) x
  have fIr (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      A i (x + c9) t = A i x t := by
    dsimp only [A]
    rw [b5d x, kZ1 x, fIu i t ht x, fIv i t ht x]
  have jqy (i : Bool) (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) :
      B i (x + c9) t = B i x t := by
    dsimp only [B]
    rw [fIr i t ht x, b5d x, kZ1 x, oiF x, tKz x,
      fIu i t ht x, fIv i t ht x]
  have hbounds (x t : ℝ) (ht : t ∈ Icc s tau) :
      mu ≤ A false x t ∧ ‖Q true x t‖ ≤ R ∧
      |A false x t - A true x t| ≤
        L * (‖U false x t - U true x t‖ + ‖P false x t - P true x t‖) ∧
      ‖B false x t - B true x t‖ ≤
        L * (‖U false x t - U true x t‖ + ‖P false x t - P true x t‖) := by
    let tuple := fun y => (U false y t, U true y t, P false y t, P true y t,
      Q true y t, A false y t, A true y t, B false y t, B true y t)
    have aWX : Function.Periodic tuple c9 := by
      intro y
      dsimp only [tuple]
      rw [fIu false t ht y, fIu true t ht y, fIv false t ht y, fIv true t ht y,
        tKA true t ht y, fIr false t ht y, fIr true t ht y,
        jqy false t ht y, jqy true t ht y]
    obtain ⟨y, hy, heq⟩ := aWX.exists_mem_Ico₀ hP x
    dsimp only [tuple] at heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hu0, hu1, hp0, hp1, hq1, ha0, ha1, hb0, hb1⟩
    rw [hu0, hu1, hp0, hp1, hq1, ha0, ha1, hb0, hb1]
    exact hcompact y t ⟨hy.1, hy.2.le⟩ ht
  have hs' : s ∈ Icc s tau := ⟨le_rfl, gr2.le⟩
  have bK0 : phi false s = phi true s := by
    ext x
    calc
      phi false s x = bFd r radius eps (x, e (c x s)) :=
        (z4 false s hs').1 x
      _ = bFd r radius eps (x, e (d x s)) := by rw [oC x]
      _ = phi true s x := ((z4 true s hs').1 x).symm
  have tKB (x : ℝ) : U false x s = U true x s := by
    dsimp only [U, psi]
    rw [bK0]
    exact congrArg (fun p : M => e p - r x) (oC ((phi true s).symm x))
  have hUeq : ∀ x t, t ∈ Icc s tau → U false x t = U true x t :=
    tKC
      (w₁ := U false) (w₂ := U true) (wx₁ := P false) (wx₂ := P true)
      (jqz := Q false) (jqA := Q true)
      (wt₁ := fun x t => A false x t • Q false x t + B false x t)
      (wt₂ := fun x t => A true x t • Q true x t + B true x t)
      (A := A false) hP gr2 hmu (add_nonneg (mul_nonneg hL hR) hL)
      (kZ0 false) (kZ0 true) (fIu false) (fIu true)
      (fun x t ht =>
        ((fc5 false t (Ioo_subset_Icc_self ht)).differentiable (by norm_num) x).hasDerivAt)
      (fun x t ht =>
        ((fc5 true t (Ioo_subset_Icc_self ht)).differentiable (by norm_num) x).hasDerivAt)
      (fun x t ht =>
        ((fc5 false t (Ioo_subset_Icc_self ht)).differentiable_deriv_two x).hasDerivAt)
      (fun x t ht =>
        ((fc5 true t (Ioo_subset_Icc_self ht)).differentiable_deriv_two x).hasDerivAt)
      (fun x t ht => htime false t ht x) (fun x t ht => htime true t ht x)
      (fun x t ht => (hbounds x t (Ioo_subset_Icc_self ht)).1)
      (fun x t ht => tKD hL hR rfl rfl
        (hbounds x t (Ioo_subset_Icc_self ht)).2.2.1
        (hbounds x t (Ioo_subset_Icc_self ht)).2.2.2
        (hbounds x t (Ioo_subset_Icc_self ht)).2.1) tKB
  let theta : ℝ → ℝ → ℝ := fun x t => psi true (phi false t x) t
  have hagree (t : ℝ) (ht : t ∈ Icc s tau) (x : ℝ) : c x t = d (theta x t) t := by
    have hh := hUeq (phi false t x) t ht
    dsimp only [U, psi] at hh
    rw [OrderIso.symm_apply_apply] at hh
    exact cqH (sub_left_inj.mp hh)
  have anc : Qe (fun z : ℝ × ℝ => (z.1, e (c z.1 z.2))) D :=
    continuousOn_fst.prodMk (b9I (fIt false) he).2.2.1
  have tKE : Qe (fun z : ℝ × ℝ => phi false z.2 z.1) D := by
    have z8 : Qe
        (fun z : ℝ × ℝ => bFd r radius eps (z.1, e (c z.1 z.2))) D := by
      intro z hz
      have hf : ContinuousAt (bFd r radius eps) (z.1, e (c z.1 z.2)) :=
        (gr3 hr hm hM0 hB0.le aao oQ
        jG j4 kJ cQ aby (z.1, e (c z.1 z.2))
        (lZ false z.2 hz.2 z.1)).1.continuousAt
      exact hf.comp_continuousWithinAt (f := fun z : ℝ × ℝ => (z.1, e (c z.1 z.2)))
        (anc z hz)
    exact z8.congr (fun z hz => (z4 false z.2 hz.2).1 z.1)
  have kZ2 : Qp ℝ 1 (fun z : ℝ × ℝ => phi false z.2 z.1)
      (univ ×ˢ Ioo s tau) := by
    have aQ8 : Qp ℝ 1 (fun z : ℝ × ℝ => e (c z.1 z.2))
        (univ ×ˢ Ioo s tau) := by
      simpa only [interior_Icc] using
        (epw (fIt false) he).1
    have hin : Qp ℝ 1 (fun z : ℝ × ℝ => (z.1, e (c z.1 z.2)))
        (univ ×ˢ Ioo s tau) := contDiffOn_fst.prodMk aQ8
    have z8 : Qp ℝ 1
        (fun z : ℝ × ℝ => bFd r radius eps (z.1, e (c z.1 z.2)))
        (univ ×ˢ Ioo s tau) := by
      intro z hz
      have bSu := (gr3 hr hm hM0 hB0.le aao oQ
        jG j4 kJ cQ aby (z.1, e (c z.1 z.2))
        (lZ false z.2 (Ioo_subset_Icc_self hz.2) z.1)).1.of_le
          (by simp : (1 : ℕ∞ω) ≤ ∞)
      exact (bSu.comp z (hin.contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz))).contDiffWithinAt
    exact z8.congr (fun z hz => (z4 false z.2 (Ioo_subset_Icc_self hz.2)).1 z.1)
  have tKF : Qe (Function.uncurry theta) D :=
    (tKt true).comp (tKE.prodMk continuousOn_snd)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  have tKG : Qp ℝ 1 (Function.uncurry theta) (univ ×ˢ Ioo s tau) :=
    (tKu true).comp (kZ2.prodMk contDiffOn_snd)
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  have tKH (t : ℝ) (ht : t ∈ Icc s tau) : Qh ℝ 2 (fun x => theta x t) :=
    (eLI true t ht).comp (jqx false t ht)
  have tKI (t : ℝ) (ht : t ∈ Ioo s tau) (x : ℝ) :
      0 < deriv (fun y => theta y t) x := by
    have ht' := Ioo_subset_Icc_self ht
    have hder := (((eLI true t ht').differentiable (by norm_num)
      (phi false t x)).hasDerivAt).comp x
      (((jqx false t ht').differentiable (by norm_num) x).hasDerivAt)
    change HasDerivAt (fun y => theta y t)
      (deriv (fun y => psi true y t) (phi false t x) * deriv (phi false t) x) x at hder
    rw [hder.deriv]
    exact mul_pos (h0G true t ht' (phi false t x)) (kZZ false t ht' x)
  have tKJ (x : ℝ) : theta x s = x := by
    change (phi true s).symm (phi false s x) = x
    rw [bK0, OrderIso.symm_apply_apply]
  have hcomp : akG F (fun x t => d (theta x t) t) (Icc s tau) :=
    gq8 (fIt false) (fun t ht x => (hagree t ht x).symm)
  have lX := tKK (fIt true) hcomp
    (fun x => tKF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_univ _, ht⟩))
    (fun x t ht => ((tKG.contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x, ht⟩)).differentiableAt
        (by norm_num)).comp t ((differentiableAt_const x).prodMk differentiableAt_id))
    (fun t ht => (tKH t (Ioo_subset_Icc_self ht)).differentiable (by norm_num))
    tKI tKJ
  exact ⟨tau, gr2, b5j, fun t ht x => by simpa only [lX t ht x] using hagree t ht x⟩
theorem tKL
    {e : M → W} (he : Qj (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {N : Set W} (hN : IsOpen N) (heN : range e ⊆ N) {ρ : W → M}
    (hρ : Qf 𝓘(ℝ, W) (𝓡 n) ∞ ρ N) (hret : ∀ p, ρ (e p) = p)
    {s T : ℝ} {c d : ℝ → ℝ → M}
    (hc : akG F c (Icc s T))
    (hd : akG F d (Icc s T))
    (oC : ∀ x, c x s = d x s) :
    ∀ t ∈ Icc s T, ∀ x, c x t = d x t := by
  have cqH : Function.Injective e := (show Function.LeftInverse ρ e from hret).injective
  have hcE := (b9I hc he).2.2.1
  have hdE := (b9I hd he).2.2.1
  have heq := tKf
    (fun x => hcE.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_univ _, ht⟩))
    (fun x => hdE.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_univ _, ht⟩))
    (fun x => congrArg e (oC x)) (fun u hu aap => by
      have hsub : Icc u T ⊆ Icc s T := fun _ ht => ⟨hu.1.trans ht.1, ht.2⟩
      obtain ⟨tau, tKM, _htauT, hagree⟩ := tKq
        he hN heN hρ hret hu.2 (bsM hc hsub) (bsM hd hsub)
        (fun x => cqH (aap x))
      exact ⟨tau, tKM, fun t ht _ x => congrArg e (hagree t ht x)⟩)
  exact fun t ht x => cqH (heq t ht x)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b T : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem oju (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T)) (hT : a < T) {K0 K1 K2 : ℝ}
    (af6 : awg P.flow K0 K1 K2)
    (hE : dlE P.flow c T K0 K1 K2)
    (hu : ∀ t ∈ Icc a T, ∀ x, 0 < aoD P c t x)
    {epsilon t : ℝ} (hepsilon : 0 < epsilon) (ht : t ∈ Ioo a T) (x : ℝ) :
    deriv (fun s => bml P c epsilon s x) t ≤
      am2 P.flow c t (bml P c epsilon t) x +
        2 * ab4 P.flow c t (aoD P c t) x / aoD P c t x *
          ab4 P.flow c t (bml P c epsilon t) x +
        (aAS K0 K1 K2 + K2) * bml P c epsilon t x +
        aAS K0 K1 K2 / aoD P c t x := by
  let := P.charts.chartedSpace
  have ht' := Ioo_subset_Icc_self ht
  have hup (y : ℝ) := hu t ht' y
  have hreg := jq3 P.flow c hc hlocal ht
  have hh := hreg.2.2 epsilon hepsilon
  have hs := k0A P hlocal c hc ht
  have hw : Qh ℝ 1 (fun y => (oc P.flow c t y)⁻¹) :=
    hreg.1.inv (fun y => (h1W P.flow c hc ht' y).ne')
  have hquot :
      am2 P.flow c t (ati P.flow c epsilon t) x /
          aoD P c t x -
        ati P.flow c epsilon t x *
          am2 P.flow c t (aoD P c t) x / (aoD P c t x) ^ 2 =
      am2 P.flow c t (bml P c epsilon t) x +
        2 * ab4 P.flow c t (aoD P c t) x / aoD P c t x *
          ab4 P.flow c t (bml P c epsilon t) x :=
    Poincare.acI.tL2 hh hs (fun y => (hup y).ne')
      (hw.differentiable (by norm_num) x)
  have hht := hE.kWh epsilon hepsilon t ht x
  have hut := (h1X P hlocal af6 c hc hT).evolution t ht x
  have hS := (k0B P.flow c hc ht' x).le
  have m5 := (abs_le.mp
    (af6.e4 t (hc.aIH ht') (c x t) _ _ hS hS)).1
  change -K2 ≤ ajm P.flow c t x at m5
  have hqpos : 0 < bml P c epsilon t x :=
    div_pos (oY.d5I P.flow c hepsilon t x) (hup x)
  have aQ9 := mul_le_mul_of_nonneg_right (neg_le_neg m5) hqpos.le
  have c7S : (ah2 P.flow c t x ^ 3 -
      ati P.flow c epsilon t x * ah2 P.flow c t x ^ 2) /
        aoD P c t x ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (hup x).le
    nlinarith only [mul_le_mul_of_nonneg_right
      (oY.fIA P.flow c epsilon t x)
      (sq_nonneg (ah2 P.flow c t x))]
  calc
    deriv (fun s => bml P c epsilon s x) t =
        deriv (fun s => ati P.flow c epsilon s x) t / aoD P c t x -
          ati P.flow c epsilon t x * deriv (fun s => aoD P c s x) t /
            (aoD P c t x) ^ 2 := by
      change deriv (fun s => ati P.flow c epsilon s x / aoD P c s x)
        t = _
      rw [deriv_fun_div hht hut.differentiableAt (hup x).ne']
      field_simp
    _ ≤ (am2 P.flow c t (ati P.flow c epsilon t) x +
          ah2 P.flow c t x ^ 3 +
          aAS K0 K1 K2 * (ati P.flow c epsilon t x + 1)) /
            aoD P c t x -
          ati P.flow c epsilon t x * deriv (fun s => aoD P c s x) t /
            (aoD P c t x) ^ 2 :=
      sub_le_sub_right (div_le_div_of_nonneg_right
        (hE.hOw epsilon hepsilon t ht x) (hup x).le) _
    _ = (am2 P.flow c t (ati P.flow c epsilon t) x /
          aoD P c t x -
          ati P.flow c epsilon t x *
            am2 P.flow c t (aoD P c t) x / (aoD P c t x) ^ 2) +
        (ah2 P.flow c t x ^ 3 -
          ati P.flow c epsilon t x * ah2 P.flow c t x ^ 2) /
            aoD P c t x -
          ajm P.flow c t x * bml P c epsilon t x +
          aAS K0 K1 K2 * bml P c epsilon t x +
            aAS K0 K1 K2 / aoD P c t x := by
      rw [hut.deriv, ← oY.bLo P.flow c t x]
      dsimp only [bml]
      field_simp [(hup x).ne']
      ring
    _ ≤ _ := by rw [hquot]; linarith only [c7S, aQ9]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b T : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem c8W (P : oY.ac5 F circumference)
    {gamma : ℝ → P.charts.Point} {t : ℝ} (a0y : aKM P gamma t) :
    ∀ x, jV (n := n + 1) gamma x ≠ 0 := by
  intro x hx
  simpa [aoD, afv, hx] using a0y x
theorem tM9 (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T)) (hT : a < T)
    (a0y : aKM P (fun x => c x a) a) :
    ∃ m R0 : ℝ, 0 < m ∧ 0 ≤ R0 ∧ (∀ x, m ≤ aoD P c a x) ∧
      ∀ x, bml P c 1 a x ≤ R0 := by
  have hp : 0 < c9 := by unfold c9; positivity
  have ha : a ∈ Icc a T := ⟨le_rfl, hT.le⟩
  have hu : ∀ x, 0 < aoD P c a x := (jq6 P c a).mp a0y
  have hcont : Ql (aoD P c a) :=
    (jq5 P c hc hT).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ha⟩)
  have hnum : Ql (ati P.flow c 1 a) :=
    (ojx P.flow c hc hT 1).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ha⟩)
  have hratio : Ql (bml P c 1 a) :=
    hnum.div hcont (fun x => (hu x).ne')
  obtain ⟨x0, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) c9).Nonempty from ⟨0, le_rfl, hp.le⟩)
    hcont.continuousOn
  obtain ⟨R, hR⟩ := isCompact_Icc.bddAbove_image
    (hratio.continuousOn : Qe _ (Icc (0 : ℝ) c9))
  refine ⟨aoD P c a x0, max 0 R, hu x0, le_max_left _ _, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := (jq2 P c hc ha).exists_mem_Ico₀ hp x
    rw [hxy]
    exact hmin (Ico_subset_Icc_self hy)
  · intro x
    obtain ⟨y, hy, hxy⟩ :=
      (ojz P hlocal c hc hT 1 ha).exists_mem_Ico₀ hp x
    rw [hxy]
    exact (hR ⟨y, Ico_subset_Icc_self hy, rfl⟩).trans (le_max_right _ _)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {M : Type} [Qb M] [Qn M] [Qr M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Ja M]
def yEQ
    (F : bY 3 M (Iic 0)) (P : auG)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → mC (F.metric t))
    (yZ : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
      (F.connection t).aaO x)
    (hnc : aBl F κ)
    (mo : ∃ p : M, 0 < (F.connection 0).aF p)
    (aya : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
      |(F.connection t).iQ x| ≤ (F.connection 0).aF x)
    (hbound : ∀ x : M, (F.connection 0).aF x ≤ B) :
    oz 3 M := by
  have kq (t : ℝ) (ht : t ≤ 0) (x : M) :
      (F.connection t).iQ x ≤ B :=
    (le_abs_self _).trans ((aya t ht x).trans (hbound x))
  have aBm := F.mdE
    P hcomplete yZ hB kq mo
  exact {
    flow := F
    kappa := κ
    aqS := hκ
    complete := hcomplete
    au2 := yZ
    a72 := fun t ht => ⟨B, hB, fun x => (aya t ht x).trans (hbound x)⟩
    a6N := fun t ht => by
      obtain ⟨x, hx⟩ := aBm t ht
      refine ⟨x, fun hz => ?_⟩
      have h := (F.connection t).bkD x
      rw [hz, mul_zero] at h
      exact hx.not_ge ((le_abs_self _).trans h)
    asd := hnc }
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.asF
private theorem yyB
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [T3Space M] [Ja M] [SecondCountableTopology M]
    [Qn M] [Qr M]
    {I : mO} (F : bY 3 M I.domain)
    (P : asF F.metric I)
    (h : a0G P.aIM)
    (O : b1b.{u} 3)
    (hc : fh0 (P.toacL h) O)
    {T a : ℝ} (hT : T ∈ I.domain) (ha : 0 < a)
    (hI : Icc (T - a) T ⊆ I.domain)
    (kq : azg F (Icc (T - a) T)) :
    Nonempty (eOR (P.toacL h) M I
      P.product.amx P.product.aGg F T a
      (P.idb F h T a hT)) := by
  obtain ⟨out, _⟩ := hc M I P.product.amx P.product.aGg F T a
    hT ha hI kq (P.idb F h T a hT)
  exact ⟨out⟩
end PoincareMT.asF
namespace PoincareMT.b2k
variable {d : ℕ} (H : b2k.{u} d)
  {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qn M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ja M]
theorem yyr (K : oz 3 M)
    (p : M) (r : ℝ) (hr : 0 < r) (hrtime : r ^ 2 ≤ 2)
    (kq : ∀ s ∈ Icc (0 - r ^ 2) 0, ∀ q ∈ (K.flow.metric 0).ball p r,
      (K.flow.connection s).iQ q ≤ r⁻¹ ^ 2)
    (U : Set M) (hU : IsOpen U)
    (hvol : ENNReal.ofReal eyz ≤
      m7 (K.flow.metric (-2)) U)
    (uj : ∀ q ∈ U,
      aat K.flow 0 p q 2 ≤ dFT) :
    ENNReal.ofReal ((iB2 H.cnb_generalized).ewx *
        r ^ 3) ≤ m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r) := by
  classical
  obtain ⟨P, hP⟩ := H.dno M bDx K.flow
  let G := P.toacL hP
  have hzero : (0 : ℝ) ∈ bDx.domain := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have ko : Icc (0 - 3 : ℝ) 0 ⊆ bDx.domain :=
    fun _ hs => hs.2
  have hbounded := H.p24 K ko
  have gzu : fh0 (P.toacL hP) H.eTv :=
    H.d7W (bDx.domain × M)
      (fun z => z.1.val) bDx (P.toacL hP) H.eTv
  obtain ⟨out⟩ := P.yyB (I := bDx) (T := 0) (a := 3)
    K.flow hP H.eTv gzu hzero
    (by norm_num : (0 : ℝ) < 3) ko hbounded
  obtain ⟨jEB⟩ := H.exponential (bDx.domain × M)
    (fun z => z.1.val) bDx G
  let e0 := P.product.ag2 ⟨0, hzero⟩
  let x : (G.slices 0).Point := e0 p
  obtain ⟨E⟩ := jEB.family 0 x.val x.property
  obtain ⟨S⟩ := P.vwd (I := bDx)
    (T := 0) (iE := 3) (τ := 2) (x := x.val) K.flow hP H.eTv
    gzu jEB hzero (by norm_num : (0 : ℝ) < 3) ko hbounded E
    (by norm_num : (0 : ℝ) < 2) (by norm_num)
  let J : mO :=
    ⟨Icc (0 - r ^ 2) 0, ordConnected_Icc,
      ⟨0 - r ^ 2, ⟨le_rfl, by nlinarith⟩, 0, ⟨by nlinarith, le_rfl⟩,
        by nlinarith [sq_pos_of_pos hr]⟩⟩
  obtain ⟨B⟩ := P.yyC (I := bDx)
    K.flow 0 hzero p r hr J rfl
    (fun _ hs => hs.2) kq
  have hcomplete : mC (G.slices 0).abN :=
    (RiemannianMetric.g6m (K.flow.metric 0)
      (G.slices 0).abN e0
      (fun q v w => (P.product.dBx ⟨0, hzero⟩ q v w).symm)).mp
        (K.complete 0 le_rfl)
  have hcompact := (G.slices 0).abN.aLd
    hcomplete x r
  have htwo : (0 - 2 : ℝ) ∈ bDx.domain := by norm_num [bDx]
  let e2 := P.product.ag2 ⟨0 - 2, htwo⟩
  have lHj : ENNReal.ofReal eyz ≤
      m7 (G.slices (0 - 2)).abN (e2 '' U) := by
    have heq := RiemannianMetric.jev (K.flow.metric (0 - 2))
      (G.slices (0 - 2)).abN e2
      (fun q v w => (P.product.dBx ⟨0 - 2, htwo⟩ q v w).symm) U
    rw [auP]
    apply le_trans _ (le_of_eq heq.symm)
    simpa only [zero_sub, auP] using hvol
  have eOV : ∀ q ∈ e2 '' U,
      aat K.flow 0 (P.aaF x.val) (P.aaF q.val) 2 ≤
        dFT := by
    rintro q ⟨y, hy, rfl⟩
    have hx : P.aaF x.val = p := by
      change P.aaF (e0 p).val = p
      rw [P.product.b1d]
      rfl
    have hy' : P.aaF (e2 y).val = y := by
      rw [P.product.b1d]
      rfl
    rw [hx, hy']
    exact uj y hy
  let C := P.u48 (I := bDx)
    (T := 0) (iE := 3) (hT := hzero) (τ := 2)
    (auO := iB3) (l₀ := dFT)
    (V := eyz) K.flow hP out x E B S
    (by norm_num) (by norm_num [iB3]) hrtime htwo hcompact
    (e2 '' U) (e2.toHomeomorph.isOpenMap U hU) lHj eOV
  have h := (jZC H.cnb_generalized).estimate
    (bDx.domain × M) (fun z => z.1.val) bDx G
    0 x E r J (jZB (K.flow.metric 0) p r) B C
  change ENNReal.ofReal ((jZC H.cnb_generalized).kappa *
    r ^ 3) ≤ m7 (G.slices 0).abN
      ((G.slices 0).abN.ball (e0 p) r) at h
  rw [auP] at h ⊢
  rw [RiemannianMetric.fEX (K.flow.metric 0)
    (G.slices 0).abN e0
    (fun q v w => (P.product.dBx ⟨0, hzero⟩ q v w).symm)]
  exact h
end PoincareMT.b2k
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.b2k
variable {d n : ℕ} (H : b2k.{u} d)
  {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qn M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ja M] (K : oz n M)
include H
theorem yyO (p y : M)
    (hy : y ∈ (K.flow.metric (-1)).ball p (1 / 2))
    (hscalar : ∀ x ∈ (K.flow.metric (-1)).ball p 1,
      (K.flow.connection (-1)).aF x ≤ 2) :
    ∃ W : Set ℝ, IsOpen W ∧ Icc (1 : ℝ) 2 ⊆ W ∧ ∃ q : ℝ → M,
      Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q W ∧ q 1 = p ∧ q 2 = y ∧
      (∀ s ∈ Icc (1 : ℝ) 2, (K.flow.connection (0 - s)).aF (q s) ≤ 2) ∧
      (∀ s ∈ Icc (1 : ℝ) 2,
        (K.flow.metric (0 - s)).inner (q s) (jV q s) (jV q s) ≤
          Real.exp 4) := by
  let g := K.flow.metric (-1)
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hrange, oM⟩ :=
    g.tow (K.complete (-1) (by norm_num)) p y (by norm_num) hy
  let a : ℝ → ℝ := fun s ↦ s - 1
  let q : ℝ → M := γ ∘ a
  let W := Ioo (1 - ε) (2 + ε)
  have ha : Qj 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a := by
    apply contMDiff_iff_contDiff.mpr
    dsimp only [a]
    fun_prop
  have hmap : MapsTo a W (Ioo (-ε) (1 + ε)) := by
    intro s hs
    constructor <;> dsimp only [a] <;> linarith [hs.1, hs.2]
  have hW : Icc (1 : ℝ) 2 ⊆ W := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hunit (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) : a s ∈ Icc (0 : ℝ) 1 := by
    constructor <;> dsimp only [a] <;> linarith [hs.1, hs.2]
  have p3c (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) : q s ∈ g.ball p 1 :=
    (hrange (a s) (hunit s hs)).trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  refine ⟨W, isOpen_Ioo, hW, q, hγ.comp ha.contMDiffOn hmap,
    by simpa [q, a] using hγ0, by norm_num [q, a, hγ1], ?_, ?_⟩
  · intro s hs
    exact (H.cS9 K (by linarith [hs.1] : 0 - s ≤ -1) (by norm_num) (q s)).trans
      (hscalar (q s) (p3c s hs))
  · intro s hs
    have abx : jV (n := n) q s = jV (n := n) γ (a s) := by
      have yyQ := (hγ (a s) (hmap (hW hs))).contMDiffAt (isOpen_Ioo.mem_nhds (hmap (hW hs)))
      have had : Qu a 1 s := (hasDerivAt_id s).sub_const 1
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ a) s 1 = _
      rw [mfderiv_comp_apply s (yyQ.mdifferentiableAt (by simp))
        (ha.mdifferentiable (by simp) s), mfderiv_eq_fderiv, had.hasFDerivAt.fderiv]
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (a s) ((1 : ℝ) • 1) = _
      rw [one_smul]
      rfl
    have hnorm : (g.edist p y).toReal ^ 2 ≤ 1 := by
      have hd := ENNReal.toReal_lt_of_lt_ofReal hy
      have hz := ENNReal.toReal_nonneg (a := g.edist p y)
      nlinarith
    calc
      (K.flow.metric (0 - s)).inner (q s) (jV q s) (jV q s) ≤
          Real.exp 4 * g.inner (q s) (jV q s) (jV q s) :=
        H.yyD K (by constructor <;> linarith [hs.1, hs.2])
          (q s) (hscalar (q s) (p3c s hs)) (jV q s)
      _ = Real.exp 4 * (g.edist p y).toReal ^ 2 := by
        rw [abx]
        exact congrArg (fun v : ℝ ↦ Real.exp 4 * v) (oM (a s) (hunit s hs))
      _ ≤ Real.exp 4 := by nlinarith [Real.exp_pos (4 : ℝ)]
end PoincareMT.b2k
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M30
noncomputable def yNB
    (hC : kD.{u})
    (L : akC.{u} (acV ⊤))
    {kappa : ℝ} (aaS : 0 < kappa)
    (hnc : cCy L kappa) :
    cS4 L kappa := by
  let C := L.carrier
  letI : Qb C.carrier := C.topologicalSpace
  letI : Qn C.carrier := C.measurableSpace
  letI : Qr C.carrier := C.borelSpace
  letI : Qc (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : Qd (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : Ja C.carrier := L.connectedSpace
  have hsubset : Iic (0 : ℝ) ⊆ acV ⊤ := by
    rw [p8o]
  have hne : (Iic (0 : ℝ)).Nontrivial :=
    ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  let F := Poincare.Geometry.bY.ad8.asr
    L.flow hsubset ordConnected_Iic hne
  have hcomplete (t : ℝ) (ht : t ≤ 0) : mC (F.metric t) :=
    L.complete t (hsubset ht)
  have yZ (t : ℝ) (ht : t ≤ 0) (x : C.carrier) :
      (F.connection t).aaO x :=
    L.au2 t (hsubset ht) x
  have hbounded (a : ℝ) (_ha : a ≤ 0) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a 0, ∀ x : C.carrier,
        (F.connection t).iQ x ≤ K := by
    obtain ⟨K, hK, hbound⟩ := L.c2X
      (Icc a 0) isCompact_Icc (fun _ hs => hsubset hs.2)
    exact ⟨K, hK, fun t ht x => (le_abs_self _).trans (hbound t ht x)⟩
  have yP : ∃ p : C.carrier, 0 < (F.connection 0).aF p := by
    refine ⟨L.base, ?_⟩
    change 0 < (L.flow.connection 0).aF L.base
    rw [L.bC9]
    norm_num
  have mo := yNC
    hC F hcomplete yZ hbounded yP
  let A : oz 3 C.carrier := {
    flow := F
    kappa := kappa
    aqS := aaS
    complete := hcomplete
    au2 := yZ
    a72 := by
      intro t ht
      obtain ⟨K, hK, hbound⟩ := L.c2X
        {t} isCompact_singleton (singleton_subset_iff.mpr (hsubset ht))
      exact ⟨K, hK, fun x => hbound t (mem_singleton t) x⟩
    a6N := by
      intro t ht
      obtain ⟨x, hx⟩ := mo t ht
      refine ⟨x, ?_⟩
      intro hzero
      have hnorm := (F.connection t).bkD x
      rw [hzero, mul_zero] at hnorm
      exact hx.not_ge ((le_abs_self _).trans hnorm)
    asd := by
      intro _ _ t ht p r hr _ acn
      exact hnc t (hsubset ht) p r hr
        (fun _ hs => hsubset (hs.2.trans ht)) acn }
  exact {
    certificate := {
      solution := A
      dct := rfl
      ahN := fun _ _ => rfl }
    domain_eq := p8o
    a9U := fun _ _ => HEq.rfl }
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem u9u
    (P : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x,
      (F.connection t).aaO x)
    (f : M → ℝ)
    (zO : ∀ p : M, ∃ U ∈ 𝓝 (extChartAt (𝓡 3) p p), ∃ C : ℝ≥0,
      LipschitzOnWith C (f ∘ (extChartAt (𝓡 3) p).symm) U)
    (afR : ∀ (γ : ℝ → M) (epsilon : ℝ), 0 < epsilon →
      (F.metric b).og γ (Ioo (-epsilon) (1 + epsilon)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (F.metric b).cV (γ 0)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) ^ 2 / 2)
    (p : M) (hscalar : 0 < (F.connection b).aF p) : False := by
  have hf := (F.metric b).jBt f zO afR
  obtain ⟨fba, hZ⟩ :=
    (F.connection b).oPL hf afR
  exact u9v P hab F yZ
    ((F.connection b).gradient f) fba hZ p hscalar
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
theorem vqX :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [Qn M] [Qr M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (T : aKh g),
        T.iG.epsilon ≤ l8 →
        ∀ (C Q A : ℝ) (η : ℝ → M) (a b : ℝ),
          T.cap.aan ≤ C → 0 < Q → a ≤ b →
          Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) →
          MapsTo η (Icc a b) T.carrier →
          η a ∈ T.iG.carrier → η b ∈ T.iG.carrier →
          g.pathELength η a b < ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) →
          D.aF (η a) = 8 * Q →
          32 * (max C 2) ^ 4 * Q < D.aF (η b) →
          ∃ i ∈ T.iG.chain.shape.active, ∃ j ∈ T.iG.chain.shape.active,
            ∃ γ : ℝ → M, γ 0 = (T.iG.chain.b9 i).center ∧
              γ 1 = (T.iG.chain.b9 j).center ∧
              D.aF (γ 0) ≤ 8 * max C 2 * Q ∧
              32 * (max C 2) ^ 3 * Q < D.aF (γ 1) ∧
              D.aF (η b) ≤ max C 2 * D.aF (γ 1) ∧
              Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
              MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
              g.pathELength γ 0 1 = adk g T.carrier (γ 0) (γ 1) ∧
              g.pathELength γ 0 1 ≠ ⊤ ∧
              g.pathELength γ 0 1 <
                ENNReal.ofReal ((A + 2 * bhq T.iG.epsilon C) *
                  Q ^ (-1 / 2 : ℝ)) := by
  obtain ⟨aLY, aja, ePM, ePN⟩ :=
    jCT.{u}
  obtain ⟨avU, aAO, _, bCO⟩ :=
    jCU.{u}
  let l8 := min aLY (min avU bqP)
  refine ⟨l8, lt_min aja (lt_min aAO fgv),
    (min_le_left _ _).trans ePM, ?_⟩
  intro M _ _ _ _ _ _ _ g D T cQ C Q A η a b hcap hQ hab hη hηU hηa hηb hηL hz hy
  have cz0 : T.iG.epsilon ≤ aLY := cQ.trans (min_le_left _ _)
  have bu8 : T.iG.epsilon ≤ avU :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tO : T.iG.epsilon ≤ bqP :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [T.iG.aCZ_chain_union] at hηa hηb
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hηa
  obtain ⟨j, hpj⟩ := mem_iUnion.mp hηb
  have hNi : (T.iG.chain.b9 i.val).carrier ⊆ T.carrier := by
    apply Subset.trans _ T.iG_subset
    rw [T.iG.aCZ_chain_union]
    exact subset_iUnion_of_subset i Subset.rfl
  have hNj : (T.iG.chain.b9 j.val).carrier ⊆ T.carrier := by
    apply Subset.trans _ T.iG_subset
    rw [T.iG.aCZ_chain_union]
    exact subset_iUnion_of_subset j Subset.rfl
  have ets := T.iG.chain.aaX i.val i.property
  have ett := T.iG.chain.aaX j.val j.property
  have hsep := bCO M g D C Q (η a) (η b) hQ hz hy
  have hdisj := hsep.1 (T.iG.chain.b9 i.val) (T.iG.chain.b9 j.val)
    (ets.trans_le bu8) (ett.trans_le bu8) hpi hpj
  have vus := hsep.2.2.2.2 T.cap (T.iG.chain.b9 i.val) (T.iG.chain.b9 j.val)
    (hcap.trans (le_max_left C 2))
    (ets.trans_le bu8) (ett.trans_le bu8) hpi hpj
  obtain ⟨_, _, _, _, nW, _, _, α, hα0, hα1, hα, hαN, hαL⟩ :=
    ePN T.iG.epsilon C T.iG.epsilon_pos cz0 M g D
      (T.iG.chain.b9 i.val) Q (η a) hQ ets hpi (Or.inl hz)
  obtain ⟨_, _, ihH, _, _, tW, yI, _⟩ :=
    ePN T.iG.epsilon C T.iG.epsilon_pos cz0 M g D
      (T.iG.chain.b9 j.val) Q (η b) hQ ett hpj (Or.inr hy)
  obtain ⟨β, hβ0, hβ1, hβ, hβN, hβL⟩ := yI
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, hσL⟩ :=
    jCV g T.iG.epsilon_pos hQ hab hη hηU hηL
      hα0 hα1 hα (fun t ht => hNi (hαN ht)) hαL
      hβ0 hβ1 hβ (fun t ht => hNj (hβN ht)) hβL
  obtain ⟨γ, hγ0, hγ1, hγ, hγU, bgH, cl7, hγL⟩ :=
    T.loT i.val j.val i.property j.property hdisj vus tO
      zero_le_one hσ hσU hσ0 hσ1 hσL
  refine ⟨i.val, i.property, j.val, j.property, γ, hγ0.trans hσ0, hγ1.trans hσ1,
    ?_, ?_, ?_, hγ, hγU, ?_, cl7, hγL⟩
  · simpa only [hγ0, hσ0] using nW hz
  · simpa only [hγ1, hσ1] using tW hy
  · simpa only [hγ1, hσ1] using ihH
  · simpa only [hγ0, hγ1] using bgH
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.nF
variable {X : Type u} [Qb X]
  [Qc (Qa ℝ (Fin 3)) X] [Qd (𝓡 3) ∞ X]
  {Y : Type v} [Qb Y]
  [Qc (Qa ℝ (Fin 3)) Y] [Qd (𝓡 3) ∞ Y]
  {g : RiemannianMetric 3 X} {h : RiemannianMetric 3 Y}
theorem oUv
    (L : d9 g) (N : d9 h) (e : Qz X Y)
    (he : L.carrier ⊆ e.source) {T : Set Y} (hmap : MapsTo e L.carrier T)
    (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (aaW : e '' L.lK = range (fun q => N.cO (q, f q)))
    (xO : ∀ z ∈ N.avK f,
      connectedComponentIn (T \ range (fun q => N.cO (q, f q))) z =
        N.avK f)
    {x₀ x₁ : X} (hx₀ : x₀ ∈ L.avK (fun _ => 0))
    (hx₁ : x₁ ∈ L.aOA (fun _ => 0)) :
    e x₀ ∈ N.avK f ↔ e x₁ ∉ N.avK f := by
  have hzero (q : aZ) : (0 : ℝ) ∈ Ioo (-L.epsilon⁻¹) L.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr L.epsilon_pos), inv_pos.mpr L.epsilon_pos⟩
  have cAU {x : X} (hx : x ∈ L.avK (fun _ => 0)) :
      x ∉ L.lK := by
    intro hS
    exact (ne_of_lt hx.2) ((L.bqW hx.1).mp hS)
  have bPu {x : X} (hx : x ∈ L.aOA (fun _ => 0)) :
      x ∉ L.lK := by
    intro hS
    exact (ne_of_gt hx.2) ((L.bqW hx.1).mp hS)
  have himage {B : Set X} (hB : B ⊆ L.carrier)
      (kO : ∀ x ∈ B, x ∉ L.lK) :
      e '' B ⊆ T \ range (fun q => N.cO (q, f q)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hmap (hB hx), ?_⟩
    rw [← aaW]
    rintro ⟨z, hz, heq⟩
    exact kO x hx (e.injOn (he (L.abQ hz)) (he (hB hx)) heq ▸ hz)
  have dB8 := himage (B := L.avK (fun _ => 0))
    (fun _ hx => hx.1) (fun _ hx => cAU hx)
  have b58 := himage (B := L.aOA (fun _ => 0))
    (fun _ hx => hx.1) (fun _ hx => bPu hx)
  have dRA : IsPreconnected (e '' L.avK (fun _ => 0)) :=
    (L.eP2 _ continuous_const hzero).isPreconnected.image e
      (e.continuousOn.mono (fun _ hx => he hx.1))
  have ePP : IsPreconnected (e '' L.aOA (fun _ => 0)) :=
    (L.fO0 _ continuous_const hzero).isPreconnected.image e
      (e.continuousOn.mono (fun _ hx => he hx.1))
  have oVL {y : Y} (hy : y ∈ e '' L.avK (fun _ => 0)) :
      e x₀ ∈ N.avK f ↔ y ∈ N.avK f :=
    dRA.lnM dB8 xO
      (mem_image_of_mem e hx₀) hy
  have oVM {y : Y} (hy : y ∈ e '' L.aOA (fun _ => 0)) :
      e x₁ ∈ N.avK f ↔ y ∈ N.avK f :=
    ePP.lnM b58 xO
      (mem_image_of_mem e hx₁) hy
  have hsplit {y : Y} (hy : y ∈ e '' L.carrier)
      (r7 : y ∉ range (fun q => N.cO (q, f q))) :
      y ∈ e '' L.avK (fun _ => 0) ∨ y ∈ e '' L.aOA (fun _ => 0) := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hne : (L.dD x).2 ≠ 0 := by
      intro hz
      apply r7
      rw [← aaW]
      exact mem_image_of_mem e ((L.bqW hx).mpr hz)
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact Or.inl ⟨x, ⟨hx, hn⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hp⟩, rfl⟩
  have hopen := e.isOpen_image_of_subset_source L.rO he
  have hbase : e L.center ∈ range (fun q => N.cO (q, f q)) := by
    rw [← aaW]
    exact mem_image_of_mem e L.aay
  obtain ⟨q, hq⟩ := hbase
  change N.cO (q, f q) = e L.center at hq
  have etR : N.cO (q, f q) ∈ e '' L.carrier := by
    rw [hq]
    exact mem_image_of_mem e (L.abQ L.aay)
  obtain ⟨y₀, hy₀, oVN, vqn⟩ := lrt
    N f hopen q etR (hdom q) (kappa := 1) (Or.inl rfl)
  obtain ⟨y₁, hy₁, vqo, ae3p⟩ := lrt
    N f hopen q etR (hdom q) (kappa := -1) (Or.inr rfl)
  have oVO : a1L N f y₀ < 0 := by simpa only [one_mul] using vqn
  have oVP : 0 < a1L N f y₁ := by linarith
  have hy₀F : y₀ ∈ N.avK f := ⟨oVN, sub_neg.mp oVO⟩
  have oVQ : y₁ ∉ N.avK f := by
    intro hF
    exact (not_lt_of_ge (sub_nonpos.mpr hF.2.le)) oVP
  have vqp := hsplit hy₀ (fun hS => (ne_of_lt oVO)
    ((eQb N hdom oVN).mpr hS))
  have vqq := hsplit hy₁ (fun hS => (ne_of_gt oVP)
    ((eQb N hdom vqo).mpr hS))
  constructor
  · intro h₀ h₁
    rcases vqq with hy | hy
    · exact oVQ ((oVL hy).mp h₀)
    · exact oVQ ((oVM hy).mp h₁)
  · intro h₁
    by_contra h₀
    rcases vqp with hy | hy
    · exact h₀ ((oVL hy).mpr hy₀F)
    · exact h₁ ((oVM hy).mpr hy₀F)
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qn M] [Qr M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vau
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (D : aO g) (hR : ContinuousOn D.aF T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        D.aF y ≤ 2 * D.aF z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D.aF x)
    {B : ℝ} (hB : 0 < B) (hdiam : aog g (U : Set M) ≤ ENNReal.ofReal B)
    (cQ : T.epsilon ≤ bqP)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∃ E : UniformSpace.Completion U,
      let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
      E ∉ Set.range ((↑) : U → UniformSpace.Completion U) ∧
      Continuous r ∧ (∀ x : U, 0 < r x) ∧
      (∀ x y : U, |r x - r y| ≤ dist x y ∧ dist x y ≤ r x + r y) ∧
      (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
        ∀ x : U, c < (A.inverse x).2 → r x < eta) ∧
      (∀ q : ℕ → U, Tendsto (fun n => (A.inverse (q n)).2) atTop (𝓝 1) →
        Tendsto (fun n => (q n : UniformSpace.Completion U)) atTop (𝓝 E)) ∧
      ∃ i ∈ T.chain.shape.active, ∃ (f : M → ℝ) (b : ℝ), 1 / 2 < b ∧ b < 1 ∧
        ContinuousOn f T.carrier ∧
        (∀ x ∈ T.carrier, f x = 0 ↔ x ∈ (T.chain.b9 i).lK) ∧
        (T.chain.b9 i).carrier ⊆ (U : Set M) ∧
        (∀ x ∈ T.carrier, b < (A.inverse x).2 → 0 < f x) ∧
        (∀ p q : U, 0 < f p → 0 < f q →
          ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
            (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
              (ag0 g U).edist (mu s) (mu t) =
                ENNReal.ofReal |s - t| * (ag0 g U).edist p q) ∧
        ∀ p : U, 0 < f p → ∃ gamma : ℝ → U,
          gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
          (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
            dist (gamma s) (gamma t) = |s - t|) ∧
          (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
          ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (A.inverse (gamma t)).2 := by
  classical
  let := aD6 g U hfinite
  let gU := ag0 g U
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  have hed (x y : U) : gU.edist x y = ENNReal.ofReal (dist x y) := by
    change edist x y = _
    exact edist_dist x y
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have ju : Continuous (fun x : U => (A.inverse x).2) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((continuous_snd.comp_continuousOn A.yF.continuousOn).mono hUV)
  have hbelow (x : U) : (A.inverse x).2 < 1 :=
    (A.auh x (hUV x.property)).2.2
  obtain ⟨E, ⟨abY, htail, gye, afe, mo, adp⟩, _hunique⟩ :=
    vsX T A U hU hA D hR hratio bjc hB hdiam hfinite
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  obtain ⟨i, hi, f, b, dn7, hb1, hf, hzero, hNU, tW, aDQ⟩ :=
    vqP T A U hU hA D.aF hR hratio
      bjc cQ hfinite
  refine ⟨E, abY, afe, mo, adp, htail, gye,
    i, hi, f, b, dn7, hb1, hf, hzero, hNU, tW, aDQ, ?_⟩
  intro p hp
  let a : ℝ := r p
  have ha : 0 < a := mo p
  have hpoint (n : ℕ) : ∃ q : U, b < (A.inverse q).2 ∧
      (A.inverse p).2 < (A.inverse q).2 ∧
      1 - 1 / ((n : ℝ) + 1) < (A.inverse q).2 := by
    let c : ℝ := max (max b (A.inverse p).2) (1 - 1 / ((n : ℝ) + 1))
    have oW : 1 - 1 / ((n : ℝ) + 1) < 1 := by
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hcpos : 0 < c :=
      lt_max_of_lt_left (lt_max_of_lt_left (lt_trans (by norm_num) dn7))
    have hc1 : c < 1 := max_lt (max_lt hb1 (hbelow p)) oW
    obtain ⟨q, hq⟩ := A.c07 true hcpos hc1
    have etX := (A.aIl true hcpos hc1).mp hq
    have hcb : b ≤ c := (le_max_left _ _).trans (le_max_left _ _)
    have hcp : (A.inverse p).2 ≤ c := (le_max_right _ _).trans (le_max_left _ _)
    have hcl : 1 - 1 / ((n : ℝ) + 1) ≤ c := le_max_right _ _
    have hqU : q ∈ (U : Set M) := by
      rw [hU]
      exact (A.aIl true (by norm_num) (by norm_num)).mpr
        ⟨etX.1, dn7.trans (hcb.trans_lt etX.2)⟩
    exact ⟨⟨q, hqU⟩, hcb.trans_lt etX.2, hcp.trans_lt etX.2,
      hcl.trans_lt etX.2⟩
  choose q hqb hqp jEg using hpoint
  have ao2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have a9a : Tendsto (fun n => (A.inverse (q n)).2) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ao2 tendsto_const_nhds
      (fun n => (jEg n).le) (fun n => (hbelow (q n)).le)
  have hqE := gye q a9a
  let length (n : ℕ) : ℝ := dist p (q n)
  have cgo (n : ℕ) : 0 < length n := by
    apply dist_pos.mpr
    intro hpq
    have h := hqp n
    rw [← hpq] at h
    exact (lt_irrefl _) h
  have uj : Tendsto length atTop (𝓝 a) := by
    change Tendsto (fun n => dist p (q n)) atTop
      (𝓝 (dist (p : UniformSpace.Completion U) E))
    simpa only [UniformSpace.Completion.dist_eq] using
      (tendsto_const_nhds (x := (p : UniformSpace.Completion U))).dist hqE
  have aDz : Tendsto (fun n => r (q n)) atTop (𝓝 0) := by
    change Tendsto (fun n => dist (q n : UniformSpace.Completion U) E) atTop (𝓝 0)
    simpa only [dist_self] using hqE.dist (tendsto_const_nhds (x := E))
  choose mu eQh fPE _hmuContinuous igD gzi using fun n =>
    aDQ p (q n) hp (tW (q n) (hUV (q n).property) (hqb n))
  have hunit (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (mu n s) (mu n t) = |s - t| * length n := by
    have h := gzi n s hs t ht
    rw [hed, hed, ← ENNReal.ofReal_mul (abs_nonneg (s - t))] at h
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (mul_nonneg (abs_nonneg _) (cgo n).le)).mp h
  let arc (n : ℕ) (t : ℝ) : U := mu n (t / length n)
  have axB (n : ℕ) : arc n 0 = p := by
    simpa only [arc, zero_div] using eQh n
  have ao4 (n : ℕ) : arc n (length n) = q n := by
    simpa only [arc, div_self (cgo n).ne'] using fPE n
  have apA (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (length n)) :
      t / length n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 (cgo n).le, (div_le_one (cgo n)).mpr ht.2⟩
  have etf (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (length n))
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (length n)) :
      dist (arc n s) (arc n t) = |s - t| := by
    change dist (mu n (s / length n)) (mu n (t / length n)) = _
    rw [hunit n _ (apA n s hs) _ (apA n t ht),
      ← sub_div, abs_div, abs_of_pos (cgo n),
      div_mul_cancel₀ _ (cgo n).ne']
  have gyh (n : ℕ) (t : ℝ) : (3 / 4 : ℝ) ≤ (A.inverse (arc n t)).2 :=
    igD n (t / length n)
  have ig5 (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (length n)) :
      a - t ≤ r (arc n t) ∧ r (arc n t) ≤ length n - t + r (q n) := by
    have hstart := etf n 0 ⟨le_rfl, (cgo n).le⟩ t ht
    rw [axB n] at hstart
    have cAg : dist p (arc n t) = t := by
      simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hstart
    have j6 := etf n t ht (length n) ⟨(cgo n).le, le_rfl⟩
    rw [ao4 n] at j6
    have bvD : dist (arc n t) (q n) = length n - t := by
      simpa only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using j6
    have nW := (le_abs_self (r p - r (arc n t))).trans (adp p (arc n t)).1
    have apz := (le_abs_self (r (arc n t) - r (q n))).trans
      (adp (arc n t) (q n)).1
    rw [cAg] at nW
    rw [bvD] at apz
    change r p - t ≤ r (arc n t) ∧ r (arc n t) ≤ length n - t + r (q n)
    constructor <;> linarith
  have hprefix : ∀ T0 : ℝ, 0 < T0 → T0 < a →
      ∃ K : Set U, IsCompact K ∧
        ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) T0, arc n t ∈ K := by
    intro T0 _hT0 oWx
    obtain ⟨d, _hdhalf, hd1, avF⟩ := htail ((a - T0) / 2)
      (half_pos (sub_pos.mpr oWx))
    let upper : ℝ := max d (3 / 4 : ℝ)
    have j4 : upper < 1 := max_lt hd1 (by norm_num)
    have dza : IsCompact (A.bTj (3 / 4) upper) :=
      A.etu (by norm_num) j4
    have hKU : A.bTj (3 / 4) upper ⊆ (U : Set M) := by
      intro x hx
      have eQo := (A.b1o (by norm_num) j4).mp hx
      rw [hU]
      exact (A.aIl true (by norm_num) (by norm_num)).mpr
        ⟨eQo.1, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le eQo.2.1⟩
    let K : Set U := (Subtype.val : U → M) ⁻¹' A.bTj (3 / 4) upper
    have hK : IsCompact K :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' dza
        (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
    refine ⟨K, hK, ?_⟩
    filter_upwards [uj.eventually (lt_mem_nhds oWx)] with n hn
    intro t ht
    have hbound := (ig5 n t ⟨ht.1, ht.2.trans hn.le⟩).1
    have lsx : (A.inverse (arc n t)).2 ≤ d := by
      apply le_of_not_gt
      intro vs4
      have vs5 := avF (arc n t) vs4
      change r (arc n t) < (a - T0) / 2 at vs5
      linarith [ht.2]
    change (arc n t : M) ∈ A.bTj (3 / 4) upper
    exact (A.b1o (by norm_num) j4).mpr
      ⟨hUV (arc n t).property, gyh n t, lsx.trans (le_max_left _ _)⟩
  obtain ⟨gamma, axj, lrY, eQg, oWy⟩ :=
    oRw ha uj
      (Eventually.of_forall axB) hprefix etf
  have da9 : ∀ t ∈ Ico (0 : ℝ) a, r (gamma t) = a - t := by
    apply oRx (r := r) afe uj aDz oWy
    intro t ht
    exact (uj.eventually (lt_mem_nhds ht.2)).mono fun n hn =>
      ig5 n t ⟨ht.1, hn.le⟩
  refine ⟨gamma, axj, lrY, eQg, da9, ?_⟩
  intro t ht
  apply ge_of_tendsto ((ju.tendsto (gamma t)).comp (oWy t ht))
  exact Eventually.of_forall fun n => gyh n t
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vtg
    {Y : Type*} [MetricSpace Y] (E : UniformSpace.Completion Y)
    {p q : Y} {gamma : ℝ → Y} (h0 : gamma 0 = p) (h1 : gamma 1 = q)
    (d7 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (gamma s) (gamma t) = |s - t| * dist p q) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      dist (gamma t : UniformSpace.Completion Y) E ≤
        dist (p : UniformSpace.Completion Y) E +
          dist (q : UniformSpace.Completion Y) E := by
  intro t ht
  have hstart := d7 0 (by norm_num) t ht
  rw [h0] at hstart
  have cAg : dist p (gamma t) = t * dist p q := by
    simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hstart
  have j6 := d7 t ht 1 (by norm_num)
  rw [h1] at j6
  have bvD : dist (gamma t) q = (1 - t) * dist p q := by
    simpa only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using j6
  have hp := dist_triangle (gamma t : UniformSpace.Completion Y)
    (p : UniformSpace.Completion Y) E
  have hq := dist_triangle (gamma t : UniformSpace.Completion Y)
    (q : UniformSpace.Completion Y) E
  have hpq := dist_triangle_right (p : UniformSpace.Completion Y)
    (q : UniformSpace.Completion Y) E
  rw [UniformSpace.Completion.dist_eq, dist_comm (gamma t) p, cAg] at hp
  rw [UniformSpace.Completion.dist_eq, bvD] at hq
  rw [UniformSpace.Completion.dist_eq] at hpq
  nlinarith
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qn M] [Qr M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vav
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (i : ℤ) (f : M → ℝ) (hf : ContinuousOn f T.carrier)
    (hzero : ∀ x ∈ T.carrier, f x = 0 ↔ x ∈ (T.chain.b9 i).lK)
    (hNU : (T.chain.b9 i).carrier ⊆ (U : Set M))
    {b : ℝ} (hb : b < 1)
    (tW : ∀ x ∈ T.carrier, b < (A.inverse x).2 → 0 < f x)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ E : UniformSpace.Completion U,
      E ∉ Set.range ((↑) : U → UniformSpace.Completion U) →
      (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
        ∀ x : U, c < (A.inverse x).2 → dist (x : UniformSpace.Completion U) E < eta) →
      ∃ alpha : ℝ, 0 < alpha ∧
        (∃ z : U, (z : M) ∈ (T.chain.b9 i).lK ∧
          dist (z : UniformSpace.Completion U) E = alpha) ∧
        (∀ z : U, (z : M) ∈ (T.chain.b9 i).lK →
          alpha ≤ dist (z : UniformSpace.Completion U) E) ∧
        (∀ x q : U, f x ≤ 0 → 0 < f q →
          alpha - dist (q : UniformSpace.Completion U) E ≤ dist x q) ∧
        (∀ x : U, f x ≤ 0 → alpha ≤ dist (x : UniformSpace.Completion U) E) ∧
        ∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x := by
  classical
  let := aD6 g U hfinite
  intro E abY htail
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  let gU := ag0 g U
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  have hed (x y : U) : gU.edist x y = ENNReal.ofReal (dist x y) := by
    change edist x y = _
    exact edist_dist x y
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have afe : Continuous r :=
    (UniformSpace.Completion.continuous_coe U).dist continuous_const
  have mo (x : U) : 0 < r x :=
    dist_pos.mpr fun hx => abY ⟨x, hx⟩
  have adp (x y : U) :
      |r x - r y| ≤ dist x y ∧ dist x y ≤ r x + r y := by
    constructor
    · simpa only [UniformSpace.Completion.dist_eq] using
        abs_dist_sub_le (x : UniformSpace.Completion U) (y : UniformSpace.Completion U) E
    · simpa only [UniformSpace.Completion.dist_eq] using
        dist_triangle_right (x : UniformSpace.Completion U) (y : UniformSpace.Completion U) E
  let S : Set U := (Subtype.val : U → M) ⁻¹' (T.chain.b9 i).lK
  let center : U := ⟨(T.chain.b9 i).center,
    hNU ((T.chain.b9 i).abQ (T.chain.b9 i).aay)⟩
  have lsB : S.Nonempty := ⟨center, (T.chain.b9 i).aay⟩
  have hScompact : IsCompact S :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (T.chain.b9 i).ctY
      (fun z hz => ⟨⟨z, hNU ((T.chain.b9 i).abQ hz)⟩, rfl⟩)
  obtain ⟨z0, hz0, ai4⟩ := hScompact.exists_isMinOn lsB afe.continuousOn
  let alpha : ℝ := r z0
  have hmin (z : U) (hz : z ∈ S) : alpha ≤ r z := ai4 hz
  have ig7 (x q : U) (hx : f x ≤ 0) (hq : 0 < f q) :
      alpha - r q ≤ dist x q := by
    apply le_of_not_gt
    intro hbad
    have aUe : 0 < alpha - r q := lt_of_le_of_lt dist_nonneg hbad
    have hdist : gU.edist x q < ENNReal.ofReal (alpha - r q) := by
      rw [hed]
      exact (ENNReal.ofReal_lt_ofReal_iff aUe).mpr hbad
    obtain ⟨gamma, h0, h1, kN, uj⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hdist
    have ju : ContinuousOn (fun t => f (gamma t)) (Icc (0 : ℝ) 1) :=
      hf.comp (continuous_subtype_val.comp_continuousOn kN.continuousOn)
        (fun t (_ : t ∈ Icc (0 : ℝ) 1) => hUV (gamma t).property)
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one ju
      (show 0 ∈ Icc (f (gamma 0)) (f (gamma 1)) from
        ⟨by simpa only [h0] using hx, by simpa only [h1] using hq.le⟩)
    have htS : gamma t ∈ S :=
      (hzero (gamma t) (hUV (gamma t).property)).mp hft
    have aao := (le_abs_self (r (gamma t) - r q)).trans (adp (gamma t) q).1
    have alQ : ENNReal.ofReal (alpha - r q) ≤ gU.edist (gamma t) q := by
      rw [hed]
      exact ENNReal.ofReal_le_ofReal (by linarith [hmin (gamma t) htS])
    have dbs : gU.edist (gamma t) q ≤ gU.pathELength gamma t 1 :=
      Manifold.riemannianEDist_le_pathELength
        (kN.mono (Icc_subset_Icc ht.1 le_rfl)) rfl h1 ht.2
    have ajC : gU.pathELength gamma t 1 ≤ gU.pathELength gamma 0 1 :=
      Manifold.pathELength_mono ht.1 le_rfl
    exact (not_lt_of_ge (alQ.trans (dbs.trans ajC))) uj
  have avZ (x : U) (hx : f x ≤ 0) : alpha ≤ r x := by
    apply le_of_not_gt
    intro ae3F
    obtain ⟨c, _hchalf, hc1, avF⟩ := htail ((alpha - r x) / 4) (by linarith)
    let d : ℝ := max (max b c) (3 / 4 : ℝ)
    have akF : 0 < d := lt_max_of_lt_right (by norm_num)
    have hd1 : d < 1 := max_lt (max_lt hb hc1) (by norm_num)
    obtain ⟨q0, hq0⟩ := A.c07 true akF hd1
    have etX := (A.aIl true akF hd1).mp hq0
    have hqU : q0 ∈ (U : Set M) := by
      rw [hU]
      exact (A.aIl true (by norm_num) (by norm_num)).mpr
        ⟨etX.1, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans
          ((le_max_right _ _).trans_lt etX.2)⟩
    let q : U := ⟨q0, hqU⟩
    have hqb : b < (A.inverse q).2 :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans_lt etX.2
    have hqc : c < (A.inverse q).2 :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt etX.2
    have lsD : 0 < f q := tW q (hUV q.property) hqb
    have b8V : r q < (alpha - r x) / 4 := avF q hqc
    have mD := ig7 x q hx lsD
    have j4 := (adp x q).2
    linarith
  refine ⟨alpha, mo z0, ⟨z0, hz0, rfl⟩, hmin, ig7, avZ, ?_⟩
  intro x hx
  exact lt_of_not_ge fun hfx => (not_le_of_gt hx) (avZ x hfx)
omit [Qn M] [Qr M] [T3Space M] in
theorem oR7
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ),
      (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
      (∀ p q : U, 0 < f p → 0 < f q →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (mu s) (mu t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
      ∀ p q : U,
        dist (p : UniformSpace.Completion U) E < alpha →
        dist (q : UniformSpace.Completion U) E < alpha →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (mu s) (mu t) = |s - t| * dist p q) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            dist (mu t : UniformSpace.Completion U) E ≤
              dist (p : UniformSpace.Completion U) E +
                dist (q : UniformSpace.Completion U) E := by
  let := aD6 g U hfinite
  intro E alpha avZ aDQ p q hp hq
  obtain ⟨mu, h0, h1, afe, jG, d7⟩ :=
    aDQ p q (avZ p hp) (avZ q hq)
  let gU := ag0 g U
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  have hed (x y : U) : gU.edist x y = ENNReal.ofReal (dist x y) := by
    change edist x y = _
    exact edist_dist x y
  have hreal (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (mu s) (mu t) = |s - t| * dist p q := by
    have h := d7 s hs t ht
    rw [hed, hed, ← ENNReal.ofReal_mul (abs_nonneg (s - t))] at h
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (mul_nonneg (abs_nonneg _) dist_nonneg)).mp h
  exact ⟨mu, h0, h1, afe, jG, hreal,
    vtg E h0 h1 hreal⟩
omit [Qn M] [Qr M] [T3Space M] in
theorem veN
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ),
      (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
      (∀ p q : U, 0 < f p → 0 < f q →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (mu s) (mu t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
      ∀ p q : U,
        dist (p : UniformSpace.Completion U) E < alpha →
        dist (q : UniformSpace.Completion U) E < alpha →
        ∃ nu : ℝ → U, nu 0 = p ∧ nu 1 = q ∧
          (ag0 g U).og nu (Icc 0 1) ∧
          ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ nu (Icc 0 1) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (3 / 4 : ℝ) ≤ (A.inverse (nu t)).2) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (nu s) (nu t) = ENNReal.ofReal
              (|s - t| * ((ag0 g U).edist p q).toReal)) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            dist (nu t : UniformSpace.Completion U) E ≤
              dist (p : UniformSpace.Completion U) E +
                dist (q : UniformSpace.Completion U) E := by
  let := aD6 g U hfinite
  intro E alpha avZ aDQ p q hp hq
  have a49 (x y : U) :
      (ag0 g U).edist x y = ENNReal.ofReal (dist x y) := by
    rw [a2Z, ← fg9 g U hfinite,
      edist_dist]
  obtain ⟨mu, h0, h1, afe, jG, d7, aao⟩ :=
    oR7
      T A U f hfinite E alpha avZ aDQ p q hp hq
  obtain ⟨nu, hnu, heq, hsmooth⟩ :=
    vsE g U hfinite
      (L := dist p q) dist_nonneg afe.continuousOn d7
  refine ⟨nu, (heq (by norm_num)).trans h0, (heq (by norm_num)).trans h1,
    hnu, hsmooth, ?_, ?_, ?_⟩
  · intro t ht
    rw [heq ht]
    exact jG t
  · intro s hs t ht
    rw [heq hs, heq ht, a49, a49,
      ENNReal.toReal_ofReal dist_nonneg, d7 s hs t ht]
  · intro t ht
    rw [heq ht]
    exact aao t ht
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vvi (N N' : d9 g)
    {sigma lo a hi : ℝ} (oO : sigma = 1 ∨ sigma = -1)
    (hlo : -N.epsilon⁻¹ ≤ lo) (hhi : hi ≤ N.epsilon⁻¹)
    (hla : lo < a) (hah : a < hi)
    {f : aZ → ℝ} (hf : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ p, f p ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hrange : range (fun p : aZ => N.cO (p, sigma * a)) =
      range (fun p : aZ => N'.cO (p, f p)))
    (w7 : b1v N sigma lo hi ⊆ N'.carrier)
    (lZ : N'.center ∈ closure (b1v N sigma a hi))
    (vvj : N'.center ∉ N.carrier) :
    ∃ kappa : ℝ, (kappa = 1 ∨ kappa = -1) ∧
      0 < kappa * a1L N' f N'.center ∧
      ∀ x ∈ b1v N sigma lo hi,
        (0 < kappa * a1L N' f x ↔ a < sigma * (N.dD x).2) ∧
        (kappa * a1L N' f x < 0 ↔ sigma * (N.dD x).2 < a) := by
  let T := b1v N sigma lo hi
  let O := b1v N sigma a hi
  let I := b1v N sigma lo a
  have ha : sigma * a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rcases oO with rfl | rfl
    · change -N.epsilon⁻¹ < 1 * a ∧ 1 * a < N.epsilon⁻¹
      simpa only [one_mul] using And.intro (hlo.trans_lt hla) (hah.trans_le hhi)
    · constructor <;> nlinarith
  have hOT : O ⊆ T := fun x hx => ⟨hx.1, hla.trans hx.2.1, hx.2.2⟩
  have hIT : I ⊆ T := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hah⟩
  have hzero (x : M) (hx : x ∈ T) :
      a1L N' f x = 0 ↔ sigma * (N.dD x).2 = a := by
    have h := eQb N' hdom (w7 hx)
    rw [← hrange] at h
    exact h.trans (ls8 N oO ha hx.1)
  have hpN : N'.center ∈ N'.carrier :=
    N'.abQ N'.aay
  have hpne : a1L N' f N'.center ≠ 0 := by
    intro hz
    have hmem := (eQb N' hdom hpN).mp hz
    rw [← hrange] at hmem
    obtain ⟨p, hp⟩ := hmem
    exact vvj (hp ▸ N.acj ⟨mem_univ _, ha⟩)
  obtain ⟨kappa, aaS, hp⟩ : ∃ kappa : ℝ, (kappa = 1 ∨ kappa = -1) ∧
      0 < kappa * a1L N' f N'.center := by
    rcases lt_or_gt_of_ne hpne with hn | hp
    · exact ⟨-1, Or.inr rfl, by nlinarith⟩
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hp⟩
  let F : M → ℝ := fun x => kappa * a1L N' f x
  have cIE : kappa ≠ 0 := by rcases aaS with rfl | rfl <;> norm_num
  have hF : Qe F N'.carrier :=
    continuousOn_const.mul (jEv N' hf)
  have vvk : IsPreconnected O :=
    oW5 N oO (hlo.trans hla.le) hhi
  have vvl : IsPreconnected I :=
    oW5 N oO hlo (hah.le.trans hhi)
  have dA8 (x : M) (hx : x ∈ O) : F x ≠ 0 := by
    intro hz
    have hq : a1L N' f x = 0 := (mul_eq_zero.mp hz).resolve_left cIE
    exact (ne_of_gt hx.2.1) ((hzero x (hOT hx)).mp hq)
  have hIne (x : M) (hx : x ∈ I) : F x ≠ 0 := by
    intro hz
    have hq : a1L N' f x = 0 := (mul_eq_zero.mp hz).resolve_left cIE
    exact (ne_of_lt hx.2.2) ((hzero x (hIT hx)).mp hq)
  have b0D : IsOpen (N'.carrier ∩ F ⁻¹' Ioi 0) :=
    hF.isOpen_inter_preimage N'.rO isOpen_Ioi
  obtain ⟨y, hyP, hyO⟩ := mem_closure_iff.mp lZ
    (N'.carrier ∩ F ⁻¹' Ioi 0) b0D ⟨hpN, hp⟩
  have mo (x : M) (hx : x ∈ O) : 0 < F x :=
    vvk.lt_of_ne (hF.mono (hOT.trans w7)) dA8 ⟨y, hyO, hyP.2⟩ hx
  let p0 : aZ := (N.dD N.center).1
  let z0 : M := N.cO (p0, sigma * a)
  have hzN : z0 ∈ N.carrier := N.acj ⟨mem_univ _, ha⟩
  have cmo : sigma * (N.dD z0).2 = a :=
    (ls8 N oO ha hzN).mp ⟨p0, rfl⟩
  have hzT : z0 ∈ T := ⟨hzN, by rw [cmo]; exact hla, by rw [cmo]; exact hah⟩
  have vvm : z0 ∈ range (fun p : aZ => N'.cO (p, f p)) := by
    rw [← hrange]
    exact ⟨p0, rfl⟩
  obtain ⟨theta, lX⟩ := vvm
  change N'.cO (theta, f theta) = z0 at lX
  have ct4 : N'.cO (theta, f theta) ∈ T := lX.symm ▸ hzT
  obtain ⟨y, hyT, _, bTc⟩ := lrt N' f
    (vuR N sigma lo hi) theta ct4
    (hdom theta) aaS
  have hya : sigma * (N.dD y).2 < a := by
    rcases lt_trichotomy (sigma * (N.dD y).2) a with h | h | h
    · exact h
    · have hq : a1L N' f y = 0 := (hzero y hyT).mpr h
      rw [hq, mul_zero] at bTc
      exact (lt_irrefl (0 : ℝ) bTc).elim
    · have hpos := mo y ⟨hyT.1, h, hyT.2.2⟩
      exact ((not_lt_of_ge bTc.le) hpos).elim
  have abH (x : M) (hx : x ∈ I) : F x < 0 :=
    vvl.gt_of_ne (hF.mono (hIT.trans w7)) hIne
      ⟨y, ⟨hyT.1, hyT.2.1, hya⟩, bTc⟩ hx
  refine ⟨kappa, aaS, hp, ?_⟩
  intro x hx
  change (0 < F x ↔ a < sigma * (N.dD x).2) ∧
    (F x < 0 ↔ sigma * (N.dD x).2 < a)
  rcases lt_trichotomy (sigma * (N.dD x).2) a with h | h | h
  · have hn := abH x ⟨hx.1, hx.2.1, h⟩
    exact ⟨iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge h.le), iff_of_true hn h⟩
  · have hz : F x = 0 := by
      change kappa * a1L N' f x = 0
      rw [(hzero x hx).mpr h, mul_zero]
    simp only [hz, h, lt_self_iff_false, iff_self, and_self]
  · have hp := mo x ⟨hx.1, h, hx.2.2⟩
    exact ⟨iff_of_true hp h, iff_of_false (not_lt_of_ge hp.le) (not_lt_of_ge h.le)⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point}
theorem vFD (j5 : aaM.{u} n)
    (q : zH G T a b x y) (hmin : ajV q)
    (p : zH G T a c x (q.curve c)) (hc : c < b)
    (afT : ag5 G p =
      ag5 G (cmv q c p.ad4 hc.le))
    {Rp : agU G p} {Rq : agU G q}
    (Vp : aoo G p Rp) (Vq : aoo G q Rq)
    (hleft : Vp.cms) (hfix : b1C Vq)
    (hjoin : ∀ u ∈ Vp.afZ ∩ Vq.afZ, Vp.family c u = Vq.family c u) :
    IsLocalMin (fun u => a5G Vp u + a5G Vq u -
      a5G (iit Vq p.ad4 hc.le) u) 0 := by
  have hzero : (0 : ℝ) ∈ Vp.afZ ∩ Vq.afZ := by
    rw [Vp.afZ_eq, Vq.afZ_eq]
    exact ⟨⟨neg_lt_zero.mpr Vp.radius_pos, Vp.radius_pos⟩,
      ⟨neg_lt_zero.mpr Vq.radius_pos, Vq.radius_pos⟩⟩
  have hP : IsOpen (Vp.afZ ∩ Vq.afZ) := by
    rw [Vp.afZ_eq, Vq.afZ_eq]
    exact isOpen_Ioo.inter isOpen_Ioo
  have hcenter : a5G Vp 0 + a5G Vq 0 -
      a5G (iit Vq p.ad4 hc.le) 0 = ag5 G q := by
    rw [fh4, fh4, fh4, afT]
    ring
  change ∀ᶠ u in 𝓝 (0 : ℝ), _
  filter_upwards [hP.mem_nhds hzero] with u hu
  rw [hcenter]
  let qu := eQE Vq hu.2
    (((Vq.dbI.mp hfix.1) u hu.2).trans q.aTy)
    (((Vq.fia.mp hfix.2) u hu.2).trans q.aQy)
  let pu : zH G T a c x (qu.curve c) := vzw Vp hu.1
    (((Vp.dbI.mp hleft) u hu.1).trans p.aTy) (hjoin u hu)
  have hcomp := jEY j5 q hmin qu pu hc
  have hsplit : a5G (iit Vq p.ad4 hc.le) u +
      (∫ s in c..b, a0I G qu s) = a5G Vq u :=
    intervalIntegral.integral_add_adjacent_intervals
      (cmv qu c p.ad4 hc.le).a7U
      (lwt qu c p.ad4.le hc).a7U
  change ag5 G q ≤ a5G Vp u +
    (∫ s in c..b, a0I G qu s) at hcomp
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
noncomputable def fQe
    (j5 : aaM.{u} n) {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (α : ℝ → G.Point)
    (hα : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b))
    (lB : ∀ s ∈ nU a b,
      G.e9.rW (α s) = T - s ^ 2) :
    zH G T a b (α (Real.sqrt a)) (α (Real.sqrt b)) := by
  let γ := fun τ => α (Real.sqrt τ)
  have hγ := jGo ha hα
  have jGr (τ : ℝ) (hτ : τ ∈ Icc a b) : G.e9.rW (γ τ) = T - τ := by
    dsimp only [γ]
    rw [lB _ ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩,
      Real.sq_sqrt (ha.trans hτ.1)]
  refine {
    akW := ha
    ad4 := hab
    a0H := jGr a ⟨le_rfl, hab.le⟩
    bhl := jGr b ⟨hab.le, le_rfl⟩
    curve := γ
    aTy := rfl
    aQy := rfl
    ay6 := jGr
    bqM := hα.continuousOn.comp Real.continuous_sqrt.continuousOn
      (fun τ hτ => ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩)
    a2Y := hγ.of_le (by simp)
    zP := aEb G γ
    a5B := ?_
    a7U := o1M j5 ha hab hα }
  intro τ hτ
  apply iiy (T := T)
    (((hγ τ hτ).contMDiffAt (isOpen_Ioo.mem_nhds hτ)).mdifferentiableAt (by simp))
  filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
  exact jGr t (Ioo_subset_Icc_self ht)
noncomputable def lxn
    {T a b : ℝ} {x y : G.Point} (p : zH G T a b x y)
    (hγ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ (fun s => p.curve (s ^ 2))
      (nU a b)) : agU G p where
  curve s := p.curve (s ^ 2)
  domain := nU a b
  adn := Subset.rfl
  smooth := hγ
  agrees _ _ := rfl
  ay6 s hs := p.ay6 _ (c1y p hs)
  zP := bcs G (fun s => p.curve (s ^ 2))
    (nU a b)
  doh s hs := by
    change bcs G (fun r => p.curve (r ^ 2))
      (nU a b) s = (2 * s) • p.zP (s ^ 2)
    unfold bcs
    rw [mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := gI n)
      (show nU a b ∈ 𝓝 s from Icc_mem_nhds hs.1 hs.2)]
    exact fQJ p hs
  a5B s hs := o1Q p hγ hs
variable (j5 : aaM.{u} n) {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
  (α : ℝ → G.Point)
  (hα : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b))
  (lB : ∀ s ∈ nU a b,
    G.e9.rW (α s) = T - s ^ 2)
noncomputable def jFn :
    agU G (fQe j5 ha hab α hα lB) :=
  lxn _ (hα.congr (fun s hs => by
    change α (Real.sqrt (s ^ 2)) = α s
    rw [Real.sqrt_sq ((Real.sqrt_nonneg a).trans hs.1)]))
theorem lu1 {s : ℝ} (hs : s ∈ nU a b) :
    (jFn j5 ha hab α hα lB).curve s = α s := by
  change α (Real.sqrt (s ^ 2)) = α s
  rw [Real.sqrt_sq ((Real.sqrt_nonneg a).trans hs.1)]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point}
theorem vye
    (j5 : aaM.{u} n) (p : zH G T a b x y)
    (hp : ajV p) (q : zH G T a b x y)
    {c : ℝ} (hc : c ∈ Ioo a b) :
    btD G T a c x (q.curve c) := by
  refine ⟨⟨_, jEX (cmv q c hc.1 hc.2.le)⟩,
    ⟨ag5 G p - ∫ s in c..b, a0I G q s, ?_⟩⟩
  rintro A ⟨r, rfl⟩
  have hle := jEY j5 p hp q r hc.2
  linarith
theorem vyf
    (j5 : aaM.{u} n) (p : zH G T a b x y)
    (hp : ajV p) :
    ∃ N : Set G.Point, IsOpen N ∧ y ∈ N ∧
      N ⊆ {q | a < T - G.e9.rW q} ∧
      ∀ q ∈ N, T - G.e9.rW q < b →
        btD G T a (T - G.e9.rW q) x q := by
  obtain ⟨N, hN, hy, hNa, arf⟩ := vyg j5 p
  refine ⟨N, hN, hy, hNa, ?_⟩
  intro q hq hqb
  obtain ⟨r, hr⟩ := arf q hq hqb
  have hf := vye j5 p hp r ⟨hNa hq, hqb⟩
  simpa only [hr] using hf
theorem vyh
    {q : G.Point} (r : zH G T a b x q) {N : Set G.Point}
    (hN : N ∈ 𝓝 q) (hf : ContinuousAt (azw G T a x) q)
    (hfinite : ∀ z ∈ N, T - G.e9.rW z < b →
      btD G T a (T - G.e9.rW z) x z) :
    azw G T a x q ≤ ag5 G r / (2 * Real.sqrt b) := by
  have hb : 0 < b := r.akW.trans_lt r.ad4
  have ht : Tendsto (fun d : ℝ => b - d) (𝓝[>] 0) (𝓝 b) := by
    have ht' : Ql (fun d : ℝ => b - d) := continuous_const.sub continuous_id
    simpa only [sub_zero] using ht'.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have htI : Tendsto (fun d : ℝ => b - d) (𝓝[>] 0) (𝓝[Icc a b] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr r.ad4)] with d hd
    exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have aak : Tendsto (fun d : ℝ => r.curve (b - d)) (𝓝[>] 0) (𝓝 q) := by
    simpa only [Function.comp_def, r.aQy] using
      (r.bqM b ⟨r.ad4.le, le_rfl⟩).tendsto.comp htI
  have hnum : Tendsto (fun d : ℝ => ∫ s in a..(b - d), a0I G r s)
      (𝓝[>] 0) (𝓝 (ag5 G r)) := by
    simpa only [one_mul, ag5, a0I] using
      oXZ r.ad4 r.a7U zero_lt_one
  have hden : Tendsto (fun d : ℝ => 2 * Real.sqrt (b - d)) (𝓝[>] 0)
      (𝓝 (2 * Real.sqrt b)) :=
    tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ht)
  have abE := hnum.div hden (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)).ne'
  apply le_of_tendsto_of_tendsto (hf.tendsto.comp aak) abE
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr r.ad4), aak.eventually hN] with d hd hdN
  have hca : a < b - d := by linarith [hd.2]
  have hcb : b - d < b := by linarith [hd.1]
  have lB := r.ay6 (b - d) ⟨hca.le, hcb.le⟩
  have hfin := hfinite (r.curve (b - d)) hdN (by rw [lB, sub_sub_cancel]; exact hcb)
  rw [lB, sub_sub_cancel] at hfin
  have hle := fP0 hfin (cmv r (b - d) hca hcb.le)
  change azw G T a x (r.curve (b - d)) ≤
    (∫ s in a..(b - d), a0I G r s) / (2 * Real.sqrt (b - d))
  unfold azw aQx
  rw [lB, sub_sub_cancel]
  simpa only [ag5, a0I, cmv, iij] using
    div_le_div_of_nonneg_right hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.sqrt_nonneg (b - d)))
theorem vyi {q : G.Point} {N : Set G.Point}
    (hb : 0 < b) (hN : N ∈ 𝓝 q) (hf : ContinuousAt (azw G T a x) q)
    (hfinite : ∀ z ∈ N, T - G.e9.rW z < b →
      btD G T a (T - G.e9.rW z) x z) :
    BddBelow (c0P G T a b x q) := by
  refine ⟨(2 * Real.sqrt b) * azw G T a x q, ?_⟩
  rintro A ⟨r, rfl⟩
  have hle := vyh r hN hf hfinite
  simpa only [mul_comm] using (le_div_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb))).mp hle
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vx6
    (j5 : aaM.{u} n) (hp : ajV p)
    (R : agU G p) {s : ℝ}
    (hs : s ∈ Ioc (Real.sqrt a) (Real.sqrt b)) :
    azw G T a x (R.curve s) =
      (∫ r in Real.sqrt a..s, bI0 R r) / (2 * s) := by
  have hs0 : 0 < s := (Real.sqrt_nonneg a).trans_lt hs.1
  have hsC : s ∈ nU a b := ⟨hs.1.le, hs.2⟩
  rcases lt_or_eq_of_le hs.2 with hlt | rfl
  · have hac : a < s ^ 2 := by
      nlinarith [Real.sq_sqrt p.akW, Real.sqrt_nonneg a, hs.1]
    have hcb : s ^ 2 < b := by
      nlinarith [Real.sq_sqrt (p.akW.trans p.ad4.le), Real.sqrt_nonneg b]
    have hmin := jER j5 p hp (show s ^ 2 ∈ Ioo a b from ⟨hac, hcb⟩)
    have afT := fPU (fPY R hac hcb.le)
    change (∫ r in Real.sqrt a..Real.sqrt (s ^ 2), bI0 R r) =
      ag5 G (cmv p (s ^ 2) hac hcb.le) at afT
    rw [Real.sqrt_sq hs0.le] at afT
    unfold azw
    rw [R.ay6 s hsC, sub_sub_cancel, R.agrees s hsC,
      gzH _ hmin, Real.sqrt_sq hs0.le, afT]
  · have hb : 0 < b := p.akW.trans_lt p.ad4
    have hpoint : R.curve (Real.sqrt b) = y := by
      rw [R.agrees _ hsC, Real.sq_sqrt hb.le, p.aQy]
    unfold azw
    rw [R.ay6 _ hsC, Real.sq_sqrt hb.le, sub_sub_cancel, hpoint,
      gzH p hp, fPU R]
theorem vx5
    (j5 : aaM.{u} n) (hp : ajV p)
    (R : agU G p) :
    HasDerivWithinAt (fun r => azw G T a x (R.curve r))
      ((bI0 R (Real.sqrt b) * (2 * Real.sqrt b) -
        ag5 G p * 2) / (2 * Real.sqrt b) ^ 2)
      (nU a b) (Real.sqrt b) := by
  let C := nU a b
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hb : 0 < b := p.akW.trans_lt p.ad4
  have hs : Real.sqrt b ∈ C := ⟨hab.le, le_rfl⟩
  have hcont := (lud j5 R).continuousOn
  let : Fact (Real.sqrt b ∈ Icc (Real.sqrt a) (Real.sqrt b)) := ⟨hs⟩
  have hderiv := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc (Real.sqrt a) (Real.sqrt b)) (t := Icc (Real.sqrt a) (Real.sqrt b))
    (oXY R)
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (Real.sqrt b))
    (hcont _ hs)
  have hden : HasDerivWithinAt (fun r : ℝ => 2 * r) 2 C (Real.sqrt b) := by
    simpa only [id_eq, mul_one] using (hasDerivWithinAt_id (Real.sqrt b) C).const_mul 2
  have hquot := hderiv.div hden (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)).ne'
  rw [fPU R] at hquot
  apply hquot.congr_of_eventuallyEq_of_mem _ hs
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab)] with r hr hr0
  exact vx6 j5 hp R ⟨hr0, hr.2⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vJD
    (j5 : aaM.{u} n) (x : G.Point)
    {T δ A C : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (kq : ∀ q : G.Point, G.e9.rW q ∈ Icc (T - δ) T →
      bfH G.wC q ≤ C)
    {O : Set G.Point} (hO : IsOpen O) (xQ : x ∈ O) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ δ ∧ ∀ τ ∈ Ioc 0 τ₀, ∀ y : G.Point,
      ∀ p : zH G T 0 τ x y,
        ag5 G p ≤ A * Real.sqrt τ → MapsTo p.curve (Icc 0 τ) O := by
  classical
  let : Qv (EuclideanHalfSpace 1) := by
    change LocallyCompactSpace {v : EuclideanSpace ℝ (Fin 1) // 0 ≤ v 0}
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v 0) := by fun_prop
    exact (isClosed_le continuous_const hc).locallyCompactSpace
  let : Qv
      (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n))) :=
    inferInstanceAs (Qv
      (EuclideanHalfSpace 1 × Qa ℝ (Fin n)))
  let : Qv G.Point := ChartedSpace.locallyCompactSpace
    (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n))) G.Point
  obtain ⟨b, U, lift, hU, hxU, hlift, hright, lB⟩ := cbj G x
  obtain ⟨K, hK, hxK, o11⟩ := exists_compact_subset (hU.inter hO) ⟨hxU, xQ⟩
  have hKU : K ⊆ U := fun q hq => (o11 hq).1
  have hKO : K ⊆ O := fun q hq => (o11 hq).2
  obtain ⟨κ, hκ, atg⟩ := vJK b lift hK
    (hlift.continuousOn.mono hKU) (lift x).2
  have iJ : (G.jN.cylinder b).tol9 ⁻¹' interior K ∈ 𝓝 (lift x) :=
    (G.jN.cylinder b).smooth.continuous.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa only [hright x hxU] using hxK))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp iJ
  let D : ℝ := 2 * A + 4 * δ * ((n : ℝ) ^ 2 * C)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hD1 : 0 < D + 1 := by linarith
  let τ₀ := min δ (min (ε / 2) (κ * ε ^ 2 / (D + 1)))
  have hτ₀ : 0 < τ₀ := lt_min hδ (lt_min (by positivity) (by positivity))
  refine ⟨τ₀, hτ₀, min_le_left _ _, ?_⟩
  intro τ hτ y p hp
  have hτδ : τ ≤ δ := hτ.2.trans (min_le_left _ _)
  have hτε : τ < ε :=
    (hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have fEt : τ ≤ κ * ε ^ 2 / (D + 1) :=
    hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have cQ : D * τ < κ * ε ^ 2 := by
    have hh := (le_div_iff₀ hD1).mp fEt
    nlinarith [hτ.1]
  have aOh := vJH p j5 hτδ hC kq
  simp only [Real.sqrt_zero, sub_zero] at aOh
  have j4 : (∫ s in 0..Real.sqrt τ, aFz p s) ≤
      (2 * A + 4 * τ * ((n : ℝ) ^ 2 * C)) * Real.sqrt τ := by
    calc
      _ ≤ 2 * ag5 G p +
          4 * τ * ((n : ℝ) ^ 2 * C) * Real.sqrt τ := aOh
      _ ≤ 2 * (A * Real.sqrt τ) +
          4 * τ * ((n : ℝ) ^ 2 * C) * Real.sqrt τ :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      _ = _ := by ring
  have hcoeff : 2 * A + 4 * τ * ((n : ℝ) ^ 2 * C) ≤ D := by
    dsimp only [D]
    have hh := mul_le_mul_of_nonneg_right hτδ
      (mul_nonneg (sq_nonneg (n : ℝ)) hC)
    nlinarith
  have zQ : Real.sqrt τ * (∫ s in 0..Real.sqrt τ, aFz p s) <
      κ * ε ^ 2 := by
    calc
      _ ≤ Real.sqrt τ * ((2 * A + 4 * τ * ((n : ℝ) ^ 2 * C)) * Real.sqrt τ) :=
        mul_le_mul_of_nonneg_left j4 (Real.sqrt_nonneg τ)
      _ = (2 * A + 4 * τ * ((n : ℝ) ^ 2 * C)) * (Real.sqrt τ) ^ 2 := by ring
      _ = (2 * A + 4 * τ * ((n : ℝ) ^ 2 * C)) * τ := by rw [Real.sq_sqrt hτ.1.le]
      _ ≤ D * τ := mul_le_mul_of_nonneg_right hcoeff hτ.1.le
      _ < κ * ε ^ 2 := cQ
  have abP := vJL p b lift j5 hlift hright lB
    hKU hK.isClosed hxK hκ.le hε atg hball hτε zQ
  intro t ht
  have hs : Real.sqrt t ∈ Icc 0 (Real.sqrt τ) :=
    ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2⟩
  simpa only [Real.sq_sqrt ht.1] using hKO (interior_subset (abP hs))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
theorem vJr
    (p : zH G T τ₁ τ₂ x y)
    (acM : ∀ q : zH G T τ₁ τ₂ x y,
      ag5 G q ≤ ag5 G p →
        ag5 G p ≤ ag5 G q ∧ EqOn q.curve p.curve (Icc τ₁ τ₂)) :
    ajV p ∧ ∀ q : zH G T τ₁ τ₂ x y,
      ajV q → EqOn q.curve p.curve (Icc τ₁ τ₂) := by
  refine ⟨fun q => ?_, fun q hq => (acM q (hq p)).2⟩
  exact (le_total (ag5 G p) (ag5 G q)).elim id
    (fun hq => (acM q hq).1)
theorem vJs
    (E : acB G T x) (Z : G.Horizontal x) {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hmin : ajV (E.path Z s hs hpos))
    (hunique : ∀ q : zH G T 0 (s ^ 2) x (E.gamma Z s),
      ajV q → EqOn q.curve (E.path Z s hs hpos).curve (Icc 0 (s ^ 2))) :
    caV G T (s ^ 2) x E Z := by
  unfold caV
  rw [Real.sqrt_sq hpos.le]
  exact ⟨hs, E.path Z s hs hpos, E.cH8 Z s hs hpos, hmin, hunique⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Ja M]
theorem aO.qju
    {g : RiemannianMetric 2 M} (D : aO g) (hc : mC g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qj (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (aaY : 0 < lambda)
    (adR : ∀ x, ∀ v w : Qg (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (yZ : ∀ x, D.aaO x)
    (aBm : ∃ x, D.iQ x ≠ 0) :
    aC7 g D := by
  let : CompactSpace M :=
    D.j4a hc hf aaY adR yZ aBm
  exact D.qjN aaY hf adR
    (fun x => D.ezb x (yZ x))
variable [Qn M] [Qr M] [T2Space M] [SecondCountableTopology M]
theorem akq.round (S : akq 2 M) :
    aC7 S.metric S.connection :=
  S.connection.qju S.complete
    S.b2G (by norm_num : (0 : ℝ) < 1 / 2) S.bMT
    S.cUe S.a6N
end PoincareMT
end
