/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Archimedean.Basic
import PoincareCore.Part198
import PoincareCore.Part199
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => BorelSpace
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => ContDiffOn
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => IsCompact
local notation:max "Qn" => PreconnectedSpace
local notation:max "Qo" => HasDerivWithinAt
local notation:max "Qp" => ContMDiff
local notation:max "Qq" => TendstoLocallyUniformlyOn
local notation:max "Qr" => TendstoUniformlyOn
local notation:max "Qs" => IntervalIntegrable
local notation:max "Qt" => PartialDiffeomorph
local notation:max "Qu" => StrictMono
local notation:max "Qv" => Continuous
local notation:max "Qw" => HasDerivAt
local notation:max "Qx" => NormedAddCommGroup
local notation:max "Qy" => MetricSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
namespace PoincareMT
open Proofs.M02 Proofs.M59
variable {M E : Type*} [Qb M] [Qb E]
  [Qc lQ M] [Qe (𝓡 3) ∞ M] [T2Space M]
  [SimplyConnectedSpace E]
theorem aeMT
    (hcompact : Qm (univ : Set M)) (q : aGf)
    (p : E → M) (hp : IsCoveringMap p) (c : E)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 E c))
    (av3 : ∀ (c' : E), p c' = p c → ∀ r : Path c c',
      ∃ (d : C(E, E)) (hd : d c = c'),
        (∀ e, p (d e) = p e) ∧
          ∀ A : HomotopyGroup.Pi 3 E c,
            beL (Fin 3) d hd A =
              (dLI E 3).map r A)
    (Gamma Delta : beX (M := M))
    (ahj : bvG q (p c) Gamma) (aOs : bvG q (p c) Delta)
    (hfree : (boF Gamma).Homotopic (boF Delta)) :
    bCF Gamma = bCF Delta := by
  exact aeMD hcompact q (p c)
    (fun _ _ _ H => hp.aeOj
      gjD c hpi av3 H) Gamma Delta ahj aOs hfree
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff
open Poincare.Alexandrov Poincare.GromovHausdorff
universe u
namespace PoincareMT.RiemannianMetric
theorem e8F
    (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ,
      ∀ {M : ℕ → Type u}
        [∀ j, Qb (M j)] [∀ j, T3Space (M j)]
        [∀ j, Qn (M j)]
        [∀ j, Qc (Qa ℝ (Fin n)) (M j)]
        [∀ j, Qe (𝓡 n) ∞ (M j)],
      ∀ (g : ∀ j, RiemannianMetric n (M j)) (p : ∀ j, M j)
        (D : ∀ j, aO (g j)),
        (∀ j, mC (g j)) →
        (∀ j x (v w : Qf (𝓡 n) x),
          -1 ≤ (D j).oH x v w) →
      ∀ {Y : axe.{u}},
        aVe
          (fun j => (g j).toBasedMetricSpace (p j)) Y →
        bdk Y.carrier α N := by
  obtain ⟨N, hN⟩ := sz7 n hα
  refine ⟨N, ?_⟩
  intro M _ _ _ _ _ g p D hcomplete hsec Y hlim
  apply sz8 (X :=
    fun j => (g j).toBasedMetricSpace (p j)) (h := hlim)
  intro j k x q hq hangle
  simpa only [Fintype.card_fin] using hN (g j) (D j) (hcomplete j) (hsec j)
    x q hq (fun i l hil => (hangle i l hil).le)
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
theorem jeE
    {n : ℕ} {M : ℕ → Type}
    [∀ j, Qb (M j)] [∀ j, T3Space (M j)]
    [∀ j, Qc (Qa ℝ (Fin n)) (M j)]
    [∀ j, Qe (𝓡 n) ∞ (M j)] [∀ j, Qn (M j)]
    (g : ∀ j, RiemannianMetric n (M j)) (p : ∀ j, M j)
    (D : ∀ j, aO (g j))
    (hcomplete : ∀ j, mC (g j))
    (hsec : ∀ j x (v w : Qf (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    {Y : Poincare.GromovHausdorff.axe}
    (hlim : Poincare.GromovHausdorff.aVe
      (fun j => (g j).toBasedMetricSpace (p j)) Y) :
    Poincare.Alexandrov.bsn Y.carrier := by
  exact Poincare.Alexandrov.szU
    (fun j => (g j).kGR (D j) (hcomplete j) (hsec j))
    hlim
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Topology MeasureTheory
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
private theorem sqE
    (a : ℕ → ℝ) (abo : ∀ C : ℝ, ∃ j : ℕ, C < a j) :
    ∃ phi : ℕ → ℕ, Qu phi ∧ Tendsto (a ∘ phi) atTop atTop := by
  classical
  have hnext (i k : ℕ) : ∃ j : ℕ, i < j ∧ (k : ℝ) < a j := by
    obtain ⟨C, hC⟩ := ((Set.finite_Iic i).image a).bddAbove
    obtain ⟨j, hj⟩ := abo (max C (k : ℝ))
    refine ⟨j, ?_, (le_max_right _ _).trans_lt hj⟩
    by_contra hji
    have := hC ⟨j, not_lt.mp hji, rfl⟩
    exact (not_le_of_gt ((le_max_left _ _).trans_lt hj)) this
  choose next hindex hvalue using hnext
  let phi : ℕ → ℕ := fun k => Nat.rec (next 0 0) (fun i j => next j (i + 1)) k
  have jw : Qu phi := strictMono_nat_of_lt_succ fun k => hindex (phi k) (k + 1)
  have hbound (k : ℕ) : (k : ℝ) ≤ a (phi k) := by
    cases k with
    | zero => exact (hvalue 0 0).le
    | succ k => exact (hvalue (phi k) (k + 1)).le
  exact ⟨phi, jw, tendsto_atTop_mono hbound tendsto_natCast_atTop_atTop⟩
theorem sqF
    {n : ℕ} {M : ℕ → Type}
    [∀ j, Qb (M j)] [∀ j, T3Space (M j)]
    [∀ j, Qd (M j)] [∀ j, Qg (M j)]
    [∀ j, Qc (Qa ℝ (Fin n)) (M j)]
    [∀ j, Qe (𝓡 n) ∞ (M j)] [∀ j, Qn (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j)) (p : ∀ j, M j)
    (hn : 1 ≤ n) (hcomplete : ∀ j, PoincareMT.mC (g j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hsec : ∀ j (x : M j) (v w : Qf (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (abo : ∀ C : ℝ, ∃ j : ℕ,
      C < ∫ x in (g j).ball (p j) 1, (D j).aF x ∂(g j).e6) :
    ∃ phi : ℕ → ℕ, ∃ S : aQW.{0},
      Qu phi ∧ ProperSpace S.aoy.carrier ∧
      (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
        γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y) ∧
      aVe
        (fun j => (g (phi j)).toBasedMetricSpace (p (phi j))) S.aoy ∧
      Tendsto
        (fun j => ∫ x in (g (phi j)).ball (p (phi j)) 1,
          (D (phi j)).aF x ∂(g (phi j)).e6)
        atTop atTop := by
  obtain ⟨psi, aad, hdiv⟩ := sqE
    (fun j => ∫ x in (g j).ball (p j) 1, (D j).aF x ∂(g j).e6)
    abo
  have m5 : ∀ j x v,
      -(((n : ℝ) - 1) * 1) * (g j).inner x v v ≤ (D j).e4 x v v := by
    intro j x v
    exact (D j).e8A
      x 1 (hsec j x) v
  obtain ⟨theta, S, lX, kZ, beR, djy⟩ :=
    RiemannianMetric.kGi
      (fun j => g (psi j)) (fun j => p (psi j)) hn 1 (by norm_num)
      (fun j => hcomplete (psi j)) (fun j => D (psi j)) (fun j => m5 (psi j))
  exact ⟨psi ∘ theta, S, aad.comp lX, kZ, beR, djy,
    hdiv.comp lX.tendsto_atTop⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
private theorem kGM
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    (h : aVe X Y) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) :
    aVe (fun j => X (φ j)) Y := by
  intro r hr
  obtain ⟨δ, hδ, hpos, ⟨⟨C, hC⟩, hdist⟩⟩ := h r hr
  exact ⟨fun j => δ (φ j), hδ.comp hφ, fun j => hpos (φ j),
    ⟨C, fun j => hC (φ j)⟩, hdist.comp hφ⟩
theorem ssC
    {m k : ℕ} {M : ℕ → Type}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) (M j)]
    [∀ j, IsManifold (𝓡 (m+k)) ∞ (M j)]
    (g : ∀ j, RiemannianMetric (m+k) (M j))
    (D : ∀ j, aO (g j))
    (hc : ∀ j, mC (g j)) (hn : 1 ≤ m+k)
    (hsec : ∀ j x (v w : TangentSpace (𝓡 (m+k)) x),
      -1 ≤ (D j).oH x v w)
    (f : ∀ j, M j → Fin k → ℝ) (hf : ∀ j, Continuous (f j))
    (U : ∀ j, TopologicalSpace.Opens (M j)) (c : ℕ → Fin k → ℝ)
    (p : ∀ j, afj (f j) (U j) (c j)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let incl := fun j => abe (f j) (U j) (c j)
    let X := fun j => (g j).toBasedMetricSpace (incl j (p j))
    let E := fun j => incl j '' {z : afj (f j) (U j) (c j) |
      ((g j).edist (incl j (p j)) (incl j z)).toReal ≤ ρ}
    ∃ φ : ℕ → ℕ, ∃ S : aQW.{0},
      StrictMono φ ∧ ProperSpace S.aoy.carrier ∧
      (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
        γ 0 = x ∧ γ 1 = y ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
          dist (γ a) (γ b) = |a-b| * dist x y) ∧
      aVe (fun j => X (φ j)) S.aoy ∧
      ∃ s t ε : ℕ → ℝ,
        Tendsto s atTop atTop ∧ Tendsto t atTop atTop ∧
        (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∃ hs : ∀ j, ρ < s j, ∃ ht : ∀ j, ρ < t j,
        ∃ Q : ∀ j, bpS
          (asB (X (φ j)) (s j) (hρ.trans_lt (hs j)))
          (asB S.aoy (t j) (hρ.trans_lt (ht j))),
        Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0) ∧
        ∃ K : TopologicalSpace.NonemptyCompacts S.aoy.carrier,
        ∃ hK : (K : Set S.aoy.carrier) ⊆ Metric.closedBall S.aoy.base ρ,
          S.aoy.base ∈ K ∧
          (∀ j (x : E (φ j)), ∃ y : K,
            dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr (by
              obtain ⟨z, hz, heq⟩ := x.property
              rw [← heq]
              exact hz.trans_lt (hs j))⟩)
              ((Q j).right ⟨y.val, Metric.mem_ball.mpr
                ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) ∧
          (∀ j (y : K), ∃ x : E (φ j),
            dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr (by
              obtain ⟨z, hz, heq⟩ := x.property
              rw [← heq]
              exact hz.trans_lt (hs j))⟩)
              ((Q j).right ⟨y.val, Metric.mem_ball.mpr
                ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) := by
  classical
  let incl := fun j => abe (f j) (U j) (c j)
  let X := fun j => (g j).toBasedMetricSpace (incl j (p j))
  let E := fun j => incl j '' {z : afj (f j) (U j) (c j) |
    ((g j).edist (incl j (p j)) (incl j z)).toReal ≤ ρ}
  dsimp only
  have hbound (j : ℕ) (x : (X j).carrier) (hx : x ∈ E j) :
      dist (X j).base x ≤ ρ := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact hz
  have hbase (j : ℕ) : (X j).base ∈ E j := by
    refine ⟨p j, ?_, rfl⟩
    change dist (X j).base (X j).base ≤ ρ
    simpa only [dist_self] using hρ
  obtain ⟨φ₀, S, hφ₀, kZ, ow, hconv⟩ :=
    kGi
      g (fun j => incl j (p j)) hn 1 (by norm_num) hc D
      (fun j x v => (D j).e8A
        x 1 (hsec j x) v)
  let : ProperSpace S.aoy.carrier := kZ
  obtain ⟨φ₁, hφ₁, s, hjs, hs, Q, hQ⟩ :=
    nNm hconv
  let t : ℕ → ℝ := fun j => (j : ℝ) + 2
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have bZz : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => (hjs j).le)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have ced : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hQzero : Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => gkU (Q j)) (fun j => (hQ j).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨φ₂, K, ε, hφ₂, hεpos, emG, hρs, hρt, hK, hfwd, wL⟩ :=
    ste
      s t hs ht bZz ced Q hQzero (fun j => E (φ₀ (φ₁ j)))
      (fun j => ⟨_, hbase (φ₀ (φ₁ j))⟩)
      (fun j x hx => hbound (φ₀ (φ₁ j)) x hx)
  let φ := fun j => φ₀ (φ₁ (φ₂ j))
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp hφ₂)
  have c68 : aVe (fun j => X (φ j)) S.aoy :=
    kGM hconv (fun j => φ₁ (φ₂ j))
      (hφ₁.comp hφ₂).tendsto_atTop
  have g6z : S.aoy.base ∈ K := by
    let x (j : ℕ) : E (φ₀ (φ₁ (φ₂ j))) := ⟨_, hbase _⟩
    choose y hy using fun j => hfwd j (x j)
    have g6A (j : ℕ) : dist (y j).val S.aoy.base < ε j := by
      have hh := hy j
      have hleft : (Q (φ₂ j)).left
          ⟨(x j).val, Metric.mem_ball'.mpr
            ((hbound _ (x j).val (x j).property).trans_lt (hρs j))⟩ =
          (Q (φ₂ j)).ambient.base := (Q (φ₂ j)).b4l
      rw [hleft, ← (Q (φ₂ j)).b4m] at hh
      rw [(Q (φ₂ j)).beU.dist_eq] at hh
      change dist S.aoy.base (y j).val < ε j at hh
      simpa only [dist_comm] using hh
    have fCO : Tendsto (fun j => (y j).val) atTop (𝓝 S.aoy.base) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun j => dist_nonneg) (fun j => (g6A j).le) emG
    exact K.isCompact.isClosed.mem_of_tendsto fCO (Eventually.of_forall fun j => (y j).property)
  refine ⟨φ, S, hφ, kZ, ow, c68,
    fun j => s (φ₂ j), fun j => t (φ₂ j), ε,
    bZz.comp hφ₂.tendsto_atTop, ced.comp hφ₂.tendsto_atTop, hεpos, emG,
    hρs, hρt, (fun j => Q (φ₂ j)), hQzero.comp hφ₂.tendsto_atTop,
    K, hK, g6z, ?_, ?_⟩
  · exact hfwd
  · exact wL
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem suc
    {m k : ℕ} {M : ℕ → Type}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) (M j)]
    [∀ j, IsManifold (𝓡 (m+k)) ∞ (M j)]
    (g : ∀ j, RiemannianMetric (m+k) (M j))
    (hc : ∀ j, mC (g j))
    (f : ∀ j, M j → Fin k → ℝ)
    (U : ∀ j, TopologicalSpace.Opens (M j)) (c : ℕ → Fin k → ℝ)
    (p : ∀ j, afj (f j) (U j) (c j))
    {Y : axe.{0}} [ProperSpace Y.carrier]
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
          dist (γ a) (γ b) = |a-b| * dist x y)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s t ε : ℕ → ℝ} (hs : ∀ j, ρ < s j) (ht : ∀ j, ρ < t j)
    (bZz : Tendsto s atTop atTop) (ced : Tendsto t atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0)) :
    let incl := fun j => abe (f j) (U j) (c j)
    let X := fun j => (g j).toBasedMetricSpace (incl j (p j))
    let E := fun j => incl j '' {z : afj (f j) (U j) (c j) |
      ((g j).edist (incl j (p j)) (incl j z)).toReal ≤ ρ}
    ∀ Q : ∀ j, bpS
        (asB (X j) (s j) (hρ.trans_lt (hs j)))
        (asB Y (t j) (hρ.trans_lt (ht j))),
      Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0) →
      ∀ (K : Set Y.carrier) (hK : K ⊆ Metric.closedBall Y.base ρ),
      (∀ j (y : K), ∃ x : E j,
        dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr (by
          obtain ⟨z, hz, heq⟩ := x.property
          rw [← heq]
          exact hz.trans_lt (hs j))⟩)
          ((Q j).right ⟨y.val, Metric.mem_ball.mpr
            ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) →
      ∀ y : K, ∃ q : ∀ j, afj (f j) (U j) (c j),
        ∃ hq : ∀ j, ((g j).edist (incl j (p j)) (incl j (q j))).toReal ≤ ρ,
          (∀ j,
            dist ((Q j).left ⟨incl j (q j),
                Metric.mem_ball'.mpr ((hq j).trans_lt (hs j))⟩)
              ((Q j).right ⟨y.val, Metric.mem_ball.mpr
                ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) ∧
          Tendsto (fun j => ((g j).edist (incl j (p j)) (incl j (q j))).toReal)
            atTop (𝓝 (dist Y.base y.val)) ∧
          aVe
            (fun j => (g j).toBasedMetricSpace (incl j (q j))) (Y.bsk y.val) := by
  classical
  dsimp only
  intro Q hQ K hK wL y
  let incl := fun j => abe (f j) (U j) (c j)
  let X := fun j => (g j).toBasedMetricSpace (incl j (p j))
  choose x hx using fun j => wL j y
  choose q hq heq using fun j => (x j).property
  let a (j : ℕ) : (asB (X j) (s j) (hρ.trans_lt (hs j))).carrier :=
    ⟨incl j (q j), Metric.mem_ball'.mpr ((hq j).trans_lt (hs j))⟩
  let b (j : ℕ) : (asB Y (t j) (hρ.trans_lt (ht j))).carrier :=
    ⟨y.val, Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩
  have mD (j : ℕ) : dist ((Q j).left (a j)) ((Q j).right (b j)) < ε j := by
    simpa only [a, b, incl, heq] using hx j
  have hab : Tendsto (fun j => dist ((Q j).left (a j)) ((Q j).right (b j)))
      atTop (𝓝 0) :=
    squeeze_zero (fun j => dist_nonneg) (fun j => (mD j).le) hε
  have hrad : Tendsto (fun j => ((g j).edist (incl j (p j)) (incl j (q j))).toReal)
      atTop (𝓝 (dist Y.base y.val)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hε.eventually_lt_const hη] with j hj
    have h := d2F (Q j) (a j) (b j)
      (mD j)
    change |((g j).edist (incl j (p j)) (incl j (q j))).toReal -
      dist Y.base y.val| < ε j at h
    simpa only [Real.dist_eq] using h.trans hj
  let (j : ℕ) : ProperSpace (X j).carrier := (g j).a0j (hc j)
  have ow (j : ℕ) (v w : (X j).carrier) :
      ∃ γ : ℝ → (X j).carrier, γ 0 = v ∧ γ 1 = w ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
          dist (γ a) (γ b) = |a-b| * dist v w := by
    obtain ⟨_, _, γ, _, h0, h1, hmin⟩ :=
      (g j).bzJ (hc j) v w
    refine ⟨γ, h0, h1, ?_⟩
    intro a ha b hb
    change ((g j).edist (γ a) (γ b)).toReal = |a-b| * ((g j).edist v w).toReal
    rw [hmin a ha b hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨q, hq, mD, hrad, ?_⟩
  exact jeH
    ow cj7 (fun j => hρ.trans_lt (hs j)) (fun j => hρ.trans_lt (ht j))
    bZz ced Q hQ a b y.val (Eventually.of_forall fun _ => rfl) hab
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff Poincare.apI
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
theorem kGN
    {n : ℕ} {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hc : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p : ∀ j, M j) {Y : axe.{u}} [ProperSpace Y.carrier]
    {L : ℝ} (hL : 0 < L) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ j, 0 < L + δ j)
    (S : beS
      (fun j => (asB ((g j).toBasedMetricSpace (p j))
        (L + δ j) (hpos j)).toaxe)
      (asB Y L hL).toaxe)
    (u : ∀ j, (asB ((g j).toBasedMetricSpace (p j))
      (L + δ j) (hpos j)).carrier)
    (u₀ : (asB Y L hL).carrier) (hu : S.bj2 u u₀)
    {b c c' : ℝ} (hb : 0 < b) (hcc' : c < c')
    (aMU : dist Y.base u₀.val + 2 * b < L)
    (aLC : ∀ y : Y.carrier, 0 < dist u₀.val y → dist u₀.val y ≤ b →
      aNs c' u₀.val y) :
    Tendsto (fun j => letI := (g j).toMetricSpace; aoR c b (u j).val)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsource := ssY
    g D hc (K := 1) zero_le_one hsec p hL δ hδ hpos S u u₀ hu
    (half_pos hε) hb hcc' aMU
    (fun y hy hyb => aLC y ((half_pos hε).trans_le hy) hyb)
  filter_upwards [hsource] with j hj
  let := (g j).toMetricSpace
  change dist (aoR c b (u j).val) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (djB c b (u j).val)]
  have hbound : aoR c b (u j).val ≤ ε / 2 :=
    nNh (half_pos hε).le
      (fun y hy hyb => hj y hy.le hyb)
  exact hbound.trans_lt (half_lt_self hε)
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
theorem sti
    {n : ℕ} {M : Type*} [Qb M]
    [Qd M] [Qg M] [T3Space M] [Qn M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (p : M) (hn : 1 ≤ n)
    (hcomplete : mC g)
    (hsec : ∀ x (v w : Qf (𝓡 n) x), -1 ≤ D.oH x v w)
    {r R : ℝ} (hR : 0 ≤ R) (hrR : r ≤ R) :
    (∫ x in g.ball p r, max 0 (D.aF x) ∂g.e6) ≤
      (∫ x in g.ball p r, D.aF x ∂g.e6) +
        (n : ℝ) ^ 2 * RiemannianMetric.akE n 1 R := by
  by_cases hr : 0 < r
  · exact (D.stj
      p hn hcomplete hsec hr).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (RiemannianMetric.nM3 n zero_le_one hr.le hrR) (sq_nonneg _)))
  · let : Qh M := { toNonempty := ⟨p⟩ }
    let := g.toMetricSpace
    have he : g.ball p r = ∅ := by
      rw [← g.toMetricSpace_ball]
      exact Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    rw [he, setIntegral_empty, setIntegral_empty, zero_add]
    exact mul_nonneg (sq_nonneg _) (RiemannianMetric.jeJ n zero_le_one hR)
end PoincareMT.aO
namespace PoincareMT
theorem stl
    {n : ℕ} {M : ℕ → Type*}
    [∀ j, Qb (M j)] [∀ j, T3Space (M j)]
    [∀ j, Qd (M j)] [∀ j, Qg (M j)]
    [∀ j, Qc (Qa ℝ (Fin n)) (M j)]
    [∀ j, Qe (𝓡 n) ∞ (M j)] [∀ j, Qn (M j)]
    {ι : Type*} [Fintype ι]
    (g : ∀ j, RiemannianMetric n (M j)) (D : ∀ j, aO (g j))
    (p : ∀ j, M j) (q : ∀ j, ι → M j) (r : ℕ → ι → ℝ)
    (hn : 1 ≤ n) {R : ℝ} (aja : 0 < R) (hrR : ∀ j i, r j i ≤ R)
    (hcomplete : ∀ j, mC (g j))
    (hsec : ∀ j x (v w : Qf (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (C : ℝ) (abY : ∀ j,
      (∫ x in (g j).ball (p j) 1 \ ⋃ i, (g j).ball (q j i) (r j i),
        max 0 ((D j).aF x) ∂(g j).e6) ≤ C)
    (abo : ∀ B : ℝ, ∃ j,
      B < ∫ x in (g j).ball (p j) 1, (D j).aF x ∂(g j).e6) :
    ∃ i : ι, ∃ phi : ℕ → ℕ, Qu phi ∧
      (∀ j, 0 < r (phi j) i) ∧
      Tendsto (fun j => ∫ x in (g (phi j)).ball (q (phi j) i) (r (phi j) i),
        (D (phi j)).aF x ∂(g (phi j)).e6) atTop atTop := by
  have hR (j) : Qv (D j).aF := (D j).ayr
  have hP (j) : Qv (fun x => max 0 ((D j).aF x)) :=
    continuous_const.sup (hR j)
  have hPi (j) (x : M j) (s : ℝ) :=
    (g j).cx5 (hcomplete j) (hP j) x s
  have hRi (j) (x : M j) (s : ℝ) :=
    (g j).cx5 (hcomplete j) (hR j) x s
  have hm (j) (x : M j) (s : ℝ) : MeasurableSet ((g j).ball x s) := by
    let : Qy (M j) := (g j).toMetricSpace
    rw [← (g j).toMetricSpace_ball]
    exact Metric.isOpen_ball.measurableSet
  have stm : ∀ B : ℝ, ∃ j, B < ∫ x in (g j).ball (p j) 1,
      max 0 ((D j).aF x) ∂(g j).e6 := by
    intro B
    obtain ⟨j, hj⟩ := abo B
    exact ⟨j, hj.trans_le (integral_mono (hRi j _ _) (hPi j _ _)
      (fun x => le_max_right _ _))⟩
  obtain ⟨i, phi, jw, hdiv⟩ :=
    Poincare.apI.nMW
      (fun j => (g j).e6) (fun j => (g j).ball (p j) 1)
      (fun j i => (g j).ball (q j i) (r j i))
      (fun j x => max 0 ((D j).aF x))
      (fun j => hm j _ _) (fun j i => hm j _ _) (fun j x => le_max_left _ _)
      (fun j => hPi j _ _) (fun j i => hPi j _ _) C abY stm
  have hbound (j : ℕ) :=
    (D j).sti
      (q j i) hn (hcomplete j) (hsec j) aja.le (hrR j i)
  have bj3 : Tendsto (fun j => ∫ x in (g (phi j)).ball (q (phi j) i) (r (phi j) i),
      (D (phi j)).aF x ∂(g (phi j)).e6) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [(tendsto_atTop.1 hdiv)
      (B + (n : ℝ) ^ 2 * RiemannianMetric.akE n 1 R)] with j hj
    linarith only [hj, hbound (phi j)]
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (bj3.eventually (eventually_gt_atTop 0))
  refine ⟨i, fun j => phi (j + J), fun a b hab => jw (Nat.add_lt_add_right hab J),
    ?_, bj3.comp (tendsto_add_atTop_nat J)⟩
  intro j
  by_contra! hr
  let : Qh (M (phi (j + J))) := { toNonempty := ⟨p (phi (j + J))⟩ }
  let := (g (phi (j + J))).toMetricSpace
  have he : (g (phi (j + J))).ball (q (phi (j + J)) i) (r (phi (j + J)) i) = ∅ := by
    rw [← (g (phi (j + J))).toMetricSpace_ball]
    exact Metric.ball_eq_empty.mpr hr
  have hj := hJ (j + J) (by omega)
  rw [he, setIntegral_empty] at hj
  exact lt_irrefl _ hj
end PoincareMT
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff Poincare.apI
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
theorem sul
    {n : ℕ} {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hc : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p : ∀ j, M j) {Y : axe.{u}} [ProperSpace Y.carrier]
    (hconv : aVe
      (fun j => (g j).toBasedMetricSpace (p j)) Y)
    {b R c c' : ℝ} (hbR : b < R) (hcc' : c < c')
    (aLC : ∀ y : Y.carrier, 0 < dist Y.base y → dist Y.base y < R →
      aNs c' Y.base y) :
    Tendsto (fun j => letI := (g j).toMetricSpace; aoR c b (p j))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsource := kGE
    g D hc (K := 1) zero_le_one hsec p hconv (half_pos hε) hcc'
    (R := b) (fun y hy hyb =>
      aLC y ((half_pos hε).trans_le hy) (hyb.trans_lt hbR))
  filter_upwards [hsource] with j hj
  let := (g j).toMetricSpace
  change dist (aoR c b (p j)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (djB c b (p j))]
  have hbound : aoR c b (p j) ≤ ε / 2 :=
    nNh (half_pos hε).le
      (fun y hy hyb => hj y hy.le hyb)
  exact hbound.trans_lt (half_lt_self hε)
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
theorem nNq
    {n : ℕ} {M : Type*} [Qb M]
    [Qd M] [Qg M] [T3Space M] [Qn M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hcomplete : mC g) (p : M)
    {a r₀ R C : ℝ} {m : ℕ} (ha : 0 < a) (hr₀ : 0 < r₀)
    (hR : R < 19 * r₀ / 16) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hbound : ∀ r : ℝ, 2 * a ≤ r → r ≤ r₀ →
      (∫ x in {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)},
        max 0 (D.aF x) ∂g.e6) ≤ C * r ^ m) :
    (∫ x in g.ball p R \ g.ball p (4 * a),
      max 0 (D.aF x) ∂g.e6) ≤
        C * r₀ ^ m / (1 - (227 / 228 : ℝ) ^ m) := by
  let : Qh M := { toNonempty := ⟨p⟩ }
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  let K := Metric.closedBall p R \ Metric.ball p (4 * a)
  let h : M → ℝ := fun x => max 0 (D.aF x)
  have hK : Qm K := (isCompact_closedBall p R).diff Metric.isOpen_ball
  have hcont : Qv h := continuous_const.max D.ayr
  have hKi : IntegrableOn h K g.e6 := hcont.continuousOn.integrableOn_compact hK
  have hsub : K ⊆ {x | (19 / 16 : ℝ) * (2 * a) < dist p x ∧
      dist p x < (19 / 16 : ℝ) * r₀} := by
    intro x hx
    have hlo : 4 * a ≤ dist p x := by
      simpa only [Metric.mem_ball, not_lt, dist_comm] using hx.2
    have hhi : dist p x ≤ R := by
      simpa only [Metric.mem_closedBall, dist_comm] using hx.1
    constructor <;> linarith
  have hri (j : ℕ) : r₀ * (227 / 228 : ℝ) ^ j ≤ r₀ := by
    exact mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have nNr (r : ℝ) :
      IntegrableOn h {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)}
        g.e6 := by
    have hi := g.cx5 hcomplete hcont p (19 * r / 16 + 1)
    apply hi.mono_set
    intro x hx
    rw [← g.toMetricSpace_ball, Metric.mem_ball, dist_comm]
    change dist p x ∈ Icc (113 * r / 96) (19 * r / 16) at hx
    linarith only [hx.2]
  have nNs (r : ℝ) :
      {x : M | (113 / 96 : ℝ) * r < dist p x ∧ dist p x < (19 / 16 : ℝ) * r} ⊆
        {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)} := by
    intro x hx
    change dist p x ∈ Icc (113 * r / 96) (19 * r / 16)
    constructor <;> linarith only [hx.1, hx.2]
  have bKL := Poincare.apI.ssz
    hK p (A := 113 / 96) (B := 19 / 16) (by norm_num) (by norm_num) hr₀
    (q := 227 / 228) (by norm_num) (by norm_num) (by norm_num)
    hC hm (s := 2 * a) (by positivity)
    (h := h) (fun x => le_max_left _ _) hKi hsub
    (fun j => (nNr _).mono_set (nNs _))
    (fun j hj => (setIntegral_mono_set (nNr _)
      (Filter.Eventually.of_forall (fun _ => le_max_left _ _))
      (Filter.Eventually.of_forall (nNs _))).trans (hbound _ hj (hri j)))
  apply (setIntegral_mono_set hKi
    (Filter.Eventually.of_forall (fun _ => le_max_left _ _)) ?_).trans bKL
  apply Filter.Eventually.of_forall
  intro x hx
  rw [← g.toMetricSpace_ball, ← g.toMetricSpace_ball] at hx
  exact ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
theorem stE
    {n : ℕ} {M : Type*} [Qb M]
    [Qd M] [Qg M] [T3Space M] [Qn M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hn : 0 < n) (hcomplete : mC g) (p : M)
    {r₀ R C : ℝ} {m : ℕ} (hr₀ : 0 < r₀)
    (hR : R < 19 * r₀ / 16) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∫ x in {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)},
        max 0 (D.aF x) ∂g.e6) ≤ C * r ^ m) :
    (∫ x in g.ball p R, max 0 (D.aF x) ∂g.e6) ≤
      C * r₀ ^ m / (1 - (227 / 228 : ℝ) ^ m) := by
  let : Qh M := { toNonempty := ⟨p⟩ }
  let := g.toMetricSpace
  let : NullSingletonClass g.e6 := g.kGO hn
  apply Poincare.apI.nM7
    (by rw [← g.toMetricSpace_ball]; exact Metric.isOpen_ball.measurableSet)
    (g.cx5 hcomplete
      (continuous_const.max D.ayr) p R) p
  intro a ha
  have hb := D.nNq
    hcomplete p (a := a / 4) (by positivity) hr₀ hR hC hm
    (fun r hr hr' => hbound r (by linarith) hr')
  rw [show 4 * (a / 4) = a by ring, ← g.toMetricSpace_ball p a] at hb
  exact hb
theorem stF
    {n : ℕ} {M : Type*} [Qb M]
    [Qd M] [Qg M] [T3Space M] [Qn M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hn : 0 < n) (hcomplete : mC g) (p : M)
    {a r₀ R C : ℝ} {m : ℕ} (ha : 0 ≤ a) (hr₀ : 0 < r₀)
    (hR : R < 19 * r₀ / 16) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hbound : ∀ r : ℝ, 0 < r → 2 * a ≤ r → r ≤ r₀ →
      (∫ x in {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)},
        max 0 (D.aF x) ∂g.e6) ≤ C * r ^ m) :
    (∫ x in g.ball p R \ g.ball p (4 * a),
      max 0 (D.aF x) ∂g.e6) ≤
        C * r₀ ^ m / (1 - (227 / 228 : ℝ) ^ m) := by
  rcases ha.eq_or_lt with rfl | ha
  · let : Qh M := { toNonempty := ⟨p⟩ }
    let := g.toMetricSpace
    have hb := D.stE
      hn hcomplete p hr₀ hR hC hm (fun r hr hr' => hbound r hr (by simpa using hr.le) hr')
    simpa only [mul_zero, ← g.toMetricSpace_ball p 0, Metric.ball_zero, sdiff_empty] using hb
  · exact D.nNq
      hcomplete p ha hr₀ hR hC hm (fun r hr hr' => hbound r (by linarith) hr hr')
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology Bundle
theorem PoincareMT.aO.swI
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M]
    {g : PoincareMT.RiemannianMetric (n + 1) M}
    (D : PoincareMT.aO g) {f h : M → ℝ}
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (U : TopologicalSpace.Opens M) {H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r) (hr1 : r ≤ 1)
    (cqS : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient f y) ∧
      g.cV y (D.gradient f y) ≤ 1)
    (d2P : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient h y) ∧
      g.cV y (D.gradient h y) ≤ 1)
    (hpair : ∀ y ∈ U,
      g.inner y (D.gradient f y) (D.gradient h y) ≤ -(1 / 8 : ℝ))
    (eHu : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) f y v = 0 →
        D.k8 f y v v ≤ H * g.inner y v v)
    (eHv : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) h y v = 0 →
        D.k8 h y v v ≤ H * g.inner y v v)
    (hcomplete : PoincareMT.mC g)
    (hsec : ∀ y (v w : TangentSpace (𝓡 (n + 1)) y),
      -1 ≤ D.oH y v w)
    (p : M) (t : ℝ)
    (lU : ∀ x : M, f x = t → x ∈ g.ball p 1)
    (adr : ∀ x : M, f x = t →
      {y | g.edist x y ≤ ENNReal.ofReal (80 * r)} ⊆ U) :
    ∃ hreg : ∀ y ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f y ≠ 0,
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      letI := Poincare.Geometry.Manifold.ahV.ahu hf U hreg n t
      letI := Poincare.Geometry.Manifold.ahV.alx hf U hreg n t
      let L := Poincare.Geometry.Manifold.ahV.akZ f U t
      let gL := g.arI hf U hreg t
      let N := ⌈PoincareMT.RiemannianMetric.akE (n + 1) 1 3 /
        PoincareMT.RiemannianMetric.akE (n + 1) 1 (r / 2)⌉₊
      PoincareMT.mC gL ∧ Finite (ConnectedComponents L) ∧
        Nat.card (ConnectedComponents L) ≤ N ∧
        ∀ x y : L, y ∈ connectedComponent x →
          gL.edist x y ≤ ENNReal.ofReal
            ((N : ℝ) * (18 * r * Real.exp (128 * H * r))) := by
  classical
  have hreg : ∀ y ∈ U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f y ≠ 0 := by
    intro y hy
    exact (g.b8S f y).mp
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (cqS y hy).1)
  refine ⟨hreg,?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n t
  let := alx hf U hreg n t
  let L := akZ f U t
  let incl := aai f U t
  let gL := g.arI hf U hreg t
  let N := ⌈RiemannianMetric.akE (n+1) 1 3 /
    RiemannianMetric.akE (n+1) 1 (r/2)⌉₊
  let A := 9*Real.exp (128*H*r)
  let d := 18*r*Real.exp (128*H*r)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have kHE : f ⁻¹' {t} ⊆ (U : Set M) := by
    intro z hz
    apply adr z hz
    change g.edist z z ≤ ENNReal.ofReal (80*r)
    simp only [RiemannianMetric.edist,Manifold.riemannianEDist_self]
    exact bot_le
  have hemb : Topology.IsClosedEmbedding incl := by
    refine ⟨bHy f U t,?_⟩
    rw [emw]
    rw [inter_eq_right.mpr kHE]
    exact isClosed_singleton.preimage hf.continuous
  have hcL : mC gL :=
    RiemannianMetric.je9 gL g
      (aTb hf U hreg n t) hemb
      (g.d2y hf U hreg t) hcomplete
  have hlocal (x y : L) (hxy : (g.edist (incl x) (incl y)).toReal < 2*r) :
      gL.edist x y ≤ ENNReal.ofReal A * g.edist (incl x) (incl y) ∧ Joined x y := by
    obtain ⟨a2v,bbJ⟩ :=
      D.sxA hf hh U hH
        (by positivity : 0<2*r) cqS d2P hpair eHu eHv hcomplete (incl x)
        (by simpa only [show 40*(2*r)=80*r by ring] using adr (incl x) x.2)
    have hself : incl x ∈ g.ball (incl x) (2*r) := by
      simp only [RiemannianMetric.ball,mem_ofPred_eq,RiemannianMetric.edist,
        Manifold.riemannianEDist_self,ENNReal.ofReal_pos]
      positivity
    have iJ : incl y ∈ g.ball (incl x) (2*r) := by
      change g.edist (incl x) (incl y) < ENNReal.ofReal (2*r)
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top (incl x) (incl y))]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hxy
    have he := bbJ t x y hself iJ
    simpa only [A,show 64*H*(2*r)=128*H*r by ring] using he
  have himage (x : L) : incl x ∈ g.ball p 1 := lU (incl x) x.2
  obtain ⟨hfinite,hcard⟩ := g.nOA
    p (by omega : 1≤n+1) hr hr1 hcomplete D hsec incl himage
    (fun x y hxy => pathComponent_subset_component y (hlocal x y hxy).2.symm)
  refine ⟨hcL,hfinite,hcard,?_⟩
  intro x y hxy
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : L → Type _) := ⟨gL.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : L → Type _) :=
    ⟨⟨gL.inner,gL.toContinuousRiemannianMetric.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace L := EMetricSpace.ofRiemannianMetric (𝓡 n) L
  let C := connectedComponent x
  let : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
  have emO : ∀ a b : C, edist a b ≠ ⊤ := Poincare.cOd
  let : MetricSpace C := EMetricSpace.toMetricSpace emO
  let xC : C := ⟨x,mem_connectedComponent⟩
  let yC : C := ⟨y,hxy⟩
  have e80 (a b : C) (hab : (g.edist (incl a.val) (incl b.val)).toReal < 2*r) :
      dist a b ≤ d := by
    have he := (hlocal a.val b.val hab).1
    have hreal : (gL.edist a.val b.val).toReal ≤ A*(g.edist (incl a.val) (incl b.val)).toReal := by
      have ht := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.edist_ne_top _ _)) he
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hA] using ht
    change (gL.edist a.val b.val).toReal ≤ d
    calc
      _ ≤ A*(g.edist (incl a.val) (incl b.val)).toReal := hreal
      _ ≤ A*(2*r) := mul_le_mul_of_nonneg_left hab.le hA
      _ = d := by dsimp [A,d]; ring
  have hdiam := g.nOB
    p (by omega : 1≤n+1) hr hr1 hd hcomplete D hsec
    (fun z : C => incl z.val) (fun z => himage z.val) e80 xC yC
  have hreal : (gL.edist x y).toReal ≤ (N:ℝ)*d := hdiam
  have hne : gL.edist x y ≠ ⊤ := emO xC yC
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hreal
end
end
section
open Set MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.RiemannianMetric.svK
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M] [IsManifold (𝓡 (m+k)) ∞ M]
    (g : RiemannianMetric (m+k) M) (D : aO g) (hc : mC g)
    (hn : 1≤ m+k)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1≤D.oH x v w)
    {f : M → Fin k → ℝ} (hf : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x∈U, Function.Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x))
    (c : Fin k → ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k)))=m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let L := afj f U c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    CompactSpace L → Nonempty L → (∀ x y:L, gL.edist x y≤1) →
    ∀ K:L → ℝ, Continuous K → (∀ x, 0≤K x) →
    ∀ r B:ℝ, 0<r → r≤1 → 0≤B →
    (∀ p:L, (∫ x in incl ⁻¹' g.ball (incl p) r,
        max 0 (gL.abj.aF x) ∂gL.e6) ≤
      B*(1+∫ x in incl ⁻¹' g.ball (incl p) (2*r), K x ∂gL.e6)) →
    (∫ x, max 0 (gL.abj.aF x) ∂gL.e6) ≤
      (⌈RiemannianMetric.akE (m+k) 1 6 /
        RiemannianMetric.akE (m+k) 1 (r/4)⌉₊:ℝ)*B*
          (1+∫ x, K x ∂gL.e6) := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k)))=m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  dsimp only
  let L := afj f U c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  intro hcompact hnonempty hdiam K hKc hKn r B hr hr1 hB hbound
  let : CompactSpace L := hcompact
  let : Nonempty L := hnonempty
  let p : L := Classical.arbitrary L
  have hincl := aF1 (m := m) hf U hreg c
  have lU (x:L) : incl x∈g.ball (incl p) 2 := by
    change g.edist (incl p) (incl x)<ENNReal.ofReal 2
    have hd := RiemannianMetric.cN9 gL g hincl
      (dMc hf U hreg c g) p x
    exact (hd.trans (hdiam p x)).trans_lt (by norm_num)
  have hRi : Integrable (fun x:L => max 0 (gL.abj.aF x))
      gL.e6 :=
    (continuous_const.max gL.abj.ayr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKi : Integrable K gL.e6 :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact g.stG D hc hn hsec (incl p)
    incl hincl.continuous.measurable lU gL.e6
    (fun x:L => max 0 (gL.abj.aF x)) K hRi hKi
    (fun _ => le_max_left _ _) hKn hr hr1 hB hbound
end
section
noncomputable section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
theorem PoincareMT.RiemannianMetric.svi
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hn : 1 ≤ m+k)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1 ≤ D.oH x v w)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (h i))
    (U : Opens M) {δ C : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2)) (hC : 0 ≤ C)
    (hunit : ∀ x ∈ U, ∀ i,
      g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (g.gradient (h i) x) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (g.gradient (h i) x) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ ∧
      |g.inner x (g.gradient (h i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    (hH : ∀ x ∈ U, ∀ i w,
      D.k8 (f i) x w w ≤ C * g.inner x w w ∧
      D.k8 (h i) x w w ≤ C * g.inner x w w) (p : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let A := 9 * Real.exp (128*C*r)
    let q := r / (4*A^k)
    let N := ⌈PoincareMT.RiemannianMetric.akE (m+k) 1 3 /
      PoincareMT.RiemannianMetric.akE (m+k) 1 (q/2)⌉₊
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        (∀ x ∈ U, F x = c → x ∈ g.ball p 1) →
        (∀ x ∈ U, F x = c → ∀ z,
          g.edist x z ≤ ENNReal.ofReal (40*r) → z ∈ U) →
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let L := afj F U c
        let gL := g.aoz hF U hreg c
        IsCompact (Set.univ : Set L) ∧ PoincareMT.mC gL ∧
          Finite (ConnectedComponents L) ∧ Nat.card (ConnectedComponents L) ≤ N ∧
          ∀ x y : L, y ∈ connectedComponent x →
            gL.edist x y ≤ ENNReal.ofReal ((N:ℝ)*r/2) := by
  classical
  let F := fun y i => f i y
  let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
  let A := 9*Real.exp (128*C*r)
  let q := r/(4*A^k)
  let N := ⌈PoincareMT.RiemannianMetric.akE (m+k) 1 3 /
    PoincareMT.RiemannianMetric.akE (m+k) 1 (q/2)⌉₊
  have hA1 : 1 ≤ A := by
    have he := Real.one_le_exp (show 0≤128*C*r by positivity)
    dsimp only [A]
    linarith
  have hAp : 0 < A^k := pow_pos (by linarith) _
  have hAk1 : 1 ≤ A^k := one_le_pow₀ hA1
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    apply (div_le_one (by positivity : 0<4*A^k)).mpr
    linarith
  have jg : A^k*(2*q) = r/2 := by
    dsimp only [q]
    field_simp
    ring
  obtain ⟨hreg, hlocal⟩ := g.kHc D hc
    f h hf hh U hδ cQ hC hunit atY mD aJw hH hr
  have aEn : δ ≤ 1/(8*((k:ℝ)+1)) := cQ.trans
    (one_div_le_one_div_of_le (by positivity) (by
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      nlinarith [sq_nonneg (k:ℝ)]))
  obtain ⟨a2v, sxO⟩ := g.nOd
    D hc hsec f (fun x i => g.gradient (h i) x) hf U hδ aEn
    (show 0≤C/2 by positivity) hunit atY (fun x hx i j hij => (mD x hx i j hij).1)
    aJw (fun x hx i w => by simpa using (hH x hx i w).1)
    p (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)≤1 by norm_num)
    (show 0<80*r by positivity)
  refine ⟨hreg, ?_⟩
  intro c lU adr
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let L := afj F U c
  let incl := abe F U c
  let gL := g.aoz hF U hreg c
  have hcompact : IsCompact (Set.univ : Set L) := (sxO c
    (fun x hx hfx => by
      simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using
        (show                            g.edist p x < ENNReal.ofReal 1 from lU x hx hfx))
    (fun x hx hfx y hy => adr x hx hfx y (by
      simpa only [show 80*r*(1/2)=40*r by ring] using hy))).1
  let : CompactSpace L := isCompact_univ_iff.mp hcompact
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : L → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : L → Type _) :=
    ⟨⟨gL.inner,gL.toContinuousRiemannianMetric.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace L := EMetricSpace.ofRiemannianMetric (𝓡 m) L
  have kHr : PoincareMT.mC gL := by
    change CompleteSpace L
    infer_instance
  have hloc (x y : L) (hxy : (g.edist (incl x) (incl y)).toReal < 2*q) :
      gL.edist x y ≤ ENNReal.ofReal (r/2) ∧ Joined x y := by
    have hprod : A^k*(g.edist (incl x) (incl y)).toReal < r/2 := by
      rw [← jg]
      exact mul_lt_mul_of_pos_left hxy hAp
    have hbound : ENNReal.ofReal (A^k) * g.edist (incl x) (incl y) ≤
        ENNReal.ofReal (r/2) := by
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top _ _), ← ENNReal.ofReal_mul hAp.le]
      exact ENNReal.ofReal_le_ofReal hprod.le
    have o8 : ENNReal.ofReal (A^k) * g.edist (incl x) (incl y) < ENNReal.ofReal r :=
      hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith))
    have he := hlocal c x y (adr _ x.1.2 x.2) o8
    exact ⟨he.1.trans hbound, he.2⟩
  have himage (x : L) : incl x ∈ g.ball p 1 := lU _ x.1.2 x.2
  obtain ⟨hfinite,hcard⟩ := g.nOA
    p hn hq hq1 hc D hsec incl himage
    (fun x y hxy => pathComponent_subset_component y (hloc x y hxy).2.symm)
  refine ⟨hcompact,kHr,hfinite,hcard,?_⟩
  intro x y hxy
  let E := connectedComponent x
  let : ConnectedSpace E := Subtype.connectedSpace isConnected_connectedComponent
  have hEfin : ∀ a b : E, EDist.edist a b ≠ ⊤ := Poincare.cOd
  let : MetricSpace E := EMetricSpace.toMetricSpace hEfin
  let xE : E := ⟨x,mem_connectedComponent⟩
  let yE : E := ⟨y,hxy⟩
  have bZH (a b : E) (hab : (g.edist (incl a.val) (incl b.val)).toReal < 2*q) :
      dist a b ≤ r/2 := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hloc a.val b.val hab).1
    change (gL.edist a.val b.val).toReal ≤ r/2
    simpa only [ENNReal.toReal_ofReal (by positivity : 0≤r/2)] using he
  have hdiam := g.nOB p hn hq hq1
    (show 0≤r/2 by positivity) hc D hsec (fun z : E => incl z.val)
    (fun z => himage z.val) bZH xE yE
  have kHI : (gL.edist x y).toReal ≤ (N:ℝ)*(r/2) := hdiam
  have hreal : (gL.edist x y).toReal ≤ (N:ℝ)*r/2 := by
    simpa only [mul_div_assoc] using kHI
  have hne : gL.edist x y ≠ ⊤ := hEfin xE yE
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hreal
end
end
section
noncomputable section
open Set Function TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
theorem PoincareMT.RiemannianMetric.sxU
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((m+1)+k))) M]
    [IsManifold (𝓡 ((m+1)+k)) ∞ M]
    (g : RiemannianMetric ((m+1)+k) M) (D : aO g)
    (hc : mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 ((m+1)+k)) x),
      -1 ≤ D.oH x v w)
    (f h : Fin k → M → ℝ) (F G : M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,ℝ) ∞ (h i))
    (hF : ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,ℝ) ∞ F)
    (hG : ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,ℝ) ∞ G)
    (U : Opens M) {δ H r η s : ℝ} (hδ : 0≤δ)
    (cQ : δ≤1/(8*((k:ℝ)+2))) (bRP : 0≤H)
    (hr : 0<r) (hr1 : r≤1) (hη : 0<η) (hs : 0<s)
    (hunit : ∀ x∈U, ∀ i : Fin (k+1),
      g.cV x (g.gradient ((Fin.cons F f : Fin (k+1) → M → ℝ) i) x)≤1 ∧
      g.cV x (g.gradient ((Fin.cons G h : Fin (k+1) → M → ℝ) i) x)≤1)
    (hpair : ∀ x∈U, ∀ i : Fin (k+1),
      g.inner x (g.gradient ((Fin.cons F f : Fin (k+1) → M → ℝ) i) x)
        (g.gradient ((Fin.cons G h : Fin (k+1) → M → ℝ) i) x)≤ -1+2*δ)
    (mD : ∀ x∈U, ∀ i j : Fin (k+1), i≠j →
      |g.inner x (g.gradient ((Fin.cons F f : Fin (k+1) → M → ℝ) i) x)
        (g.gradient ((Fin.cons F f : Fin (k+1) → M → ℝ) j) x)|≤δ)
    (aJw : ∀ x∈U, ∀ i j : Fin (k+1), i≠j →
      g.inner x (g.gradient ((Fin.cons F f : Fin (k+1) → M → ℝ) i) x)
        (g.gradient ((Fin.cons F f : Fin (k+1) → M → ℝ) j) x)≤0)
    (hH : ∀ x∈U, ∀ i : Fin (k+1), ∀ v : TangentSpace (𝓡 ((m+1)+k)) x,
      D.k8 ((Fin.cons F f : Fin (k+1) → M → ℝ) i) x v v≤(H/r)*g.inner x v v)
    (p : M) (b : ℝ) :
    let P := fun x i => f i x
    let hP : ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x∈U, Surjective (mfderiv (𝓡 ((m+1)+k)) 𝓘(ℝ,Fin k → ℝ) P x),
      ∀ c : Fin k → ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+1)+k)))=(m+1)+k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m+1) hP U hreg c
        letI := akU (m := m+1) hP U hreg c
        let gP := g.aoz hP U hreg c
        let φ := fun z : afj P U c => F (abe P U c z)-b+s/16
        ∃ hφ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ φ,
          (∀ z, (1/2≤gP.cV z (gP.gradient φ z) ∧
            gP.cV z (gP.gradient φ z)≤1) ∧
            ∀ v : TangentSpace (𝓡 (m+1)) z,
              gP.abj.k8 φ z v v≤(2*H/r)*gP.inner z v v) ∧
          ∀ (t : ℝ), 0<t → t<s/8 →
            (∀ (x : M), x∈U → P x=c → F x=t+b-s/16 →
              g.edist p x<ENNReal.ofReal (2*r)) →
            (∀ (x : M), x∈U → P x=c → F x=t+b-s/16 → ∀ (y : M),
              g.edist x y≤ENNReal.ofReal (η*r) → y∈U) →
            gP.aTd hφ t≤
              RiemannianMetric.eHo m (k+1) H η*r^m := by
  classical
  let φ₀ := fun x => F x-b+s/16
  let fs : Fin (k+1) → M → ℝ := Fin.snoc f φ₀
  let e := finRotate (k+1)
  let w := fun x i => g.gradient ((Fin.cons G h : Fin (k+1) → M → ℝ) (e i)) x
  have hφ₀ : ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,ℝ) ∞ φ₀ :=
    (hF.sub contMDiff_const).add contMDiff_const
  have hfs : ∀ i, ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,ℝ) ∞ (fs i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [fs,Fin.snoc_last] using hφ₀
    · simpa only [fs,Fin.snoc_castSucc] using hf j
  have hshift : φ₀=(fun x => (-b+s/16)+F x) := by funext x; dsimp [φ₀]; ring
  have oR (i : Fin (k+1)) (x:M) :
      g.gradient (fs i) x = g.gradient ((Fin.cons F f : Fin (k+1) → M → ℝ) (e i)) x := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fs,Fin.snoc_last,e,finRotate_last,Fin.cons_zero]
      rw [hshift]
      exact D.d2Q ((hF x).mdifferentiableAt (by simp)) _
    · have he : e j.castSucc=j.succ := finRotate_of_lt j.isLt
      simp only [fs,Fin.snoc_castSucc,he,Fin.cons_succ]
  have agQ (i : Fin (k+1)) (x:M) (v : TangentSpace (𝓡 ((m+1)+k)) x) :
      D.k8 (fs i) x v v =
        D.k8 ((Fin.cons F f : Fin (k+1) → M → ℝ) (e i)) x v v := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fs,Fin.snoc_last,e,finRotate_last,Fin.cons_zero]
      rw [hshift]
      exact D.e82 (hF x) _ _ _
    · have he : e j.castSucc=j.succ := finRotate_of_lt j.isLt
      simp only [fs,Fin.snoc_castSucc,he,Fin.cons_succ]
  have akj := g.sxD
    D hc hsec fs w hfs U hδ cQ bRP
    (fun x hx i => by simpa only [oR] using hunit x hx (e i))
    (fun x hx i => by simpa only [oR] using hpair x hx (e i))
    (fun x hx i j hij => by simpa only [oR] using mD x hx (e i) (e j) (e.injective.ne hij))
    (fun x hx i j hij => by simpa only [oR] using aJw x hx (e i) (e j) (e.injective.ne hij))
    (fun x hx i v => by simpa only [agQ] using hH x hx (e i) v)
    p hr hr1 hη
  have hprefix : (fun x (i:Fin k) => fs i.castSucc x)=(fun x i => f i x) := by
    funext x i
    simp only [fs,Fin.snoc_castSucc]
  have hlast : fs (Fin.last k)=φ₀ := by simp only [fs,Fin.snoc_last]
  have nOC :
      ∃ hP : ContMDiff (𝓡 ((m+1)+k)) 𝓘(ℝ,Fin k → ℝ) ∞
          (fun x (i:Fin k) => fs i.castSucc x),
      ∃ hp : ∀ x∈U, Surjective (mfderiv (𝓡 ((m+1)+k)) 𝓘(ℝ,Fin k → ℝ)
          (fun y (i:Fin k) => fs i.castSucc y) x),
        ∀ c : Fin k → ℝ,
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+1)+k)))=(m+1)+k) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI := ajb (m := m+1) hP U hp c
          letI := akU (m := m+1) hP U hp c
          let gP := g.aoz hP U hp c
          let φ := fs (Fin.last k) ∘ abe (fun x (i:Fin k) => fs i.castSucc x) U c
          ∃ hφ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ φ,
            (∀ z, (1/2≤gP.cV z (gP.gradient φ z) ∧
              gP.cV z (gP.gradient φ z)≤1) ∧
              ∀ v : TangentSpace (𝓡 (m+1)) z,
                gP.abj.k8 φ z v v≤(2*H/r)*gP.inner z v v) ∧
            ∀ t : ℝ,
              (∀ x∈U, (fun (i:Fin k) => fs i.castSucc x)=c → fs (Fin.last k) x=t →
                g.edist p x<ENNReal.ofReal (2*r)) →
              (∀ x∈U, (fun (i:Fin k) => fs i.castSucc x)=c → fs (Fin.last k) x=t → ∀ y,
                g.edist x y≤ENNReal.ofReal (η*r) → y∈U) →
              gP.aTd hφ t≤
                RiemannianMetric.eHo m (k+1) H η*r^m := by
    exact ⟨contMDiff_pi_space.mpr (fun i => hfs i.castSucc), akj⟩
  rw [hprefix,hlast] at nOC
  obtain ⟨_,hpre,aeW⟩ := nOC
  refine ⟨hpre,?_⟩
  intro c
  obtain ⟨hφ,hbounds,hvol⟩ := aeW c
  refine ⟨hφ,hbounds,?_⟩
  intro t ht ht' lU adr
  apply hvol t
  · intro x hx hfx he
    apply lU x hx ((congrFun hprefix x).symm.trans hfx)
    change F x-b+s/16=t at he
    linarith
  · intro x hx hfx he
    apply adr x hx ((congrFun hprefix x).symm.trans hfx)
    change F x-b+s/16=t at he
    linarith
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
theorem suZ
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
    [IsManifold (𝓡 (m + 2)) ∞ M]
    {g : RiemannianMetric (m + 2) M}
    (D : aO g) (hc : mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m + 2)) x),
      -1 ≤ D.oH x v w)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I) (kZ : IsProperMap (I.restrictPreimage f))
    {l H a₀ a b R : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (ha : 0 < a) (gk1 : a₀ < a) (hab : a < b)
    (abC : Icc a₀ (3 * b / 2) ⊆ I) (hR : 0 < R) (p : M)
    (oM : ∀ x : M, f x ∈ I →
      l ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1)
    (agQ : ∀ x : M, f x ∈ I → ∀ v : TangentSpace (𝓡 (m + 2)) x,
      D.k8 f x v v ≤ H * g.inner x v v)
    (hball : f ⁻¹' Icc a₀ (3 * b / 2) ⊆ g.ball p R) :
    let C := RiemannianMetric.akE (m + 2) 1 R / (a - a₀) *
      Real.exp ((((m + 1 : ℕ) : ℝ) * H / l ^ 2) * (3 * b / 2 - a₀))
    let α := max 1 (max (1 / l) (max ((H / l) * (3 * b / 2)) (C / a ^ (m + 1))))
    0 < α ∧
      (∀ t ∈ Icc a (3 * b / 2), g.aTd hf t ≤ α * t ^ (m + 1)) ∧
      (∀ t ∈ Icc a (3 * b / 2), ∀ x, f x = t →
        ∀ v : TangentSpace (𝓡 (m + 2)) x,
          g.inner x (D.gradient f x) v = 0 →
          D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ (α / t) * g.inner x v v) ∧
      ∀ x ∈ f ⁻¹' Icc a (3 * b / 2),
        1 / α ≤ g.cV x (g.gradient f x) ∧
          g.cV x (g.gradient f x) ≤ 1 := by
  let C := RiemannianMetric.akE (m + 2) 1 R / (a - a₀) *
    Real.exp ((((m + 1 : ℕ) : ℝ) * H / l ^ 2) * (3 * b / 2 - a₀))
  let α := max 1 (max (1 / l) (max ((H / l) * (3 * b / 2)) (C / a ^ (m + 1))))
  have hα : 0 < α := zero_lt_one.trans_le (le_max_left _ _)
  have hlα : 1 / l ≤ α := (le_max_left _ _).trans (le_max_right _ _)
  have hHα : (H / l) * (3 * b / 2) ≤ α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCα : C / a ^ (m + 1) ≤ α :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have lU : Icc a (3 * b / 2) ⊆ I :=
    fun t ht => abC ⟨gk1.le.trans ht.1, ht.2⟩
  have aeW : ∀ t ∈ Icc a (3 * b / 2), g.aTd hf t ≤ C := by
    simpa only [one_mul] using D.suG
      hc hsec hf hI kZ hl (show (0 : ℝ) ≤ 1 by norm_num) hH gk1
      (show a ≤ 3 * b / 2 by linarith) abC hR p oM agQ hball
  refine ⟨hα, ?_, ?_, ?_⟩
  · intro t ht
    have hC : C ≤ α * a ^ (m + 1) := (div_le_iff₀ (pow_pos ha _)).mp hCα
    exact (aeW t ht).trans (hC.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht.1 _) hα.le))
  · intro t ht x hxt v _
    have hx : f x ∈ I := hxt ▸ lU ht
    have hs : l ≤ Real.sqrt (D.aiZ f x) := (oM x hx).1
    have agR : 0 < Real.sqrt (D.aiZ f x) := hl.trans_le hs
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 2)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hv : 0 ≤ g.inner x v v := by
      change 0 ≤ inner ℝ v v
      exact real_inner_self_nonneg
    have hHt : H / l ≤ α / t := (le_div_iff₀ (ha.trans_le ht.1)).mpr
      ((mul_le_mul_of_nonneg_left ht.2 (div_nonneg hH hl.le)).trans hHα)
    calc
      D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤
          (H * g.inner x v v) / Real.sqrt (D.aiZ f x) :=
        div_le_div_of_nonneg_right (agQ x hx v) agR.le
      _ ≤ (H * g.inner x v v) / l :=
        div_le_div_of_nonneg_left (mul_nonneg hH hv) hl hs
      _ = (H / l) * g.inner x v v := by ring
      _ ≤ (α / t) * g.inner x v v := mul_le_mul_of_nonneg_right hHt hv
  · intro x hx
    exact ⟨((one_div_le hl hα).mp hlα).trans (oM x (lU hx)).1,
      (oM x (lU hx)).2⟩
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.agK
theorem ukA (L : ℂ ≃L[ℝ] ℂ)
    (hL : IsConformalMap (L : ℂ →L[ℝ] ℂ)) :
    IsConformalMap (L.symm : ℂ →L[ℝ] ℂ) := by
  obtain ⟨c, hc, d7⟩ := (isConformalMap_iff _).mp hL
  apply (isConformalMap_iff _).mpr
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro u v
  have h := d7 (L.symm u) (L.symm v)
  simp only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at h
  rw [h]
  simp [hc.ne']
theorem ukB
    (e : OpenPartialHomeomorph ℂ ℂ) {c : ℂ} (hc : c ∈ e.source)
    (hs : ContDiffAt ℝ ∞ e c)
    (hp : ∀ᶠ z in 𝓝[≠] c, ContDiffAt ℝ ∞ e z ∧ IsConformalMap (fderiv ℝ e z)) :
    ContDiffAt ℝ ∞ e.symm (e c) ∧ Function.Injective (fderiv ℝ e c) := by
  have bO3 : ∀ᶠ y in 𝓝[≠] e c,
      ContDiffAt ℝ ∞ e.symm y ∧ IsConformalMap (fderiv ℝ e.symm y) := by
    rw [eventually_nhdsWithin_iff] at hp ⊢
    filter_upwards [e.open_target.mem_nhds (e.map_source hc),
      (e.tendsto_symm hc).eventually hp] with y hy hys hyne
    have ukC : e.symm y ≠ c := by
      intro heq
      exact hyne ((e.right_inv hy).symm.trans (congrArg e heq))
    obtain ⟨hsy, abP⟩ := hys ukC
    let A := fderiv ℝ e (e.symm y)
    have hinj : Function.Injective A := abP.injective
    have hsurj : Function.Surjective A :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
    have hD : HasFDerivAt e (L : ℂ →L[ℝ] ℂ) (e.symm y) :=
      (hsy.differentiableAt (by simp)).hasFDerivAt
    refine ⟨e.contDiffAt_symm hy hD hsy, ?_⟩
    rw [(e.hasFDerivAt_symm hy hD).fderiv]
    exact ukA L abP
  have hi : ContDiffAt ℝ ∞ e.symm (e c) :=
    q6.nUC (e.symm.continuousAt (e.map_source hc)) bO3
  refine ⟨hi, ?_⟩
  have hcomp := ((hi.differentiableAt (by simp)).hasFDerivAt).comp c
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ ℂ) c :=
    (hasFDerivAt_id c).congr_of_eventuallyEq (e.eventually_left_inverse hc)
  have heq := hcomp.unique hid
  intro u v huv
  have h := congrArg (fderiv ℝ e.symm (e c)) huv
  change ((fderiv ℝ e.symm (e c)).comp (fderiv ℝ e c)) u =
    ((fderiv ℝ e.symm (e c)).comp (fderiv ℝ e c)) v at h
  simpa only [heq, ContinuousLinearMap.id_apply] using h
theorem ukD
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hcU : Ql f U)
    (hi : InjOn f U) (ho : ∀ z ∈ U, 𝓝 (f z) ≤ map f (𝓝 z))
    {c : ℂ} (hc : c ∈ U) (hs : ContDiffAt ℝ ∞ f c)
    (hp : ∀ᶠ z in 𝓝[≠] c, ContDiffAt ℝ ∞ f z ∧ IsConformalMap (fderiv ℝ f z)) :
    Function.Injective (fderiv ℝ f c) := by
  have hopen : IsOpenMap (U.domRestrict f) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro z
    have h := ho z z.property
    rw [← hU.nhdsWithin_eq z.property, ← map_nhds_subtype_val, map_map] at h
    exact h
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.toPartialEquiv f U) hcU hopen hU
  exact (ukB e hc hs hp).2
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
theorem h7j : IsConnected aaP := by
  have hs : IsConnected (Metric.sphere (0 : Plane) 1) :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one
  have hi : IsConnected (Ioo (1 : ℝ) 2) := isConnected_Ioo (by norm_num)
  have himage := (hs.prod hi).image (fun p : Plane × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have heq : aaP = (fun p : Plane × ℝ => p.2 • p.1) ''
      (Metric.sphere (0 : Plane) 1 ×ˢ Ioo (1 : ℝ) 2) := by
    ext x
    simp only [aaP, mem_ofPred_eq, mem_image, mem_prod, mem_Ioo, Prod.exists]
    constructor
    · intro hx
      have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx.1
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_norm, inv_mul_cancel₀ hxpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hs
      rw [norm_smul, hs, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_trans zero_lt_one ht.1)]
      exact ht
  rw [heq]
  exact himage
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ujI {H : Plane → ℝ}
    (hHs : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hnon : ¬ ∃ c : ℝ, EqOn H (fun _ => c) aaP) :
    ∃ x ∈ aaP, D.gradient H x ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hdiff : DifferentiableOn ℝ H aaP :=
    (contMDiffOn_iff_contDiffOn.mp hHs).differentiableOn (by simp)
  have hzero : EqOn (fderiv ℝ H) 0 aaP := by
    intro x hx
    ext v
    have h := D.aha H x v
    rw [hnone x hx] at h
    have heq : mvfderiv (𝓡 2) H x v = fderiv ℝ H x v := by
      simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
      rfl
    rw [heq] at h
    simpa using h.symm
  obtain ⟨c, hc⟩ := a5t.exists_is_const_of_fderiv_eq_zero
    h7j.isPreconnected hdiff hzero
  exact hnon ⟨c, hc⟩
end PoincareMT.agK
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology NNReal
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
theorem yEr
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
    (f : G.f9.carrier → L.f9.carrier) (hf : Continuous f)
    (hconv : letI := (L.m4.w9 0).toMetricSpace
      ∀ K : Set G.f9.carrier, IsCompact K →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop K) :
    Function.Surjective f := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  intro y
  let r := dist L.m4.base y + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hy : y ∈ L.m4.awj 0 r := by
    change y ∈ (L.m4.w9 0).ball L.m4.base r
    rw [← (L.m4.w9 0).toMetricSpace_ball, Metric.mem_ball, dist_comm]
    dsimp [r]
    linarith
  let a75 (k : ℕ) := ((G.embedding (σ k)).inverse
    (0, ((L.embedding (σ k)).toFun (0, y)).2)).2
  let K := closure (G.m4.awj 0 (4 * r))
  have hK : IsCompact K :=
    (G.m4.w9 0).aLd azO
      G.m4.base (4 * r)
  have hxK : ∀ᶠ k in atTop, a75 k ∈ K := by
    filter_upwards [hσ.tendsto_atTop.eventually (eyI C H F L G
      aET aBC aHw azO (fun k r ↦ (hsource k r).symm) hr)] with k hk
    exact subset_closure (hk.1 hy)
  obtain ⟨x, _, τ, hτ, hlim⟩ := hK.tendsto_subseq' hxK.frequently
  have huc : TendstoUniformlyOn (fun k z ↦ ((L.embedding (σ (τ k))).inverse
      (0, ((G.embedding (σ (τ k))).toFun (0, z)).2)).2) f atTop K := by
    intro u hu
    exact hτ.tendsto_atTop.eventually (hconv K hK u hu)
  have bzH := huc.tendsto_comp hf.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, hτ.tendsto_atTop.eventually hxK⟩)
  have heq : (fun k ↦ ((L.embedding (σ (τ k))).inverse
      (0, ((G.embedding (σ (τ k))).toFun (0, a75 (τ k))).2)).2) =ᶠ[atTop]
      (fun _ ↦ y) := by
    filter_upwards [(hσ.comp hτ).tendsto_atTop.eventually
      (mdr C H F L G aET aBC aHw azO
        (fun k r ↦ (hsource k r).symm) hr)] with k hk
    exact hk y hy
  refine ⟨x, ?_⟩
  exact tendsto_nhds_unique bzH (tendsto_const_nhds.congr' heq.symm)
theorem yEs
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k,
      (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0) :
    letI := (L.m4.w9 0).toMetricSpace
    letI := (G.m4.w9 0).toMetricSpace
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ e : G.f9.carrier ≃ᵢ L.f9.carrier,
      ∀ K : Set G.f9.carrier, IsCompact K →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) e atTop K := by
  classical
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  obtain ⟨σ, hσ, f, hf, hconv⟩ := yEn C F H G L
    aBC aET azO aHw hsource d7
  have hsurj := yEr C F H G L aBC aET azO aHw
    hsource hσ f hf.continuous hconv
  let e : G.f9.carrier ≃ᵢ L.f9.carrier :=
    { Equiv.ofBijective f ⟨hf.injective, hsurj⟩ with isometry_toFun := hf }
  exact ⟨σ, hσ, e, hconv⟩
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qd M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem yAW
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qu σ) (q : G.limit.carrier.carrier)
    {a : Qa ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {v : Qa ℝ (Fin n) → ℝ}
    (hlim : Qr
      (fun k x => G.aA5 (σ k)
        ((chartAt (Qa ℝ (Fin n)) q).symm x) τ) v atTop (Metric.ball a r))
    (i : Fin n) :
    Tendsto (fun k => ∫ x in Metric.ball a (r / 2),
      (fderiv ℝ (fun y => G.aA5 (σ k)
        ((chartAt (Qa ℝ (Fin n)) q).symm y) τ) x (EuclideanSpace.single i 1) -
        fderiv ℝ v x (EuclideanSpace.single i 1)) ^ 2) atTop (𝓝 0) := by
  have bOD : 0 < τ := hτ
  have cQ : Metric.closedBall a r ⊆ (chartAt (Qa ℝ (Fin n)) q).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  obtain ⟨L, C, hC, hbounds⟩ :=
    G.iCl P q hr hτ lC
  obtain ⟨c, hc, hell⟩ := G.yAX
    q (isCompact_closedBall a r) cQ hτ
  let φ : ContDiffBump a := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : _ → ℝ) := φ.contDiff
  obtain ⟨D, hD⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  have hφO : tsupport (φ : _ → ℝ) ⊆ Metric.ball a r := by
    rw [φ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [φ]; linarith)
  have hclosure : closure (Metric.ball a r) = Metric.closedBall a r :=
    closure_ball a hr.ne'
  have drn : closure (Metric.ball a (r / 2)) = Metric.closedBall a (r / 2) :=
    closure_ball a (half_pos hr).ne'
  let : IsFiniteMeasure (volume.restrict (Metric.ball a r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let : IsFiniteMeasure (volume.restrict (Metric.ball a (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply Poincare.Analysis.Elliptic.yAY
    Metric.isOpen_ball Metric.isOpen_ball
    (by rw [drn]; exact isCompact_closedBall _ _)
    (by rw [drn]; exact Metric.closedBall_subset_ball (by linarith))
    hc hC (le_max_right D 0) hlim
    (((G.iCm q
      (isCompact_closedBall a r) cQ hτ).mono Metric.ball_subset_closedBall).seq_tendstoUniformlyOn
        σ hσ.tendsto_atTop)
    (F := fun k => (S.rescaling (G.subsequence (σ k))).eWI
      S.reference τ (G.aBJ (σ k) q))
    (f := fun k => (S.rescaling (G.subsequence (σ k))).fpo
      S.reference τ (G.aBJ (σ k) q))
    (L := L) ?_ hφ φ.hasCompactSupport hφO (fun _ => φ.nonneg) (fun _ => φ.le_one)
    (fun x hx => φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)) ?_ i
  · filter_upwards [hσ.tendsto_atTop.eventually hbounds, hσ.tendsto_atTop.eventually hell,
      hσ.tendsto_atTop.eventually (bq5 (by norm_num : (-1 : ℝ) < 0))]
      with k hk he hk₀
    obtain ⟨iCn, mcQ⟩ := G.drm (σ k) q
    have hsrc : closure (Metric.ball a r) ⊆ (G.aBJ (σ k) q).source :=
      hclosure ▸ hk.2.1
    have hcompact : Qm (closure (Metric.ball a r)) :=
      hclosure ▸ isCompact_closedBall a r
    refine ⟨hk.1, ?_, ?_, hk.2.2.1, hk.2.2.2, ?_, ?_, ?_⟩
    · exact fun l => (S.rescaling (G.subsequence (σ k))).yAZ
        P S.reference bOD (G.aBJ (σ k) q) iCn mcQ
        Metric.isOpen_ball hcompact hsrc l
    · exact (S.rescaling (G.subsequence (σ k))).yA0
        P S.reference bOD (G.aBJ (σ k) q) iCn mcQ
        Metric.isOpen_ball hcompact hsrc
    · exact fun x hx w => he x (Metric.ball_subset_closedBall hx) w
    · intro x _ l
      rw [← G.gK3 (σ k) q hk₀ τ]
      exact (S.rescaling (G.subsequence (σ k))).p4a
        S.reference τ (G.aBJ (σ k) q) x l
    · exact fun ψ hψ hψc hψO hψ0 =>
        (S.rescaling (G.subsequence (σ k))).mcM
          P S.reference bOD (G.aBJ (σ k) q) iCn mcQ
          Metric.isOpen_ball hcompact hsrc hψ hψc hψO hψ0
  · intro l x hx
    have hb := (hD x (Metric.ball_subset_closedBall hx)).trans (le_max_left D 0)
    have h := (fderiv ℝ (φ : _ → ℝ) x).le_opNorm (EuclideanSpace.single l 1)
    simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] using
      h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
theorem p4b
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qu σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : Qq
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : Qa ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    (i : Fin n) :
    Tendsto (fun k => ∫ x in Metric.ball a (r / 2),
      (fderiv ℝ (fun y => G.aA5 (σ k)
        ((chartAt (Qa ℝ (Fin n)) q).symm y) τ) x (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y => l ((chartAt (Qa ℝ (Fin n)) q).symm y, τ)) x
          (EuclideanSpace.single i 1)) ^ 2) atTop (𝓝 0) := by
  have cQ : Metric.closedBall a r ⊆ (chartAt (Qa ℝ (Fin n)) q).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  let c : Qa ℝ (Fin n) → G.limit.carrier.carrier × ℝ :=
    fun x => ((chartAt (Qa ℝ (Fin n)) q).symm x, τ)
  have hc : Ql c (Metric.closedBall a r) :=
    ((chartAt (Qa ℝ (Fin n)) q).symm.continuousOn.mono cQ).prodMk
      continuousOn_const
  have hcompact := (isCompact_closedBall a r).image_of_continuousOn hc
  have hsub : c '' Metric.closedBall a r ⊆
      univ ×ˢ Ioi (0 : ℝ) := by
    rintro z ⟨x, _, rfl⟩
    exact ⟨mem_univ _, hτ⟩
  have hconv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcompact).mp
    (hlim.mono hsub)
  apply G.yAW P hσ q hr hτ lC
  exact (hconv.comp c).mono (fun x hx => mem_image_of_mem c (Metric.ball_subset_closedBall hx))
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
open mc5
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] {K : oz n M}
theorem p4W
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z : Qf (𝓡 n) p} {τ s A : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS)
    (hs : 0 < s) (hsτ : s ≤ τ)
    (j6 : aat K.flow 0 p (G.gamma Z τ) τ ≤ A) :
    aat K.flow 0 p (G.gamma Z s) s ≤ A * Real.sqrt τ / Real.sqrt s := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hs)).mpr
  exact (P.p4U G hreg hs hsτ).trans
    (mul_le_mul_of_nonneg_right j6 (Real.sqrt_nonneg τ))
theorem p4X
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z : Qf (𝓡 n) p} {τ s A : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS)
    (hs : 0 < s) (hsτ : s ≤ τ) (hA : 1 ≤ A)
    (j6 : aat K.flow 0 p (G.gamma Z τ) τ ≤ A) :
    (K.flow.metric (-s)).cV (G.gamma Z s) (jV (G.gamma Z) s) ≤
      2 * ccj A τ s := by
  have h := P.yCO G hreg hs hsτ
  rw [zero_sub] at h
  have hbound : 3 * (aat K.flow 0 p (G.gamma Z τ) τ * Real.sqrt τ) /
      (s * Real.sqrt s) ≤ 3 * (A * Real.sqrt τ / (s * Real.sqrt s)) := by
    have hh := mul_le_mul_of_nonneg_right j6 (Real.sqrt_nonneg τ)
    have hh' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (3 : ℝ)))
      (mul_nonneg hs.le (Real.sqrt_nonneg s))
    exact hh'.trans_eq (by ring)
  have hsq := mc6 (by linarith : 0 ≤ A) (hs.trans_le hsτ).le hs
  have hc := mc7 (by linarith : 0 < A) (hs.trans_le hsτ) hs
  nlinarith [h.trans hbound]
theorem yCY
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z W : Qf (𝓡 n) p} {τ s A r : ℝ}
    (hZ : (Z, τ) ∈ G.toapa.ahS)
    (hW : (W, τ) ∈ G.toapa.ahS)
    (hs : 0 < s) (hsτ : s ≤ τ) (hA : 1 ≤ A)
    (gK4 : aat K.flow 0 p (G.gamma Z τ) τ ≤ A)
    (eyF : aat K.flow 0 p (G.gamma W τ) τ ≤ A)
    (hr : (2 * (n : ℝ) + 604) * ccj A τ s < r) :
    ∀ᶠ t in 𝓝[>] s,
      slope (fun t => ((K.flow.metric (-t)).edist (G.gamma Z t) (G.gamma W t)).toReal) s t < r := by
  have hτ := hZ.1.choose
  have hR := hZ.1.choose_spec.choose
  have fcS (V : Qf (𝓡 n) p) :
      Qi 𝓘(ℝ, ℝ) (𝓡 n) ∞ (G.gamma V) (Ioo 0 R) := by
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨(K.flow.metric 0).toRiemannianMetric⟩
    intro t ht
    exact ((G.bwt.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ V, ht⟩)).comp t
        (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  have htime : -s ∈ interior (Iic (0 : ℝ)) := by
    rw [interior_Iic]
    exact neg_neg_of_pos hs
  have hc := mc7 (by linarith : 0 < A) hτ hs
  obtain ⟨u, d, hu, j4, hd, hdb⟩ := P.yCU
    p (G.gamma Z s) (G.gamma W s) hs hc
    (P.p4W G hZ hs hsτ gK4)
    (P.p4W G hW hs hsτ eyF)
  apply K.flow.woL isOpen_Ioo (fcS Z) (fcS W)
    htime ⟨hs, hsτ.trans_lt hR⟩ hu j4 hd
  have hd' := hdb.trans (yCZ (n := n) hA hs hsτ)
  have hvZ := P.p4X G hZ hs hsτ hA gK4
  have hvW := P.p4X G hW hs hsτ hA eyF
  change _ + (K.flow.metric (-s)).cV _ (jV (G.gamma Z) s) +
    (K.flow.metric (-s)).cV _ (jV (G.gamma W) s) < r
  nlinarith
end PoincareMT.agf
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem p4E
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hlim : Qq (fun k z => G.aA5 k z.1 z.2)
      l atTop (univ ×ˢ Ioi (0 : ℝ))) {τ : ℝ} (hτ : 0 < τ)
    {V : Set G.limit.carrier.carrier} (hV : MeasurableSet V) (hcompact : Qm (closure V)) :
    Tendsto
      (fun k => ∫⁻ x in V, ENNReal.ofReal
        (τ ^ (-(n : ℝ) / 2) * Real.exp (-G.aA5 k x τ))
        ∂(G.limit.flow.metric (-τ)).e6)
      atTop (𝓝 (∫⁻ x in V, ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
        ∂(G.limit.flow.metric (-τ)).e6)) := by
  let g := G.limit.flow.metric (-τ)
  let c : ℝ := τ ^ (-(n : ℝ) / 2)
  have hc : 0 ≤ c := Real.rpow_nonneg hτ.le _
  apply tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ENNReal.ofReal c)
  · obtain ⟨j, hj⟩ := G.aoZ hcompact
    filter_upwards [eventually_ge_atTop j,
      bq5 (by norm_num : (-1 : ℝ) < 0)] with k hjk hk
    have hsource : V ⊆ G.exhaustion k :=
      subset_closure.trans (hj.trans (G.auQ hjk))
    have hmap : Ql (G.bUo k) V := by
      exact (((G.embedding k).baT (G.ae9 k) hk).continuousOn.mono hsource)
    have hcont : Ql (fun x => ENNReal.ofReal
        (τ ^ (-(n : ℝ) / 2) * Real.exp (-G.aA5 k x τ))) V :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (((P.cvt S.reference (S.scale (G.subsequence k) * τ)
            (mul_pos (S.iO _) hτ)).comp_continuousOn hmap).neg)))
    exact hcont.aemeasurable hV
  · exact .of_forall fun k => .of_forall fun x => ENNReal.ofReal_le_ofReal (by
      have hpos := G.jZ2 P k x hτ
      have hexp : Real.exp (-G.aA5 k x τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos.le)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hc)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (measure_mono subset_closure |>.trans_lt (hcompact.measure_lt_top (μ := g.e6))).ne)
  · exact .of_forall fun x => ENNReal.tendsto_ofReal
      (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        ((hlim.tendsto_at
          (show (x, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ x, hτ⟩)).neg)))
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem yBZ
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qu σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : Qq
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ a : G.limit.carrier.carrier, ∃ O : Set (Qa ℝ (Fin n)),
      IsOpen O ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ O ∧
      O ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C
        ((fun x => l (x, τ)) ∘ (chartAt (Qa ℝ (Fin n)) a).symm) O := by
  intro a
  let e := chartAt (Qa ℝ (Fin n)) a
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.open_target (e a)
    (mem_chart_target _ a)
  have hs : Metric.closedBall (e a) (2 * (δ / 4)) ⊆ e.target := by
    intro x hx
    apply hball
    change dist x (e a) < δ
    have hd : dist x (e a) ≤ 2 * (δ / 4) := hx
    linarith
  obtain ⟨C, hC⟩ := G.iCp
    P hσ l hlim a (show 0 < δ / 4 by positivity) hτ (le_refl τ) hs
  refine ⟨Metric.ball (e a) (δ / 4), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), ?_, C, ?_⟩
  · exact Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hs)
  · simpa only [Function.comp_def, mul_one] using hC.comp
      (LipschitzWith.prodMk_right τ).lipschitzOnWith
      (fun x hx => ⟨Metric.ball_subset_closedBall hx, le_refl τ, le_refl τ⟩)
theorem yB0
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qu σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hl : Ql l (univ ×ˢ Ioi (0 : ℝ)))
    (hlim : Qq
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {τ : ℝ} (hτ : 0 < τ) {χ : G.limit.carrier.carrier → ℝ}
    (hχ : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) :
    (∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
      (G.limit.flow.connection (-τ)).laplacian χ x
      ∂(G.limit.flow.metric (-τ)).e6) =
    ∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
      (G.limit.flow.metric (-τ)).inner x
        ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)
        ((G.limit.flow.connection (-τ)).gradient χ x)
      ∂(G.limit.flow.metric (-τ)).e6 := by
  have hlc : Qv (fun x => l (x, τ)) := hl.comp_continuous
    (continuous_id.prodMk continuous_const) (fun x => ⟨mem_univ x, hτ⟩)
  have heq := ((G.limit.flow.connection (-τ)).tyv
    hlc (G.yBZ P hσ l hlim hτ) hχ hc).2
  simp only [mul_assoc, integral_const_mul]
  rw [heq]
theorem yB1
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : Qu σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hl : Ql l (univ ×ˢ Ioi (0 : ℝ)))
    (hlim : Qq
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {τ : ℝ} (hτ : 0 < τ) {χ : G.limit.carrier.carrier → ℝ}
    (hχ : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ)
    {B : ℝ} (hB : 0 ≤ B)
    (aqc : (∫⁻ x, ENNReal.ofReal
      (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
        |(G.limit.flow.metric (-τ)).inner x
          ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)
          ((G.limit.flow.connection (-τ)).gradient χ x)|)
      ∂(G.limit.flow.metric (-τ)).e6) ≤ ENNReal.ofReal B) :
    |∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
      (G.limit.flow.connection (-τ)).laplacian χ x
      ∂(G.limit.flow.metric (-τ)).e6| ≤ B := by
  rw [G.yB0 P hσ l hl hlim hτ hχ hc]
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  have hn (x : G.limit.carrier.carrier) :
      0 ≤ τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) :=
    mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hb := enorm_integral_le_lintegral_enorm
    (μ := (G.limit.flow.metric (-τ)).e6)
    (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
      (G.limit.flow.metric (-τ)).inner x
        ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)
        ((G.limit.flow.connection (-τ)).gradient χ x))
  simp only [Real.enorm_eq_ofReal_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hτ.le _), abs_of_nonneg (Real.exp_nonneg _)] at hb
  exact hb.trans aqc
end PoincareMT.ahf
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.d9
theorem mea
    {l G W : ℝ} (hl : 0 < l) (hG : 0 < G) (hW : 0 ≤ W) :
    ∃ ε₀ > 0, ε₀ ≤ 1 / 4 ∧
      ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [T3Space M]
        [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (D : aO g)
        (_hc : mC g) (N : d9 g), N.epsilon ≤ ε₀ →
        ∀ {f : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        ∀ {C : Set M} {p : M} {H : ℝ}, p ∈ C →
        (∀ (γ : ℝ → M) (L : ℝ), g.og γ (Icc 0 L) →
          γ 0 ∈ C → γ L ∈ C → MapsTo γ (Icc 0 L) C) →
        (∀ x ∈ C, ∀ v : TangentSpace (𝓡 3) x,
          -H * g.inner x v v ≤ D.k8 f x v v) →
        p ∉ N.cO ''
          (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) →
        ∀ {x : M}, x ∈ N.carrier → |(N.dD x).2| ≤ W → x ∈ C →
          H * (g.edist x p).toReal ≤ 2 * l →
          2 * l * (g.edist x p).toReal ≤ f x - f p →
          g.cV x (D.gradient f x) ≤ G →
          let a : TangentSpace (𝓡 3) x := N.scale⁻¹ •
            mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
              N.cO (N.dD x) (0, 1)
          l / 2 ≤ |mvfderiv (𝓡 3) f x a| := by
  let α := l / (2 * G)
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨ε₀, hε₀, cQ, ahG⟩ :=
    yIt.{u} hα hW
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D hc N hN f hf C p H hp hconvex agQ
    aKQ x hx mJ hxC yJ o8 oR
  obtain ⟨L, γ, hL, hzero, j6, hγ, oM, hmin,
    T, hT, _, _, σ, hσ, _, aRQ⟩ := ahG hc N hN hx mJ aKQ
  have uj : (g.edist x p).toReal = L := by
    have hd := hmin 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩
    rw [hzero, j6, zero_sub, abs_neg, abs_of_pos hL] at hd
    rw [hd, ENNReal.toReal_ofReal hL.le]
  rw [uj] at yJ o8
  have hγC : MapsTo γ (Icc 0 L) C :=
    hconvex γ L hγ (hzero ▸ hxC) (j6 ▸ hp)
  have fO := D.p6A hf hL.le hγ oM
    (fun t ht v => agQ (γ t) (hγC ht) v)
  rw [hzero, j6] at fO
  have aRe :
      mvfderiv (𝓡 3) f x (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) ≤ -l := by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      mvfderiv (𝓡 3) f x (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) * L ≤
          f p - f x + H * L ^ 2 / 2 := fO
      _ ≤ -l * L := by nlinarith [mul_le_mul_of_nonneg_right yJ hL.le]
  have p6C := (aRQ 0 ⟨le_rfl, hT.1.le⟩).le
  rw [hzero] at p6C
  have hbound := D.p6B f x
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) _ hσ hα.le hG.le p6C oR aRe
  have mef : l - G * α = l / 2 := by
    dsimp [α]
    field_simp
    ring
  rwa [mef] at hbound
end PoincareMT.d9
end
section
noncomputable section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem p6E (N : d9 g) {f : M → ℝ}
    (hf : Qp (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (q : aZ)
    {t : ℝ} (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qw (fun s : ℝ => f (N.cO (q, s)))
      (mvfderiv (𝓡 3) f (N.cO (q, t))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, t) (0, 1))) t := by
  have hmap := (N.acz.contMDiffAt
    (N.aJf.mem_nhds
      (show (q, t) ∈ N.acG from ⟨mem_univ q, ht⟩))).mdifferentiableAt (by simp)
  have hpair := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) q t).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t)
  have hcomp := ((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hmap.hasMFDerivAt.comp t hpair)
  exact hcomp.hasFDerivAt.hasDerivAt
theorem yIu
    (N : d9 g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (U : Opens M)
    (hU : (U : Set M) ⊆ N.carrier)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ) :
    letI := ahu hf U hreg 2 c
    ContMDiff (𝓡 2) (𝓡 2) ∞
      (fun z : akZ f U c => (N.dD (aai f U c z)).1) := by
  letI := ahu hf U hreg 2 c
  intro z
  exact contMDiffAt_fst.comp z
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds (hU z.1.2))).comp z
        (aTb hf U hreg 2 c z))
theorem yIv
    (N : d9 g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (U : Opens M)
    (hU : (U : Set M) ⊆ N.carrier)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ)
    (aIm : ∀ x ∈ U,
      mvfderiv (𝓡 3) f x
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (N.dD x) (0, 1)) ≠ 0) :
    letI := ahu hf U hreg 2 c
    ∀ z : akZ f U c, Bijective
      (mfderiv (𝓡 2) (𝓡 2)
        (fun y : akZ f U c => (N.dD (aai f U c y)).1) z) := by
  letI := ahu hf U hreg 2 c
  intro z
  let P : akZ f U c → aZ :=
    fun y => (N.dD (aai f U c y)).1
  let A := mfderiv (𝓡 2) (𝓡 2) P z
  have hinj : Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    let x := aai f U c z
    let w := mfderiv (𝓡 2) (𝓡 3) (aai f U c) z v
    let a := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
    have hx : x ∈ N.carrier := hU z.1.2
    have hinc := (aTb hf U hreg 2 c z).mdifferentiableAt (by simp)
    have hinv := (N.afX.contMDiffAt
      (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
    have hcomp := hinv.hasMFDerivAt.comp z hinc.hasMFDerivAt
    have hfst := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
      (N.dD x)).comp z hcomp
    have ha1 : a.1 = 0 := by
      have hd := congrArg (fun L => L v) hfst.mfderiv
      exact hd.symm.trans hv
    have hker : mvfderiv (𝓡 3) f x w = 0 := by
      have hr := e8w hf U hreg 2 c z
      have hw : w ∈ (mfderiv (𝓡 2) (𝓡 3) (aai f U c) z).range := ⟨v, rfl⟩
      rw [hr] at hw
      change (NormedSpace.fromTangentSpace (f x))
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w) = 0
      rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w = 0 from hw, map_zero]
    have bgS : a = a.2 • (0, 1) := by
      change a = (a.2 • (0 : EuclideanSpace ℝ (Fin 2)), a.2 * (1 : ℝ))
      simp only [smul_zero, mul_one]
      apply Prod.ext
      · exact ha1
      · rfl
    have meh :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (N.dD x) a = w :=
      N.c1h hx w
    have hprod : a.2 * mvfderiv (𝓡 3) f x
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (N.dD x) (0, 1)) = 0 := by
      rw [← meh, bgS, map_smul, map_smul, smul_eq_mul] at hker
      exact hker
    have ha2 : a.2 = 0 := (mul_eq_zero.mp hprod).resolve_right (aIm x z.1.2)
    have hazero : a = 0 := Prod.ext ha1 ha2
    rw [hazero, map_zero] at meh
    exact (eGW hf U hreg 2 c z)
      (show mfderiv (𝓡 2) (𝓡 3) (aai f U c) z v =
          mfderiv (𝓡 2) (𝓡 3) (aai f U c) z 0 by
        rw [map_zero]
        exact meh.symm)
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) z) := by
    unfold TangentSpace
    infer_instance
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj⟩
end PoincareMT.d9
end
end
section
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qh M] [NoncompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yH3
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    (p : M) {T : Set M} (hT : IsCompact T) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    letI := g.toMetricSpace
    ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ u p ≤ ε ∧
      (∀ x ∈ T, u x ≤ a7u p x + ε) ∧
      (∀ x ∈ T, 0 < a7u p x →
        |u x - a7u p x| ≤ ε) ∧
      (∀ x ∈ T, g.cV x (D.gradient u x) ≤ 1 + η) ∧
      ∀ x ∈ T, ∀ v : TangentSpace (𝓡 n) x,
        -η * g.inner x v v ≤ D.k8 u x v v := by
  letI := g.toMetricSpace
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  letI : ProperSpace M := g.e9s hc hdist
  have aDQ := g.g7V hc hdist
  let T' := insert p T
  have hT' : IsCompact T' := hT.insert p
  obtain ⟨B, hB⟩ := hT'.bddAbove_image (d3c p).continuous.continuousOn
  let r := 8 / (3 * η)
  have hr : 0 < r := by dsimp [r]; positivity
  let c := max B 0 + r + 1
  have hcpos : 0 < c := by dsimp [c]; linarith [le_max_right B 0]
  let C := aDP p c
  have a1D : IsCompact C :=
    g.fDn D hc hsec hdist p hcpos.le
  have hpC : p ∈ C := e9o p c
    (by simpa only [mem_closedBall, dist_self] using hcpos.le)
  have bSD : IsClosed C := nQh p c
  have hcompl : Cᶜ.Nonempty := nonempty_compl.mpr a1D.ne_univ
  have cW : (frontier C).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨p, hpC⟩, a1D.ne_univ⟩
  have jR9 (x : M) (hx : x ∈ T') : a7u p x ≤ max B 0 :=
    (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hmem (x : M) (hx : x ∈ T') : x ∈ C :=
    (ceu hcpos.le).mp (by
      have := jR9 x hx
      dsimp [c]
      linarith)
  have ahb (x : M) (hx : x ∈ T') :
      c - a7u p x ≤ infDist x (frontier C) := by
    rw [g.p6s hc bSD cW hcompl (hmem x hx)]
    apply kI2 hcompl
    intro ray acX aUc
    have := glL acX aUc x
    linarith
  have jG (x : M) (hx : x ∈ T') : r ≤ infDist x (frontier C) := by
    have h := ahb x hx
    have hf := jR9 x hx
    dsimp [c] at h
    linarith
  obtain ⟨R, hR⟩ := hT'.bddAbove_image (continuous_infDist_pt (frontier C)).continuousOn
  have yH4 (x : M) (v w : TangentSpace (𝓡 n) x) :
      -(0 : ℝ) ≤ D.oH x v w := by
    rw [neg_zero]
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    apply div_nonneg (hsec x v w)
    change 0 ≤ inner ℝ v v * inner ℝ w w - (inner ℝ v w) ^ 2
    simpa only [pow_two] using sub_nonneg.mpr (real_inner_mul_inner_self_le v w)
  obtain ⟨rho, jD, zL, oR, agQ⟩ :=
    g.n9N D hc (K := 0) le_rfl yH4
      (frontier C) isClosed_frontier cW hT' hr hε (half_pos hη)
      jG (fun x hx => hR (mem_image_of_mem _ hx))
  let u : M → ℝ := fun x => c + (-rho x)
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u := contMDiff_const.add jD.neg
  have p6u (x : M) (hx : x ∈ T') : u x ≤ a7u p x + ε := by
    have he := (abs_le.mp (zL x hx)).1
    have hd := ahb x hx
    dsimp [u]
    linarith
  refine ⟨u, hu, ?_, fun x hx => p6u x (mem_insert_of_mem p hx), ?_, ?_, ?_⟩
  · simpa only [kI6, zero_add] using p6u p (mem_insert p T)
  · intro x hx hpos
    have hd : infDist x (frontier C) = c - a7u p x := by
      rw [g.p6s hc bSD cW hcompl
        (hmem x (mem_insert_of_mem p hx))]
      exact yHZ aDQ hcompl
        ((ceu hcpos.le).mpr (hmem x (mem_insert_of_mem p hx))) hpos
    have he := zL x (mem_insert_of_mem p hx)
    rw [hd] at he
    have heq : u x - a7u p x = -(rho x - (c - a7u p x)) := by
      dsimp [u]; ring
    rwa [heq, abs_neg]
  · intro x hx
    have he : D.gradient u x = -(D.gradient rho x) := by
      have hd : mvfderiv (𝓡 n) (fun y => -rho y) x = -mvfderiv (𝓡 n) rho x := mvfderiv_neg
      rw [show u = (fun y => c + (-rho y)) from rfl,
        D.d2Q ((jD x).neg.mdifferentiableAt (by simp)) c]
      simp only [aO.gradient, hd, map_neg]
    rw [he]
    have hn : g.cV x (-(D.gradient rho x)) = g.cV x (D.gradient rho x) := by
      simp only [RiemannianMetric.cV, map_neg, neg_apply, neg_neg]
    rw [hn]
    exact (oR x (mem_insert_of_mem p hx)).trans (by linarith)
  · intro x hx v
    have he : D.k8 u x v v = -D.k8 rho x v v := by
      rw [show u = (fun y => c + (-rho y)) from rfl,
        D.e82 (jD x).neg c]
      simpa only [neg_one_mul] using D.ceg (-1) rho x v v
    have hconstant : 4 / (3 * r) + 0 * R / 4 + η / 2 = η := by
      dsimp [r]
      field_simp
      <;> ring
    have hb := agQ x (mem_insert_of_mem p hx) v
    rw [hconstant] at hb
    rw [he, neg_mul]
    exact neg_le_neg hb
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
namespace adL
theorem yII
    {a b : ℝ} {S : auw 3 a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (Φ : e8 → G.f9.carrier)
    (hΦ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    {K : Set n6} (hK : Qm K) :
    ∀ᶠ i in atTop, ∀ q : aZ,
      ∃ U : Set n6, IsOpen U ∧ K ⊆ U ∧
        Qi 𝓘(ℝ, n6) (𝓡 3) ∞
          (fun y => ((G.embedding i).toFun
            (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))).2) U ∧
        ∀ y ∈ U, (mfderiv 𝓘(ℝ, n6) (𝓡 3)
          (fun z => ((G.embedding i).toFun
            (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm z.1, z.2))).2) y).IsInvertible := by
  have hcompact : Qm (univ ×ˢ (Prod.snd '' K) : Set e8) :=
    isCompact_univ.prod (hK.image continuous_snd)
  obtain ⟨j, hj⟩ := G.aoZ (hcompact.image hΦ.contMDiff.continuous)
  filter_upwards [eventually_ge_atTop j] with i hji q
  let c : n6 → e8 :=
    fun y => ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)
  let f : n6 → G.f9.carrier := Φ ∘ c
  let e : G.f9.carrier → (S.carrier (G.subsequence i)).carrier :=
    fun x => ((G.embedding i).toFun (0, x)).2
  let U := f ⁻¹' G.exhaustion j
  have hf : Qp 𝓘(ℝ, n6) (𝓡 3) ∞ f :=
    hΦ.contMDiff.comp (byl q)
  have hU : IsOpen U := (G.ae9 j).preimage hf.continuous
  have hKU : K ⊆ U := by
    intro y hy
    exact hj (mem_image_of_mem Φ ⟨mem_univ _, mem_image_of_mem Prod.snd hy⟩)
  have hmem (y : n6) (hy : y ∈ U) : f y ∈ G.exhaustion i :=
    G.auQ hji hy
  have he (y : n6) (hy : y ∈ U) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ e (f y) :=
    (G.embedding i).aVQ (G.ae9 i) hzero (hmem y hy)
  refine ⟨U, hU, hKU, ?_, ?_⟩
  · intro y hy
    exact ((he y hy).comp y (hf y)).contMDiffWithinAt
  · intro y hy
    have hi : (mfderiv (𝓡 3) (𝓡 3) e (f y)).IsInvertible := by
      have hb := (G.embedding i).dcy
        (G.ae9 i) hzero (hmem y hy)
      let L : Qa ℝ (Fin 3) ≃L[ℝ] Qa ℝ (Fin 3) :=
        ContinuousLinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3) e (f y))
          (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
      exact ⟨L, rfl⟩
    have hΦi : (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (c y)).IsInvertible :=
      ⟨(hΦ (c y)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
    change (mfderiv 𝓘(ℝ, n6) (𝓡 3) (e ∘ f) y).IsInvertible
    rw [mfderiv_comp y ((he y hy).mdifferentiableAt (by simp))
      ((hf y).mdifferentiableAt (by simp))]
    apply hi.comp
    change (mfderiv 𝓘(ℝ, n6) (𝓡 3) (Φ ∘ c) y).IsInvertible
    rw [mfderiv_comp y (hΦ.mdifferentiable (by simp) (c y))
      ((byl q y).mdifferentiableAt (by simp))]
    exact hΦi.comp (pgd q y)
end adL
namespace al3
theorem mej
    {C : ℕ → d5.{0} 3} {g : ∀ k, ℝ → (C k).metric}
    {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T)
    (Φ : e8 → G.f9.carrier)
    (hΦ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    (a b : ℝ) :
    ∀ᶠ i in atTop,
      IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (G.embedding i ∘ Φ) (univ ×ˢ Ioo a b) := by
  obtain ⟨j, hj⟩ := G.aoZ
    ((isCompact_univ.prod (isCompact_Icc : Qm (Icc a b))).image
      hΦ.contMDiff.continuous)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j] with i hji
  intro z
  have hz : Φ z ∈ G.exhaustion i := hmono hji
    (hj (mem_image_of_mem Φ ⟨mem_univ _, z.property.2.1.le, z.property.2.2.le⟩))
  exact (hΦ z).comp (𝓡 3) (C (G.subsequence i)).carrier
    (G.aRj i ⟨Φ z, hz⟩)
theorem p6J
    {C : ℕ → d5.{0} 3} {g : ∀ k, ℝ → (C k).metric}
    {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T)
    (Φ : e8 → G.f9.carrier)
    (hΦ : Qv Φ)
    (aiS : ∀ z w, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2))
    (a b : ℝ) :
    ∀ᶠ i in atTop, ∀ z ∈ univ ×ˢ Icc a b, ∀ w ∈ univ ×ˢ Icc a b,
      G.embedding i (Φ z) = G.embedding i (Φ w) ↔ w = z ∨ w = (-z.1, z.2) := by
  obtain ⟨j, hj⟩ := G.aoZ
    ((isCompact_univ.prod (isCompact_Icc : Qm (Icc a b))).image hΦ)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j] with i hji z hz w hw
  have hz' := hmono hji (hj (mem_image_of_mem Φ hz))
  have hw' := hmono hji (hj (mem_image_of_mem Φ hw))
  constructor
  · intro heq
    have heq' : (⟨Φ z, hz'⟩ : G.exhaustion i) = ⟨Φ w, hw'⟩ :=
      (G.bCJ i).injective heq
    exact (aiS z w).mp (congrArg Subtype.val heq')
  · intro h
    exact congrArg (G.embedding i) ((aiS z w).mpr h)
end al3
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open Poincare.Riemannian.ayY
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M30
theorem yNZ
    {n : ℕ} {M : Type u} [Qy M] [Qh M]
    [Qc (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hcomplete : mC g)
    (hsec : D.ahW)
    {gamma sigma : ℝ → M} {d L a b ell : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L) (dPs : L ≤ d / 2)
    (ha : d ≤ a) (j0U : a ≤ d + L)
    (hb : d ≤ b) (j0V : b ≤ d + L)
    (kN : ces gamma (Icc 0 a))
    (oO : ces sigma (Icc 0 b))
    (hbase : gamma 0 = sigma 0)
    (j6 : 2 * d ≤ dist (gamma a) (sigma b))
    (hell : 0 < ell) (edV : ell ≤ a) (dGa : ell ≤ b)
    (ahd : dist (gamma ell) (sigma ell) ≤ ell / 2) : False := by
  have dBJ : 0 < a := hd.trans_le ha
  have iDj : 0 < b := hd.trans_le hb
  have yN0 : ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
      g.edist (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
    intro s hs t ht
    rw [← kN hs ht, hdist, ENNReal.ofReal_toReal (g.edist_ne_top _ _)]
  have yN1 : ∀ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) b,
      g.edist (sigma s) (sigma t) = ENNReal.ofReal |s - t| := by
    intro s hs t ht
    rw [← oO hs ht, hdist, ENNReal.ofReal_toReal (g.edist_ne_top _ _)]
  have acM := g.evA D hcomplete hsec
    dBJ iDj rfl hbase.symm yN0 yN1
    ell ⟨hell.le, edV⟩ ell ⟨hell.le, dGa⟩
  rw [← hdist, ← hdist] at acM
  let c := dist (gamma a) (sigma b)
  let e := dist (gamma ell) (sigma ell)
  change ell ^ 2 + ell ^ 2 - 2 * ell * ell *
    ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) ≤ e ^ 2 at acM
  have hden : 0 < 2 * a * b := by positivity
  have yN2 : e ^ 2 ≤ ell ^ 2 / 4 := by
    have hsq := mul_self_le_mul_self (show 0 ≤ e from dist_nonneg) ahd
    nlinarith
  have afoV : (ell ^ 2 + ell ^ 2) * (2 * a * b) -
      2 * ell * ell * (a ^ 2 + b ^ 2 - c ^ 2) ≤ e ^ 2 * (2 * a * b) := by
    calc
      _ = (ell ^ 2 + ell ^ 2 - 2 * ell * ell *
          ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))) * (2 * a * b) := by
        field_simp [dBJ.ne', iDj.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right acM hden.le
  have abK : ell ^ 2 * c ^ 2 ≤
      ell ^ 2 * ((a - b) ^ 2 + a * b / 4) := by
    have j4 := mul_le_mul_of_nonneg_right yN2 hden.le
    nlinarith
  have hc : c ^ 2 ≤ (a - b) ^ 2 + a * b / 4 :=
    le_of_mul_le_mul_left abK (sq_pos_of_pos hell)
  have yN3 : |a - b| ≤ d / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have afoW : (a - b) ^ 2 ≤ d ^ 2 / 4 := by
    have hsq := mul_self_le_mul_self (abs_nonneg (a - b)) yN3
    nlinarith [sq_abs (a - b)]
  have afoX : a * b ≤ 9 * d ^ 2 / 4 := by
    have j4 : d + L ≤ 3 * d / 2 := by linarith
    have hsq := mul_self_le_mul_self (add_nonneg hd.le hL) j4
    calc
      a * b ≤ (d + L) * (d + L) :=
        mul_le_mul j0U j0V iDj.le (add_nonneg hd.le hL)
      _ ≤ 9 * d ^ 2 / 4 := by nlinarith
  have jSR : 4 * d ^ 2 ≤ c ^ 2 := by
    have hsq := mul_self_le_mul_self (show 0 ≤ 2 * d by positivity) j6
    nlinarith
  nlinarith [sq_pos_of_pos hd]
end PoincareMT.M30
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.oz
open bY.Splitting Poincare.Geometry.bY.ad8
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem waS
    (K : oz 3 M) (x : M) (v w : TangentSpace (𝓡 3) x)
    (hv : (K.flow.metric 0).inner x v v = 1)
    (hw : (K.flow.metric 0).inner x w w = 1)
    (hvw : (K.flow.metric 0).inner x v w = 0)
    (hzero : (K.flow.connection 0).jW x v w v w = 0) :
    ∃ C : eSl (K.flow.connection 0),
      letI := azN (K.flow.connection 0) C.covering
      letI := aEW (K.flow.connection 0) C.covering
      ∃ V : (p : auR (K.flow.connection 0)) → TangentSpace (𝓡 3) p,
        ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) ∧
        ∀ t ≤ 0, ∀ p,
          ((bDb K.flow C.covering).metric t).inner p (V p) (V p) = 1 ∧
          (∀ z, ((bDb K.flow C.covering).connection t).e4 p (V p) z = 0) ∧
          ∀ z, ((bDb K.flow C.covering).connection t).connection V p z = 0 := by
  obtain ⟨C⟩ := K.waT le_rfl x v w hv hw hvw hzero
  refine ⟨C, ?_⟩
  let := azN (K.flow.connection 0) C.covering
  let := aEW (K.flow.connection 0) C.covering
  let proj := am7 (K.flow.connection 0)
  let F := bDb K.flow C.covering
  let V : (p : auR (K.flow.connection 0)) → TangentSpace (𝓡 3) p :=
    fun p => (mfderiv (𝓡 3) (𝓡 3) proj p).inverse p.1.snd
  have r8 := bAQ (K.flow.connection 0) C.covering
  have hinv (p : auR (K.flow.connection 0)) :
      (mfderiv (𝓡 3) (𝓡 3) proj p).IsInvertible :=
    ⟨r8.mfderivToContinuousLinearEquiv (by simp) p, rfl⟩
  have pcl (p : auR (K.flow.connection 0)) :
      mfderiv (𝓡 3) (𝓡 3) proj p (V p) = p.1.snd :=
    (hinv p).self_apply_inverse _
  have hdim (t : ℝ) (ht : t ≤ 0) (q : M) :
      at3 (K.flow.connection t) q = 1 :=
    K.gC1 le_rfl x v w hv hw hvw hzero t ht q
  have hV : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) := by
    intro p
    let G := asr K.flow
      (show Icc (-1 : ℝ) 0 ⊆ Iic 0 from fun _ hs => hs.2)
      ordConnected_Icc ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
    have hsec : ∀ s ∈ Icc (-1 : ℝ) 0, (G.connection s).ahW := by
      intro s hs q a c
      exact (K.flow.connection s).aLF
        q (K.au2 s hs.2 q) a c
    obtain ⟨U, W, hU, hp, hW, hWp, hn⟩ :=
      lDK aXQ
        (by norm_num : (-1 : ℝ) < 0) G hsec (hdim 0 le_rfl) p
    have heq : V =ᶠ[𝓝 p] VectorField.mpullback (𝓡 3) (𝓡 3) proj W := by
      filter_upwards [jKI (K.flow.connection 0) hU W hW
        (fun q _ => hdim 0 le_rfl q) (fun q hq => (hn q hq).1)
        (fun q hq => (hn q hq).2.1) p hp hWp] with q hq
      exact congrArg (mfderiv (𝓡 3) (𝓡 3) proj q).inverse hq
    have waU : ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% W) (proj p) :=
      hW.contMDiffAt (hU.mem_nhds hp)
    have hs := waU.mpullback_vectorField_preimage
      (f := proj) (r8.contMDiff p) (hinv p) (by simp)
    apply hs.congr_of_eventuallyEq
    filter_upwards [heq] with q hq
    exact congrArg (fun z : TangentSpace (𝓡 3) q =>
      (z : TangentBundle (𝓡 3) (auR (K.flow.connection 0)))) hq
  have aag (t : ℝ) (ht : t ≤ 0) (p : auR (K.flow.connection 0))
      (z : TangentSpace (𝓡 3) p) : (F.connection t).e4 p (V p) z = 0 := by
    rw [lDL, pcl]
    apply (a9b _ _ _).mp _ _
    rw [K.lDM le_rfl x v w hv hw hvw hzero t ht]
    exact (a9b _ _ _).mpr p.2.2
  have hunit (t : ℝ) (ht : t ≤ 0) (p : auR (K.flow.connection 0)) :
      (F.metric t).inner p (V p) (V p) = 1 := by
    rw [pcm, pcl]
    change (K.flow.metric t).inner p.1.proj p.1.snd p.1.snd = 1
    rw [K.lDN le_rfl x v w hv hw hvw hzero t ht
      p.1.proj p.1.snd p.1.snd ((a9b _ _ _).mpr p.2.2)]
    exact p.2.1
  refine ⟨V, hV, fun t ht p => ⟨hunit t ht p, aag t ht p, ?_⟩⟩
  intro z
  let G := asr F
    (show Icc (t - 1) t ⊆ Iic 0 from fun _ hs => hs.2.trans ht)
    ordConnected_Icc ⟨t - 1, ⟨le_rfl, by linarith⟩, t,
      ⟨by linarith, le_rfl⟩, by linarith⟩
  have hsec : ∀ s ∈ Icc (t - 1) t, (G.connection s).ahW := by
    intro s hs q a c
    exact (F.connection s).aLF q
      ((lDO K.flow C.covering s q).mpr
        (K.au2 s (hs.2.trans ht) _)) a c
  exact inz aXQ
    (by linarith : t - 1 < t) G hsec V (hV p)
    (Eventually.of_forall (aag t ht)) (Eventually.of_forall (hunit t ht))
    ((waV K.flow C.covering t p).trans (hdim t ht _)) z
end PoincareMT.oz
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.gC4
variable {N U M : Type*}
  [Qb N] [Qd N] [Qg N] [T3Space N]
  [Qc (Qa ℝ (Fin 2)) N] [Qe (𝓡 2) ∞ N]
  [SecondCountableTopology N] [CompactSpace N] [Nonempty N]
  [Qb U] [Qd U] [Qg U] [T3Space U]
  [Qc (Qa ℝ (Fin 3)) U] [Qe (𝓡 3) ∞ U]
  [Qb M] [Qd M] [Qg M] [T2Space M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [SecondCountableTopology M] [Qh M]
theorem wa3
    (K : oz 3 M) (F : bY 3 U (Iic 0))
    (H : bY 2 N (Iic 0))
    (aeV : ∀ t ≤ 0, aC7 (H.metric t) (H.connection t))
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ U)
    (he : ∀ t ≤ 0, ∀ (z : N × ℝ) (v w : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (F.metric t).inner (e z) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          (H.metric t).inner z.1 v.1 w.1 + v.2 * w.2)
    {p : U → M} (hp : Qp (𝓡 3) (𝓡 3) ∞ p)
    (hsurj : Function.Surjective p)
    (hinner : ∀ t ≤ 0, ∀ (x : U) (v w : Qf (𝓡 3) x),
      (F.metric t).inner x v w = (K.flow.metric t).inner (p x)
        (mfderiv (𝓡 3) (𝓡 3) p x v) (mfderiv (𝓡 3) (𝓡 3) p x w))
    (d : Equiv.Perm (N × ℝ)) (l : ℝ)
    (hd : ∀ z, (d z).2 = z.2 + l) (av3 : ∀ z, p (e (d z)) = p (e z)) :
    l = 0 := by
  by_contra hl
  let x : N := Classical.choice inferInstance
  let a : ℝ := (H.connection 0).aF x
  have ha : 0 < a := by
    obtain ⟨c, hc, heq⟩ := (bXu _).mp
      (aeV 0 le_rfl)
    change 0 < (H.connection 0).aF x
    rwa [heq x]
  let V : ℝ≥0∞ := (H.metric 0).e6 univ
  have hV : V ≠ ⊤ :=
    (H.metric 0).cy3 isCompact_univ |>.ne
  let C : ℝ := V.toReal * |l|
  refine K.wbC ?_ a C ha.le
    (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg l)) ?_
  · intro t ht y
    obtain ⟨u, rfl⟩ := hsurj y
    obtain ⟨z, rfl⟩ := e.surjective u
    change (K.flow.connection t).aF (p (e z)) ≤ (-t)⁻¹
    have hlocal := (F.connection t).av9
      (K.flow.connection t) isOpen_univ hp.contMDiffOn
      (fun u _ => hinner t ht.le u) (mem_univ (e z))
    rw [← hlocal, RiemannianMetric.d34
      (H.metric t) (F.metric t) (H.connection t) (F.connection t) e (he t ht.le)]
    exact H.wbB aeV t ht z.1
  · intro t ht
    have hv := wby
      (H.metric t) (F.metric t) (K.flow.metric t) e (he t ht)
      hp hsurj (hinner t ht) d l hl hd av3
    rw [H.wbA aeV x t ht,
      Measure.smul_apply, smul_eq_mul] at hv
    have hs : 0 ≤ 1 - a * t := by nlinarith
    calc
      m7 (K.flow.metric t) univ
          ≤ ENNReal.ofReal (1 - a * t) * V * ENNReal.ofReal |l| := hv
      _ = ENNReal.ofReal (C * (1 - a * t)) := by
        rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul hs,
          ← ENNReal.ofReal_mul (mul_nonneg hs ENNReal.toReal_nonneg)]
        congr 1
        dsimp only [C]
        ring
end PoincareMT.gC4
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.oz
open Poincare.Topology
theorem pck
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qd M] [Qg M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qh M]
    (K : oz 3 M) :
    ∃ (N : Type u) (_ : Qb N) (_ : T3Space N)
      (_ : Qh N) (_ : Qd N) (_ : Qg N)
      (_ : Qc (Qa ℝ (Fin 3)) N)
      (_ : Qe (𝓡 3) ∞ N) (_ : SecondCountableTopology N)
      (_ : SimplyConnectedSpace N) (L : oz 3 N) (p : N → M),
      L.kappa = K.kappa ∧ Function.Surjective p ∧ IsCoveringMap p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p ∧
      ∀ t : ℝ, ∀ (x : N) (v w : Qf (𝓡 3) x),
        (L.flow.metric t).inner x v w = (K.flow.metric t).inner (p x)
          (mfderiv (𝓡 3) (𝓡 3) p x v) (mfderiv (𝓡 3) (𝓡 3) p x w) := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : byC M :=
    jKG 3 M
  let x₀ : M := Classical.choice inferInstance
  let N := a5M x₀
  let := a5M.chartedSpace x₀
  let := a5M.isManifold x₀
  let := a5M.t3Space x₀
  let : Qd N := borel N
  let : Qg N := ⟨rfl⟩
  let p : N → M := a5M.proj
  have hp := a5M.isLocalDiffeomorph x₀
  let : SecondCountableTopology N :=
    ((K.flow.metric 0).atF p hp).secondCountableTopology
  obtain ⟨L, hκ, d7⟩ := K.waM p hp
    (a5M.isCoveringMap x₀) (a5M.surjective_proj x₀)
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    L, p, hκ, a5M.surjective_proj x₀, a5M.isCoveringMap x₀,
    hp, d7⟩
end PoincareMT.oz
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.pcf
theorem waq
    {X : Type*} [Qb X] [Qn X]
    (G : Set X) (hG : G.Nonempty) (O : X → X → Prop)
    (hrow : ∀ x, IsOpen {y | O x y}) (aPw : ∀ y, IsOpen {x | O x y})
    (hrefl : ∀ x, O x x)
    (a85 : ∀ x ∈ G, ∀ y, O x y → y ∈ G) : G = univ := by
  have hopen : IsOpen G := isOpen_iff_mem_nhds.mpr fun x hx =>
    Filter.mem_of_superset ((hrow x).mem_nhds (hrefl x)) (fun y hy => a85 x hx y hy)
  have hclosed : IsClosed G := isClosed_of_closure_subset fun y hy => by
    obtain ⟨x, hxy, hx⟩ := mem_closure_iff.mp hy {x | O x y} (aPw y) (hrefl y)
    exact a85 x hx y hxy
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ hG
end PoincareMT.pcf
namespace PoincareMT.RiemannianMetric.aHG
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem wap (S : aHG g) {D : ℝ} (hD : 0 ≤ D) :
    IsPreconnected {x : M | D < (g.edist S.center x).toReal} := by
  let : Qn aZ := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (by simp [← Module.finrank_eq_rank])
      (0 : Qa ℝ (Fin 3)) 1)
  let : Qn (Ioi D) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  let j : Ioi D → Ioi (0 : ℝ) := fun r => ⟨r.val, hD.trans_lt r.property⟩
  let f : aZ × Ioi D → M := fun z =>
    (S.radial.toHomeomorph (z.1, j z.2)).val
  have hf : Qv f := continuous_subtype_val.comp
    (S.radial.toHomeomorph.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  have heq : range f = {x : M | D < (g.edist S.center x).toReal} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change D < (g.edist S.center (S.radial.toHomeomorph (z.1, j z.2)).val).toReal
      rw [S.radial.djX]
      exact z.2.property
    · intro hx
      change D < (g.edist S.center x).toReal at hx
      have hne : x ≠ S.center := by
        rintro rfl
        simp only [RiemannianMetric.edist,
          Manifold.riemannianEDist_self, ENNReal.toReal_zero] at hx
        exact (not_lt_of_ge hD) hx
      let z := S.radial.toHomeomorph.symm ⟨x, hne⟩
      have hz : D < z.2.val := by
        rw [← S.radial.djX z]
        simpa only [z, S.radial.toHomeomorph.apply_symm_apply] using hx
      refine ⟨(z.1, ⟨z.2.val, hz⟩), ?_⟩
      change (S.radial.toHomeomorph z).val = x
      exact congrArg Subtype.val (S.radial.toHomeomorph.apply_symm_apply ⟨x, hne⟩)
  rw [← heq]
  exact isPreconnected_range hf
end PoincareMT.RiemannianMetric.aHG
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Poincare.Topology.Orientation.ProjectivePlane
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
theorem RiemannianMetric.aHG.eSk
    {g : RiemannianMetric 3 M} (P : RiemannianMetric.aHG g)
    (K : oz 3 M) :
    aRm K := by
  rintro ⟨f, hf⟩
  let F : aSh × cJe → E3 :=
    P.euclidean.symm ∘ f
  have hF : Topology.IsOpenEmbedding F :=
    P.euclidean.symm.toHomeomorph.isOpenEmbedding.comp hf
  let : T2Space (aSh × cJe) := hF.isEmbedding.t2Space
  let : LocallyCompactSpace (aSh × cJe) :=
    hF.locallyCompactSpace
  exact lDF
    (bTC.pullback ⟨F, hF.continuous⟩ hF)
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem bdZ.waf
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (T : bdZ G)
    (dTh : ∀ k, Nonempty
      (RiemannianMetric.aHG ((S.term k).flow.flow.metric 0))) :
    aRm G.limit.flow := by
  apply T.eSk
  intro k
  obtain ⟨P⟩ := dTh k
  exact P.eSk (S.term k).flow
theorem bdZ.v95
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (T : bdZ G)
    (dTh : ∀ k, Nonempty
      (RiemannianMetric.aHG ((S.term k).flow.flow.metric 0))) :
    ¬ Nonempty (bvY G.limit.flow) :=
  (T.waf dTh).imB
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bfV
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
theorem gCD (C : bfV K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (aHu : epsilon < 1 / 2)
    (x : M) : ∃ N : amh K t epsilon, N.center = x := by
  obtain ⟨hR, a, ha⟩ := C.eR8 ht x
  let R := (K.flow.connection t).aF x
  let ℓ := eR7 R (C.identification.symm x).2 hR
  let b := a.prodCongr ℓ
  let Φ := jKx a C.identification R hR x
  have hcenter : Φ (a.symm (C.identification.symm x).1, 0) = x := by
    change C.identification
      (a (a.symm (C.identification.symm x).1), (C.identification.symm x).2 + 0 / Real.sqrt R) = x
    rw [a.apply_symm_apply, zero_div, add_zero, Prod.mk.eta, C.identification.apply_symm_apply]
  have hscalar : R = (C.sphere.connection t).aF (C.identification.symm x).1 := by
    simpa only [C.identification.apply_symm_apply] using
      (C.sphere.metric t).d34 (K.flow.metric t)
        (C.sphere.connection t) (K.flow.connection t) C.identification
        (C.bTz t ht) (C.identification.symm x)
  have oq : ∀ u ∈ Ioc (-1 : ℝ) 0,
      (fun z v w => R * oP (K.flow.metric (t + u / R)) Φ z v w) =
        ada u := by
    intro u hu
    funext z v w
    have hdb (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) b z v =
          (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Prod.map a ℓ) z v = _
      rw [mfderiv_prodMap (a.mdifferentiable (by simp) _)
        (ℓ.mdifferentiable (by simp) _)]
      change (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℓ z.2 v.2) = _
      rw [jJU]
    have hdΦ (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.identification (b z)
            (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (C.identification ∘ b) z v = _
      rw [mfderiv_comp z (C.identification.mdifferentiable (by simp) _)
        (b.mdifferentiable (by simp) _)]
      exact congrArg (fun q =>
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.identification (b z) q) (hdb v)
    change R * (K.flow.metric (t + u / R)).inner (Φ z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z w) = _
    rw [hdΦ, hdΦ]
    change R * (K.flow.metric (t + u / R)).inner (C.identification (b z)) _ _ = _
    rw [C.bTz _ (add_nonpos ht (div_nonpos_of_nonpos_of_nonneg hu.2 hR.le))]
    change R * ((C.sphere.metric (t + u / R)).inner (a z.1)
      (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1) (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1) +
        (v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = _
    have he := bY.Splitting.lDz C.jKF
      C.sphere.round ht (C.identification.symm x).1 hu.2 (a z.1)
      (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1) (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1)
    dsimp only [jKF] at he
    rw [← hscalar] at he
    rw [he, mul_add]
    have w8 : R * ((v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = v.2 * w.2 := by
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hR.le]
      exact mul_div_cancel₀ _ hR.ne'
    rw [w8, ← mul_assoc, mul_comm R (1 - u), mul_assoc, ha]
    change (1 - u) * (2 * _) + v.2 * w.2 = 2 * (1 - u) * _ + v.2 * w.2
    rw [← mul_assoc, mul_comm (1 - u) 2]
    rfl
  obtain ⟨N, hN, _⟩ := o92 K ht hε aHu
    x hR Φ (a.symm (C.identification.symm x).1) hcenter oq
  exact ⟨N, hN⟩
end PoincareMT.bfV
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
theorem lCx (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (p : aZ × ℝ) :
    (K.flow.connection t).aF (C.cover p) =
      (C.sphere.connection t).aF p.1 := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let e := RiemannianMetric.bN9 (n := 2) (M := aZ)
  let H := RiemannianMetric.c69 (C.sphere.metric t)
  let F : aZ × ℝ → M := C.cover ∘ e.symm
  have hF : Qp (𝓡 3) (𝓡 3) ∞ F :=
    C.aY4.contMDiff.comp e.symm.contMDiff
  have hFe : F ∘ e = C.cover := by ext x; simp [F]
  have hfx (x : aZ × ℝ) : F (e x) = C.cover x := congrFun hFe x
  have hd (x : aZ × ℝ)
      (a : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) x) :
      mfderiv (𝓡 3) (𝓡 3) F (e x)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x a) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.cover x a := by
    rw [← mfderiv_comp_apply x (hF.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _), hFe]
  have hm (y : aZ × ℝ) (a b : Qf (𝓡 3) y) :
      H.inner y a b = (K.flow.metric t).inner (F y)
        (mfderiv (𝓡 3) (𝓡 3) F y a) (mfderiv (𝓡 3) (𝓡 3) F y b) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨a, rfl⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective a
    obtain ⟨b, rfl⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective b
    change H.inner (e x)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x a)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x b) =
      (K.flow.metric t).inner (F (e x))
        (mfderiv (𝓡 3) (𝓡 3) F (e x)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x a))
        (mfderiv (𝓡 3) (𝓡 3) F (e x)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x b))
    rw [RiemannianMetric.eHa, hd, hd]
    erw [hfx]
    exact (C.bTz t ht x a b).symm
  have hs := H.abj.av9
    (K.flow.connection t) isOpen_univ hF.contMDiffOn
    (fun y _ => hm y) (mem_univ (e p))
  rw [hfx] at hs
  exact hs.symm.trans ((C.sphere.metric t).d34 H
    (C.sphere.connection t) H.abj e
    (RiemannianMetric.eHa (C.sphere.metric t)) p)
theorem eR8 (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (p : aZ × ℝ) :
    0 < (K.flow.connection t).aF (C.cover p) ∧
      ∃ a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ,
        ∀ (x : aZ) (v w : Qf (𝓡 2) x),
          (K.flow.connection t).aF (C.cover p) *
            (C.sphere.metric t).inner (a x)
              (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
                2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w := by
  obtain ⟨hpos, q, _, _, hlocal, d7, _⟩ :=
    gCG (C.sphere.metric t)
      (C.sphere.connection t) (C.sphere.round t ht) p.1
  let a := Poincare.Geometry.Manifold.g59 q hlocal
  rw [C.lCx ht p]
  exact ⟨hpos, a, d7⟩
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def o9J : Prop :=
  ∀ {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M],
    ∀ (K : oz 3 M) (reference : M) (tau : ℕ → ℝ),
      (∀ k, 0 < tau k) → Filter.Tendsto tau Filter.atTop Filter.atTop →
        lCa K reference tau
def o9K : Prop :=
  ∀ {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M],
    ∀ (K : oz 3 M) (S : afq K),
      ∃ L : awI S,
        fSi S L
structure aJL : Prop where
  acO :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g), D.adt
  azp :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J),
      Qi ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (J ×ˢ Set.univ)
  ay4 :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J → ∀ x : M,
      Qo (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
  bSP :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v₁ v₂ v₃ v₄ : Qf (𝓡 3) x),
      Qo (fun s ↦ (F.connection s).jW x v₁ v₂ v₃ v₄)
        ((F.connection t).agS (F.connection t).wX x
          ![v₁, v₂, v₃, v₄] + (F.connection t).aMV x v₁ v₂ v₃ v₄) J t
  e4_evolution :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v w : Qf (𝓡 3) x),
      Qo (fun s ↦ (F.connection s).e4 x v w)
        ((F.connection t).agS (F.connection t).v9 x ![v, w] +
          (F.connection t).bhf x v w) J t
  bmQ :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 3 M),
      ∀ t b : ℝ, t ≤ b → b ≤ 0 → ∀ x : M,
        (K.flow.connection t).iQ x ≤
          (K.flow.connection b).aF x
  normalization :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 3 M) (p : M) (b : ℝ), b ≤ 0 →
        Nonempty (aFS K p b)
  imr : o9J.{u}
  cSm :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 2)) M]
      [Qe (𝓡 2) ∞ M] [Qd M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 2 M),
      Nonempty (bC7 K)
  ims : o9K.{u}
  boU :
    ∃ d91 : ℝ, 0 < d91 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        [Qh M]
        (K : oz 3 M),
        ¬ aWx K → aBl K.flow d91
  cSn :
    ∀ N : fSj,
      Nonempty (fjH N)
  lCb :
    ∀ {M₃ : Type u} [Qb M₃]
      [Qc (Qa ℝ (Fin 3)) M₃]
      [Qe (𝓡 3) ∞ M₃] [Qd M₃] [Qg M₃]
      [T2Space M₃] [T3Space M₃] [SecondCountableTopology M₃]
      [Qh M₃]
      {S : akq 3 M₃}
      (G : apL S),
      ∀ input : eR1 G, jJH input
  fSk :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (H : avV g),
        H.epsilon ≤ l8 → H.jJI →
          Nonempty (fjI g H.epsilon H.aan)
structure lCc : Prop where
  v5N :
    ∃ a9d : ℝ, 0 < a9d ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ a9d →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qh M],
            ∀ K : oz 3 M,
              ¬ Qm (Set.univ : Set M) →
              aRm K →
              Nonempty (fjJ K epsilon C₀)
  v5O :
    ∃ btK : ℝ, 0 < btK ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ btK →
        ∃ C₁ : ℝ, 0 < C₁ ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qh M],
            ∀ K : oz 3 M,
              Qm (Set.univ : Set M) →
              Nonempty (lCd K epsilon C₁)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
open Poincare.Riemannian.ayY
namespace PoincareMT.d9
variable {M : Type*} [Qy M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qg M]
  {g : RiemannianMetric 3 M}
theorem wiZ
    (D : aO g)
    {ray : ℝ → M}
    (N₁ N₂ : d9 g) (T₁ T₂ : M → ℝ)
    (hT₁ : Qp (𝓡 3) 𝓘(ℝ, ℝ) ∞ T₁)
    (hT₂ : Qp (𝓡 3) 𝓘(ℝ, ℝ) ∞ T₂)
    (bIb : ∀ x ∉ N₁.carrier, D.gradient T₁ x = 0)
    (dOk : ∀ x ∉ N₂.carrier, D.gradient T₂ x = 0)
    (ach : Disjoint N₁.carrier N₂.carrier)
    (hI₁ : Integrable (fun x => mvfderiv (𝓡 3) (aiH ray) x
      (D.gradient T₁ x)) g.e6)
    (hI₂ : Integrable (fun x => mvfderiv (𝓡 3) (aiH ray) x
      (D.gradient T₂ x)) g.e6) :
    (∫ x, mvfderiv (𝓡 3) (aiH ray) x
      (D.gradient (fun y => T₁ y - T₂ y) x) ∂g.e6) =
      (∫ x in N₁.carrier, mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient T₁ x) ∂g.e6) -
      (∫ x in N₂.carrier, mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient T₂ x) ∂g.e6) := by
  let F₁ : M → ℝ := fun x => mvfderiv (𝓡 3) (aiH ray) x
    (D.gradient T₁ x)
  let F₂ : M → ℝ := fun x => mvfderiv (𝓡 3) (aiH ray) x
    (D.gradient T₂ x)
  have wi0 (x : M) : D.gradient (fun y => -T₂ y) x = -D.gradient T₂ x := by
    apply (g.akx x).injective
    ext v
    calc
      g.inner x (D.gradient (fun y => -T₂ y) x) v =
          mvfderiv (𝓡 3) (fun y => -T₂ y) x v := D.aha _ _ _
      _ = -mvfderiv (𝓡 3) T₂ x v := by
        rw [mvfderiv_fun_neg]
        rfl
      _ = -(g.inner x (D.gradient T₂ x) v) := by rw [D.aha]
      _ = g.inner x (-D.gradient T₂ x) v := by simp
  have gDv (x : M) :
      D.gradient (fun y => T₁ y - T₂ y) x = D.gradient T₁ x - D.gradient T₂ x := by
    have hsum := D.e8U
      ((hT₁ x).mdifferentiableAt (by simp))
      ((hT₂.neg x).mdifferentiableAt (by simp))
    rw [show (fun y => T₁ y - T₂ y) = (fun y => T₁ y + -T₂ y) by
      funext y; ring, hsum, wi0]
    simp only [sub_eq_add_neg]
  have aqc : ∀ x, F₁ x - F₂ x =
      mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient (fun y => T₁ y - T₂ y) x) := by
    intro x
    rw [gDv]
    simp only [F₁, F₂, map_sub]
  have hpoint : ∀ x, F₁ x - F₂ x =
      N₁.carrier.indicator F₁ x - N₂.carrier.indicator F₂ x := by
    intro x
    by_cases hx₁ : x ∈ N₁.carrier
    · have hx₂ : x ∉ N₂.carrier := fun hx => Set.disjoint_left.mp ach hx₁ hx
      have hz₂ : F₂ x = 0 := by simp [F₂, dOk x hx₂]
      rw [Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂]
      rw [hz₂]
    · by_cases hx₂ : x ∈ N₂.carrier
      · have hz₁ : F₁ x = 0 := by simp [F₁, bIb x hx₁]
        rw [Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂]
        rw [hz₁]
      · have hz₁ : F₁ x = 0 := by simp [F₁, bIb x hx₁]
        have hz₂ : F₂ x = 0 := by simp [F₂, dOk x hx₂]
        rw [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₂]
        rw [hz₁, hz₂]
  have hI₁' : Integrable (N₁.carrier.indicator F₁) g.e6 :=
    hI₁.indicator N₁.rO.measurableSet
  have hI₂' : Integrable (N₂.carrier.indicator F₂) g.e6 :=
    hI₂.indicator N₂.rO.measurableSet
  calc
    ∫ x, mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient (fun y => T₁ y - T₂ y) x) ∂g.e6 =
      ∫ x, F₁ x - F₂ x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact (aqc x).symm
    _ = ∫ x, N₁.carrier.indicator F₁ x -
        N₂.carrier.indicator F₂ x ∂g.e6 := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hpoint x
    _ = (∫ x, N₁.carrier.indicator F₁ x ∂g.e6) -
        (∫ x, N₂.carrier.indicator F₂ x ∂g.e6) :=
      integral_sub hI₁' hI₂'
    _ = (∫ x in N₁.carrier, F₁ x ∂g.e6) -
        (∫ x in N₂.carrier, F₂ x ∂g.e6) := by
      rw [integral_indicator N₁.rO.measurableSet,
        integral_indicator N₂.rO.measurableSet]
end PoincareMT.d9
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qd M] [Qg M]
  {g : RiemannianMetric 3 M} (N : d9 g)
omit [T3Space M] [Qd M] [Qg M] in
theorem jB0 {z : e8}
    (hz : z ∈ N.acG) (v : aiK z) :
    mvfderiv (𝓡 3) (fun y => (N.dD y).2) (N.cO z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) = v.2 := by
  have hm := (N.acz.contMDiffAt
    (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp)
  have hx := N.acj hz
  have hi := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hs := ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp)).comp
    (N.cO z) hi
  have heq : (fun w : e8 =>
      (N.dD (N.cO w)).2) =ᶠ[𝓝 z] Prod.snd := by
    filter_upwards [N.aJf.mem_nhds hz] with w hw
    rw [N.aib hw]
  have hcomp := mfderiv_comp z hs hm
  dsimp only [Function.comp_def] at hcomp
  rw [heq.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, ℝ)), mfderiv_snd] at hcomp
  exact (congrArg (fun L => L v) hcomp).symm
theorem wiR (D : aO g)
    {f : M → ℝ} {x : M} (hx : x ∈ N.carrier)
    {a : Qf (𝓡 3) x} {α σ : ℝ}
    (lZ : g.cV x (σ • D.gradient f x - a) ≤ α) :
    |σ * mvfderiv (𝓡 3) f x
        (D.gradient (fun y => (N.dD y).2) x) -
      mvfderiv (𝓡 3) (fun y => (N.dD y).2) x a| ≤
        α / (N.scale * Real.sqrt (1 - N.epsilon)) := by
  have hpos : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  have h := (N.es4 hx (σ • D.gradient f x - a)).trans lZ
  have hswap : mvfderiv (𝓡 3) (fun y => (N.dD y).2) x
      (D.gradient f x) = mvfderiv (𝓡 3) f x
        (D.gradient (fun y => (N.dD y).2) x) := by
    rw [← D.aha, g.symm, D.aha]
  rw [map_sub, map_smul, smul_eq_mul, hswap] at h
  exact (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using h)
theorem wiS (D : aO g)
    {f : M → ℝ} {x : M} (hx : x ∈ N.carrier)
    {a : Qf (𝓡 3) x} {α c σ : ℝ}
    (lZ : g.cV x (σ • D.gradient f x - a) ≤ α)
    (ha : mvfderiv (𝓡 3) (fun y => (N.dD y).2) x a = c)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : 0 ≤ deriv φ (N.dD x).2) :
    (c - α / (N.scale * Real.sqrt (1 - N.epsilon))) *
        deriv φ (N.dD x).2 ≤
      σ * mvfderiv (𝓡 3) f x (D.gradient (N.boK φ) x) := by
  have h := (abs_le.mp (N.wiR D hx lZ)).1
  rw [ha] at h
  rw [N.fgU D hφ hx, map_smul, smul_eq_mul]
  have nW : c - α / (N.scale * Real.sqrt (1 - N.epsilon)) ≤
      σ * mvfderiv (𝓡 3) f x
        (D.gradient (fun y => (N.dD y).2) x) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right nW hφ']
theorem pfU
    (D : aO g) {f : M → ℝ} {α c σ L : ℝ} (hL : 0 < L)
    (lZ : ∀ᵐ x ∂(g.e6.restrict N.carrier),
      (N.dD x).2 ∈ Ioo (-L) L →
      ∃ a : Qf (𝓡 3) x,
        g.cV x (σ • D.gradient f x - a) ≤ α ∧
        mvfderiv (𝓡 3) (fun y => (N.dD y).2) x a = c) :
    ∀ᵐ x ∂(g.e6.restrict N.carrier),
      (c - α / (N.scale * Real.sqrt (1 - N.epsilon))) *
          deriv (bd1 L) (N.dD x).2 ≤
        σ * mvfderiv (𝓡 3) f x
          (D.gradient (N.boK (bd1 L)) x) := by
  filter_upwards [lZ, ae_restrict_mem N.rO.measurableSet] with x hx hxc
  by_cases hs : (N.dD x).2 ∈ Ioo (-L) L
  · obtain ⟨a, ha, hc⟩ := hx hs
    exact N.wiS D hxc ha hc
      (c19 L) (ioq hL _)
  · rw [N.fgU D (c19 L) hxc,
      pfV hL hs]
    simp
theorem wiT
    (D : aO g) {f : M → ℝ} {α c σ L : ℝ}
    (hL : 0 < L) (hLe : L ≤ N.epsilon⁻¹)
    (hκ : 0 ≤ c - α / (N.scale * Real.sqrt (1 - N.epsilon)))
    (lZ : ∀ᵐ x ∂(g.e6.restrict N.carrier),
      (N.dD x).2 ∈ Ioo (-L) L →
      ∃ a : Qf (𝓡 3) x,
        g.cV x (σ • D.gradient f x - a) ≤ α ∧
        mvfderiv (𝓡 3) (fun y => (N.dD y).2) x a = c) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
        (cbJ *
          ENNReal.ofReal (c - α / (N.scale * Real.sqrt (1 - N.epsilon)))) ≤
      ∫⁻ x in N.carrier, ENNReal.ofReal
        (σ * mvfderiv (𝓡 3) f x
          (D.gradient (N.boK (bd1 L)) x))
        ∂g.e6 := by
  have hpoint := N.pfU D hL lZ
  have hφ := c19 L
  have h := N.pfT
    (hφ.continuous_deriv (by simp)).measurable hpoint
  rw [lFV hL hLe hκ] at h
  exact h
theorem wiU
    (D : aO g) {f : M → ℝ} {α c σ L : ℝ}
    (hL : 0 < L) (hLe : L ≤ N.epsilon⁻¹)
    (hκ : 0 ≤ c - α / (N.scale * Real.sqrt (1 - N.epsilon)))
    (lZ : ∀ᵐ x ∂(g.e6.restrict N.carrier),
      (N.dD x).2 ∈ Ioo (-L) L →
      ∃ a : Qf (𝓡 3) x,
        g.cV x (σ • D.gradient f x - a) ≤ α ∧
        mvfderiv (𝓡 3) (fun y => (N.dD y).2) x a = c)
    (hI : IntegrableOn (fun x => σ * mvfderiv (𝓡 3) f x
      (D.gradient (N.boK (bd1 L)) x))
        N.carrier g.e6) :
    (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
        (cbJ.toReal *
          (c - α / (N.scale * Real.sqrt (1 - N.epsilon)))) ≤
      ∫ x in N.carrier, σ * mvfderiv (𝓡 3) f x
        (D.gradient (N.boK (bd1 L)) x) ∂g.e6 := by
  have hpoint := N.pfU D hL lZ
  have hnonneg : ∀ᵐ x ∂(g.e6.restrict N.carrier),
      0 ≤ σ * mvfderiv (𝓡 3) f x
        (D.gradient (N.boK (bd1 L)) x) := by
    filter_upwards [hpoint] with x hx
    exact (mul_nonneg hκ (ioq hL _)).trans hx
  have h := N.wiT
    D hL hLe hκ lZ
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnonneg] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg N.iO.le (Real.sqrt_nonneg _)),
    ENNReal.toReal_ofReal hκ,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)] using hreal
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.d9
section Topological
variable {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qg M] {g : RiemannianMetric 3 M}
theorem wiD
    (N : d9 g) {L κ₁ κ₂ : ℝ}
    (hL : 0 < L) (hLe : L ≤ N.epsilon⁻¹)
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) {Q : M → ℝ}
    (hQ : IntegrableOn Q N.carrier g.e6)
    (hpoint : ∀ᵐ x ∂(g.e6.restrict N.carrier),
      κ₁ * deriv (bd1 L) (N.dD x).2 ≤ Q x ∧
      Q x ≤ κ₂ * deriv (bd1 L) (N.dD x).2) :
    (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
        (cbJ.toReal * κ₁) ≤
      ∫ x in N.carrier, Q x ∂g.e6 ∧
    (∫ x in N.carrier, Q x ∂g.e6) ≤
      (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 *
        (cbJ.toReal * κ₂) := by
  have hr := N.iO.le
  have hderiv := ((c19 L).continuous_deriv (by simp)).measurable
  have hnonneg : 0 ≤ᵐ[g.e6.restrict N.carrier] Q := by
    filter_upwards [hpoint] with x hx
    exact (mul_nonneg hκ₁ (ioq hL _)).trans hx.1
  have hI0 : 0 ≤ ∫ x in N.carrier, Q x ∂g.e6 := integral_nonneg_of_ae hnonneg
  have eaw := ofReal_integral_eq_lintegral_ofReal hQ hnonneg
  have nW := N.pfT hderiv
    (hpoint.mono fun _ h => h.1)
  rw [lFV hL hLe hκ₁,
    ← eaw] at nW
  have apz := (N.pfS
    ((hderiv.const_mul κ₂).ennreal_ofReal)).2
  have hmono : (∫⁻ x in N.carrier, ENNReal.ofReal (Q x) ∂g.e6) ≤
      ∫⁻ x in N.carrier,
        ENNReal.ofReal (κ₂ * deriv (bd1 L)
          (N.dD x).2) ∂g.e6 := by
    apply lintegral_mono_ae
    filter_upwards [hpoint] with x hx
    exact ENNReal.ofReal_le_ofReal hx.2
  have jLv := hmono.trans apz
  rw [lFV hL hLe hκ₂,
    ← eaw] at jLv
  have xg (a κ : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal (a ^ 3 * (cbJ.toReal * κ)) =
        ENNReal.ofReal a ^ 3 * (cbJ * ENNReal.ofReal κ) := by
    rw [ENNReal.ofReal_mul (pow_nonneg ha _), ENNReal.ofReal_pow ha,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal jLw.ne]
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff hI0).mp
    rw [xg _ _ (by positivity)]
    exact nW
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [xg _ _ (by positivity)]
    exact jLv
end Topological
variable {M : Type*} [Qy M] [T3Space M] [Qh M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qg M] {g : RiemannianMetric 3 M}
theorem wiE
    (N : d9 g) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : Poincare.Riemannian.ayY.a3Q ray)
    {L : ℝ} (hL : 0 < L) (hLe : L ≤ N.epsilon⁻¹)
    (hI : IntegrableOn (fun x => mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.boK (bd1 L)) x))
        N.carrier g.e6) :
    (∫ x in N.carrier, |mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.boK (bd1 L)) x)| ∂g.e6) ≤
      (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 *
        (cbJ.toReal *
          (N.scale * Real.sqrt (1 - N.epsilon))⁻¹) := by
  have jg := N.iO.le
  apply (N.wiD hL hLe (κ₁ := 0) le_rfl
    (by positivity) hI.abs ?_).2
  have hbound := N.wiF D hc hdist acX
    (c19 L)
  filter_upwards [ae_restrict_of_ae hbound,
    ae_restrict_mem N.rO.measurableSet] with x hx hxc
  constructor
  · simpa only [zero_mul] using abs_nonneg _
  · simpa only [abs_of_nonneg (ioq hL _),
      mul_comm] using hx hxc
end PoincareMT.d9
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem esR
    (g : RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (he0 : e 0 = p)
    (hL : ∀ u w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L u) (L w) = inner ℝ u w)
    (hed : HasFDerivAt (fun w => extChartAt (𝓡 n) p (e w))
      L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g.cV (e (t • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖ := by
  obtain ⟨S, a, _, h0, ha, _, hdomain⟩ := kOx hv 0
  have hγ : g.og (fun s : ℝ => e (s • v)) (Ioo (-a) a) := by
    intro s hs
    apply ow v hv s
    simpa only [mem_ofPred_eq, smul_zero, add_zero] using hdomain 0 h0 s hs
  have hz : (0 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
  have ht' : t ∈ Ioo (-a) a := by constructor <;> linarith [ht.1, ht.2]
  have hd : Qw (fun s : ℝ => extChartAt (𝓡 n) p (e (s • v))) (L v) 0 := by
    have hed' : HasFDerivAt (fun w => extChartAt (𝓡 n) p (e w))
        L.toContinuousLinearMap ((0 : ℝ) • v) := by simpa only [zero_smul] using hed
    simpa only [id_eq, zero_smul, one_smul, ContinuousLinearEquiv.coe_coe,
      Function.comp_def] using!
      hed'.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const v)
  obtain ⟨c, hc⟩ := hγ.bxo (by linarith)
  have oC := hγ.bVJ hz (by simpa only [zero_smul] using he0) hd
  rw [hL, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)] at oC
  exact (hc t ht').trans ((hc 0 hz).symm.trans oC)
end PoincareMT.RiemannianMetric
namespace PoincareMT.axa
theorem zmh
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) :
    ∃ R r a b : ℝ, 0 < r ∧ 2 * r < R ∧ 0 < a ∧ 0 < b ∧
      ∀ᶠ k in atTop,
        let C := H.sequence.carrier k
        let F := H.sequence.flow k
        letI : TopologicalSpace C.carrier := C.topologicalSpace
        letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
        letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
        ∀ p ∈ F.azx A,
          ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n)
              (EuclideanSpace ℝ (Fin n)) C.carrier ∞,
            Φ.source = Metric.ball 0 R ∧ Φ.target = (F.w9 0).ball p R ∧
            Φ 0 = p ∧
            (∀ u v, (F.w9 0).c7
              (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p)
              (L u) (L v) = inner ℝ u v) ∧
            HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w))
              L.toContinuousLinearMap 0 ∧
            (∀ w ∈ Metric.ball 0 R,
              (F.w9 0).og (fun t => Φ (t • w))
                {t : ℝ | t • w ∈ Metric.ball 0 R}) ∧
            (∀ w ∈ Metric.ball 0 R,
              (F.w9 0).edist p (Φ w) = ENNReal.ofReal ‖w‖) ∧
            ∀ t ∈ Ioo T' T, ∀ x ∈ Metric.closedBall 0 (2 * r), ∀ v,
              a * ‖v‖ ^ 2 ≤ (F.w9 t).c7 Φ x v v ∧
              (F.w9 t).c7 Φ x v v ≤ b * ‖v‖ ^ 2 := by
  obtain ⟨R, hR, abp⟩ :=
    H.zmc hn hA
  obtain ⟨K, hK, kq⟩ :=
    H.j4k (A + R) (by positivity)
  obtain ⟨r, hr, hrR, cQ⟩ :=
    RiemannianMetric.fa7 hR K
  let c : ℝ := (2 * (n : ℝ) ^ 3 * K) * (T - T')
  refine ⟨R, r, Real.exp (-c) / 4, 9 * Real.exp c / 4,
    hr, hrR, by positivity, by positivity, ?_⟩
  filter_upwards [abp, kq] with k mns chw
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : T2Space C.carrier := C.t2Space
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  let g := F.w9 0
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro p hp
  obtain ⟨L, Φ, hsource, htarget, hzero, hL, hderiv, ow, hdist⟩ := mns p hp
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ (Metric.ball 0 R) := by
    simpa only [hsource] using Φ.contMDiffOn
  have hnorm := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
    hzero hderiv hL
  have aor : g.ball p R ⊆ F.azx (A + R) := by
    intro q hq
    change g.edist F.base q < ENNReal.ofReal (A + R)
    rw [ENNReal.ofReal_add hA.le hR.le]
    exact Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hp hq)
  have zmi (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 R) :
      Φ x ∈ F.azx (A + R) := by
    apply aor
    rw [← htarget]
    exact Φ.map_source (hsource.symm ▸ hx)
  have ads (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Metric.ball 0 R) :
      g.og (fun t : ℝ => Φ (t • v))
          {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (Φ (t • v))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => Φ (s • v)) t 1) = ‖v‖ ∧
          g.edist p (Φ (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t := by
    refine ⟨ow v hv, ?_⟩
    intro t ht
    refine ⟨g.esR p L hzero hL hderiv ow hv ht, ?_⟩
    have htv : t • v ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt
        (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hv)
    rw [hdist _ htv, norm_smul, Real.norm_of_nonneg ht.1, ENNReal.ofReal_mul ht.1, mul_comm]
  have hbounds := g.goi (F.flow.connection 0)
    hrR cQ he hnorm ads
    (fun q hq => chw 0 H.aTF q (aor hq))
  refine ⟨L, Φ, hsource, htarget, hzero, hL, hderiv, ow, hdist, ?_⟩
  intro t ht x hx v
  have qkd := ((hbounds x hx).2 v).2
  have j4m := F.flow.wkG H.aTF Φ x hK
    (fun s hs => chw s hs (Φ x)
      (zmi x (Metric.closedBall_subset_ball hrR hx))) ht v
  change Real.exp (-(2 * (n : ℝ) ^ 3 * K) * (T - T')) *
      g.c7 Φ x v v ≤ (F.w9 t).c7 Φ x v v ∧
    (F.w9 t).c7 Φ x v v ≤ Real.exp c *
      g.c7 Φ x v v at j4m
  rw [neg_mul] at j4m
  constructor
  · calc
      Real.exp (-c) / 4 * ‖v‖ ^ 2 = Real.exp (-c) * ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-c) * g.c7 Φ x v v :=
        mul_le_mul_of_nonneg_left qkd.1 (Real.exp_pos (-c)).le
      _ ≤ (F.w9 t).c7 Φ x v v := j4m.1
  · calc
      (F.w9 t).c7 Φ x v v ≤
          Real.exp c * g.c7 Φ x v v := j4m.2
      _ ≤ Real.exp c * ((9 / 4 : ℝ) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left qkd.2 (Real.exp_pos c).le
      _ = 9 * Real.exp c / 4 * ‖v‖ ^ 2 := by ring
end PoincareMT.axa
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
  {K : aO9 D} {C : aRf D K}
structure d7M
    (H : aUv D W P K C)
    (B : aGH.{u})
    (A : baw D W P K C H B)
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0)) where
  datum : ∀ t : Set.Icc (0 : ℝ) T, a5A S (P.component t)
  cGZ : datum (a7T P) = initial.toClassDatum
  bhi : ∀ (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
      (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1)),
    bIH B (P.component a).basepoint (P.component b).basepoint
      (bAt (P.bhi a b hab hJ))
      (datum a).alpha (datum b).alpha
  fgd : ∀ (t : Set.Icc (0 : ℝ) T) (ht : t.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice t.1).carrier)
      (hdelta : D.flow.parameters.delta t.1 < bST D.flow.aj5)
      (hh : D.flow.parameters.h t.1 < bSU D.flow.aj5),
    datum t = oNa H B A S t ht hpost hdelta hh
      (datum (b07 t ht hpost))
theorem u17
    (H : aUv D W P K C)
    (B : aGH.{u})
    (A : baw D W P K C H B)
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (mK : dBo D.flow (Set.Icc 0 T)) :
    Nonempty (d7M H B A S initial) := by
  classical
  let events : Finset (Set.Icc (0 : ℝ) T) := P.lG.subtype (· ∈ Set.Icc 0 T)
  have bi8 (t : Set.Icc (0 : ℝ) T) : t ∈ events ↔ t.1 ∈ D.flow.lG := by
    change t ∈ P.lG.subtype (· ∈ Set.Icc 0 T) ↔ _
    rw [Finset.mem_subtype]
    change t.1 ∈ (↑P.lG : Set ℝ) ↔ _
    rw [P.esH]
    exact and_iff_left t.property
  have hpost (t : Set.Icc (0 : ℝ) T) : Nonempty (D.flow.slice t.1).carrier :=
    ⟨(P.component t).inclusion (P.component t).basepoint⟩
  let before (t : Set.Icc (0 : ℝ) T) (ht : t ∈ events) :=
    b07 t ((bi8 t).mp ht) (hpost t)
  have aeP (t : Set.Icc (0 : ℝ) T) (ht : t ∈ events) : before t ht < t :=
    (D.flow.event t.1 ((bi8 t).mp ht)).ag9
  have hzero : a7T P ∉ events :=
    fun h => D.flow.cAv ((bi8 (a7T P)).mp h)
  let event (t : Set.Icc (0 : ℝ) T) (ht : t ∈ events) :
      a5A S (P.component (before t ht)) → a5A S (P.component t) :=
    oNa H B A S t ((bi8 t).mp ht) (hpost t)
      (mK t.1 t.property ((bi8 t).mp ht)).1
      (mK t.1 t.property ((bi8 t).mp ht)).2
  obtain ⟨sol, z5, l7, ae3⟩ := u3f
    (a7T P) (fun t => t.property.1) events hzero before aeP
    (fun t => a5A S (P.component t)) initial.toClassDatum
    (icT H S B bi8)
    (u3g H S B bi8)
    (u3h H S B bi8) event
  refine ⟨{ datum := sol
            cGZ := z5
            bhi := ?_
            fgd := ?_ }⟩
  · intro a b hab hJ
    have b8P : cH6 events a b := by
      refine ⟨hab.le, Set.disjoint_left.mpr ?_⟩
      intro t ht htab
      exact Set.disjoint_left.mp hJ ((bi8 t).mp ht) htab
    have jAn : eOG H S B a b hab hJ (sol a) = sol b := by
      have hh := l7 a b b8P
      change eOH H S B a b hab.le _ (sol a) = sol b at hh
      rw [jAo H S B a b hab] at hh
      exact hh
    exact jAn ▸ jAp H S B a b hab hJ (sol a)
  · intro t ht hp hd hh
    exact ae3 t ((bi8 t).mpr ht)
variable {H : aUv D W P K C}
  {B : aGH.{u}}
  {A : baw D W P K C H B}
  {S : aPQ.{u}}
  {initial : bWU S (P.component (a7T P)) (D.flow.metric 0)}
theorem d7M.u3i
    (X : d7M H B A S initial)
    (t : Set.Icc (0 : ℝ) T) (ht : t.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice t.1).carrier)
    (hdelta : D.flow.parameters.delta t.1 < bST D.flow.aj5)
    (hh : D.flow.parameters.h t.1 < bSU D.flow.aj5) :
    HEq (icU H B A S t ht hpost hdelta hh
      (X.datum (b07 t ht hpost))).alpha (X.datum t).alpha := by
  rw [X.fgd t ht hpost hdelta hh]
  exact (a5A.u3j _ _).symm
theorem d7M.u3k
    (X : d7M H B A S initial)
    (t : Set.Icc (0 : ℝ) T) (ht : t.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice t.1).carrier)
    (hdelta : D.flow.parameters.delta t.1 < bST D.flow.aj5)
    (hh : D.flow.parameters.h t.1 < bSU D.flow.aj5)
    (s : Set.Icc (0 : ℝ) T)
    (hs : (D.flow.event t.1 ht).kQ < s.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event t.1 ht).kQ s.1))
    (f : C((H.aEw t ht hpost).parent.carrier.carrier,
      (H.aEw t ht hpost).child.carrier.carrier))
    (hsmooth : Qp (𝓡 3) (𝓡 3) ∞ f)
    (hbase : f (H.aEw t ht hpost).parent.basepoint =
      (A.cH3 t ht hpost hdelta hh).comparison.da0)
    (hmap : ∀ alpha, aBg (n := 3) f hbase alpha =
      aBg (A.cH3 t ht hpost hdelta hh).comparison.map
        (A.cH3 t ht hpost hdelta hh).comparison.based alpha) :
    bIH B (P.component s).basepoint
      (H.aEw t ht hpost).child.basepoint
      (f.comp (bAt
        (esI H t ht hpost s hs hJ)))
      (X.datum s).alpha
      (icU H B A S t ht hpost hdelta hh
        (X.datum (b07 t ht hpost))).alpha :=
  u3l H B A S t ht hpost hdelta hh
    (X.datum (b07 t ht hpost)) s hs hJ (X.datum s)
    (X.bhi _ _ hs hJ) f hsmooth hbase hmap
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem u3d
    (F : kW.{u})
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
    Disjoint F.lG (Ioo (F.event T hT).kQ T) := by
  let event := F.event T hT
  have hdomain := F.aiI hT
  have hprefix : Icc 0 T ⊆ F.vO :=
    F.aJc.out F.zero_mem hdomain
  have aec : event.kQ ∈ F.vO :=
    hprefix ⟨event.ayz, event.ag9.le⟩
  apply Set.disjoint_left.mpr
  intro S hS hSI
  have fM8 := F.aiI hS
  let := rH.jAs F fM8 hdomain hSI.2.le
  let c := (event.kQ + S) / 2
  have hc : event.kQ < c ∧ c < S := by
    dsimp [c]
    constructor <;> linarith [hSI.1]
  have afm : Icc c S ×ˢ (univ : Set (F.slice event.kQ).carrier) ⊆
      Ico event.kQ T ×ˢ univ :=
    fun _ hp => ⟨⟨hc.1.le.trans hp.1.1, hp.1.2.trans_lt hSI.2⟩, hp.2⟩
  have hcompact : Qm (Icc c S ×ˢ (univ : Set (F.slice event.kQ).carrier)) :=
    isCompact_Icc.prod (F.aLV event.kQ aec)
  have afe : Ql
      (fun p : ℝ × (F.slice event.kQ).carrier =>
        (event.aiO.connection p.1).iQ p.2)
      (Ico event.kQ T ×ˢ univ) := by
    have h := (aaH.contMDiffOn_flow_curvatureDerivativeEnergy
      event.aiO 0).continuousOn.sqrt
    apply h.congr
    intro p _hp
    dsimp only
    rw [aO.aXU]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image (afe.mono afm)
  have hbound (t : ℝ) (ht : t ∈ Icc c S) (x : (F.slice t).carrier) :
      (F.connection t).iQ x ≤ B := by
    have htime : t ∈ Ico event.kQ T :=
      ⟨hc.1.le.trans ht.1, ht.2.trans_lt hSI.2⟩
    let q := (event.abr ⟨t, htime⟩).symm x
    have heq := (event.aiO.connection t).bj7
      (F.connection t) isOpen_univ
      (event.abr ⟨t, htime⟩).contMDiff.contMDiffOn
      (fun y _ v w => (event.bhk ⟨t, htime⟩ y v w).symm)
      (mem_univ q)
    have cye : (F.connection t).iQ x =
        (event.aiO.connection t).iQ q := by
      simpa only [q, Diffeomorph.apply_symm_apply] using heq.symm
    apply cye.trans_le
    exact hB ⟨(t, q), ⟨ht, mem_univ q⟩, rfl⟩
  obtain ⟨t, ht, x, hx⟩ := rH.icX F hS B c hc.2
  exact (not_lt_of_ge (hbound t ⟨ht.1.le, ht.2.le⟩ x)) hx
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u6n
    (n : ℕ) (hn : 0 < n) (omega : ℝ) (a5f : 0 < omega) :
    ∃ V : ℝ, 0 < V ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [T3Space M] [SecondCountableTopology M] [Qd M] [Qg M]
        [CompactSpace M] (T : ℝ) (_hT : 0 < T)
        (F : bY n M (Icc 0 T)),
        (∀ q, (F.connection 0).iQ q ≤ 1) →
        (∀ q, ENNReal.ofReal omega ≤
          m7 (F.metric 0) ((F.metric 0).ball q 1)) →
        ∀ t ∈ Icc 0 (min T (1 / (32 * (n : ℝ) ^ 6))),
        ∀ p : M, ENNReal.ofReal V ≤
          m7 (F.metric t) ((F.metric 0).ball p 1) := by
  let delta : ℝ := 1 / (32 * (n : ℝ) ^ 6)
  let C : ℝ := Real.exp (2 * (n : ℝ) * delta)
  have hC : 0 < C := Real.exp_pos _
  refine ⟨omega / C ^ n, div_pos a5f (pow_pos hC n), ?_⟩
  intro M _ _ _ _ _ _ _ _ T hT F oC z9 t ht p
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have u6o : t ≤ delta := ht.2.trans (min_le_right _ _)
  have hnorm (q : M) (w : Qf (𝓡 n) q) :
      (F.metric 0).cV q w ≤ C * (F.metric t).cV q w := by
    have hn := aaH.tangentNorm_comparison_at_of_curvature_bound F
      (show 0 ∈ Icc 0 T from ⟨le_rfl, hT.le⟩) htT ht.1 (by norm_num : (0 : ℝ) ≤ 2) q
      (fun s hs => gxv hn hT F oC s
        ⟨hs.1, hs.2.trans ht.2⟩ q) w
    have h := mul_le_mul_of_nonneg_left hn.1
      (Real.exp_pos ((n : ℝ) * 2 * (t - 0))).le
    have he : Real.exp ((n : ℝ) * 2 * (t - 0)) *
        Real.exp (-(n : ℝ) * 2 * (t - 0)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [← mul_assoc, he, one_mul] at h
    apply h.trans (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.mpr
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hopen : IsOpen ((F.metric 0).ball p 1) := by
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
        (Qf (𝓡 n) : M → Type _) :=
      ⟨⟨(F.metric 0).inner, (F.metric 0).toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    have hc : Qv (fun q => (F.metric 0).edist p q) :=
      continuous_const.edist continuous_id
    exact isOpen_lt hc continuous_const
  have aE4 : m7 (F.metric 0) ((F.metric 0).ball p 1) ≤
      ENNReal.ofReal C ^ n *
        m7 (F.metric t) ((F.metric 0).ball p 1) := by
    rw [auP, auP]
    have hm := (F.metric t).ckW (F.metric 0)
      (OpenPartialHomeomorph.refl M) isOpen_univ (subset_refl _) contMDiff_id.contMDiffOn hC
      (fun q _ w => by
        change (F.metric 0).cV q (mfderiv (𝓡 n) (𝓡 n) id q w) ≤
          C * (F.metric t).cV q w
        simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hnorm q w)
      hopen.measurableSet (subset_univ _)
    change (F.metric 0).e6 (id '' (F.metric 0).ball p 1) ≤ _ at hm
    simpa only [image_id] using hm
  apply (ENNReal.mul_le_mul_iff_right
    (pow_ne_zero n (ENNReal.ofReal_pos.mpr hC).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
  calc
    _ = ENNReal.ofReal omega := by
      rw [← ENNReal.ofReal_pow hC.le,
        ← ENNReal.ofReal_mul' (div_pos a5f (pow_pos hC n)).le]
      congr 1
      exact mul_div_cancel₀ omega (pow_ne_zero n hC.ne')
    _ ≤ m7 (F.metric 0) ((F.metric 0).ball p 1) := z9 p
    _ ≤ _ := aE4
end PoincareMT.Generalized.asS
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qh M] [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem pku
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : M, L ≤ (g.edist p x).toReal →
      ∃ ray : ℝ → M, ray 0 = p ∧
        (∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
          g.edist (ray s) (ray t) = ENNReal.ofReal |s - t|) ∧
        (g.edist x (ray ((g.edist p x).toReal))).toReal / (g.edist p x).toReal < ε := by
  classical
  by_contra! hnot
  have hbad : ∀ k : ℕ, ∃ x : M, (k : ℝ) + 1 ≤ (g.edist p x).toReal ∧
      ∀ ray : ℝ → M, ray 0 = p →
        (∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
          g.edist (ray s) (ray t) = ENNReal.ofReal |s - t|) →
        ε ≤ (g.edist x (ray ((g.edist p x).toReal))).toReal / (g.edist p x).toReal := by
    intro k
    exact hnot ((k : ℝ) + 1) (by positivity)
  choose x acH hbad using hbad
  have alQ : Tendsto (fun k => (g.edist p (x k)).toReal) atTop atTop :=
    tendsto_atTop_mono (fun k => (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith).trans (acH k))
      tendsto_natCast_atTop_atTop
  obtain ⟨ray, aUc, acX, σ, _, hlim⟩ :=
    g.pjd hc p x alQ
      (fun a ha α β hα0 hβ0 hα hβ =>
        g.wq8 D hc hsec ha hα0 hβ0 hα hβ)
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  exact (not_lt_of_ge (hbad (σ k) ray aUc acX)) hk
theorem pj2
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M)
    {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : ℝ, L ≤ r → ∀ x : M,
      a * r ≤ (g.edist p x).toReal → (g.edist p x).toReal ≤ b * r →
      ∃ ray : ℝ → M, ray 0 = p ∧
        (∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
          g.edist (ray s) (ray t) = ENNReal.ofReal |s - t|) ∧
        (g.edist x (ray ((g.edist p x).toReal))).toReal / r < ε := by
  obtain ⟨L, hL, akM⟩ := g.pku D hc hsec p
    (div_pos hε hb)
  refine ⟨max (L / a) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr x hlo hhi
  have hrpos : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hr)
  have hLr : L ≤ a * r := by
    have hh : L / a ≤ r := (le_max_left _ _).trans hr
    exact (div_le_iff₀ ha).mp hh |>.trans_eq (mul_comm r a)
  have hdx : 0 < (g.edist p x).toReal := (mul_pos ha hrpos).trans_le hlo
  obtain ⟨ray, aUc, acX, yJ⟩ := akM x (hLr.trans hlo)
  refine ⟨ray, aUc, acX, (div_lt_iff₀ hrpos).mpr ?_⟩
  calc
    _ < (ε / b) * (g.edist p x).toReal := (div_lt_iff₀ hdx).mp yJ
    _ ≤ (ε / b) * (b * r) := mul_le_mul_of_nonneg_left hhi (div_pos hε hb).le
    _ = ε * r := by field_simp
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qh M] [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
def gDT (g : RiemannianMetric n M) {p : M}
    (ray : ℝ → M) (hzero : ray 0 = p)
    (hmin : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
      g.edist (ray s) (ray t) = ENNReal.ofReal |s - t|) :
    letI := g.toMetricSpace
    awm p := by
  letI := g.toMetricSpace
  refine ⟨fun t => ray t, hzero, Isometry.of_dist_eq ?_⟩
  intro s t
  change (g.edist (ray s) (ray t)).toReal = |(s : ℝ) - (t : ℝ)|
  rw [hmin s s.2 t t.2, ENNReal.toReal_ofReal (abs_nonneg _)]
theorem lIw (g : RiemannianMetric n M) {p : M}
    (ray : ℝ → M) (hzero : ray 0 = p)
    (hmin : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
      g.edist (ray s) (ray t) = ENNReal.ofReal |s - t|)
    {t : ℝ} (ht : 0 ≤ t) :
    letI := g.toMetricSpace
    ai6 (g.gDT ray hzero hmin) t = ray t := by
  simp only [ai6, gDT, Real.coe_toNNReal t ht]
theorem a4u
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    ap7 p := by
  let := g.toMetricSpace
  intro γ η a b ha hb s hs t ht
  have hmin (ζ : awm p) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      g.edist (ai6 ζ u) (ai6 ζ v) = ENNReal.ofReal |u - v| := by
    change EDist.edist (ai6 ζ u) (ai6 ζ v) = _
    rw [edist_dist, cm4 ζ hu hv]
  exact g.evA D hc hsec ha hb
    (b6D γ) (b6D η)
    (fun u hu v hv => hmin γ hu.1 hv.1)
    (fun u hu v hv => hmin η hu.1 hv.1) s hs t ht
theorem fTN [NoncompactSpace M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M) :
    letI := g.toMetricSpace
    Nonempty (awm p) := by
  obtain ⟨ray, hzero, hmin⟩ := g.wrc hc p
  exact ⟨g.gDT ray hzero hmin⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
theorem wo5
    {m : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qc (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : kD.{u}) (hm : 0 < m)
    (F : bY (m + 1) M J) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (hbad : ∀ K : ℝ, ∃ t ∈ Ioc a b, ∃ x : M,
      K < (t - a) * (F.connection t).aF x) :
    ∃ (p : ℕ → M) (τ Q A : ℕ → ℝ),
      Tendsto A atTop atTop ∧ (∀ k, 0 < A k) ∧ (∀ k, 0 < Q k) ∧
      (∀ k, Icc (τ k + (-A k) / Q k) (τ k) ⊆ Icc a b) ∧
      (∀ k, τ k ∈ Icc a b) ∧
      (∀ k, (F.connection (τ k)).aF (p k) = Q k) ∧
      (∀ k, ∀ t ∈ Icc (τ k + (-A k) / Q k) (τ k),
        ∀ x ∈ (F.metric (τ k)).ball (p k) (A k / Real.sqrt (Q k)),
          (F.connection t).aF x ≤ 4 * Q k) ∧
      (∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, r / Real.sqrt (Q k) ≤ 1) := by
  classical
  let A : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hA (k : ℕ) : 0 < A k := by dsimp only [A]; positivity
  have hchoose (k : ℕ) : ∃ τ ∈ Icc a b, ∃ p : M, ∃ Q : ℝ,
      (64 * (((m + 1 : ℕ) : ℝ) + 8) * A k) ^ 2 < Q ∧
      0 < Q ∧ (F.connection τ).aF p = Q ∧
      2 * A k ≤ Q * (τ - a) ∧
      ∀ t ∈ Icc (τ - A k / Q) τ, ∀ x : M,
        (F.metric τ).edist p x ≤ ENNReal.ofReal (A k / Real.sqrt Q) →
          (F.connection t).aF x ≤ 4 * Q := by
    let D := (64 * (((m + 1 : ℕ) : ℝ) + 8) * A k) ^ 2
    obtain ⟨t, ht, x, hx⟩ := hbad (max (D * (b - a)) (2 * A k))
    have ap3 : 2 * A k ≤ (F.connection t).aF x * (t - a) := by
      have := (le_max_right (D * (b - a)) (2 * A k)).trans_lt hx
      nlinarith
    have hR : 0 < (F.connection t).aF x := by
      nlinarith [hA k, ht.1]
    have abo : D < (F.connection t).aF x := by
      have := (le_max_left (D * (b - a)) (2 * A k)).trans_lt hx
      nlinarith [ht.2]
    obtain ⟨τ, hτ, p, _, Q, aoW, hQ, hQR, hQt, aAA⟩ :=
      F.wo3 hC hm hJ hcomplete yZ x
        (r := 1) zero_lt_one (hA k) ⟨ht.1.le, ht.2⟩
        (by
          let : Bundle.RiemannianBundle (Qf (𝓡 (m + 1)) : M → Type _) :=
            ⟨(F.metric t).toRiemannianMetric⟩
          have hself : (F.metric t).edist x x = 0 := Manifold.riemannianEDist_self
          rw [hself]
          exact bot_le)
        (by simpa only [div_one] using abo) ap3
    exact ⟨τ, ⟨hτ.1, hτ.2.trans ht.2⟩, p, Q,
      abo.trans_le hQR, hQ, aoW.symm, hQt, aAA⟩
  choose τ hτ p Q abo hQ aC5 ap3 a6w using hchoose
  have hsub (k : ℕ) : Icc (τ k + (-A k) / Q k) (τ k) ⊆ Icc a b := by
    have wL : A k / Q k ≤ τ k - a := by
      apply (div_le_iff₀ (hQ k)).mpr
      nlinarith [ap3 k, hA k]
    intro t ht
    constructor
    · rw [neg_div] at ht
      linarith [ht.1]
    · exact ht.2.trans (hτ k).2
  have jLY : Tendsto A atTop atTop := tendsto_atTop_add_const_right _ 1
    tendsto_natCast_atTop_atTop
  refine ⟨p, τ, Q, A, jLY, hA, hQ, hsub, hτ, aC5, ?_, ?_⟩
  · intro k t ht x hx
    apply a6w k t (by simpa only [neg_div, sub_eq_add_neg] using ht) x
    exact (show (F.metric (τ k)).edist (p k) x < _ from hx).le
  · intro r hr
    filter_upwards [jLY.eventually_ge_atTop r] with k hk
    have jg : A k < Real.sqrt (Q k) := by
      have xg : 1 ≤ 64 * (((m + 1 : ℕ) : ℝ) + 8) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
      have hmul : A k ≤ 64 * (((m + 1 : ℕ) : ℝ) + 8) * A k :=
        le_mul_of_one_le_left (hA k).le xg
      have aek := Real.sq_sqrt (hQ k).le
      nlinarith [abo k, Real.sqrt_nonneg (Q k), hA k]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (hQ k))).mpr
    simpa only [one_mul] using hk.trans jg.le
end PoincareMT.bY
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.bY
theorem wnJ
    {m : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    [IsManifold (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (c2d : kD.{u}) (F : bY (m + 1) M J)
    {a b δ d₀ Q U0 scale A B C : ℝ}
    (hJ : Icc a b ⊆ interior J) (hm : 0 < m)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M,
      ∀ v : TangentSpace (𝓡 (m + 1)) x, 0 ≤ (F.connection t).e4 x v v)
    (p : M) (hδ : 0 < δ) (hd₀ : 0 ≤ d₀) (hQ₀ : 0 < Q)
    (hU0 : 0 ≤ U0) (jg : 0 < scale)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hanti : Antitone χ)
    (bn7 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ z, z ≤ 1 → χ z = 1)
    (hzero : ∀ z, 2 ≤ z → χ z = 0)
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hA : ∀ z, deriv χ z ^ 2 ≤ A * χ z)
    (hB : ∀ z, -B ≤ deriv (deriv χ) z)
    (hC : ∀ z, -C ≤ deriv χ z)
    (hQ : ∀ t ∈ Icc a b, ∀ x ∈ (F.metric t).ball p (d₀ + 2 * δ),
      (F.connection t).aF x ≤ Q)
    (oC : ∀ x ∈ (F.metric a).ball p (d₀ + 2 * δ),
      (F.connection a).aF x ≤ U0) :
    let phX := C * (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Q / scale) / δ +
      (B + 2 * A + 2 * (m : ℝ) * C) / δ ^ 2
    ∀ t ∈ Icc a b, ∀ x : M, (F.metric t).edist p x ≠ ⊤ →
      χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
          (F.connection t).aF x ≤
        Real.exp (2 * Q * (t - a)) * (U0 + phX / 2) - phX / 2 := by
  let H := C * (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Q / scale) / δ +
    (B + 2 * A + 2 * (m : ℝ) * C) / δ ^ 2
  change ∀ t ∈ Icc a b, ∀ x : M, (F.metric t).edist p x ≠ ⊤ →
    _ ≤ Real.exp (2 * Q * (t - a)) * (U0 + H / 2) - H / 2
  intro t ht x d4L
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hb : b ∈ Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let r := d₀ + 2 * δ
  have hr : 0 < r := by dsimp only [r]; positivity
  let K : Set M := {y | (F.metric b).edist p y ≤ ENNReal.ofReal r}
  let f : M → ℝ → ℝ := fun y s =>
    χ ((((F.metric s).edist p y).toReal - d₀) / δ) * (F.connection s).aF y
  have hR (s : ℝ) (hs : s ∈ Icc a b) (y : M) :
      0 ≤ (F.connection s).aF y :=
    Finset.sum_nonneg (fun _ _ => m5 s hs y _)
  have hmem (s : ℝ) (y : M)
      (dld : (F.metric s).edist p y ≠ ⊤)
      (hne : χ ((((F.metric s).edist p y).toReal - d₀) / δ) ≠ 0) :
      y ∈ (F.metric s).ball p r := by
    have harg : (((F.metric s).edist p y).toReal - d₀) / δ < 2 :=
      lt_of_not_ge (fun hh => hne (hzero _ hh))
    have hdist : ((F.metric s).edist p y).toReal < r := by
      have hh := (div_lt_iff₀ hδ).mp harg
      dsimp only [r]
      linarith
    change (F.metric s).edist p y < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal dld]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hdist
  have az2 (s : ℝ) (hs : s ∈ Icc a b) :
      (F.metric s).ball p r ⊆ (F.metric b).ball p r :=
    F.c2c hJ p r hs hb hs.2
      (fun τ hτ y _ v => m5 τ hτ y v)
  have bSx : (F.metric b).ball p r ⊆ K := fun y hy =>
    (show (F.metric b).edist p y < ENNReal.ofReal r from hy).le
  have hcompact : IsCompact K :=
    (F.metric b).aEl (hcomplete b hb) p r
  let : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  have phY (s : ℝ) (hs : s ∈ Icc a b) (y : M) (hy : y ∈ K) :
      (F.metric s).edist p y ≠ ⊤ :=
    F.lG6 c2d ha.2 hJ (hcomplete b hb)
      m5 p y (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy) hs
  have jKE := F.wnN
    c2d ha.2 hJ (hcomplete b hb) m5 p hr
  have lG7 : ContinuousOn
      (fun z : ℝ × M => (F.connection z.1).aF z.2) (Icc a b ×ˢ univ) :=
    (c2d.azp (m + 1) M J F).continuousOn.mono
      (fun z hz => ⟨interior_subset (hJ hz.1), trivial⟩)
  have hfcont : ContinuousOn (fun z : ℝ × M => f z.2 z.1) (Icc a b ×ˢ K) :=
    (hχ.continuous.comp_continuousOn
      ((jKE.sub continuousOn_const).div_const δ)).mul
        (lG7.mono (Set.prod_mono Subset.rfl (subset_univ K)))
  have bZF : ContinuousOn (fun z : K × ℝ => f z.1 z.2) (univ ×ˢ Icc a b) :=
    hfcont.comp
      ((continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousOn)
      (fun z hz => ⟨hz.2, z.1.property⟩)
  have wnO (y : K) : f y a ≤ U0 := by
    by_cases hz : χ ((((F.metric a).edist p y).toReal - d₀) / δ) = 0
    · simpa only [f, hz, zero_mul] using hU0
    · exact (mul_le_of_le_one_left (hR a ha y) (bn7 _).2).trans
        (oC y (hmem a y (phY a ha y y.property) hz))
  have acM := Poincare.acI.wnP
    (u := fun y : K => f y) (K := 2 * Q) (B := Q * H) (by positivity)
    (mul_nonneg hQ₀.le hH) hU0 bZF wnO (by
      intro rate q s _ hs hpos hmax
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
      have aV6 : (q : M) ∈ (F.metric s).ball p r :=
        hmem s q (phY s hs' q q.property) (by
        intro hz
        simp only [f, hz, zero_mul, lt_self_iff_false] at hpos)
      have wnQ := az2 s hs' aV6
      have hopen : IsOpen ((F.metric b).ball p r) := by
        let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 1)) : M → Type _) :=
          ⟨(F.metric b).toRiemannianMetric⟩
        let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
            (TangentSpace (𝓡 (m + 1)) : M → Type _) :=
          ⟨⟨(F.metric b).inner, (F.metric b).toContinuousRiemannianMetric.continuous,
            fun _ _ _ => rfl⟩⟩
        let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) M
        change IsOpen {y : M | edist p y < ENNReal.ofReal r}
        exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
      have iJ : ∀ᶠ y in 𝓝 (q : M), y ∈ (F.metric b).ball p r :=
        hopen.mem_nhds wnQ
      have hlocal : IsLocalMax (fun y => f y s) (q : M) := by
        filter_upwards [iJ] with y azk
        have aqO := hmax (a := (⟨y, bSx azk⟩, s)) ⟨trivial, hs'⟩
        have ae6T := (mul_le_mul_iff_right₀
          (Real.exp_pos (-rate * (s - a)))).mp aqO
        linarith
      have j4 : ∀ y ∈ (F.metric s).ball p r,
          ∀ v : TangentSpace (𝓡 (m + 1)) y,
          (F.connection s).e4 y v v ≤ Q * (F.metric s).inner y v v := by
        intro y hy v
        exact ((F.connection s).nQg
          y (m5 s hs' y) v).trans
          (mul_le_mul_of_nonneg_right (hQ s hs' y hy) (by
            by_cases hv : v = 0
            · simp only [hv, map_zero]
              exact le_rfl
            · exact ((F.metric s).pos y v hv).le))
      exact F.wnR
        c2d (hJ hs') hm (hcomplete s hs') (m5 s hs') hQ₀.le jg p q
        aV6 j4 (fun τ hτ v => m5 τ ⟨hτ.1, hτ.2.trans hs.2⟩ q v)
        hχ hanti (fun z => (bn7 z).1) hδ hflat hd₀ hA₀ hB₀ hC₀ hA hB hC
        (hQ s hs' q aV6) hpos hlocal)
  have cZc : Q * H / (2 * Q) = H / 2 := by field_simp
  by_cases hx : x ∈ K
  · simpa only [cZc] using acM ⟨x, hx⟩ t ht
  · have gvc : χ ((((F.metric t).edist p x).toReal - d₀) / δ) = 0 := by
      by_contra hne
      exact hx (bSx (az2 t ht (hmem t x d4L hne)))
    rw [gvc, zero_mul]
    have hexp : 1 ≤ Real.exp (2 * Q * (t - a)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1))
    nlinarith [mul_nonneg (sub_nonneg.mpr hexp) (show 0 ≤ U0 + H / 2 by positivity)]
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
def RiemannianMetric.aEt
    {n : ℕ} {M : Type u} [Qb M]
    [Qd M] [Qg M] [T3Space M]
    [Qc (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] (g : RiemannianMetric n M) (p : M) : ℝ :=
  limUnder atTop (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
theorem RiemannianMetric.dlz
    {n : ℕ} {M : Type u} [Qb M]
    [Qd M] [Qg M] [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qf (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) :
    Tendsto (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
      atTop (𝓝 (g.aEt p)) :=
  tendsto_nhds_limUnder (g.woa D hn hc m5 p)
private theorem wob {f : ℝ → ℝ} {V C : ℝ} {n : ℕ}
    (h : Tendsto (fun r => f r / r ^ n) atTop (𝓝 V)) :
    Tendsto (fun r => f (r + C) / r ^ n) atTop (𝓝 V) := by
  have hshift : Tendsto (fun r => f (r + C) / (r + C) ^ n) atTop (𝓝 V) :=
    h.comp (tendsto_atTop_add_const_right atTop C tendsto_id)
  have xg : Tendsto (fun r : ℝ => ((r + C) / r) ^ n) atTop (𝓝 1) := by
    have hz : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have haux := ((tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add hz).pow n
    have woc : Tendsto (fun r : ℝ => (1 + C / r) ^ n) atTop (𝓝 1) := by
      simpa using haux
    apply woc.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [add_div, div_self hr.ne']
  have hprod : Tendsto
      (fun r => (f (r + C) / (r + C) ^ n) * ((r + C) / r) ^ n)
      atTop (𝓝 V) := by simpa only [mul_one] using hshift.mul xg
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-C))] with r hr
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
  have hsum : 0 < r + C := by have := (le_max_right 0 (-C)).trans_lt hr; linarith
  rw [div_pow]
  field_simp
theorem bY.wod
    {m : ℕ} {M : Type u} [Qb M]
    [Qd M] [Qg M] [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : ai0.{u}) (F : bY (m + 1) M J)
    {a b S : ℝ} (hm : 0 < m) (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (hS : 0 ≤ S)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).aF x ≤ S)
    (p : M) :
    (∀ t ∈ Icc a b, 0 ≤ (F.metric t).aEt p ∧
      Tendsto (fun r : ℝ =>
        ((F.metric t).e6 ((F.metric t).ball p r)).toReal / r ^ (m + 1))
        atTop (𝓝 ((F.metric t).aEt p))) ∧
    AntitoneOn (fun t => (F.metric t).aEt p) (Icc a b) := by
  have hlim (t : ℝ) (ht : t ∈ Icc a b) :=
    (F.metric t).dlz (F.connection t) (by omega)
      (hcomplete t ht)
      (fun x v => ((F.connection t).aH9
        (hC.acO (m + 1) M (F.metric t) (F.connection t))
        x (yZ t ht x) v).1) p
  refine ⟨?_, ?_⟩
  · intro t ht
    refine ⟨ge_of_tendsto (hlim t ht) ?_, hlim t ht⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity
  · intro s hs t ht hst
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have acM (r : ℝ) (hr : 0 < r) :=
      F.wn9 hC hm hst (hsub.trans hJ)
        (fun q hq => hcomplete q (hsub hq))
        (fun q hq => yZ q (hsub hq)) hS
        (fun q hq => hscalar q (hsub hq)) p hr
    have hshift := wob
      (C := (4 * ((m + 1 : ℕ) : ℝ) + 8 * S) * (t - s) + 1) (hlim s hs)
    apply le_of_tendsto_of_tendsto (hlim t ht) hshift
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_le_div_of_nonneg_right
      (by simpa only [add_assoc] using acM r hr) (pow_nonneg hr.le _)
end PoincareMT
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators Matrix.Norms.Elementwise
namespace PoincareMT.o7Z
open aw8 byw cgR aUD
  bI6 c1I jIb
  jH7 anS c88
  o7G jqJ
  dO1 amv
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qd M] [Qg M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
local notation "P" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
section v0G
variable {K : Type*} [Qb K] [CompactSpace K]
  (r p : ℕ) (hpr : 2 * p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
  (z : C(K, State d.awV))
  (ag1 : ∀ ab : d.agP,
    ContMDiff (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p (by omega) hp z ab))
def eRU
    (cQ : ∀ t : K,
      ‖d.aqv (2 * r + 1)
        (cSa d L r p (by omega) hp z ag1 t)
        (dSF d L r p (by omega) hp z ag1 t)‖ ≤
          cIZ d L r p hpr hp) (t : K) : RiemannianMetric n M :=
  (jJa d L r p hpr hp
    (cSa d L r p (by omega) hp z ag1 t)
    (dSF d L r p (by omega) hp z ag1 t) (cQ t)).metric
variable (cQ : ∀ t : K,
  ‖d.aqv (2 * r + 1)
    (cSa d L r p (by omega) hp z ag1 t)
    (dSF d L r p (by omega) hp z ag1 t)‖ ≤
      cIZ d L r p hpr hp)
theorem o70 (t : K) (x : M) (v w : Qf I x) :
    (eRU d L r p hpr hp z ag1 cQ t).inner x v w =
      g0.inner x v w + db7 d L r p (by omega) hp (z t) x v w := rfl
theorem v0H {t : K} (hz : z t = 0) :
    eRU d L r p hpr hp z ag1 cQ t = g0 := by
  have hinner : ∀ (x : M) (v w : Qf I x),
      (eRU d L r p hpr hp z ag1 cQ t).inner x v w = g0.inner x v w := by
    intro x v w
    rw [o70, hz, ← fjb]
    simp only [map_zero, add_zero]
  cases h1 : eRU d L r p hpr hp z ag1 cQ t
  cases h2 : g0
  simp only [Bundle.ContMDiffRiemannianMetric.mk.injEq]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simpa only [h1, h2] using hinner x v w
def jJb (base : M) (i j : Fin n) (x : M) : C(K, ℝ) :=
  ContinuousMap.const K (g0.inner x (oX base i x) (oX base j x)) +
    lAr d L r p (by omega) hp z base i j x
theorem v0I (base : M) (i j : Fin n) (x : M) (t : K) :
    jJb d L r p hpr hp z base i j x t =
      (eRU d L r p hpr hp z ag1 cQ t).inner x
        (oX base i x) (oX base j x) := by
  rw [jJb, ContinuousMap.add_apply, ContinuousMap.const_apply,
    vWo, o70]
include ag1 in
theorem v0J (base : M) (i j : Fin n) :
    Qi I 𝓘(ℝ, C(K, ℝ)) ∞ (jJb d L r p hpr hp z base i j)
      (chartAt E base).source := by
  letI : Bundle.RiemannianBundle (Qf I : M → Type _) := ⟨g0.toRiemannianMetric⟩
  have hbase : Qi I 𝓘(ℝ, ℝ) ∞
      (fun x => g0.inner x (oX base i x) (oX base j x))
      (chartAt E base).source :=
    (aXO base i).inner_bundle (aXO base j)
  exact ((ContinuousLinearMap.const ℝ K).contMDiff.comp_contMDiffOn hbase).add
    (vWp d L r p (by omega) hp z ag1 base i j)
end v0G
section v0K
def b6s (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] Qa ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
theorem v0L (i : Fin n) :
    b6s n (Pi.single i 1) = (PiLp.basisFun 2 ℝ (Fin n)) i := by
  rw [PiLp.basisFun_apply]
  rfl
def bF0 (base : M) (y : P) : M :=
  (extChartAt I base).symm (b6s n y)
def aNW (base : M) : Set P :=
  b6s n ⁻¹' (extChartAt I base).target
def cI7 (base x : M) : P :=
  (b6s n).symm (extChartAt I base x)
theorem jJc (base : M) : IsOpen (aNW (n := n) base) :=
  (isOpen_extChartAt_target base).preimage (b6s n).continuous
theorem jJd (base : M) {y : P} (hy : y ∈ aNW base) :
    bF0 base y ∈ (chartAt E base).source := by
  simpa only [bF0, extChartAt_source] using (extChartAt I base).map_target hy
theorem v0M (base : M) {x : M}
    (hx : x ∈ (chartAt E base).source) :
    cI7 (n := n) base x ∈ aNW (n := n) base := by
  change b6s n ((b6s n).symm (extChartAt I base x)) ∈
    (extChartAt I base).target
  rw [(b6s n).apply_symm_apply]
  exact (extChartAt I base).map_source (by simpa only [extChartAt_source] using hx)
theorem v0N (base : M) {x : M}
    (hx : x ∈ (chartAt E base).source) :
    bF0 (n := n) base (cI7 (n := n) base x) = x := by
  simp only [bF0, cI7, (b6s n).apply_symm_apply]
  exact (extChartAt I base).left_inv (by simpa only [extChartAt_source] using hx)
theorem v0O (base : M) :
    Qi 𝓘(ℝ, P) I ∞ (bF0 (n := n) base) (aNW (n := n) base) :=
  (contMDiffOn_extChartAt_symm base).comp (b6s n).contDiff.contMDiff.contMDiffOn
    (fun _ hy => hy)
theorem o71 (base : M) :
    Qi I 𝓘(ℝ, P) ∞ (cI7 (n := n) base) (chartAt E base).source :=
  (b6s n).symm.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
theorem v0P (base : M) :
    ∃ Omega : Set P, IsOpen Omega ∧ cI7 base base ∈ Omega ∧
      closure Omega ⊆ aNW base ∧ Qm (closure Omega) := by
  obtain ⟨Omega, hO, hmem, hsub, hcompact⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := cI7 base base))
      (jJc base)
      (singleton_subset_iff.mpr (v0M base (mem_chart_source E base)))
  exact ⟨Omega, hO, hmem (mem_singleton _), hsub, hcompact⟩
def bMi (g : RiemannianMetric n M) (base : M) (y : P) : Mat :=
  bTv g base (b6s n y)
theorem v0Q (g : RiemannianMetric n M) (base : M) :
    Qj ℝ ∞ (bMi g base) (aNW base) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact (il6 g base i j).comp
    (b6s n).contDiff.contDiffOn (fun _ hy => hy)
theorem o72 (g : RiemannianMetric n M) (base : M)
    {y : P} (hy : y ∈ aNW base) : (bMi g base y).PosDef :=
  lBo g base hy
theorem lBp {f : E → ℝ} {y : P}
    (hf : DifferentiableAt ℝ f (b6s n y)) (i : Fin n) :
    fderiv ℝ (fun q => f (b6s n q)) y (Pi.single i 1) =
      fderiv ℝ f (b6s n y) ((PiLp.basisFun 2 ℝ (Fin n)) i) := by
  have hderiv := (hf.hasFDerivAt.comp y (b6s n).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hderiv
  rw [hderiv]
  change fderiv ℝ f (b6s n y) (b6s n (Pi.single i 1)) = _
  rw [v0L]
theorem v0R (g : RiemannianMetric n M) (base : M)
    {y : P} (hy : y ∈ aNW base) (a i j : Fin n) :
    aWw [a] (fun q => bMi g base q i j) y =
      (aq6 g (oX base) (bF0 base y)).first a i j := by
  have hf := ((il6 g base i j).contDiffAt
    ((isOpen_extChartAt_target base).mem_nhds hy)).differentiableAt (by simp)
  change fderiv ℝ (fun q => bTv g base (b6s n q) i j)
    y (Pi.single a 1) = _
  rw [lBp hf,
    o73 g base (jJd base hy)]
  simp only [bF0, (extChartAt I base).right_inv hy]
theorem v0S (g : RiemannianMetric n M) (base : M)
    {y : P} (hy : y ∈ aNW base) (a b i j : Fin n) :
    aWw [a, b] (fun q => bMi g base q i j) y =
      (aq6 g (oX base) (bF0 base y)).second a b i j := by
  let f : E → ℝ := fun e => bTv g base e i j
  let df : E → ℝ := fun e => fderiv ℝ f e ((PiLp.basisFun 2 ℝ (Fin n)) b)
  have hf : Qj ℝ ∞ f (extChartAt I base).target :=
    il6 g base i j
  have hdf : Qj ℝ ∞ df (extChartAt I base).target :=
    (hf.fderiv_of_isOpen (isOpen_extChartAt_target base) (by simp)).clm_apply contDiffOn_const
  have heq : (fun q => fderiv ℝ (fun w => f (b6s n w)) q (Pi.single b 1)) =ᶠ[𝓝 y]
      (fun q => df (b6s n q)) := by
    filter_upwards [(jJc base).mem_nhds hy] with q hq
    exact lBp
      ((hf.contDiffAt ((isOpen_extChartAt_target base).mem_nhds hq)).differentiableAt (by simp)) b
  change fderiv ℝ (fun q => fderiv ℝ (fun w => f (b6s n w)) q
    (Pi.single b 1)) y (Pi.single a 1) = _
  rw [heq.fderiv_eq, lBp
    ((hdf.contDiffAt ((isOpen_extChartAt_target base).mem_nhds hy)).differentiableAt (by simp)) a,
    v0T g base (jJd base hy)]
  simp only [bF0, (extChartAt I base).right_inv hy, df, f]
end v0K
section v0U
variable {K : Type*} [Qb K] [CompactSpace K] [T2Space K]
def o74 (n : ℕ) : ((Fin n × Fin n) → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j =>
    ContinuousLinearMap.proj (i, j)))
def jJe (f : (Fin n × Fin n) → C(K, ℝ)) : C(K, Mat) :=
  (o74 n).compLeftContinuous ℝ K (dca f)
@[simp] theorem v0V (f : (Fin n × Fin n) → C(K, ℝ)) (t : K) (i j : Fin n) :
    jJe f t i j = f (i, j) t := by
  change dca f t (i, j) = _
  classical
  simp [dca, ContinuousLinearMap.single_apply]
theorem v0W {Omega : Set P} (f : (Fin n × Fin n) → P → C(K, ℝ))
    (hf : ∀ ab, Qj ℝ ∞ (f ab) Omega) :
    Qj ℝ ∞ (fun y => jJe (fun ab => f ab y)) Omega := by
  have azd : Qj ℝ ∞ (fun y => dca (fun ab => f ab y)) Omega := by
    simpa only [Function.comp_def] using
      (dca (M := K) (A := Fin n × Fin n)).contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr hf)
  simpa only [jJe, Function.comp_def] using
    ((o74 n).compLeftContinuous ℝ K).contDiff.comp_contDiffOn azd
def jJf (B G : C(K, Mat)) : C(K, Mat × Mat) :=
  (ContinuousLinearMap.inl ℝ Mat Mat).compLeftContinuous ℝ K B +
    (ContinuousLinearMap.inr ℝ Mat Mat).compLeftContinuous ℝ K G
@[simp] theorem v0X (B G : C(K, Mat)) (t : K) :
    jJf B G t = (B t, G t) := by
  simp [jJf]
theorem v0Y {Omega : Set P} {B G : P → C(K, Mat)}
    (hB : Qj ℝ ∞ B Omega) (hG : Qj ℝ ∞ G Omega) :
    Qj ℝ ∞ (fun y => jJf (B y) (G y)) Omega :=
  (((ContinuousLinearMap.inl ℝ Mat Mat).compLeftContinuous ℝ K).contDiff.comp_contDiffOn hB).add
    (((ContinuousLinearMap.inr ℝ Mat Mat).compLeftContinuous ℝ K).contDiff.comp_contDiffOn hG)
end v0U
section lBq
variable {K : Type*} [Qb K] [CompactSpace K] [T2Space K]
  (r p : ℕ) (hpr : 2 * p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
  (z : C(K, State d.awV))
  (ag1 : ∀ ab : d.agP,
    ContMDiff (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p (by omega) hp z ab))
  (cQ : ∀ t : K,
    ‖d.aqv (2 * r + 1)
      (cSa d L r p (by omega) hp z ag1 t)
      (dSF d L r p (by omega) hp z ag1 t)‖ ≤
        cIZ d L r p hpr hp)
def jJg (base : M) (y : P) : C(K, Mat) :=
  jJe (fun ab => jJb d L r p hpr hp z base ab.1 ab.2 (bF0 base y))
theorem v0Z (base : M) (y : P) (t : K) :
    jJg d L r p hpr hp z base y t =
      bMi (eRU d L r p hpr hp z ag1 cQ t) base y := by
  ext i j
  rw [jJg, v0V,
    v0I d L r p hpr hp z ag1 cQ]
  rfl
include ag1 in
theorem v00 (base : M) :
    Qj ℝ ∞ (jJg d L r p hpr hp z base) (aNW base) := by
  apply v0W
  intro ab
  exact ((v0J d L r p hpr hp z ag1 base ab.1 ab.2).comp
    (v0O base) (fun _ hy => jJd base hy)).contDiffOn
def jJh (base : M) (y : P) : C(K, Mat × Mat) :=
  jJf (ContinuousMap.const K (bMi g0 base y))
    (jJg d L r p hpr hp z base y)
theorem v01 (base : M) (y : P) (t : K) :
    jJh d L r p hpr hp z base y t =
      (bMi g0 base y,
        bMi (eRU d L r p hpr hp z ag1 cQ t) base y) := by
  rw [jJh, v0X, ContinuousMap.const_apply,
    v0Z d L r p hpr hp z ag1 cQ]
include ag1 in
theorem v02 (base : M) :
    Qj ℝ ∞ (jJh d L r p hpr hp z base) (aNW base) := by
  let A : Mat →L[ℝ] C(K, Mat) := ContinuousLinearMap.const ℝ K
  have hA (v : Mat) : A v = ContinuousMap.const K v := rfl
  have hbase : Qj ℝ ∞
      (fun y => ContinuousMap.const K (bMi g0 base y))
      (aNW base) := by
    simpa only [Function.comp_def, hA] using
      A.contDiff.comp_contDiffOn (v0Q g0 base)
  exact v0Y hbase
    (v00 d L r p hpr hp z ag1 base)
end lBq
section v03
variable {K : Type*} [Qb K] [CompactSpace K]
def fju (b : Bool) : (Mat × Mat) →L[ℝ] Mat :=
  if b then ContinuousLinearMap.snd ℝ Mat Mat else ContinuousLinearMap.fst ℝ Mat Mat
def fRU (b : Bool) (i j : Fin n) : (Mat × Mat) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp (fju b))
def d9W (b : Bool) (Q : aTB (Fin n) 2 → Mat × Mat) : aSg (n := n) :=
  (fju b (Q (aui [] (by simp))),
    (fun a => fju b (Q (aui [a] (by simp)))),
    fun a b' => fju b (Q (aui [a, b'] (by simp))))
def cSj (Q : aTB (Fin n) 2 → Mat × Mat) :
    aSg (n := n) × aSg (n := n) :=
  (d9W false Q, d9W true Q)
theorem o75 (b : Bool) : ContDiff ℝ ∞ (d9W (n := n) b) := by
  unfold d9W
  fun_prop
theorem jJi : ContDiff ℝ ∞ (cSj (n := n)) :=
  (o75 false).prodMk (o75 true)
def jJj (k : ℕ) :
    (aTB (Fin n) k → C(K, Mat × Mat)) →L[ℝ] C(K, aTB (Fin n) k → Mat × Mat) := by
  classical
  exact ∑ w : aTB (Fin n) k,
    ((ContinuousLinearMap.single ℝ (fun _ : aTB (Fin n) k => Mat × Mat) w).compLeftContinuous
      ℝ K).comp (ContinuousLinearMap.proj w)
@[simp] theorem v04 (k : ℕ) (Q : aTB (Fin n) k → C(K, Mat × Mat))
    (t : K) (w : aTB (Fin n) k) : jJj k Q t w = Q w t := by
  classical
  simp [jJj, ContinuousLinearMap.single_apply]
def bXr (U : P → C(K, Mat × Mat)) (y : P) :
    C(K, aTB (Fin n) 2 → Mat × Mat) :=
  jJj 2 (fun w => aWw (List.ofFn w.2) U y)
theorem il7 (U : P → C(K, Mat × Mat)) (y : P) (t : K) :
    bXr U y t = bC5 2 (fun w => aWw w U y t) := by
  funext w
  exact v04 2 _ t w
theorem o76 {Omega : Set P} (aoV : IsOpen Omega)
    {U : P → C(K, Mat × Mat)} (hU : Qj ℝ ∞ U Omega) :
    Qj ℝ ∞ (bXr U) Omega := by
  exact (jJj (n := n) (K := K) 2).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr (fun w : aTB (Fin n) 2 =>
      gB7 aoV hU (List.ofFn w.2)))
theorem o77 (base : M) (U : P → C(K, Mat × Mat))
    (hU : Qj ℝ ∞ U (aNW base)) (b : Bool) (g : K → RiemannianMetric n M)
    (hvalue : ∀ y t, fju b (U y t) = bMi (g t) base y)
    {y : P} (hy : y ∈ aNW base) (t : K) :
    bXq (d9W b (bXr U y t)) =
      aq6 (g t) (oX base) (bF0 base y) := by
  have c1Q (w : List (Fin n)) (i j : Fin n) :
      fRU b i j (aWw w U y t) =
        aWw w (fun q => bMi (g t) base q i j) y := by
    let A : C(K, Mat × Mat) →L[ℝ] ℝ := (fRU b i j).comp (ContinuousMap.evalCLM ℝ t)
    have heq : (fun q => A (U q)) = (fun q => bMi (g t) base q i j) := by
      funext q
      exact congrFun (congrFun (hvalue q t) i) j
    rw [← heq]
    exact (jIY A (jJc base) hU w hy).symm
  have hv : (bXq (d9W b (bXr U y t))).value =
      (aq6 (g t) (oX base) (bF0 base y)).value := by
    change fju b (bXr U y t (aui [] (by simp))) = _
    rw [il7]
    simpa only [bC5, cgT, aWw, bMi,
      bTv, bF0, aq6] using hvalue y t
  have hf : (bXq (d9W b (bXr U y t))).first =
      (aq6 (g t) (oX base) (bF0 base y)).first := by
    funext a i j
    change fRU b i j (bXr U y t (aui [a] (by simp))) = _
    rw [il7]
    simp only [bC5, cgT]
    exact (c1Q [a] i j).trans (v0R (g t) base hy a i j)
  have hs : (bXq (d9W b (bXr U y t))).second =
      (aq6 (g t) (oX base) (bF0 base y)).second := by
    funext a b' i j
    change fRU b i j (bXr U y t (aui [a, b'] (by simp))) = _
    rw [il7]
    simp only [bC5, cgT]
    exact (c1Q [a, b'] i j).trans (v0S (g t) base hy a b' i j)
  cases h1 : bXq (d9W b (bXr U y t))
  cases h2 : aq6 (g t) (oX base) (bF0 base y)
  simp_all only [boS.mk.injEq]
end v03
section v05
variable {K : Type*} [Qb K] [CompactSpace K]
def o78 (bfU : C(aSg (n := n) × aSg (n := n), Mat)) :
    (P × (aTB (Fin n) 2 → Mat × Mat)) → Mat × Mat :=
  fun q => (0, bfU (cSj q.2))
theorem v06 (bfU : C(aSg (n := n) × aSg (n := n), Mat))
    (euX : ContDiff ℝ ∞ bfU) : ContDiff ℝ ∞ (o78 bfU) :=
  contDiff_const.prodMk (euX.comp (jJi.comp contDiff_snd))
def af8 (bfU : C(aSg (n := n) × aSg (n := n), Mat)) :
    C(aTB (Fin n) 2 → Mat × Mat, Mat × Mat) :=
  ⟨fun Q => (0, bfU (cSj Q)),
    continuous_const.prodMk (bfU.continuous.comp jJi.continuous)⟩
def il8 (bfU : C(aSg (n := n) × aSg (n := n), Mat))
    (U : P → C(K, Mat × Mat)) (y : P) : C(K, Mat × Mat) :=
  (af8 bfU).comp (bXr U y)
theorem v07 (bfU : C(aSg (n := n) × aSg (n := n), Mat))
    (U : P → C(K, Mat × Mat)) (y : P) (t : K) :
    il8 bfU U y t =
      o78 bfU (y, bC5 2 (fun w => aWw w U y t)) := by
  change (0, bfU (cSj (bXr U y t))) = _
  rw [il7]
  rfl
theorem v08
    (bfU : C(aSg (n := n) × aSg (n := n), Mat))
    (euX : ContDiff ℝ ∞ bfU) {Omega : Set P} (aoV : IsOpen Omega)
    {U : P → C(K, Mat × Mat)} (hU : Qj ℝ ∞ U Omega) :
    Qj ℝ ∞ (il8 bfU U) Omega :=
  (gCb K (af8 bfU)
    (contDiff_const.prodMk (euX.comp jJi))).comp_contDiffOn
      (o76 aoV hU)
theorem v09 (base : M) (U : P → C(K, Mat × Mat))
    (hU : Qj ℝ ∞ U (aNW base)) (g : K → RiemannianMetric n M)
    (hvalue : ∀ y t, U y t =
      (bMi g0 base y, bMi (g t) base y))
    {Omega : Set P} (hclosure : closure Omega ⊆ aNW base)
    (hcompact : Qm (closure Omega)) :
    ∃ bfU : C(aSg (n := n) × aSg (n := n), Mat),
      ContDiff ℝ ∞ bfU ∧ ∀ y ∈ closure Omega, ∀ t : K,
        bfU (cSj (bXr U y t)) =
          d9R (bXq (cSj (bXr U y t)).1)
            (cSj (bXr U y t)).2 := by
  let J : K × P → aSg (n := n) × aSg (n := n) :=
    fun q => cSj (bXr U q.2 q.1)
  let S : Set (aSg (n := n) × aSg (n := n)) :=
    J '' (univ ×ˢ closure Omega)
  have hj : Ql J (univ ×ˢ closure Omega) :=
    jJi.continuous.comp_continuousOn
      (continuous_eval.comp_continuousOn
        ((((o76 (jJc base) hU).continuousOn).comp
          continuous_snd.continuousOn (fun q hq => hclosure hq.2)).prodMk
            continuous_fst.continuousOn))
  have hS : Qm S := (isCompact_univ.prod hcompact).image_of_continuousOn hj
  let V : Set (aSg (n := n) × aSg (n := n)) :=
    {q | q.1.1.det ≠ 0 ∧ q.2.1.det ≠ 0}
  have hV : IsOpen V :=
    (isOpen_ne_fun continuous_fst.fst.matrix_det continuous_const).inter
      (isOpen_ne_fun continuous_snd.fst.matrix_det continuous_const)
  have hSV : S ⊆ V := by
    rintro _ ⟨⟨t, y⟩, hy, rfl⟩
    have heq : J (t, y) = cSj (bC5 2 (fun w => aWw w U y t)) := by
      dsimp only [J]
      rw [il7]
    rw [heq]
    change (fju false (U y t)).det ≠ 0 ∧ (fju true (U y t)).det ≠ 0
    rw [hvalue]
    exact ⟨ne_of_gt (o72 g0 base (hclosure hy.2)).det_pos,
      ne_of_gt (o72 (g t) base (hclosure hy.2)).det_pos⟩
  obtain ⟨bfU, euX, O, hO, hSO, hEq⟩ :=
    do3 hS hV hSV
      (fun q => d9R (bXq q.1) q.2)
      (fun q hq => v1a q hq.1 hq.2)
  refine ⟨bfU, euX, ?_⟩
  intro y hy t
  exact hEq (hSO ⟨(t, y), ⟨mem_univ t, hy⟩, rfl⟩)
theorem v1b (base : M) (U : P → C(K, Mat × Mat))
    (hU : Qj ℝ ∞ U (aNW base)) (g : K → RiemannianMetric n M)
    (hvalue : ∀ y t, U y t =
      (bMi g0 base y, bMi (g t) base y))
    (bfU : C(aSg (n := n) × aSg (n := n), Mat))
    {y : P} (hy : y ∈ aNW base) (t : K)
    (hext : bfU (cSj (bXr U y t)) =
      d9R (bXq (cSj (bXr U y t)).1)
        (cSj (bXr U y t)).2) :
    il8 bfU U y t = (0, fun i j =>
      cuq.db6 g0 (g t) (bF0 base y)
        (oX base i (bF0 base y)) (oX base j (bF0 base y))) := by
  have hB := o77 base U hU false (fun _ => g0)
    (fun q s => by rw [hvalue]; rfl) hy t
  have hG := o77 base U hU true g
    (fun q s => by rw [hvalue]; rfl) hy t
  change (0, bfU (cSj (bXr U y t))) = (0, _)
  refine Prod.ext rfl ?_
  funext i j
  change bfU (cSj (bXr U y t)) i j = _
  rw [hext]
  change bXp
    (bXq (d9W false (bXr U y t)))
    (bXq (d9W true (bXr U y t))) i j = _
  rw [hB, hG]
  exact lAR
    (cuq.connection (g t)) (cuq.connection g0)
    base (jJd base hy) i j
end v05
section v1c
variable {T : ℝ} (hT : 0 < T)
private theorem v1d
    {Z : Type*} [Qx Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (U S : C(Icc (0 : ℝ) T, Z))
    (hd : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      Qo (IccExtend hT.le U) (S ⟨t, ht⟩) (Icc (0 : ℝ) T) t) :
    U = ContinuousMap.const _ (U ⟨0, by simp [hT.le]⟩) + dC8 hT.le S := by
  ext t
  have hu : Qv (IccExtend hT.le U) := U.continuous.comp continuous_projIcc
  have hs : Qv (IccExtend hT.le S) := S.continuous.comp continuous_projIcc
  have hd' : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ),
      Qw (IccExtend hT.le U) (IccExtend hT.le S s) s := by
    intro s hs0
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs0.1.le, hs0.2.le.trans t.2.2⟩
    rw [IccExtend_of_mem hT.le S hsT]
    exact (hd s hsT).hasDerivAt (Icc_mem_nhds hs0.1 (hs0.2.trans_le t.2.2))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 hu.continuousOn hd'
    (hs.intervalIntegrable 0 t)
  rw [IccExtend_of_mem hT.le U t.2, IccExtend_of_mem hT.le U (by simp [hT.le])] at hint
  change U t = U ⟨0, by simp [hT.le]⟩ + ∫ s in (0 : ℝ)..t, IccExtend hT.le S s
  rw [hint]
  abel
theorem v1e (base : M)
    (U : P → C(Icc (0 : ℝ) T, Mat × Mat))
    (hU : Qj ℝ ∞ U (aNW base)) (g : ℝ → RiemannianMetric n M)
    (hvalue : ∀ y (t : Icc (0 : ℝ) T), U y t =
      (bMi g0 base y, bMi (g t) base y))
    (heq : ∀ t, t ∈ Icc (0 : ℝ) T → ∀ x (v w : Qf I x),
      Qo (fun s => (g s).inner x v w)
        (cuq.db6 g0 (g t) x v w) (Icc (0 : ℝ) T) t)
    (bfU : C(aSg (n := n) × aSg (n := n), Mat))
    {y : P} (hy : y ∈ aNW base) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
    (hext : bfU (cSj (bXr U y ⟨t, ht⟩)) =
      d9R (bXq (cSj (bXr U y ⟨t, ht⟩)).1)
        (cSj (bXr U y ⟨t, ht⟩)).2) :
    Qo (IccExtend hT.le (U y))
      (il8 bfU U y ⟨t, ht⟩) (Icc (0 : ℝ) T) t := by
  rw [v1b base U hU (fun a => g a) hvalue bfU hy ⟨t, ht⟩ hext]
  have hB : Qo (fun s => (IccExtend hT.le (U y) s).1) (0 : Mat)
      (Icc (0 : ℝ) T) t := by
    have he : (fun s => (IccExtend hT.le (U y) s).1) =
        (fun _ : ℝ => bMi g0 base y) := by
      funext s
      exact congrArg Prod.fst (hvalue y (projIcc 0 T hT.le s))
    rw [he]
    exact hasDerivWithinAt_const _ _ _
  have hG : Qo (fun s => (IccExtend hT.le (U y) s).2)
      (fun i j => cuq.db6 g0 (g t) (bF0 base y)
        (oX base i (bF0 base y)) (oX base j (bF0 base y)))
      (Icc (0 : ℝ) T) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    apply hasDerivWithinAt_pi.mpr
    intro j
    apply (heq t ht (bF0 base y) (oX base i (bF0 base y))
      (oX base j (bF0 base y))).congr_of_mem _ ht
    intro s hs
    rw [IccExtend_of_mem hT.le (U y) hs, hvalue]
    rfl
  exact hB.prodMk hG
include hT in
theorem v1f (base : M)
    (U : P → C(Icc (0 : ℝ) T, Mat × Mat))
    (hU : Qj ℝ ∞ U (aNW base)) (g : ℝ → RiemannianMetric n M)
    (hvalue : ∀ y (t : Icc (0 : ℝ) T), U y t =
      (bMi g0 base y, bMi (g t) base y))
    (heq : ∀ t, t ∈ Icc (0 : ℝ) T → ∀ x (v w : Qf I x),
      Qo (fun s => (g s).inner x v w)
        (cuq.db6 g0 (g t) x v w) (Icc (0 : ℝ) T) t) :
    ∃ Omega : Set P, IsOpen Omega ∧ cI7 base base ∈ Omega ∧
      Omega ⊆ aNW base ∧
      Qj ℝ ∞ (fun q : ℝ × P => bMi (g q.1) base q.2)
        (Icc (0 : ℝ) T ×ˢ Omega) := by
  obtain ⟨Omega, aoV, hmem, hclosure, hcompact⟩ := v0P (n := n) base
  have hsub : Omega ⊆ aNW base := subset_closure.trans hclosure
  obtain ⟨bfU, euX, hext⟩ := v09 base U hU (fun t => g t)
    hvalue hclosure hcompact
  let S := il8 bfU U
  let initial : P → Mat × Mat := fun y => U y ⟨0, by simp [hT.le]⟩
  have hS : Qj ℝ ∞ S Omega :=
    v08 bfU euX aoV (hU.mono hsub)
  have z5 : Qj ℝ ∞ initial Omega :=
    (ContinuousMap.evalCLM ℝ (M := Mat × Mat)
      (⟨0, by simp [hT.le]⟩ : Icc (0 : ℝ) T)).contDiff.comp_contDiffOn (hU.mono hsub)
  have hint : ∀ y ∈ Omega, U y = ContinuousMap.const _ (initial y) + dC8 hT.le (S y) := by
    intro y hy
    apply v1d hT
    intro t ht
    exact v1e hT base U hU g hvalue heq bfU (hsub hy) t ht
      (hext y (subset_closure hy) ⟨t, ht⟩)
  have aox := vZV hT.le (v06 bfU euX)
    hT aoV U S initial (hU.mono hsub) hS z5 hint
      (fun y _ t => v07 bfU U y t)
  refine ⟨Omega, aoV, hmem, hsub, ?_⟩
  apply aox.snd.congr
  intro q hq
  rw [hvalue]
  rw [projIcc_of_mem hT.le hq.1]
end v1c
section v1g
theorem o79 (base : M)
    (V : akQ (n := n) (M := M)) {x : M} (hx : x ∈ (chartAt E base).source) :
    (∑ i, dC9 base V x i • oX base i x) = V x := by
  let e := doV base x hx
  have he : e (V x) = dC9 base V x := by
    change (doV base x hx : TangentSpace I x →L[ℝ] E) (V x) = _
    rw [gBG]
    rfl
  have hb (i : Fin n) : e (oX base i x) = (PiLp.basisFun 2 ℝ (Fin n)) i := by
    rw [bMh base x hx]
    change e (e.symm ((PiLp.basisFun 2 ℝ (Fin n)) i)) = _
    exact e.apply_symm_apply _
  apply e.injective
  simp only [map_sum, map_smul, hb]
  rw [← he]
  simpa only [PiLp.basisFun_repr] using (PiLp.basisFun 2 ℝ (Fin n)).sum_repr (e (V x))
theorem o8a (base : M)
    (V : akQ (n := n) (M := M)) (i : Fin n) :
    Qi I 𝓘(ℝ, ℝ) ∞ (fun x => dC9 base V x i)
      (chartAt E base).source := by
  let A : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (b6s n).symm.toContinuousLinearMap
  exact A.contMDiff.comp_contMDiffOn (o8b base V)
theorem v1h (g : RiemannianMetric n M) (base : M)
    (V W : akQ (n := n) (M := M)) {x : M} (hx : x ∈ (chartAt E base).source) :
    g.inner x (V x) (W x) = ∑ i : Fin n, ∑ j : Fin n,
      (dC9 base V x i * dC9 base W x j) *
        g.inner x (oX base i x) (oX base j x) := by
  have hV := o79 base V hx
  have hW := o79 base W hx
  conv_lhs => rw [← hV, ← hW]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem v1i {J : Set ℝ}
    (g : ℝ → RiemannianMetric n M)
    (hlocal : ∀ base : M, ∃ Omega : Set P, IsOpen Omega ∧ cI7 base base ∈ Omega ∧
      Omega ⊆ aNW base ∧
      Qj ℝ ∞ (fun q : ℝ × P => bMi (g q.1) base q.2)
        (J ×ˢ Omega))
    (V W : akQ (n := n) (M := M)) :
    Qi (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (g q.1).inner q.2 (V q.2) (W q.2)) (J ×ˢ univ) := by
  intro q hq
  let base := q.2
  obtain ⟨Omega, aoV, hbase, hsub, l7⟩ := hlocal base
  let A : Set M := (chartAt E base).source ∩ cI7 base ⁻¹' Omega
  have hx : base ∈ (chartAt E base).source := mem_chart_source E base
  have jU := (o71 base).contMDiffAt
    ((chartAt E base).open_source.mem_nhds hx)
  have hA : A ∈ 𝓝 base := inter_mem ((chartAt E base).open_source.mem_nhds hx)
    (jU.continuousAt.preimage_mem_nhds (aoV.mem_nhds hbase))
  have cQ : J ×ˢ A ∈ 𝓝[J ×ˢ univ] q := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds hA)]
      with a ha haA
    exact ⟨ha.1, haA⟩
  have hmap : Qi (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × P) ∞
      (fun a : ℝ × M => (a.1, cI7 base a.2)) (J ×ˢ A) :=
    contMDiffOn_fst.prodMk_space
      ((o71 base).comp contMDiffOn_snd (fun _ ha => ha.2.1))
  have dbG : Qi (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Mat) ∞
      (fun a : ℝ × M => bMi (g a.1) base (cI7 base a.2))
      (J ×ˢ A) :=
    l7.contMDiffOn.comp hmap (fun _ ha => ⟨ha.1, ha.2.2⟩)
  have hsum : Qi (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun a : ℝ × M => ∑ i : Fin n, ∑ j : Fin n,
        (dC9 base V a.2 i * dC9 base W a.2 j) *
          bMi (g a.1) base (cI7 base a.2) i j) (J ×ˢ A) :=
    contMDiffOn_finsetSum (fun i _ => contMDiffOn_finsetSum (fun j _ =>
      (((o8a base V i).comp contMDiffOn_snd
        (fun _ ha => ha.2.1)).mul
        ((o8a base W j).comp contMDiffOn_snd
          (fun _ ha => ha.2.1))).mul
            (contMDiffOn_pi_space.mp (contMDiffOn_pi_space.mp dbG i) j)))
  have heq : EqOn (fun a : ℝ × M => (g a.1).inner a.2 (V a.2) (W a.2))
      (fun a : ℝ × M => ∑ i : Fin n, ∑ j : Fin n,
        (dC9 base V a.2 i * dC9 base W a.2 j) *
          bMi (g a.1) base (cI7 base a.2) i j) (J ×ˢ A) := by
    intro a ha
    have hpoint := v0N base ha.2.1
    change (g a.1).inner a.2 (V a.2) (W a.2) =
      ∑ i : Fin n, ∑ j : Fin n,
        (dC9 base V a.2 i * dC9 base W a.2 j) *
          (g a.1).inner (bF0 base (cI7 base a.2))
            (oX base i (bF0 base (cI7 base a.2)))
            (oX base j (bF0 base (cI7 base a.2)))
    rw [hpoint]
    exact v1h (g a.1) base V W ha.2.1
  exact ((hsum.congr heq) q ⟨hq.1, hx, hbase⟩).mono_of_mem_nhdsWithin cQ
theorem v1j {A : Type*} [Fintype A]
    (background : RiemannianMetric n M) (F : A → akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qf I x),
      (∑ a, background.inner x (F a x) v • F a x) = v) {J : Set ℝ}
    (g : ℝ → RiemannianMetric n M)
    (hlocal : ∀ base : M, ∃ Omega : Set P, IsOpen Omega ∧ cI7 base base ∈ Omega ∧
      Omega ⊆ aNW base ∧
      Qj ℝ ∞ (fun q : ℝ × P => bMi (g q.1) base q.2)
        (J ×ˢ Omega)) : RiemannianMetric.ahF g J := by
  let C : ℝ × M → Coefficients A := fun q => probes F (cIX (g q.1)) q.2
  have hC : ∀ ab : A × A,
      Qi (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q => C q ab) (J ×ˢ univ) :=
    fun ab => v1i g hlocal (F ab.1) (F ab.2)
  have aWj := v1k background F C hC
  have heq (q : ℝ × M) : c1N background F q.2 (C q) = (g q.1).inner q.2 :=
    ilp background F hF (cIX (g q.1)) q.2
  simpa only [RiemannianMetric.ahF, heq] using aWj
end v1g
include d in
theorem v1l {J : Set ℝ}
    (g : ℝ → RiemannianMetric n M)
    (hlocal : ∀ base : M, ∃ Omega : Set P, IsOpen Omega ∧ cI7 base base ∈ Omega ∧
      Omega ⊆ aNW base ∧
      Qj ℝ ∞ (fun q : ℝ × P => bMi (g q.1) base q.2)
        (J ×ˢ Omega)) : RiemannianMetric.ahF g J :=
  v1j g0 d.fields d.bXm g hlocal
section v1m
variable {T : ℝ} (hT : 0 < T)
  (r p : ℕ) (hpr : 2 * p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
  (z : C(Icc (0 : ℝ) T, State d.awV))
  (ag1 : ∀ ab : d.agP,
    ContMDiff (𝓡 n) 𝓘(ℝ, C(Icc (0 : ℝ) T, ℝ)) ∞ (b1K d L r p (by omega) hp z ab))
  (cQ : ∀ t : Icc (0 : ℝ) T,
    ‖d.aqv (2 * r + 1)
      (cSa d L r p (by omega) hp z ag1 t)
      (dSF d L r p (by omega) hp z ag1 t)‖ ≤
        cIZ d L r p hpr hp)
include hT in
theorem v1n (g : ℝ → RiemannianMetric n M)
    (d7 : ∀ (t : Icc (0 : ℝ) T) (x : M) (v w : Qf I x),
      (g t).inner x v w =
        (eRU d L r p hpr hp z ag1 cQ t).inner x v w)
    (heq : ∀ t, t ∈ Icc (0 : ℝ) T → ∀ x (v w : Qf I x),
      Qo (fun s => (g s).inner x v w)
        (cuq.db6 g0 (g t) x v w) (Icc (0 : ℝ) T) t) :
    RiemannianMetric.ahF g (Icc (0 : ℝ) T) := by
  apply v1l d g
  intro base
  apply v1f hT base
    (jJh d L r p hpr hp z base)
    (v02 d L r p hpr hp z ag1 base) g _ heq
  intro y t
  rw [v01 d L r p hpr hp z ag1 cQ]
  refine Prod.ext rfl ?_
  ext i j
  exact (d7 t (bF0 base y) (oX base i (bF0 base y))
    (oX base j (bF0 base y))).symm
end v1m
end PoincareMT.o7Z
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.kZg
open amv cfq grQ
section vVi
variable {iota : Type*} [Countable iota] {T : ℝ} (lambda : iota → NNReal)
def dOU (PB PH : State iota →L[ℝ] State iota) :
    State iota →L[ℝ] State iota :=
  (bqo lambda).comp PH - PB.comp (bqo lambda)
def dlX (hT : 0 ≤ T) (PB PH : State iota →L[ℝ] State iota)
    (F : aiB iota T) : aiB iota T :=
  PB.compLpL 2 (aeL T) F +
    (dOU lambda PB PH).compLpL 2 (aeL T)
      (awD hT lambda F)
theorem jH4 (hT : 0 ≤ T) (PB PH : State iota →L[ℝ] State iota)
    (F : aiB iota T) :
    dlX lambda hT PB PH F =ᵐ[aeL T] fun t =>
      PB (F t) + bqo lambda (PH (awD hT lambda F t)) -
        PB (bqo lambda (awD hT lambda F t)) := by
  filter_upwards [PB.coeFn_compLpL F,
    (dOU lambda PB PH).coeFn_compLpL (awD hT lambda F),
    Lp.coeFn_add (PB.compLpL 2 (aeL T) F)
      ((dOU lambda PB PH).compLpL 2 (aeL T)
        (awD hT lambda F))] with t hP hC hadd
  change (PB.compLpL 2 (aeL T) F +
    (dOU lambda PB PH).compLpL 2 (aeL T)
      (awD hT lambda F)) t = _
  rw [hadd, Pi.add_apply, hP, hC]
  change PB (F t) + (bqo lambda (PH (awD hT lambda F t)) -
    PB (bqo lambda (awD hT lambda F t))) = _
  abel
theorem o50 (x : State iota) (i : iota) :
    bqo lambda x i = (lambda i : ℝ) * aIe lambda 2 x i := by
  rw [o51, c80, gBv]
  simp only [div_eq_mul_inv, mul_assoc]
theorem vVj (hT : 0 ≤ T) (F : aiB iota T) :
    (fun t => bqo lambda (awD hT lambda F t)) =ᵐ[aeL T]
      bsP lambda F := by
  filter_upwards [ilf hT lambda F,
    dOV hT (Lp.memLp F) lambda] with t aWj hgen
  apply lp.ext
  funext i
  rw [o50, aWj, hgen i]
theorem vVk (hT : 0 ≤ T)
    (PB PH : State iota →L[ℝ] State iota)
    (lV : ∀ z, PB (aIe lambda 2 z) = aIe lambda 2 (PH z))
    (F : aiB iota T) :
    ∀ᵐ t ∂aeL T, ∀ i,
      a2M lambda (dlX lambda hT PB PH F) t i -
        PB (a2M lambda F t) i =
      -(lambda i : ℝ) * (aD0 lambda (dlX lambda hT PB PH F) t i -
        PB (aD0 lambda F t) i) := by
  let G := dlX lambda hT PB PH F
  filter_upwards [jH4 lambda hT PB PH F,
    vVj lambda hT F, ilf hT lambda F,
    dOB hT (Lp.memLp F) lambda,
    dOB hT (Lp.memLp G) lambda,
    dOV hT (Lp.memLp G) lambda]
      with t ayH tW aWj hD hDG hGG
  have hlV : G t = PB (a2M lambda F t) +
      bqo lambda (PH (awD hT lambda F t)) := by
    change G t = _ at ayH
    rw [tW, ← hD, map_add] at ayH
    exact ayH.trans (by abel)
  have hdiff : a2M lambda G t - PB (a2M lambda F t) =
      bqo lambda (PH (awD hT lambda F t)) - bsP lambda G t := by
    rw [eq_sub_of_add_eq hDG, hlV]
    abel
  intro i
  have hscalar := congrArg (fun z : State iota => z i) hdiff
  change a2M lambda G t i - PB (a2M lambda F t) i =
    bqo lambda (PH (awD hT lambda F t)) i -
      bsP lambda G t i at hscalar
  rw [o50, ← lV, aWj, hGG i] at hscalar
  exact hscalar.trans (by ring)
private theorem o52 (hT : 0 ≤ T)
    (F : aiB iota T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Qs (a2M lambda F) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (hU5 hT (Lp.memLp F) lambda)).mono_set
      (Ioc_subset_Ioc le_rfl ht.2)
private theorem vVl {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : Ql f (Icc (0 : ℝ) T)) (c : ℝ)
    (hint : ∀ t ∈ Icc (0 : ℝ) T, f t = ∫ s in (0 : ℝ)..t, c * f s) :
    ∀ t ∈ Icc (0 : ℝ) T, f t = 0 := by
  have hsrc : Ql (fun t => c * f t) (Icc (0 : ℝ) T) :=
    continuousOn_const.mul hf
  have vVm : ∀ t ∈ Icc (0 : ℝ) T,
      f t = dC0 (0 : ℝ) (fun s => c * f s) t := by
    simpa only [dC0, zero_add] using hint
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf
  · intro t ht
    have hd := (ilg (x₀ := (0 : ℝ)) hsrc
      (Ico_subset_Icc_self ht)).congr_of_mem vVm (Ico_subset_Icc_self ht)
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · simpa only [intervalIntegral.integral_same] using hint 0 ⟨le_rfl, hT⟩
  · intro t _
    exact le_of_eq (norm_mul c (f t))
theorem vVn (hT : 0 ≤ T)
    (PB PH : State iota →L[ℝ] State iota)
    (lV : ∀ z, PB (aIe lambda 2 z) = aIe lambda 2 (PH z))
    (F : aiB iota T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (i : iota) :
    aD0 lambda (dlX lambda hT PB PH F) t i -
        PB (aD0 lambda F t) i =
      ∫ s in (0 : ℝ)..t, -(lambda i : ℝ) *
        (aD0 lambda (dlX lambda hT PB PH F) s i -
          PB (aD0 lambda F s) i) := by
  let G := dlX lambda hT PB PH F
  let ev : State iota →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : iota => ℝ) 2 i
  have hDF := o52 lambda hT F ht
  have hDG := o52 lambda hT G ht
  have lAg : Qs (fun s => PB (a2M lambda F s) i) volume 0 t :=
    ⟨(ev.comp PB).integrable_comp hDF.1, (ev.comp PB).integrable_comp hDF.2⟩
  have vVo : Qs (fun s => a2M lambda G s i) volume 0 t :=
    ⟨ev.integrable_comp hDG.1, ev.integrable_comp hDG.2⟩
  have bzV : PB (aD0 lambda F t) i =
      ∫ s in (0 : ℝ)..t, PB (a2M lambda F s) i :=
    ((ev.comp PB).intervalIntegral_comp_comm hDF).symm
  have bOM : aD0 lambda G t i =
      ∫ s in (0 : ℝ)..t, a2M lambda G s i :=
    (ev.intervalIntegral_comp_comm hDG).symm
  rw [bOM, bzV, ← intervalIntegral.integral_sub vVo lAg]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc le_rfl ht.2) (vVk lambda hT PB PH lV F)]
      with s hs
  exact hs i
theorem kZj (hT : 0 ≤ T)
    (PB PH : State iota →L[ℝ] State iota)
    (lV : ∀ z, PB (aIe lambda 2 z) = aIe lambda 2 (PH z))
    (F : aiB iota T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    aD0 lambda (dlX lambda hT PB PH F) t =
      PB (aD0 lambda F t) := by
  let G := dlX lambda hT PB PH F
  have hF := grX hT (Lp.memLp F) lambda
  have hG := grX hT (Lp.memLp G) lambda
  apply lp.ext
  funext i
  let ev : State iota →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : iota => ℝ) 2 i
  have hw : Ql (fun s => aD0 lambda G s i -
      PB (aD0 lambda F s) i) (Icc (0 : ℝ) T) :=
    (ev.continuous.comp_continuousOn hG).sub
      ((ev.comp PB).continuous.comp_continuousOn hF)
  exact sub_eq_zero.mp (vVl hT hw (-(lambda i : ℝ))
    (fun s hs => vVn lambda hT PB PH lV F hs i) t ht)
theorem ohv (hT : 0 ≤ T)
    (PB PH : State iota →L[ℝ] State iota)
    (lV : ∀ z, PB (aIe lambda 2 z) = aIe lambda 2 (PH z))
    (F : aiB iota T) :
    awD hT lambda (dlX lambda hT PB PH F) =ᵐ[aeL T]
      fun t => PH (awD hT lambda F t) := by
  filter_upwards [ilf hT lambda (dlX lambda hT PB PH F),
    ilf hT lambda F, ae_restrict_mem measurableSet_Ioc]
      with t hnew hold ht
  apply fRo lambda 2
  rw [hnew, ← lV, hold]
  exact kZj lambda hT PB PH lV F (Ioc_subset_Icc_self ht)
end vVi
section vVp
open byw c1L gBo aUD
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qd M] [Qg M]
  {g0 : RiemannianMetric n M} (d : Data g0) (L : aXl d.charts)
  (dQ : Diffeomorph (𝓡 n) (𝓡 n) M M ∞) {C : ENNReal}
  (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
def d9I (r : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (F : aiB d.awV T) : aiB d.awV T :=
  dlX d.ale hT
    (aTA d dQ hC hdom L r) (aTA d dQ hC hdom L (r + 1)) F
theorem vVq (r : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (F : aiB d.awV T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    aD0 d.ale (d9I d L dQ hC hdom r hT F) t =
      aTA d dQ hC hdom L r (aD0 d.ale F t) :=
  kZj d.ale hT
    (aTA d dQ hC hdom L r) (aTA d dQ hC hdom L (r + 1))
    (o5K d L dQ hC hdom r) F ht
theorem vVr (r : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (F : aiB d.awV T) :
    awD hT d.ale
        (d9I d L dQ hC hdom r hT F) =ᵐ[aeL T]
      fun t => aTA d dQ hC hdom L (r + 1) (awD hT d.ale F t) :=
  ohv d.ale hT
    (aTA d dQ hC hdom L r) (aTA d dQ hC hdom L (r + 1))
    (o5K d L dQ hC hdom r) F
end vVp
end PoincareMT.kZg
end
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.oz
open aaE.aun aaE.Variation.Geometry
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem zbq (K : oz 2 M)
    (α : ℝ → M) {U : Set ℝ} (hU : IsOpen U)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 2) ∞ α U) :
    Qj ℝ ∞ (axb K.flow 0 α) U := by
  have hA : Qi (𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin 2)) (α s)
        (jV (n := 2) α s)) U :=
    drB hU α hα 1
  have ht : Qi (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun s : ℝ ↦ 0 - s ^ 2) U :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun s : ℝ ↦ 0 - s ^ 2) U (Iic 0) := by
    intro s _
    exact sub_nonpos.mpr (sq_nonneg s)
  have hg := (drA K.flow (fun s : ℝ ↦ 0 - s ^ 2) α
    (jV (n := 2) α) (jV (n := 2) α) ht hα hA hA hmem).contDiffOn
  have hV := (K.fqd.comp_contMDiffOn
    (contMDiffOn_id.prodMk hα)).contDiffOn
  exact hV.add (contDiffOn_const.mul hg)
theorem zbr (K : oz 2 M)
    (α : ℝ → M) {U : Set ℝ} (hU : IsOpen U)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 2) ∞ α U)
    {τ : ℝ} (hI : Icc 0 (Real.sqrt τ) ⊆ U) :
    Qs (axb K.flow 0 α) volume 0 (Real.sqrt τ) := by
  have hcont : Ql (axb K.flow 0 α) (Icc 0 (Real.sqrt τ)) :=
    (K.zbq α hU hα).continuousOn.mono hI
  exact hcont.intervalIntegrable_of_Icc (Real.sqrt_nonneg τ)
theorem j2Z (K : oz 2 M)
    {τ : ℝ} (p : adA K.flow 0 0 τ)
    (f : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 2) ∞ f U)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hI : Icc 0 (Real.sqrt τ) ×ˢ Ioo (-ρ) ρ ⊆ U)
    (hcenter : ∀ s ∈ Icc 0 (Real.sqrt τ), f (s, 0) = p.curve (s ^ 2)) :
    ∃ V : aqx K.flow 0 0 τ p,
      V.radius = ρ ∧ (∀ s u, V.wJ s u = f (s, u)) ∧
      (∀ u, EqOn (fun t ↦ V.family t u) (fun t ↦ f (Real.sqrt t, u)) (Icc 0 τ)) ∧
      ∀ u, brw V u =
        ag4 K.flow 0 0 τ (fun t ↦ f (Real.sqrt t, u)) := by
  classical
  let family : ℝ → ℝ → M := fun t u ↦ if u = 0 then p.curve t else f (Real.sqrt t, u)
  have heq (u : ℝ) : EqOn (fun t ↦ family t u)
      (fun t ↦ f (Real.sqrt t, u)) (Icc 0 τ) := by
    intro t ht
    by_cases hu : u = 0
    · subst u
      simp only [family, if_pos rfl]
      have hs : Real.sqrt t ∈ Icc 0 (Real.sqrt τ) :=
        ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2⟩
      simpa only [Real.sq_sqrt ht.1] using (hcenter (Real.sqrt t) hs).symm
    · simp only [family, if_neg hu]
  let V : aqx K.flow 0 0 τ p := {
    family := family
    at_zero := fun t ↦ by simp only [family, if_pos rfl]
    radius := ρ
    radius_pos := hρ
    wJ := fun s u ↦ f (s, u)
    awH := U
    aKW := hU
    aA2 := by simpa only [abF, Real.sqrt_zero] using hI
    azM := hf
    azL := by
      intro s hs u _
      have hs0 : 0 ≤ s := by
        simpa only [abF, Real.sqrt_zero] using hs.1
      have hsτ : s ^ 2 ≤ τ := by
        have h := mul_self_le_mul_self hs0 hs.2
        simpa only [← pow_two, Real.sq_sqrt p.ordered.le] using h
      have h := heq u (show s ^ 2 ∈ Icc 0 τ from ⟨sq_nonneg s, hsτ⟩)
      simpa only [Real.sqrt_sq hs0] using h.symm
    a1G := by
      intro u hu
      by_cases hu0 : u = 0
      · subst u
        simpa only [family, if_pos rfl] using p.a1G
      · let D := (fun s : ℝ ↦ (s, u)) ⁻¹' U
        have hD : IsOpen D := hU.preimage (continuous_id.prodMk continuous_const)
        have hDI : Icc 0 (Real.sqrt τ) ⊆ D := fun s hs ↦ hI ⟨hs, hu⟩
        have hα : Qi (𝓘(ℝ, ℝ)) (𝓡 2) ∞ (fun s ↦ f (s, u)) D :=
          hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
        have hcont : Ql (fun s ↦ f (s, u)) (Icc (Real.sqrt 0) (Real.sqrt τ)) := by
          simpa only [Real.sqrt_zero] using hα.continuousOn.mono hDI
        have hreg : Qi (𝓘(ℝ, ℝ)) (𝓡 2) 1 (fun s ↦ f (s, u))
            (Ioo (Real.sqrt 0) (Real.sqrt τ)) := by
          simpa only [Real.sqrt_zero] using
            (hα.of_le (by simp)).mono (Ioo_subset_Icc_self.trans hDI)
        have hint : Qs (axb K.flow 0 (fun s ↦ f (s, u)))
            volume (Real.sqrt 0) (Real.sqrt τ) := by
          simpa only [Real.sqrt_zero] using
            K.zbr (fun s ↦ f (s, u)) hD hα hDI
        let Q := dFj K.flow 0 0 τ p.nonnegative p.ordered p.bhj
          p.agF (fun s ↦ f (s, u)) hcont hreg hint
        simpa only [Q, dFj, family, if_neg hu0] using Q.a1G
  }
  refine ⟨V, rfl, fun _ _ ↦ rfl, heq, ?_⟩
  intro u
  change ag4 K.flow 0 0 τ (fun t ↦ family t u) = _
  unfold ag4
  apply intervalIntegral.integral_congr_Ioo_of_le p.ordered.le
  intro t ht
  have iJ : (fun r ↦ family r u) =ᶠ[𝓝 t] (fun r ↦ f (Real.sqrt r, u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact heq u (Ioo_subset_Icc_self hr)
  have hd := iJ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)
  have hvalue : family t u = f (Real.sqrt t, u) := heq u (Ioo_subset_Icc_self ht)
  simp only [aBX, jV, hd]
  rw [hvalue]
theorem j20 (K : oz 2 M)
    {τ : ℝ} (p : adA K.flow 0 0 τ)
    (f : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 2) ∞ f U)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hI : Icc 0 (Real.sqrt τ) ×ˢ Ioo (-ρ) ρ ⊆ U)
    (hcenter : ∀ s ∈ Icc 0 (Real.sqrt τ), f (s, 0) = p.curve (s ^ 2))
    (hleft : ∀ u ∈ Ioo (-ρ) ρ, f (0, u) = f (0, 0)) :
    ∃ V : b2D K.flow 0 0 τ p,
      V.radius = ρ ∧ (∀ s u, V.wJ s u = f (s, u)) ∧
      (∀ u, EqOn (fun t ↦ V.family t u) (fun t ↦ f (Real.sqrt t, u)) (Icc 0 τ)) ∧
      ∀ u, brw V.toaqx u =
        ag4 K.flow 0 0 τ (fun t ↦ f (Real.sqrt t, u)) := by
  obtain ⟨V, hVr, hVf, hVeq, hVa⟩ :=
    K.j2Z p f U hU hf ρ hρ hI hcenter
  have hfix : ∀ u ∈ Ioo (-V.radius) V.radius, V.family 0 u = p.curve 0 := by
    intro u hu
    have hu' : u ∈ Ioo (-ρ) ρ := by simpa only [hVr] using hu
    have h1 := hVeq u (show (0 : ℝ) ∈ Icc 0 τ from ⟨le_rfl, p.ordered.le⟩)
    have h0 := hVeq 0 (show (0 : ℝ) ∈ Icc 0 τ from ⟨le_rfl, p.ordered.le⟩)
    dsimp only at h1 h0
    rw [Real.sqrt_zero, hleft u hu'] at h1
    rw [Real.sqrt_zero, V.at_zero] at h0
    exact h1.trans h0.symm
  exact ⟨{ toaqx := V, cPC := hfix }, hVr, hVf, hVeq, hVa⟩
end PoincareMT.oz
end
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.Variation
open Geometry aun
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def eQE {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (V : aqx F T a b p) {u : ℝ} (hu : u ∈ V.afZ) :
    adA F T a b := by
  have hmaps : MapsTo (fun t : ℝ ↦ (Real.sqrt t, u)) (Icc a b) V.awH := by
    intro t ht
    exact V.aA2 ⟨⟨Real.sqrt_le_sqrt ht.1, Real.sqrt_le_sqrt ht.2⟩, hu⟩
  have aFy (t : ℝ) (ht : t ∈ Icc a b) :
      V.wJ (Real.sqrt t) u = V.family t u := by
    have ht0 : 0 ≤ t := p.nonnegative.trans ht.1
    simpa only [Real.sq_sqrt ht0] using V.azL (Real.sqrt t)
      ⟨Real.sqrt_le_sqrt ht.1, Real.sqrt_le_sqrt ht.2⟩ u hu
  refine {
    curve := fun t ↦ V.family t u
    nonnegative := p.nonnegative
    ordered := p.ordered
    bhj := p.bhj
    agF := p.agF
    continuous := ?_
    regular := ?_
    a1G := V.a1G u hu }
  · exact (V.azM.continuousOn.comp
      (Real.continuous_sqrt.prodMk continuous_const).continuousOn hmaps).congr
        (fun t ht ↦ (aFy t ht).symm)
  · have yT : Qi (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 Real.sqrt (Ioo a b) := by
      intro t ht
      exact (Real.contDiffAt_sqrt
        (ne_of_gt (p.nonnegative.trans_lt ht.1))).contMDiffAt.contMDiffWithinAt
    exact ((V.azM.of_le (by simp)).comp
      (yT.prodMk contMDiffOn_const) (hmaps.mono_left Ioo_subset_Icc_self)).congr
        (fun t ht ↦ (aFy t (Ioo_subset_Icc_self ht)).symm)
theorem qgK {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (V : aqx F T a b p) {u : ℝ} (hu : u ∈ V.afZ) :
    cC2 V u = brw V u := by
  let q := eQE V hu
  change (∫ s in Real.sqrt a..Real.sqrt b,
    axb F T (fun r ↦ V.wJ r u) s) =
      ag4 F T a b q.curve
  rw [gL6 q]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt p.ordered.le)
  intro s hs
  have hs0 := (b2E p.nonnegative hs).1
  have ht := (b2E p.nonnegative hs).2
  have hbase : V.wJ s u = q.curve (s ^ 2) :=
    V.azL s (Ioo_subset_Icc_self hs) u hu
  have iJ : (fun r ↦ V.wJ r u) =ᶠ[𝓝 s] fun r ↦ q.curve (r ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact V.azL r (Ioo_subset_Icc_self hr) u hu
  have hreg := (q.regular (s ^ 2) ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)
  have abx : jV (n := n) (fun r ↦ V.wJ r u) s =
      (2 * s) • jV (n := n) q.curve (s ^ 2) := by
    have heq : jV (n := n) (fun r ↦ V.wJ r u) s =
        jV (n := n) (fun r ↦ q.curve (r ^ 2)) s := by
      unfold jV
      rw [iJ.mfderiv_eq]
      rfl
    exact heq.trans (edJ (hreg.mdifferentiableAt one_ne_zero))
  unfold axb aBX
  dsimp only
  rw [Real.sqrt_sq hs0.le]
  simp only [abx, map_smul, smul_apply, smul_eq_mul]
  rw [hbase]
  ring
theorem qgL {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (hmin : ∀ q : adA F T a b, q.curve a = p.curve a →
      ag4 F T a b p.curve ≤ ag4 F T a b q.curve)
    (V : b2D F T a b p) :
    IsLocalMin (cC2 V.toaqx) 0 := by
  have hzero : (0 : ℝ) ∈ V.toaqx.afZ :=
    ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hbase : brw V.toaqx 0 = ag4 F T a b p.curve := by
    have aak : (fun t ↦ V.family t 0) = p.curve := funext V.at_zero
    simp only [brw, aak]
  change ∀ᶠ u in 𝓝 (0 : ℝ),
    cC2 V.toaqx 0 ≤ cC2 V.toaqx u
  filter_upwards [isOpen_Ioo.mem_nhds hzero] with u hu
  rw [qgK V.toaqx hzero,
    qgK V.toaqx hu, hbase]
  exact hmin (eQE V.toaqx hu) (V.cPC u hu)
theorem zal {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (hmin : ∀ q : adA F T a b, q.curve a = p.curve a →
      ag4 F T a b p.curve ≤ ag4 F T a b q.curve)
    (V : b2D F T a b p) {d : ℝ}
    (hd : Qw (cC2 V.toaqx) d 0) : d = 0 :=
  (qgL hmin V).hasDerivAt_eq_zero hd
theorem iEk {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (hmin : ∀ q : adA F T a b, q.curve a = p.curve a →
      ag4 F T a b p.curve ≤ ag4 F T a b q.curve)
    (V : b2D F T a b p) {d q : ℝ}
    (hd : Qw (cC2 V.toaqx) d 0)
    (hdd : Qw (deriv (cC2 V.toaqx)) q 0) :
    0 ≤ q := by
  have h := aRH.ob5
    (qgL hmin V) hd.continuousAt
  rwa [hdd.deriv] at h
end PoincareMT.aaE.Variation
namespace PoincareMT.oz
open aaE.Variation aaE.Variation.Geometry
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem iEk (K : oz 2 M)
    {τ : ℝ} {p : adA K.flow 0 0 τ}
    (hmin : ∀ q : adA K.flow 0 0 τ, q.curve 0 = p.curve 0 →
      ag4 K.flow 0 0 τ p.curve ≤ ag4 K.flow 0 0 τ q.curve)
    (V : b2D K.flow 0 0 τ p) {q : ℝ}
    (hdd : Qw (deriv (cC2 V.toaqx)) q 0) :
    0 ≤ q := by
  have hzero : (0 : ℝ) ∈ V.toaqx.afZ :=
    ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  exact aaE.Variation.iEk hmin V
    (ml2 K.fqd
      V.toaqx hzero) hdd
end PoincareMT.oz
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.aaE
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qh M] [T3Space M]
noncomputable abbrev byY (g : RiemannianMetric n M) : Qy M :=
  letI : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  EMetricSpace.toMetricSpace (g.edist_ne_top)
end PoincareMT.aaE
namespace PoincareMT.oz
open aaE
open aaE.aun
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem qgG (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    letI : MetricSpace M := byY (K.flow.metric 0)
    ∃ (paths : ℕ → adA K.flow 0 0 τ) (γ : ℝ → M),
      (∀ k, (paths k).curve 0 = p) ∧
      Antitone (fun k ↦ ag4 K.flow 0 0 τ (paths k).curve) ∧
      Tendsto (fun k ↦ ag4 K.flow 0 0 τ (paths k).curve) atTop
        (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)) ∧
      Continuous γ ∧ γ 0 = p ∧
      TendstoUniformlyOn (fun k s ↦ (paths k).curve (s ^ 2)) γ atTop (Icc 0 (Real.sqrt τ)) ∧
      ∀ k, IntervalIntegrable
          (apu (K.flow.metric 0) (fun s ↦ (paths k).curve (s ^ 2)))
          volume 0 (Real.sqrt τ) ∧
        (∫ s in 0..Real.sqrt τ,
          apu (K.flow.metric 0) (fun r ↦ (paths k).curve (r ^ 2)) s) ≤
            2 * ag4 K.flow 0 0 τ (paths 0).curve := by
  letI : MetricSpace M := byY (K.flow.metric 0)
  obtain ⟨paths, α, hstart, hanti, afT, hα0, huniform⟩ :=
    K.qgA p hτ
  let γ : ℝ → M := fun s ↦ α (projIcc 0 (Real.sqrt τ) (Real.sqrt_nonneg τ) s)
  have hγ : Continuous γ := α.continuous.comp continuous_projIcc
  have hγ0 : γ 0 = p := by simpa only [γ, projIcc_left] using hα0
  have hlim : TendstoUniformlyOn (fun k s ↦ (paths k).curve (s ^ 2)) γ atTop
      (Icc 0 (Real.sqrt τ)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := huniform ε hε
    filter_upwards [eventually_ge_atTop N] with k hk
    intro s hs
    have h := hN k hk ⟨s, hs⟩
    rw [dist_comm]
    change dist ((paths k).curve (s ^ 2)) (γ s) < ε
    change ((K.flow.metric 0).edist ((paths k).curve (s ^ 2))
      (α (projIcc 0 (Real.sqrt τ) (Real.sqrt_nonneg τ) s))).toReal < ε
    rw [projIcc_of_mem _ hs]
    exact h
  refine ⟨paths, γ, hstart, hanti, afT, hγ, hγ0, hlim, ?_⟩
  intro k
  have aqO := K.mlU (paths k)
  have zQ := f1j (paths k) (K.flow.metric 0) aqO.1
  refine ⟨zQ.1, ?_⟩
  rw [zQ.2]
  exact mul_le_mul_of_nonneg_left
    (aqO.2.trans (hanti (Nat.zero_le k))) (by norm_num)
theorem zbC (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    letI : MetricSpace M := byY (K.flow.metric 0)
    ∃ (paths : ℕ → adA K.flow 0 0 τ) (γ : ℝ → M)
      (m : ℕ) (t : Fin (m + 1) → ℝ) (x : Fin m → M) (Q : Fin m → Set M)
      (v : ∀ i : Fin m, ℕ → aKq (EuclideanSpace ℝ (Fin 2)) (t i.castSucc) (t i.succ))
      (w : ∀ i : Fin m, aKq (EuclideanSpace ℝ (Fin 2)) (t i.castSucc) (t i.succ))
      (B : Fin m → ℝ),
      (∀ k, (paths k).curve 0 = p) ∧
      Antitone (fun k ↦ ag4 K.flow 0 0 τ (paths k).curve) ∧
      Tendsto (fun k ↦ ag4 K.flow 0 0 τ (paths k).curve) atTop
        (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)) ∧
      Continuous γ ∧ γ 0 = p ∧
      TendstoUniformlyOn (fun k s ↦ (paths k).curve (s ^ 2)) γ atTop (Icc 0 (Real.sqrt τ)) ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt τ ∧
      (∀ i, IsCompact (Q i) ∧
        γ '' Icc (t i.castSucc) (t i.succ) ⊆ interior (Q i) ∧
        Q i ⊆ (chartAt (EuclideanSpace ℝ (Fin 2)) (x i)).source) ∧
      (∀ i k, MapsTo (fun s ↦ (paths k).curve (s ^ 2))
        (Icc (t i.castSucc) (t i.succ)) (Q i)) ∧
      (∀ i k, ‖v i k‖ ≤ B i ∧
        (v i k : ℝ → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict
          (Icc (t i.castSucc) (t i.succ))]
          deriv ((extChartAt (𝓡 2) (x i)) ∘ (fun s ↦ (paths k).curve (s ^ 2)))) ∧
      (∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
        extChartAt (𝓡 2) (x i) (γ s) = extChartAt (𝓡 2) (x i) (γ (t i.castSucc)) +
          ∫ r in t i.castSucc..s, w i r) ∧
      ∀ i, ∀ l : aKq (EuclideanSpace ℝ (Fin 2)) (t i.castSucc) (t i.succ) →L[ℝ] ℝ,
        Tendsto (fun k ↦ l (v i k)) atTop (𝓝 (l (w i))) := by
  classical
  letI : MetricSpace M := byY (K.flow.metric 0)
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 2)
  obtain ⟨paths, γ, hstart, hanti, afT, hγ, hγ0, hlim, hE⟩ :=
    K.qgG p hτ
  obtain ⟨m, t, x, Q, N, ht, ht0, htend, hQ, htail⟩ :=
    foY
      (fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source)
      (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin 2)) x).open_source)
      (fun y ↦ ⟨y, mem_chart_source _ y⟩) (Real.sqrt_nonneg τ) γ hγ
      (fun k s ↦ (paths k).curve (s ^ 2)) hlim
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hleft (i : Fin m) : 0 ≤ t i.castSucc := by
    rw [← ht0]
    exact ht (Fin.zero_le _)
  have hright (i : Fin m) : t i.succ ≤ Real.sqrt τ := by
    rw [← htend]
    exact ht (Fin.le_last _)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc 0 (Real.sqrt τ) :=
    Icc_subset_Icc (hleft i) (hright i)
  have eXm (i : Fin m) : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo 0 (Real.sqrt τ) :=
    Ioo_subset_Ioo (hleft i) (hright i)
  let q : ℕ → adA K.flow 0 0 τ := fun k ↦ paths (k + N)
  let α : ℕ → ℝ → M := fun k s ↦ (q k).curve (s ^ 2)
  have hshift : StrictMono (fun k : ℕ ↦ k + N) := fun _ _ hij ↦ Nat.add_lt_add_right hij N
  have eyq : TendstoUniformlyOn α γ atTop (Icc 0 (Real.sqrt τ)) := by
    intro U hU
    exact hshift.tendsto_atTop.eventually (hlim U hU)
  have hα (i : Fin m) (k : ℕ) : ContinuousOn (α k) (Icc (t i.castSucc) (t i.succ)) := by
    apply (q k).continuous.comp (continuous_id.pow 2).continuousOn
    intro s hs
    exact ⟨sq_nonneg s, (Real.le_sqrt (hsub i hs).1 hτ.le).mp (hsub i hs).2⟩
  have hreg (i : Fin m) (k : ℕ) :
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 2) 1 (α k) (Ioo (t i.castSucc) (t i.succ)) := by
    apply (q k).regular.comp ((contDiff_id.pow 2).contMDiff.contMDiffOn)
    intro s hs
    exact ⟨sq_pos_of_pos (eXm i hs).1,
      (Real.lt_sqrt (eXm i hs).1.le).mp (eXm i hs).2⟩
  have hαQ (i : Fin m) (k : ℕ) : MapsTo (α k) (Icc (t i.castSucc) (t i.succ)) (Q i) :=
    htail (k + N) (Nat.le_add_left N k) i
  have hγQ (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ)) (Q i) :=
    fun s hs ↦ interior_subset ((hQ i).2.1 (mem_image_of_mem γ hs))
  have iEB (i : Fin m) (k : ℕ) : IntervalIntegrable
      (apu (K.flow.metric 0) (α k)) volume (t i.castSucc) (t i.succ) := by
    apply (hE (k + N)).1.mono_set
    simpa only [uIcc_of_le (acW i), uIcc_of_le (Real.sqrt_nonneg τ)] using hsub i
  have b4C (i : Fin m) (k : ℕ) :
      (∫ s in t i.castSucc..t i.succ, apu (K.flow.metric 0) (α k) s) ≤
        2 * ag4 K.flow 0 0 τ (paths 0).curve := by
    apply le_trans _ (hE (k + N)).2
    exact intervalIntegral.integral_mono_interval (hleft i) (acW i) (hright i)
      (Eventually.of_forall (bX3 _ _)) (hE (k + N)).1
  obtain ⟨v, w, B, φ, hφ, hv, anz, aaj⟩ :=
    j19 (K.flow.metric 0)
      (fun i ↦ t i.castSucc) (fun i ↦ t i.succ) acW x Q
      (fun i ↦ (hQ i).1) (fun i ↦ (hQ i).2.2) α γ hα hreg hαQ hγQ
      (fun i s hs ↦ eyq.tendsto_at (hsub i hs)) iEB
      (fun _ ↦ 2 * ag4 K.flow 0 0 τ (paths 0).curve) b4C
  have aeG : StrictMono (fun k ↦ φ k + N) := hshift.comp hφ
  refine ⟨q ∘ φ, γ, m, t, x, Q, (fun i k ↦ v i (φ k)), w, B,
    (fun k ↦ hstart (φ k + N)), ?_, ?_, hγ, hγ0, ?_, ht, ht0, htend, hQ,
    (fun i k ↦ hαQ i (φ k)), (fun i k ↦ hv i (φ k)), anz, aaj⟩
  · exact hanti.comp_monotone aeG.monotone
  · exact afT.comp aeG.tendsto_atTop
  · intro U hU
    exact hφ.tendsto_atTop.eventually (eyq U hU)
end PoincareMT.oz
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.aaE.aun
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem eWk {A E : Type*} [Qd A]
    [Qx E] [NormedSpace ℝ E] {μ : Measure A}
    (B : A → E →L[ℝ] E →L[ℝ] ℝ) (hB : MemLp B (⊤ : ENNReal) μ)
    (v : Lp E 2 μ) : Integrable (fun s ↦ B s (v s) (v s)) μ := by
  have hBv : MemLp (fun s ↦ B s (v s)) 2 μ :=
    by simpa only [ContinuousLinearMap.id_apply] using
      (ContinuousLinearMap.memLp_of_bilin (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E)
        (G := E →L[ℝ] ℝ) 2 (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ))
        hB (Lp.memLp v))
  exact memLp_one_iff_integrable.mp
    (ContinuousLinearMap.memLp_of_bilin (𝕜 := ℝ) (E := E →L[ℝ] ℝ) (F := E) (G := ℝ)
      1 (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hBv (Lp.memLp v))
theorem iBg {H : Type*} [Qx H] [NormedSpace ℝ H]
    (Qk : ℕ → H →L[ℝ] H →L[ℝ] ℝ) (Q : H →L[ℝ] H →L[ℝ] ℝ)
    (v : ℕ → H) (w : H) (hQ : Tendsto Qk atTop (𝓝 Q)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun k ↦ Qk k (v k) (v k)) atTop (𝓝 (Q w w)) := by
  have heval : Qv (fun z : (H →L[ℝ] H →L[ℝ] ℝ) × H ↦ z.1 z.2 z.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact (heval.tendsto (Q, w)).comp (hQ.prodMk_nhds hv)
variable {n : ℕ} {M : Type u} [Qy M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem mi8 {a b : ℝ} (hab : a < b) (x : M)
    (γ : ℝ → M) (hγ : Ql γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (w : aKq (Qa ℝ (Fin n)) a b)
    (anz : ∀ s ∈ Icc a b,
      extChartAt (𝓡 n) x (γ s) = extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r) :
    ∃ (α : ℕ → ℝ → M) (d : ℕ → ℝ → Qa ℝ (Fin n))
      (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))) (K : Set M),
      Qm K ∧ K ⊆ (chartAt (Qa ℝ (Fin n)) x).source ∧
      MapsTo γ (Icc a b) K ∧
      (∀ k, Qp (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) ∧
        α k a = γ a ∧ α k b = γ b ∧
        (α k =ᶠ[𝓝 a] fun _ ↦ γ a) ∧ (α k =ᶠ[𝓝 b] fun _ ↦ γ b) ∧
        (∀ s, s ≤ a → α k s = γ a) ∧ (∀ s, b ≤ s → α k s = γ b) ∧
        MapsTo (α k) (Icc a b) K ∧
        ∀ s, Qw ((extChartAt (𝓡 n) x) ∘ α k) (d k s) s) ∧
      Qr α γ atTop (Icc a b) ∧
      Tendsto (fun k ↦ (a6q k).toLp (d k)) atTop (𝓝 w) := by
  classical
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qa ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Ql u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  have mi9 : u '' Icc a b ⊆ e.target := by
    rintro z ⟨s, hs, rfl⟩
    exact e.map_source (aG9 hs)
  obtain ⟨C, hC, huC, bXX⟩ := exists_compact_between
    (isCompact_Icc.image_of_continuousOn hu) (isOpen_extChartAt_target (I := 𝓡 n) x) mi9
  have eXo : MapsTo u (Icc a b) C :=
    fun s hs ↦ interior_subset (huC (mem_image_of_mem u hs))
  obtain ⟨f, d, a6q, hf, hunif, a6o⟩ :=
    zb3 hab u w anz
  obtain ⟨δ, hδ, aby⟩ := (isCompact_Icc.image_of_continuousOn hu).exists_cthickening_subset_open
    isOpen_interior huC
  have htail : ∀ᶠ k in atTop, MapsTo (f k) (Icc a b) C := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with k hk s hs
    apply interior_subset (aby ?_)
    exact Metric.mem_cthickening_of_dist_le _ (u s) _ _
      (mem_image_of_mem u hs) (by simpa only [dist_comm] using (hk s hs).le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have eXp (k : ℕ) (s : ℝ) : f (k + N) s ∈ C := by
    by_cases hsa : s < a
    · rw [(hf (k + N)).2.2.2.2.2.2.1 s hsa.le]
      exact eXo ⟨le_rfl, hab.le⟩
    by_cases hbs : b < s
    · rw [(hf (k + N)).2.2.2.2.2.2.2 s hbs.le]
      exact eXo ⟨hab.le, le_rfl⟩
    exact hN (k + N) (Nat.le_add_left N k) ⟨le_of_not_gt hsa, le_of_not_gt hbs⟩
  let α : ℕ → ℝ → M := fun k ↦ e.symm ∘ f (k + N)
  let K := e.symm '' C
  have hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) x).source := by
    rintro z ⟨y, hy, rfl⟩
    simpa only [e, extChartAt_source] using e.map_target (bXX hy)
  have hK : Qm K := hC.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 n) x).mono bXX)
  have hγK : MapsTo γ (Icc a b) K := by
    intro s hs
    exact ⟨u s, eXo hs, e.left_inv (aG9 hs)⟩
  have heq (k : ℕ) : e ∘ α k = f (k + N) := by
    funext s
    exact e.right_inv (bXX (eXp k s))
  have hα (k : ℕ) : Qp (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) := by
    rw [← contMDiffOn_univ]
    exact (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      (hf (k + N)).1.contMDiff.contMDiffOn (fun s _ ↦ bXX (eXp k s))
  have hαa (k : ℕ) : α k a = γ a := by
    change e.symm (f (k + N) a) = γ a
    rw [(hf (k + N)).2.1]
    exact e.left_inv (aG9 ⟨le_rfl, hab.le⟩)
  have hαb (k : ℕ) : α k b = γ b := by
    change e.symm (f (k + N) b) = γ b
    rw [(hf (k + N)).2.2.1]
    exact e.left_inv (aG9 ⟨hab.le, le_rfl⟩)
  have hshift : Qu (fun k : ℕ ↦ k + N) := fun _ _ h ↦ Nat.add_lt_add_right h N
  have mjb : Qr (fun k ↦ f (k + N)) u atTop (Icc a b) := by
    intro U hU
    exact hshift.tendsto_atTop.eventually (hunif U hU)
  have mjc : Qr α γ atTop (Icc a b) := by
    have h := UniformContinuousOn.comp_tendstoUniformlyOn_eventually
      (F := fun k ↦ f (k + N)) (f := u) (g := e.symm)
      (Eventually.of_forall (fun k s _ ↦ eXp k s)) eXo
      (hC.uniformContinuousOn_of_continuous
        ((continuousOn_extChartAt_symm (I := 𝓡 n) x).mono bXX)) mjb
    exact h.congr_right (fun s hs ↦ e.left_inv (aG9 hs))
  refine ⟨α, fun k ↦ d (k + N), fun k ↦ a6q (k + N), K, hK, hKs, hγK,
    ?_, mjc, a6o.comp hshift.tendsto_atTop⟩
  intro k
  refine ⟨hα k, hαa k, hαb k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [(hf (k + N)).2.2.2.2.1] with s hs
    change e.symm (f (k + N) s) = γ a
    rw [hs]
    exact e.left_inv (aG9 ⟨le_rfl, hab.le⟩)
  · filter_upwards [(hf (k + N)).2.2.2.2.2.1] with s hs
    change e.symm (f (k + N) s) = γ b
    rw [hs]
    exact e.left_inv (aG9 ⟨hab.le, le_rfl⟩)
  · intro s hs
    change e.symm (f (k + N) s) = γ a
    rw [(hf (k + N)).2.2.2.2.2.2.1 s hs]
    exact e.left_inv (aG9 ⟨le_rfl, hab.le⟩)
  · intro s hs
    change e.symm (f (k + N) s) = γ b
    rw [(hf (k + N)).2.2.2.2.2.2.2 s hs]
    exact e.left_inv (aG9 ⟨hab.le, le_rfl⟩)
  · intro s _
    exact mem_image_of_mem e.symm (eXp k s)
  · intro s
    change HasDerivAt (e ∘ α k) _ s
    rw [heq]
    exact (hf (k + N)).2.2.2.1 s
theorem f0f {a b : ℝ} (hab : a ≤ b) (x : M)
    (γ : ℝ → M) (hγ : Ql γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (w : aKq (Qa ℝ (Fin n)) a b)
    (anz : ∀ s ∈ Icc a b,
      extChartAt (𝓡 n) x (γ s) = extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r) :
    ∃ (α : ℕ → ℝ → M) (d : ℕ → ℝ → Qa ℝ (Fin n))
      (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))) (K : Set M),
      Qm K ∧ K ⊆ (chartAt (Qa ℝ (Fin n)) x).source ∧
      MapsTo γ (Icc a b) K ∧
      (∀ k, Qp (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) ∧
        α k a = γ a ∧ α k b = γ b ∧
        (α k =ᶠ[𝓝 a] fun _ ↦ γ a) ∧ (α k =ᶠ[𝓝 b] fun _ ↦ γ b) ∧
        (∀ s, s ≤ a → α k s = γ a) ∧ (∀ s, b ≤ s → α k s = γ b) ∧
        MapsTo (α k) (Icc a b) K ∧
        ∀ s, Qw ((extChartAt (𝓡 n) x) ∘ α k) (d k s) s) ∧
      Qr α γ atTop (Icc a b) ∧
      Tendsto (fun k ↦ (a6q k).toLp (d k)) atTop (𝓝 w) := by
  rcases hab.lt_or_eq with hab | rfl
  · exact mi8 hab x γ hγ hsrc w anz
  · have hw : w = 0 := by
      apply Lp.ext
      simp [Filter.EventuallyEq]
    have eQ5 : MemLp (fun _ : ℝ ↦ (0 : Qa ℝ (Fin n))) 2
        (volume.restrict (Icc a a)) := MemLp.zero'
    refine ⟨fun _ _ ↦ γ a, fun _ _ ↦ 0, fun _ ↦ eQ5, {γ a},
      isCompact_singleton, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsrc (show a ∈ Icc a a from ⟨le_rfl, le_rfl⟩)
    · intro s hs
      have hs' : s = a := le_antisymm hs.2 hs.1
      simp only [hs', mem_singleton_iff]
    · intro k
      exact ⟨contMDiff_const, rfl, rfl, Filter.EventuallyEq.rfl,
        Filter.EventuallyEq.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ _ ↦ mem_singleton _, fun s ↦ hasDerivAt_const s _⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      apply Eventually.of_forall
      intro k s hs
      have hs' : s = a := le_antisymm hs.2 hs.1
      simpa only [hs', dist_self] using hε
    · have heq : eQ5.toLp (fun _ ↦ 0) = w := by
        rw [hw]
        exact eQ5.toLp_zero
      simpa only [heq] using (tendsto_const_nhds (x := w) : Tendsto
        (fun _ : ℕ ↦ w) atTop (𝓝 w))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem gKU {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x : M) (α : ℝ → M) (hα : Ql α (Icc a b))
    (hreg : Qi (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (aoS : Ql
      (fun s => 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)) (Icc a b))
    (v : aKq (Qa ℝ (Fin n)) a b)
    (hv : (v : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)]
      deriv ((extChartAt (𝓡 n) x) ∘ α)) :
    Qs (axb F T α) volume a b := by
  let E := Qa ℝ (Fin n)
  let μ := volume.restrict (Icc a b)
  let B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ a4H F T x (s, α s)
  have bka : Ql B (Icc a b) :=
    (cT4 F T x htime (Subset.rfl)).comp
      (continuousOn_id.prodMk hα) (fun s hs ↦ ⟨hs, hsrc hs⟩)
  have hB : MemLp B (⊤ : ENNReal) μ :=
    bJE (f := B) (a := a) (b := b) bka
  have aOh : Integrable (fun s ↦ B s (v s) (v s)) μ :=
    eWk B hB v
  let V := fun s ↦ 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)
  have hV : Ql V (Icc a b) := aoS
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply (aOh.add (hV.integrableOn_Icc)).congr
  have hmem : ∀ᵐ s ∂μ, s ∈ Ioo a b := by
    dsimp only [μ]
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hv, hmem] with s hs hsI
  simp only [Pi.add_apply]
  rw [hs]
  have hdiff := ((hreg s hsI).contMDiffAt (isOpen_Ioo.mem_nhds hsI)).mdifferentiableAt
    (by norm_num)
  change (1 / 2 : ℝ) * bBb (F.metric (T - s ^ 2)) x (α s)
    (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s) + V s = _
  rw [f1z _ (hsrc (Ioo_subset_Icc_self hsI)) hdiff]
  exact add_comm _ _
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem mjd {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x : M) {K : Set M} (hK : Qm K)
    (hsrc : K ⊆ (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (aoS : Ql
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2) (Icc a b ×ˢ K))
    (α : ℕ → ℝ → M) (γ : ℝ → M)
    (hα : ∀ k, Ql (α k) (Icc a b)) (hγ : Ql γ (Icc a b))
    (hαK : ∀ k, MapsTo (α k) (Icc a b) K) (hγK : MapsTo γ (Icc a b) K)
    (hlim : Qr α γ atTop (Icc a b))
    (v : ℕ → aKq (Qa ℝ (Fin n)) a b)
    (w : aKq (Qa ℝ (Fin n)) a b) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun k ↦
      (∫ s in a..b, a4H F T x (s, α k s) (v k s) (v k s)) +
        ∫ s in a..b, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α k s))
      atTop (𝓝 ((∫ s in a..b, a4H F T x (s, γ s) (w s) (w s)) +
        ∫ s in a..b, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s))) := by
  let B k s := a4H F T x (s, α k s)
  let D s := a4H F T x (s, γ s)
  have hB (k : ℕ) : MemLp (B k) (⊤ : ENNReal) (volume.restrict (Icc a b)) :=
    bJE (f := B k) (a := a) (b := b)
      ((cT4 F T x htime hsrc).comp
        (continuousOn_id.prodMk (hα k)) (fun s hs ↦ ⟨hs, hαK k hs⟩))
  have hD : MemLp D (⊤ : ENNReal) (volume.restrict (Icc a b)) :=
    bJE (f := D) (a := a) (b := b)
      ((cT4 F T x htime hsrc).comp
        (continuousOn_id.prodMk hγ) (fun s hs ↦ ⟨hs, hγK hs⟩))
  let Qk k := ben _ ((hB k).toLp (B k))
  let Q := ben _ (hD.toLp D)
  have hQ : Tendsto Qk atTop (𝓝 Q) := by
    apply (tendsto_iff_norm_sub_tendsto_zero (f := Qk) (b := Q)).mpr
    apply eWl B D hB hD
    exact dd8 hK _
      (cT4 F T x htime hsrc) α γ
      (Eventually.of_forall hαK) hγK hlim
  have aoW (z : aKq (Qa ℝ (Fin n)) a b) :
      Q z z = ∫ s in a..b, D s (z s) (z s) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      hD] with s hs
    rw [hs]
  have eWm (k : ℕ) : Qk k (v k) (v k) = ∫ s in a..b, B k s (v k s) (v k s) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (hB k)] with s hs
    rw [hs]
  have aOh : Tendsto (fun k ↦ Qk k (v k) (v k)) atTop (𝓝 (Q w w)) :=
    iBg Qk Q v w hQ hv
  let V : ℝ × M → ℝ := fun z ↦
    2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2
  have hV : Ql V (Icc a b ×ˢ K) := aoS
  have aQh : Tendsto (fun k ↦ ∫ s in a..b, V (s, α k s)) atTop
      (𝓝 (∫ s in a..b, V (s, γ s))) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    · apply Eventually.of_forall
      intro k
      rw [uIcc_of_le hab]
      exact hV.comp (continuousOn_id.prodMk (hα k)) (fun s hs ↦ ⟨hs, hαK k hs⟩)
    · rw [uIcc_of_le hab]
      exact dd8 hK V hV α γ
        (Eventually.of_forall hαK) hγK hlim
  simpa only [aoW, eWm, B, D, V] using aOh.add aQh
end PoincareMT.aaE.aun
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  bY.aMS bY.aTa
variable {S : ℕ → d5.{0} 3} {g : ∀ k, ℝ → (S k).metric}
  {p : ∀ k, (S k).carrier} {T : ℝ}
  {C : Type u} [Qb C]
  [Qc (Qa ℝ (Fin 2)) C] [Qe (𝓡 2) ∞ C]
  [T2Space C] [T3Space C] [Qh C] [CompactSpace C]
theorem zg6
    (G : al3 S g p T)
    (hE : ∀ᶠ i in atTop, Nonempty
      ((S (G.subsequence i)).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Qa ℝ (Fin 3)))
    (gC : RiemannianMetric 2 C) (D : aO gC)
    (aeV : aC7 gC D)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ ULift.{u} G.f9.carrier)
    (d7 : ∀ (z : C × ℝ) (v w : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (G.m4.ulift.metric 0).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          gC.inner z.1 v.1 w.1 + v.2 * w.2) :
    0 < (G.m4.connection 0).aF G.base ∧
      ∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
        (q : aZ), Φ (q, 0) = G.base ∧
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) = ada 0 := by
  let d := Poincare.Manifold.bdh (𝓡 3) G.f9.carrier
  let e₀ := e.trans d
  apply G.zgK
    hE gC D aeV e₀
  intro z v w
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e₀ z =
      (mfderiv (𝓡 3) (𝓡 3) d (e z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z) :=
    mfderiv_comp z (d.contMDiff.mdifferentiable (by simp) (e z))
      (e.contMDiff.mdifferentiable (by simp) z)
  rw [hd]
  exact d7 z v w
end PoincareMT.al3
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} (D : aO g)
  (hc : IsCoveringMap (am7 D))
  (p : auR D)
  (hp : bGC D p ∈ connectedComponent p)
def f2k :
    letI := azN D hc
    letI := aEW D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    C ≃ₘ⟮𝓡 n, 𝓡 n⟯ C := by
  let := azN D hc
  let := aEW D hc
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  let r : C → C := fun q =>
    ⟨bGC D q.1, zhv D q.2 hp⟩
  have hrr : Function.Involutive r := fun q =>
    Subtype.ext (gC3 D q.1)
  have hr : ContMDiff (𝓡 n) (𝓡 n) ∞ r := by
    apply (ContMDiff.subtypeVal_comp_iff C r).mp
    exact (mmZ D hc).comp contMDiff_subtype_val
  exact {
    toFun := r
    invFun := r
    left_inv := hrr
    right_inv := hrr
    contMDiff_toFun := hr
    contMDiff_invFun := hr }
@[simp] theorem aftE :
    letI := azN D hc
    letI := aEW D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    ∀ q : C, (f2k D hc p hp q).1 =
      bGC D q.1 := by
  intros
  rfl
theorem zhP :
    letI := azN D hc
    letI := aEW D hc
    Function.Involutive (f2k D hc p hp) := by
  let := azN D hc
  let := aEW D hc
  intro q
  exact Subtype.ext (gC3 D q.1)
theorem zhQ :
    letI := azN D hc
    letI := aEW D hc
    ∀ q, f2k D hc p hp q ≠ q := by
  let := azN D hc
  let := aEW D hc
  intro q h
  exact jKK D q.1 (congrArg Subtype.val h)
theorem zhT
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2) :
    letI := azN D hc
    letI := aEW D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    ∀ a b : C, am7 D a.1 = am7 D b.1 ↔
      b = a ∨ b = f2k D hc p hp a := by
  let := azN D hc
  let := aEW D hc
  dsimp only
  intro a b
  rw [qjb D hcard]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
omit D hc p hp in
theorem zhS
    {J : Set ℝ} (F : bY n M J)
    (hc : IsCoveringMap (am7 (F.connection 0)))
    (p : auR (F.connection 0))
    (hp : bGC (F.connection 0) p ∈ connectedComponent p)
    (t : ℝ) :
    letI := azN (F.connection 0) hc
    letI := aEW (F.connection 0) hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    let r := f2k (F.connection 0) hc p hp
    let h := ((bDb F hc).baq p).metric t
    ∀ (q : C) (v w : TangentSpace (𝓡 n) q),
      h.inner (r q) (mfderiv (𝓡 n) (𝓡 n) r q v)
        (mfderiv (𝓡 n) (𝓡 n) r q w) = h.inner q v w := by
  let := azN (F.connection 0) hc
  let := aEW (F.connection 0) hc
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  let r := f2k (F.connection 0) hc p hp
  let L := bDb F hc
  dsimp only
  intro q v w
  let incl : C → auR (F.connection 0) := Subtype.val
  let rev := bGC (F.connection 0)
  have hi : ContMDiff (𝓡 n) (𝓡 n) ∞ incl := contMDiff_subtype_val
  have hr : ContMDiff (𝓡 n) (𝓡 n) ∞ rev :=
    mmZ (F.connection 0) hc
  have hd : (mfderiv (𝓡 n) (𝓡 n) incl (r q)).comp
        (mfderiv (𝓡 n) (𝓡 n) r q) =
      (mfderiv (𝓡 n) (𝓡 n) rev (incl q)).comp
        (mfderiv (𝓡 n) (𝓡 n) incl q) := by
    rw [← mfderiv_comp q (hi.mdifferentiable (by simp) _)
      (r.contMDiff.mdifferentiable (by simp) q),
      ← mfderiv_comp q (hr.mdifferentiable (by simp) _)
        (hi.mdifferentiable (by simp) q)]
    rfl
  change (L.metric t).inner (rev (incl q))
    (mfderiv (𝓡 n) (𝓡 n) incl (r q) (mfderiv (𝓡 n) (𝓡 n) r q v))
    (mfderiv (𝓡 n) (𝓡 n) incl (r q) (mfderiv (𝓡 n) (𝓡 n) r q w)) = _
  rw [← ContinuousLinearMap.comp_apply, hd, ← ContinuousLinearMap.comp_apply, hd]
  exact zhs F hc t (incl q)
    (mfderiv (𝓡 n) (𝓡 n) incl q v) (mfderiv (𝓡 n) (𝓡 n) incl q w)
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def x8F (F : kW.{u}) (x : (F.slice 0).carrier) :
    dq5 F 0 where
  afN := by
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    exact ht0.symm ▸ F.zero_mem
  point s := (show s.1 = 0 from le_antisymm s.2.2 s.2.1).symm ▸ x
  regular := by
    intro a b hab hJ hfree s t hs ht
    have hst : s = t := Subtype.ext (le_antisymm
      (s.2.2.trans t.2.1) (t.2.2.trans s.2.1))
    subst t
    rfl
  inherited := by
    intro s hs _
    exact False.elim (F.cAv ((le_antisymm s.2.2 s.2.1) ▸ hs))
theorem pUF (F : kW.{u}) (T : ℝ) (hT : T ∈ F.vO)
    (x : (F.slice T).carrier) :
    ∃ P : dq5 F T,
      x ∈ connectedComponent (P.point ⟨T, F.ao7 hT, le_rfl⟩) := by
  let Q := fun t : ℝ => ∀ ht : t ∈ F.vO, ∀ y : (F.slice t).carrier,
    ∃ P : dq5 F t,
      y ∈ connectedComponent (P.point ⟨t, F.ao7 ht, le_rfl⟩)
  have hJ : Icc 0 T ⊆ F.vO := F.aJc.out F.zero_mem hT
  have hfinite : (F.lG ∩ Ioc 0 T).Finite :=
    (F.chl isCompact_Icc hJ).subset
      (inter_subset_inter_right _ Ioc_subset_Icc_self)
  have hQ : Q T := by
    apply Proofs.wI.gJy (F.ao7 hT)
      hfinite Q
    · intro _ y
      exact ⟨x8F F y, mem_connectedComponent⟩
    · intro a ha b hb hab hfree hA hB y
      rcases hab.eq_or_lt with rfl | hab
      · exact hA hB y
      have hK : Icc a b ⊆ F.vO :=
        fun t ht => hJ ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      let S := F.am3 a b hab hK hfree
      let z := (S.identify ⟨b, hab.le, le_rfl⟩).symm y
      obtain ⟨P, hP⟩ := hA (hJ ha) z
      refine ⟨l6x P ha.1 hab hK hfree z hP, ?_⟩
      rw [x8z]
      change y ∈ connectedComponent (S.identify ⟨b, hab.le, le_rfl⟩
        ((S.identify ⟨b, hab.le, le_rfl⟩).symm y))
      rw [Diffeomorph.apply_symm_apply]
      exact mem_connectedComponent
    · intro s hs ih _ y
      let : Nonempty (F.slice s).carrier := ⟨y⟩
      let E := F.event s hs.1
      obtain ⟨z, hz, hzy⟩ := x8E E y
      have hE : E.kQ ∈ F.vO := F.aJc.out F.zero_mem
        (F.aiI hs.1) ⟨E.ayz, E.ag9.le⟩
      obtain ⟨P, hP⟩ := ih E.kQ ⟨E.ayz, E.ag9⟩ hE z
      refine ⟨l6t hs.1 P z hP y hz hzy, ?_⟩
      rw [x8l]
      exact mem_connectedComponent
  exact hQ hT x
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def x8o (G54 : dBp.{u})
    {F : kW.{u}} (W : aFb F)
    {T : ℝ} (P : dq5 F T) (hT : T ∈ F.vO)
    (C0 : aAY (F.slice 0)) (hC0 : range C0.inclusion = univ)
    (hconn : IsConnected (univ : Set (F.slice 0).carrier))
    (bUb : ∀ t ∈ F.vO, cvj (F.slice t)) :
    aMw F T W := by
  classical
  let C := gJx P C0
  have hC := pUB P C0 hC0 hconn
  choose regular l7 using x8p P C hC
  let index := fun s hs hpost =>
    x8q (W.topology s.1 hs hpost) (P.point s)
  have groups (s : Icc (0 : ℝ) T) : Subsingleton (dq4 (C s)) :=
    pUz (C s) (bUb s.1 (P.afN s.2)) (C s).basepoint
  have finite : (F.lG ∩ Icc 0 T).Finite :=
    F.chl isCompact_Icc P.afN
  let input : izY F T C := {
    bhj := hT
    l6m := F.ao7 hT
    afN := P.afN
    lG := finite.toFinset
    esH := finite.coe_toFinset
    jzG := groups ⟨0, le_rfl, F.ao7 hT⟩
    pUr := fun a b _ _ => by
      let : Unique (dq4 (C a)) := @uniqueOfSubsingleton _ (groups a) 1
      let : Unique (dq4 (C b)) := @uniqueOfSubsingleton _ (groups b) 1
      exact ⟨MulEquiv.ofUnique⟩
    pUs := fun s _ _ => by
      let : Subsingleton (dq4 (C s)) := groups s
      exact ⟨b66.ofRetraction 1 1 (by
        ext x
        exact Subsingleton.elim _ _)⟩ }
  refine {
    bhj := hT
    component := C
    afN := P.afN
    lG := finite.toFinset
    esH := finite.coe_toFinset
    bhi := regular
    jAd := l7
    eV2 := fun s hs hpost => (index s hs hpost).1
    jW6 := fun s hs hpost => (index s hs hpost).2.1
    l6o := ?_
    x8b := ?_
    x8c := ?_
    pUt := ?_
    pUu := input
    x8d := G54.daK F T C input }
  · intro s hs hpost
    exact ⟨(hC s).trans (index s hs hpost).2.2.symm,
      (W.children s.1 hs hpost).pUj _ _⟩
  · intro s hs hpost
    let := hpost
    exact P.afN ⟨(F.event s.1 hs).ayz,
      (F.event s.1 hs).ag9.le.trans s.2.2⟩
  · intro s hs hpost
    exact x8j
      ((W.topology s.1 hs hpost).awG (index s hs hpost).1 (index s hs hpost).2.1)
      (C s) ((hC s).trans (index s hs hpost).2.2.symm)
  · intro s hs hpost
    let := hpost
    obtain ⟨x, hx, hxi, hxr⟩ := P.inherited s hs hpost
    let a : Icc (0 : ℝ) T := ⟨(F.event s.1 hs).kQ,
      (F.event s.1 hs).ayz, (F.event s.1 hs).ag9.le.trans s.2.2⟩
    have hxC : x ∈ range (C a).inclusion := (hC a).symm ▸ hx
    obtain ⟨z, rfl⟩ := hxC
    exact ⟨z, hxi, (hC s).symm ▸ hxr⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lYq (N : d9 g)
    {epsilon lambda c : ℝ} (hepsilon : 0 < epsilon)
    (dqH : epsilon < 1 / 2) (aaY : 0 < lambda)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (q : aZ) (hscalar :
      0 < N.connection.aF (N.cO (q, c)))
    (lZ : acF epsilon 0 (fun z v w =>
      N.connection.aF (N.cO (q, c)) *
        oP g (N.cO ∘ ayO lambda c) z v w)) :
    let E := fXM N hepsilon dqH aaY hdomain q hscalar lZ
    E.epsilon = epsilon ∧ E.connection = N.connection ∧
      E.carrier = N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹) ∧
      E.cO = N.cO ∘ ayO lambda c ∧
      E.dD = btW lambda c ∘ N.dD ∧
      E.lK = N.cO '' (univ ×ˢ ({c} : Set ℝ)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  change (N.cO ∘ ayO lambda c) ''
    (univ ×ˢ ({0} : Set ℝ)) = N.cO '' (univ ×ˢ ({c} : Set ℝ))
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z.2 = 0 := hz.2
    refine ⟨(z.1, c), ⟨mem_univ _, rfl⟩, ?_⟩
    simp only [Function.comp_apply, ayO, hz0, mul_zero, zero_add]
  · rintro ⟨z, hz, rfl⟩
    have hzc : z.2 = c := hz.2
    refine ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    simp only [Function.comp_apply, ayO, mul_zero, zero_add, ← hzc]
theorem xzz (N E : d9 g)
    {epsilon lambda c b : ℝ} (hepsilon : 0 < epsilon) (aaY : 0 < lambda)
    (hb : b ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hright : c + lambda * epsilon⁻¹ = N.epsilon⁻¹)
    (hleft : b = c - lambda * epsilon⁻¹)
    (o7 : E.carrier = N.region b N.epsilon⁻¹)
    (yQ : E.dD = btW lambda c ∘ N.dD) :
    N.cO '' (univ ×ˢ ({b} : Set ℝ)) ⊆
      closure (E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
  let d := c - lambda * epsilon⁻¹ / 2
  have he : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
  have hbd : b < d := by dsimp [d]; nlinarith
  have hd : d < N.epsilon⁻¹ := by dsimp [d]; nlinarith
  have himage : N.cO '' (univ ×ˢ Ioo b d) ⊆
      E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) := by
    rintro x ⟨z, hz, rfl⟩
    have a9M : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨hb.1.trans hz.2.1, hz.2.2.trans hd⟩
    have jU := N.cnq a9M
    refine ⟨?_, ?_⟩
    · rw [o7]
      refine ⟨N.a4z a9M, ?_⟩
      rw [jU]
      exact ⟨hz.2.1, a9M.2⟩
    · rw [yQ, Function.comp_apply, jU]
      change (z.2 - c) / lambda ∈ Ioo (-epsilon⁻¹) (-epsilon⁻¹ / 2)
      constructor
      · apply (lt_div_iff₀ aaY).mpr
        nlinarith [hz.2.1]
      · apply (div_lt_iff₀ aaY).mpr
        dsimp [d] at hz
        nlinarith [hz.2.2]
  rintro x ⟨z, hz, rfl⟩
  have hzb : z.2 = b := hz.2
  have a9M : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := hzb.symm ▸ hb
  have bxJ : z ∈ closure (univ ×ˢ Ioo b d) := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hbd.ne]
    exact ⟨mem_univ _, by rw [hzb]; exact ⟨le_rfl, hbd.le⟩⟩
  have hcont := N.acz.continuousOn.continuousAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, a9M⟩)
  exact closure_mono himage (hcont.continuousWithinAt.mem_closure_image bxJ)
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
theorem pJl {p : E}
    (hp : ‖aDs p‖ ≤ 1) (v : E) :
    ‖v‖ ^ 2 ≤ asv p v v ∧
      asv p v v ≤ 2 * ‖v‖ ^ 2 := by
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v)
    dcO
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul] at hsplit
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have hV : 0 ≤ ahr v * ahr v := mul_self_nonneg _
  have hnorm : ‖aDs p‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (aDs p)]
  have hden : 0 < (‖aDs p‖ ^ 2 + 4) ^ 2 := by positivity
  have hcoeff : 1 ≤ bv8 (aqK p) ∧
      bv8 (aqK p) ≤ 2 := by
    change 1 ≤ 32 / (‖aDs p‖ ^ 2 + 4) ^ 2 ∧
      32 / (‖aDs p‖ ^ 2 + 4) ^ 2 ≤ 2
    constructor
    · apply (le_div_iff₀ hden).mpr
      nlinarith [sq_nonneg ‖aDs p‖]
    · apply (div_le_iff₀ hden).mpr
      nlinarith [sq_nonneg ‖aDs p‖]
  rw [asv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hcoeff.1 hH]
  · nlinarith [mul_le_mul_of_nonneg_right hcoeff.2 hH]
theorem pJm (q : aZ) (s : ℝ) (p v w : E) :
    ada 0 (aw9 q s p)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (aw9 q s) p v)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (aw9 q s) p w) =
      asv p v w := by
  let L : E →L[ℝ] V :=
    mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (aw9 q s) p
  have heq : (nD.ir9 (aw9 q s p)).bilinearComp L L =
      asv p := by
    apply cg4
    intro i j
    exact jSk q s p i j
  exact congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B v w) heq
variable {M : Type u} [Qb M]
  [Qc E M] [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem pI0 (N : d9 g) (q : aZ) (s : ℝ)
    {p : E} (hp : p ∈ aL0 N s)
    (aPC : ‖aDs p‖ ≤ 1) (v : E) :
    N.scale / 2 * ‖v‖ ≤ g.cV (aku N q s p)
        (mfderiv (𝓡 3) (𝓡 3) (aku N q s) p v) ∧
      g.cV (aku N q s p)
        (mfderiv (𝓡 3) (𝓡 3) (aku N q s) p v) ≤
        2 * N.scale * ‖v‖ := by
  let z := aw9 q s p
  let w := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (aw9 q s) p v
  have baO := N.gFm (z := z) hp w
  have hd : mfderiv (𝓡 3) (𝓡 3) (aku N q s) p v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w := by
    have h := mfderiv_comp p
      ((cSZ N (z := z) ⟨mem_univ _, hp⟩).mdifferentiableAt
        (by simp)) ((dcx q s p).mdifferentiableAt (by simp))
    exact congrArg (fun D => D v) h
  let b := g.inner (aku N q s p)
    (mfderiv (𝓡 3) (𝓡 3) (aku N q s) p v)
    (mfderiv (𝓡 3) (𝓡 3) (aku N q s) p v)
  have hpull : oP g N.cO z w w = b := by
    simp only [oP, b, hd]
    rfl
  rw [hpull, pJm] at baO
  have oq := pJl aPC v
  have jg := N.iO
  have hcancel : N.scale ^ 2 * (N.scale⁻¹ ^ 2 * b) = b := by
    field_simp [jg.ne']
  have hlo : N.scale ^ 2 / 2 * ‖v‖ ^ 2 ≤ b := calc
    _ ≤ N.scale ^ 2 * ((1 / 2 : ℝ) * asv p v v) := by
      nlinarith [mul_le_mul_of_nonneg_left oq.1 (sq_nonneg N.scale)]
    _ ≤ N.scale ^ 2 * (N.scale⁻¹ ^ 2 * b) :=
      mul_le_mul_of_nonneg_left baO.1 (sq_nonneg N.scale)
    _ = b := hcancel
  have hhi : b ≤ 4 * N.scale ^ 2 * ‖v‖ ^ 2 := calc
    _ = N.scale ^ 2 * (N.scale⁻¹ ^ 2 * b) := hcancel.symm
    _ ≤ N.scale ^ 2 * (2 * asv p v v) :=
      mul_le_mul_of_nonneg_left baO.2 (sq_nonneg N.scale)
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left oq.2 (sq_nonneg N.scale)]
  have hb : 0 ≤ b := (by positivity : 0 ≤ N.scale ^ 2 / 2 * ‖v‖ ^ 2).trans hlo
  change N.scale / 2 * ‖v‖ ≤ Real.sqrt b ∧ Real.sqrt b ≤ 2 * N.scale * ‖v‖
  have yT := Real.sq_sqrt hb
  constructor
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg b)).mp
    nlinarith [mul_nonneg (sq_nonneg N.scale) (sq_nonneg ‖v‖)]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg b) (by positivity)).mp
    nlinarith
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xG6
    {g0 : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta r : ℝ}
    (Q : azy g0 S g tip scale eta)
    (jh : eta ≤ 1) (boA : r ≤ eta⁻¹)
    {x : cZ} (hx : x ∈ g0.metric.ball 0 r) :
    g.edist tip (Q.map x) < ENNReal.ofReal (2 * scale * r) := by
  have hsource : g0.metric.ball 0 r ⊆ g0.metric.ball 0 eta⁻¹ := by
    intro z hz
    exact hz.trans_le (ENNReal.ofReal_le_ofReal boA)
  have hnorm (z : cZ) (hz : z ∈ g0.metric.ball 0 eta⁻¹)
      (v : Qf (𝓡 3) z) :
      g.cV (Q.map z) (mfderiv (𝓡 3) (𝓡 3) Q.map z v) ≤
        (2 * scale) * g0.metric.cV z v := by
    have h := (Q.lMt hz v).2
    have hg0 : 0 ≤ g0.metric.inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g0.metric.pos z v hv).le
    have jg : scale ^ 2 * scale⁻¹ ^ 2 = 1 := by field_simp [Q.iO.ne']
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg scale)
    rw [← mul_assoc, jg, one_mul] at hmul
    change Real.sqrt _ ≤ (2 * scale) * Real.sqrt _
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hg0]
    have cQ := mul_le_mul_of_nonneg_right jh (mul_nonneg (sq_nonneg scale) hg0)
    nlinarith only [hmul, cQ, mul_nonneg (sq_nonneg scale) hg0]
  obtain ⟨p, hp0, hp1, hp, uj, hball⟩ := g0.metric.cY5 0 x hx
  have hmap : MapsTo p (Icc (0 : ℝ) 1) (g0.metric.ball 0 eta⁻¹) :=
    fun s hs => hsource (hball hs)
  have hQp : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 (Q.map ∘ p) (Icc (0 : ℝ) 1) :=
    (Q.agA.of_le (by simp)).comp hp hmap
  have oM (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      g.cV ((Q.map ∘ p) s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Q.map ∘ p) s 1) ≤
        (2 * scale) * g0.metric.cV (p s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) p s 1) := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hf := (Q.agA.contMDiffAt
      (Q.toPartialDiffeomorph.open_source.mem_nhds (hmap hs'))).mdifferentiableAt (by simp)
    have hp' := ((hp s hs').contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt
      (by simp)
    rw [mfderiv_comp_apply s hf hp']
    exact hnorm (p s) (hmap hs') _
  have hlen := g.irY g0.metric (Q.map ∘ p) p 0 1
    (mul_nonneg (by norm_num) Q.iO.le) oM
  have hd := M36.fmL g zero_le_one hQp
  simp only [Function.comp_apply, hp0, hp1, Q.cuI] at hd
  have hstrict : ENNReal.ofReal (2 * scale) * g0.metric.pathELength p 0 1 <
      ENNReal.ofReal (2 * scale) * ENNReal.ofReal r := by
    exact ENNReal.mul_lt_mul_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Q.iO)))
      ENNReal.ofReal_ne_top uj
  exact (hd.trans hlen).trans_lt (hstrict.trans_eq
    (ENNReal.ofReal_mul (mul_nonneg (by norm_num) Q.iO.le)).symm)
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qg M] [T3Space M]
theorem xuT
    {g h : RiemannianMetric 3 M} (N : nJ g) (E : d9 h)
    (o7 : E.carrier = N.j9.carrier)
    (yQ : E.dD = N.j9.dD)
    {b : ℝ} (fXq : 16 ≤ b) (hb : b < N.epsilon⁻¹)
    {gamma : ℝ → M} {s t : ℝ} (hst : s ≤ t)
    (kN : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc s t))
    (hmem : MapsTo gamma (Icc s t) N.carrier)
    (hstart : gamma s ∈ N.vQ)
    (ax8 : gamma t ∈ frontier (N.awn b)) :
    ∃ u ∈ Ico s t, gamma u ∈ E.lK ∧
      ENNReal.ofReal (8 * E.scale) ≤ h.pathELength gamma u t ∧
      h.edist (gamma u) E.center ≤ h.pathELength gamma u t := by
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let c := -N.epsilon⁻¹ / 2
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hc : -N.epsilon⁻¹ < c := by dsimp only [c]; linarith
  have hc0 : c < 0 := by dsimp only [c]; linarith
  have hb0 : 0 < b := by linarith
  have hcont : Ql (N.a9h c ∘ gamma) (Icc s t) :=
    (N.jPL hc (hc0.trans (hb0.trans hb))).comp
      kN.continuousOn hmem
  have fVF : N.a9h c (gamma s) = c :=
    N.ir6 (Or.inl hstart)
  have dcZ : N.a9h c (gamma t) = b :=
    N.jPM (by linarith) hb (hc0.trans hb0).le ax8
  obtain ⟨u, hu, ebC, aw7⟩ := hcont.jPN hst
    (by simpa only [Function.comp_apply, fVF] using hc0.le)
    (by simpa only [Function.comp_apply, dcZ] using hb0)
  change N.a9h c (gamma u) = 0 at ebC
  have htail : MapsTo gamma (Icc u t) E.carrier := by
    intro v hv
    have j8 : c < N.a9h c (gamma v) := by
      rcases hv.1.eq_or_lt with heq | hlt
      · subst v
        exact ebC.symm ▸ hc0
      · exact hc0.trans (aw7 v ⟨hlt, hv.2⟩)
    rw [o7]
    exact (N.dUe j8).1
  have huH : (E.dD (gamma u)).2 = 0 := by
    rw [yQ]
    exact (N.dUe (ebC.symm ▸ hc0)).2.symm.trans ebC
  have htH : (E.dD (gamma t)).2 = b := by
    rw [yQ]
    exact (N.dUe
      (dcZ.symm ▸ hc0.trans hb0)).2.symm.trans dcZ
  have agO : gamma u ∈ E.lK :=
    (M36.b2a E).mpr ⟨htail ⟨le_rfl, hu.2.le⟩, huH⟩
  have hA : 0 < 2 / E.scale := div_pos (by norm_num) E.iO
  have avZ := E.jPK hA.le
    (fun _ hx v => E.ir5 hx v) hu.2.le
    (kN.mono (Icc_subset_Icc_left hu.1)) htail
  rw [htH, huH, sub_zero, abs_of_pos hb0] at avZ
  have uj : ENNReal.ofReal (8 * E.scale) ≤ h.pathELength gamma u t := by
    apply (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top).mp
    apply le_trans _ avZ
    rw [← ENNReal.ofReal_mul hA.le,
      show (2 / E.scale) * (8 * E.scale) = 16 by field_simp [E.iO.ne']; ring]
    exact ENNReal.ofReal_le_ofReal fXq
  refine ⟨u, hu, agO, uj, ?_⟩
  apply (E.bR1 agO E.aay).trans
  apply le_trans _ uj
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) E.iO.le)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
variable {M : Type u} [Qb M] [Qc E₃ M]
  [Qe (𝓡 3) ∞ M] [T3Space M]
theorem xwX
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {lambda : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    {X : Type*} [Qb X] {T Q c : X → ℝ} {p0 : X}
    (hT : ContinuousAt T p0) (hQ : ContinuousAt Q p0) (hc : ContinuousAt c p0)
    (hc0 : c p0 = 0) (hQ0 : 0 < Q p0)
    (acR : a < T p0 - (Q p0)⁻¹) (htop : T p0 < b)
    (pH3 : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => Q p0 * awJ lambda 0
        (oP (F.metric (T p0 + u / Q p0)) N.cO) z v w)) :
    ∀ᶠ p in 𝓝 p0, 0 < Q p ∧ |c p| < (1 - lambda) * N.epsilon⁻¹ ∧
      (∀ u ∈ Icc (-1 : ℝ) 0, T p + u / Q p ∈ Icc a b) ∧
      aiP N.epsilon (Ioc (-1 : ℝ) 0)
        (fun u z v w => Q p * awJ lambda (c p)
          (oP (F.metric (T p + u / Q p)) N.cO) z v w) := by
  let D : ℝ → abl := fun u z v w => Q p0 *
    awJ lambda 0
      (oP (F.metric (T p0 + u / Q p0)) N.cO) z v w
  obtain ⟨eta, jh, cmi⟩ := lXF
    N.epsilon_pos (fun _ hu => hu.2) D pH3
  let K0 : Set V := ({0} : Set E₂) ×ˢ Icc (-N.epsilon⁻¹) N.epsilon⁻¹
  obtain ⟨A, hA, aUl⟩ := flJ
    (isCompact_Icc : Qm (Icc (-1 : ℝ) 0))
    (fun _ hu => hu.2.trans_lt zero_lt_one)
    (isCompact_singleton.prod isCompact_Icc : Qm K0) (Nat.floor N.epsilon⁻¹)
  let rho := eta / (A + 1)
  have jD : 0 < rho := div_pos jh (by positivity)
  have cQ : A * rho ≤ eta := by
    have heq : (A + 1) * rho = eta := by dsimp only [rho]; field_simp
    nlinarith only [heq, jD]
  filter_upwards [pH4 hab F N aaY
    hT hQ hc hc0 hQ0 acR htop (Nat.floor N.epsilon⁻¹) le_rfl jD] with p hp
  let B : ℝ → abl := fun u z v w => Q p *
    awJ lambda (c p)
      (oP (F.metric (T p + u / Q p)) N.cO) z v w
  have hB (u : ℝ) : akJ N.epsilon (B u) := by
    let G : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
      let G0 : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
        (F.metric (T p + u / Q p)).inner (N.cO z)
      let J : V →L[ℝ] E₃ := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z
      G0.bilinearComp J J
    have hG : akJ N.epsilon (fun z v w => G z v w) :=
      b2g
        (F.metric (T p + u / Q p)) N.acz
    exact (jTO
      N.epsilon_pos aaY hp.2.1 G hG).const_mul
  refine ⟨hp.1, hp.2.1, fun u hu => (hp.2.2 u hu).1, cmi B (fun u _ => hB u) ?_⟩
  intro u hu z hz k hk v
  have hcenter : (0, z.2) ∈ (chartAt E₂ z.1).target ×ˢ
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have h := aUl u (Ioc_subset_Icc_self hu) z.1 (B u) (D u) N.epsilon (hB u)
    (pH3.1 u hu) (0, z.2) ⟨mem_singleton 0, hz.1.le, hz.2.le⟩ hcenter rho jD.le
    (fun j hj i l => (hp.2.2 u (Ioc_subset_Icc_self hu)).2 z.1 z.2
      ⟨hz.1.le, hz.2.le⟩ j hj i l |>.le) k hk v
  simpa only [aVm] using h.trans cQ
theorem xwH
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {X : Type*} [Qb X] {T Q c : X → ℝ} {p0 : X}
    (hT : ContinuousAt T p0) (hQ : ContinuousAt Q p0) (hc : ContinuousAt c p0)
    (hc0 : c p0 = 0) (hQ0 : 0 < Q p0)
    (acR : a < T p0 - (Q p0)⁻¹) (htop : T p0 < b)
    (lZ : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => Q p0 *
        oP (F.metric (T p0 + u / Q p0)) N.cO z v w)) :
    ∃ lambda : ℝ, lambda ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ p in 𝓝 p0, 0 < Q p ∧ |c p| < (1 - lambda) * N.epsilon⁻¹ ∧
        (∀ u ∈ Icc (-1 : ℝ) 0, T p + u / Q p ∈ Icc a b) ∧
        aiP N.epsilon (Ioc (-1 : ℝ) 0)
          (fun u z v w => Q p * awJ lambda (c p)
            (oP (F.metric (T p + u / Q p)) N.cO) z v w) := by
  let B0 : ℝ → e8 → V →L[ℝ] V →L[ℝ] ℝ := fun u z =>
    let G0 : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
      (F.metric (T p0 + u / Q p0)).inner (N.cO z)
    let J : V →L[ℝ] E₃ := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z
    Q p0 • G0.bilinearComp J J
  have hB0 : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => B0 u z v w) := lZ
  obtain ⟨lambda, aaY, lXW⟩ := lXX
    N.epsilon_pos (fun _ hu => hu.2) B0 hB0
  have hzero : |(0 : ℝ)| < (1 - lambda) * N.epsilon⁻¹ := by
    rw [abs_zero]
    exact mul_pos (sub_pos.mpr aaY.2) (inv_pos.mpr N.epsilon_pos)
  exact ⟨lambda, aaY, xwX
    hab F N aaY hT hQ hc hc0 hQ0 acR htop (lXW 0 hzero)⟩
end PoincareMT.Proofs.je
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
noncomputable local instance afjR : Qx (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afjS : NormedSpace ℝ (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afjT : Qx Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afjU : NormedSpace ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem xQz
    (g : RiemannianMetric 3 E3) (D : aO g)
    {B : ℕ → E3 → Bilin} {C : E3 → Bilin} {U K : Set E3}
    (h : aCh B C atTop U)
    (hK : Qm K) (hKU : K ⊆ U) (m : ℕ) {eta : ℝ} (jh : 0 < eta) :
    ∃ bound : ℝ, bound < eta ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      (∑ j ∈ Finset.range (m + 1), g.acp
        (D.aaC
          (fun y (v : Fin 2 → E3) => B k y (v 0) (v 1) - C y (v 0) (v 1)) j) x ^ 2) ≤ bound := by
  have hg : aCh (fun _ : ℕ => g.jd)
      g.jd atTop U :=
    aCh.constant h.isOpen
      (fun x _ => (g.afL x).contDiffWithinAt)
  have hC : aCh (fun _ : ℕ => C) C atTop U :=
    aCh.constant h.isOpen h.smooth
  have hadd : ContDiff ℝ ∞ (fun z : Bilin × (Bilin × Bilin) => z.1 + (z.2.1 - z.2.2)) :=
    contDiff_fst.add (contDiff_snd.fst.sub contDiff_snd.snd)
  have hshift := (hg.prodMk (h.prodMk hC)).ev6
    isOpen_univ hadd.contDiffOn (fun _ _ => mem_univ _)
  simp only [Function.comp_def, sub_self, add_zero] at hshift
  obtain ⟨bound, hbound, htail⟩ :=
    rH.pqo g D hshift hK hKU m jh
  refine ⟨bound, hbound, ?_⟩
  filter_upwards [htail] with k hk x hx
  have heq : (fun y (v : Fin 2 → E3) =>
      (g.jd y + (B k y - C y)) (v 0) (v 1) -
        g.inner y (v 0) (v 1)) =
      (fun y v => B k y (v 0) (v 1) - C y (v 0) (v 1)) := by
    funext y v
    change g.inner y (v 0) (v 1) + (B k y (v 0) (v 1) - C y (v 0) (v 1)) -
      g.inner y (v 0) (v 1) = _
    ring
  have hxbound := hk x hx
  change (∑ j ∈ Finset.range (m + 1), g.acp
    (D.aaC
      (fun y (v : Fin 2 → E3) =>
        (g.jd y + (B k y - C y)) (v 0) (v 1) -
          g.inner y (v 0) (v 1)) j) x ^ 2) ≤ bound at hxbound
  rw [heq] at hxbound
  exact hxbound
theorem xQA
    {X : Type*} [Qb X] [Qc E3 X] [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 E3) (D : aO g)
    (gR : RiemannianMetric 3 X) (DR : aO gR)
    {f : E3 → X} {U : Set E3} (hU : IsOpen U)
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : E3,
      g.inner y u v = gR.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u)
        (mfderiv (𝓡 3) (𝓡 3) f y v))
    {B C : E3 → Bilin} (hB : Qj ℝ ∞ B U) (hC : Qj ℝ ∞ C U)
    (T : r6 3 X 2) (hT : vX T)
    (yA : ∀ y ∈ U, ∀ v : Fin 2 → E3,
      B y (v 0) (v 1) - C y (v 0) (v 1) =
        T (f y) (fun i => mfderiv (𝓡 3) (𝓡 3) f y (v i)))
    (m : ℕ) {x : E3} (hx : x ∈ U) :
    (∑ j ∈ Finset.range (m + 1), g.acp
      (D.aaC
        (fun y (v : Fin 2 → E3) => B y (v 0) (v 1) - C y (v 0) (v 1)) j) x ^ 2) =
      ∑ j ∈ Finset.range (m + 1),
        gR.acp (DR.aaC T j) (f x) ^ 2 := by
  obtain ⟨A, hA, heq⟩ := M36.flp hU (hB.sub hC) hx
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) heq)
  have hWU : W ⊆ U := fun y hy => (hWsub hy).1
  have hAT : ∀ᶠ y in 𝓝 x,
      (fun v : Fin 2 → E3 => A y (v 0) (v 1)) =
        (fun v => B y (v 0) (v 1) - C y (v 0) (v 1)) := by
    filter_upwards [heq] with y hy
    funext v
    rw [hy]
    rfl
  apply Finset.sum_congr rfl
  intro j _hj
  congr 1
  have hpoint :=
    (M36.eTz D hAT j).self_of_nhds
  have hnorm := rH.ppi D DR hW (hf.mono hWU)
    (fun y hy => hinv y (hWU hy)) (fun y hy => d7 y (hWU hy))
    (M36.ebg hA) hT (fun y hy v => by
      rw [(hWsub hy).2]
      exact yA y (hWU hy) v) j hxW
  apply Eq.trans ?_ hnorm
  unfold RiemannianMetric.acp
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro a _ha
  exact congrArg (fun T => (T (fun i => g.orthonormalBasis x (a i))) ^ 2) hpoint.symm
end PoincareMT.je
end
section
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M] [Qh M]
omit [Qh M] in
private theorem xN9 {g : RiemannianMetric 3 M}
    (N : d9 g) {x : M} (hx : x ∈ N.carrier) :
    (g.edist N.center x).toReal ≤ N.scale * Real.sqrt (1 + N.epsilon) *
      (2 * N.epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1)) := by
  have oQ := N.epsilon_pos
  have jg := N.iO
  have hcenter := N.abQ N.aay
  have iu1 := (N.aa3 N.center hcenter).2
  have ju := (N.aa3 x hx).2
  have hdiff : |(N.dD x).2 - (N.dD N.center).2| ≤
      2 * N.epsilon⁻¹ := by
    apply abs_le.mpr
    constructor <;> linarith [ju.1, ju.2, iu1.1, iu1.2]
  have hbound := (bqQ N.carrier N.center x).trans
    ((N.cma hcenter hx).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add hdiff le_rfl) (mul_nonneg N.iO.le (Real.sqrt_nonneg _)))))
  simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ N.scale * Real.sqrt (1 + N.epsilon) *
        (2 * N.epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1)))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
omit [Qd M] [Qg M] [T2Space M] in
private theorem l15 (g : RiemannianMetric 3 M) (x y z : M) :
    (g.edist x z).toReal ≤ (g.edist x y).toReal + (g.edist y z).toReal := by
  let := g.toMetricSpace
  exact dist_triangle x y z
omit [Qd M] [Qg M] [T2Space M] in
private theorem l16 (g : RiemannianMetric 3 M) (x y : M) :
    (g.edist x y).toReal = (g.edist y x).toReal := by
  let := g.toMetricSpace
  exact dist_comm x y
theorem xOa
    (g0 : RiemannianMetric 3 M) (g : ℕ → RiemannianMetric 3 M)
    (N : ∀ n, d9 (g n)) (hcomplete : ∀ n, mC (g n))
    (hsec : ∀ n, (N n).connection.ahW)
    {epsilon : ℝ} (cQ : epsilon ≤ 1 / 100)
    (hepsilon : ∀ n, (N n).epsilon = epsilon)
    (o y z : M) {D d : ℝ} (hD : 0 ≤ D) (hd : 10 * (D + 1) < d)
    (hoy : (g0.edist o y).toReal = d) (hyz : (g0.edist y z).toReal = d)
    (hoz : (g0.edist o z).toReal = 2 * d)
    (acM : ∀ n x w, (g0.edist x w).toReal ≤ ((g n).edist x w).toReal ∧
      ((g n).edist x w).toReal ≤ (g0.edist x w).toReal + D)
    (hcenter : Tendsto (fun n => ((g n).edist y (N n).center).toReal) atTop (𝓝 0))
    (jg : Tendsto (fun n => (N n).scale) atTop (𝓝 0)) : False := by
  let := g0.toMetricSpace
  have akF : 0 < d := lt_trans (by positivity) hd
  have hyo : y ≠ o := by
    intro h
    have hzero : d = 0 := by
      rw [h] at hoy
      simpa only [← g0.toMetricSpace_dist, dist_self] using hoy.symm
    linarith
  have l17 : y ≠ z := by
    intro h
    have hzero : d = 0 := by
      rw [h] at hyz
      simpa only [← g0.toMetricSpace_dist, dist_self] using hyz.symm
    linarith
  obtain ⟨c, r, eta, hr, jh, htarget, ho, hz, adr⟩ :=
    xOb g0 y o z hyo l17
  let K := Real.sqrt (1 + epsilon) *
    (2 * epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1))
  have oT : Tendsto (fun n => ((g n).edist y (N n).center).toReal +
      (N n).scale * K) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using hcenter.add (jg.mul_const K)
  obtain ⟨n, xOc, afgw⟩ := ((oT.eventually (gt_mem_nhds jh)).and
    (hcenter.eventually (gt_mem_nhds zero_lt_one))).exists
  have pN5 : (N n).carrier ⊆ g0.ball y eta := by
    intro x hx
    have ach := xN9 (N n) hx
    rw [hepsilon n, mul_assoc] at ach
    have hdist : (g0.edist y x).toReal < eta :=
      (acM n y x).1.trans_lt (((l15 (g n) y (N n).center x).trans
        (add_le_add le_rfl ach)).trans_lt xOc)
    rw [← g0.toMetricSpace_ball]
    simpa only [mem_ball, dist_comm, g0.toMetricSpace_dist] using hdist
  have w7 : (N n).carrier ⊆ c.source := fun x hx =>
    (adr (pN5 hx)).1
  have hball : c '' (N n).carrier ⊆ ball 0 r := by
    rintro _ ⟨x, hx, rfl⟩
    exact (adr (pN5 hx)).2
  have ha : ((g n).edist (N n).center o).toReal ≤ d + D + 1 := by
    have htri := l15 (g n) (N n).center y o
    rw [l16 (g n) (N n).center y] at htri
    have hdist := (acM n y o).2
    rw [l16 g0 y o, hoy] at hdist
    linarith
  have hb : ((g n).edist (N n).center z).toReal ≤ d + D + 1 := by
    have htri := l15 (g n) (N n).center y z
    rw [l16 (g n) (N n).center y] at htri
    have hdist := (acM n y z).2
    rw [hyz] at hdist
    linarith
  have hc : 2 * d ≤ ((g n).edist o z).toReal := by
    simpa only [hoz] using (acM n o z).1
  have l18 : 0 ≤ d + D + 1 := by positivity
  have afgx := (sq_le_sq₀ ENNReal.toReal_nonneg l18).mpr ha
  have afgy := (sq_le_sq₀ ENNReal.toReal_nonneg l18).mpr hb
  have afgz := (sq_le_sq₀ (show 0 ≤ 2 * d by positivity)
    ENNReal.toReal_nonneg).mpr hc
  have xg : d + D + 1 ≤ (11 / 10 : ℝ) * d := by linarith
  have afgA := (sq_le_sq₀ l18 (by positivity)).mpr xg
  have aMf : ((g n).edist (N n).center o).toReal ^ 2 +
      ((g n).edist (N n).center z).toReal ^ 2 ≤ ((g n).edist o z).toReal ^ 2 := by
    nlinarith [sq_nonneg d]
  exact xOd (N n) (hcomplete n) (hsec n)
    ((hepsilon n).symm ▸ cQ) c w7 hr htarget hball o z ho hz aMf
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {g0 : k5}
  {K : agd} {I : aPV K g}
noncomputable def xtN (R : aCQ g0 I) :
    Qt (𝓡 3) (𝓡 3) M R.output.carrier ∞ := by
  let U := I.b9.region (-I.b9.epsilon⁻¹) 0
  have hsub : U ⊆ I.b9.region (-I.b9.epsilon⁻¹) 1 :=
    fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.trans zero_lt_one⟩
  have hf := R.cCe.mono hsub
  have hi := R.eb3.mono (image_mono hsub)
  have hleft : LeftInvOn R.bm5 R.collapse U :=
    fun _ hx => R.b6U (hsub hx)
  exact {
    toFun := R.collapse
    invFun := R.bm5
    source := U
    target := R.collapse '' U
    map_source' := fun _ hx => mem_image_of_mem _ hx
    map_target' := by
      rintro _ ⟨x, hx, rfl⟩
      rwa [hleft hx]
    left_inv' := fun _ hx => hleft hx
    right_inv' := fun _ hy => R.eUC (image_subset_range _ _ hy)
    open_source := M36.bXK I.b9 _ _
    open_target := Poincare.ev4
      (M36.bXK I.b9 _ _) hf hi hleft
    contMDiffOn_toFun := hf
    contMDiffOn_invFun := hi }
variable [Qd M] [Qg M] [T3Space M] [SecondCountableTopology M]
theorem xtO (R : aCQ g0 I)
    {A : Set M} (hA : MeasurableSet A)
    (hAU : A ⊆ I.b9.region (-I.b9.epsilon⁻¹) 0) :
    m7 R.metric (R.collapse '' A) = m7 g A := by
  let e := xtN R
  have hmap : (e.toOpenPartialHomeomorph : M → R.output.carrier) = R.collapse := rfl
  have hnorm (x : M) (hx : x ∈ e.source) (v : Qf (𝓡 3) x) :
      R.metric.cV (R.collapse x)
        (mfderiv (𝓡 3) (𝓡 3) R.collapse x v) = g.cV x v :=
    congrArg Real.sqrt (R.bTJ x (Or.inl hx) v v)
  have hf := e.contMDiffOn.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hi := e.contMDiffOn_invFun.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have j4 := nD.dEt
    g R.metric e.toOpenPartialHomeomorph hf (C := 1) zero_lt_one
    (fun x hx v => by
      change R.metric.cV (R.collapse x)
        (mfderiv (𝓡 3) (𝓡 3) R.collapse x v) ≤ 1 * g.cV x v
      simpa only [one_mul] using (hnorm x hx v).le) hA hAU
  have jG := nD.irX
    g R.metric e.toOpenPartialHomeomorph hf hi (C := 1) zero_lt_one
    (fun x hx v => by
      change g.cV x v ≤ 1 * R.metric.cV (R.collapse x)
        (mfderiv (𝓡 3) (𝓡 3) R.collapse x v)
      simpa only [one_mul] using (hnorm x hx v).ge) hA hAU
  exact le_antisymm
    (by simpa only [hmap, ENNReal.ofReal_one, one_pow, one_mul] using j4)
    (by simpa only [hmap, ENNReal.ofReal_one, one_pow, one_mul] using jG)
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {g0 : k5}
  {K : agd} {I : aPV K g}
private theorem pGU : 1 < I.b9.epsilon⁻¹ := by
  rw [inv_eq_one_div]
  apply (lt_div_iff₀ I.b9.epsilon_pos).mpr
  linarith [I.b9.aiJ]
private theorem lW7 (R : aCQ g0 I)
    {z : e8} (hz : z.2 ∈ Ioo (-I.b9.epsilon⁻¹) 1) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (R.collapse ∘ I.b9.cO) z := by
  have hdom : z ∈ I.b9.acG :=
    ⟨mem_univ _, hz.1, hz.2.trans pGU⟩
  have hx : I.b9.cO z ∈ I.b9.region (-I.b9.epsilon⁻¹) 1 := by
    refine ⟨M36.b6y I.b9 z hdom, ?_⟩
    simpa only [M36.bPV I.b9 z hdom, mem_Ioo] using hz
  exact (R.cCe.contMDiffAt
    ((M36.bXK I.b9 _ _).mem_nhds hx)).comp z
      (M36.cSZ I.b9 hdom)
private theorem pGV (R : aCQ g0 I)
    {z : e8} (hz : z.2 ∈ Ioc (-I.b9.epsilon⁻¹) 0)
    (v : aiK z) :
    oP R.metric (R.collapse ∘ I.b9.cO) z v v =
      oP g I.b9.cO z v v := by
  have hdom : z ∈ I.b9.acG :=
    ⟨mem_univ _, hz.1, hz.2.trans_lt (inv_pos.mpr I.b9.epsilon_pos)⟩
  have hx : I.b9.cO z ∈ I.b9.region (-I.b9.epsilon⁻¹) 1 := by
    refine ⟨M36.b6y I.b9 z hdom, ?_⟩
    simpa only [M36.bPV I.b9 z hdom, mem_Ioo] using
      (show z.2 ∈ Ioo (-I.b9.epsilon⁻¹) 1 from ⟨hz.1, hz.2.trans_lt zero_lt_one⟩)
  have hret : I.b9.cO z ∈
      I.b9.region (-I.b9.epsilon⁻¹) 0 ∪ I.b9.lK := by
    apply (M36.gGW I.b9).mpr
    refine ⟨hx.1, ?_⟩
    simpa only [M36.bPV I.b9 z hdom] using hz.2
  have hf := (R.cCe.contMDiffAt
    ((M36.bXK I.b9 _ _).mem_nhds hx)).mdifferentiableAt (by simp)
  have hi := (M36.cSZ I.b9 hdom).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z hf hi v
  dsimp only [oP]
  rw [hd]
  exact R.bTJ _ hret _ _
variable [Qd M] [Qg M] [T3Space M]
theorem xtP (R : aCQ g0 I)
    (q r : aZ) :
    R.metric.edist (R.collapse (I.b9.cO (q, 0)))
      (R.collapse (I.b9.cO (r, 0))) ≤
      ENNReal.ofReal (I.b9.scale * Real.sqrt (1 + I.b9.epsilon)) *
        wI.b6X.edist q r := by
  let N := I.b9
  let theta := R.collapse ∘ N.cO
  have hzero : (0 : ℝ) ∈ Ioc (-N.epsilon⁻¹) 0 :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), le_rfl⟩
  have jU (q : aZ) :
      ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ theta (q, 0) :=
    lW7 R ⟨hzero.1, zero_lt_one⟩
  let F : aZ → R.output.carrier := fun q => theta (q, 0)
  have hF : Qp (𝓡 2) (𝓡 3) 1 F := by
    intro q
    exact ((jU q).comp q
      (contMDiffAt_id.prodMk contMDiffAt_const)).of_le
        (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hderiv (q : aZ) (v : Qf (𝓡 2) q) :
      mfderiv (𝓡 2) (𝓡 3) F q v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) theta (q, 0) (v, 0) := by
    dsimp only [TangentSpace] at v ⊢
    change mfderiv (𝓡 2) (𝓡 3)
      (theta ∘ fun q : aZ => (q, (0 : ℝ))) q v = _
    have h := mfderiv_comp_apply q ((jU q).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
    simp only [id_eq, mfderiv_prod_left] at h
    exact h
  let C := N.scale * Real.sqrt (1 + N.epsilon)
  have aeB : 0 ≤ 1 + N.epsilon := by linarith [N.epsilon_pos]
  have hC : 0 < C := mul_pos N.iO
    (Real.sqrt_pos.mpr (by linarith [N.epsilon_pos]))
  have cSy : C ^ 2 = (1 + N.epsilon) * N.scale ^ 2 := by
    dsimp [C]
    rw [mul_pow, Real.sq_sqrt aeB]
    ring
  have hbound (q : aZ) (v : Qf (𝓡 2) q) :
      R.metric.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v)
        (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
        C ^ 2 * wI.b6X.inner q v v := by
    have h := (N.bAA (z := (q, 0))
      ⟨hzero.1, inv_pos.mpr N.epsilon_pos⟩ (v, 0)).2
    rw [← pGV R hzero (v, 0)] at h
    rw [hderiv, cSy]
    simpa only [F, theta, wI.b6X, a0l,
      oP, ada,
      Poincare.Geometry.Riemannian.akh.buU,
      RiemannianMetric.a8E, sub_zero, mul_one, zero_mul,
      add_zero, mul_assoc] using h
  exact wI.b6X.bSm R.metric hF hC hbound q r
theorem xtQ (R : aCQ g0 I)
    (q : aZ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 0) :
    R.metric.edist (R.collapse (I.b9.cO (q, 0)))
      (R.collapse (I.b9.cO (q, z))) ≤
      ENNReal.ofReal (I.b9.scale * Real.sqrt (1 + I.b9.epsilon) * |z|) := by
  let N := I.b9
  let theta := R.collapse ∘ N.cO
  let gamma : ℝ → R.output.carrier := fun t => theta (q, t)
  let C := N.scale * Real.sqrt (1 + N.epsilon)
  have kN : Qi 𝓘(ℝ, ℝ) (𝓡 3) ∞ gamma (Ioo (-N.epsilon⁻¹) 1) := by
    intro t ht
    exact ((lW7 R (z := (q, t)) ht).comp t
      (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  have hI : Icc z 0 ⊆ Ioo (-N.epsilon⁻¹) 1 := by
    intro t ht
    constructor <;> linarith [hz.1, ht.1, ht.2, pGU (I := I)]
  have oM (t : ℝ) (ht : t ∈ Icc z 0) :
      R.metric.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1) ≤ C := by
    have jU := lW7 R (z := (q, t)) (hI ht)
    have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1 =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) theta (q, t) (0, 1) := by
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (theta ∘ fun t : ℝ => (q, t)) t 1 = _
      rw [mfderiv_comp_apply t (jU.mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
      simp only [mfderiv_prod_right]
      rfl
    have h := (N.bAA (z := (q, t))
      ⟨(hI ht).1, ht.2.trans_lt (inv_pos.mpr N.epsilon_pos)⟩ (0, 1)).2
    rw [← pGV R ⟨(hI ht).1, ht.2⟩ (0, 1)] at h
    have hinner : R.metric.inner (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1) ≤ C ^ 2 := by
      rw [hd]
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos])]
      simpa only [gamma, theta, oP, ada,
        Poincare.Geometry.Riemannian.akh.buU,
        RiemannianMetric.a8E, map_zero, inner_zero_left,
        mul_zero, zero_mul, zero_add, one_mul, mul_one, mul_comm] using h
    exact (Real.sqrt_le_sqrt hinner).trans_eq
      (Real.sqrt_sq (mul_nonneg N.iO.le (Real.sqrt_nonneg _)))
  have h := R.metric.eo7 hz.2 isOpen_Ioo hI kN
    (mul_nonneg N.iO.le (Real.sqrt_nonneg _)) oM
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : R.output.carrier → Type _) :=
    ⟨R.metric.toRiemannianMetric⟩
  change R.metric.edist (gamma 0) (gamma z) ≤ _
  rw [show R.metric.edist (gamma 0) (gamma z) = R.metric.edist (gamma z) (gamma 0) from
    Manifold.riemannianEDist_comm]
  simpa only [zero_sub, abs_of_nonpos hz.2] using h
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {g0 : k5}
  {K : agd} {I : aPV K g}
theorem xtR (R : aCQ g0 I)
    {x : M} (hx : x ∈ I.b9.region (-I.b9.epsilon⁻¹) 0) :
    R.connection.aF (R.collapse x) = I.b9.connection.aF x := by
  have hsub : I.b9.region (-I.b9.epsilon⁻¹) 0 ⊆
      I.b9.region (-I.b9.epsilon⁻¹) 1 :=
    fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.trans zero_lt_one⟩
  exact (I.b9.connection.av9 R.connection
    (M36.bXK I.b9 _ _) (R.cCe.mono hsub)
    (fun y hy v w => (R.bTJ y (Or.inl hy) v w).symm) hx).symm
theorem xtS (R : aCQ g0 I)
    (q : aZ) :
    R.connection.aF (R.collapse (I.b9.cO (q, 0))) =
      I.b9.connection.aF (I.b9.cO (q, 0)) := by
  let N := I.b9
  have hinv : (1 : ℝ) < N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ N.epsilon_pos).mpr
    linarith [N.aiJ]
  let gamma : ℝ → M := fun s => N.cO (q, s)
  have aae (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
      (q, s) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2]⟩
  have kN : Qi 𝓘(ℝ, ℝ) (𝓡 3) ∞ gamma (Icc (-1) 0) :=
    N.acz.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn aae
  have wD (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) :
      gamma s ∈ N.region (-N.epsilon⁻¹) 1 := by
    refine ⟨M36.b6y N _ (aae s hs), ?_, ?_⟩
    · rw [M36.bPV N _ (aae s hs)]
      exact (aae s hs).2.1
    · rw [M36.bPV N _ (aae s hs)]
      exact hs.2.trans_lt zero_lt_one
  have hpost : Ql (fun s => R.connection.aF (R.collapse (gamma s)))
      (Icc (-1 : ℝ) 0) :=
    (nD.atH R.connection).continuous.comp_continuousOn
      (R.cCe.continuousOn.comp kN.continuousOn wD)
  have hpre : Ql (fun s => N.connection.aF (gamma s))
      (Icc (-1 : ℝ) 0) :=
    (nD.atH N.connection).continuous.comp_continuousOn kN.continuousOn
  have heq : EqOn (fun s => R.connection.aF (R.collapse (gamma s)))
      (fun s => N.connection.aF (gamma s)) (Ioo (-1 : ℝ) 0) := by
    intro s hs
    apply xtR R
    refine ⟨(wD s ⟨hs.1.le, hs.2.le⟩).1,
      (wD s ⟨hs.1.le, hs.2.le⟩).2.1, ?_⟩
    rw [M36.bPV N _ (aae s ⟨hs.1.le, hs.2.le⟩)]
    exact hs.2
  exact heq.of_subset_closure hpost hpre Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]) (by norm_num : (0 : ℝ) ∈ Icc (-1) 0)
theorem xtT (R : aCQ g0 I) :
    R.connection.aF (R.collapse I.b9.center) = I.b9.scale⁻¹ ^ 2 := by
  obtain ⟨⟨q, z⟩, ⟨_, hz⟩, hq⟩ :=
    I.b9.amF ▸ I.b9.aay
  have hz0 : z = 0 := hz
  subst z
  have h := xtS R q
  rw [hq] at h
  rw [h, I.b9.aye, inv_pow,
    ← Real.rpow_mul_natCast I.b9.aiy.le (-1 / 2) 2]
  norm_num [Real.rpow_neg_one]
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open M36
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xpE (N : d9 g) :
    Qp (𝓡 2) (𝓡 3) ∞ (fun theta => N.cO (theta, 0)) ∧
      range (fun theta => N.cO (theta, 0)) = N.lK ∧
      Qm N.lK ∧ N.lK.Nonempty := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have hf : Qp (𝓡 2) (𝓡 3) ∞ (fun theta => N.cO (theta, 0)) := by
    intro theta
    exact (cSZ N ⟨mem_univ _, hzero⟩).comp theta
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
  have hrange : range (fun theta => N.cO (theta, 0)) = N.lK := by
    rw [N.amF]
    ext x
    constructor
    · rintro ⟨theta, rfl⟩
      exact ⟨(theta, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨theta, s⟩, hs, rfl⟩
      have h0 : s = 0 := hs.2
      exact ⟨theta, by rw [h0]⟩
  refine ⟨hf, hrange, ?_, ⟨N.center, N.aay⟩⟩
  rw [← hrange]
  exact isCompact_range hf.continuous
theorem pFe
    (N : d9 g) (theta : aZ)
    (v : Qa ℝ (Fin 3)) (hv : ahr v = 0) :
    mfderiv (𝓡 2) (𝓡 3) (fun theta => N.cO (theta, 0)) theta
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) theta).symm 0
        (aDs v)) =
      mfderiv (𝓡 3) (𝓡 3) (aku N theta 0) 0 v := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have hmap := (cSZ N (z := (theta, 0))
    ⟨mem_univ theta, hzero⟩).mdifferentiableAt
    (by simp)
  have hinc : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun theta : aZ => (theta, (0 : ℝ))) theta :=
    ((contMDiff_id (n := ∞)).prodMk contMDiff_const).mdifferentiableAt (by simp)
  have hd := mfderiv_comp theta hmap hinc
  have hi := mfderiv_prodMk
    (mdifferentiableAt_id (I := 𝓡 2) (x := theta))
    (mdifferentiableAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x := theta) (c := (0 : ℝ)))
  rw [mfderiv_id, mfderiv_const] at hi
  simp only [id_eq] at hi
  rw [hi] at hd
  rw [dpN N theta 0 (bmU N hzero),
    dTs, map_zero, hv]
  change (mfderiv (𝓡 2) (𝓡 3)
    (N.cO ∘ fun theta : aZ => (theta, (0 : ℝ))) theta) _ = _
  rw [hd]
  rfl
end PoincareMT.je
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem xsb
    {n : ℕ} {ι : Type*} {P : ι → Type*} {M : Type*}
    [∀ i, TopologicalSpace (P i)] [TopologicalSpace M]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [∀ i, IsManifold (𝓡 n) ∞ (P i)] [IsManifold (𝓡 n) ∞ M]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY n (P i) (Icc (-tau i) 0))
    (q : ∀ i, P i → M)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hinv : ∀ i j t, t ∈ Icc (-tau i) 0 → t ∈ Icc (-tau j) 0 →
      ∀ (x : P i) (y : P j), q i x = q j y →
      ∀ (a b : TangentSpace (𝓡 n) x) (c d : TangentSpace (𝓡 n) y),
        mfderiv (𝓡 n) (𝓡 n) (q i) x a = mfderiv (𝓡 n) (𝓡 n) (q j) y c →
        mfderiv (𝓡 n) (𝓡 n) (q i) x b = mfderiv (𝓡 n) (𝓡 n) (q j) y d →
        ((F i).metric t).inner x a b = ((F j).metric t).inner y c d)
    (g : RiemannianMetric n M)
    (yP : ∀ i (x : P i) (a b : TangentSpace (𝓡 n) x),
      ((F i).metric 0).inner x a b = g.inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (E : ℕ → Set M) (hE : ∀ j, IsOpen (E j))
    (hconnected : ∀ j, IsConnected (E j))
    (hcompact : ∀ j, IsCompact (closure (E j)))
    (aF5 : ∀ j, closure (E j) ⊆ E (j + 1))
    (aJ2 : (⋃ j, E j) = univ) :
    let U : ℕ → Opens M := fun j => ⟨E j, hE j⟩
    ∃ (s : ℕ → Finset ι) (delta : ℕ → ℝ),
      (∀ j, (s j).Nonempty) ∧
      (∀ j, closure (E j) ⊆ ⋃ i ∈ s j, range (q i)) ∧
      (∀ j, 0 < delta j) ∧ (∀ j i, i ∈ s j → delta j < tau i) ∧
      ∃ G : ∀ j, bY n (U j) (Icc (-delta j) 0),
        (∀ j (y : U j) (v w : TangentSpace (𝓡 n) y),
          ((G j).metric 0).inner y v w = g.inner y.val v w) ∧
        (∀ j t, t ∈ Icc (-delta j) 0 → ∀ i, t ∈ Icc (-tau i) 0 →
          ∀ (x : P i) (hx : q i x ∈ U j) (a b : TangentSpace (𝓡 n) x),
            ((F i).metric t).inner x a b = ((G j).metric t).inner ⟨q i x, hx⟩
              (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
              (mfderiv (𝓡 n) (𝓡 n) (q i) x b)) ∧
        (∀ j l t, t ∈ Icc (-delta j) 0 → t ∈ Icc (-delta l) 0 →
          ∀ (y : M) (hyj : y ∈ U j) (hyl : y ∈ U l)
            (v w : EuclideanSpace ℝ (Fin n)),
            ((G j).metric t).inner ⟨y, hyj⟩ v w =
              ((G l).metric t).inner ⟨y, hyl⟩ v w) ∧
        (∀ x y z : M, ∃ j, x ∈ U j ∧ y ∈ U j ∧ z ∈ U j) := by
  classical
  let U : ℕ → Opens M := fun j => ⟨E j, hE j⟩
  have hex (j : ℕ) := xrI tau kB F q hq hcover
    hinv g yP (U j) (hconnected j).nonempty (hcompact j)
  choose s hsne hs delta hdelta htime G hzero yA using hex
  refine ⟨s, delta, hsne, hs, hdelta, htime, G, ?_, yA, ?_, ?_⟩
  · intro j y v w
    rw [hzero j, RiemannianMetric.eod]
    simp only [Poincare.Geometry.Manifold.ahV.bVA]
  · intro j l t htj htl y hyj hyl v w
    apply xr9 tau F q hq (U j) (U l)
      (s j) ?_ (delta j) (delta l) (htime j) (G j) (G l)
      (yA j) (yA l) t htj htl y hyj hyl v w
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs j (subset_closure hz))
    obtain ⟨his, x, hx⟩ := mem_iUnion.mp hi
    exact ⟨i, his, x, hx⟩
  · have hmono : Monotone E := monotone_nat_of_le_succ fun j =>
      subset_closure.trans (aF5 j)
    exact pFi U hmono aJ2
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
noncomputable def fmU (a ρ : ℝ) : ℝ := Real.sqrt a * (ρ / 4)
theorem lWK {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    0 < fmU a ρ := by
  unfold fmU
  positivity
variable {M : Type u} [Qb M] [Qc E M]
  [Qe (𝓡 3) ∞ M] [T2Space M]
theorem lWL
    (h : RiemannianMetric 3 M) (Φ : Qt (𝓡 3) (𝓡 3) E M ∞)
    {R ρ a : ℝ} (hsource : Φ.source = Metric.ball 0 R)
    (hρ : 0 < ρ) (hρR : 2 * ρ < R) (ha : 0 < a)
    (jG : ∀ z ∈ Metric.closedBall 0 (2 * ρ), ∀ v,
      a * ‖v‖ ^ 2 ≤ h.c7 Φ z v v)
    {x : E} (hx : x ∈ Metric.ball 0 (3 * ρ / 2)) :
    Qm (closure (h.ball (Φ x) (fmU a ρ))) ∧
      h.ball (Φ x) (fmU a ρ) ⊆ Φ '' Metric.ball 0 R := by
  let V : Set E := Metric.ball x (ρ / 4)
  have eUR : IsOpen V := Metric.isOpen_ball
  have hleft (z : E) (hz : z ∈ Φ.source) :
      Φ.symm.toPartialEquiv (Φ.toPartialEquiv z) = z := Φ.left_inv hz
  have hδ : 0 < ρ / 4 := by positivity
  have hcl : closure V ⊆ Metric.closedBall x (ρ / 4) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have htwo : closure V ⊆ Metric.closedBall 0 (2 * ρ) := by
    intro z hz
    have hd := dist_triangle z x 0
    have hz' : dist z x ≤ ρ / 4 := hcl hz
    have hx' : dist x 0 < 3 * ρ / 2 := hx
    change dist z 0 ≤ 2 * ρ
    linarith
  have hsub : closure V ⊆ Φ.source := by
    rw [hsource]
    exact htwo.trans (Metric.closedBall_subset_ball hρR)
  have hcompact : Qm (closure V) :=
    (isCompact_closedBall x (ρ / 4)).of_isClosed_subset isClosed_closure hcl
  let O : Set M := Φ '' V
  have hO : IsOpen O := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    Metric.isOpen_ball (subset_closure.trans hsub)
  have hc := Φ.toOpenPartialHomeomorph.eTH hcompact hsub
  have hf := Φ.toOpenPartialHomeomorph.iqR
    Metric.isOpen_ball hcompact hsub
  change Φ '' closure V = closure O at hc
  change Φ '' frontier V = frontier O at hf
  have hOc : Qm (closure O) := by
    rw [← hc]
    exact hcompact.image_of_continuousOn (Φ.toOpenPartialHomeomorph.continuousOn.mono hsub)
  have htarget : closure O ⊆ Φ.target := by
    rw [← hc]
    rintro _ ⟨z, hz, rfl⟩
    exact Φ.map_source (hsub hz)
  have hxV : x ∈ V := Metric.mem_ball_self hδ
  have hxs : x ∈ Φ.source := hsub (subset_closure hxV)
  let kE := aEY (RiemannianMetric.aFI 3) a ha
  have hsmooth : ∀ y ∈ closure O, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ.symm y :=
    fun y hy => Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (htarget hy))
  have d7 : ∀ y ∈ closure O, ∀ v : Qf (𝓡 3) y,
      kE.inner (Φ.symm y) (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v)
        (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v) ≤ h.inner y v v := by
    intro y hy v
    have hyt := htarget hy
    have he : Φ.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩
    have hd := congrArg (fun A => A v) (he.comp_symm_deriv hyt)
    have hpre : Φ.symm y ∈ closure V := by
      rw [← hc] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa only [hleft z (hsub hz)] using hz
    have hb := jG (Φ.symm y) (htwo hpre) (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v)
    change a * ‖mfderiv (𝓡 3) (𝓡 3) Φ.symm y v‖ ^ 2 ≤
      h.inner (Φ (Φ.symm y))
        (mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm y) (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v))
        (mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm y) (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v)) at hb
    change mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm y)
      (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v) = v at hd
    have hright : Φ.toPartialEquiv (Φ.symm.toPartialEquiv y) = y := Φ.right_inv hyt
    rw [hd, hright] at hb
    simpa only [kE, dpM, RiemannianMetric.a8E,
      real_inner_self_eq_norm_sq] using hb
  have fq : ∀ y ∈ frontier O,
      ENNReal.ofReal (fmU a ρ) ≤ kE.edist (Φ.symm (Φ x)) (Φ.symm y) := by
    intro y hy
    rw [← hf] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have bi6 : z ∉ V := by simpa only [eUR.interior_eq] using hz.2
    have hdist : ρ / 4 ≤ dist x z := by
      simpa only [V, Metric.mem_ball, dist_comm, not_lt] using bi6
    rw [hleft x hxs, hleft z (hsub hz.1)]
    change ENNReal.ofReal (Real.sqrt a * (ρ / 4)) ≤
      (aEY (RiemannianMetric.aFI 3) a ha).edist x z
    rw [iqQ, RiemannianMetric.epf,
      edist_dist, ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hdist) _
  have hball := h.fUQ kE Φ.symm hO
    (mem_image_of_mem Φ hxV) hsmooth d7 fq
  refine ⟨h.wLt kE Φ.symm hO hOc
    (mem_image_of_mem Φ hxV) hsmooth d7 fq, ?_⟩
  apply hball.trans (image_mono ?_)
  exact (subset_closure.trans hsub).trans (by rw [hsource])
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qc E M]
  [Qe (𝓡 3) ∞ M]
theorem xs4
    (g : RiemannianMetric 3 M) {R rho : ℝ} (C : bm7 g R)
    (jD : 0 < rho) (atx : 2 * rho < R)
    (hbound : ∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 C.chart x v v ∧
        g.c7 C.chart x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ Metric.ball 0 (rho / 2))
    (hy : y ∈ Metric.ball 0 (rho / 2)) :
    (1 / 2 : ℝ) * dist x y ≤ (g.edist (C.chart x) (C.chart y)).toReal ∧
      (g.edist (C.chart x) (C.chart y)).toReal ≤ (3 / 2 : ℝ) * dist x y := by
  have cQ : Metric.ball (0 : E) (3 * (rho / 2)) ⊆
      Metric.closedBall 0 (2 * rho) :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  have hxR : x ∈ Metric.ball (0 : E) R :=
    Metric.ball_subset_ball (by linarith) hx
  have hyR : y ∈ Metric.ball (0 : E) R :=
    Metric.ball_subset_ball (by linarith) hy
  have hfinite : g.edist (C.chart x) (C.chart y) ≠ ⊤ := by
    apply ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    calc
      _ ≤ g.edist (C.chart x) C.centre + g.edist C.centre (C.chart y) :=
        M36.cuN g _ _ _
      _ = ENNReal.ofReal ‖x‖ + ENNReal.ofReal ‖y‖ := by
        rw [show g.edist (C.chart x) C.centre = g.edist C.centre (C.chart x) by
          let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
            ⟨g.toRiemannianMetric⟩
          exact Manifold.riemannianEDist_comm,
          C.distance x hxR, C.distance y hyR]
  constructor
  · have h := g.nZo C.centre C.chart
      (by positivity : 0 < rho / 2) (by linarith : 3 * (rho / 2) ≤ R)
      (by norm_num : (0 : ℝ) < 1 / 4) C.source C.target C.distance
      (fun z hz v => (hbound z (cQ hz) v).1) hx hy
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) h
    have yT : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [yT, edist_dist, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal dist_nonneg] at hreal
    norm_num at hreal
    linarith only [hreal]
  · have h := g.toReal_edist_le_of_pullback_upper Metric.isOpen_ball
      (convex_ball (0 : E) (rho / 2))
      (C.smooth.mono (Metric.ball_subset_ball (by linarith : rho / 2 ≤ R)))
      (by norm_num : (0 : ℝ) ≤ 9 / 4)
      (fun z hz v => (hbound z (cQ (Metric.ball_subset_ball (by linarith) hz)) v).2)
      hx hy
    have yT : Real.sqrt ((9 : ℝ) / 4) = 3 / 2 := by
      rw [show (9 : ℝ) / 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [yT] using h
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qb M] [Qc E M]
  [Qe (𝓡 3) ∞ M]
private theorem xti
    (g : RiemannianMetric 3 M) (dQ : E → M) (p : M) (L : E ≃L[ℝ] E)
    {R ρ : ℝ} (hρR : ρ < R) (hzero : dQ 0 = p)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 3) p).symm
      (extChartAt (𝓡 3) p p) (L v) (L w) = inner ℝ v w)
    (hd : HasFDerivAt (fun w => extChartAt (𝓡 3) p (dQ w)) L.toContinuousLinearMap 0)
    (ow : ∀ w ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => dQ (t • w)) {t | t • w ∈ Metric.ball 0 R})
    {w : E} (hw : w ∈ Metric.ball 0 ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g.cV (dQ (t • w))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => dQ (s • w)) t 1) = ‖w‖ := by
  by_cases hw0 : w = 0
  · subst w
    have heq : (fun s : ℝ => dQ (s • (0 : E))) = fun _ : ℝ => dQ 0 := by
      funext s
      congr 1
      exact smul_zero s
    rw [heq, mfderiv_const]
    simp [RiemannianMetric.cV]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwρ : ‖w‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  let d := ρ / ‖w‖
  have hd1 : 1 < d := (lt_div_iff₀ hn).mpr (by simpa using hwρ)
  have hγ : g.og (fun s : ℝ => dQ (s • w)) (Ioo (-d) d) := by
    intro s hs
    apply ow w (Metric.ball_subset_ball hρR.le hw) s
    have habs : |s| < d := abs_lt.mpr hs
    have hmul := mul_lt_mul_of_pos_right habs hn
    have hdw : d * ‖w‖ = ρ := div_mul_cancel₀ ρ hn.ne'
    rw [hdw] at hmul
    simpa only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_eq_abs] using! hmul.trans hρR
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := by constructor <;> linarith
  have ht' : t ∈ Ioo (-d) d := by constructor <;> linarith [ht.1, ht.2]
  have hstart : dQ ((0 : ℝ) • w) = p := by simpa only [zero_smul] using hzero
  have hderiv : Qw (fun s : ℝ => extChartAt (𝓡 3) p (dQ (s • w))) (L w) 0 := by
    simpa only [Function.comp_def, one_smul, id_eq] using!
      hd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id 0).smul_const w) (by simp)
  obtain ⟨c, hc⟩ := hγ.bxo (h0.1.trans h0.2)
  have hc0 := hc 0 h0
  rw [hγ.bVJ h0 hstart hderiv, hL,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)] at hc0
  exact (hc t ht').trans hc0.symm
variable [Qd M] [Qg M] [T3Space M] [SecondCountableTopology M]
theorem pGG
    (g : RiemannianMetric 3 M) (D : aO g) (p0 p : M)
    {A R r K v : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hr : 0 < r) (hv : 0 < v)
    (hAR : A ≤ R) (hAr : A + r ≤ R) (hp : p ∈ g.ball p0 A)
    (hcompact : IsCompact (closure (g.ball p0 (5 * R))))
    (kq : ∀ x ∈ g.ball p0 (5 * R), D.iQ x ≤ K)
    (hvol : ENNReal.ofReal v ≤ g.e6 (g.ball p0 r)) :
    let ρ := RiemannianMetric.bz2 3 K R v
    0 < ρ ∧ ρ < R ∧ ∃ C : bm7 g ρ, C.centre = p := by
  obtain ⟨hρ, hρR, L, dQ, hs, ht, hzero, hL, hd, ow, hdist⟩ :=
    g.pGH D p0 p
      (by norm_num) hK hA hr hv hAR hAr hp hcompact kq hvol
  refine ⟨hρ, hρR, {
    chart := dQ
    centre := p
    source := hs
    target := ht
    zero := hzero
    normalized := ?_
    radial := ?_
    speed := ?_
    distance := hdist
  }, rfl⟩
  · apply g.hhm _ hzero hd hL
    exact dQ.contMDiffOn.contMDiffAt (dQ.open_source.mem_nhds
      (hs.symm ▸ Metric.mem_ball_self hρ))
  · intro w hw t ht'
    exact ow w (Metric.ball_subset_ball hρR.le hw) t
      (Metric.ball_subset_ball hρR.le ht')
  · intro w hw t ht'
    exact xti g dQ p L hρR hzero hL hd ow hw ht'
end PoincareMT.je
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
variable {M : Type u} {N : Type v} [Qb M] [Qb N]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
theorem gHC
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qt (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    (d7 : ∀ x (v w : Qf (𝓡 3) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (x y : M) : h.edist (e x) (e y) ≤ g.edist x y := by
  have he : Qp (𝓡 3) (𝓡 3) ∞ e :=
    contMDiffOn_univ.mp (hsource ▸ e.contMDiffOn)
  exact g.jOI h he
    (fun z v => (d7 z v v).symm.le) x y
variable [T3Space M]
theorem lWS
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qt (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    (d7 : ∀ x (v w : Qf (𝓡 3) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (p : M) (r : ℝ) (hcover : h.ball (e p) r ⊆ e.target) :
    e '' g.ball p r = h.ball (e p) r := by
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) 1 e e.source := e.contMDiffOn.of_le (by simp)
  have hi : Qi (𝓡 3) (𝓡 3) 1 e.symm e.target :=
    e.symm.contMDiffOn.of_le (by simp)
  have hn (x : M) (v : Qf (𝓡 3) x) :
      g.cV x v = h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) :=
    congrArg Real.sqrt (d7 x v v)
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (gHC g h e hsource d7 p x).trans_lt hx
  · have hb := g.jPF h
      e.toOpenPartialHomeomorph hf hi (hsource.symm ▸ mem_univ p) zero_lt_one hcover
      (fun x _hx _hd v => by
        change g.cV x v ≤
          1 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
        rw [hn, one_mul])
    change h.ball (e p) r ⊆ e '' (g.ball p (1 * r) ∩ e.source) at hb
    simpa only [one_mul, hsource, inter_univ] using hb
variable [T3Space N] [Qd M] [Qg M]
  [Qd N] [Qg N]
  [SecondCountableTopology M] [SecondCountableTopology N]
theorem pGz
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qt (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    (d7 : ∀ x (v w : Qf (𝓡 3) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (p : M) (r : ℝ) (hcover : h.ball (e p) r ⊆ e.target) :
    m7 g (g.ball p r) = m7 h (h.ball (e p) r) := by
  let : EMetricSpace M := g.fVz
  have hopen : IsOpen (g.ball p r) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) 1 e e.source := e.contMDiffOn.of_le (by simp)
  have hi : Qi (𝓡 3) (𝓡 3) 1 e.symm e.target :=
    e.symm.contMDiffOn.of_le (by simp)
  have hn (x : M) (v : Qf (𝓡 3) x) :
      g.cV x v = h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) :=
    congrArg Real.sqrt (d7 x v v)
  have hsub : g.ball p r ⊆ e.source := hsource.symm ▸ subset_univ _
  have j4 := nD.dEt g h
    e.toOpenPartialHomeomorph hf zero_lt_one
    (fun x _hx v => by
      change h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 1 * g.cV x v
      rw [← hn, one_mul]) hopen.measurableSet hsub
  have jG := nD.irX g h
    e.toOpenPartialHomeomorph hf hi zero_lt_one
    (fun x _hx v => by
      change g.cV x v ≤ 1 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
      rw [hn, one_mul]) hopen.measurableSet hsub
  have himage := lWS g h e hsource d7 p r hcover
  change m7 h (e '' g.ball p r) ≤ _ at j4
  change _ ≤ ENNReal.ofReal 1 ^ 3 * m7 h (e '' g.ball p r) at jG
  rw [himage] at j4 jG
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at jG j4
  exact le_antisymm jG j4
omit [T3Space M] [T3Space N] [Qd M] [Qg M]
  [Qd N] [Qg N]
  [SecondCountableTopology M] [SecondCountableTopology N] in
theorem pGb
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qt (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    (d7 : ∀ x (v w : Qf (𝓡 3) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (p : M) (r : ℝ) (hcompact : Qm (closure (h.ball (e p) r)))
    (lU : closure (h.ball (e p) r) ⊆ e.target) :
    Qm (closure (g.ball p r)) := by
  have he := e.toOpenPartialHomeomorph.isOpenEmbedding hsource
  have hc : Qm (e ⁻¹' closure (h.ball (e p) r)) :=
    he.isEmbedding.isInducing.isCompact_preimage' hcompact (by
      intro y hy
      exact ⟨e.symm y, e.right_inv (lU hy)⟩)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_closure.preimage he.continuous)
  intro x hx
  exact subset_closure ((gHC g h e hsource d7 p x).trans_lt hx)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem aRq.yew {F : kW.{u}} {T : ℝ}
    (S : aRq F T) (t : Ico S.start T)
    (x : (F.slice S.start).carrier) :
    (S.flow.connection t.1).aF x =
      (F.connection t.1).aF (S.identify t x) := by
  exact (S.flow.connection t.1).av9
    (F.connection t.1) isOpen_univ (S.identify t).contMDiff.contMDiffOn
    (fun y _ v w => (S.amg t y v w).symm) (mem_univ x)
namespace aGO
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B
theorem yex (hempty : I.bjz = ∅) :
    ∃ s : ℝ, I.akS.start < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : (F.slice t).carrier,
        ajR F t x F.parameters.epsilon F.parameters.C := by
  have hrT : 0 < F.parameters.r T := F.parameters.r_pos T I.a6V.le
  have hinv : (F.parameters.r T)⁻¹ < I.rho⁻¹ :=
    (inv_lt_inv₀ hrT I.rho_pos).mpr I.iAa
  have oW : (F.parameters.r T)⁻¹ ^ 2 < I.rho⁻¹ ^ 2 := by
    have := inv_pos.mpr hrT
    nlinarith
  obtain ⟨s, hs, hsT, htail⟩ := B.pVZ hempty _ oW
  obtain ⟨s', hss', l8i⟩ := exists_between hsT
  refine ⟨s', hs.trans_lt hss', l8i, ?_⟩
  intro t ht x
  have bJj : t ∈ Ico I.akS.start T := ⟨hs.trans (hss'.le.trans ht.1), ht.2⟩
  have htmem := I.akS.afN bJj
  have aBR : 0 ≤ t := F.ao7 htmem
  have hr : F.parameters.r T ≤ F.parameters.r t :=
    F.parameters.che aBR I.a6V.le ht.2.le
  have fZ1 : (F.parameters.r t)⁻¹ ^ 2 ≤ (F.parameters.r T)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (F.parameters.r_pos t aBR).le)
      ((inv_le_inv₀ (F.parameters.r_pos t aBR) hrT).mpr hr) 2
  let e := I.akS.identify ⟨t, bJj⟩
  have hscalar := htail t ⟨hss'.le.trans ht.1, ht.2⟩ (e.symm x)
  rw [I.akS.yew ⟨t, bJj⟩] at hscalar
  change (F.parameters.r T)⁻¹ ^ 2 < (F.connection t).aF (e (e.symm x))
    at hscalar
  rw [e.apply_symm_apply] at hscalar
  exact I.canonical t htmem x (fZ1.trans hscalar.le)
end aGO
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.cKj
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (V : aTG F.parameters F.slice F.metric T)
  (hV : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico V.kQ T, ∀ ht' : t ∈ Ico V.kQ T, ∀ x,
      (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
        (V.abr ⟨s, hs'⟩ x) = V.abr ⟨t, ht'⟩ x)
theorem admissible : ayj (flow I (fZZ I V) hV) := by
  let V' := fZZ I V
  let E := extension I V' hV
  constructor
  · intro U hU hne i
    let : Nonempty (slice F T U).carrier := hne
    have hold := jXR U hU
    let := I.b2v U (F.aiI hold)
    obtain ⟨N⟩ := I.admissible.eTe U hold i
    exact ⟨yeA I V' hV U hold hU i N⟩
  · intro U hU hne t ht x hx
    let : Nonempty (slice F T U).carrier := hne
    have hold := jXR U hU
    let := I.b2v U (F.aiI hold)
    have hUT : U < T := (I.azJ ▸ F.aiI hold).2
    have htF : t.1 ∈ F.vO := I.azJ ▸
      (show t.1 ∈ Ico 0 T from
        ⟨(F.event U hold).ayz.trans t.2.1, t.2.2.trans hUT⟩)
    let e := ajG.bel F T (ba5 (F.slice 0)) (bcB (F.metric 0) T)
      (F.event U hold).kQ ((F.event U hold).ag9.trans hUT)
    obtain ⟨y, rfl⟩ := e.surjective x
    have hy : y ∉ interior (F.event U hold).acu := by
      intro hy
      apply hx
      change e y ∈ interior (ajG.cnZ F T (ba5 (F.slice 0))
        (bcB (F.metric 0) T) U hold hUT).acu
      rw [← ajG.jXS F T (ba5 (F.slice 0))
        (bcB (F.metric 0) T) U hold hUT]
      change e.toHomeomorph y ∈ interior (e.toHomeomorph '' (F.event U hold).acu)
      rw [← e.toHomeomorph.image_interior]
      exact ⟨y, hy, rfl⟩
    have hc := E.jXT t.1 htF ((F.event U hold).abr t y)
      F.parameters.epsilon F.parameters.C
      (I.admissible.eTf U hold t ht y hy)
    have hp := ajG.fZ2 F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hold hUT t y
    exact hp.symm ▸ hc
  · intro U hU he t ht x
    let : IsEmpty (slice F T U).carrier := he
    have hEq := l8k I U hU
    subst U
    obtain ⟨y, rfl⟩ := (ajG.bel F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) V'.kQ V'.ag9).surjective x
    have htF : t.1 ∈ F.vO := I.azJ ▸
      (show t.1 ∈ Ico 0 T from ⟨V'.ayz.trans t.2.1, t.2.2⟩)
    have hc := E.jXT t.1 htF (V'.abr t y)
      F.parameters.epsilon F.parameters.C (yeB I V t ht y)
    have hp := ajG.jXQ F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) V' t y
    exact hp.symm ▸ hc
end PoincareMT.alE.cKj
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
  (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (hUn : ∀ i, (U : Set S.carrier) ∩ (I i).b9.carrier = (I i).aAn)
include hUn in
omit [Countable ι] in
theorem yf6 (i : ι) :
    ((I i).aAn : Set S.carrier) ⊆ closure (U : Set S.carrier) := by
  apply Subset.trans ?_ subset_closure
  rw [← hUn i]
  exact inter_subset_left
include hUn in
omit [Countable ι] in
theorem yf7 (i : ι) :
    Disjoint ((I i).b9.region 0 (I i).b9.epsilon⁻¹)
      (closure (U : Set S.carrier)) := by
  apply Disjoint.closure_right ?_ (adY.bXK _ _ _)
  apply Set.disjoint_left.mpr
  intro x hx hxU
  have hneg : x ∈ (I i).aAn := by
    change x ∈ ((I i).aAn : Set S.carrier)
    rw [← hUn i]
    exact ⟨hxU, hx.1⟩
  exact lt_asymm hx.2.1 hneg.2.2
include ach hUn in
theorem yf8 (i : ι) :
    aRt I R U hU hd hc '' (I i).b9.lK =
      frontier (bQi I R U hU hd hc i).carrier := by
  rw [l8K, ← image_comp]
  apply image_congr
  intro x hx
  exact fZ6 I R U hU hd hc ach hUn i x
    ((I i).dFG hx)
include ach hUn in
theorem yf9 (i : ι) (x : S.carrier)
    (hx : x ∈ (I i).aAn) :
    aRt I R U hU hd hc x = blo I R U hU hd hc i ((R i).collapse x) :=
  fZ6 I R U hU hd hc ach hUn i x
    ((I i).cvn hx)
end PoincareMT.alE.Terminal.Gluing
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Finite ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (D : aO g) (rho : ℝ)
  (I : ι → aPV K g) (cuts : ∀ i, bk1 (I i).b9)
def dVl : Opens S.carrier :=
  ⟨boZ D rho \ ⋃ i, closure (cuts i).tail,
    (boZ.isClopen D rho).isOpen.inter
      (isClosed_iUnion_of_finite fun _ => isClosed_closure).isOpen_compl⟩
theorem l8c :
    closure (dVl D rho I cuts : Set S.carrier) ⊆
      boZ D rho \ ⋃ i, (cuts i).tail := by
  apply closure_minimal
  · intro x hx
    refine ⟨hx.1, ?_⟩
    intro ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact hx.2 (mem_iUnion.mpr ⟨i, subset_closure hi⟩)
  · exact (boZ.isClopen D rho).isClosed.inter
      (isOpen_iUnion fun i => (cuts i).foA).isClosed_compl
theorem ygi (i : ι) :
    Disjoint (dVl D rho I cuts : Set S.carrier) (I i).b9.lK := by
  apply disjoint_left.mpr
  intro x hx hs
  exact hx.2 (mem_iUnion.mpr ⟨i, frontier_subset_closure ((cuts i).frontier_eq.symm ▸ hs)⟩)
theorem ygj :
    frontier (dVl D rho I cuts : Set S.carrier) ⊆
      ⋃ i, (I i).b9.lK := by
  intro x hx
  have hK := l8c D rho I cuts hx.1
  have hxU : x ∉ dVl D rho I cuts := by
    intro h
    exact hx.2 (mem_interior_iff_mem_nhds.mpr
      ((dVl D rho I cuts).isOpen.mem_nhds h))
  have hcl : x ∈ ⋃ i, closure (cuts i).tail := not_not.mp (fun hn => hxU ⟨hK.1, hn⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcl
  rw [(cuts i).fZO] at hi
  exact mem_iUnion.mpr ⟨i, hi.resolve_left (fun ht => hK.2 (mem_iUnion.mpr ⟨i, ht⟩))⟩
variable (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (cuC : Pairwise (fun i j => Disjoint (cuts i).tail (cuts j).tail))
  (hcenter : ∀ i, (I i).b9.center ∈ boZ D rho)
include ach cuC hcenter in
theorem pX1 (i : ι) :
    (dVl D rho I cuts : Set S.carrier) ∩ (I i).b9.carrier =
      (I i).aAn := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hxN⟩
    exact ((cuts i).ybR).subset
      ⟨hxN, fun ht => hx.2 (mem_iUnion.mpr ⟨i, ht⟩)⟩
  · intro x hx
    refine ⟨⟨?_, ?_⟩, hx.1⟩
    · exact boZ.l7n D rho (hcenter i)
        ((I i).b9.bhJ hx.1)
    · intro ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      by_cases hij : i = j
      · subst j
        exact disjoint_left.mp (cuts i).l7p hx hj
      · exact disjoint_left.mp
          ((cuts i).ybS (cuts j) (ach hij) (cuC hij)) hx.1 hj
include ach cuC hcenter in
theorem ygk (R : ∀ i, aCQ g₀ (I i)) :
    closure (dVl D rho I cuts : Set S.carrier) =
      boZ D rho \ ⋃ i, (cuts i).tail := by
  apply Subset.antisymm (l8c D rho I cuts)
  intro x hx
  by_cases hxU : x ∈ dVl D rho I cuts
  · exact subset_closure hxU
  · have hcl : x ∈ ⋃ i, closure (cuts i).tail := not_not.mp (fun hn => hxU ⟨hx.1, hn⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hcl
    rw [(cuts i).fZO] at hi
    have hs : x ∈ (I i).b9.lK :=
      hi.resolve_left (fun ht => hx.2 (mem_iUnion.mpr ⟨i, ht⟩))
    apply l8L I R (dVl D rho I cuts)
      (pX1 D rho I cuts ach cuC hcenter) i hs
theorem ygl
    (ahw : ∀ i, Disjoint (cuts i).tail {x | D.aF x ≤ rho⁻¹ ^ 2})
    (aHH : ∀ i, Disjoint (I i).b9.lK {x | D.aF x ≤ rho⁻¹ ^ 2}) :
    {x | D.aF x ≤ rho⁻¹ ^ 2} ⊆ dVl D rho I cuts := by
  intro x hx
  refine ⟨boZ.ybO D rho hx, ?_⟩
  intro ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  rw [(cuts i).fZO] at hi
  exact hi.elim (fun h => disjoint_left.mp (ahw i) h hx)
    (fun h => disjoint_left.mp (aHH i) h hx)
end PoincareMT.alE.Terminal.Gluing
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
  (E : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T)
  [Nonempty C.carrier] (hC : Qm (univ : Set C.carrier))
  (hRP : chd C) (hB : ENNReal.ofReal T < B)
  (aBT : B ≠ ⊤ → ∀ L s : ℝ, s < B.toReal →
    ∃ t ∈ Ioo (max T s) B.toReal, ∃ x : C.carrier,
      L < (R.connection t).iQ x)
  (hE : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico E.kQ T, ∀ ht' : t ∈ Ico E.kQ T, ∀ x,
      (ajG.bAT F T C R I.azJ hab hJ hfree).transport
        ⟨s, hs⟩ ⟨t, ht⟩ (E.abr ⟨s, hs'⟩ x) = E.abr ⟨t, ht'⟩ x)
theorem yhE (U : ℝ) (hU : U ∈ F.lG)
    (hU' : U ∈ (flow I C R E hC hRP hB aBT hE).lG)
    [Nonempty ((flow I C R E hC hRP hB aBT hE).slice U).carrier] :
    ∀ t : Ico ((flow I C R E hC hRP hB aBT hE).event U hU').kQ U,
      ((flow I C R E hC hRP hB aBT hE).event U hU').aRp ≤ t.1 →
      ∀ x, x ∉ interior ((flow I C R E hC hRP hB aBT hE).event U hU').acu →
        ajR (flow I C R E hC hRP hB aBT hE) t.1
          (((flow I C R E hC hRP hB aBT hE).event U hU').abr t x)
          F.parameters.epsilon F.parameters.C := by
  let := I.b2v U (F.aiI hU)
  have hUT : U < T := (I.azJ ▸ F.aiI hU).2
  change ∀ t : Ico (event I C R E U hU').kQ U,
    (event I C R E U hU').aRp ≤ t.1 →
    ∀ x, x ∉ interior (event I C R E U hU').acu →
      ajR (flow I C R E hC hRP hB aBT hE) t.1
        ((event I C R E U hU').abr t x) F.parameters.epsilon F.parameters.C
  rw [foN I C R E U hU hU']
  intro t ht x hx
  let A := extension I C R E hC hRP hB aBT hE
  have htF : t.1 ∈ F.vO := by
    exact I.azJ.symm.subset
      ⟨(F.event U hU).ayz.trans t.2.1, t.2.2.trans hUT⟩
  let e := ajG.bel F T C R
    (F.event U hU).kQ ((F.event U hU).ag9.trans hUT)
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy : y ∉ interior (F.event U hU).acu := by
    intro hy
    apply hx
    change e y ∈ interior (ajG.cnZ F T C R U hU hUT).acu
    rw [← ajG.jXS F T C R U hU hUT]
    change e.toHomeomorph y ∈ interior (e.toHomeomorph '' (F.event U hU).acu)
    rw [← e.toHomeomorph.image_interior]
    exact ⟨y, hy, rfl⟩
  have hc := A.jXT t.1 htF ((F.event U hU).abr t y)
    F.parameters.epsilon F.parameters.C
    (I.admissible.eTf U hU t ht y hy)
  exact (ajG.fZ2 F T C R U hU hUT t y).symm ▸ hc
theorem yhF
    [Nonempty ((flow I C R E hC hRP hB aBT hE).slice T).carrier]
    (edp : ∀ i, Nonempty (bPS
      (flow I C R E hC hRP hB aBT hE) T
      (eV4 I C R E hC hRP hB aBT hE) i))
    (yhG : ∀ t : Ico E.kQ T, E.aRp ≤ t.1 →
      ∀ x, x ∉ interior E.acu →
        ajR (flow I C R E hC hRP hB aBT hE) t.1
          (E.abr t x) F.parameters.epsilon F.parameters.C) :
    ayj (flow I C R E hC hRP hB aBT hE) := by
  constructor
  · intro U hU hne
    by_cases heq : U = T
    · subst U
      exact edp
    · exact yhH I C R E hC hRP hB aBT hE U
        ((mem_insert_iff.mp hU).resolve_left heq) hU
  · intro U hU hne
    by_cases heq : U = T
    · subst U
      change ∀ t : Ico (event I C R E T hU).kQ T,
        (event I C R E T hU).aRp ≤ t.1 →
        ∀ x, x ∉ interior (event I C R E T hU).acu →
          ajR (flow I C R E hC hRP hB aBT hE) t.1
            ((event I C R E T hU).abr t x) F.parameters.epsilon F.parameters.C
      rw [jYh I C R E hU]
      exact yhG
    · exact yhE I C R E hC hRP hB aBT hE U
        ((mem_insert_iff.mp hU).resolve_left heq) hU
  · intro U hU he
    let : IsEmpty (ajG.slice F T C R U).carrier := he
    obtain ⟨x⟩ := b2v I C R U (l8Y I U hU)
    exact isEmptyElim x
end PoincareMT.alE.bpd
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace aGo
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
include I
theorem jXu : F.parameters.delta T < 1 / 2 := by
  have h := I.gJG.trans_lt F.aj5.eUB
  linarith
theorem ybB :
    F.aj5.R₀ ≤ (F.parameters.h T)⁻¹ ^ 2 := by
  have hh := F.parameters.h_pos T I.a6V.le
  have aek : (F.parameters.h T) ^ 2 ≤ F.aj5.R₀⁻¹ := by
    calc
      (F.parameters.h T) ^ 2 ≤
          (F.aj5.R₀ ^ (-1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hh.le I.pU2 2
      _ = F.aj5.R₀⁻¹ := by
        rw [← Real.rpow_mul_natCast F.aj5.fWB.le]
        norm_num [Real.rpow_neg_one]
  simpa only [inv_pow] using
    (le_inv_comm₀ (sq_pos_of_pos hh) F.aj5.fWB).mp aek
def ybC {G : uO.{u}}
    (E : awo G T)
    (N : aIR E (F.parameters.delta T))
    (hscalar : (E.extended.connection T).aF N.center =
      (F.parameters.h T)⁻¹ ^ 2)
    (aLl : aUJ (E.extended.connection T) T) :
    aPV F.aj5 (E.extended.metric T) where
  b9 := N.atU I.jXu
  time := T
  bcC := I.gJG
  fgy := hscalar.symm ▸ I.ybB
  amQ := ⟨aLl.1, fun x _ => aLl.2.1 x (Set.mem_univ x),
    fun x _ => aLl.2.2 x (Set.mem_univ x)⟩
end aGo
namespace aGO
end aGO
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.bPT
noncomputable def jM8
    (m13 : avd.{u} 3)
    {K : agd} {S : byd K}
    {delta : ℝ → ℝ} {F : kW.{u}} {H a : ℝ}
    (P : dpE S delta F H)
    (ha : a ∈ F.vO) [IsEmpty (F.slice a).carrier]
    (hdelta : ∀ j : ℕ, ∀ t ∈ auk j,
      0 ≤ t → delta t ≤ S.Delta j) :
    fT8 S F where
  extension := extension F ha
  azJ := rfl
  admissible := admissible F ha m13 P.admissible
  a6U := ipH F ha P.a6U
  amQ := amQ F ha P.amQ
  canonical := canonical F ha m13 P.canonical
  asd := asd F ha m13 P.asd
  cBH := by
    intro j t ht ht0
    rcases P.cBH j t ht ht0 with ⟨hr, hk, hh⟩
    change F.parameters.r t = S.r j ∧ F.parameters.kappa t = S.kappa j ∧
      F.parameters.delta t ≤ S.Delta j ∧
      F.parameters.h t = S.setup.selector.h
        (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t)
    rw [P.eTk t ht0]
    exact ⟨hr, hk, hdelta j t ht ht0, hh⟩
  cRf := fun _ _ => (pmX F ha).subset inter_subset_left
  gEh := fun _ _ =>
    ⟨1, by norm_num, (pmX F ha).subset inter_subset_left⟩
end PoincareMT.bPT
end
section
set_option backward.isDefEq.respectTransparency true
open PoincareMT.ip1
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dpH
variable {M : Type u} [Qb M] [Qd M] [Qg M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
omit [T2Space M] [SecondCountableTopology M] in
theorem wD4 (I : aPs (M := M))
    {J : Set ℝ} (F : bY 3 M J) (h0 : F.metric 0 = I.metric) :
    b4s (F.connection 0) 0 :=
  wD5 (F.connection 0) (pnP I F h0)
theorem wCz [CompactSpace M] (I : aPs (M := M))
    {J : Set ℝ} (F : bY 3 M J) (h0 : F.metric 0 = I.metric)
    (hshape : J = Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ J = Ico 0 T) :
    ∀ t ∈ J, aUJ (F.connection t) t := by
  intro t ht
  have ko : ∃ b : ℝ, 0 < b ∧ Ico 0 b ⊆ J ∧ t ∈ Ico 0 b := by
    rcases hshape with hJ | ⟨b, hb, hJ⟩
    · have ht0 : 0 ≤ t := by simpa only [hJ, mem_Ici] using ht
      refine ⟨t + 1, by linarith, ?_, ⟨ht0, by linarith⟩⟩
      intro s hs
      simpa only [hJ, mem_Ici] using hs.1
    · refine ⟨b, hb, ?_, ?_⟩
      · intro s hs
        simpa only [hJ] using hs
      · simpa only [hJ] using ht
  obtain ⟨b, hb, hsub, htb⟩ := ko
  have hne : (Ico 0 b).Nontrivial := by
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    exact ⟨0, ⟨le_rfl, hb⟩, c, ⟨hc.le, hcb⟩, hc.ne⟩
  let R := dD2.restrict F hsub ordConnected_Ico hne
  have oC : b4s (R.connection 0) 0 := wD4 I F h0
  have h := (pnR (a := 0) (b := b)
    le_rfl hb R oC).daK t htb
  exact ⟨h.1, fun x _ => h.2.1 x, fun x _ => h.2.2 x⟩
end PoincareMT.dpH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT
private theorem gKw : Monotone wO := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij) (by norm_num)
theorem cKg.ipX
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F} {T : ℝ}
    {I : aGo F T} (branch : cKg I)
    {Q : cbO.{u} p} {R : bMu p Q}
    (old : apF p F O)
    (controls : dcK p F O Q R)
    (O' : adG branch.conclusion.extension.extended)
    (hstart : wO p.i ≤ O.H)
    (hnext : bMw p O')
    (a6U : aIo
      branch.conclusion.extension.extended (abg O'))
    (m13 : avd.{u} 3) :
    apF p branch.conclusion.extension.extended O' ∧
      apl branch.conclusion.extension.extended
        (abg O') R.nO ∧
      cBJ branch.conclusion.extension.extended
        (abg O') Q.bv7 := by
  have hprefix := branch.yr2 old O' hstart m13
  have cBM {t : ℝ}
      (ht : t ∈ abg O' ∩ Ici (wO p.i)) :
      t ∈ bJm p.i :=
    ⟨ht.2, ht.1.2.trans_le hnext.2⟩
  have adq {t : ℝ} (ht : t ∈ bJm p.i) :
      t ∈ aOG p :=
    ⟨(gKw (Nat.sub_le p.i 1)).trans ht.1, ht.2⟩
  have scales : aJk p branch.conclusion.extension.extended
      O' R.nO R.bo1 := {
    r_eq := by
      intro t ht
      simpa only [branch.conclusion.extension.a1T] using
        controls.eTs t (cBM ht)
    bcC := by
      intro t ht
      simpa only [branch.conclusion.extension.a1T] using
        controls.gEw t (adq (cBM ht))
    h_eq := by
      intro t ht
      simpa only [branch.conclusion.extension.a1T] using
        controls.fUm t (cBM ht)
  }
  have overlap : ∀ t ∈ abg O' ∩
      Ico (wO (p.i - 1)) O'.H,
      branch.conclusion.extension.extended.parameters.delta t ≤ R.bo1 := by
    intro t ht
    have ht' : t ∈ aOG p := ⟨ht.2.1, ht.1.2.trans_le hnext.2⟩
    simpa only [branch.conclusion.extension.a1T] using
      controls.gEw t ht'
  exact ⟨hprefix, R.ipX _ O' hnext hprefix
    branch.conclusion.admissible branch.conclusion.amQ a6U scales overlap⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M15
export PoincareMT.Generalized.asS (auP)
end PoincareMT.M15
namespace PoincareMT.Proofs.wI
noncomputable def gKj : ℝ := (Real.cosh 8)⁻¹ ^ 2
theorem pZv : 0 < gKj ∧ gKj ≤ 1 := by
  refine ⟨pow_pos (inv_pos.mpr (Real.cosh_pos 8)) _, ?_⟩
  exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos 8).le)
    ((inv_le_one₀ (Real.cosh_pos 8)).mpr (Real.one_le_cosh 8))
noncomputable def fYw (B : ℝ) : ℝ := gKj / (27 * B ^ 4)
theorem pM4 {B : ℝ} (hB : 1 ≤ B) :
    0 < fYw B :=
  div_pos pZv.1 (mul_pos (by norm_num)
    (pow_pos (zero_lt_one.trans_le hB) _))
theorem l0L
    {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qd M] [Qg M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (x : M)
    {A R s k : ℝ} (hA : 0 < A) (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R) (hk : 0 < k)
    (hcompact : Qm (closure (g.ball x R)))
    (kq : ∀ y ∈ g.ball x R, D.iQ y ≤ (A / R) ^ 2)
    (z9 : ENNReal.ofReal (k * R ^ 3) ≤ m7 g (g.ball x R)) :
    ENNReal.ofReal ((Real.cosh A)⁻¹ ^ 2 * k * s ^ 3) ≤
      m7 g (g.ball x s) := by
  rw [M15.auP] at z9 ⊢
  have acM := lXj g x (by norm_num)
    (sq_nonneg (A / R)) hs hsR hcompact D
    (fun y hy v => D.hJ5 y (kq y hy) v)
  apply (ENNReal.ofReal_le_ofReal (pZw hA hR hs hk)).trans
  unfold RiemannianMetric.cza
  rw [ENNReal.ofReal_mul (div_nonneg
      (RiemannianMetric.bl1 (by norm_num : 1 ≤ 3) (sq_nonneg (A / R)) hs).le
      (RiemannianMetric.bl1 (by norm_num : 1 ≤ 3) (sq_nonneg (A / R)) hR).le),
    ENNReal.ofReal_div_of_pos
      (RiemannianMetric.bl1 (by norm_num : 1 ≤ 3) (sq_nonneg (A / R)) hR)]
  exact (mul_le_mul' le_rfl z9).trans acM
theorem yk5 (P : aBn.{u})
    {M : Type u} [Qb M] [T3Space M] [Qd M] [Qg M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    {x : M} (hx : x ∈ N.core) {t : ℝ}
    (ab5 : aUJ N.connection t) (cQ : N.ajj x ≤ 1 / 200)
    {y : M} (hy : y ∈ g.ball x (N.ajj x)) :
    N.connection.iQ y ≤ (8 / N.ajj x) ^ 2 := by
  have hq := N.aOC x hx
  have hscalar := (l9x N hx (le_refl N.aan)).1 y hy
  have hmax : max (N.connection.aF y) (Real.exp 4) ≤
      4 * (N.ajj x)⁻¹ ^ 2 :=
    max_le (hscalar.trans (by nlinarith [sq_nonneg (N.ajj x)⁻¹]))
      (pZx hq cQ)
  have hnorm := gHb P ab5 (mem_univ y)
  calc
    N.connection.iQ y ≤ 52 * (N.ajj x)⁻¹ ^ 2 := by nlinarith
    _ ≤ 64 * (N.ajj x)⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_pow]; norm_num
theorem l1j (P : aBn.{u})
    {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qd M] [Qg M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    {x : M} (hx : x ∈ N.core) {t B s : ℝ}
    (hB1 : 1 ≤ B) (hB : N.aan ≤ B) (hs : 0 < s)
    (ab5 : aUJ N.connection t) (cQ : N.ajj x ≤ 1 / 200)
    (hscalar : N.connection.aF x ≤ 9 * s⁻¹ ^ 2) :
    ENNReal.ofReal (fYw B * s ^ 3) ≤ m7 g (g.ball x s) := by
  have am1 : 0 < B := zero_lt_one.trans_le hB1
  have hq := N.aOC x hx
  have z9 := ykC N hx hB
  have bdl := pZv
  rcases le_total s (N.ajj x) with hs_le | hq_le
  · have h := l0L g N.connection x (by norm_num : (0 : ℝ) < 8)
      hq hs hs_le (inv_pos.mpr am1) (N.boL x hx)
      (fun y hy => yk5 P N hx ab5 cQ hy) z9
    apply le_trans (ENNReal.ofReal_le_ofReal _) h
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs.le 3)
    unfold fYw
    change gKj / (27 * B ^ 4) ≤ gKj * B⁻¹
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left bdl.1.le am1
    have hpow := one_le_pow₀ hB1 (n := 3)
    nlinarith
  · have jg := ykD N hx hB1 hB hs hscalar
    have bav := pow_le_pow_left₀ hs.le jg 3
    have hnum : gKj * s ^ 3 ≤ 27 * B ^ 3 * N.ajj x ^ 3 := by
      have h := mul_le_mul_of_nonneg_right bdl.2 (pow_nonneg hs.le 3)
      nlinarith
    have hbound : fYw B * s ^ 3 ≤ B⁻¹ * N.ajj x ^ 3 := by
      unfold fYw
      field_simp [am1.ne']
      nlinarith
    apply (ENNReal.ofReal_le_ofReal hbound).trans
    apply z9.trans
    apply measure_mono
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal hq_le)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M15
export PoincareMT.Generalized.asS (auP)
end PoincareMT.M15
namespace PoincareMT.Proofs.wI
noncomputable def ecK : ℝ := (Real.cosh 1)⁻¹ ^ 2
theorem pNa : 0 < ecK := by
  exact pow_pos (inv_pos.mpr (Real.cosh_pos 1)) _
theorem yk9 {R s k : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hk : 0 < k) :
    ecK * k * s ^ 3 ≤
      RiemannianMetric.cza 3 (R⁻¹ ^ 2) R (k * R ^ 3) s := by
  simpa only [ecK, one_div] using
    pZw (by norm_num : (0 : ℝ) < 1) hR hs hk
theorem pNo
    {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qd M] [Qg M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (p : M)
    {R s k : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R) (hk : 0 < k)
    (hcompact : Qm (closure (g.ball p (2 * R))))
    (kq : ∀ x ∈ g.ball p (2 * R), D.iQ x ≤ R⁻¹ ^ 2)
    (z9 : ENNReal.ofReal (k * R ^ 3) ≤ m7 g (g.ball p R)) :
    ENNReal.ofReal (ecK * k * s ^ 3) ≤
      m7 g (g.ball p s) := by
  rw [M15.auP] at z9 ⊢
  have hbound := (g.gqm D p
    (by norm_num) (sq_nonneg R⁻¹) hR (mul_pos hk (pow_pos hR 3))
    hcompact kq z9 hs hsR).2
  exact (ENNReal.ofReal_le_ofReal (yk9 hR hs hk)).trans hbound
noncomputable def jYE {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V)
    (cCI : ℝ) (eWi : 0 < cCI) : bvJ.{u} 3 auO l0 V :=
  pZa U (min cCI (ecK * dFK p U))
    (lt_min eWi (mul_pos pNa (l9u p U)))
theorem yk8 {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V)
    (cCI : ℝ) (eWi : 0 < cCI) :
    dFK p (jYE p U cCI eWi) ≤
      ecK * dFK p U :=
  (pZb p U _ _).trans (min_le_right _ _)
theorem yk7 {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V)
    (cCI : ℝ) (eWi : 0 < cCI) :
    dFK p (jYE p U cCI eWi) ≤ cCI :=
  (pZb p U _ _).trans (min_le_left _ _)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.Proofs.wI
theorem a4C.cb3 {K : agd}
    {p : afC K} {nO delta aNH : ℝ}
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO delta F O) (hdelta : delta ≤ aNH) :
    a4C p nO aNH F O := {
  inputs with
  scales := {
    r_eq := inputs.scales.r_eq
    bcC := fun t ht => (inputs.scales.bcC t ht).trans hdelta
    h_eq := inputs.scales.h_eq
  }
  overlap := fun t ht => (inputs.overlap t ht).trans hdelta
}
theorem ylr {K : agd}
    (p : afC K) {nO cutoff B : ℝ}
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O) (D : bcN F O)
    (hnew : wO p.i ≤ D.time) (hB : 1 ≤ B)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i)) :
    Icc (D.time - nO ^ 2 / (64 * B)) D.time ⊆
      abg O ∩ aOG p := by
  have azm : nO ≤ 1 / 200 :=
    akr.trans ((p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _)))
  have am1 : 0 < B := zero_lt_one.trans_le hB
  have tO : nO ^ 2 / (64 * B) ≤ 1 / 40000 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) am1)).mpr
    nlinarith [sq_nonneg (nO - 1 / 200)]
  have ha := bro (p.i - 1)
  rw [gIl p] at hnew
  intro t ht
  have bya : wO (p.i - 1) ≤ t := by linarith [ht.1]
  have bPg : t < O.H := ht.2.trans_lt D.agF.2
  exact ⟨⟨by linarith, bPg⟩, bya, bPg.trans_le inputs.b62.2⟩
theorem bcN.yls
    {F : kW.{u}} {O : adG F} (D : bcN F O) :
    ∃ top : ℝ, D.time < top ∧ top ∈ F.vO := by
  obtain ⟨top, htop, l9B⟩ := exists_between D.agF.2
  exact ⟨top, htop, O.adn ⟨D.agF.1.trans htop.le, l9B⟩⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M45
theorem yqT
    {n : ℕ} {M N : Type*} [Qb M] [Qb N]
    [Qc (Qa ℝ (Fin n)) M]
    [Qc (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    {a T b : ℝ} (haT : a < T) (hTb : T < b)
    (F : bY n M (Ioc a T)) (G : bY n N (Icc T b))
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} {f : Qa ℝ (Fin n) → N}
    (he : Qi (𝓡 n) (𝓡 n) ∞ e U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (hei : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible)
    (hfi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
    (hjoin : ∀ x ∈ U, (F.metric T).c7 e x =
      (G.metric T).c7 f x) :
    Qj ℝ ∞ (fun p : ℝ × Qa ℝ (Fin n) =>
      if p.1 < T then (F.metric p.1).c7 e p.2
      else (G.metric p.1).c7 f p.2) (Ioc a b ×ˢ U) := by
  have hleft := rH.bdY F hU he
  have hright := rH.bdY G hU hf
  apply yqV hTb hU _ hright
  apply yqL hTb hU hleft hright hjoin
  · intro p hp
    exact (F.metric p.1).aVi (hei p.2 hp.2).injective
  · intro p hp
    exact (G.metric p.1).aVi (hfi p.2 hp.2).injective
  · let F' := Poincare.Geometry.bY.ad8.asr F
      Ioo_subset_Ioc_self ordConnected_Ioo (Ioo_infinite haT).nontrivial
    intro t ht x hx
    exact rH.eTM F' isOpen_Ioo hU he hei ht hx
  · let G' := Poincare.Geometry.bY.ad8.asr G
      Ioo_subset_Icc_self ordConnected_Ioo (Ioo_infinite hTb).nontrivial
    intro t ht x hx
    exact rH.eTM G' isOpen_Ioo hU hf hfi ht hx
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.a1Y
open M36 M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
noncomputable def dFN (z : e8) : E → I.eU8.carrier :=
  I.aG7.coordinate ∘ aw9 z.1 z.2
noncomputable def c3o (z : e8) : e8 :=
  I.aNh.b9.dD (I.identify (I.aG7.coordinate z))
noncomputable def gKt (z : e8) : E → I.gHU.carrier :=
  aku I.aNh.b9
    (I.c3o z).1 (I.c3o z).2
theorem yp9
    (hpos : 0 < beta * epsilon) (cQ : beta * epsilon < 1 / 2)
    (z : e8)
    (hz : z.2 ∈ Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹) :
    ∃ (phi : E → E) (U : Set E), IsOpen U ∧ (0 : E) ∈ U ∧
      U ⊆ aL0 (I.c2T hpos cQ) z.2 ∧
      Qj ℝ ∞ phi U ∧
      MapsTo phi U (aL0 I.aNh.b9 (I.c3o z).2) ∧
      phi 0 = 0 ∧ (fderiv ℝ phi 0).IsInvertible ∧
      ∀ p ∈ U, I.gKt z (phi p) = I.identify (I.dFN z p) := by
  let N := I.c2T hpos cQ
  let O := I.aNh.b9
  let A := I.dFN z
  let F := I.identify ∘ A
  let w := I.c3o z
  let K := cTk O w.1 w.2
  let U0 := aL0 N z.2
  have hU0 : IsOpen U0 := bjo N z.2
  have hzero : (0 : E) ∈ U0 := bmU N hz
  have hA : Qi (𝓡 3) (𝓡 3) ∞ A U0 :=
    fun p hp => (a9g N z.1 z.2 hp).contMDiffWithinAt
  have bso (p : E) (hp : p ∈ U0) : A p ∈ I.aG7.carrier :=
    chI N z.1 z.2 hp
  have hF : Qi (𝓡 3) (𝓡 3) ∞ F U0 :=
    I.dE6.comp hA bso
  have hFmem (p : E) (hp : p ∈ U0) : F p ∈ O.carrier :=
    I.lYF (mem_image_of_mem I.identify (bso p hp))
  have hA0 : A 0 = I.aG7.coordinate z := by
    dsimp only [A, dFN]
    rw [Function.comp_apply, dTs]
  have hw : O.dD (F 0) = w := by
    dsimp only [F, Function.comp_apply]
    rw [hA0]
    rfl
  let V := O.carrier ∩ O.dD ⁻¹' ((chartAt E2 w.1).source ×ˢ univ)
  have hV : IsOpen V := O.afX.continuousOn.isOpen_inter_preimage
    O.rO ((chartAt E2 w.1).open_source.prod isOpen_univ)
  have hFV : F 0 ∈ V := ⟨hFmem 0 hzero, by
    change (O.dD (F 0)).1 ∈ (chartAt E2 w.1).source ∧ _
    rw [hw]
    exact ⟨mem_chart_source E2 w.1, mem_univ _⟩⟩
  let U := U0 ∩ F ⁻¹' V
  have hU : IsOpen U := hF.continuousOn.isOpen_inter_preimage hU0 hV
  have h0U : (0 : E) ∈ U := ⟨hzero, hFV⟩
  have hK (y : I.gHU.carrier) (hy : y ∈ V) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ K y := by
    have hm := p04 O w.1 w.2 hy.1
    have hi := fWQ O w.1 w.2 hm
    rwa [maE O w.1 w.2 hy.1 hy.2.1] at hi
  have jw : Qj ℝ ∞ (K ∘ F) U := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    exact ((hK (F p) hp.2).comp p
      (hF.contMDiffAt (hU0.mem_nhds hp.1))).contDiffAt
  have hK0 := yqK O (hFmem 0 hzero)
  rw [hw] at hK0
  have hFi : (mfderiv (𝓡 3) (𝓡 3) F 0).IsInvertible := by
    rw [mfderiv_comp 0
      ((I.dE6.contMDiffAt (I.aG7.rO.mem_nhds
        (bso 0 hzero))).mdifferentiableAt (by simp))
      ((hA.contMDiffAt (hU0.mem_nhds hzero)).mdifferentiableAt (by simp))]
    exact (I.maF (A 0) (bso 0 hzero)).comp
      (chv N z.1 z.2 hzero)
  refine ⟨K ∘ F, U, hU, h0U, inter_subset_left, jw, ?_, hK0.1, ?_, ?_⟩
  · intro p hp
    exact p04 O w.1 w.2 hp.2.1
  · rw [← mfderiv_eq_fderiv, mfderiv_comp 0
      (hK0.2.1.mdifferentiableAt (by simp))
      ((hF.contMDiffAt (hU0.mem_nhds hzero)).mdifferentiableAt (by simp))]
    exact hK0.2.2.comp hFi
  · intro p hp
    exact maE O w.1 w.2 hp.2.1 hp.2.2.1
end PoincareMT.a1Y
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.a1Y
variable {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
theorem p07
    (hpos : ∀ t ∈ Ioo (-I.aBI) (0 : ℝ),
      0 < (I.aWE.connection t).laplacian
        (I.aWE.connection t).aF I.center +
          2 * (I.aWE.connection t).z6 I.center) :
    (I.aWE.connection (-I.aBI)).aF I.center < 1 := by
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Icc (-I.aBI) (0 : ℝ))
    (I.aWE.gws I.center).continuousOn
    (fun t ht => (I.aWE.dQG t
      (interior_subset ht) I.center).mono interior_subset)
    (fun t ht => hpos t (by simpa only [interior_Icc] using ht))
  have htime : -I.aBI < (0 : ℝ) := neg_lt_zero.mpr I.dqI
  simpa only [I.jT6] using hmono ⟨le_rfl, htime.le⟩ ⟨htime.le, le_rfl⟩ htime
theorem yq0
    (hpos : ∀ t ∈ Ioo (-I.aBI) (0 : ℝ),
      0 < (I.aWE.connection t).laplacian
        (I.aWE.connection t).aF I.center +
          2 * (I.aWE.connection t).z6 I.center) :
    1 < I.cJZ := by
  have hqpos : 0 < (I.aWE.connection (-I.aBI)).aF I.center := by
    rw [← I.p05]
    exact I.aNh.b9.aiy
  have hq := I.p07 hpos
  have hi : 1 < ((I.aWE.connection (-I.aBI)).aF I.center)⁻¹ := by
    simpa only [inv_one] using inv_strictAnti₀ hqpos hq
  have hd := I.yqN
  rw [I.jYY] at hd
  linarith [I.dqI]
end PoincareMT.a1Y
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
local notation "Proofs.M15.calibrated_ball_lower_bound_of_tangentNorm_comparison" => PoincareMT.Generalized.asS.calibrated_ball_lower_bound_of_tangentNorm_comparison
local notation "M04.tangentNorm_comparison_at_of_curvature_bound" => PoincareMT.aaH.tangentNorm_comparison_at_of_curvature_bound
namespace PoincareMT.M45
theorem yrR
    {M : Type u} [Qb M] [Qd M] [Qg M]
    [T3Space M] [Qc (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] (N : aPs (M := M))
    (x : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal ((a3R.toReal / 2) * r ^ 3) ≤
      m7 N.metric (N.metric.ball x r) := by
  have hfinite : a3R ≠ ⊤ :=
    Metric.isBounded_ball.measure_lt_top.ne
  have hcoeff : ENNReal.ofReal ((a3R.toReal / 2) * r ^ 3) =
      (a3R / 2) * ENNReal.ofReal r ^ 3 := by
    rw [ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg (by norm_num)),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hfinite,
      ENNReal.ofReal_pow hr.le]
    norm_num only [ENNReal.ofReal_ofNat]
  rw [hcoeff]
  have z9 : m7 N.metric = dj0 N.metric := rfl
  rw [z9, ← N.nQZ]
  exact N.nQ0 x r hr hr1
theorem yoP
    (h03 : ∀ (M : Type u) [Qb M] [T2Space M]
      [SecondCountableTopology M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [CompactSpace M], a6O 3 M) :
    maH.{u} := by
  let v := a3R.toReal / 2
  let C := Real.exp (3 / 8 : ℝ)
  have hv : 0 < v := by
    apply div_pos _ (by norm_num)
    apply ENNReal.toReal_pos
    · exact (Metric.measure_ball_pos volume (0 : Qa ℝ (Fin 3))
        (by norm_num : (0 : ℝ) < 1)).ne'
    · exact Metric.isBounded_ball.measure_lt_top.ne
  have hC : 1 ≤ C := Real.one_le_exp (by norm_num)
  have hCp : 0 < C := Real.exp_pos _
  intro epsilon _hepsilon cn2
  refine ⟨v / C ^ 6, div_pos hv (pow_pos hCp _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ N
  obtain ⟨F, hF0, hD0, hRm⟩ := yrS
    (h03 M) N.metric N.connection N.kJn
  refine ⟨F, hF0, hD0, hRm, ?_⟩
  intro t ht x r hr byH
  have hr1 : r ≤ 1 := byH.trans (cn2.trans (by norm_num))
  have hnorm (q : M) (w : Qf (𝓡 3) q) :=
    M04.tangentNorm_comparison_at_of_curvature_bound F (by norm_num) ht ht.1
      (by norm_num : (0 : ℝ) ≤ 2) q
      (fun s hs => hRm s ⟨hs.1, hs.2.trans ht.2⟩ q) w
  have hexp : Real.exp ((3 : ℝ) * 2 * (t - 0)) ≤ C := by
    apply Real.exp_le_exp.mpr
    linarith [ht.2]
  apply Proofs.M15.calibrated_ball_lower_bound_of_tangentNorm_comparison
    (F.metric 0) (F.metric t) x hC hv.le hr hr1
  · intro q w
    exact (hnorm q w).2.trans
      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  · intro q w
    have h := mul_le_mul_of_nonneg_left (hnorm q w).1
      (Real.exp_pos ((3 : ℝ) * 2 * (t - 0))).le
    simp only [Nat.cast_ofNat] at h
    have he : Real.exp ((3 : ℝ) * 2 * (t - 0)) *
        Real.exp (-(3 : ℝ) * 2 * (t - 0)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [← mul_assoc, he, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  · intro s hs hs1
    rw [hF0]
    exact yrR N x hs hs1
end PoincareMT.M45
end
section
open Set Filter
open scoped Manifold ContDiff Topology
open PoincareMT.adY
namespace PoincareMT.M45
open PoincareMT.rH PoincareMT.M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable def iBo : ℝ :=
  Classical.choose lLz
theorem jS9 {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    epsilon ≤ 1 / 36 ∧ 4 ≤ ⌊epsilon⁻¹⌋₊ := by
  refine ⟨by linarith, ?_⟩
  have hinv : (4 : ℝ) ≤ epsilon⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hepsilon]
    linarith
  exact Nat.le_floor hinv
theorem p0j
    {Cg Ce : ℝ} (hCg : 0 < Cg) (hCe : 0 < Ce)
    (awQ : ∀ (gE : RiemannianMetric 3 E) (DE : aO gE),
      (∀ j ≤ 4, ‖iteratedFDeriv ℝ j gE.jd 0‖ ≤
        iBo) →
      (∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gE.inner 0 v v) →
      ∀ v : E, gE.inner 0 v v = 1 → |fderiv ℝ DE.aF 0 v| ≤ Cg)
    (ay2 : ∀ (gE : RiemannianMetric 3 E) (DE : aO gE),
      (∀ j ≤ 4, ‖iteratedFDeriv ℝ j gE.jd 0‖ ≤
        iBo) →
      (∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gE.inner 0 v v) →
      |DE.laplacian DE.aF 0 + 2 * DE.z6 0| ≤ Ce)
    {M : Type*} [Qb M] [Qc E M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 200) :
    bhI g D N.center (max Cg Ce) := by
  have hB := (Classical.choose_spec lLz).2 N.epsilon_pos
  obtain ⟨hepsilon, horder⟩ := jS9 N.epsilon_pos cQ
  let z := N.dD N.center
  have hcenter : N.center ∈ N.carrier :=
    N.abQ N.aay
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 N.center hcenter).2
  let f := aku N z.1 z.2
  let U := aL0 N z.2
  have hU : IsOpen U := bjo N z.2
  have hzero : (0 : E) ∈ U := bmU N hz
  have hf : Qi (𝓡 3) (𝓡 3) ∞ f U := fun y hy =>
    (a9g N z.1 z.2 hy).contMDiffWithinAt
  have hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    fun y hy => chv N z.1 z.2 hy
  obtain ⟨gE, DE, W, hW, aTp, hWU, d7⟩ :=
    iu5 g hU hzero hf hinv
  let Q := N.connection.aF N.center
  have hQ : 0 < Q := N.aiy
  let gQ := aEY gE Q hQ
  let DQ := byK gE DE Q hQ
  have hcoeff : gQ.jd =ᶠ[𝓝 0]
      amj (fun q v w => byE N q v w) z.1 z.2 := by
    filter_upwards [hW.mem_nhds aTp] with y hy
    calc
      gQ.jd y = Q • gE.jd y := rfl
      _ = Q • g.c7 f y := congrArg (fun B => Q • B) (d7 y hy)
      _ = (aZW N).c7 f y := rfl
      _ = _ := evk N z.1 z.2 (hWU hy)
  have lZ : acF N.epsilon 0 (fun q v w => byE N q v w) :=
    N.aj0.close
  have qO : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j gQ.jd 0‖ ≤
      iBo := by
    intro j hj
    rw [(hcoeff.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
    exact hB (by linarith) lZ horder z hz j hj
  have hell : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gQ.inner 0 v v := by
    intro v
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ gQ.jd 0 v v
    rw [hcoeff.self_of_nhds]
    exact ppr N.epsilon_pos hepsilon lZ (by omega) z hz v
  have ad5 (y : E) (hy : y ∈ W) (v w : E) :
      gE.inner y v w = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    congrArg (fun B => B v w) (d7 y hy)
  have hfzero : f 0 = N.center := by
    rw [show f 0 = N.cO (z.1, z.2) from cJg N z.1 z.2]
    exact bk7 N hcenter
  have hscalar : Q ≤ D.aF (f 0) := by
    have aap := N.connection.av9 D (f := id)
      isOpen_univ contMDiff_id.contMDiffOn
      (fun y _ v w => by simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq])
      (mem_univ N.center)
    simp only [id_eq] at aap
    rw [hfzero, ← aap]
  have h := p0k D gE DE hQ hCg hCe hW aTp
    (hf.mono hWU) (fun y hy => hinv y (hWU hy)) ad5 hscalar
    (awQ gQ DQ qO hell) (ay2 gQ DQ qO hell)
  simpa only [hfzero] using h
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem ypY (N : d9 g) {H : Set M}
    (hH : IsClosed H) (hNH : Disjoint N.lK H) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ N.epsilon⁻¹ ∧
      N.region (-delta) delta ⊆ Hᶜ := by
  let D : Set e8 := univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
  let W := D ∩ N.cO ⁻¹' Hᶜ
  have hW : IsOpen W := N.acz.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod isOpen_Ioo) hH.isOpen_compl
  have hpos := inv_pos.mpr N.epsilon_pos
  have agO : (univ ×ˢ ({0} : Set ℝ) : Set e8) ⊆ W := by
    intro z hz
    have hz0 : z.2 = 0 := hz.2
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · change -N.epsilon⁻¹ < z.2 ∧ z.2 < N.epsilon⁻¹
      rw [hz0]
      exact ⟨neg_lt_zero.mpr hpos, hpos⟩
    · apply Set.disjoint_left.mp hNH
      rw [N.amF]
      exact ⟨z, hz, rfl⟩
  obtain ⟨u, v, _hu, hv, hsu, htv, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW agO
  obtain ⟨rho, jD, hball⟩ :=
    Metric.mem_nhds_iff.mp (hv.mem_nhds (htv (mem_singleton 0)))
  refine ⟨min rho N.epsilon⁻¹, lt_min jD hpos, min_le_right _ _, ?_⟩
  intro x hx
  have hzv : (N.dD x).2 ∈ v := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hx.2.1, min_le_left rho N.epsilon⁻¹],
      lt_of_lt_of_le hx.2.2 (min_le_left _ _)⟩
  have h := (huv ⟨hsu (mem_univ _), hzv⟩).2
  simpa only [mem_preimage, M36.bk7 N hx.1] using h
theorem ypW (N : d9 g) :
    Qm (N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))) := by
  have hpos := inv_pos.mpr N.epsilon_pos
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply N.acz.continuousOn.mono
  intro z hz
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem ypX (N : d9 g) :
    N.cO '' (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) ⊆
      N.carrier := by
  have hpos := inv_pos.mpr N.epsilon_pos
  rintro x ⟨z, hz, rfl⟩
  exact M36.b6y N z
    ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem ypZ (N : d9 g) {x : M} (hx : x ∈ N.carrier)
    (hmid : x ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))) :
    x ∈ N.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ∪
      N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
  have hz := (N.aa3 x hx).2
  by_cases hneg : (N.dD x).2 < -N.epsilon⁻¹ / 2
  · exact Or.inl ⟨hx, hz.1, hneg⟩
  · apply Or.inr
    refine ⟨hx, ?_, hz.2⟩
    by_contra h
    apply hmid
    exact ⟨N.dD x, ⟨mem_univ _, le_of_not_gt hneg, le_of_not_gt h⟩,
      M36.bk7 N hx⟩
end PoincareMT.M45
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem pLv (N : d9 g) {x : M} (hx : x ∈ N.carrier) :
    ∃ d : Qf (𝓡 3) x,
      mvfderiv (𝓡 3) (fun y => (N.dD y).2) x d = 1 := by
  let z := N.dD x
  have hz := N.aa3 x hx
  have hk := (M36.cSZ N hz).mdifferentiableAt (by simp)
  have hf := (M36.dEf N hx).snd.mdifferentiableAt (by simp)
  have hright := M36.bk7 N hx
  have heq : (fun y => (N.dD y).2) ∘ N.cO =ᶠ[𝓝 z]
      Prod.snd := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz] with w hw
    exact congrArg Prod.snd (M36.bPV N w hw)
  have hd : mvfderiv IC
      ((fun y => (N.dD y).2) ∘ N.cO) z (0, 1) = 1 := by
    change mfderiv IC 𝓘(ℝ, ℝ) _ z (0, 1) = 1
    rw [heq.mfderiv_eq, mfderiv_snd]
    rfl
  rw [mvfderiv_comp_apply_of_eq z hf hk hright] at hd
  exact ⟨_, hd⟩
theorem ypV (N : d9 g) {K : Set M} (hK : IsClosed K)
    (hB : frontier K = N.lK)
    (hleft : N.region (-N.epsilon⁻¹) 0 ⊆ interior K)
    (hright : N.region 0 N.epsilon⁻¹ ⊆ Kᶜ) {x : M} (hx : x ∈ N.carrier) :
    x ∈ K ↔ (N.dD x).2 ≤ 0 := by
  have hz := (N.aa3 x hx).2
  constructor
  · intro aJB
    by_contra h
    exact hright ⟨hx, lt_of_not_ge h, hz.2⟩ aJB
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact interior_subset (hleft ⟨hx, hz.1, h⟩)
    · have hxB := (M36.b2a N).mpr ⟨hx, h⟩
      rw [← hB] at hxB
      exact hK.closure_eq ▸ frontier_subset_closure hxB
theorem ypK [Qn M]
    (N : d9 g) {K C : Set M} (hK : IsClosed K)
    (hinterior : (interior K).Nonempty) (kZ : K ≠ univ)
    (hB : frontier K = N.lK) (hNC : N.carrier ⊆ C)
    {x : M} (hx : x ∈ frontier K) :
    ∃ U : Set M, ∃ f : M → ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ C ∧
      (∀ y ∈ U, y ∈ K ↔ f y ≤ 0) ∧ f x = 0 ∧
      Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
      ∃ d : Qf (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) f x d ≠ 0 := by
  have hxN := N.abQ (hB ▸ hx)
  have hx0 := ((M36.b2a N).mp (hB ▸ hx)).2
  obtain ⟨d, hd⟩ := pLv N hxN
  have b5n : d ≠ 0 := by intro h; simp only [h, map_zero, zero_ne_one] at hd
  rcases p0y N hK hinterior kZ hB with kH | kH
  · refine ⟨N.carrier, fun y => (N.dD y).2, N.rO,
      hxN, hNC, fun y hy => ypV N hK hB kH.1 kH.2 hy,
      hx0, (fun y hy => (N.afX y hy).snd), d, b5n, ?_⟩
    rw [hd]
    norm_num
  · refine ⟨N.carrier, fun y => -(N.dD y).2, N.rO,
      hxN, hNC, ?_, by simp only [hx0, neg_zero],
      (fun y hy => (N.afX y hy).snd.neg), d, b5n, ?_⟩
    · intro y hy
      have hz := (N.aa3 y hy).2
      constructor
      · intro hyK
        by_contra h
        have hneg : (N.dD y).2 < 0 := by linarith
        exact kH.1 ⟨hy, hz.1, hneg⟩ hyK
      · intro h
        have hnonneg : 0 ≤ (N.dD y).2 := by linarith
        rcases lt_or_eq_of_le hnonneg with hpos | hzero
        · exact interior_subset (kH.2 ⟨hy, hpos, hz.2⟩)
        · have hyB := (M36.b2a N).mpr ⟨hy, hzero.symm⟩
          rw [← hB] at hyB
          exact hK.closure_eq ▸ frontier_subset_closure hyB
    · change (mvfderiv (𝓡 3) (-(fun y => (N.dD y).2)) x) d ≠ 0
      rw [mvfderiv_neg]
      simpa only [neg_apply, hd] using (by norm_num : -(1 : ℝ) ≠ 0)
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem pQp
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {M B c : ℝ} (hc : 0 < c)
    (agz : ∀ n : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop,
      ∃ e : aJN S k A ((n : ℝ) * c) B 1,
        ∀ s hs x, x ∈ S.aj2 k A →
          (S.flow k).scalar (e.embedding.aaF s hs x) ≤ M * S.scale k) :
    ∀ t ∈ J, ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection t).aF x ≤ M := by
  intro t ht x
  have htime := G.exhaustion.bJr {t} isCompact_singleton
    (singleton_subset_iff.mpr ht)
  obtain ⟨j, hj⟩ := htime.exists
  have aBR : t ≤ 0 := (hj (mem_singleton t)).2
  obtain ⟨n, hn⟩ := exists_nat_gt ((|t| + 1) / c)
  have afkl : |t| + 1 < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn
  have aR4 : t ∈ Icc (-((n : ℝ) * c)) 0 := by
    exact ⟨by linarith [neg_abs_le t], aBR⟩
  have exM : (0 : ℝ) ∈ Icc (-((n : ℝ) * c)) 0 :=
    ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩
  let g := G.limit.flow.metric 0
  let : Qh G.limit.carrier.carrier := G.limit.connectedSpace
  let : Qy G.limit.carrier.carrier := g.toMetricSpace
  let r := dist x G.limit.base + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hx : x ∈ g.ball G.limit.base r := by
    rw [← g.toMetricSpace_ball]
    change dist x G.limit.base < r
    dsimp [r]
    linarith
  have a6E := jVH G hr
    (by norm_num : (1 : ℝ) < 2)
  have chL := G.ahP.tendsto_atTop.eventually
    (agz n (2 * r) (by positivity))
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  have ae3 : ∀ᶠ _k : ℕ in atTop,
      (G.limit.flow.connection t).aF x ≤ M + epsilon := by
    filter_upwards [a6E, chL,
      iyD G ht (isCompact_singleton (x := x)) hepsilon]
      with k a6E chL acM
    obtain ⟨e, hbound⟩ := chL
    obtain ⟨htk, _, yJ⟩ := acM
    let y := aYe G k x
    have hy : y ∈ S.aj2 (G.subsequence k) (2 * r) :=
      a6E.2 (mem_image_of_mem _ hx)
    have ax7 : x ∈ G.exhaustion.space k := by
      simpa only [eVB] using a6E.1 hx
    have hzero : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
      ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
    have axB : e.embedding.aaF 0 exM y =
        (G.embedding k).aaF 0 hzero x := by
      rw [e.aL2 exM y hy, l3g]
    have aap := jVZ e.embedding (G.embedding k)
      ordConnected_Icc ordConnected_Icc hy ax7 exM hzero axB t aR4 htk
    have hsource := hbound t aR4 y hy
    rw [aap] at hsource
    have aiA :
        (S.flow (G.subsequence k)).scalar ((G.embedding k).aaF t htk x) /
          S.scale (G.subsequence k) ≤ M :=
      (div_le_iff₀ (S.aez (G.subsequence k))).mpr hsource
    have zL := yJ x (mem_singleton x)
    linarith [(abs_lt.mp zL).1]
  exact ae3.exists.choose_spec
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, Qd (M k)]
  [∀ k, Qg (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
theorem xWK
    (H : ∀ k, zX (F k) (T k) (M k))
    (Q : ∀ k, arM (H k))
    (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
    (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
    (hdiv : Tendsto (fun k =>
      ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
    {J : Set ℝ} (G : ab9
      (a10 H Q x hpos hdiv) J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (dQ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.limit.rS.carrier)
    (q : aZ) (hcenter : dQ (q, 0) = G.limit.base)
    {delta : ℝ} (hdelta : 0 < delta)
    (oq : ∀ s ∈ Icc (-1 : ℝ) 0,
      oP (G.limit.flow.metric s) dQ = ada s)
    (jo : kD.{u}) {K B : ℝ} {accuracy : ℕ → ℝ}
    (hK : 0 < K) (hB : 0 < B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 < K)
    (hconstant : ∀ k, (H k).awW = B)
    (horn : ∀ k, apt (Q k).extension (accuracy k))
    (hx : ∀ k, x k ∈ (horn k).carrier)
    (fq : ∀ k, ∀ y ∈ (horn k).aa4,
      ((Q k).extension.extended.connection (T k)).aF y ≤ K) :
    ∀ᶠ k : ℕ in atTop,
      ∃ N : zS (Q (G.subsequence k)).extension.extended
          (T (G.subsequence k)) delta,
        N.center = x (G.subsequence k) ∧ N.carrier ⊆ (horn (G.subsequence k)).carrier := by
  have lZ := xWL G hJI dQ
    dQ.contMDiff hdelta oq
  obtain ⟨A, hA, aHH⟩ :=
    xUt G hJI dQ q hcenter hdelta lZ
  have lU := G.ahP.tendsto_atTop.eventually
    (gIW H Q x hpos hdiv jo
      hK hB aix hconstant horn hx fq A hA)
  filter_upwards [aHH, lU] with k hk hin
  obtain ⟨_hI, N, baI, _hNscale, _hNcarrier, _hNcoordinate,
    _hNinverse, _hNsphere, _hNpoint, bJy⟩ := hk
  exact ⟨N, baI, bJy.trans hin⟩
end PoincareMT.M32
end
