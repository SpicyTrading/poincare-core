/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import PoincareCore.Part135
import PoincareCore.Part136
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContDiffAt
local notation:max "Qh" => ContMDiff
local notation:max "Qi" => ContDiff
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => IsCompact
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => HasCompactSupport
local notation:max "Qp" => ContinuousOn
local notation:max "Qq" => Continuous
local notation:max "Qr" => MDifferentiableAt
local notation:max "Qs" => DifferentiableAt
local notation:max "Qt" => OpenPartialHomeomorph
local notation:max "Qu" => BorelSpace
local notation:max "Qv" => ContDiffOn
local notation:max "Qw" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
def cvj (A : l5.{u}) : Prop :=
  ∀ x : A.carrier, Subsingleton (FundamentalGroup A.carrier x)
theorem x8m {A B : l5.{u}}
    (e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (hA : cvj A) : cvj B := by
  intro y
  let := hA (e.symm y)
  have h := (e.toHomeomorph.bjn (e.symm y)).symm.toEquiv.subsingleton
  change Subsingleton (FundamentalGroup B.carrier (e (e.symm y))) at h
  simpa only [e.apply_symm_apply] using h
theorem pUz {A : l5.{u}}
    (C : aAY A) (hA : cvj A) :
    cvj C.carrier := by
  let e : C.carrier.carrier ≃ₜ range C.inclusion :=
    C.bSV.isEmbedding.toHomeomorph
  have hclopen : IsClopen (range C.inclusion) := by
    refine ⟨?_, C.bSV.isOpen_range⟩
    rw [C.cRh]
    exact isClosed_connectedComponent
  intro x
  let := hA (e x).1
  exact ((e.bjn x).trans
    (hclopen.bjn (e x))).toEquiv.subsingleton
theorem x8n {A : l5.{u}}
    (C : aAY A) (hA : cvj A) :
    SimplyConnectedSpace C.carrier.carrier := by
  let : ConnectedSpace C.carrier.carrier := connectedSpace_iff_univ.mpr C.connected
  let : LocallyPathConnectedSpace C.carrier.carrier :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) C.carrier.carrier
  let : PathConnectedSpace C.carrier.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  exact l6u _
    (pUz C hA)
theorem pUA {A B : l5.{u}}
    (C : a8b A B)
    (aiE : ∀ i : Fin C.a4D, C.kind i = .awG →
      cvj (C.piece i)) : cvj B := by
  let : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) B.carrier
  intro y
  have hy : y ∈ ⋃ i : {i // C.kind i = .awG}, C.bA8 i.1 := by
    rw [C.ede]
    exact mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨x, _, rfl⟩ := (C.awG i.1 i.2).aoi.symm.subset hi
  let e := (Homeomorph.Set.univ (C.piece i.1).carrier).symm.trans
    (C.awG i.1 i.2).toHomeomorph
  have hclopen : IsClopen (C.bA8 i.1) := by
    obtain ⟨z, hz⟩ := C.c3e i.1 i.2
    rw [hz]
    exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let := aiE i.1 i.2 x
  exact ((e.bjn x).trans
    (hclopen.bjn (e x))).symm.toEquiv.subsingleton
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem pFE
    {a b : ℝ} (hab : a < b) (F : bY n M (Icc a b))
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qf (𝓡 n) (𝓡 n) ∞ e U)
    {H : Set (Qa ℝ (Fin n))} (hH : Qm H) (hHU : H ⊆ U)
    (m : ℕ) {rho : ℝ} (jD : 0 < rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |s - t| < delta → ∀ x ∈ H, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun y => (F.metric s).c7 e y -
          (F.metric t).c7 e y) x‖ < rho := by
  classical
  have hc (j : Fin (m + 1)) : Qp
      (fun z : ℝ × Qa ℝ (Fin n) =>
        iteratedFDeriv ℝ j.val ((F.metric z.1).c7 e) z.2)
      (Icc a b ×ˢ H) :=
    (rH.lMp hab F hU he j.val).mono
      (fun _ hz => ⟨hz.1, hHU hz.2⟩)
  choose d hd hmod using fun j : Fin (m + 1) =>
    (hc j).iqB isCompact_Icc hH jD
  let delta := Finset.univ.inf' Finset.univ_nonempty d
  have hdelta : 0 < delta := (Finset.lt_inf'_iff _).mpr (fun j _ => hd j)
  refine ⟨delta, hdelta, ?_⟩
  intro s hs t ht hst x hx j hj
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have cQ : |s - t| < d i := hst.trans_le (Finset.inf'_le d (Finset.mem_univ i))
  have h := hmod i s hs t ht cQ x hx
  have he' := he.contMDiffAt (hU.mem_nhds (hHU hx))
  have hnew := (F.metric s).aii he'
  have hold := (F.metric t).aii he'
  change ‖iteratedFDeriv ℝ j
    ((F.metric s).c7 e - (F.metric t).c7 e) x‖ < rho
  rw [iteratedFDeriv_sub_apply (hnew.of_le (by exact_mod_cast le_top))
    (hold.of_le (by exact_mod_cast le_top))]
  simpa only [dist_eq_norm] using h
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT.je
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem xQG {theta : ℝ} (lX : 0 < theta) (a b : ℝ) :
    a ^ 2 ≤ (1 + theta) * b ^ 2 + (1 + theta⁻¹) * (a - b) ^ 2 := by
  have hid : theta * ((1 + theta) * b ^ 2 + (1 + theta⁻¹) * (a - b) ^ 2 - a ^ 2) =
      (theta * b - (a - b)) ^ 2 := by
    field_simp
    ring
  have h := sq_nonneg (theta * b - (a - b))
  rw [← hid] at h
  have aKe := nonneg_of_mul_nonneg_right h lX
  linarith
theorem xQH
    (g : RiemannianMetric n M) {r : ℕ}
    (T S : r6 n M r) (x : M)
    {theta : ℝ} (lX : 0 < theta) :
    g.acp T x ^ 2 ≤ (1 + theta) * g.acp S x ^ 2 +
      (1 + theta⁻¹) * g.acp (fun y v => T y v - S y v) x ^ 2 := by
  unfold RiemannianMetric.acp
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => xQG lX _ _
theorem xQI {g : RiemannianMetric n M}
    (D : aO g) {r : ℕ} {T S : r6 n M r}
    (hT : vX T) (hS : vX S) (m : ℕ) :
    D.aaC (fun y v => T y v - S y v) m =
      fun y v => D.aaC T m y v -
        D.aaC S m y v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change D.j7
        (D.aaC (fun y v => T y v - S y v) m) =
      fun y v => D.j7 (D.aaC T m) y v -
        D.j7 (D.aaC S m) y v
    rw [ih]
    exact D.cYN
      (D.bdw hT m)
      (D.bdw hS m)
theorem xQJ {g : RiemannianMetric n M}
    (D : aO g) {r : ℕ} {T S : r6 n M r}
    (hT : vX T) (hS : vX S)
    (m : ℕ) (x : M) {theta : ℝ} (lX : 0 < theta) :
    (∑ j ∈ Finset.range (m + 1),
      g.acp (D.aaC T j) x ^ 2) ≤
      (1 + theta) * (∑ j ∈ Finset.range (m + 1),
        g.acp (D.aaC S j) x ^ 2) +
      (1 + theta⁻¹) * (∑ j ∈ Finset.range (m + 1),
        g.acp (D.aaC (fun y v => T y v - S y v) j) x ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [xQI D hT hS]
  exact xQH g _ _ x lX
section Comparison
variable {X : Type u} [Qc X]
  [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
theorem xQK
    (g : RiemannianMetric 3 X) (D : aO g)
    {B C : r6 3 X 2}
    (hB : vX B) (hC : vX C)
    (m : ℕ) (x : X) {theta : ℝ} (lX : 0 < theta) :
    aYV g D B m x ≤
      (1 + theta) * aYV g D C m x +
      (1 + theta⁻¹) * (∑ j ∈ Finset.range (m + 1),
        g.acp (D.aaC (fun y v => B y v - C y v) j) x ^ 2) := by
  have h := xQJ D
    (hB.sub (rH.ev7 g))
    (hC.sub (rH.ev7 g)) m x lX
  have heq : (fun y v => (B y v - g.inner y (v 0) (v 1)) -
      (C y v - g.inner y (v 0) (v 1))) = (fun y v => B y v - C y v) := by
    funext y v
    ring
  rw [heq] at h
  exact h
theorem xQw
    (g : RiemannianMetric 3 X) (D : aO g)
    (C : r6 3 X 2) (hC : vX C)
    (m : ℕ) (U : Set X) {epsilon b : ℝ} (hb : b < epsilon ^ 2)
    (hbound : ∀ x ∈ U, aYV g D C m x ≤ b) :
    ∃ eta b' : ℝ, 0 < eta ∧ b' < epsilon ^ 2 ∧
      ∀ B : r6 3 X 2, vX B →
        (∀ x ∈ U, (∑ j ∈ Finset.range (m + 1),
          g.acp (D.aaC
            (fun y v => B y v - C y v) j) x ^ 2) ≤ eta) →
        ∀ x ∈ U, aYV g D B m x ≤ b' := by
  let theta := (epsilon ^ 2 - b) / (2 * (|b| + 1))
  have lX : 0 < theta := div_pos (sub_pos.mpr hb) (by positivity)
  have fXw : theta * (|b| + 1) = (epsilon ^ 2 - b) / 2 := by
    dsimp only [theta]
    field_simp
  have abK : theta * b ≤ (epsilon ^ 2 - b) / 2 := by
    calc
      _ ≤ theta * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) lX.le
      _ ≤ theta * (|b| + 1) := mul_le_mul_of_nonneg_left (by linarith) lX.le
      _ = _ := fXw
  have hbase : (1 + theta) * b < epsilon ^ 2 := by nlinarith
  let gap := epsilon ^ 2 - (1 + theta) * b
  have o8 : 0 < gap := sub_pos.mpr hbase
  let eta := gap / (2 * (1 + theta⁻¹))
  have hcoef : 0 < 1 + theta⁻¹ := by positivity
  have jh : 0 < eta := div_pos o8 (by positivity)
  have heq : (1 + theta⁻¹) * eta = gap / 2 := by
    dsimp only [eta]
    field_simp
  refine ⟨eta, (1 + theta) * b + (1 + theta⁻¹) * eta, jh, ?_, ?_⟩
  · rw [heq]
    dsimp only [gap]
    linarith only [hbase]
  · intro B hB yJ x hx
    exact (xQK g D hB hC m x lX).trans
      (add_le_add
        (mul_le_mul_of_nonneg_left (hbound x hx) (by positivity))
        (mul_le_mul_of_nonneg_left (yJ x hx) hcoef.le))
end Comparison
end PoincareMT.je
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qd E M] [Qe (𝓡 3) ∞ M]
structure bm7 (g : RiemannianMetric 3 M) (R : ℝ) where
  chart : PartialDiffeomorph (𝓡 3) (𝓡 3) E M ∞
  centre : M
  source : chart.source = Metric.ball 0 R
  target : chart.target = g.ball centre R
  zero : chart 0 = centre
  normalized : ∀ v w, g.c7 chart 0 v w = inner ℝ v w
  radial : ∀ v ∈ Metric.ball 0 R,
    g.og (fun t : ℝ => chart (t • v)) {t | t • v ∈ Metric.ball 0 R}
  speed : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
    g.cV (chart (t • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => chart (s • v)) t 1) = ‖v‖
  distance : ∀ v ∈ Metric.ball 0 R, g.edist centre (chart v) = ENNReal.ofReal ‖v‖
namespace bm7
variable {g : RiemannianMetric 3 M} {R : ℝ} (C : bm7 g R)
theorem smooth : Qf (𝓡 3) (𝓡 3) ∞ C.chart (Metric.ball 0 R) := by
  simpa only [C.source] using C.chart.contMDiffOn
theorem invertible {x : E} (hx : x ∈ Metric.ball 0 R) :
    (mfderiv (𝓡 3) (𝓡 3) C.chart x).IsInvertible := by
  exact ⟨(C.chart.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
    (C.source.symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
theorem gauss {x : E} (hx : x ∈ Metric.ball 0 R) (w : E) :
    g.c7 C.chart x x w = inner ℝ x w :=
  abq.eon g C.smooth C.radial C.speed x hx w
theorem pGq (D : aO g) {H ρ : ℝ}
    (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (H * s ^ 2) * Real.exp (max 1 (H * s ^ 2)) ≤ 3)
    (kq : ∀ y ∈ C.chart '' Metric.ball 0 R, D.iQ y ≤ H)
    {x : E} (hx : x ∈ Metric.closedBall 0 (2 * ρ)) (v : E) :
    (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 C.chart x v v ∧
      g.c7 C.chart x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 := by
  have ads (w : E) (hw : w ∈ Metric.ball 0 R) :
      g.og (fun t : ℝ => C.chart (t • w))
          {t | t • w ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (C.chart (t • w))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => C.chart (s • w)) t 1) = ‖w‖ ∧
          g.edist C.centre (C.chart (t • w)) ≤ ENNReal.ofReal ‖w‖ * ENNReal.ofReal t := by
    refine ⟨C.radial w hw, fun t ht => ⟨C.speed w hw t ht, ?_⟩⟩
    have htw : t • w ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)).trans_lt
        (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hw)
    rw [C.distance _ htw, norm_smul, Real.norm_of_nonneg ht.1,
      ENNReal.ofReal_mul ht.1, mul_comm]
  have hball : ∀ y ∈ g.ball C.centre R, D.iQ y ≤ H := by
    intro y hy
    have hyt : y ∈ C.chart.target := C.target.symm ▸ hy
    apply kq y
    exact ⟨C.chart.symm y, C.source ▸ C.chart.map_target hyt, C.chart.right_inv hyt⟩
  exact ((g.goi D hρR cQ C.smooth C.normalized
    ads hball x hx).2 v).2
end bm7
end PoincareMT.je
end
section
noncomputable section
open Set TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
namespace ahq
theorem yal
    {M N : Type u} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qd (Qa ℝ (Fin 3)) N]
    [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
    [T3Space M] [T3Space N] [SecondCountableTopology M]
    [Qn M] [Qu M] [Qn N] [Qu N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) {f : M → N}
    (hf : Qh (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (d7 : ∀ x (v w : Qb (𝓡 3) x),
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) = g.inner x v w)
    (A : Set M) :
    m7 h (f '' A) = m7 g A := by
  have hvol (B : Set M) (hB : MeasurableSet B) :=
    l67 g h hf hinj d7 hB
  apply le_antisymm
  · obtain ⟨B, hAB, hB, aE4⟩ := exists_measurable_superset (m7 g) A
    calc
      m7 h (f '' A) ≤ m7 h (f '' B) :=
        measure_mono (image_mono hAB)
      _ = m7 g B := hvol B hB
      _ = m7 g A := aE4
  · obtain ⟨B, hAB, hB, aE4⟩ :=
      exists_measurable_superset (m7 h) (f '' A)
    have hpre : A ⊆ f ⁻¹' B := fun x hx => hAB (mem_image_of_mem _ hx)
    calc
      m7 g A ≤ m7 g (f ⁻¹' B) :=
        measure_mono hpre
      _ = m7 h (f '' (f ⁻¹' B)) :=
        (hvol _ (hf.continuous.measurable hB)).symm
      _ ≤ m7 h B := measure_mono (image_preimage_subset _ _)
      _ = m7 h (f '' A) := aE4
end ahq
namespace l5
def bUd (S : l5.{u}) (U : Opens S.carrier) :
    l5.{u} where
  carrier := U
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
variable (S : l5.{u}) (U : Opens S.carrier)
def cKh (g : RiemannianMetric 3 S.carrier) :
    RiemannianMetric 3 (S.bUd U).carrier :=
  g.atF Subtype.val
    (Poincare.auM (𝓡 3) U)
def eV7 (g : RiemannianMetric 3 S.carrier) :
    aO (S.cKh U g) := (S.cKh U g).abj
theorem yam :
    Topology.IsOpenEmbedding (Subtype.val : (S.bUd U).carrier → S.carrier) :=
  U.isOpen.isOpenEmbedding_subtypeVal
theorem iAh :
    Qh (𝓡 3) (𝓡 3) ∞ (Subtype.val : (S.bUd U).carrier → S.carrier) :=
  contMDiff_subtype_val
@[simp] theorem yan :
    range (Subtype.val : (S.bUd U).carrier → S.carrier) = U :=
  Subtype.range_coe_subtype
@[simp] theorem pVr (g : RiemannianMetric 3 S.carrier)
    (x : (S.bUd U).carrier) (v w : Qb (𝓡 3) x) :
    (S.cKh U g).inner x v w =
      g.inner x.val (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x w) := rfl
theorem l68 (g : RiemannianMetric 3 S.carrier) (D : aO g)
    (x : (S.bUd U).carrier) :
    (S.eV7 U g).aF x = D.aF x.val :=
  (S.eV7 U g).av9 D isOpen_univ
    (S.iAh U).contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem pVs (g : RiemannianMetric 3 S.carrier) (D : aO g)
    (x : (S.bUd U).carrier) :
    (S.eV7 U g).iQ x = D.iQ x.val :=
  (S.eV7 U g).bj7 D isOpen_univ
    (S.iAh U).contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem l69 (g : RiemannianMetric 3 S.carrier) (D : aO g)
    (x : (S.bUd U).carrier) :
    (S.eV7 U g).agn x = D.agn x.val :=
  adY.ddj
    (S.eV7 U g) D isOpen_univ
    (S.iAh U).contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem yao (g : RiemannianMetric 3 S.carrier)
    (A : Set (S.bUd U).carrier) :
    m7 g (Subtype.val '' A) =
      m7 (S.cKh U g) A :=
  ahq.yal
    (S.cKh U g) g (S.iAh U) Subtype.val_injective
    (fun _ _ _ => rfl) A
theorem yap (hU : IsClosed (U : Set S.carrier))
    (g : RiemannianMetric 3 S.carrier) (x y : (S.bUd U).carrier) :
    (S.cKh U g).edist x y = g.edist x.val y.val :=
  RiemannianMetric.dw7 hU g (S.cKh U g)
    (S.pVr U g) x y
end l5
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.alE.dd1
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
structure Solution (g₀ : RiemannianMetric n M) where
  time : ℝ
  af7 : 0 < time
  flow : bY n M (Ico 0 time)
  initial : flow.metric 0 = g₀
variable {g₀ : RiemannianMetric n M}
theorem Solution.ahN (hunique : cIT n M)
    (A B : Solution g₀) {t : ℝ} (htA : t ∈ Ico 0 A.time)
    (htB : t ∈ Ico 0 B.time) : A.flow.metric t = B.flow.metric t := by
  exact hunique _ _ A.flow B.flow ⟨⟨le_rfl, A.af7⟩, fun _ h => h.1⟩
    ⟨⟨le_rfl, B.af7⟩, fun _ h => h.1⟩ (A.initial.trans B.initial.symm)
    ⟨htA, htB⟩
noncomputable def lifetime (g₀ : RiemannianMetric n M) : ℝ≥0∞ :=
  ⨆ A : Solution g₀, ENNReal.ofReal A.time
theorem l62 {t : ℝ} (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < lifetime g₀) :
    ∃ A : Solution g₀, t < A.time := by
  obtain ⟨A, hA⟩ := (lt_iSup_iff).mp h
  exact ⟨A, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hA⟩
theorem iAg (A : Solution g₀) {t : ℝ} (ht : t < A.time) :
    ENNReal.ofReal t < lifetime g₀ := by
  exact ((ENNReal.ofReal_lt_ofReal_iff A.af7).mpr ht).trans_le
    (le_iSup (fun B : Solution g₀ => ENNReal.ofReal B.time) A)
theorem ayl (A : Solution g₀) : 0 < lifetime g₀ := by
  simpa only [ENNReal.ofReal_zero] using iAg A A.af7
noncomputable def eV6 (A : Solution g₀) (t : ℝ) : Solution g₀ :=
  if h : 0 ≤ t ∧ ENNReal.ofReal t < lifetime g₀ then
    (l62 h.1 h.2).choose else A
theorem l63 (A : Solution g₀) {t : ℝ}
    (ht : 0 ≤ t ∧ ENNReal.ofReal t < lifetime g₀) :
    t < (eV6 A t).time := by
  simp only [eV6, dif_pos ht]
  exact (l62 ht.1 ht.2).choose_spec
theorem pVm (hunique : cIT n M)
    (A B : Solution g₀) {t : ℝ} (ht : t ∈ Ico 0 B.time) :
    (eV6 A t).flow.metric t = B.flow.metric t := by
  exact (eV6 A t).ahN hunique B
    ⟨ht.1, l63 A ⟨ht.1, iAg B ht.2⟩⟩ ht
theorem pVn (B : Solution g₀) {t : ℝ} (ht : t ∈ Ico 0 B.time) :
    Ico 0 B.time ∈ 𝓝[{s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < lifetime g₀}] t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds ht.2)] with s hs hst
  exact ⟨hs.1, hst⟩
noncomputable def eyd (hunique : cIT n M)
    (A : Solution g₀) :
    bY n M {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < lifetime g₀} where
  metric t := (eV6 A t).flow.metric t
  connection t := (eV6 A t).flow.connection t
  interval := ⟨by
    intro a ha b hb t ht
    exact ⟨ha.1.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩⟩
  nontrivial := by
    refine ⟨0, ⟨le_rfl, ?_⟩, A.time / 2, ⟨by linarith [A.af7], ?_⟩, ?_⟩
    · simpa only [ENNReal.ofReal_zero] using ayl A
    · exact iAg A (by linarith [A.af7])
    · linarith [A.af7]
  smooth := by
    intro p hp
    let B := eV6 A p.1
    have ht : p.1 ∈ Ico 0 B.time := ⟨hp.1.1, l63 A hp.1⟩
    have cGG : Ico 0 B.time ×ˢ (univ : Set M) ∈
        𝓝[({t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < lifetime g₀} ×ˢ univ)] p := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds
          ((isOpen_Iio.preimage continuous_fst).mem_nhds ht.2)] with q hq hqt
      exact ⟨⟨hq.1.1, hqt⟩, mem_univ _⟩
    apply ContMDiffWithinAt.congr_of_eventuallyEq_of_mem
      ((B.flow.smooth p ⟨ht, mem_univ _⟩).mono_of_mem_nhdsWithin cGG) _ hp
    filter_upwards [cGG] with q hq
    rw [pVm hunique A B hq.1]
  equation := by
    intro t ht x v w
    let B := eV6 A t
    have htB : t ∈ Ico 0 B.time := ⟨ht.1, l63 A ht⟩
    apply ((B.flow.equation t htB x v w).mono_of_mem_nhdsWithin
      (pVn B htB)).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [pVn B htB] with s hs
    rw [pVm hunique A B hs]
theorem pVh (hunique : cIT n M) (A : Solution g₀) :
    (eyd hunique A).metric 0 = g₀ :=
  (eV6 A 0).initial
theorem pVi (A : Solution g₀) : ENNReal.ofReal A.time ≤ lifetime g₀ :=
  le_iSup (fun B : Solution g₀ => ENNReal.ofReal B.time) A
theorem l64 (hfinite : lifetime g₀ ≠ ⊤) :
    {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < lifetime g₀} =
      Ico 0 (lifetime g₀).toReal := by
  ext t
  constructor
  · rintro ⟨ht, he⟩
    exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hfinite).mp he⟩
  · rintro ⟨ht, he⟩
    exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hfinite).mpr he⟩
noncomputable def l65 (hunique : cIT n M)
    (A : Solution g₀) (hfinite : lifetime g₀ ≠ ⊤) :
    bY n M (Ico 0 (lifetime g₀).toReal) where
  metric := (eyd hunique A).metric
  connection := (eyd hunique A).connection
  interval := ordConnected_Ico
  nontrivial := by
    rw [← l64 hfinite]
    exact (eyd hunique A).nontrivial
  smooth := by
    rw [← l64 hfinite]
    exact (eyd hunique A).smooth
  equation := by
    rw [← l64 hfinite]
    exact (eyd hunique A).equation
theorem x99 (hlocal : a6O n M)
    (A : Solution g₀) (hfinite : lifetime g₀ ≠ ⊤) (C : ℝ) :
    ∃ t ∈ Ico 0 (lifetime g₀).toReal, ∃ x : M,
      C < ((l65 hlocal.2.1 A hfinite).connection t).iQ x := by
  by_contra h
  push Not at h
  have hpos : 0 < (lifetime g₀).toReal :=
    ENNReal.toReal_pos (ne_of_gt (ayl A)) hfinite
  obtain ⟨b, hb, F, hF⟩ :=
    hlocal.2.2 _ hpos (l65 hlocal.2.1 A hfinite) ⟨C, h⟩
  let B : Solution g₀ := ⟨b, hpos.trans hb, F,
    (hF ⟨le_rfl, hpos⟩).symm.trans (pVh hlocal.2.1 A)⟩
  have hle := pVi B
  have hlt : lifetime g₀ < ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (hpos.trans hb)).mpr hb
  exact (not_lt_of_ge hle) hlt
theorem x96 (hlocal : a6O n M)
    (g₀ : RiemannianMetric n M) : Nonempty (Solution g₀) := by
  obtain ⟨b, hb, F, hF⟩ := hlocal.1 g₀
  exact ⟨⟨b, hb, F, hF⟩⟩
theorem pVo [CompactSpace M] {J K : Set ℝ}
    (F : bY n M J) (hK : Qm K) (hKJ : K ⊆ J) :
    ∃ C : ℝ, ∀ t ∈ K, ∀ x : M, (F.connection t).iQ x ≤ C := by
  have hE : Qp
      (fun p : ℝ × M => ((F.connection p.1).iQ p.2) ^ 2)
      (J ×ˢ univ) := by
    simpa only [aO.aXU] using
      (aaH.contMDiffOn_flow_curvatureDerivativeEnergy F 0).continuousOn
  have hN : Qp
      (fun p : ℝ × M => (F.connection p.1).iQ p.2)
      (K ×ˢ univ) := by
    apply (hE.mono (prod_mono hKJ (subset_refl _))).sqrt.congr
    intro p _
    exact (Real.sqrt_sq (show 0 ≤ (F.connection p.1).iQ p.2 from
      Real.sqrt_nonneg _)).symm
  obtain ⟨C, hC⟩ :=
    (hK.prod (isCompact_univ : Qm (univ : Set M))).bddAbove_image hN
  exact ⟨C, fun t ht x => hC ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩⟩
theorem x90 [CompactSpace M]
    (hlocal : a6O n M) (A : Solution g₀)
    (hfinite : lifetime g₀ ≠ ⊤) (C s : ℝ) (hs : s < (lifetime g₀).toReal) :
    ∃ t ∈ Ioo (max 0 s) (lifetime g₀).toReal, ∃ x : M,
      C < ((eyd hlocal.2.1 A).connection t).iQ x := by
  have hpos : 0 < (lifetime g₀).toReal :=
    ENNReal.toReal_pos (ne_of_gt (ayl A)) hfinite
  have hmax : max 0 s < (lifetime g₀).toReal := max_lt hpos hs
  obtain ⟨K, hK⟩ := pVo (l65 hlocal.2.1 A hfinite)
    (K := Icc 0 (max 0 s)) isCompact_Icc
    (fun _ ht => ⟨ht.1, ht.2.trans_lt hmax⟩)
  obtain ⟨t, ht, x, hx⟩ := x99 hlocal A hfinite (max C K)
  refine ⟨t, ⟨?_, ht.2⟩, x, (le_max_left C K).trans_lt hx⟩
  by_contra h
  exact (not_lt_of_ge (hK t ⟨ht.1, le_of_not_gt h⟩ x)) ((le_max_right C K).trans_lt hx)
end PoincareMT.alE.dd1
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qn M] [Qu M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem ycU
    (C : nJ g) (e : M ≃ₜ M)
    (alI : C.vQ ⊆ e '' C.vQ)
    (fq : e '' C.aa4 ⊆
      C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) :
    C.carrier \ C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹ ⊆ e '' C.core := by
  let N := C.j9
  let R := C.epsilon⁻¹
  let L := N.region (-R) (R / 2)
  let U := N.region (R / 2) R
  let K := C.vQ ∪ closure L
  have hR : 0 < R := inv_pos.mpr C.epsilon_pos
  have hL : IsConnected L := by
    apply N.aXh
    · rw [C.afa]
    · rw [C.afa]; change R / 2 ≤ R; linarith
    · linarith
  have abH : N.region (-R) (-R / 2) ⊆ L := by
    rintro x ⟨hx, a1i, bn4⟩
    exact ⟨hx, a1i, bn4.trans (by linarith)⟩
  have nZ : (C.vQ ∩ closure L).Nonempty := by
    have hp : C.tZ.center ∈ C.aa4 :=
      C.ar5.symm ▸ C.tZ.aay
    exact ⟨C.tZ.center, C.boX hp,
      closure_mono abH (C.aUy hp)⟩
  have hK : IsConnected K := C.jXF.union nZ hL.closure
  have kO : K ⊆ (e '' C.aa4)ᶜ := by
    intro x hx hxb
    have hxU := fq hxb
    rcases hx with hxC | hxL
    · exact disjoint_left.mp C.byD hxC hxU.1
    · obtain ⟨y, hyU, hyL⟩ := mem_closure_iff.mp hxL U (N.a5F _ _) hxU
      exact (not_lt_of_ge hyU.2.1.le) hyL.2.2
  obtain ⟨p, hp⟩ := C.cKi.nonempty
  have hpK : p ∈ K := Or.inl (C.aUF hp)
  obtain ⟨q, hq, hqp⟩ := alI (C.aUF hp)
  have dq9 : q ∈ C.core := by
    rw [C.l7Y] at hq
    rcases hq with hq | hq
    · exact hq
    · exact False.elim (kO hpK ⟨q, hq, hqp⟩)
  have l7Z : q ∈ C.aa4ᶜ := disjoint_left.mp C.edj dq9
  have heq : e '' C.core = connectedComponentIn (e '' C.aa4)ᶜ p := by
    rw [C.iAF dq9, e.image_connectedComponentIn l7Z,
      e.image_compl, hqp]
  have hsub : K ⊆ e '' C.core := by
    rw [heq]
    exact hK.isPreconnected.subset_connectedComponentIn hpK kO
  rintro x ⟨hx, atQ⟩
  apply hsub
  rw [C.b1R] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · right
    have hdom := C.j9.aa3 x hx
    have hhi : (N.dD x).2 ≤ R / 2 := by
      by_contra h
      apply atQ
      exact ⟨hx, lt_of_not_ge h, by simpa only [C.afa] using hdom.2.2⟩
    have himage : N.aMz.symm.IsImage
        L ((univ : Set aZ) ×ˢ Ioo (-R) (R / 2)) := by
      intro y hy
      change (N.dD y).1 ∈ univ ∧
        (N.dD y).2 ∈ Ioo (-R) (R / 2) ↔
          y ∈ N.carrier ∧ -R < (N.dD y).2 ∧
            (N.dD y).2 < R / 2
      simp only [mem_univ, true_and, mem_Ioo, show y ∈ N.carrier from hy]
    have hclosure := himage.closure.apply_mem_iff hx
    change N.dD x ∈ closure ((univ : Set aZ) ×ˢ
      Ioo (-R) (R / 2)) ↔ x ∈ closure L at hclosure
    apply hclosure.mp
    rw [closure_prod_eq, closure_univ, closure_Ioo (by linarith : -R ≠ R / 2)]
    refine ⟨mem_univ _, ?_, hhi⟩
    exact (show -R < (N.dD x).2 by
      simpa only [C.afa] using hdom.2.1).le
end PoincareMT.nJ
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g h : RiemannianMetric n (Qa ℝ (Fin n))}
theorem l78 (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (r : ℕ) (x u v : Qa ℝ (Fin n))
    (a : Fin r → Qa ℝ (Fin n)) :
    iteratedFDeriv ℝ r (fun y => g.inner y u v) x a =
      iteratedFDeriv ℝ r g.jd x a u v := by
  have hg : Qi ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  change iteratedFDeriv ℝ r (fun y => g.jd y u v) x a = _
  rw [iteratedFDeriv_clm_apply_const_apply (hg.clm_apply contDiff_const)
      (WithTop.coe_le_coe.mpr le_top),
    iteratedFDeriv_clm_apply_const_apply hg (WithTop.coe_le_coe.mpr le_top)]
theorem pW0
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x a u v : Qa ℝ (Fin n)) :
    iteratedFDeriv ℝ 1 (fun y => g.inner y u v) x ![a] =
      fderiv ℝ g.jd x a u v := by
  rw [l78, iteratedFDeriv_one_apply]
  rfl
theorem l75
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x a b u v : Qa ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (fun y => g.inner y u v) x ![a, b] =
      fderiv ℝ (fderiv ℝ g.jd) x a b u v := by
  rw [l78, iteratedFDeriv_two_apply]
  rfl
theorem yeJ
    (B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    {a : ℝ} (hB : ∀ i j k, |B (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j) (EuclideanSpace.basisFun (Fin n) ℝ k)| ≤ a)
    (i j k : Fin n) :
    |asL B (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j) (EuclideanSpace.basisFun (Fin n) ℝ k)| ≤
      (3 / 2 : ℝ) * a := by
  have h₁ := abs_le.mp (hB i j k)
  have h₂ := abs_le.mp (hB j k i)
  have h₃ := abs_le.mp (hB k i j)
  simp only [asL, smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [abs_le]
  constructor <;> linarith
theorem pWU
    (Dg : aO g) (Dh : aO h)
    (x : Qa ℝ (Fin n)) {a b C : ℝ} (ha : 0 ≤ a)
    (hzero : fderiv ℝ g.jd x = 0)
    (fO : ∀ i j k, |fderiv ℝ h.jd x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
      (EuclideanSpace.basisFun (Fin n) ℝ k)| ≤ a)
    (kJ : ∀ i j k l,
      |fderiv ℝ (fderiv ℝ h.jd) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ k) (EuclideanSpace.basisFun (Fin n) ℝ l) -
       fderiv ℝ (fderiv ℝ g.jd) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ k) (EuclideanSpace.basisFun (Fin n) ℝ l)| ≤ b)
    (yQ : (∑ i, ∑ j, |h.aJA x i j|) ≤ C)
    (i j k l : Fin n) :
    |Dh.jW x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) (EuclideanSpace.basisFun (Fin n) ℝ k)
        (EuclideanSpace.basisFun (Fin n) ℝ l) -
      Dg.jW x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) (EuclideanSpace.basisFun (Fin n) ℝ k)
        (EuclideanSpace.basisFun (Fin n) ℝ l)| ≤
      2 * b + (9 / 2 : ℝ) * C * a ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let K (i j k : Fin n) := asL
    (fderiv ℝ h.jd x) (e i) (e j) (e k)
  have hK (i j k : Fin n) : |K i j k| ≤ (3 / 2 : ℝ) * a :=
    yeJ _ fO i j k
  have hprod (i j k l p q : Fin n) :
      |K i j p * K k l q| ≤ ((3 / 2 : ℝ) * a) ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hK i j p) (hK k l q) (abs_nonneg _) (by positivity)
  have hpair (p q : Fin n) :
      |K i l p * K j k q - K j l p * K i k q| ≤ (9 / 2 : ℝ) * a ^ 2 := by
    calc
      _ ≤ |K i l p * K j k q| + |K j l p * K i k q| := abs_sub _ _
      _ ≤ ((3 / 2 : ℝ) * a) ^ 2 + ((3 / 2 : ℝ) * a) ^ 2 :=
        add_le_add (hprod i l j k p q) (hprod j l i k p q)
      _ = _ := by ring
  have afR :
      |∑ p, ∑ q, h.aJA x p q *
        (K i l p * K j k q - K j l p * K i k q)| ≤ (9 / 2 : ℝ) * C * a ^ 2 := by
    calc
      _ ≤ ∑ p, |∑ q, h.aJA x p q *
        (K i l p * K j k q - K j l p * K i k q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ∑ q, |h.aJA x p q| * ((9 / 2 : ℝ) * a ^ 2) := by
        apply Finset.sum_le_sum
        intro p _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro q _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hpair p q) (abs_nonneg _)
      _ = (∑ p, ∑ q, |h.aJA x p q|) * ((9 / 2 : ℝ) * a ^ 2) := by
        simp only [Finset.sum_mul]
      _ ≤ C * ((9 / 2 : ℝ) * a ^ 2) :=
        mul_le_mul_of_nonneg_right yQ (by positivity)
      _ = _ := by ring
  have aflw := abs_le.mp (kJ i l j k)
  have aflx := abs_le.mp (kJ i k j l)
  have afly := abs_le.mp (kJ j l i k)
  have aflz := abs_le.mp (kJ j k i l)
  have glS := abs_le.mp afR
  rw [Dh.l76,
    Dg.l76]
  simp only [hzero, asL, zero_apply,
    ContinuousLinearMap.flip_zero, add_zero, sub_zero, smul_zero,
    mul_zero, Finset.sum_const_zero]
  change |_ + (∑ p, ∑ q, h.aJA x p q *
    (K i l p * K j k q - K j l p * K i k q)) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
open abq ah8
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem jXV {E : Type*} (u v w : E) :
    Function.update ![u, v] 0 w = ![w, v] := by
  ext i
  fin_cases i <;> simp
private theorem l8r {E : Type*} (u v w : E) :
    Function.update ![u, v] 1 w = ![u, w] := by
  ext i
  fin_cases i <;> simp
theorem pXv
    (D : aO g) {k : ℕ}
    {T : r6 n (Qa ℝ (Fin n)) k}
    (hT : vX T)
    (x a : Qa ℝ (Fin n)) (v : Fin k → Qa ℝ (Fin n)) :
    D.j7 T x (Fin.cons a v) =
      fderiv ℝ (fun y => T y v) x a -
        ∑ i, T x (Function.update v i
          (aaZ g.jd x a (v i))) := by
  have h := D.dNo hT
    (q := id) (V := fun i _ => v i) (p := x) differentiableAt_id
    (fun _ => differentiableAt_const _) a
  simp only [c76, aco, fderiv_id,
    ContinuousLinearMap.id_apply, fderiv_const_apply, zero_apply, zero_add, id_eq] at h
  linarith
theorem pXt
    (D : aO g) {k : ℕ}
    {T : r6 n (Qa ℝ (Fin n)) k}
    (hT : vX T)
    (x a : Qa ℝ (Fin n)) (v : Fin k → Qa ℝ (Fin n))
    (hzero : aaZ g.jd x = 0) :
    D.j7 T x (Fin.cons a v) =
      fderiv ℝ (fun y => T y v) x a := by
  obtain ⟨A, hA⟩ := hT.1 x
  rw [D.pXv hT]
  simp only [hzero, zero_apply, hA, A.map_update_zero, Finset.sum_const_zero, sub_zero]
theorem ye2
    (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x a u v : Qa ℝ (Fin n)) :
    D.j7 T x ![a, u, v] =
      fderiv ℝ (fun y => T y ![u, v]) x a -
        T x ![aaZ g.jd x a u, v] -
        T x ![u, aaZ g.jd x a v] := by
  have h := D.pXv hT x a ![u, v]
  simpa [Fin.sum_univ_succ, jXV, l8r,
    sub_add_eq_sub_sub] using h
private theorem ye3
    {k : ℕ} {T : r6 n (Qa ℝ (Fin n)) k}
    (hT : vX T)
    (x : Qa ℝ (Fin n)) (v : Fin k → Qa ℝ (Fin n)) :
    Qg ℝ ∞ (fun y => T y v) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply hT.ceh
  intro i
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa using (contMDiffAt_const (I := 𝓡 n) (I' := 𝓡 n) (c := v i) (x := x))
private theorem ye4
    (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x a v : Qa ℝ (Fin n))
    {V : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hV : Qs ℝ V x) (hzero : V x = 0) :
    fderiv ℝ (fun y => T y ![V y, v]) x a = T x ![fderiv ℝ V x a, v] := by
  obtain ⟨A, hA⟩ := hT.1 x
  obtain ⟨B, hB⟩ := (D.a3P hT).1 x
  have hA₀ (w : Qa ℝ (Fin n)) : T x ![0, w] = 0 := by
    rw [hA]
    exact A.map_coord_zero 0 rfl
  have hB₀ (w z : Qa ℝ (Fin n)) :
      D.j7 T x ![w, 0, z] = 0 := by
    rw [hB]
    exact B.map_coord_zero 1 rfl
  have h := D.dNo hT
    (q := id) (V := ![V, fun _ => v]) (p := x) differentiableAt_id
    (by intro i; fin_cases i <;> simp [hV]) a
  have heval (y : Qa ℝ (Fin n)) :
      (fun i => (![V, fun _ => v] : Fin 2 → _ → _) i y) = ![V y, v] := by
    ext i
    fin_cases i <;> rfl
  simp only [heval, id_eq, c76, aco, fderiv_id,
    ContinuousLinearMap.id_apply, Fin.sum_univ_succ] at h
  have hΓ : ajp g.jd x a 0 = 0 := by
    change aaZ g.jd x a 0 = 0
    exact map_zero _
  simpa [hzero, hΓ, hA₀, hB₀, jXV, l8r] using h
private theorem ye5
    (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x a u : Qa ℝ (Fin n))
    {V : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hV : Qs ℝ V x) (hzero : V x = 0) :
    fderiv ℝ (fun y => T y ![u, V y]) x a = T x ![u, fderiv ℝ V x a] := by
  obtain ⟨A, hA⟩ := hT.1 x
  obtain ⟨B, hB⟩ := (D.a3P hT).1 x
  have hA₀ (w : Qa ℝ (Fin n)) : T x ![w, 0] = 0 := by
    rw [hA]
    exact A.map_coord_zero 1 rfl
  have hB₀ (w z : Qa ℝ (Fin n)) :
      D.j7 T x ![w, z, 0] = 0 := by
    rw [hB]
    exact B.map_coord_zero 2 rfl
  have h := D.dNo hT
    (q := id) (V := ![fun _ => u, V]) (p := x) differentiableAt_id
    (by intro i; fin_cases i <;> simp [hV]) a
  have heval (y : Qa ℝ (Fin n)) :
      (fun i => (![fun _ => u, V] : Fin 2 → _ → _) i y) = ![u, V y] := by
    ext i
    fin_cases i <;> rfl
  simp only [heval, id_eq, c76, aco, fderiv_id,
    ContinuousLinearMap.id_apply, Fin.sum_univ_succ] at h
  have hΓ : ajp g.jd x a 0 = 0 := by
    change aaZ g.jd x a 0 = 0
    exact map_zero _
  simpa [hzero, hΓ, hA₀, hB₀, jXV, l8r] using h
private theorem pXw
    {k : ℕ} {T : r6 n (Qa ℝ (Fin n)) k}
    (hT : vX T) (x : Qa ℝ (Fin n))
    (V : Fin k → Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hV : ∀ i, Qg ℝ ∞ (V i) x) :
    Qg ℝ ∞ (fun y => T y (fun i => V i y)) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply hT.ceh
  intro i
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa using contMDiffAt_iff_contDiffAt.mpr (hV i)
theorem jXW
    (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x a b u v : Qa ℝ (Fin n))
    (hzero : aaZ g.jd x = 0) :
    D.j7 (D.j7 T) x ![a, b, u, v] =
      fderiv ℝ (fun y => fderiv ℝ (fun z => T z ![u, v]) y b) x a -
        T x ![fderiv ℝ (fun y => aaZ g.jd y b u) x a, v] -
        T x ![u, fderiv ℝ (fun y => aaZ g.jd y b v) x a] := by
  let Γ := aaZ g.jd
  have hΓ : Qg ℝ ∞ Γ x :=
    aOg (g.afL x)
      (g.akx x)
  have jXX (w : Qa ℝ (Fin n)) : Qg ℝ ∞ (fun y => Γ y b w) x :=
    (hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have bsF (w : Qa ℝ (Fin n)) : Γ x b w = 0 := by
    simp only [Γ, hzero, zero_apply]
  have hleft : Qg ℝ ∞ (fun y => T y ![Γ y b u, v]) x := by
    have h := pXw hT x ![fun y => Γ y b u, fun _ => v]
      (by intro i; fin_cases i; exact jXX u; exact contDiffAt_const)
    convert h using 1
    funext y
    congr 1
    ext i
    fin_cases i <;> rfl
  have hright : Qg ℝ ∞ (fun y => T y ![u, Γ y b v]) x := by
    have h := pXw hT x ![fun _ => u, fun y => Γ y b v]
      (by intro i; fin_cases i; exact contDiffAt_const; exact jXX v)
    convert h using 1
    funext y
    congr 1
    ext i
    fin_cases i <;> rfl
  have fO : Qg ℝ ∞
      (fun y => fderiv ℝ (fun z => T z ![u, v]) y b) x :=
    ((ye3 hT x ![u, v]).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const
  erw [D.pXt
    (D.a3P hT) x a ![b, u, v] hzero]
  have heq : (fun y => D.j7 T y ![b, u, v]) =
      (fun y => fderiv ℝ (fun z => T z ![u, v]) y b -
        T y ![Γ y b u, v] - T y ![u, Γ y b v]) :=
    funext fun y => D.ye2 hT y b u v
  erw [heq, fderiv_fun_sub
    ((fO.differentiableAt (by simp)).sub (hleft.differentiableAt (by simp)))
    (hright.differentiableAt (by simp)),
    fderiv_fun_sub (fO.differentiableAt (by simp)) (hleft.differentiableAt (by simp))]
  simp only [sub_apply]
  erw [D.ye4 hT x a v ((jXX u).differentiableAt (by simp)) (bsF u),
    D.ye5 hT x a u ((jXX v).differentiableAt (by simp)) (bsF v)]
theorem yeQ
    (D : aO g)
    {T : r6 n (EuclideanSpace ℝ (Fin n)) 2}
    (hT : vX T) (x u b v c : EuclideanSpace ℝ (Fin n))
    (hzero : aaZ g.jd x = 0) :
    let S := fun a b u v => fderiv ℝ (fun y => fderiv ℝ (fun z => T z ![u, v]) y b) x a
    let C := fun a b u v =>
      D.j7 (D.j7 T) x ![a, b, u, v]
    S u c b v - S u v b c - S b c u v + S b v u c =
      C u c b v - C u v b c - C b c u v + C b v u c +
        T x ![D.curvature x u b c, v] - T x ![D.curvature x u b v, c] := by
  dsimp only
  let Γ := aaZ g.jd
  have hΓ : ContDiffAt ℝ ∞ Γ x :=
    aOg (g.afL x)
      (g.akx x)
  have bdo (a p q : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun y => Γ y p q) x a = fderiv ℝ Γ x a p q := by
    have h := (((hΓ.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const p x)).clm_apply (hasFDerivAt_const q x)).fderiv
    simpa using congrArg (fun L => L a) h
  have kq (a p q : EuclideanSpace ℝ (Fin n)) :
      D.curvature x a p q =
        fderiv ℝ (fun y => Γ y p q) x a - fderiv ℝ (fun y => Γ y a q) x p := by
    rw [← fa4 D,
      dxM (hΓ.differentiableAt (by simp))]
    simp only [aWd, bdo, Γ, hzero, zero_apply, add_zero, sub_zero]
  have hswap (a p q : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun y => Γ y p q) x a = fderiv ℝ (fun y => Γ y q p) x a := by
    congr 2
    funext y
    exact cqW
      ((g.afL y).differentiableAt (by simp))
      (Filter.Eventually.of_forall (fun z p q => g.symm z p q)) p q
  obtain ⟨A, hA⟩ := hT.1 x
  have hsub (p q r : EuclideanSpace ℝ (Fin n)) :
      T x ![p - q, r] = T x ![p, r] - T x ![q, r] := by
    simpa only [hA, jXV] using A.map_update_sub ![p, r] 0 p q
  have h₁ := D.jXW hT x u c b v hzero
  have h₂ := D.jXW hT x u v b c hzero
  have h₃ := D.jXW hT x b c u v hzero
  have h₄ := D.jXW hT x b v u c hzero
  erw [kq, kq, hsub, hsub]
  erw [hswap u c b, hswap u c v] at h₁
  erw [hswap u v b] at h₂
  erw [hswap b c u, hswap b c v] at h₃
  erw [hswap b v u] at h₄
  linarith
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {J : mO} {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
theorem ma8 (s : J.domain) (x : U) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (e.forward s.val s.property) x.val) := by
  have hf := (e.aa6 s.val s.property x.val x.property).mdifferentiableWithinAt
    (by simp)
  have hg := (e.yF s.val s.property (e.forward s.val s.property x.val)
    (mem_image_of_mem _ x.property)).mdifferentiableWithinAt (by simp)
  have hunique := U.isOpen.uniqueMDiffWithinAt (I := 𝓡 3) x.property
  have hcomp := mfderivWithin_comp x.val hg hf
    (fun y hy => mem_image_of_mem (e.forward s.val s.property) hy) hunique
  have hid : mfderivWithin (𝓡 3) (𝓡 3)
      (e.inverse s.val s.property ∘ e.forward s.val s.property) U x.val =
      ContinuousLinearMap.id ℝ (Qb (𝓡 3) x.val) :=
    (mfderivWithin_congr_of_mem (e.tA s.val s.property) x.property).trans
      (mfderivWithin_id hunique)
  rw [hid, mfderivWithin_eq_mfderiv hunique
    (hf.mdifferentiableAt (U.isOpen.mem_nhds x.property))] at hcomp
  intro v w hvw
  have hv := congrArg (fun l : Qb (𝓡 3) x.val →L[ℝ]
    Qb (𝓡 3) x.val => l v) hcomp
  have hw := congrArg (fun l : Qb (𝓡 3) x.val →L[ℝ]
    Qb (𝓡 3) x.val => l w) hcomp
  exact hv.trans ((congrArg (mfderivWithin (𝓡 3) (𝓡 3) (e.inverse s.val s.property)
    (e.forward s.val s.property '' U) (e.forward s.val s.property x.val)) hvw).trans hw.symm)
def f0b (s : J.domain) : U → (F.slice (a + s.val / q)).carrier :=
  fun x => e.forward s.val s.property x.val
theorem jYy (s : J.domain) : Qh (𝓡 3) (𝓡 3) ∞ (f0b e s) :=
  (e.aa6 s.val s.property).comp_contMDiff contMDiff_subtype_val
    (fun x => x.property)
theorem pYP (s : J.domain) (x : U) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (f0b e s) x) := by
  have hf := (e.aa6 s.val s.property x.val x.property).contMDiffAt
    (U.isOpen.mem_nhds x.property)
  change Injective (mfderiv (𝓡 3) (𝓡 3)
    (e.forward s.val s.property ∘ (Subtype.val : U → C.carrier)) x)
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
    (contMDiff_subtype_val (n := ∞) x |>.mdifferentiableAt (by simp))]
  exact (ma8 e s x).comp
    (gxt U x)
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
variable (F : uO.{u})
structure boH where
  realization : bDt (bT8 F)
  ag2 : ∀ t,
    fo5 realization.e9 t (realization.slices t)
      (edy F t)
  wC : arj realization.e9 realization.slices
  equation : a0G wC
theorem ytz (R : bDt (bT8 F)) :
    ∀ p : R.e9.Point, ∃ b,
      ∃ q : (R.oZ.interval (bdP F b)).Point × (F.box b).carrier.carrier,
        (cKo F R b).tol9 q = p := by
  rintro ⟨t, x⟩
  obtain ⟨b, ht, y, hy⟩ := F.bIK t x
  exact ⟨b, (⟨t, ht⟩, y), congrArg (fun z => (⟨t, z⟩ : F.point)) hy⟩
theorem ytA
    (R : bDt (bT8 F))
    (D : arj R.e9 R.slices)
    (h : aaM.{u} 3) :
    a0G D := by
  have G := h.gauges F.point Sigma.fst (dBz F) R.e9 R.slices
    R.oZ R.jN D
  exact G.lkB F.alS (fun b => (F.box b).carrier.carrier)
    (bdP F) (cKo F R) (p1p F R)
    (fun b => (F.box b).flow.connection) (ytz F R)
    (fun b => (F.box b).flow.equation)
theorem eO2
    (loQ : dQ5.{u} 3)
    (j5 : aaM.{u} 3) : Nonempty (boH F) := by
  classical
  obtain ⟨R⟩ := l2T F loQ
  obtain ⟨D⟩ := (j5.a1E F.point Sigma.fst (dBz F)
    R.e9 R.slices R.oZ R.jN).1
  exact ⟨⟨R, fun t => Classical.choice (l2U F R t), D,
    ytA F R D j5⟩⟩
noncomputable def boH.toacL (G : boH F) :
    wN 3 F.point Sigma.fst (dBz F) where
  e9 := G.realization.e9
  slices := G.realization.slices
  oZ := G.realization.oZ
  jN := G.realization.jN
  wC := G.wC
  d7S := G.equation
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable {F : uO.{u}}
  (R : bDt (bT8 F))
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
theorem p1L
    (t : (R.oZ.interval (ap5 a q e.iO J)).Point)
    (x : U) :
    ∃ L : mO,
      ∃ hK : L.domain ⊆ (ap5 a q e.iO J).domain,
        t.val ∈ L.domain ∧
        IsOpen {v : (ap5 a q e.iO J).domain | v.val ∈ L.domain} ∧
        ∃ b : F.alS, ∃ hb : L.domain ⊆ (bdP F b).domain,
          ∃ y : (F.box b).carrier.carrier,
            ∀ v : (R.oZ.interval L).Point,
              ato R e
                  (aGP (R.oZ.interval L)
                    (R.oZ.interval (ap5 a q e.iO J)) hK v,
                    x) =
                blp F R b
                  (aGP (R.oZ.interval L)
                    (R.oZ.interval (bdP F b)) hb v, y) := by
  let K := ap5 a q e.iO J
  let c := bCH a q e.iO J
  obtain ⟨b, y, δ, hδ, hv⟩ :=
    e.aAZ (c t).val (c t).property x.val x.property
  let V : Set K.domain := {v | |(c v).val - (c t).val| < δ}
  have hV : V ∈ 𝓝 t := by
    have hc : Continuous (fun v : K.domain => |(c v).val - (c t).val|) := by fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hδ)
  obtain ⟨L, hK, htL, ho, hLV⟩ := p1E K t hV
  have agg : L.domain ⊆ (bdP F b).domain := by
    intro v hvL
    let w : K.domain := ⟨v, hK hvL⟩
    obtain ⟨hb, _⟩ := hv (c w).val (c w).property (hLV ⟨v, hvL⟩)
    change am6 q a (afw q a v) ∈ (F.box b).interval at hb
    change v ∈ (F.box b).interval
    simpa only [caW q e.iO] using hb
  refine ⟨L, hK, htL, ho, b, agg, y, ?_⟩
  intro v
  let w : K.domain := ⟨v.val, hK v.property⟩
  obtain ⟨hb, heq⟩ := hv (c w).val (c w).property (hLV v)
  have hp : e.aaF (c w).val (c w).property x.val =
      (⟨a + (c w).val / q, (F.box b).forward (a + (c w).val / q) hb y⟩ : F.point) :=
    congrArg (fun z => (⟨a + (c w).val / q, z⟩ : F.point)) heq
  have ht : a + (c w).val / q = v.val :=
    caW q e.iO a v.val
  change e.aaF (c w).val (c w).property x.val =
    (⟨v.val, (F.box b).forward v.val (agg v.property) y⟩ : F.point)
  exact hp.trans (congrArg
    (fun z : (bdP F b).domain =>
      (⟨z.val, (F.box b).forward z.val z.property y⟩ : F.point))
    (show (⟨a + (c w).val / q, hb⟩ : (bdP F b).domain) =
      ⟨v.val, agg v.property⟩ from Subtype.ext ht))
theorem mbb (x : U) :
    Qh (𝓡∂ 1) (gI 3) ∞
      (fun t => ato R e (t, x)) := by
  intro t
  obtain ⟨L, hK, htL, ho, b, hb, y, heq⟩ := p1L R e t x
  let tL : (R.oZ.interval L).Point := ⟨t.val, htL⟩
  have hf : Qh (𝓡∂ 1) (gI 3) ∞
      (fun v : (R.oZ.interval L).Point => ato R e
        (aGP (R.oZ.interval L)
          (R.oZ.interval (ap5 a q e.iO J)) hK v, x)) := by
    have hfun := funext heq
    rw [hfun]
    exact ((cKo F R b).bAu y).comp
      (R.oZ.aBh L (bdP F b) hb)
  exact ytH R _ L hK ho tL
    (fun s => ato R e (s, x)) (hf tL)
theorem p1K
    (t : (R.oZ.interval (ap5 a q e.iO J)).Point)
    (x : U) :
    mfderiv (𝓡∂ 1) (gI 3) (fun s => ato R e (s, x)) t
      ((R.oZ.interval (ap5 a q e.iO J)).apD t) =
      R.e9.ajt (ato R e (t, x)) := by
  obtain ⟨L, hK, htL, ho, b, hb, y, heq⟩ := p1L R e t x
  let tL : (R.oZ.interval L).Point := ⟨t.val, htL⟩
  let j := aGP (R.oZ.interval L)
    (R.oZ.interval (ap5 a q e.iO J)) hK
  let k := aGP (R.oZ.interval L)
    (R.oZ.interval (bdP F b)) hb
  let f := fun s => ato R e (s, x)
  let g := fun s => blp F R b (s, y)
  have hj : Qr (𝓡∂ 1) (𝓡∂ 1) j tL :=
    (R.oZ.aBh L _ hK tL).mdifferentiableAt (by simp)
  have hk : Qr (𝓡∂ 1) (𝓡∂ 1) k tL :=
    (R.oZ.aBh L _ hb tL).mdifferentiableAt (by simp)
  have hf := (mbb R e x (j tL)).mdifferentiableAt (by simp)
  have hg := ((cKo F R b).bAu y (k tL)).mdifferentiableAt
    (by simp)
  have hleft := mfderiv_comp_apply tL hf hj ((R.oZ.interval L).apD tL)
  have hright := mfderiv_comp_apply tL hg hk ((R.oZ.interval L).apD tL)
  have hfun : f ∘ j = g ∘ k := funext heq
  change mfderiv (𝓡∂ 1) (gI 3) (f ∘ j) tL _ = _ at hleft
  rw [R.oZ.jZe] at hleft hright
  have hdiff := congrArg
    (fun l : (R.oZ.interval L).Point → R.e9.Point =>
      (mfderiv (𝓡∂ 1) (gI 3) l tL
        ((R.oZ.interval L).apD tL) :
          Qa ℝ (Fin 1) × Qa ℝ (Fin 3))) hfun
  have hpoint : g (k tL) = f t := (heq tL).symm
  exact hleft.symm.trans (hdiff.trans (hright.trans
    (((cKo F R b).bqJ (k tL) y).trans
      (congrArg (fun p => (R.e9.ajt p :
        Qa ℝ (Fin 1) × Qa ℝ (Fin 3))) hpoint))))
noncomputable def ytw
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval) (x : U) :
    bwn R.e9
      (R.oZ.interval (ap5 a q e.iO J)) where
  adn := hI
  curve t := ato R e (t, x)
  smooth := mbb R e x
  asE t := ecJ R e (t, x)
  a5B t := p1K R e t x
end PoincareMT.aDq.l9
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
theorem yjT {g0 : k5}
    (P : bTO.{u} g0) {theta : ℝ}
    (aWv : 0 ≤ theta) (a4a : theta < 1) :
    ∃ mu : ℝ, 0 < mu ∧ ∀ s ∈ Icc 0 theta, ∀ x : cZ,
      ∀ v : cZ,
        (3 * mu) * (P.agW.flow.metric 0).inner x v v ≤
          (P.agW.flow.metric s).inner x v v := by
  have lX : theta < P.agW.flow.base.lifetime := by
    rwa [P.agW.aNY]
  obtain ⟨K, hK, kq⟩ :=
    P.agW.flow.base.bf1 theta aWv lX
  let mu := Real.exp (-6 * K * theta) / 3
  have hmu : 0 < mu := div_pos (Real.exp_pos _) (by norm_num)
  refine ⟨mu, hmu, ?_⟩
  intro s hs x v
  have bvo : (0 : ℝ) ∈ Ico 0 P.agW.flow.base.lifetime :=
    ⟨le_rfl, P.agW.flow.base.ayl⟩
  have avE : s ∈ Ico 0 P.agW.flow.base.lifetime :=
    ⟨hs.1, hs.2.trans_lt lX⟩
  have acM := (P.agW.flow.base.flow.oI5
    bvo avE hs.1 hK
      (fun t ht y => (le_abs_self _).trans (kq t ⟨ht.1, ht.2.trans hs.2⟩ y)) x v).1
  have hnonneg : 0 ≤ (P.agW.flow.metric 0).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((P.agW.flow.metric 0).pos x v hv).le
  have hexp : Real.exp (-6 * K * theta) ≤ Real.exp (-6 * K * s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hs.2)]
  calc
    _ = Real.exp (-6 * K * theta) *
        (P.agW.flow.metric 0).inner x v v := by dsimp only [mu]; ring
    _ ≤ Real.exp (-6 * K * s) * (P.agW.flow.metric 0).inner x v v :=
      mul_le_mul_of_nonneg_right hexp hnonneg
    _ ≤ _ := by
      simpa only [anL.metric, Nat.cast_ofNat, sub_zero, neg_mul,
        show (2 : ℝ) * 3 = 6 by norm_num]
        using acM
theorem yjd {g0 : k5}
    (P : bTO.{u} g0) {theta : ℝ}
    (aWv : 0 ≤ theta) (a4a : theta < 1) :
    ∃ mu : ℝ, 0 < mu ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S P.agW.flow →
      ∀ (t A eta : ℝ) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (chart : cZ → (F.slice t).carrier),
      atT F S A eta e chart →
      0 < eta → eta ≤ 1 / 2 → ∀ hzero : (0 : ℝ) ∈ J,
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A, ∀ v : cZ,
        mu * a6Z e chart 0 hzero x v v ≤
          a6Z e chart s hs x v v := by
  obtain ⟨mu, hmu, oq⟩ := yjT P aWv a4a
  refine ⟨mu, hmu, ?_⟩
  intro F z5 S hS t A eta J U e chart comparison jh a5R hzero s hs hst x hx v
  have gCQ : (3 * mu) * (S.metric 0).inner x v v ≤ (S.metric s).inner x v v := by
    have hs0 := (comparison.choose_spec.2.2.1 s hs).1
    cases z5
    cases hS
    exact oq s ⟨hs0, hst⟩ x v
  have hnonneg : 0 ≤ (S.metric 0).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((S.metric 0).pos x v hv).le
  have aeP := (fXB e chart comparison jh 0 hzero hx v).2
  have aw7 := (fXB e chart comparison jh s hs hx v).1
  have xg : mu * ((1 + eta) * (S.metric 0).inner x v v) ≤
      (1 - eta) * ((3 * mu) * (S.metric 0).inner x v v) := by
    have hh := mul_nonneg (mul_nonneg hmu.le (sub_nonneg.mpr a5R)) hnonneg
    nlinarith
  calc
    _ ≤ mu * ((1 + eta) * (S.metric 0).inner x v v) :=
      mul_le_mul_of_nonneg_left aeP hmu.le
    _ ≤ (1 - eta) * ((3 * mu) * (S.metric 0).inner x v v) := xg
    _ ≤ (1 - eta) * (S.metric s).inner x v v :=
      mul_le_mul_of_nonneg_left gCQ (by linarith)
    _ ≤ _ := aw7
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem yjJ
    {F : kW.{u}} {G : uO.{u}}
    (R : GeneralizedFlowCarrierConclusion (bT8 G))
    (H : aG8 G F)
    {origin scale : ℝ} {I : Set ℝ} {J : mO}
    {U : TopologicalSpace.Opens (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    (d : abI G (F.slice origin) origin scale J.domain U)
    (hJI : J.domain ⊆ I)
    (htime : ∀ s ∈ J.domain, origin + s / scale ∈ G.interval)
    (yI : ∀ s hs x, x ∈ U →
      H.forward (origin + s / scale) (htime s hs) (d.forward s hs x) =
        e.forward s (hJI hs) x) :
    range (ato R d) ⊆ {z : R.e9.Point |
      ∃ (s : ℝ) (hs : s ∈ I) (x : (F.slice origin).carrier), x ∈ U ∧
        (⟨origin + s / scale, e.forward s hs x⟩ : Σ t, (F.slice t).carrier) =
          pYO H z} := by
  rintro z ⟨w, rfl⟩
  let s := bCH origin scale d.iO J w.1
  refine ⟨s.val, hJI s.property, w.2.val, w.2.property, ?_⟩
  change (⟨origin + s.val / scale, e.forward s.val (hJI s.property) w.2.val⟩ :
      Σ t, (F.slice t).carrier) =
    ⟨origin + s.val / scale,
      H.forward (origin + s.val / scale) _ (d.forward s.val s.property w.2.val)⟩
  exact congrArg (fun x => (⟨origin + s.val / scale, x⟩ : Σ t, (F.slice t).carrier))
    (yI s.val s.property w.2.val w.2.property).symm
theorem pMh
    {F : kW.{u}} {G : uO.{u}}
    (R : GeneralizedFlowCarrierConclusion (bT8 G))
    (H : aG8 G F)
    {origin scale top : ℝ} {I : Set ℝ} {J : mO}
    {U : TopologicalSpace.Opens (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    (d : abI G (F.slice origin) origin scale J.domain U)
    (hJI : J.domain ⊆ I)
    (htime : ∀ s ∈ J.domain, origin + s / scale ∈ G.interval)
    (yI : ∀ s hs x, x ∈ U →
      H.forward (origin + s / scale) (htime s hs) (d.forward s hs x) =
        e.forward s (hJI hs) x)
    (ecC : dcM F e top)
    (aeP : ∀ s ∈ I, origin + s / scale < top)
    (z : R.e9.Point) (hz : R.e9.rW z = top) :
    z ∉ closure (range (ato R d)) := by
  intro hclosure
  apply yjz R H e ecC aeP z hz
  exact closure_mono (yjJ R H e d hJI
    htime yI) hclosure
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
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem pMc
    {F : kW.{u}} (O : adG F)
    {t : ℝ} {hT : t ∈ F.lG} [Nonempty (F.slice t).carrier]
    (i : Fin (F.event t hT).w6) {A eta theta : ℝ}
    (hh : 0 < F.parameters.h t) (htH : t < O.H) (lX : 0 < theta)
    (control : bJn F O t hT i A eta theta) :
    ∃ top : ℝ, t < top ∧ top ≤ t + theta * (F.parameters.h t) ^ 2 ∧
      ∃ e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
          (Ico 0 ((top - t) / (F.parameters.h t) ^ 2))
          ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)),
        ∃ initial : asT F t hT i A,
          atT F O.anT A eta e initial.chart ∧
          (∀ h x, x ∈ (F.metric t).ball ((F.event t hT).caps i).tip
            (A * F.parameters.h t) → HEq (e.forward 0 h x) x) ∧
          (top = O.H ∨ top = t + theta * (F.parameters.h t) ^ 2 ∨
            dcM F e top) := by
  rcases control with ⟨e, initial, comparison, based⟩ |
    ⟨top, cCu, _hTtop, htop, e, initial, comparison, based, disappears⟩
  · refine ⟨fk8 t O.H (F.parameters.h t) theta, ?_, min_le_right _ _,
      e, initial, comparison, based, ?_⟩
    · exact lt_min htH (by nlinarith [mul_pos lX (sq_pos_of_pos hh)])
    · by_cases hle : O.H ≤ t + theta * (F.parameters.h t) ^ 2
      · exact Or.inl (min_eq_left hle)
      · exact Or.inr (Or.inl (min_eq_right (le_of_not_ge hle)))
  · exact ⟨top, cCu, htop.le.trans (min_le_right _ _), e, initial,
      comparison, based, Or.inr (Or.inr disappears)⟩
noncomputable def ixk (origin top h : ℝ) (htop : origin < top)
    (hh : 0 < h) : mO where
  domain := Ioo 0 ((top - origin) / h ^ 2)
  ordConnected := ordConnected_Ioo
  nontrivial := by
    have hb : 0 < (top - origin) / h ^ 2 :=
      div_pos (sub_pos.mpr htop) (sq_pos_of_pos hh)
    refine ⟨((top - origin) / h ^ 2) / 3, ⟨by linarith, by linarith⟩,
      2 * ((top - origin) / h ^ 2) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    linarith
theorem l0D (origin top h : ℝ) (htop : origin < top)
    (hh : 0 < h) (hq : 0 < h⁻¹ ^ 2) :
    (ap5 origin (h⁻¹ ^ 2) hq
      (ixk origin top h htop hh)).domain = Ioo origin top := by
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    change origin + s / (h⁻¹ ^ 2) ∈ Ioo origin top
    rw [inv_pow, div_inv_eq_mul]
    refine ⟨by nlinarith [mul_pos hs.1 hsq], ?_⟩
    have := (lt_div_iff₀ hsq).mp hs.2
    linarith
  · intro ht
    refine ⟨(t - origin) / h ^ 2, ⟨div_pos (sub_pos.mpr ht.1) hsq,
      div_lt_div_of_pos_right (sub_lt_sub_right ht.2 origin) hsq⟩, ?_⟩
    change origin + ((t - origin) / h ^ 2) / (h⁻¹ ^ 2) = t
    rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ hsq.ne']
    ring
theorem pMd
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {origin top T h : ℝ}
    {U : Set (F.slice origin).carrier} (hU : IsOpen U)
    (hh : 0 < h) (htop : origin < top) (hT : origin < T)
    (ko : Ioo origin (min T top) ⊆ H.generalized.interval)
    (e : rJ F (F.slice origin) origin (h⁻¹ ^ 2)
      (Ico 0 ((top - origin) / h ^ 2)) U) :
    let J := ixk origin (min T top) h (lt_min hT htop) hh
    ∃ (hJI : J.domain ⊆ Ico 0 ((top - origin) / h ^ 2))
      (htime : ∀ s ∈ J.domain, origin + s / (h⁻¹ ^ 2) ∈ H.generalized.interval),
      ∃ d : abI H.generalized (F.slice origin) origin
          (h⁻¹ ^ 2) J.domain U,
        (∀ s hs x, x ∈ U →
          H.history.forward (origin + s / (h⁻¹ ^ 2)) (htime s hs)
            (d.forward s hs x) = e.forward s (hJI hs) x) ∧
        (∀ s hs x, x ∈ U → ∀ v w : TangentSpace (𝓡 3) x,
          d.abL s hs x v w = e.abL s (hJI hs) x v w) := by
  dsimp only
  let J := ixk origin (min T top) h (lt_min hT htop) hh
  have hJI : J.domain ⊆ Ico 0 ((top - origin) / h ^ 2) := by
    intro s hs
    exact ⟨hs.1.le, hs.2.trans_le (div_le_div_of_nonneg_right
      (sub_le_sub_right (min_le_right T top) origin) (sq_nonneg h))⟩
  have htime : ∀ s ∈ J.domain,
      origin + s / (h⁻¹ ^ 2) ∈ H.generalized.interval := by
    intro s hs
    apply ko
    rw [← l0D origin (min T top) h (lt_min hT htop) hh e.iO]
    exact ⟨s, hs, rfl⟩
  let restricted := e.restrict hJI J.ordConnected (Subset.rfl : U ⊆ U)
  obtain ⟨d, forward, metric⟩ := H.yje hU htime restricted
    (fun s hs => ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩,
      by linarith [hs.1]⟩)
  exact ⟨hJI, htime, d, forward, metric⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.M04
export PoincareMT.aaH (aPt)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (dA9)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (liE)
end PoincareMT.M04
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [T2Space M]
theorem ymn (g : RiemannianMetric n M) (x : M)
    {rho : ℝ} (jD : 0 < rho) {z : M} (hz : z ∈ closure (g.ball x rho)) :
    ∃ gamma : ℝ → M, gamma 0 = x ∧ gamma 1 = z ∧
      Qh 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma ∧
      MapsTo gamma (Icc (0 : ℝ) 1) (g.ball x (2 * rho)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, M04.aPt g gamma s ≤ 2 * rho := by
  have hball := M04.dA9 g x
    (by positivity : 0 < 2 * rho)
  rw [show 2 * rho / 2 = rho by ring] at hball
  have aYy : g.edist x z < ENNReal.ofReal (2 * rho) := hball hz
  have hfinite : g.edist x z ≠ ⊤ := ne_top_of_lt aYy
  obtain ⟨gamma, j6, hsource, oM, _, _⟩ :=
    M04.liE g hfinite (ENNReal.toReal_lt_of_lt_ofReal aYy)
  exact ⟨gamma 0, (j6 0).1, (j6 0).2.1, (j6 0).2.2, hsource 0, oM 0⟩
end PoincareMT.Proofs.wI
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
local notation "M04.isSmoothCovariantTensor_ricciEvaluation" => PoincareMT.aaH.isSmoothCovariantTensor_ricciEvaluation
namespace PoincareMT.M45
variable {n : ℕ} {M N : Type*}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem jYO (D : aO g) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hs := ((M04.isSmoothCovariantTensor_ricciEvaluation D).ak7
    (g := g)).2 univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  change ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞
    (fun x => ∑ i, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i))
  simpa [contMDiffOn_univ, RiemannianMetric.ak7,
    aO.aF, aO.v9] using hs
noncomputable def mal (D : aO g) (x : M) :
    Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ] ℝ :=
  ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
theorem ypb (D : aO g) (x : M)
    (v w : Qb (𝓡 n) x) : mal D x v w = D.e4 x v w := by
  simp only [mal, LinearMap.sum_apply,
    aO.bEt, aO.e4]
theorem ypc (D : aO g) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x)),
      D.z6 x = ∑ i, ∑ j, D.e4 x (b i) (b j) ^ 2 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  intro ι _ b
  simpa only [ypb, aO.z6] using
    M13.dkP (mal D x) (g.orthonormalBasis x) b
theorem ypd
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) : D.z6 x = D'.z6 (f x) := by
  let e : Qb (𝓡 n) x ≃ₗ[ℝ] Qb (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ h x (fun a b => (d7 x hx a b).symm))
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner (fun a b => (d7 x hx a b).symm)
  rw [ypc D' (f x) ((g.orthonormalBasis x).map e')]
  change (∑ i, ∑ j, D.e4 x (g.orthonormalBasis x i)
    (g.orthonormalBasis x j) ^ 2) = ∑ i, ∑ j, D'.e4 (f x)
      (e (g.orthonormalBasis x i)) (e (g.orthonormalBasis x j)) ^ 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [D.bgB D' hU hf d7 hx]
  rfl
theorem pEI
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) D.aF x v =
      mvfderiv (𝓡 n) D'.aF (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  have heq : D.aF =ᶠ[𝓝 x] D'.aF ∘ f :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      D.av9 D' hU hf d7 hy
  rw [show mvfderiv (𝓡 n) D.aF x =
    mvfderiv (𝓡 n) (D'.aF ∘ f) x from heq.mfderiv_eq]
  rw [mvfderiv_comp x ((jYO D' (f x)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
  rfl
theorem yoY
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x) := by
  have heq : D.aF =ᶠ[𝓝 x] D'.aF ∘ f :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      D.av9 D' hU hf d7 hy
  rw [D.aUf heq,
    D.b89 D' (hf.contMDiffAt (hU.mem_nhds hx))
      (eventually_of_mem (hU.mem_nhds hx) hinv)
      (eventually_of_mem (hU.mem_nhds hx) d7) (jYO D' (f x)),
    ypd D D' hU hf d7 hx]
theorem pEC {X : Type*} [Qc X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (D : aO g) (x : X) {B : ℝ}
    (hB : ∀ v : Qb (𝓡 3) x, g.inner x v v = 1 →
      |mvfderiv (𝓡 3) D.aF x v| ≤ B) :
    aje g D x ≤ B := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let i : Fin (Module.finrank ℝ (Qb (𝓡 3) x)) := ⟨0, by
    unfold TangentSpace
    simp⟩
  have hunit : g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 :=
    (g.orthonormalBasis x).inner_eq_one i
  apply csSup_le
  · exact ⟨_, ⟨⟨g.orthonormalBasis x i, hunit⟩, rfl⟩⟩
  · rintro _ ⟨v, rfl⟩
    exact hB v.1 v.2
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.adY
theorem xgw {C q epsilon s : ℝ}
    (hC : 0 < C) (hq : 8 ≤ q) (hepsilon : 0 < epsilon)
    (hs : 0 < s) (hs2 : s ≤ 2) :
    let f := aPf C q epsilon s
    let p := deriv (aPf C q epsilon) s
    let t := deriv (deriv (aPf C q epsilon)) s
    0 < f ∧ 0 ≤ p ∧ 0 < t ∧ q * p ≤ 8 * t ∧
      p ^ 2 ≤ 2 * C * epsilon * t ∧ q ^ 2 * f ≤ 32 * t ∧
      q ^ 2 * t ≤ 24 * C * epsilon ∧
      (1 ≤ s → C * q ^ 2 * Real.exp (-q) * epsilon ≤ 32 * t) := by
  let f := aPf C q epsilon s
  let p := deriv (aPf C q epsilon) s
  let t := deriv (deriv (aPf C q epsilon)) s
  have hq0 : 0 < q := by linarith only [hq]
  have hf : 0 < f := pBY hC hq0 hepsilon hs
  have hpf : p = q / s ^ 2 * f := gGR hq0 s
  have htf : t = (q ^ 2 / s ^ 4 - 2 * q / s ^ 3) * f :=
    jR8 hq0 s
  have hs4 : 0 < s ^ 4 := pow_pos hs _
  have aek : s ^ 2 ≤ 4 := by
    nlinarith only [mul_self_le_mul_self hs.le hs2]
  have g9z : s ^ 4 ≤ 16 := by
    nlinarith only [mul_self_le_mul_self (sq_nonneg s) aek]
  have hp : 0 ≤ p := by rw [hpf]; positivity
  have xgx : t * s ^ 4 = (q ^ 2 - 2 * q * s) * f := by
    rw [htf]
    field_simp [hs.ne']
  have fdh : q ^ 2 * f ≤ 2 * t * s ^ 4 := by
    have hco : 0 ≤ q * (q - 4 * s) :=
      mul_nonneg hq0.le (by linarith only [hq, hs2])
    nlinarith only [xgx, mul_nonneg hco hf.le]
  have ht : 0 < t := by
    have hpos : 0 < 2 * t * s ^ 4 :=
      (mul_pos (sq_pos_of_pos hq0) hf).trans_le fdh
    have hpos' := (mul_pos_iff_of_pos_right hs4).mp hpos
    linarith only [hpos']
  have hp4 : q * p * s ^ 4 = q ^ 2 * f * s ^ 2 := by
    rw [hpf]
    field_simp [hs.ne']
  have hqp : q * p ≤ 8 * t := by
    apply (mul_le_mul_iff_of_pos_right hs4).mp
    rw [hp4]
    have h := mul_le_mul_of_nonneg_left aek (mul_nonneg (sq_nonneg q) hf.le)
    nlinarith only [h, fdh]
  have hfexp : f = C * epsilon * Real.exp (-q / s) := xgy hq0 hs
  have jR9 : f ≤ C * epsilon := by
    rw [hfexp]
    apply mul_le_of_le_one_right (mul_pos hC hepsilon).le
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq0.le) hs.le
  have xgz : p ^ 2 * s ^ 4 = q ^ 2 * f ^ 2 := by
    rw [hpf]
    field_simp [hs.ne']
  have eM5 : p ^ 2 ≤ 2 * C * epsilon * t := by
    apply (mul_le_mul_iff_of_pos_right hs4).mp
    rw [xgz]
    have hf2 := mul_le_mul_of_nonneg_right jR9 hf.le
    have h1 := mul_le_mul_of_nonneg_left hf2 (sq_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left fdh (mul_pos hC hepsilon).le
    nlinarith only [h1, h2]
  have hqf : q ^ 2 * f ≤ 32 * t := by
    have h := mul_le_mul_of_nonneg_left g9z (by positivity : 0 ≤ 2 * t)
    exact fdh.trans (by nlinarith only [h])
  have htu : t ≤ (q ^ 2 / s ^ 4) * f := by
    rw [htf]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hf.le
  have hqt : q ^ 2 * t ≤ 24 * C * epsilon := by
    calc
      _ ≤ q ^ 2 * ((q ^ 2 / s ^ 4) * f) :=
        mul_le_mul_of_nonneg_left htu (sq_nonneg q)
      _ = (C * epsilon * q ^ 2) * ((q ^ 2 / s ^ 4) * Real.exp (-q / s)) := by
        rw [hfexp]
        ring
      _ ≤ (C * epsilon * q ^ 2) * (24 / q ^ 2) :=
        mul_le_mul_of_nonneg_left (pBZ hq0 hs) (by positivity)
      _ = _ := by field_simp [hq0.ne']
  refine ⟨hf, hp, ht, hqp, eM5, hqf, hqt, ?_⟩
  intro hs1
  have harg : -q ≤ -q / s := (le_div_iff₀ hs).mpr (by nlinarith only [hs1, hq0])
  have nW : C * epsilon * Real.exp (-q) ≤ f := by
    rw [hfexp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (mul_pos hC hepsilon).le
  have h := (mul_le_mul_of_nonneg_left nW (sq_nonneg q)).trans hqf
  nlinarith only [h]
theorem xgA {K q C : ℝ}
    (hK : 1 ≤ K) (hq : 8 ≤ q) (hC : 0 < C)
    (bsp : 128 * K * Real.exp q / q ^ 2 < C) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ s : ℝ, 0 < s → s ≤ 2 →
      let f := aPf C q epsilon s
      let p := deriv (aPf C q epsilon) s
      let t := deriv (deriv (aPf C q epsilon)) s
      0 ≤ f ∧ 0 ≤ p ∧ 0 ≤ t ∧
        2 * (K * epsilon) * p + 2 * p ^ 2 ≤ t / 4 ∧
        2 * (K * epsilon) * p + 2 * p ^ 2 < 1 / 8 ∧
        2 * (K * epsilon) * f ≤ t / 4 ∧
        (1 ≤ s → K * epsilon < t / 4) := by
  have hK0 : 0 < K := by linarith only [hK]
  have hq0 : 0 < q := by linarith only [hq]
  let delta := min (q / (128 * K)) (min (1 / (32 * C)) (q ^ 2 / (256 * K)))
  have hd : 0 < delta := by dsimp [delta]; positivity
  refine ⟨delta, hd, ?_⟩
  intro epsilon hepsilon he s hs hs2
  obtain ⟨hf, hp, ht, hqp, eM5, hqf, hqt, aNA⟩ :=
    xgw hC hq hepsilon hs hs2
  let f := aPf C q epsilon s
  let p := deriv (aPf C q epsilon) s
  let t := deriv (deriv (aPf C q epsilon)) s
  change 0 ≤ f ∧ 0 ≤ p ∧ 0 ≤ t ∧
    2 * (K * epsilon) * p + 2 * p ^ 2 ≤ t / 4 ∧
    2 * (K * epsilon) * p + 2 * p ^ 2 < 1 / 8 ∧
    2 * (K * epsilon) * f ≤ t / 4 ∧ (1 ≤ s → K * epsilon < t / 4)
  have hKe : K * epsilon ≤ q / 128 := by
    have heq : epsilon ≤ q / (128 * K) :=
      he.trans (min_le_left _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 128 * K)).mp
      heq
    nlinarith only [h]
  have hCe : C * epsilon ≤ 1 / 32 := by
    have heC : epsilon ≤ 1 / (32 * C) :=
      he.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := (le_div_iff₀ (by positivity : 0 < 32 * C)).mp
      heC
    nlinarith only [h]
  have xgB : K * epsilon ≤ q ^ 2 / 256 := by
    have heq2 : epsilon ≤ q ^ 2 / (256 * K) :=
      he.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h := (le_div_iff₀ (by positivity : 0 < 256 * K)).mp
      heq2
    nlinarith only [h]
  have fO : 2 * (K * epsilon) * p ≤ t / 8 := by
    have h := mul_le_mul_of_nonneg_right hKe hp
    nlinarith only [h, hqp]
  have kJ : 2 * p ^ 2 ≤ t / 8 := by
    have h := mul_le_mul_of_nonneg_right hCe ht.le
    nlinarith only [h, eM5]
  have zL : 2 * (K * epsilon) * p + 2 * p ^ 2 ≤ t / 4 := by
    linarith only [fO, kJ]
  have hq2 : 64 ≤ q ^ 2 := by
    nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 8) hq]
  have cQ : 2 * (K * epsilon) * p + 2 * p ^ 2 < 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right hq2 ht.le
    nlinarith only [zL, h, hqt, hCe]
  have dyH : 2 * (K * epsilon) * f ≤ t / 4 := by
    have h := mul_le_mul_of_nonneg_right xgB hf.le
    nlinarith only [h, hqf]
  refine ⟨hf.le, hp, ht.le, zL, cQ, dyH, ?_⟩
  intro hs1
  have hexp : Real.exp q * Real.exp (-q) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have abo : 128 * K < C * q ^ 2 * Real.exp (-q) := by
    have h := mul_lt_mul_of_pos_right
      ((div_lt_iff₀ (sq_pos_of_pos hq0)).mp bsp) (Real.exp_pos (-q))
    calc
      128 * K = (128 * K * Real.exp q) * Real.exp (-q) := by
        rw [mul_assoc, hexp, mul_one]
      _ < _ := h
  have h := (mul_lt_mul_of_pos_right abo hepsilon).trans_le (aNA hs1)
  nlinarith only [h]
section Geometry
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xgC (D : aO g)
    {F s : M → ℝ} {phi : ℝ → ℝ} {x : M}
    (jw : Qi ℝ ∞ phi) (hs : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) :
    D.laplacian F x = deriv phi (s x) * D.laplacian s x +
      deriv (deriv phi) (s x) * g.inner x (D.gradient s x) (D.gradient s x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have oR : (∑ i, (mvfderiv (𝓡 3) s x (b i)) ^ 2) =
      g.inner x (D.gradient s x) (D.gradient s x) := by
    simp_rw [← D.aha s x]
    exact (b.sum_sq_inner_left (D.gradient s x)).trans
      (real_inner_self_eq_norm_sq (D.gradient s x)).symm
  change (∑ i, D.k8 F x (b i) (b i)) =
    deriv phi (s x) * (∑ i, D.k8 s x (b i) (b i)) + _
  calc
    _ = ∑ i, (deriv phi (s x) * D.k8 s x (b i) (b i) +
        deriv (deriv phi) (s x) * (mvfderiv (𝓡 3) s x (b i)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [jSa D jw hs heq]
      ring
    _ = deriv phi (s x) * (∑ i, D.k8 s x (b i) (b i)) +
        deriv (deriv phi) (s x) * (∑ i, (mvfderiv (𝓡 3) s x (b i)) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [oR]
theorem lT7
    (g : RiemannianMetric 3 M) (D : aO g)
    (F : M → ℝ) (hF : Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : M → ℝ) (phi : ℝ → ℝ) (jw : Qi ℝ ∞ phi) (x : M)
    (hs : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y)) :
    D'.aF x = Real.exp (2 * phi (s x)) *
      (D.aF x +
        4 * deriv (deriv phi) (s x) * g.inner x (D.gradient s x) (D.gradient s x) +
        4 * deriv phi (s x) * D.laplacian s x -
        2 * (deriv phi (s x)) ^ 2 * g.inner x (D.gradient s x) (D.gradient s x)) := by
  rw [xgv g D F hF D' x, heq.self_of_nhds,
    xgC D jw hs heq,
    jSb D (jw.differentiable (by simp) (s x))
      (hs.mdifferentiableAt (by simp)) heq]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
end Geometry
theorem xgD (K q : ℝ) (hK : 1 ≤ K) (hq : 8 ≤ q) :
    ∃ C0 : ℝ, 100 * q < C0 ∧ ∀ C : ℝ, C0 ≤ C →
      ∃ delta : ℝ, 0 < delta ∧
      ∀ {M : Type u} [Qc M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (F : M → ℝ) (hF : Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
        (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
          (be1 hF) (fun _ => Real.exp_pos _)))
        (s : M → ℝ) (x : M) (epsilon : ℝ),
        0 < epsilon → epsilon ≤ delta → 0 < s x → s x ≤ 2 →
        Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x →
        (F =ᶠ[nhds x] fun y => aPf C q epsilon (s y)) →
        (1 / 2 ≤ g.inner x (D.gradient s x) (D.gradient s x) ∧
          g.inner x (D.gradient s x) (D.gradient s x) ≤ 2) →
        (∀ v : Qb (𝓡 3) x, g.inner x v v = 1 →
          |D.k8 s x v v| ≤ K * epsilon) →
        |D.laplacian s x| ≤ K * epsilon → 1 / 2 ≤ D.aF x →
        (∀ v w : Qb (𝓡 3) x, aO.afl g x v w →
          -(K * epsilon) ≤ D.oH x v w) →
        (∀ v w : Qb (𝓡 3) x, aO.afl g x v w →
          (mvfderiv (𝓡 3) s x v) ^ 2 + (mvfderiv (𝓡 3) s x w) ^ 2 ≤ 1 / 2 →
          1 / 8 ≤ D.oH x v w) →
        D.aF x ≤ D'.aF x ∧
        D'.agn x ≤ D.agn x ∧
        ((∀ v w : Qb (𝓡 3) x, aO.afl g x v w →
            0 < D.oH x v w) →
          ∀ v w : Qb (𝓡 3) x,
            aO.afl
              (aHK g (fun y => Real.exp (-2 * F y))
                (be1 hF) (fun _ => Real.exp_pos _)) x v w →
            0 < D'.oH x v w) ∧
        (1 ≤ s x → ∀ v w : Qb (𝓡 3) x,
          aO.afl
            (aHK g (fun y => Real.exp (-2 * F y))
              (be1 hF) (fun _ => Real.exp_pos _)) x v w →
          0 < D'.oH x v w) := by
  let C0 := max (100 * q) (128 * K * Real.exp q / q ^ 2) + 1
  have hC0 : 100 * q < C0 :=
    (le_max_left (100 * q) (128 * K * Real.exp q / q ^ 2)).trans_lt
      (lt_add_one _)
  refine ⟨C0, hC0, ?_⟩
  intro C hCC
  have hC : 0 < C := by linarith only [hq, hC0, hCC]
  have bsp : 128 * K * Real.exp q / q ^ 2 < C := by
    have h := le_max_right (100 * q) (128 * K * Real.exp q / q ^ 2)
    dsimp only [C0] at hCC
    linarith only [h, hCC]
  obtain ⟨delta, hdelta, hbounds⟩ := xgA hK hq hC bsp
  refine ⟨delta, hdelta, ?_⟩
  intro M _ _ _ g D F hF D' s x epsilon hepsilon he hs0 hs2 hs heq hG hH bgJ hR hsec o8
  obtain ⟨hf, hp, ht, zL, cQ, dyH, aNA⟩ :=
    hbounds epsilon hepsilon he (s x) hs0 hs2
  let phi := aPf C q epsilon
  let f := phi (s x)
  let p := deriv phi (s x)
  let t := deriv (deriv phi) (s x)
  have jw : Qi ℝ ∞ phi := gGS C q epsilon
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hX : D.agn x ≤ K * epsilon :=
    pB0 D x (mul_nonneg hK0 hepsilon.le) hsec
  have hHa (v : Qb (𝓡 3) x) (hv : g.inner x v v = 1) :
      -(K * epsilon) ≤ D.k8 s x v v := (abs_le.mp (hH v hv)).1
  have dMB (v w : Qb (𝓡 3) x) (hvw : aO.afl g x v w)
      (ha : (mvfderiv (𝓡 3) s x v) ^ 2 + (mvfderiv (𝓡 3) s x w) ^ 2 < 1 / 2) :
      1 / 8 ≤ D.oH x v w := o8 v w hvw ha.le
  have xgE : 2 * D.agn x * phi (s x) ≤ deriv (deriv phi) (s x) / 4 := by
    have h := mul_le_mul_of_nonneg_right hX hf
    nlinarith only [h, dyH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lT7 g D F hF D' s phi jw x hs heq]
    have htg := mul_le_mul_of_nonneg_left hG.1 ht
    have hpg := mul_le_mul_of_nonneg_left hG.2 (sq_nonneg p)
    have hpl := mul_le_mul_of_nonneg_left (abs_le.mp bgJ).1 hp
    have a3X : D.aF x ≤ D.aF x +
        4 * t * g.inner x (D.gradient s x) (D.gradient s x) +
        4 * p * D.laplacian s x -
        2 * p ^ 2 * g.inner x (D.gradient s x) (D.gradient s x) := by
      nlinarith only [htg, hpg, hpl, zL, ht]
    have hexp : 1 ≤ Real.exp (2 * f) := Real.one_le_exp_iff.mpr (by linarith only [hf])
    calc
      D.aF x ≤ Real.exp (2 * f) * D.aF x := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (by linarith only [hR])
      _ ≤ _ := mul_le_mul_of_nonneg_left a3X (Real.exp_pos _).le
  · exact xgF g D F hF D'
      s phi jw x hs heq (K * epsilon) (1 / 8) hp ht hHa hG.2 zL dMB cQ.le xgE
  · intro mo v w hvw
    exact xgG g D F hF D'
      s phi jw x hs heq (K * epsilon) (1 / 8) hp ht hHa hG.2 zL dMB
      cQ mo v w hvw
  · intro hs1 v w hvw
    exact xgH g D F hF D'
      s phi jw x hs heq (K * epsilon) (1 / 8) hp ht hHa hG.2 zL dMB
      cQ (hX.trans_lt (aNA hs1)) v w hvw
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem xg4 (g₀ : k5)
    (z : amy) (hz : g₀.s9.radius < z.2)
    (v w : ea8) :
    g₀.metric.inner (blg g₀ z)
      (mfderiv IC (𝓡 3) (blg g₀) z v)
      (mfderiv IC (𝓡 3) (blg g₀) z w) =
        (ada 0) z v w := by
  let T : amy → amy :=
    fun q => (q.1, q.2 - g₀.s9.radius)
  have hT : Qh IC IC ∞ T :=
    contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
  have hE := (fWJ g₀ (T z)
    (by dsimp [T]; linarith [g₀.s9.bm3])).mdifferentiableAt (by simp)
  have heq : blg g₀ =ᶠ[𝓝 z] g₀.s9.coordinate ∘ T := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with q hq
    exact jSj g₀ q hq.le
  have hd := heq.mfderiv_eq (I := IC) (I' := 𝓡 3)
  rw [mfderiv_comp z hE ((hT z).mdifferentiableAt (by simp))] at hd
  have hdv (a : ea8) :
      mfderiv IC (𝓡 3) (blg g₀) z a =
        mfderiv IC (𝓡 3) g₀.s9.coordinate (T z) a := by
    have ha := congrArg (fun D => D a) hd
    change mfderiv IC (𝓡 3) (blg g₀) z a =
      mfderiv IC (𝓡 3) g₀.s9.coordinate (T z)
        (mfderiv IC IC T z a) at ha
    rwa [show mfderiv IC IC T z a = a from pCe _ z a] at ha
  rw [hdv v, hdv w, jSj g₀ z hz.le]
  exact g₀.s9.amg (T z) (sub_nonneg.mpr hz.le) v w
theorem pCf (g₀ : k5)
    (z : amy) (hz : z.2 < 2) (v w : ea8) :
    g₀.metric.inner (bf4 g₀ (aoH g₀) z)
      (mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) z v)
      (mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) z w) =
        (ada 0) z v w := by
  let T : amy → amy :=
    fun q => (q.1, aoH g₀ - q.2)
  have hT : Qh IC IC ∞ T :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  have htip : z.2 < aoH g₀ := by
    dsimp [aoH]
    linarith [g₀.s9.radius_pos]
  have j6 : g₀.s9.radius < (T z).2 := by
    dsimp [T, aoH]
    linarith
  have heq : bf4 g₀ (aoH g₀) =ᶠ[𝓝 z]
      blg g₀ ∘ T := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds htip] with q hq
    exact dUx g₀ _ q hq
  have hd := heq.mfderiv_eq (I := IC) (I' := 𝓡 3)
  rw [mfderiv_comp z ((lUo g₀ (T z)).mdifferentiableAt (by simp))
    ((hT z).mdifferentiableAt (by simp))] at hd
  have hdv (a : ea8) :
      mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) z a =
        mfderiv IC (𝓡 3) (blg g₀) (T z) (a.1, -a.2) := by
    have ha := congrArg (fun D => D a) hd
    change mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) z a =
      mfderiv IC (𝓡 3) (blg g₀) (T z) (mfderiv IC IC T z a) at ha
    rwa [show mfderiv IC IC T z a = (a.1, -a.2) from
      lUp _ z a] at ha
  rw [hdv v, hdv w, dUx g₀ _ z htip]
  rw [xg4 g₀ (T z) j6]
  change 2 * (1 - (0 : ℝ)) * _ + (-v.2) * (-w.2) =
    2 * (1 - (0 : ℝ)) * _ + v.2 * w.2
  ring
theorem jSk (theta : aZ) (s : ℝ)
    (p : E₃) (i j : Fin 3) :
    (ada 0) (aw9 theta s p)
      (mfderiv (𝓡 3) IC (aw9 theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (mfderiv (𝓡 3) IC (aw9 theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
      asv p (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  rw [← jN8 theta s, bMn,
    cJh, cJh]
  have jU : aqK p + (0, s) =
      (aDs p, ahr p + s) := by
    apply Prod.ext
    · exact add_zero _
    · rfl
  have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).1 :=
    congrArg Prod.fst (b1T k)
  rw [jU]
  simp only [ab6, vh, bXy, hP]
  rfl
variable {M : Type u} [Qc M]
  [Qd E₃ M] [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem xgW (g₀ : k5)
    (N : d9 g) (theta : aZ) (s : ℝ) {p : E₃}
    (hp : p ∈ dqr N s) :
    g₀.metric.c7
      (asw g₀ (apN g₀ N.epsilon) ∘
        bwc g₀ N theta s) p = asv p := by
  let A := aw9 theta s
  let F := asw g₀ (apN g₀ N.epsilon) ∘
    bwc g₀ N theta s
  have htip : (A p).2 < aoH g₀ := by
    change ahr p + s < g₀.s9.radius + 4
    exact hp.2.trans (by linarith [g₀.s9.radius_pos])
  have aKo := ((fWK g₀ _ (A p) htip).contMDiffAt
    ((isOpen_lt continuous_snd continuous_const).mem_nhds htip)).mdifferentiableAt (by simp)
  have hA := ((dcx theta s) p).mdifferentiableAt (by simp)
  have heq : F =ᶠ[𝓝 p] bf4 g₀ (aoH g₀) ∘ A := by
    filter_upwards [(jSg N s).mem_nhds hp] with q hq
    exact pCg g₀ N theta s hq
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp p aKo hA] at hd
  apply cg4
  intro i j
  change g₀.metric.inner (F p)
    (mfderiv (𝓡 3) (𝓡 3) F p (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (mfderiv (𝓡 3) (𝓡 3) F p (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [show F p = bf4 g₀ (aoH g₀) (A p) from
    pCg g₀ N theta s hp, hd]
  simp only [ContinuousLinearMap.comp_apply]
  rw [pCf g₀ (A p) hp.2]
  exact jSk theta s p i j
theorem xgX (g₀ : k5)
    (N : d9 g) (theta : aZ) (s : ℝ) {p : E₃}
    (hp : p ∈ dqr N s) :
    chH g₀ N (bwc g₀ N theta s p) =
      chG (ahr p + s) := by
  change chG (aGN g₀
    (asw g₀ (apN g₀ N.epsilon)
      (bwc g₀ N theta s p))) = _
  rw [pB9 g₀ N theta s hp]
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem xj0 (g₀ : k5)
    (z : amy) (hz : z.2 < 4) (v : ea8) :
    g₀.metric.inner (bf4 g₀ (aoH g₀) z)
      (mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) z v)
      (mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) z v) =
      (ada 0) z v v := by
  let T : amy → amy :=
    fun w => (w.1, aoH g₀ - w.2)
  have hT : Qh IC IC ∞ T :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  have hs : z.2 < aoH g₀ := by
    dsimp [aoH]
    linarith [g₀.s9.radius_pos]
  have heq : bf4 g₀ (aoH g₀)
      =ᶠ[nhds z] blg g₀ ∘ T := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hs] with w hw
    exact dUx g₀ _ w hw
  have hd := heq.mfderiv_eq (I := IC) (I' := 𝓡 3)
  rw [mfderiv_comp z ((lUo g₀ (T z)).mdifferentiableAt (by simp))
    ((hT z).mdifferentiableAt (by simp))] at hd
  have hdv := congrArg (fun L => L v) hd
  change mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) z v =
    mfderiv IC (𝓡 3) (blg g₀) (T z) (mfderiv IC IC T z v) at hdv
  rw [show mfderiv IC IC T z v = (v.1, -v.2) from
    lUp _ z v] at hdv
  rw [hdv, dUx g₀ _ z hs]
  have h := lUy g₀ (T z)
    (by dsimp [T, aoH]; linarith) (v.1, -v.2)
  convert! h using 1
  change 2 * (1 - (0 : ℝ)) * _ + v.2 * v.2 =
    2 * (1 - (0 : ℝ)) * _ + (-v.2) * (-v.2)
  ring
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xj1 (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (hs : (N.dD x).2 < 4)
    (v : Qb (𝓡 3) x) :
    aGB g₀.metric (asw g₀ _) (aC9 g₀ N x)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) =
      (ada 0) (N.dD x)
        (mfderiv (𝓡 3) IC N.dD x v)
        (mfderiv (𝓡 3) IC N.dD x v) := by
  have hs' : (N.dD x).2 < aoH g₀ := by
    dsimp [aoH]
    linarith [g₀.s9.radius_pos]
  have hc := (fWL g₀ N hx hs').mdifferentiableAt (by simp)
  have hj := (cbZ g₀ _ (aC9 g₀ N x)).mdifferentiableAt
    (by simp)
  have hi := (dEf N hx).mdifferentiableAt (by simp)
  have hp := ((fWK g₀ _ _ hs').contMDiffAt
    ((isOpen_lt continuous_snd continuous_const).mem_nhds hs')).mdifferentiableAt (by simp)
  have heq : asw g₀ (apN g₀ N.epsilon) ∘ aC9 g₀ N
      =ᶠ[nhds x] bf4 g₀ (aoH g₀) ∘ N.dD := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact dEO g₀ N hy
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hj hc, mfderiv_comp x hp hi] at hd
  have hdv := congrArg (fun L => L v) hd
  change mfderiv (𝓡 3) (𝓡 3) (asw g₀ _) (aC9 g₀ N x)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) =
    mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀))
      (N.dD x) (mfderiv (𝓡 3) IC N.dD x v) at hdv
  rw [bEG, dEO g₀ N hx]
  erw [hdv]
  exact xj0 g₀ _ hs _
theorem xj2 (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (v : Qb (𝓡 3) x) :
    N.connection.aF N.center * g.inner x v v ≤
      (1 + 6 * N.epsilon) * (ada 0) (N.dD x)
        (mfderiv (𝓡 3) IC N.dD x v)
        (mfderiv (𝓡 3) IC N.dD x v) := by
  have h := xj3 N (N.dD x)
    (N.aa3 x hx).2 (mfderiv (𝓡 3) IC N.dD x v)
  unfold oP at h
  rw [pCH N hx, bk7 N hx] at h
  exact h
theorem xj4 (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : asw g₀ (apN g₀ N.epsilon) y ≠ 0)
    (v : Qb (𝓡 3) y) :
    mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) (aHX g₀ N y)
      (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y v) = v := by
  have hF := (dUw g₀ N j8 hy).mdifferentiableAt (by simp)
  have hs : (N.dD (aHX g₀ N y)).2 < aoH g₀ := by
    rw [gGU g₀ N j8]
    have hR := eTG g₀ (norm_pos_iff.mpr hy)
    linarith
  have hC := (fWL g₀ N
    (dUv g₀ N j8 y) hs).mdifferentiableAt (by simp)
  have hinv : aC9 g₀ N ∘ aHX g₀ N =ᶠ[nhds y] id :=
    Filter.Eventually.of_forall (fmB g₀ N j8)
  have hd := hinv.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp y hC hF, mfderiv_id] at hd
  exact congrArg (fun L => L v) hd
theorem xj5 (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : y ∈ fWH g₀ N) (v : Qb (𝓡 3) y) :
    (1 - 6 * N.epsilon) * aGB g₀.metric (asw g₀ _) y v v ≤
      N.connection.aF N.center *
        aGB g (aHX g₀ N) y v v ∧
      N.connection.aF N.center *
        aGB g (aHX g₀ N) y v v ≤
      (1 + 6 * N.epsilon) * aGB g₀.metric (asw g₀ _) y v v := by
  have hx := dUv g₀ N j8 y
  have hs : (N.dD (aHX g₀ N y)).2 < 4 := by
    rw [gGU g₀ N j8]
    change g₀.s9.radius + 2 <
      acJ g₀ ‖asw g₀ _ y‖ at hy
    dsimp [aoH]
    linarith
  have hb := xj1 g₀ N hx hs
    (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y v)
  rw [xj4 g₀ N j8
    (iuz g₀ N hy), fmB g₀ N j8] at hb
  rw [bEG (g := g), hb]
  exact ⟨pCC N hx _, xj2 N hx _⟩
theorem pDM (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (cQ : N.epsilon < 1 / 200) {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    {r : ℝ} (hr : 0 < r) (y : azR.{u} g₀ (apN g₀ N.epsilon))
    (v : Qb (𝓡 3) y) :
    ((1 - 6 * N.epsilon) * Real.exp (-2 * C * N.epsilon)) *
        aGB g₀.metric (asw g₀ _) y v v ≤
      N.connection.aF N.center *
        (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
          (b6T N cQ) hr).inner y v v ∧
      N.connection.aF N.center *
        (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
          (b6T N cQ) hr).inner y v v ≤
      (1 + 6 * N.epsilon) * aGB g₀.metric (asw g₀ _) y v v := by
  let a := chH g₀ N y
  let b := aGB g₀.metric (asw g₀ _) y v v
  let n := aGB g (aHX g₀ N) y v v
  let m := eb7 g₀ N C q r y
  let lam := N.connection.aF N.center
  let eta := 1 - 6 * N.epsilon
  let aSQ := a * (lam * n) + (1 - a) * (eta * b)
  have ha : 0 ≤ a ∧ a ≤ 1 := jSe g₀ _
  have hb : 0 ≤ b := dMy g₀.metric _ _
  have jh : 0 < eta := b6T N cQ
  have eoF : Real.exp (-2 * C * N.epsilon) ≤ m :=
    xjV g₀ hC N.epsilon_pos.le q r _
  have fbp : m ≤ 1 := pCD g₀ hC q N.epsilon_pos.le r _
  have a2D : 0 ≤ m := (cCg g₀ C q N.epsilon r _).le
  have bVT : eta * b ≤ aSQ ∧ aSQ ≤ (1 + 6 * N.epsilon) * b := by
    by_cases ha0 : a = 0
    · dsimp [aSQ]
      rw [ha0]
      constructor
      · simp
      · simp only [zero_mul, zero_add, sub_zero, one_mul]
        dsimp [eta]
        nlinarith [mul_nonneg N.epsilon_pos.le hb]
    · have hy : y ∈ fWH g₀ N :=
        lUg g₀ N (subset_tsupport _ (show a ≠ 0 from ha0))
      have hn := xj5 g₀ N j8 hy v
      change eta * b ≤ lam * n ∧ lam * n ≤ (1 + 6 * N.epsilon) * b at hn
      have lVa := mul_le_mul_of_nonneg_left hn.1 ha.1
      have lVb := mul_le_mul_of_nonneg_left hn.2 ha.1
      have xj6 : eta * b ≤ (1 + 6 * N.epsilon) * b := by
        dsimp [eta]
        nlinarith [mul_nonneg N.epsilon_pos.le hb]
      have wL := mul_le_mul_of_nonneg_left xj6 (sub_nonneg.mpr ha.2)
      dsimp [aSQ]
      constructor <;> nlinarith only [lVa, lVb, wL]
  have hvalue : N.connection.aF N.center *
      (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
        (b6T N cQ) hr).inner y v v = m * aSQ := by
    rw [fWI]
    dsimp [m, aSQ, a, b, n, lam, eta]
    field_simp [ne_of_gt N.aiy]
  rw [hvalue]
  constructor
  · calc
      _ = Real.exp (-2 * C * N.epsilon) * (eta * b) := by dsimp [eta, b]; ring
      _ ≤ m * (eta * b) := mul_le_mul_of_nonneg_right eoF (mul_nonneg jh.le hb)
      _ ≤ m * aSQ := mul_le_mul_of_nonneg_left bVT.1 a2D
  · calc
      _ ≤ m * ((1 + 6 * N.epsilon) * b) := mul_le_mul_of_nonneg_left bVT.2 a2D
      _ ≤ 1 * ((1 + 6 * N.epsilon) * b) :=
        mul_le_mul_of_nonneg_right fbp (mul_nonneg (by have := N.epsilon_pos; positivity) hb)
      _ = _ := one_mul _
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT.M32
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private noncomputable def ecZ (x : E₃) : aZ := by
  classical
  exact if hx : x = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩ else
    ⟨NormedSpace.normalize x, by
      simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hx⟩
private theorem pQS {x : E₃} (hx : x ≠ 0) :
    (ecZ x : E₃) = NormedSpace.normalize x := by
  simp only [ecZ, dif_neg hx]
private theorem xWI (q : aZ) :
    ecZ (q : E₃) = q := by
  apply Subtype.ext
  rw [pQS (ne_zero_of_mem_unit_sphere q)]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere q)
private theorem xWJ {x : E₃} (hx : x ≠ 0) :
    Qj (𝓡 3) (𝓡 2) ∞ ecZ x := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  have hf : Qj (𝓡 3) (𝓡 3) ∞
      (fun y => (ecZ y : E₃)) x := by
    rw [contMDiffAt_iff_contDiffAt]
    apply (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
      contDiffAt_id).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact pQS hy
  rw [contMDiffAt_iff_target]
  refine ⟨tendsto_subtype_rng.mpr hf.continuousAt, ?_⟩
  let v := -ecZ x
  let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere v)).repr
  have hv : innerSL ℝ (v : E₃) (ecZ x : E₃) ≠ 1 := by
    have hn := norm_eq_of_mem_sphere (ecZ x)
    simp only [v, coe_neg_sphere, innerSL_apply_apply, inner_neg_left,
      real_inner_self_eq_norm_sq, hn]
    norm_num
  have hs : Qg ℝ ∞ (stereoToFun (v : E₃)) (ecZ x : E₃) :=
    contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne.preimage (innerSL ℝ (v : E₃)).continuous).mem_nhds hv)
  have h := (U.contDiff.contDiffAt.comp (ecZ x : E₃) hs).contMDiffAt.comp x hf
  convert! h using 1
theorem xWF
    {M : Type u} [Qc M] [Qd E₃ M] [Qe (𝓡 3) ∞ M]
    (dQ : e8 → M)
    (aaV : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ dQ)
    (a : M) (q₀ : aZ) (s₀ R : ℝ) (m : ℕ)
    (ha : dQ (q₀, s₀) ∈ (extChartAt (𝓡 3) a).source) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ z : e8 in 𝓝 (q₀, s₀),
      z.2 ∈ Icc (-R) R → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun p : n6 =>
          (extChartAt (𝓡 3) a) (dQ ((chartAt E₂ z.1).symm p.1, p.2))) (0, z.2)‖ ≤ D := by
  classical
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  let A : E₃ × ℝ → M := fun z => dQ (ecZ z.1, z.2)
  have pQT (q : aZ) (s : ℝ) : A ((q : E₃), s) = dQ (q, s) := by
    dsimp only [A]
    rw [xWI]
  have hA (z : E₃ × ℝ) (hz : z.1 ≠ 0) :
      Qj 𝓘(ℝ, E₃ × ℝ) (𝓡 3) ∞ A z :=
    (aaV _).comp z (((xWJ hz).comp z
      (contDiffAt_fst (𝕜 := ℝ) (n := ∞)).contMDiffAt).prodMk
        (contDiffAt_snd (𝕜 := ℝ) (n := ∞)).contMDiffAt)
  let φ : E₃ × ℝ → E₃ := (extChartAt (𝓡 3) a) ∘ A
  have hφ (q : aZ) (s : ℝ)
      (hq : dQ (q, s) ∈ (extChartAt (𝓡 3) a).source) :
      Qg ℝ ∞ φ ((q : E₃), s) := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply ((contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞)).contMDiffAt ?_).comp
      ((q : E₃), s) (hA _ (ne_zero_of_mem_unit_sphere q))
    simpa only [pQT, extChartAt_source] using (isOpen_extChartAt_source a).mem_nhds hq
  obtain ⟨D, hD, nQ⟩ := lNt (hφ q₀ s₀ ha) m
  choose B hB hBb using fun j : Fin (m + 1) =>
    lNu (E := E₃) (n := 2) 0 R j
  let B₀ : ℝ := max 1 (∑ j : Fin (m + 1), B j)
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  obtain ⟨C, hC, hcomp⟩ := lNv
    (E := n6) (F := E₃ × ℝ) (G := E₃) m hD hB₀
  have hinc : Qq (fun z : e8 => ((z.1 : E₃), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have iJ : ∀ᶠ z : e8 in 𝓝 (q₀, s₀),
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j φ ((z.1 : E₃), z.2)‖ ≤ D :=
    (hinc.continuousAt (x := (q₀, s₀))).tendsto.eventually nQ
  have lC : ∀ᶠ z : e8 in 𝓝 (q₀, s₀),
      dQ z ∈ (extChartAt (𝓡 3) a).source :=
    aaV.continuous.continuousAt.tendsto.eventually ((isOpen_extChartAt_source a).mem_nhds ha)
  refine ⟨C, hC, ?_⟩
  filter_upwards [iJ, lC] with z hz hzc hs j hj
  let θ : n6 → E₃ × ℝ := fun p =>
    (((chartAt E₂ z.1).symm p.1 : E₃), p.2)
  have hcenter : θ (0, z.2) = ((z.1 : E₃), z.2) := by
    dsimp only [θ]
    rw [a9O]
  have hθ : Qg ℝ ∞ θ (0, z.2) := by
    apply (contMDiff_iff_contDiff.mp ?_).contDiffAt
    apply (contMDiff_prod_module_iff θ).mpr
    exact ⟨((contMDiff_coe_sphere (n := 2) (m := ∞)).comp contMDiff_fst).comp
      (byl z.1), contDiff_snd.contMDiff⟩
  have lNw (l : ℕ) (hl : l ≤ m) : ‖iteratedFDeriv ℝ l θ (0, z.2)‖ ≤ B₀ := by
    let i : Fin (m + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    exact (hBb i z.1 (0, z.2) (by simp) hs).trans
      ((Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i)).trans (le_max_right _ _))
  have hφz : Qg ℝ ∞ φ (θ (0, z.2)) := by
    rw [hcenter]
    exact hφ z.1 z.2 hzc
  have lNx (l : ℕ) (hl : l ≤ m) : ‖iteratedFDeriv ℝ l φ (θ (0, z.2))‖ ≤ D := by
    rw [hcenter]
    exact hz l hl
  have heq : (fun p : n6 => (extChartAt (𝓡 3) a)
      (dQ ((chartAt E₂ z.1).symm p.1, p.2))) = φ ∘ θ := by
    funext p
    exact congrArg (extChartAt (𝓡 3) a) (pQT _ _).symm
  rw [heq]
  exact hcomp θ φ (0, z.2) hθ hφz lNw lNx j hj
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
namespace PoincareMT.M32
theorem l3Q {s : ℝ} (hs : s < 1)
    (q : aZ) (p : n6) :
    (ab6 s (chartAt (Qa ℝ (Fin 2)) q) p).PosSemidef := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let v := lFQ c p
  let w := lFR
  have acN : ab6 s c p =
      (2 * (1 - s)) • Matrix.gram ℝ v + Matrix.vecMulVec w w := by
    ext a b
    simp [ab6, vh, ada,
      v, w, Matrix.gram, Matrix.vecMulVec]
    rfl
  rw [acN]
  exact (Matrix.PosSemidef.smul (Matrix.posSemidef_gram ℝ v) (by positivity)).add
    (by simpa using Matrix.posSemidef_vecMulVec_self_star w)
theorem jKs {s : ℝ} (hs : s < 1)
    (q : aZ) (p : n6)
    {r : ℕ} (A : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP s (chartAt (Qa ℝ (Fin 2)) q) p A := by
  apply lFS
  exact (l3Q hs q p).posDef_iff_det_ne_zero.mpr
    (fSJ hs q p)
theorem dDj {s : ℝ} (hs : s < 1)
    (B : abl) (z : e8) {k l : ℕ} (hkl : k ≤ l) :
    ah1 s B k z ≤ ah1 s B l z := by
  unfold ah1
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hkl 1))
    (fun i _ _ => jKs hs z.1 _ _)
theorem bC8 {epsilon delta : ℝ} (he : 0 < epsilon)
    (hed : epsilon ≤ delta) :
    Set.Ioo (-delta⁻¹) delta⁻¹ ⊆ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ := by
  have hinv : delta⁻¹ ≤ epsilon⁻¹ := (inv_le_inv₀ (he.trans_le hed) he).2 hed
  exact Set.Ioo_subset_Ioo (neg_le_neg hinv) hinv
theorem imW {epsilon delta : ℝ}
    {I : Set ℝ} {B : ℝ → abl}
    (he : 0 < epsilon) (hed : epsilon ≤ delta) (hI : ∀ s ∈ I, s < 1)
    (hB : aiP epsilon I B) :
    aiP delta I B := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := hB
  refine ⟨?_, bound, hbound.trans_le (pow_le_pow_left₀ he.le hed 2), ?_⟩
  · intro s hs q a b
    exact (hsmooth s hs q a b).mono
      (Set.prod_mono subset_rfl (bC8 he hed))
  · intro s hs z hz
    exact (dDj (hI s hs) (B s) z
      (Nat.floor_mono ((inv_le_inv₀ (he.trans_le hed) he).2 hed))).trans
      (nQ s hs z (bC8 he hed hz))
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qn M] [Qu M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  {H : zX F T M}
theorem l3V (Q : arM H) (q : ℝ) :
    Qm {x | (Q.extension.extended.connection T).aF x ≤ q} := by
  obtain ⟨L, hL⟩ := Q.dBA
  have heq : {x | Q.arD x ≤ q} = Q.arD ⁻¹' Set.Icc L q := by
    ext x
    exact ⟨fun hx => ⟨hL x, hx⟩, fun hx => hx.2⟩
  rw [← Q.bcI, heq]
  exact Q.fYN _ isCompact_Icc
theorem xXo (Q : arM H)
    (U : Set (Q.extension.extended.slice T).carrier) (q : ℝ)
    (hbound : ∀ x ∈ U, (Q.extension.extended.connection T).aF x ≤ q) :
    Qm (closure U) := by
  apply (l3V Q q).of_isClosed_subset isClosed_closure
  exact closure_minimal hbound
    (isClosed_le (Q.extension.extended.connection T).ayr continuous_const)
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
private theorem l36
    {n : ℕ} {X Y : Type u} [Qc X] [Qc Y]
    [Qd (Qa ℝ (Fin n)) X]
    [Qd (Qa ℝ (Fin n)) Y]
    [Qe (𝓡 n) ∞ X] [Qe (𝓡 n) ∞ Y]
    {g : RiemannianMetric n X} {g' : RiemannianMetric n Y}
    (D : aO g) (D' : aO g')
    (f : X → Y) (hf : Qh (𝓡 n) (𝓡 n) ∞ f)
    (hscalar : ∀ x, D'.aF (f x) = D.aF x)
    (x : X) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) D'.aF (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      mvfderiv (𝓡 n) D.aF x v := by
  have heq : D'.aF ∘ f = D.aF := funext hscalar
  have h := mvfderiv_comp_apply x
    (D'.atH.mdifferentiable (by simp) (f x))
    (hf.mdifferentiable (by simp) x) v
  rw [heq] at h
  exact h.symm
private theorem xXW
    {n : ℕ} {X : Type u} [Qc X]
    [Qd (Qa ℝ (Fin n)) X]
    [Qe (𝓡 n) ∞ X]
    (g : RiemannianMetric n X) (f : X → ℝ) (x : X) (B : ℝ)
    (hunit : ∀ v : Qb (𝓡 n) x, g.inner x v v = 1 →
      |mvfderiv (𝓡 n) f x v| ≤ B)
    (v : Qb (𝓡 n) x) :
    |mvfderiv (𝓡 n) f x v| ≤ B * Real.sqrt (g.inner x v v) := by
  by_cases hv : v = 0
  · subst v
    simp [mvfderiv]
  have hpos : 0 < g.inner x v v := g.pos x v hv
  have hs : 0 < Real.sqrt (g.inner x v v) := Real.sqrt_pos.mpr hpos
  have hn : g.inner x ((Real.sqrt (g.inner x v v))⁻¹ • v)
      ((Real.sqrt (g.inner x v v))⁻¹ • v) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
    nlinarith [Real.sq_sqrt hpos.le]
  have h := hunit ((Real.sqrt (g.inner x v v))⁻¹ • v) hn
  simp only [mvfderiv, map_smul, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hs] at h
  simpa only [mvfderiv, mul_comm] using (inv_mul_le_iff₀ hs).mp h
variable {F : uO.{u}} {T : ℝ}
  {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qn M] [Qu M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
theorem pRi
    (H : zX F T M) (E : awo F T)
    (t : ℝ) (ht : t ∈ F.interval) (x : (E.extended.slice t).carrier)
    (hx : H.r₀⁻¹ ^ 2 ≤ (E.extended.connection t).aF x)
    (v : Qb (𝓡 3) x) (hv : (E.extended.metric t).inner x v v = 1) :
    |mvfderiv (𝓡 3) (E.extended.connection t).aF x v| ≤
      H.awW * (E.extended.connection t).aF x ^ (3 / 2 : ℝ) := by
  obtain ⟨y, rfl⟩ := (E.z7 t ht).surjective x
  obtain ⟨w, rfl⟩ := ((F.metric t).aXJ
    (E.extended.metric t) y (E.amg t ht y)).2 v
  rw [l36 (F.connection t) (E.extended.connection t)
    (E.forward t ht) (E.aa6 t ht) (E.aBH t ht)]
  rw [E.aBH] at hx ⊢
  rw [E.amg] at hv
  exact H.lM6_bound t ht y hx w hv
theorem xXX
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (t : ℝ) (ht : t ∈ F.interval)
    (hb : t ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier)
    (hx : H.r₀⁻¹ ^ 2 ≤ ((E.extended.box b).flow.connection t).aF x)
    (v : Qb (𝓡 3) x) :
    |mvfderiv (𝓡 3) ((E.extended.box b).flow.connection t).aF x v| ≤
      H.awW * ((E.extended.box b).flow.connection t).aF x ^
        (3 / 2 : ℝ) * Real.sqrt (((E.extended.box b).flow.metric t).inner x v v) := by
  apply xXW
  intro w hw
  have h := pRi H E t ht
    ((E.extended.box b).forward t hb x)
    (by simpa only [cTA] using hx)
    (mfderiv (𝓡 3) (𝓡 3) ((E.extended.box b).forward t hb) x w)
    (by rwa [(E.extended.box b).amg])
  rwa [cTA,
    l36 ((E.extended.box b).flow.connection t)
      (E.extended.connection t) ((E.extended.box b).forward t hb)
      ((E.extended.box b).aa6 t hb) (cTA E.extended b t hb)] at h
theorem xXY
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hT : T ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier)
    (hx : H.r₀⁻¹ ^ 2 < ((E.extended.box b).flow.connection T).aF x)
    (v : Qb (𝓡 3) x) :
    |mvfderiv (𝓡 3) ((E.extended.box b).flow.connection T).aF x v| ≤
      H.awW * ((E.extended.box b).flow.connection T).aF x ^
        (3 / 2 : ℝ) * Real.sqrt (((E.extended.box b).flow.metric T).inner x v v) := by
  have ae3 := iyu H E b hT
  have hfilter : 𝓝[<] T ≤ 𝓝[(E.extended.box b).interval] T :=
    nhdsWithin_le_iff.mpr (ae3.mono fun _ ht => ht.2)
  have hscalar := (Poincare.Geometry.bY.ad8.evs
    jo _ (E.extended.box b).flow x T hT).tendsto.mono_left hfilter
  have eQ6 :=
    (Poincare.Geometry.bY.ad8.lGQ
      jo _ (E.extended.box b).flow x v T hT).tendsto.mono_left hfilter
  have d7 := (Poincare.Geometry.bY.ad8.inV
    (E.extended.box b).flow x v v).continuousOn T hT
  have j4 := (hscalar.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 3 / 2))).const_mul
    H.awW
  apply le_of_tendsto_of_tendsto eQ6.abs
    (j4.mul (d7.tendsto.mono_left hfilter).sqrt)
  filter_upwards [ae3, hscalar.eventually (Ioi_mem_nhds hx)] with t ht htx
  exact xXX H E b t ht.1 ht.2 x htx.le v
theorem pQ8
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (x : (E.extended.slice T).carrier)
    (hx : H.r₀⁻¹ ^ 2 < (E.extended.connection T).aF x)
    (v : Qb (𝓡 3) x) (hv : (E.extended.metric T).inner x v v = 1) :
    |mvfderiv (𝓡 3) (E.extended.connection T).aF x v| ≤
      H.awW * (E.extended.connection T).aF x ^ (3 / 2 : ℝ) := by
  obtain ⟨b, hT, y, rfl⟩ := E.extended.bIK T x
  obtain ⟨w, rfl⟩ := (((E.extended.box b).flow.metric T).aXJ
    (E.extended.metric T) y ((E.extended.box b).amg T hT y)).2 v
  rw [l36 ((E.extended.box b).flow.connection T)
    (E.extended.connection T) ((E.extended.box b).forward T hT)
    ((E.extended.box b).aa6 T hT) (cTA E.extended b T hT)]
  rw [cTA] at hx ⊢
  rw [(E.extended.box b).amg] at hv
  have h := xXY jo H E b hT y hx w
  simpa only [hv, Real.sqrt_one, mul_one] using h
theorem xXV
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (t : ℝ) (ht : t ∈ E.extended.interval) (x : (E.extended.slice t).carrier)
    (hx : H.r₀⁻¹ ^ 2 < (E.extended.connection t).aF x)
    (v : Qb (𝓡 3) x) (hv : (E.extended.metric t).inner x v v = 1) :
    |mvfderiv (𝓡 3) (E.extended.connection t).aF x v| ≤
      H.awW * (E.extended.connection t).aF x ^ (3 / 2 : ℝ) := by
  rcases E.eVy ht with aR4 | htT
  · exact pRi H E t aR4 x hx.le v hv
  · have pRg : t = T := mem_singleton_iff.mp htT
    subst t
    exact pQ8 jo H E x hx v hv
end PoincareMT.M32
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.M32
theorem xXn {K B : ℝ} (hK : 0 < K) (hB : 0 < B) :
    ∃ d : ℝ, 0 < d ∧
      ∀ {n : ℕ} {M : Type u} [Qc M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        {g : RiemannianMetric n M} (D : aO g),
        (∀ x, K ≤ D.aF x →
          ∀ v : Qb (𝓡 n) x, g.inner x v v = 1 →
            |mvfderiv (𝓡 n) D.aF x v| ≤
              B * D.aF x ^ (3 / 2 : ℝ)) →
        ∀ x y : M, 2 * K ≤ D.aF x →
          D.aF y ≤ K → ENNReal.ofReal d ≤ g.edist x y := by
  have hzero {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) :
      deriv Real.smoothTransition s = 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with hs | hs
    · have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds hs] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      simpa using h.deriv_eq
    · have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hs] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      simpa using h.deriv_eq
  have hbounded : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ C := by
    have hs : tsupport (deriv Real.smoothTransition) ⊆ Icc (0 : ℝ) 1 := by
      apply closure_minimal ?_ isClosed_Icc
      intro s hs
      by_contra h
      exact hs (hzero h)
    have hc : Qo (deriv Real.smoothTransition) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure hs
    have hcont : Qq (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv_one
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro s
    simpa only [Real.norm_eq_abs] using (hC s).trans (le_max_left C 1)
  obtain ⟨C, hC, bpU⟩ := hbounded
  let L : ℝ := C / K * (B * (2 * K) ^ (3 / 2 : ℝ))
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L⁻¹, inv_pos.mpr hL, ?_⟩
  intro n M _ _ _ g D oR
  let phi : ℝ → ℝ := fun s => Real.smoothTransition (s / K - 1)
  have jw : Qi ℝ ∞ phi :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const K).sub contDiff_const)
  have h6n (s : ℝ) : deriv phi s =
      deriv Real.smoothTransition (s / K - 1) / K := by
    have hh := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
      (s / K - 1)).hasDerivAt.comp s
      (((hasDerivAt_id s).div_const K).sub_const 1)
    simpa only [phi, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using hh.deriv
  let psi := phi ∘ D.aF
  have hscalar : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF :=
    D.atH
  have aad : Qh (𝓡 n) 𝓘(ℝ, ℝ) 1 psi :=
    (jw.contMDiff.comp hscalar).of_le (by simp)
  have hchain (x : M) (v : Qb (𝓡 n) x) :
      mvfderiv (𝓡 n) psi x v = deriv phi (D.aF x) *
        mvfderiv (𝓡 n) D.aF x v := by
    have hf := hscalar.mdifferentiable (by simp) x
    have hF := jw.differentiable (by simp) (D.aF x)
    rw [mvfderiv_comp x hF.mdifferentiableAt hf]
    simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv]
    rw [hF.hasDerivAt.hasFDerivAt.fderiv]
    change mvfderiv (𝓡 n) D.aF x v * deriv phi (D.aF x) = _
    exact mul_comm _ _
  have hbound (x : M) (v : Qb (𝓡 n) x) :
      |mvfderiv (𝓡 n) psi x v| ≤ L * g.cV x v := by
    have hn : 0 ≤ g.cV x v := Real.sqrt_nonneg _
    rw [hchain, h6n]
    by_cases hx : D.aF x / K - 1 ∈ Icc (0 : ℝ) 1
    · have a1i : K ≤ D.aF x := by
        have := (le_div_iff₀ hK).mp (show 1 ≤ D.aF x / K by linarith [hx.1])
        simpa using this
      have bn4 : D.aF x ≤ 2 * K :=
        (div_le_iff₀ hK).mp (by linarith [hx.2])
      have hR : 0 ≤ D.aF x := hK.le.trans a1i
      have hunit : |mvfderiv (𝓡 n) D.aF x v| ≤
          B * D.aF x ^ (3 / 2 : ℝ) * g.cV x v := by
        by_cases hv : v = 0
        · subst v
          simp [RiemannianMetric.cV]
        have hp : 0 < g.cV x v := Real.sqrt_pos.mpr (g.pos x v hv)
        have hsq : g.cV x v ^ 2 = g.inner x v v :=
          Real.sq_sqrt (g.pos x v hv).le
        have hu : g.inner x ((g.cV x v)⁻¹ • v)
            ((g.cV x v)⁻¹ • v) = 1 := by
          simp only [map_smul, smul_apply, smul_eq_mul]
          rw [← hsq]
          field_simp
        have hh := oR x a1i ((g.cV x v)⁻¹ • v) hu
        simp only [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp)] at hh
        have hm := mul_le_mul_of_nonneg_left hh hp.le
        simpa only [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_comm] using hm
      rw [abs_mul, abs_div, abs_of_pos hK]
      calc
        _ ≤ (C / K) * (B * D.aF x ^ (3 / 2 : ℝ) * g.cV x v) :=
          mul_le_mul (div_le_div_of_nonneg_right (bpU _) hK.le) hunit
            (abs_nonneg _) (by positivity)
        _ ≤ L * g.cV x v := by
          dsimp [L]
          have hr := Real.rpow_le_rpow hR bn4 (by norm_num : (0 : ℝ) ≤ 3 / 2)
          nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hB.le)
            (show 0 ≤ C / K * g.cV x v by positivity)]
    · rw [hzero hx]
      simp only [zero_div, zero_mul, abs_zero]
      positivity
  intro x y hx hy
  have hpx : psi x = 1 := Real.smoothTransition.one_of_one_le (by
    have := (le_div_iff₀ hK).mpr hx
    linarith)
  have hpy : psi y = 0 := Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hK).mpr hy))
  let Ln : ℝ≥0 := ⟨L, hL.le⟩
  have hd := g.dxK aad (K := Ln) hL hbound x y
  rw [hpx, hpy] at hd
  have hLn : (Ln : ℝ≥0∞) = ENNReal.ofReal L := ENNReal.ofReal_coe_nnreal.symm
  rw [hLn] at hd
  have he : (1 : ℝ≥0∞) ≤ ENNReal.ofReal L * g.edist x y := by
    simpa only [edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one,
      NNReal.coe_mk] using hd
  calc
    ENNReal.ofReal L⁻¹ = (ENNReal.ofReal L)⁻¹ * 1 := by
      rw [ENNReal.ofReal_inv_of_pos hL, mul_one]
    _ ≤ (ENNReal.ofReal L)⁻¹ * (ENNReal.ofReal L * g.edist x y) :=
      mul_le_mul_right he _
    _ = g.edist x y := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem pOZ (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qm K) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      ∀ s : aZ, ∀ t : ℝ, b < t → t < 1 →
        horn.parameterization (s, t) ∉ K := by
  let A : Set (aZ × Set.Ico (0 : ℝ) 1) :=
    {z | horn.parameterization (z.1, (z.2 : ℝ)) ∈ K}
  have hA : Qm A := horn.proper K hK
  by_cases hne : A.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hA.exists_isMaxOn hne
      (continuous_subtype_val.comp continuous_snd).continuousOn
    refine ⟨z.2, z.2.property.1, z.2.property.2, ?_⟩
    intro s t hzt ht hx
    have hmem : (s, ⟨t, ⟨z.2.property.1.trans hzt.le, ht⟩⟩) ∈ A := hx
    exact (not_le_of_gt hzt) (hmax hmem)
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    intro s t ht ht1 hx
    exact hne ⟨(s, ⟨t, ⟨ht.le, ht1⟩⟩), hx⟩
theorem xRK (horn : apt E epsilon)
    (b : ℝ) (hb : b < 1)
    (K : Set (E.extended.slice T).carrier) (hK : Qm K) :
    ¬ horn.parameterization '' (Set.univ ×ˢ Set.Ioo b 1) ⊆ K := by
  obtain ⟨c, hc0, hc1, hc⟩ := horn.pOZ K hK
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt hb hc1)
  let s : aZ := Classical.choice (inferInstance : Nonempty aZ)
  intro hsub
  exact hc s t ((le_max_right b c).trans_lt ht) ht1
    (hsub ⟨(s, t), ⟨Set.mem_univ _, (le_max_left b c).trans_lt ht, ht1⟩, rfl⟩)
end apt
namespace arM
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qn M] [Qu M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  {H : zX F T M}
theorem gIT (Q : arM H) (q : ℝ) :
    Qm {x | (Q.extension.extended.connection T).aF x ≤ q} := by
  obtain ⟨L, hL⟩ := Q.dBA
  have heq : {x | Q.arD x ≤ q} = Q.arD ⁻¹' Set.Icc L q := by
    ext x
    exact ⟨fun hx => ⟨hL x, hx⟩, fun hx => hx.2⟩
  rw [← Q.bcI, heq]
  exact Q.fYN _ isCompact_Icc
end arM
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
namespace PoincareMT
namespace aEd
theorem l3Q {u : ℝ} (hu : u < 1)
    (q : aZ) (p : n6) :
    (ab6 u (chartAt (Qa ℝ (Fin 2)) q) p).PosSemidef := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let s := lFQ c p
  let t := lFR
  have heq : ab6 u c p =
      (2 * (1 - u)) • Matrix.gram ℝ s + Matrix.vecMulVec t t := by
    ext a b
    simp [ab6, vh, ada,
      s, t, Matrix.gram, Matrix.vecMulVec]
    rfl
  rw [heq]
  exact (Matrix.PosSemidef.smul (Matrix.posSemidef_gram ℝ s) (by positivity)).add
    (by simpa using Matrix.posSemidef_vecMulVec_self_star t)
theorem jKs {u : ℝ} (hu : u < 1)
    (q : aZ) (p : n6)
    {r : ℕ} (A : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP u (chartAt (Qa ℝ (Fin 2)) q) p A := by
  apply lFS
  exact (l3Q hu q p).posDef_iff_det_ne_zero.mpr
    (fSJ hu q p)
theorem dDj {u : ℝ} (hu : u < 1)
    (B : abl) (z : e8) {k l : ℕ} (hkl : k ≤ l) :
    ah1 u B k z ≤ ah1 u B l z := by
  unfold ah1
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hkl 1))
    (fun i _ _ => jKs hu z.1 _ _)
theorem bC8 {epsilon delta : ℝ} (he : 0 < epsilon)
    (hed : epsilon ≤ delta) :
    Set.Ioo (-delta⁻¹) delta⁻¹ ⊆ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ := by
  have hInv : delta⁻¹ ≤ epsilon⁻¹ := (inv_le_inv₀ (he.trans_le hed) he).2 hed
  exact Set.Ioo_subset_Ioo (neg_le_neg hInv) hInv
theorem imW {epsilon delta : ℝ}
    {I : Set ℝ} {B : ℝ → abl}
    (he : 0 < epsilon) (hed : epsilon ≤ delta) (hI : ∀ u ∈ I, u < 1)
    (hB : aiP epsilon I B) :
    aiP delta I B := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := hB
  refine ⟨?_, bound, hbound.trans_le (pow_le_pow_left₀ he.le hed 2), ?_⟩
  · intro u hu q a b
    exact (hsmooth u hu q a b).mono
      (Set.prod_mono subset_rfl (bC8 he hed))
  · intro u hu z hz
    exact (dDj (hI u hu) (B u) z
      (Nat.floor_mono ((inv_le_inv₀ (he.trans_le hed) he).2 hed))).trans
      (nQ u hu z (bC8 he hed hz))
end aEd
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
theorem aO.xZu
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n))
    (qO : ∀ r : ℕ, r ≤ 4 → ∀ a c : Fin n,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aiq i).laplacian (aiq i).aF x) l
      (𝓝 (D.laplacian D.aF x)) := by
  obtain ⟨d7, aMg, _⟩ :=
    RiemannianMetric.em9 x b
      (fun r hr => qO r (by omega))
  obtain ⟨fO, kJ⟩ :=
    aEd.xZv aiq D b x qO
  exact aO.xZw aiq D x
    (fun i => contMDiffAt_iff_contDiffAt.mp ((aiq i).atH x))
    (contMDiffAt_iff_contDiffAt.mp (D.atH x))
    d7 aMg fO kJ
def RiemannianMetric.a6Y
    {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n))
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n))) :
    (r : Fin 5) → Fin n → Fin n →
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val => Qa ℝ (Fin n)) ℝ :=
  fun r i j => iteratedFDeriv ℝ r.val (fun y => g.inner y (b i) (b j)) x
theorem aO.jVR
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) (x : Qa ℝ (Fin n))
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n))) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : RiemannianMetric n (Qa ℝ (Fin n))) (D' : aO h),
      (∀ r : ℕ, r ≤ 4 → ∀ i j : Fin n,
        ‖iteratedFDeriv ℝ r (fun y => h.inner y (b i) (b j)) x -
          iteratedFDeriv ℝ r (fun y => g.inner y (b i) (b j)) x‖ < δ) →
      |D'.laplacian D'.aF x - D.laplacian D.aF x| < α := by
  classical
  let Data := (h : RiemannianMetric n (Qa ℝ (Fin n))) × aO h
  let J := fun p : Data => p.1.a6Y x b
  let L := Filter.comap J (𝓝 (g.a6Y x b))
  have hJ : Tendsto J L (𝓝 (g.a6Y x b)) := tendsto_comap
  have qO (r : ℕ) (hr : r ≤ 4) (i j : Fin n) :
      Tendsto (fun p : Data => iteratedFDeriv ℝ r
        (fun y => p.1.inner y (b i) (b j)) x) L
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b i) (b j)) x)) := by
    let k : Fin 5 := ⟨r, by omega⟩
    exact ((continuous_apply j).tendsto _).comp
      (((continuous_apply i).tendsto _).comp
        (((continuous_apply k).tendsto _).comp hJ))
  have hF := aO.xZu
    (fun p : Data => p.2) D b x qO
  obtain ⟨δ, hδ, hbound⟩ := (Metric.nhds_basis_ball.comap J).mem_iff.mp
    (hF (Metric.ball_mem_nhds (D.laplacian D.aF x) hα))
  refine ⟨δ, hδ, ?_⟩
  intro h D' hj
  have lZ : J ⟨h, D'⟩ ∈ Metric.ball (g.a6Y x b) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro r
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro j
    simpa only [dist_eq_norm, J, RiemannianMetric.a6Y] using
      hj r.val (by omega) i j
  simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hbound lZ
end PoincareMT
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT
theorem uO.pTT
    (F : uO.{u}) {a b ε : ℝ} (hab : a = b)
    (f : e8 → (F.slice a).carrier)
    (g : e8 → (F.slice b).carrier)
    (heq : ∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
      (⟨a, f z⟩ : F.point) = ⟨b, g z⟩)
    (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v w : aiK z) :
    oP (F.metric a) f z v w =
      oP (F.metric b) g z v w := by
  subst b
  have hlocal : f =ᶠ[𝓝 z] g := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show z ∈ (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ : Set e8) from
        ⟨mem_univ _, hz⟩)] with y hy
    exact eq_of_heq (Sigma.mk.inj (heq y hy.2)).2
  simp only [oP,
    hlocal.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3)]
  erw [hlocal.self_of_nhds]
namespace abI
variable {F : uO.{u}} {C C' : l5.{u}}
  {a q b Q ε : ℝ} {I J : Set ℝ} {U : Set C.carrier} {V : Set C'.carrier}
theorem l5W (e : abI F C a q I U)
    (hU : IsOpen U) {f : e8 → C.carrier}
    (hf : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (hmap : MapsTo f (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) U)
    (s : ℝ) (hs : s ∈ I) (z : e8)
    (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (v w : aiK z) :
    avJ e f s z v w =
      q * oP (F.metric (a + s / q)) (e.forward s hs ∘ f) z v w := by
  have hzf : z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ := ⟨mem_univ _, hz⟩
  have he := ((e.aa6 s hs).contMDiffAt
    (hU.mem_nhds (hmap hzf))).mdifferentiableAt (by simp)
  have hfd := (hf.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hzf)).mdifferentiableAt (by simp)
  simp only [avJ, dif_pos hs, abL,
    oP, mfderiv_comp z he hfd, ContinuousLinearMap.comp_apply,
    Function.comp_apply]
theorem x5L
    (e : abI F C a q I U)
    (d : abI F C' b Q J V)
    (hU : IsOpen U) (hV : IsOpen V)
    {f : e8 → C.carrier} {g : e8 → C'.carrier}
    (hf : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (hg : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (aEP : MapsTo f (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) U)
    (aQG : MapsTo g (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) V)
    {s r : ℝ} (hs : s ∈ I) (hr : r ∈ J) (htime : a + s / q = b + r / Q)
    (hpoint : ∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
      e.aaF s hs (f z) = d.aaF r hr (g z))
    (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v w : aiK z) :
    avJ e f s z v w =
      q / Q * avJ d g r z v w := by
  rw [e.l5W hU hf aEP s hs z hz,
    d.l5W hV hg aQG r hr z hz,
    F.pTT htime (e.forward s hs ∘ f)
      (d.forward r hr ∘ g) hpoint z hz]
  field_simp [d.iO.ne']
end abI
end PoincareMT
end
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem l5N (m : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧
      ∀ {M : Type u} [Qc M] [Qd E M] [Qe (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (N : d9 g),
        N.epsilon ≤ 1 → m ≤ ⌊N.epsilon⁻¹⌋₊ →
        ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            ((aZW N).c7 (aku N z.1 z.2)) 0‖ ≤ Z := by
  obtain ⟨Z, hZ, hbound⟩ := peM.{u} m
  refine ⟨Z, hZ, ?_⟩
  intro M _ _ _ g N _hε hm z hz j hj
  simpa only [RiemannianMetric.gn3] using
    hbound N j hj (hj.trans hm) z hz
theorem x6i (v : E) :
    asv 0 v v ≤ 2 * ‖v‖ ^ 2 := by
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v)
    dcO
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul] at hsplit
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  rw [gER]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  nlinarith [sq_nonneg (ahr v)]
theorem pTA
    {M : Type u} [Qc M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    (hε : N.epsilon ≤ 1 / 200) (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
        (aZW N).c7 (aku N z.1 z.2) 0 v v ∧
      (aZW N).c7 (aku N z.1 z.2) 0 v v ≤
        3 * ‖v‖ ^ 2 := by
  let B : abl := fun z v w => byE N z v w
  have horder : 2 ≤ ⌊N.epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    have h : (2 : ℝ) * N.epsilon ≤ 1 := by linarith
    rw [inv_eq_one_div]
    exact (le_div_iff₀ N.epsilon_pos).2 h
  have zL := (in8 N.epsilon_pos
    (show acF N.epsilon 0 B from N.aj0.close) horder z hz).1
  have hvalue := (aVP B z.1 z.2 0).le_opNorm₂ v v
  rw [Real.norm_eq_abs] at hvalue
  have cQ := mul_le_mul_of_nonneg_right zL (sq_nonneg ‖v‖)
  have hdiff : |amj B z.1 z.2 0 v v - asv 0 v v| ≤
      18 * N.epsilon * ‖v‖ ^ 2 := by
    have heq := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v)
      (congrFun (dDw B z.1 z.2) 0)
    change amj B z.1 z.2 0 v v - asv 0 v v =
      aVP B z.1 z.2 0 v v at heq
    rw [heq]
    exact hvalue.trans (by nlinarith only [cQ])
  rw [evk N z.1 z.2 (bmU N hz)]
  have hlo := fTf v
  have hhi := x6i v
  have aEn := mul_le_mul_of_nonneg_right hε (sq_nonneg ‖v‖)
  obtain ⟨hl, hu⟩ := abs_le.mp hdiff
  constructor <;> dsimp only [B] at hl hu <;> nlinarith
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
noncomputable section
namespace PoincareMT
namespace aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a s T K : ℝ} (F : bY n M (Ico a T))
theorem gI6 (has : a ≤ s) (hsT : s < T)
    (hK : 0 ≤ K) (x : M)
    (hRm : ∀ t ∈ Ico s T, (F.connection t).iQ x ≤ K)
    (v : Qb (𝓡 n) x) {t : ℝ} (ht : t ∈ Ico s T) :
    Real.exp (-2 * (n : ℝ) * K * (T - s)) * (F.metric s).inner x v v ≤
        (F.metric t).inner x v v ∧
      (F.metric t).inner x v v ≤
        Real.exp (2 * (n : ℝ) * K * (T - s)) * (F.metric s).inner x v v := by
  have h := jAY F ⟨has, hsT⟩
    ⟨has.trans ht.1, ht.2⟩ ht.1 hK x
    (fun τ hτ => hRm τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩) v
  have hq : 0 ≤ (F.metric s).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((F.metric s).pos x v hv).le
  have hc : 0 ≤ 2 * (n : ℝ) * K := by positivity
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hq) h.1
    nlinarith [mul_le_mul_of_nonneg_left ht.2.le hc]
  · apply le_trans h.2 (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hq)
    nlinarith [mul_le_mul_of_nonneg_left ht.2.le hc]
theorem jWl (has : a ≤ s) (hsT : s < T)
    (hK : 0 ≤ K) (x : M)
    (hRm : ∀ t ∈ Ico s T, (F.connection t).iQ x ≤ K)
    (v : Qb (𝓡 n) x) :
    ∃ l : ℝ, Tendsto (fun t => (F.metric t).inner x v v) (𝓝[<] T) (𝓝 l) ∧
      Real.exp (-2 * (n : ℝ) * K * (T - s)) * (F.metric s).inner x v v ≤ l := by
  let q : ℝ → ℝ := fun t => (F.metric t).inner x v v
  let B := Real.exp (2 * (n : ℝ) * K * (T - s)) * q s
  have hq (t : ℝ) : 0 ≤ q t := by
    by_cases hv : v = 0
    · simp [q, hv]
    · exact ((F.metric t).pos x v hv).le
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (hq s)
  let L : ℝ≥0 := ⟨2 * (n : ℝ) * K * B, by positivity⟩
  have hbound (t : ℝ) (ht : t ∈ Ico s T) :
      ‖-2 * (F.connection t).e4 x v v‖₊ ≤ L := by
    change |(-2 : ℝ) * (F.connection t).e4 x v v| ≤ 2 * (n : ℝ) * K * B
    rw [abs_mul]
    norm_num only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have h := cz7 (F.connection t) x v
    have j4 := (gI6 F has hsT hK x hRm v ht).2
    have kq := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hRm t ht) (Nat.cast_nonneg n)) (hq t)
    have htime := mul_le_mul_of_nonneg_left j4
      (mul_nonneg (Nat.cast_nonneg n) hK)
    dsimp only [B, q] at *
    nlinarith
  have hderiv (t : ℝ) (ht : t ∈ Ico s T) :
      HasDerivWithinAt q (-2 * (F.connection t).e4 x v v) (Ico s T) t :=
    (F.equation t ⟨has.trans ht.1, ht.2⟩ x v v).mono
      (fun _ hτ => ⟨has.trans hτ.1, hτ.2⟩)
  have zO : LipschitzOnWith L q (Ico s T) :=
    (convex_Ico s T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hderiv hbound
  obtain ⟨qbar, hYF, heq⟩ := zO.extend_real
  have abE : Tendsto q (𝓝[<] T) (𝓝 (qbar T)) :=
    (hYF.continuous.tendsto T).mono_left nhdsWithin_le_nhds |>.congr'
      (by filter_upwards [Ico_mem_nhdsLT hsT] with t ht using (heq ht).symm)
  refine ⟨qbar T, abE, le_of_tendsto_of_tendsto tendsto_const_nhds abE ?_⟩
  filter_upwards [Ico_mem_nhdsLT hsT] with t ht
  exact (gI6 F has hsT hK x hRm v ht).1
theorem jWm (has : a ≤ s) (hsT : s < T)
    (hK : 0 ≤ K) (x : M)
    (hRm : ∀ t ∈ Ico s T, (F.connection t).iQ x ≤ K)
    (v w : Qb (𝓡 n) x) :
    ∃ l : ℝ, Tendsto (fun t => (F.metric t).inner x v w) (𝓝[<] T) (𝓝 l) := by
  obtain ⟨xZR, hadd, _⟩ := jWl F has hsT hK x hRm (v + w)
  obtain ⟨lv, hv, _⟩ := jWl F has hsT hK x hRm v
  obtain ⟨lw, hw, _⟩ := jWl F has hsT hK x hRm w
  refine ⟨(xZR - lv - lw) / 2, ?_⟩
  convert ((hadd.sub hv).sub hw).div_const 2 using 1
  ext t
  simp only [map_add, add_apply]
  rw [(F.metric t).symm x w v]
  ring
end aaH
namespace zX
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qn M] [Qu M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem jWm (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v w : Qb (𝓡 3) x) :
    ∃ l : ℝ, Tendsto (fun t => (H.reference.flow.metric t).inner x v w)
      (𝓝[<] T) (𝓝 l) := by
  obtain ⟨s, K, U, hs, hsT, hK, _, hxU, _, hbound⟩ :=
    H.l4C g9 hx
  exact aaH.jWm H.reference.flow hs.le hsT hK.le x
    (fun t ht => hbound t ht x hxU) v w
theorem xZS (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v : Qb (𝓡 3) x) (hv : v ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun t => (H.reference.flow.metric t).inner x v v)
      (𝓝[<] T) (𝓝 l) := by
  obtain ⟨s, K, U, hs, hsT, hK, _, hxU, _, hbound⟩ :=
    H.l4C g9 hx
  obtain ⟨l, hl, jG⟩ := aaH.jWl H.reference.flow
    hs.le hsT hK.le x (fun t ht => hbound t ht x hxU) v
  exact ⟨l, lt_of_lt_of_le (mul_pos (Real.exp_pos _)
    ((H.reference.flow.metric s).pos x v hv)) jG, hl⟩
noncomputable def exR (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v w : Qb (𝓡 3) x) : ℝ :=
  Classical.choose (H.jWm g9 hx v w)
theorem eVO (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v w : Qb (𝓡 3) x) :
    Tendsto (fun t => (H.reference.flow.metric t).inner x v w) (𝓝[<] T)
      (𝓝 (H.exR g9 hx v w)) :=
  Classical.choose_spec (H.jWm g9 hx v w)
theorem pRT (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (u v w : Qb (𝓡 3) x) :
    H.exR g9 hx (u + v) w =
      H.exR g9 hx u w + H.exR g9 hx v w := by
  apply tendsto_nhds_unique (H.eVO g9 hx (u + v) w)
  simpa only [map_add, add_apply] using
    (H.eVO g9 hx u w).add
      (H.eVO g9 hx v w)
theorem pRU (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (c : ℝ) (v w : Qb (𝓡 3) x) :
    H.exR g9 hx (c • v) w =
      c * H.exR g9 hx v w := by
  apply tendsto_nhds_unique (H.eVO g9 hx (c • v) w)
  simpa only [map_smul, smul_apply, smul_eq_mul] using
    (H.eVO g9 hx v w).const_mul c
theorem gI7 (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v w : Qb (𝓡 3) x) :
    H.exR g9 hx v w = H.exR g9 hx w v := by
  apply tendsto_nhds_unique (H.eVO g9 hx v w)
  simpa only [(H.reference.flow.metric _).symm x w v] using
    H.eVO g9 hx w v
noncomputable def cvf (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV) :
    Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) x →L[ℝ] ℝ := by
  letI : Ql (Qb (𝓡 3) x) :=
    inferInstanceAs (Ql (Qa ℝ (Fin 3)))
  letI : Qw ℝ (Qb (𝓡 3) x) :=
    inferInstanceAs (Qw ℝ (Qa ℝ (Fin 3)))
  letI : FiniteDimensional ℝ (Qb (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin 3)))
  exact LinearMap.toContinuousLinearMap {
    toFun := fun v => LinearMap.toContinuousLinearMap {
      toFun := fun w => H.exR g9 hx v w
      map_add' := fun u w => by
        rw [H.gI7 g9 hx v (u + w),
          H.pRT,
          H.gI7 g9 hx u v,
          H.gI7 g9 hx w v]
      map_smul' := fun c w => by
        rw [H.gI7 g9 hx v (c • w),
          H.pRU,
          H.gI7 g9 hx w v]
        rfl }
    map_add' := fun u v => by
      apply ContinuousLinearMap.ext
      intro w
      exact H.pRT g9 hx u v w
    map_smul' := fun c v => by
      apply ContinuousLinearMap.ext
      intro w
      exact H.pRU g9 hx c v w }
theorem xZT (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v w : Qb (𝓡 3) x) :
    H.cvf g9 hx v w = H.cvf g9 hx w v :=
  H.gI7 g9 hx v w
theorem xZU (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v : Qb (𝓡 3) x) (hv : v ≠ 0) :
    0 < H.cvf g9 hx v v := by
  obtain ⟨l, hl, abE⟩ := H.xZS g9 hx v hv
  change 0 < H.exR g9 hx v v
  rw [tendsto_nhds_unique (H.eVO g9 hx v v) abE]
  exact hl
theorem jWn (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    (v w : Qb (𝓡 3) x) :
    Tendsto (fun t => (H.reference.flow.metric t).inner x v w) (𝓝[<] T)
      (𝓝 (H.cvf g9 hx v w)) :=
  H.eVO g9 hx v w
theorem xZV (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV)
    {s K : ℝ} (hs : H.reference.kQ ≤ s) (hsT : s < T) (hK : 0 ≤ K)
    (hRm : ∀ t ∈ Ico s T, (H.reference.flow.connection t).iQ x ≤ K)
    (v : Qb (𝓡 3) x) :
    Real.exp (-2 * (3 : ℝ) * K * (T - s)) * (H.reference.flow.metric s).inner x v v ≤
        H.cvf g9 hx v v ∧
      H.cvf g9 hx v v ≤
        Real.exp (2 * (3 : ℝ) * K * (T - s)) *
          (H.reference.flow.metric s).inner x v v := by
  have abE := H.jWn g9 hx v v
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds abE
    filter_upwards [Ico_mem_nhdsLT hsT] with t ht
    exact (aaH.gI6
      H.reference.flow hs hsT hK x hRm v ht).1
  · apply le_of_tendsto abE
    filter_upwards [Ico_mem_nhdsLT hsT] with t ht
    exact (aaH.gI6
      H.reference.flow hs hsT hK x hRm v ht).2
theorem xZW (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV) :
    Tendsto (fun t => (H.reference.flow.metric t).inner x) (𝓝[<] T)
      (𝓝 (H.cvf g9 hx)) := by
  let : Ql (Qb (𝓡 3) x) :=
    inferInstanceAs (Ql (Qa ℝ (Fin 3)))
  let : Qw ℝ (Qb (𝓡 3) x) :=
    inferInstanceAs (Qw ℝ (Qa ℝ (Fin 3)))
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin 3)))
  let G : ℝ → Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) x →L[ℝ] ℝ :=
    fun t => if t < T then (H.reference.flow.metric t).inner x
      else H.cvf g9 hx
  have hG : ContinuousWithinAt G (Iio T) T := by
    apply continuousWithinAt_clm_apply.mpr
    intro v
    apply continuousWithinAt_clm_apply.mpr
    intro w
    change Tendsto (fun t => G t v w) (𝓝[<] T) (𝓝 (G T v w))
    have hGT : G T = H.cvf g9 hx := by simp [G]
    rw [hGT]
    apply (H.jWn g9 hx v w).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [G, mem_Iio.mp ht, ↓reduceIte]
  have hGT : G T = H.cvf g9 hx := by simp [G]
  rw [ContinuousWithinAt, hGT] at hG
  apply hG.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [G, mem_Iio.mp ht, ↓reduceIte]
end zX
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
set_option backward.isDefEq.respectTransparency false in
theorem jQx (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) {x : cZ}
    (hx : x ∈ bjs e (L + 1)) :
    (mfderiv (𝓡 3) (𝓡 3) (dc5 e hL i) x).IsInvertible := by
  have hbij := g.aXJ (dEC e hL) x
    (fun u v => (lQq e hL i hx u v).symm)
  let A : cZ →L[ℝ] cZ :=
    mfderiv (𝓡 3) (𝓡 3) (dc5 e hL i) x
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
theorem w0r (D : aO g)
    (e : ahQ g) {L : ℝ} (hL : 1 < L)
    (D' : aO (dEC e hL)) (i : Bool) (k : ℕ)
    {x : cZ} (hx : x ∈ bjs e (L + 1)) :
    D.aah k x =
      D'.aah k (dc5 e hL i x) :=
  D.ckG D'
    (bMA e (show 0 ≤ L + 1 by linarith))
    (jQy e hL i)
    (fun _ hy => jQx e hL i hy)
    (fun _ hy u v => lQq e hL i hy u v) k hx
theorem w0s (D : aO g)
    (e : ahQ g) (k : ℕ) {C : ℝ}
    (hC : ∀ x : cZ, D.aah k x ≤ C)
    {L : ℝ} (hL : 1 < L) (D' : aO (dEC e hL))
    (q : bJv e hL) : D'.aah k q ≤ C := by
  obtain ⟨i, x, hx, rfl⟩ := pwU e hL q
  rw [← w0r D e hL D' i k hx]
  exact hC x
theorem lQr (g0 : k5)
    (E0 : aHV g0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 < L)
      (D : aO (dEC g0.s9 hL))
      (q : bJv g0.s9 hL), D.aah k q ≤ C := by
  obtain ⟨C, hC, hbound⟩ := E0.fUt k
  exact ⟨C, hC, fun _ hL D q =>
    w0s g0.connection g0.s9 k hbound hL D q⟩
theorem w0p (g0 : k5)
    (E0 : aHV g0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : ℝ) (hL : 1 < L)
      (D : aO (dEC g0.s9 hL))
      (q : bJv g0.s9 hL), D.iQ q ≤ B := by
  obtain ⟨C, hC, hbound⟩ := lQr g0 E0 0
  refine ⟨C + 1, by linarith, ?_⟩
  intro L hL D q
  rw [← D.aXU]
  exact (hbound L hL D q).trans (by linarith)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem lOg
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) {u : N → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (f x)) :
    D.laplacian (u ∘ f) x = D'.laplacian u (f x) / Q := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hb := g.aXJ (M13.ado h Q hQ) y
      (fun a b => (d7 y hy a b).symm)
    let : FiniteDimensional ℝ (Qb (𝓡 n) y) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) y
    let : FiniteDimensional ℝ (Qb (𝓡 n) (f y)) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : N → Type _) (f y)
    exact ⟨(LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f y).toLinearMap
      hb).toContinuousLinearEquiv, rfl⟩
  have hm : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g.inner y a b = (M13.ado h Q hQ).inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact d7 y hy
  have ab7 := D.b89 (M13.aol D' Q hQ)
    ((hf x hx).contMDiffAt (hU.mem_nhds hx)) hinv hm hu
  exact ab7.trans (M13.wRR D' hQ hu)
variable [T2Space N]
theorem wRV
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.laplacian D.aF x = D'.laplacian D'.aF (f x) / Q ^ 2 := by
  have heq : D.aF =ᶠ[𝓝 x]
      (fun y => Q⁻¹ * D'.aF (f y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa only [div_eq_mul_inv, mul_comm] using
      D.dEn D' hQ hU hf d7 hy
  rw [D.aUf heq, D.beZ]
  have ab7 := D.lOg D' hQ hU hf d7 hx
    (nD.atH D' (f x))
  change Q⁻¹ * D.laplacian (D'.aF ∘ f) x = _
  rw [ab7]
  field_simp [hQ.ne']
theorem fU7
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.laplacian D.aF x + 2 * D.z6 x =
      (D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x)) / Q ^ 2 := by
  rw [D.wRV D' hQ hU hf d7 hx,
    D.wRS D' hQ hU hf d7 hx]
  ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N] [T2Space N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem wRL
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) D.aF x v =
      mvfderiv (𝓡 n) D'.aF (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) / Q := by
  have heq : D.aF =ᶠ[𝓝 x]
      (fun y => Q⁻¹ * D'.aF (f y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa only [div_eq_mul_inv, mul_comm] using
      D.dEn D' hQ hU hf d7 hy
  have hd : mvfderiv (𝓡 n) D.aF x =
      mvfderiv (𝓡 n) (fun y => Q⁻¹ * D'.aF (f y)) x :=
    heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
  rw [hd, bsq]
  have hcomp := mvfderiv_comp x
    ((nD.atH D').mdifferentiableAt (by simp))
    (((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [show (fun y => D'.aF (f y)) = D'.aF ∘ f from rfl,
    hcomp]
  change Q⁻¹ * _ = _ / Q
  rw [div_eq_mul_inv, mul_comm]
  rfl
theorem wRM
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    mfderiv (𝓡 n) (𝓡 n) f x (D.gradient D.aF x) =
      (Q ^ 2)⁻¹ • D'.gradient D'.aF (f x) := by
  have hbij := g.aXJ (M13.ado h Q hQ) x
    (fun u v => (d7 x hx u v).symm)
  apply (h.akx (f x)).injective
  ext w
  obtain ⟨v, rfl⟩ := hbij.2 w
  have hm := d7 x hx (D.gradient D.aF x) v
  rw [D.aha,
    D.wRL D' hQ hU hf d7 hx] at hm
  simp only [map_smul, smul_apply, smul_eq_mul, D'.aha]
  field_simp [hQ.ne'] at hm ⊢
  nlinarith
end PoincareMT.aO
namespace PoincareMT
theorem gFJ
    {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qd (Qa ℝ (Fin 3)) N]
    [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N] [T2Space N]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 3) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u)
        (mfderiv (𝓡 3) (𝓡 3) f y v))
    {x : M} (hx : x ∈ U) :
    aje g D x = aje h D' (f x) / Q ^ (3 / 2 : ℝ) := by
  rw [dEm, dEm]
  have hnorm : g.cV x (D.gradient D.aF x) =
      Real.sqrt Q * h.cV (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x (D.gradient D.aF x)) := by
    unfold RiemannianMetric.cV
    rw [d7 x hx, Real.sqrt_mul hQ.le]
  rw [hnorm, D.wRM
    D' hQ hU hf d7 hx]
  have hsmul : h.cV (f x) ((Q ^ 2)⁻¹ • D'.gradient D'.aF (f x)) =
      (Q ^ 2)⁻¹ * h.cV (f x) (D'.gradient D'.aF (f x)) := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    change ‖(Q ^ 2)⁻¹ • D'.gradient D'.aF (f x)‖ =
      (Q ^ 2)⁻¹ * ‖D'.gradient D'.aF (f x)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ckh : Q ^ (3 / 2 : ℝ) = Q * Real.sqrt Q := by
    calc
      Q ^ (3 / 2 : ℝ) = Q ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = Q * Real.sqrt Q := by rw [Real.rpow_add hQ, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hsmul, ckh]
  field_simp [hQ.ne', (Real.sqrt_pos.mpr hQ).ne']
  ring_nf
  rw [Real.sq_sqrt hQ.le]
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
open M04
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wRr
    (D : aO g) (x : M) (u v : Qb (𝓡 n) x) :
    -D.iQ x * aj1 g x u v ≤ D.jW x u v u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply lMO D x (LinearMap.id :
    Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x) Function.surjective_id
  intro p q hp hq hpq
  have hpp : g.inner x p p = 1 := by
    change inner ℝ p p = 1
    rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : g.inner x q q = 1 := by
    change inner ℝ q q = 1
    rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hpq' : g.inner x p q = 0 := hpq
  have hN : g.acp D.wX x = D.iQ x :=
    D.aXU x
  have hsq := dMZ g
    (isSmoothCovariantTensor_riemannEvaluation D) x ![p, q, p, q]
  simp only [aO.wX, hN, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hpp, hqq, mul_one] at hsq
  have nW := (abs_le.mp (abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _))).1
  simpa only [LinearMap.id_apply, aj1, hpp, hqq, hpq', one_mul,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_one] using nW
theorem ptC
    (D : aO g) (x : M) (u v : Qb (𝓡 n) x)
    (acN : 0 < aj1 g x u v) :
    -D.iQ x ≤ D.jW x u v u v / aj1 g x u v :=
  (le_div_iff₀ acN).mpr (wRr D x u v)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def dc0 (e : ahQ g) (L : ℝ)
    (x : cZ) : ℝ :=
  Real.smoothTransition (ax0 e x - L)
theorem lOT (e : ahQ g) (L : ℝ) :
    Qi ℝ ∞ (dc0 e L) :=
  Real.smoothTransition.contDiff.comp
    ((contMDiff_iff_contDiff.mp (dpU e)).sub contDiff_const)
theorem puN (e : ahQ g) (L : ℝ)
    (x : cZ) : dc0 e L x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
noncomputable def flY (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (L : ℝ) (x : cZ) :=
  (1 - dc0 e L x) • h.jd x +
    dc0 e L x • g.jd x
theorem wUg (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (L : ℝ) :
    Qi ℝ ∞ (flY e h L) :=
  ((contDiff_const.sub (lOT e L)).smul
    (show ContDiff ℝ ∞ h.jd from
      contDiff_iff_contDiffAt.mpr h.afL)).add
    ((lOT e L).smul
      (show ContDiff ℝ ∞ g.jd from
        contDiff_iff_contDiffAt.mpr g.afL))
theorem wUh (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (L : ℝ) (x u v : cZ) :
    flY e h L x u v = flY e h L x v u := by
  change (1 - dc0 e L x) * h.inner x u v +
    dc0 e L x * g.inner x u v = _
  rw [h.symm x u v, g.symm x u v]
  rfl
theorem wUi (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (L : ℝ) (x v : cZ)
    (hv : v ≠ 0) : 0 < flY e h L x v v := by
  have hr := puN e L x
  have hh := h.pos x v hv
  have hg := g.pos x v hv
  change 0 < (1 - dc0 e L x) * h.inner x v v +
    dc0 e L x * g.inner x v v
  rcases lt_or_eq_of_le hr.2 with hlt | heq
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hh)
      (mul_nonneg hr.1 hg.le)
  · rw [heq]
    simpa using hg
noncomputable def dc1 (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (L : ℝ) :
    RiemannianMetric 3 cZ :=
  RiemannianMetric.cyF (flY e h L)
    (wUg e h L) (wUh e h L)
    (wUi e h L)
theorem puO (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (L : ℝ) :
    (dc1 e h L).jd = flY e h L := rfl
theorem wUj (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {L : ℝ} {x : cZ}
    (hx : ax0 e x ≤ L) :
    (dc1 e h L).jd x = h.jd x := by
  simp only [puO, flY, dc0,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), sub_zero, one_smul,
    zero_smul, add_zero]
theorem wUk (e : ahQ g)
    (h : RiemannianMetric 3 cZ) {L : ℝ} {x : cZ}
    (hx : L + 1 ≤ ax0 e x) :
    (dc1 e h L).jd x = g.jd x := by
  simp only [puO, flY, dc0,
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ ax0 e x - L),
    sub_self, zero_smul, one_smul, zero_add]
theorem wUl (e : ahQ g)
    (h : RiemannianMetric 3 cZ) (L : ℝ)
    (f : cZ → cZ) (x : cZ) :
    (dc1 e h L).c7 f x =
      (1 - dc0 e L (f x)) • h.c7 f x +
        dc0 e L (f x) • g.c7 f x := by
  ext u v
  rfl
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
set_option backward.isDefEq.respectTransparency false in
theorem w17 (D : aO g)
    (e : ahQ g) (s : ℝ) {z : amy}
    (hz : 0 < z.2) (hsz : 0 < z.2 + s) (k : ℕ) :
    D.aah k (e.coordinate z) =
      D.aah k (e.coordinate (z.1, z.2 + s)) := by
  obtain ⟨U, hU, hzU, hf, d7⟩ := pxl e s hz hsz
  have hinv : ∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) (amH e s) x).IsInvertible := by
    intro x hx
    have hbij := g.aXJ g x
      (fun u v => (d7 x hx u v).symm)
    let L : cZ →L[ℝ] cZ :=
      mfderiv (𝓡 3) (𝓡 3) (amH e s) x
    change L.IsInvertible
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
  have h := D.ckG D hU hf hinv d7 k hzU
  simpa only [bPY e s hz.le] using h
theorem w16 (D : aO g)
    (e : ahQ g) (s : ℝ) {z : amy}
    (hz : 0 < z.2) (hsz : 0 < z.2 + s) :
    D.aF (e.coordinate z) =
      D.aF (e.coordinate (z.1, z.2 + s)) := by
  obtain ⟨U, hU, hzU, hf, d7⟩ := pxl e s hz hsz
  have h := D.av9 D hU hf d7 hzU
  simpa only [bPY e s hz.le] using h
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem wWQ {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (D : aO (bDk a ha hapi)) :
    D.ahW := by
  intro x u v
  by_cases hx : x = 0
  · subst x
    rw [pvP ha hapi D (by simpa only [norm_zero] using ha)]
    simp only [wWR]
    nlinarith only [real_inner_mul_inner_self_le u v]
  · have hf : 0 ≤ aSj a ‖x‖ :=
      (isF ha.le hapi (norm_pos_iff.mpr hx)).le
    have hq := wWS hapi (norm_nonneg x)
    have hp0 := jQe hapi (norm_nonneg x)
    have hp1 := lPw a ‖x‖
    have hp : 0 ≤ 1 - a5Q a ‖x‖ ^ 2 := by
      nlinarith only [mul_self_le_mul_self hp0 hp1]
    rw [pvQ ha hapi D hx]
    exact add_nonneg
      (mul_nonneg (div_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hf) hq) (by positivity))
        (sq_nonneg _))
      (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hp) (by positivity))
        (Poincare.wWT hx u v))
set_option backward.isDefEq.respectTransparency false in
theorem wWU {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (D : aO (bDk a ha hapi)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ (bDk a ha hapi).ball 0 r,
      ∀ u v : Qb (𝓡 3) x,
        aO.afl (bDk a ha hapi) x u v →
          D.oH x u v = (1 / 4 : ℝ) := by
  refine ⟨a / 2, half_pos ha, ?_⟩
  intro x hx u v huv
  rw [pvR ha hapi] at hx
  have hr : ‖x‖ < a := by
    have h := Metric.mem_ball.mp hx
    rw [dist_zero_right] at h
    linarith
  rcases huv with ⟨hu, hv, huv⟩
  change aXt a x u u = 1 at hu
  change aXt a x v v = 1 at hv
  change aXt a x u v = 0 at huv
  change D.jW x u v u v /
    (aXt a x u u * aXt a x v v - aXt a x u v ^ 2) = _
  rw [pvP ha hapi D hr, hu, hv, huv]
  norm_num
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.nD
theorem wND
    {g0 : k5} (F : ao0 g0)
    (P : kD.{0}) {T0 B : ℝ} (hT0 : T0 ∈ Ioo 0 F.lifetime)
    (hB : 0 < B) {X : Set cZ} (hX : Qm X)
    (kq : ∀ t ∈ Ico T0 F.lifetime, ∀ x ∉ X,
      (F.flow.connection t).iQ x ≤ 2 * B) :
    ∃ Omega : Set cZ, IsOpen Omega ∧ Omega.Nonempty ∧
      Qm (closure Omega) ∧ Omega ⊆ Xᶜ ∧
      ∃ v : ℝ, 0 < v ∧ ∀ t ∈ Ico T0 F.lifetime,
        ENNReal.ofReal v ≤ m7 (F.flow.metric t) Omega := by
  obtain ⟨r0, kappa, hr0, aaS, aBW⟩ :=
    pr1 F P ⟨hT0.1.le, hT0.2⟩
  obtain ⟨x, hx⟩ := nonempty_compl.mpr hX.ne_univ
  let g := F.flow.metric T0
  let : PseudoEMetricSpace cZ := g.btQ
  obtain ⟨eps, oQ, hball⟩ := EMetric.mem_nhds_iff.mp (hX.isClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨d, _, hd, jqc⟩ := ENNReal.lt_iff_exists_real_btwn.mp oQ
  have akF : 0 < d := ENNReal.ofReal_pos.mp hd
  let r := min r0 d
  have hr : 0 < r := lt_min hr0 akF
  let Omega := g.ball x r
  have aoV : IsOpen Omega := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have wOq : x ∈ Omega := by
    change g.btQ.edist x x < ENNReal.ofReal r
    rw [g.btQ.edist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have pr2 : Omega ⊆ Xᶜ := by
    intro y hy
    apply hball
    change g.btQ.edist y x < eps
    rw [g.btQ.edist_comm]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)) |>.trans jqc
  let c := Real.exp (6 * B * F.lifetime)
  have hc : 0 < c := Real.exp_pos _
  let v := kappa * r ^ 3 / c ^ 3
  have hv : 0 < v := div_pos (mul_pos aaS (pow_pos hr 3)) (pow_pos hc 3)
  refine ⟨Omega, aoV, ⟨x, wOq⟩,
    Proofs.M09.bri g (eTQ F P ⟨hT0.1.le, hT0.2⟩) x r,
    pr2, v, hv, ?_⟩
  intro t ht
  have hsub : Icc T0 t ⊆ Ico 0 F.lifetime :=
    fun s hs => ⟨hT0.1.le.trans hs.1, hs.2.trans_lt ht.2⟩
  have m5 : ∀ tau ∈ Icc T0 t, ∀ y ∈ Xᶜ, ∀ w : Qb (𝓡 3) y,
      |(F.flow.connection tau).e4 y w w| ≤ (6 * B) * (F.flow.metric tau).inner y w w := by
    intro tau kB y hy w
    have kL := kq tau ⟨kB.1, kB.2.trans_lt ht.2⟩ y hy
    have hself : 0 ≤ (F.flow.metric tau).inner y w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact ((F.flow.metric tau).pos y w hw).le
    calc
      _ ≤ (3 : ℝ) * (F.flow.connection tau).iQ y *
          (F.flow.metric tau).inner y w w := M04.cz7 _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hself
  have uj : |T0 - t| ≤ F.lifetime := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
    linarith [hT0.1, ht.2]
  have z9 := wOr F.flow
    (convex_Icc T0 t) hsub hX.isClosed.isOpen_compl aoV.measurableSet pr2
    (show 0 ≤ 6 * B by positivity) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ uj m5
  have aZq := aBW T0 ⟨hT0.1.le, le_rfl⟩ x r hr (min_le_left _ _)
  have aE4 : ENNReal.ofReal (kappa * r ^ 3) ≤
      ENNReal.ofReal c ^ 3 * m7 (F.flow.metric t) Omega :=
    aZq.trans z9
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  change ENNReal.ofReal (kappa * r ^ 3 / c ^ 3) ≤ _
  rw [ENNReal.ofReal_div_of_pos hc3]
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hc3).ne' ENNReal.ofReal_ne_top).mpr
  simpa only [ENNReal.ofReal_pow hc.le, mul_comm] using aE4
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem psR
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T3Space M] [ConnectedSpace M]
    (g : RiemannianMetric n M) (hcomplete : mC g)
    {f : M → ℝ} (hf : Qq f) (x : M) (hfx : 0 < f x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (Real.sqrt (f x))⁻¹ ∧
      sSup (f '' g.ball x r) = r⁻¹ ^ 2 ∧ Qm (closure (g.ball x r)) := by
  let : MetricSpace M := Proofs.M09.btR g
  let : ProperSpace M := Proofs.M09.fVd g hcomplete
  obtain ⟨r, hr, hrR, hnorm⟩ :=
    Metric.psS x
      (Proofs.M09.gFw g x) hf hfx
  have hball : g.ball x r = Metric.ball x r := by
    have he : g.ball x r = Metric.eball x (ENNReal.ofReal r) := by
      ext y
      change g.edist x y < ENNReal.ofReal r ↔ EDist.edist y x < ENNReal.ofReal r
      rw [← Proofs.M09.ebu g x y, PseudoEMetricSpace.edist_comm]
    exact he.trans Metric.eball_ofReal
  refine ⟨r, hr, hrR, ?_, Proofs.M09.bri g hcomplete x r⟩
  rwa [hball]
theorem wPP
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T3Space M] [ConnectedSpace M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcomplete : mC g) (x : M) (hR : 0 < D.aF x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (Real.sqrt (D.aF x))⁻¹ ∧
      aem g D (g.ball x r) = r⁻¹ ^ 2 ∧
      Qm (closure (g.ball x r)) := by
  obtain ⟨r, hr, hrR, hnorm, hcompact⟩ := g.psR hcomplete
    (nD.atH D).continuous x hR
  refine ⟨r, hr, hrR, ?_, hcompact⟩
  simpa only [aem, image_eq_range] using hnorm
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def bJp
    {G : uO.{u}} {J : Set ℝ} {L : akC.{u} J}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI G L.rS origin scale K U)
    (q : L.rS.carrier) (s : ℝ) (y : E₃) : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
  ContinuousLinearMap.a77 (p := 2) (q := 2) (𝕜 := ℝ)
    (fun a b => azQ e q a b (s, y))
noncomputable def bJq
    {J : Set ℝ} (L : akC.{u} J) (q : L.rS.carrier)
    (s : ℝ) (y : E₃) : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := by
  let := L.carrier.topologicalSpace
  let := L.carrier.chartedSpace
  let := L.carrier.isManifold
  exact ContinuousLinearMap.a77 (p := 2) (q := 2) (𝕜 := ℝ)
    (fun a b => d5.ahT L.carrier q
      (fun t x v w => (L.flow.metric t).inner x v w) a b (s, y))
variable {M : Type u} [Qc M]
  [Qd E₃ M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qn M] [Qu M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem psZ
    {J : Set ℝ} {L : akC.{u} J}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI (G) L.rS origin scale K U)
    (hU : IsOpen U) (hK : IsPreconnected K) {s : ℝ} (hs : s ∈ K)
    (q : L.rS.carrier) (a b : Fin 3) {y : E₃}
    (hy : y ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm y ∈ U) :
    Qg ℝ ∞ (fun z => azQ e q a b (s, z)) y := by
  let W := (extChartAt (𝓡 3) q).target ∩ (extChartAt (𝓡 3) q).symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have sO : Qv ℝ ∞
      (fun z => azQ e q a b (s, z)) W :=
    (ps3 R e hU hK hs q a b).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨hs, hz⟩)
  exact sO.contDiffAt (hW.mem_nhds hy)
theorem lMT
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (q : C.limit.rS.carrier) (j m : ℕ)
    (K : Set (ℝ × E₃)) (hK : IsCompact K)
    (hdom : K ⊆ {z | z ∈ aXr C.limit q ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ C.exhaustion.space j})
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      K ⊆ Icc (-C.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ z ∈ K, ∀ r ≤ m,
        ‖iteratedFDeriv ℝ r (fun y => bJp (C.embedding k) q z.1 y -
          bJq C.limit q z.1 y) z.2‖ < epsilon := by
  classical
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  obtain ⟨B, hB, hb⟩ := irb
    (p := 2) (q := 2) (𝕜 := ℝ) (I := Fin 3) (J := Fin 3) (E := E₃) (F := ℝ)
  let eta : ℝ := epsilon / (B + 1)
  have jh : 0 < eta := div_pos hepsilon (by linarith)
  have jg : (B + 1) * eta = epsilon := by
    dsimp [eta]
    field_simp
  have cQ : B * eta < epsilon := by nlinarith
  choose N hjN hN using fun r : Fin (m + 1) =>
    wPX R p mo aG4 C hJ q j r
      K hK hdom eta jh
  let N₀ : ℕ := ∑ r : Fin (m + 1), N r
  have hNN (r : Fin (m + 1)) : N r ≤ N₀ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  refine ⟨N₀, (hjN 0).trans (hNN 0), ?_⟩
  intro k hk
  refine ⟨(hN 0 k ((hNN 0).trans hk)).1, ?_⟩
  intro z hz r hr
  let l : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hkn : N l ≤ k := (hNN l).trans hk
  have bWP := (hN l k hkn).1 hz
  have irE := (hdom hz).1
  have hjk : j ≤ k := (hjN l).trans hkn
  have hs (a b : Fin 3) : ContDiffAt ℝ ∞
      (fun y => azQ (C.embedding k) q a b (z.1, y)) z.2 :=
    psZ R (C.embedding k)
      (C.exhaustion.ak0 k) (convex_Icc _ _).isPreconnected bWP.1 q a b
      ⟨bWP.2, C.exhaustion.avu hjk (hdom hz).2⟩
  have hl (a b : Fin 3) : ContDiffAt ℝ ∞
      (fun y => d5.ahT C.limit.carrier q
        (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2 := by
    have sO := (C.limit.flow.dSp q a b).comp
      (s := (extChartAt (𝓡 3) q).target)
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨irE.1, hy⟩)
    exact sO.contDiffAt ((isOpen_extChartAt_target q).mem_nhds irE.2)
  let f := fun y a b => azQ (C.embedding k) q a b (z.1, y) -
    d5.ahT C.limit.carrier q
      (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y)
  have hf (a b : Fin 3) : ContDiffAt ℝ r (fun y => f y a b) z.2 :=
    ((hs a b).sub (hl a b)).of_le (by exact_mod_cast le_top)
  have aO6 (a b : Fin 3) : ‖iteratedFDeriv ℝ r (fun y => f y a b) z.2‖ ≤ eta := by
    change ‖iteratedFDeriv ℝ r
      ((fun y => azQ (C.embedding k) q a b (z.1, y)) -
        (fun y => d5.ahT C.limit.carrier q
          (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y))) z.2‖ ≤ eta
    rw [iteratedFDeriv_sub_apply ((hs a b).of_le (by exact_mod_cast le_top))
      ((hl a b).of_le (by exact_mod_cast le_top))]
    exact ((hN l k hkn).2 a b z hz).le
  have heq : (fun y => bJp (C.embedding k) q z.1 y -
      bJq C.limit q z.1 y) =
      (fun y => ContinuousLinearMap.a77
        (p := 2) (q := 2) (𝕜 := ℝ) (f y)) := by
    funext y
    exact (map_sub (ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ)) _ _).symm
  rw [heq]
  exact (hb r f z.2 hf eta aO6).trans_lt cQ
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nD
theorem w1o
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T3Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [Qn M] [Qu M]
    {I : mO} {F : bY n M I.domain}
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T aUx tau auO l0 V r : ℝ} (hT : T ∈ I.domain) (p : M)
    (out : eOR (aY6 R asq) M I
      R.product.amx R.product.aGg F T aUx
      (itm (I := I) (F := F) R asq hT aUx))
    (E : acB (aY6 R asq) T
      (R.product.ag2 ⟨T, hT⟩ p).val)
    (H : alT (aY6 R asq) T tau
      (R.product.ag2 ⟨T, hT⟩ p).val E)
    (C : aI5 (F.metric T) (R.product.slices T).abN
      (R.product.ag2 ⟨T, hT⟩) 1)
    (hcomplete : mC (F.metric T))
    (hmax : tau < aUx) (hbar : tau ≤ auO) (hr : r ^ 2 ≤ tau)
    (hmem : T - tau ∈ I.domain) {Omega : Set M} (aoV : IsOpen Omega)
    (hvol : ENNReal.ofReal V ≤ m7 (F.metric (T - tau)) Omega)
    (uj : ∀ y ∈ Omega, aat F T p y tau ≤ l0)
    {K : mO} {A : Type u} [Qc A]
    [Qd (Qa ℝ (Fin n)) A] [Qe (𝓡 n) ∞ A]
    [T2Space A] [SecondCountableTopology A]
    (B : byh (aY6 R asq) T
      (R.product.ag2 ⟨T, hT⟩ p) r K A) :
    Nonempty (dBu (aY6 R asq) T
      (R.product.ag2 ⟨T, hT⟩ p) E auO l0 V r K A B) := by
  have hl : ∀ y ∈ Omega, aat F T
      (bld R.product (R.product.ag2 ⟨T, hT⟩ p).val)
      y tau ≤ l0 := by
    rw [fWa, R.product.b1d]
    exact uj
  obtain ⟨W, hW, hWH, fNG, w1p⟩ :=
    w1q R asq hT out E H hmax hmem aoV hl
  exact ⟨{
    caU := tau
    fgg := H.ai5
    fgi := hbar
    fNv := hr
    bhj := hmem
    dBv := psT R.product ⟨T, hT⟩ C hcomplete p r
    stable := H
    W := W
    W_open := hW
    fgj := hWH
    fNw := fNG
    fgk := hvol.trans_eq w1p.symm
  }⟩
end PoincareMT.nD
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.rH
open aaI.Bootstrap
variable {E V : Type*} [Ql E] [Qw ℝ E]
  [Ql V] [Qw ℝ V]
theorem wGJ
    {J S : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U) (hS : S.Finite)
    {n : ℕ} {Q : Jet E V n → V} {Omega : Set (Jet E V n)}
    (aoV : IsOpen Omega) (hQ : Qv ℝ ∞ Q Omega)
    {f : ℝ × E → V}
    (hsmooth : Qv ℝ ∞ f ((J \ S) ×ˢ U))
    (oD : ∀ t ∈ J, Qv ℝ ∞ (fun x => f (t, x)) U)
    (qO : ∀ m : ℕ, Qp
      (fun p : ℝ × E => iteratedFDeriv ℝ m (fun x => f (p.1, x)) p.2) (J ×ˢ U))
    (hrange : ∀ p ∈ J ×ˢ U, ah6 n f p ∈ Omega)
    (aoC : ∀ t ∈ J, t ∉ S → ∀ x ∈ U,
      Qk (fun s => f (s, x)) (Q (ah6 n f (t, x))) t) :
    Qv ℝ ∞ f (J ×ˢ U) := by
  let A (m : ℕ) (p : ℝ × E) := iteratedFDeriv ℝ m (fun x => f (p.1, x)) p.2
  let D (m : ℕ) : (E [×(m + 1)]→L[ℝ] V) →L[ℝ] E →L[ℝ] E [×m]→L[ℝ] V :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => E) V).toContinuousLinearEquiv.toContinuousLinearMap
  have l7 : IsOpen (J \ S) := hJ.sdiff hS.isClosed
  have aKL : ∀ m, Qv ℝ ∞ (A m) (J ×ˢ U) := by
    apply Poincare.wGD hJ hU hS A D
      (fun m => n + m + 1) (operator n Q)
      (fun m => (aR2 n m) ⁻¹' Omega)
      (fun m => eTB aoV hQ m)
    · intro m p hp
      change aR2 n m (ah6 (n + m) f p) ∈ Omega
      simpa only [dAb] using hrange p hp
    · exact qO
    · intro m t ht x hx
      have hg := (oD t ht).contDiffAt (hU.mem_nhds hx)
      have hd := (hg.iteratedFDeriv_right (i := m) (m := 1)
        (by exact_mod_cast le_top)).differentiableAt (by simp) |>.hasFDerivAt
      change HasFDerivAt (iteratedFDeriv ℝ m (fun y => f (t, y)))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V)
          (iteratedFDeriv ℝ (m + 1) (fun y => f (t, y)) x)) x
      rw [iteratedFDeriv_succ_eq_comp_left]
      simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using hd
    · intro m t ht hnot x hx
      change HasDerivAt (fun s => iteratedFDeriv ℝ m (fun y => f (s, y)) x)
        (operator n Q m (ah6 (n + m) f (t, x))) t
      rw [jNX aoV hQ hsmooth l7 hU
        (fun p hp => hrange p ⟨hp.1.1, hp.2⟩) ⟨ht, hnot⟩ hx m]
      exact aaI.jNY hsmooth l7 hU ⟨ht, hnot⟩
        (aoC t ht hnot) m hx
  exact (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (aKL 0)
theorem wGK
    [ProperSpace E] {f : ℝ × E → V} {U : Set E} {a T b : ℝ}
    (hU : IsOpen U) (hTb : T < b)
    (hleft : Qv ℝ ∞ f (Ioo a T ×ˢ U))
    (hright : Qv ℝ ∞ f (Ico T b ×ˢ U))
    (hlim : ∀ m : ℕ, ∀ K : Set E, Qm K → K ⊆ U →
      ∀ eta : ℝ, 0 < eta → ∃ d : ℝ, 0 < d ∧
        ∀ t : ℝ, T - d < t → t < T → ∀ x ∈ K,
          ‖iteratedFDeriv ℝ m (fun y => f (t, y)) x -
            iteratedFDeriv ℝ m (fun y => f (T, y)) x‖ < eta) :
    ∀ m : ℕ, Qp
      (fun p => iteratedFDeriv ℝ m (fun x => f (p.1, x)) p.2) (Ioo a b ×ˢ U) := by
  intro m
  apply Poincare.wGL hU hTb
    (cSA hleft isOpen_Ioo.uniqueDiffOn hU m).continuousOn
    (cSA hright (uniqueDiffOn_Ico T b) hU m).continuousOn
  simpa only [dist_eq_norm] using hlim m
end PoincareMT.rH
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.rH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def pqI
    (U : Opens (Qa ℝ (Fin n)))
    (e : Diffeomorph (𝓡 n) (𝓡 n) U M ∞) (g : RiemannianMetric n M) :
    aO g := by
  let h := g.atF e e.isLocalDiffeomorph
  let D := h.fFD U
  exact g.eJE (N := fun _ : Unit => U)
    (fun _ => h) (fun _ => D) (fun _ => e)
    (fun _ => e.contMDiff) (fun _ y => ⟨e.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
    (fun _ _ _ _ => rfl) (fun x => ⟨(), e.symm x, e.apply_symm_apply x⟩)
noncomputable def dTZ {J : Set ℝ} (F : bY n M J)
    (e : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞) :
    bY n (⟨e.target, e.open_target⟩ : Opens M) J :=
  F.caM Subtype.val
    (jOf (⟨e.target, e.open_target⟩ : Opens M))
    (fun t => pqI (⟨e.source, e.open_source⟩ :
      Opens (Qa ℝ (Fin n))) (dTX e)
        ((F.metric t).atF Subtype.val
          (jOf (⟨e.target, e.open_target⟩ : Opens M))))
theorem pqJ {J : Set ℝ} (F : bY n M J)
    (e : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (t : ℝ) (m : ℕ) (x : (⟨e.target, e.open_target⟩ : Opens M)) :
    ((dTZ F e).connection t).aah m x =
      (F.connection t).aah m x.1 := by
  let hi := jOf (I := 𝓡 n)
    (⟨e.target, e.open_target⟩ : Opens M)
  exact ((dTZ F e).connection t).ckG
    (F.connection t) isOpen_univ hi.contMDiff.contMDiffOn
    (fun y _ => ⟨hi.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
    (fun _ _ _ _ => rfl) m (mem_univ x)
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.rH
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem jN5 (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1)
    (x : M) (a b c d : Qb (𝓡 3) x) :
    D.jW x a b c d =
      g.inner x a c * g.inner x b d - g.inner x b c * g.inner x a d := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B : Qb (𝓡 3) x →ₗ[ℝ] Qb (𝓡 3) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => g.inner x u v)
      (fun u v w => by simp only [map_add, add_apply])
      (fun r v w => by simp only [map_smul, smul_apply])
      (fun u v w => by simp only [map_add])
      (fun r v w => by simp only [map_smul])
  let T := M13.crx D x - wF4 B
  have hT (u v w z : Qb (𝓡 3) x) : T u v w z =
      D.jW x u v w z -
        (g.inner x u w * g.inner x v z - g.inner x v w * g.inner x u z) := rfl
  have fO (u v w z : Qb (𝓡 3) x) : T u v w z = -T v u w z := by
    rw [hT, hT, M04.awa D x u v w z]
    ring
  have hpair (u v w z : Qb (𝓡 3) x) : T u v w z = T w z u v := by
    rw [hT, hT, M04.cf3 D x,
      g.symm x w u, g.symm x z v, g.symm x z u, g.symm x w v]
    ring
  have bFz (u v w z : Qb (𝓡 3) x) :
      T u v w z + T v w u z + T w u v z = 0 := by
    simp only [hT]
    rw [g.symm x v u, g.symm x w u, g.symm x w v]
    linarith only [M04.cqY D x u v w z]
  have hunit (u v : Qb (𝓡 3) x)
      (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) : T u v u v = 0 := by
    have huu : g.inner x u u = 1 := by
      change inner ℝ u u = 1
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hvv : g.inner x v v = 1 := by
      change inner ℝ v v = 1
      rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have huv' : g.inner x u v = 0 := huv
    have h := hsec x u v ⟨huu, hvv, huv'⟩
    simp only [aO.oH, huu, hvv, huv',
      one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] at h
    rw [hT, h, huu, hvv, huv', mul_zero]
    norm_num
  exact sub_eq_zero.mp (wF7 T fO hpair bFz hunit a b c d)
theorem wG5 (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1) :
    D.wX = M04.b5P g := by
  funext x v
  rw [aO.wX,
    jN5 D hsec]
  dsimp [M04.b5P]
  ring
theorem wG6 (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1) :
    D.j7 D.wX = 0 := by
  rw [wG5 D hsec]
  exact M04.ffX D
theorem wG7 (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1) (m : ℕ) :
    D.aaC D.wX (m + 1) = 0 := by
  induction m with
  | zero => exact wG6 D hsec
  | succ m ih =>
    rw [aO.aaC, ih]
    funext x v
    simp [aO.j7, mvfderiv_const]
theorem wG8 (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1) (m : ℕ) (x : M) :
    D.aah (m + 1) x = 0 := by
  simp [aO.aah,
    wG7 D hsec, RiemannianMetric.acp]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem trG
    (g : RiemannianMetric n M) (f : M → ℝ)
    (hconvex : ∀ (curve : ℝ → M) (a b : ℝ),
      g.og curve (Icc a b) → ConvexOn ℝ (Icc a b) (f ∘ curve))
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    {v w : Qa ℝ (Fin n)} (hv : 2 * ‖v‖ < R) (hw : ‖w‖ < R)
    (hgv : g.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Metric.ball 0 R})
    (hgw : g.og (fun t : ℝ => e (t • w))
      {t : ℝ | t • w ∈ Metric.ball 0 R})
    (heq : e v = e w)
    (abx : mfderiv (𝓡 n) (𝓡 n) e v v = -mfderiv (𝓡 n) (𝓡 n) e w w) :
    f (e v) ≤ f (e 0) := by
  have aqe := g.oat
    he hv hw hgv hgw heq abx
  have hγ : g.og (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 2) := by
    intro t ht
    apply hgv
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt hv
  have h := (hconvex _ 0 2 hγ).2
    (show (0 : ℝ) ∈ Icc 0 2 by norm_num)
    (show (2 : ℝ) ∈ Icc 0 2 by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  norm_num [Function.comp_def, aqe] at h
  linarith
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem kUr
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)} {C : ℝ}
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    (hbound : ∀ w : Qa ℝ (Fin n),
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w) ≤ C * ‖w‖) :
    g.zR f x ≤ (n.factorial : ℝ) * C ^ n := by
  obtain ⟨A, hA, hdet⟩ := g.dlk hi
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hentry (i j : Fin n) :
      |LinearMap.toMatrix b.toBasis b.toBasis A.toContinuousLinearMap.toLinearMap i j| ≤ C := by
    rw [LinearMap.toMatrix_apply]
    change |(A (b j)) i| ≤ C
    calc
      |(A (b j)) i| ≤ ‖A (b j)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A (b j)) i
      _ = g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x (b j)) := hA _
      _ ≤ C * ‖b j‖ := hbound _
      _ = C := by simp [b, EuclideanSpace.basisFun_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hentry
  rw [LinearMap.det_toMatrix] at h
  change |A.toContinuousLinearMap.det| ≤ _ at h
  rw [hdet] at h
  simpa only [Fintype.card_fin, nsmul_eq_mul] using h
theorem trC
    [Qn M] [Qu M] [T3Space M]
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {U : Set (Qa ℝ (Fin n))} {S : Set M} {C : ℝ}
    (hU : IsOpen U) (hS : MeasurableSet S)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (hbound : ∀ x ∈ U, ∀ w : Qa ℝ (Fin n),
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w) ≤ C * ‖w‖)
    {k : ℕ} (aHl : ∀ q ∈ S, ∃ y : Fin k → Qa ℝ (Fin n),
      Injective y ∧ ∀ i, y i ∈ U ∧ f (y i) = q) :
    (k : ℝ≥0∞) * g.e6 S ≤
      ENNReal.ofReal ((n.factorial : ℝ) * C ^ n) * volume U := by
  apply g.trD hU.measurableSet hS
    (fun x hx => (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    _ _ aHl
  · intro x hx
    obtain ⟨e, hxe, _, heq, _, _⟩ := _root_.PoincareMT.cOn hU hf hbij hx
    exact ⟨e.source, e.open_source.mem_nhds hxe,
      e.injOn.congr heq⟩
  · intro x hx
    exact g.kUr (hbij x hx).1 (hbound x hx)
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tsI
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {R r : ℝ} (hrR : r < R)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ z ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f z))
    (afr : ∀ z ∈ Metric.ball 0 R, ∀ a : Qa ℝ (Fin n),
      g.inner (f z) (mfderiv (𝓡 n) (𝓡 n) f z z)
        (mfderiv (𝓡 n) (𝓡 n) f z a) = inner ℝ z a)
    (hnot : ¬ InjOn f (Metric.closedBall 0 r)) :
    ∃ v w : Qa ℝ (Fin n),
      0 < ‖v‖ ∧ ‖v‖ ≤ r ∧ ‖w‖ = ‖v‖ ∧ v ≠ w ∧ f v = f w ∧
      mfderiv (𝓡 n) (𝓡 n) f v v = -mfderiv (𝓡 n) (𝓡 n) f w w := by
  have hsub : Metric.closedBall (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hrR
  have hlocal (z) (hz : z ∈ Metric.closedBall 0 r) : ∃ U ∈ 𝓝 z, InjOn f U := by
    obtain ⟨e, hez, _, heq, _, _⟩ :=
      _root_.PoincareMT.cOn Metric.isOpen_ball hf hbij (hsub hz)
    exact ⟨e.source, e.open_source.mem_nhds hez, e.injOn.congr heq⟩
  obtain ⟨v, hv, w, hw, heq, hne, hpos, hmin⟩ :=
    oaW (hf.continuousOn.mono hsub) hlocal hnot
  obtain ⟨ev, hvs, _, hev, dOg, eKA⟩ :=
    _root_.PoincareMT.cOn Metric.isOpen_ball hf hbij (hsub hv)
  obtain ⟨ew, hws, _, hew, cGT, eKB⟩ :=
    _root_.PoincareMT.cOn Metric.isOpen_ball hf hbij (hsub hw)
  have dyV : ‖v‖ ≤ r := by simpa using hv
  have hwle : ‖w‖ ≤ r := by simpa using hw
  have hnorm := kUz dyV hwle heq hne
    ((hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hv))).continuousAt)
    ((hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hw))).continuousAt)
    ev ew hvs hws hev.symm hew.symm hmin
  have fG2 (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) ev v a = mfderiv (𝓡 n) (𝓡 n) f v a := by
    have h := (hev.eventuallyEq_of_mem (ev.open_source.mem_nhds hvs)).mfderiv_eq
      (I := 𝓡 n) (I' := 𝓡 n)
    exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) => A a) h
  have fG3 (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) ew w a = mfderiv (𝓡 n) (𝓡 n) f w a := by
    have h := (hew.eventuallyEq_of_mem (ew.open_source.mem_nhds hws)).mfderiv_eq
      (I := 𝓡 n) (I' := 𝓡 n)
    exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) => A a) h
  have aqe := g.oaT dyV hwle heq hne
    ev ew hvs hws hev.symm hew.symm dOg cGT eKA eKB
    (by intro a; rw [fG2, fG2]; exact afr v (hsub hv) a)
    (by intro a; rw [fG3, fG3]; rw [heq]; exact afr w (hsub hw) a) hmin
  refine ⟨v, w, ?_, dyV, hnorm.symm, hne, heq, ?_⟩
  · simpa only [hnorm, max_self] using hpos
  · exact (fG2 v).symm.trans (aqe.trans (congrArg Neg.neg (fG3 w)))
theorem trE
    (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {R r : ℝ} (hr : 0 < r) (hrR : 2 * r < R)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hbij : ∀ z ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e z))
    (afr : ∀ z ∈ Metric.ball 0 R, ∀ a : Qa ℝ (Fin n),
      g.inner (e z) (mfderiv (𝓡 n) (𝓡 n) e z z)
        (mfderiv (𝓡 n) (𝓡 n) e z a) = inner ℝ z a)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (hnot : ¬ InjOn e (Metric.closedBall 0 r)) :
    ∃ v : Qa ℝ (Fin n),
      0 < ‖v‖ ∧ ‖v‖ ≤ r ∧ e ((2 : ℝ) • v) = e 0 := by
  have hrR' : r < R := by linarith
  obtain ⟨v, w, alA, hv, hnorm, _, heq, abx⟩ :=
    g.tsI hrR' he hbij afr hnot
  have bE0 : v ∈ Metric.ball 0 R := by simpa using hv.trans_lt hrR'
  have hwm : ‖w‖ < R := hnorm ▸ hv.trans_lt hrR'
  exact ⟨v, alA, hv, g.oat
    he ((mul_le_mul_of_nonneg_left hv (by norm_num)).trans_lt hrR) hwm
    (ow v bE0) (ow w (by simpa using hwm)) heq abx⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tsZ
    {f : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {c : ℝ → M} {l : ℝ → Qa ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hc : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ c t)
    (hl : ContinuousWithinAt l s t) (ht : t ∈ s) (hlt : l t ∈ U)
    (r8 : EqOn (f ∘ l) c s) :
    ∃ w : Qa ℝ (Fin n), HasDerivWithinAt l w s t ∧
      mfderiv (𝓡 n) (𝓡 n) f (l t) w = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1 := by
  obtain ⟨e, hlt', hsub, heq, _, cGy⟩ := cOn hU hf hbij hlt
  have hct : c t ∈ e.target := by
    rw [← r8 ht]
    change f (l t) ∈ e.target
    rw [← heq hlt']
    exact e.map_source hlt'
  let k : ℝ → Qa ℝ (Fin n) := e.symm ∘ c
  have hkt : k t = l t := by
    change e.symm (c t) = l t
    rw [← r8 ht]
    change e.symm (f (l t)) = l t
    rw [← heq hlt']
    exact e.left_inv hlt'
  have hk : Qg ℝ ∞ k t := contMDiffAt_iff_contDiffAt.mp
    ((cGy.contMDiffAt (e.open_target.mem_nhds hct)).comp t hc)
  have ae3 : l =ᶠ[𝓝[s] t] k := by
    filter_upwards [hl.preimage_mem_nhdsWithin (e.open_source.mem_nhds hlt'),
      self_mem_nhdsWithin] with u hu hus
    change l u = e.symm (c u)
    rw [← r8 hus]
    change l u = e.symm (f (l u))
    rw [← heq hu, e.left_inv hu]
  have hfk : (f ∘ k) =ᶠ[𝓝 t] c := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hct)] with u hu
    change f (e.symm (c u)) = c u
    rw [← heq (e.map_target hu), e.right_inv hu]
  have hdk := (hk.differentiableAt (by simp)).hasDerivAt
  refine ⟨deriv k t, hdk.hasDerivWithinAt.congr_of_eventuallyEq ae3 hkt.symm, ?_⟩
  have ts0 := (hf.contMDiffAt (hU.mem_nhds (hkt.symm ▸ hlt))).mdifferentiableAt
    (by simp)
  have hd := mfderiv_comp t ts0 hdk.differentiableAt.mdifferentiableAt
  rw [hfk.mfderiv_eq, mfderiv_eq_fderiv] at hd
  have hd1 := congrArg (fun A : ℝ →L[ℝ] Qa ℝ (Fin n) => A 1) hd
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1 =
    mfderiv (𝓡 n) (𝓡 n) f (k t) (fderiv ℝ k t 1) at hd1
  simp only [TangentSpace] at hd1 ⊢
  rw [fderiv_eq_smul_deriv, one_smul, hkt] at hd1
  exact hd1.symm
theorem ts1
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (jG : ∀ x ∈ U, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w))
    {c : ℝ → M} {l : ℝ → Qa ℝ (Fin n)} {a b C : ℝ} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ c t)
    (oM : ∀ t ∈ Icc a b, g.cV (c t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1) ≤ C)
    (hl : Qp l (Icc a b)) (hlu : MapsTo l (Icc a b) U)
    (r8 : EqOn (f ∘ l) c (Icc a b)) : ‖l b - l a‖ ≤ 2 * C * (b - a) := by
  choose w hw aAt using fun t (ht : t ∈ Icc a b) =>
    tsZ hU hf hbij (hc t ht) (hl t ht) ht (hlu ht) r8
  let W : ℝ → Qa ℝ (Fin n) := fun t =>
    if ht : t ∈ Icc a b then w t ht else 0
  have hW (t) (ht : t ∈ Icc a b) : W t = w t ht := dif_pos ht
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => hW t ht ▸ hw t ht) ?_ b (right_mem_Icc.mpr hab)
  intro t ht
  have ht' : t ∈ Icc a b := Ico_subset_Icc_self ht
  rw [hW t ht']
  have h := jG (l t) (hlu ht') (w t ht')
  rw [aAt t ht'] at h
  have hvalue := congrArg (fun x : M => g.cV x
    (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1)) (r8 ht')
  change g.cV (f (l t)) _ = g.cV (c t) _ at hvalue
  rw [hvalue] at h
  linarith [oM t ht']
theorem fca
    {f : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsLocalHomeomorph (U.domRestrict f) := by
  intro x
  obtain ⟨e, hx, _, heq, _, _⟩ := cOn hU hf hbij x.2
  let e' : Qt (Qa ℝ (Fin n)) M :=
    { e with
      toFun := f
      map_source' := fun z hz => heq hz ▸ e.map_source hz
      left_inv' := fun z hz => by rw [← heq hz]; exact e.left_inv hz
      right_inv' := fun z hz => by
        change f (e.symm z) = z
        rw [← heq (e.map_target hz)]
        exact e.right_inv hz
      continuousOn_toFun := e.continuousOn.congr heq.symm }
  refine ⟨e'.subtypeRestr (s := ⟨U, hU⟩) ⟨x⟩, ?_, rfl⟩
  simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
theorem ts2
    {E : Type*} [Ql E] [Qw ℝ E] [FiniteDimensional ℝ E]
    {r R : ℝ} (hrR : r < R) :
    Qm {x : Metric.ball (0 : E) R | ‖(x : E)‖ ≤ r} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have heq : Subtype.val '' {x : Metric.ball (0 : E) R | ‖(x : E)‖ ≤ r} =
      Metric.closedBall (0 : E) r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      have hxr : ‖x‖ ≤ r := by simpa using hx
      exact ⟨⟨x, by simpa using hxr.trans_lt hrR⟩, hxr, rfl⟩
  rw [heq]
  exact isCompact_closedBall _ _
theorem kUD [T2Space M]
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {R C : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (jG : ∀ x ∈ Metric.ball 0 R, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w))
    {c : ℝ → M} (hc : ∀ t ∈ Icc (0 : ℝ) 1, Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ c t)
    (hC : 0 ≤ C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1, g.cV (c t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1) ≤ C)
    (y : Metric.ball (0 : Qa ℝ (Fin n)) R) (hy : f y = c 0)
    (tO : ‖(y : Qa ℝ (Fin n))‖ + 2 * C < R) :
    ∃ l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R,
      Qp l (Icc 0 1) ∧ l 0 = y ∧
      EqOn (fun t => f (l t)) c (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖(l t : Qa ℝ (Fin n)) - y‖ ≤ 2 * C * t := by
  let F := (Metric.ball (0 : Qa ℝ (Fin n)) R).domRestrict f
  have hlocal : IsLocalHomeomorph F :=
    fca Metric.isOpen_ball hf hbij
  let clamp : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have bqd : Qq clamp := continuous_subtype_val.comp continuous_projIcc
  have ts3 : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  let c' := c ∘ clamp
  have hc' : Qq c' :=
    (show ContinuousOn c (Icc (0 : ℝ) 1) from fun t ht =>
      (hc t ht).continuousAt.continuousWithinAt).comp_continuous bqd ts3
  have heq : EqOn c' c (Icc (0 : ℝ) 1) := by
    intro t ht
    simp only [c', comp_apply, clamp, projIcc_of_mem zero_le_one ht]
  let K : Set (Metric.ball (0 : Qa ℝ (Fin n)) R) :=
    {x | ‖(x : Qa ℝ (Fin n))‖ ≤ ‖(y : Qa ℝ (Fin n))‖ + 2 * C}
  have hK : Qm K := ts2 tO
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R)
      (hl : Qp l (Icc 0 t)) (h0 : l 0 = y)
      (r8 : EqOn (F ∘ l) c (Icc 0 t)) :
      ‖(l t : Qa ℝ (Fin n)) - y‖ ≤ 2 * C * t := by
    have h := ts1 g Metric.isOpen_ball hf hbij jG ht.1
      (fun s hs => hc s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => oM s ⟨hs.1, hs.2.trans ht.2⟩)
      (continuous_subtype_val.comp_continuousOn hl) (fun s _ => (l s).2) r8
    simpa only [Function.comp_apply, h0, sub_zero] using h
  obtain ⟨l, hl, h0, r8⟩ := ts4 hlocal hc'
    (hy.trans (heq (by simp)).symm) hK (by
      intro t ht l hl h0 r8
      have h := hbound t ht l hl h0
        (r8.trans (heq.mono (Icc_subset_Icc le_rfl ht.2)))
      change ‖(l t : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(y : EuclideanSpace ℝ (Fin n))‖ + 2 * C
      have htri := norm_add_le ((l t : EuclideanSpace ℝ (Fin n)) - y) (y : EuclideanSpace ℝ (Fin n))
      rw [sub_add_cancel] at htri
      have hmul := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2 * C by positivity)
      linarith)
  have oaZ : EqOn (F ∘ l) c (Icc (0 : ℝ) 1) := r8.trans heq
  refine ⟨l, hl, h0, oaZ, ?_⟩
  intro t ht
  exact hbound t ht l (hl.mono (Icc_subset_Icc le_rfl ht.2)) h0
    (oaZ.mono (Icc_subset_Icc le_rfl ht.2))
end PoincareMT
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open ah8 aOe abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem hI6 {q : ℝ → M} {a : M} {t : ℝ}
    (hq : Qr 𝓘(ℝ, ℝ) (𝓡 n) q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1) t =
      deriv ((extChartAt (𝓡 n) a) ∘ q) t := by
  have hd := mfderiv_comp t
    (mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)) hq
  rw [mfderiv_eq_fderiv] at hd
  have hd1 := congrArg (fun A : ℝ →L[ℝ] Qa ℝ (Fin n) => A 1) hd
  change fderiv ℝ ((extChartAt (𝓡 n) a) ∘ q) t 1 = _ at hd1
  rw [fderiv_eq_smul_deriv, one_smul] at hd1
  exact hd1.symm
theorem kJj {q : ℝ → M} {a : M} {t : ℝ}
    (hq : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source) :
    Qg ℝ ∞
      (af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1)) t := by
  have lC := crr hq ha
  have hd := ((lC.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := (1 : ℝ))))
  have iJ := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hq.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  apply hd.congr_of_eventuallyEq
  filter_upwards [iJ, hq.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source a).mem_nhds ha)] with s hs hsa
  rw [hI6 (hs.mdifferentiableAt (by simp)) hsa,
    fderiv_eq_smul_deriv, one_smul]
theorem og.nQW
    {g : RiemannianMetric n M} {q : ℝ → M} {I : Set ℝ}
    (ow : g.og q I) (hI : IsOpen I)
    (hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) {t : ℝ} (ht : t ∈ I) :
    afs g q (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1) 1 t = 0 := by
  let a := q t
  let c := extChartAt (𝓡 n) a
  let U := I ∩ q ⁻¹' c.source
  have hU : IsOpen U := hq.continuousOn.isOpen_inter_preimage hI (isOpen_extChartAt_source a)
  have htU : t ∈ U := ⟨ht, mem_extChartAt_source _⟩
  have hgU : g.og q U := fun s hs => ow s hs.1
  have hd := hgU.c73 hU a (fun s hs => hs.2) t htU
  have hqt := hq.contMDiffAt (hI.mem_nhds ht)
  have aaL : af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1) =ᶠ[𝓝 t]
      deriv (c ∘ q) := by
    filter_upwards [hU.mem_nhds htU] with s hs
    exact hI6
      ((hq.contMDiffAt (hI.mem_nhds hs.1)).mdifferentiableAt (by simp)) hs.2
  apply (isInvertible_mfderiv_extChartAt (I := 𝓡 n) (mem_extChartAt_source (q t))).injective
  rw [map_zero]
  rw [eJq g a (mem_extChartAt_source _) hqt.continuousAt
    ((crr hqt (mem_extChartAt_source _)).differentiableAt (by simp))
    ((kJj hqt (mem_extChartAt_source _)).differentiableAt (by simp))]
  change aco (aaZ (g.c7 c.symm)) (c ∘ q)
    (af5 q a (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1)) 1 t = 0
  rw [b4D _ _ aaL, aco, fderiv_eq_smul_deriv, one_smul]
  change deriv (deriv (c ∘ q)) t +
    ajp (g.c7 c.symm) (c (q t))
      (fderiv ℝ (c ∘ q) t 1) (deriv (c ∘ q) t) = 0
  rw [fderiv_eq_smul_deriv, one_smul]
  exact add_eq_zero_iff_eq_neg.mpr hd.2.deriv
theorem trF
    (g : RiemannianMetric n M) (D : aO g)
    {q : ℝ → M} {I : Set ℝ} {J : (t : ℝ) → Qb (𝓡 n) (q t)}
    (hI : IsOpen I) (hconn : IsPreconnected I) (h0 : (0 : ℝ) ∈ I)
    (hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) (ow : g.og q I)
    (hJ : ∀ t ∈ I, Qg ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ I, afs g q (afs g q J 1) 1 t =
      -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) (hJ0 : J 0 = 0)
    {t : ℝ} (ht : t ∈ I) :
    g.inner (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (J t) =
      t * g.inner (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1)
        (afs g q J 1 0) := by
  let V : (s : ℝ) → Qb (𝓡 n) (q s) :=
    fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1
  let A : ℝ → ℝ := fun s => g.inner (q s) (V s) (afs g q J 1 s)
  let B : ℝ → ℝ := fun s => g.inner (q s) (V s) (J s)
  have hV s (hs : s ∈ I) : Qg ℝ ∞ (af5 q (q s) V) s :=
    kJj (hq.contMDiffAt (hI.mem_nhds hs)) (mem_extChartAt_source _)
  have hDV s (hs : s ∈ I) : afs g q V 1 s = 0 :=
    ow.nQW hI hq hs
  have hA s (hs : s ∈ I) : Qk A 0 s := by
    have h := glU g (hq.contMDiffAt (hI.mem_nhds hs)) (hV s hs)
      (djR g hI hq hJ hs (mem_extChartAt_source _))
    change HasDerivAt A
      (g.inner (q s) (afs g q V 1 s) (afs g q J 1 s) +
        g.inner (q s) (V s) (afs g q (afs g q J 1) 1 s)) s at h
    rw [hDV s hs, hjac s hs, map_zero, zero_apply, zero_add, map_neg] at h
    have bgF := D.ayW (q s) (J s) (V s) (V s) (V s)
    have hz : g.inner (q s) (V s) (D.curvature (q s) (J s) (V s) (V s)) = 0 := by
      rw [g.symm]
      change D.jW (q s) (J s) (V s) (V s) (V s) = 0
      linarith
    simpa only [V, hz, neg_zero] using h
  have kUt s (hs : s ∈ I) : A s = A 0 :=
    hI.is_const_of_deriv_eq_zero hconn
      (fun u hu => (hA u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hA u hu).deriv) hs h0
  have hB s (hs : s ∈ I) : Qk B (A 0) s := by
    have h := glU g (hq.contMDiffAt (hI.mem_nhds hs))
      (hV s hs) (hJ s hs)
    change HasDerivAt B (g.inner (q s) (afs g q V 1 s) (J s) + A s) s at h
    rw [hDV s hs, map_zero, zero_apply, zero_add, kUt s hs] at h
    exact h
  have aj7 s : Qk (fun u : ℝ => u * A 0) (A 0) s := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const (A 0)
  have heq := hI.eqOn_of_deriv_eq hconn
    (fun u hu => (hB u hu).differentiableAt.differentiableWithinAt)
    (fun u _ => (aj7 u).differentiableAt.differentiableWithinAt)
    (fun u hu => (hB u hu).deriv.trans (aj7 u).deriv.symm) h0
    (show B 0 = (0 : ℝ) * A 0 by simp [B, hJ0])
  exact heq ht
theorem djP
    (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R})
    (v : Qa ℝ (Fin n)) (hv : v ∈ Metric.ball 0 R)
    (w : Qa ℝ (Fin n)) :
    g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
      (mfderiv (𝓡 n) (𝓡 n) e v w) = inner ℝ v w := by
  obtain ⟨S, a, hS, h0, ha, hI4, hdom⟩ := glr hv w
  let q : ℝ → M := fun t => e (t • v)
  let J : (t : ℝ) → Qb (𝓡 n) (q t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q (Ioo (-a) a) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · intro t ht
      exact (by simpa only [zero_smul, add_zero] using hdom 0 h0 t ht :
        t • v ∈ Metric.ball 0 R)
  have hJ : ∀ t ∈ Ioo (-a : ℝ) a, Qg ℝ ∞ (af5 q (q t) J) t := by
    intro t ht
    apply fC9 he v w
    exact (by simpa only [zero_smul, add_zero] using hdom 0 h0 t ht :
      t • v ∈ Metric.ball 0 R)
  have cqJ : g.og q (Ioo (-a : ℝ) a) := by
    intro t ht
    exact ow v hv t (by
      change t • v ∈ Metric.ball 0 R
      simpa only [zero_smul, add_zero] using hdom 0 h0 t ht)
  have hjac : ∀ t ∈ Ioo (-a : ℝ) a,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    intro t ht
    have hsmooth : Qf (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
        (fun z : ℝ × ℝ => e (z.2 • (v + z.1 • w))) (S ×ˢ Ioo (-a) a) := by
      apply he.comp
      · apply contMDiffOn_iff_contDiffOn.mpr; fun_prop
      · exact fun z hz => hdom z.1 hz.1 z.2 hz.2
    have aRK : ∀ s ∈ S, g.og
        (fun r : ℝ => e (r • (v + s • w))) (Ioo (-a) a) :=
      fun s hs r hr => ow _ (hI4 s hs) r (hdom s hs r hr)
    have hj := eJo g D hS isOpen_Ioo h0 hsmooth aRK
      (show t ∈ Ioo (-a) a by exact ht)
    dsimp only at hj
    rw [show v + (0 : ℝ) • w = v by simp] at hj
    exact eq_neg_of_add_eq_zero_left hj
  have hinner := trF g D isOpen_Ioo
    (convex_Ioo (-a) a).isPreconnected (by constructor <;> linarith)
    hq cqJ hJ hjac (dMn e v w)
    (show (1 : ℝ) ∈ Ioo (-a) a by exact ⟨by linarith [ha], by linarith [ha]⟩)
  have he0 := he.contMDiffAt (x := 0) (Metric.isOpen_ball.mem_nhds (by
    apply Metric.mem_ball_self
    exact (norm_nonneg v).trans_lt (by simpa using hv)))
  have hzero := glx g he0 v w
  have aaL := d2X v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at aaL
  have aev (t : ℝ) (ht : t • v ∈ Metric.ball 0 R) :
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1 = mfderiv (𝓡 n) (𝓡 n) e (t • v) v := by
    have w8 : Qk (fun s : ℝ => s • v) v t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
    have hd := mfderiv_comp t
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds ht)).mdifferentiableAt (by simp))
      w8.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hd
    have hd1 := congrArg (fun A : ℝ →L[ℝ] Qa ℝ (Fin n) => A 1) hd
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1 =
      mfderiv (𝓡 n) (𝓡 n) e (t • v) (fderiv ℝ (fun s : ℝ => s • v) t 1) at hd1
    rw [fderiv_eq_smul_deriv, one_smul, w8.deriv] at hd1
    exact hd1
  change g.inner (q 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1) (J 1) = _ at hinner
  rw [aaL, hzero, aev 1 (by simpa using hv),
    aev 0 (by simpa using (hdom 0 h0 0 (by constructor <;> linarith)))] at hinner
  have oC : g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 v)
      (mfderiv (𝓡 n) (𝓡 n) e 0 w) = inner ℝ v w := by
    change g.c7 e 0 v w = inner ℝ v w
    exact hnorm v w
  have hleft := congrArg (fun z : Qa ℝ (Fin n) => g.inner (e z)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e z v)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)) (one_smul ℝ v)
  have hright := congrArg (fun z : Qa ℝ (Fin n) => g.inner (e z)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e z v)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e 0 w)) (zero_smul ℝ v)
  simp only [one_mul] at hinner
  exact hleft.symm.trans (hinner.trans (hright.trans oC))
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem eKD
    (g : RiemannianMetric n M) (hc : mC g) (p : M) {R : ℝ}
    (hR : 0 < R)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M) (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) :
    g.a91 hc p (L v) = e v := by
  have hγ : g.og (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ow v hv t ((convex_ball (0 : Qa ℝ (Fin n)) R).smul_mem_of_zero_mem
      (by simpa using hR) hv ht)
  have hder : Qk (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hed' : HasFDerivAt (fun w => extChartAt (𝓡 n) p (e w))
      L.toContinuousLinearMap ((0 : ℝ) • v) := by simpa using hed
  have abx := hed'.comp_hasDerivAt 0 hder
  simpa only [one_smul] using g.hK7 hc p (L v) hγ
    (by simpa only [zero_smul] using he0) abx
omit [T3Space M] in
theorem d4S (g : RiemannianMetric n M) (p : M)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (v : Qa ℝ (Fin n)) : g.cV p (L v) = ‖v‖ := by
  have h := hL v v
  rw [g.bHH] at h
  simp only [cV, h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
theorem oba
    (g : RiemannianMetric n M) (hc : mC g) (p : M) {R C r : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R) (hrC : r ≤ C)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R})
    (hinj : InjOn e (Metric.ball 0 r)) :
    r ≤ g.aVj hc C p := by
  apply g.jnE hc p hr hrC
  intro v hv w hw heq
  have hnorm (z : Qa ℝ (Fin n)) : g.cV p z = ‖L.symm z‖ := by
    simpa only [L.apply_symm_apply] using g.d4S p L hL (L.symm z)
  have hv' : L.symm v ∈ Metric.ball 0 r := by simpa only [mem_ofPred_eq, hnorm, Metric.mem_ball,
    dist_zero_right] using hv
  have hw' : L.symm w ∈ Metric.ball 0 r := by simpa only [mem_ofPred_eq, hnorm, Metric.mem_ball,
    dist_zero_right] using hw
  apply L.symm.injective
  apply hinj hv' hw'
  have hev := g.eKD hc p hR L e he0 hed ow
    (Metric.ball_subset_ball hrR hv')
  have hew := g.eKD hc p hR L e he0 hed ow
    (Metric.ball_subset_ball hrR hw')
  rw [L.apply_symm_apply] at hev hew
  exact hev.symm.trans (heq.trans hew)
theorem obb
    (g : RiemannianMetric n M) (hc : mC g) (p : M) {R C r : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hrR : r ≤ R)
    (hrρ : r ≤ g.aVj hc C p)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R}) :
    InjOn e (Metric.ball 0 r) := by
  intro v hv w hw heq
  apply L.injective
  apply g.kUJ hc hC p
  · change g.cV p (L v) < g.aVj hc C p
    rw [g.d4S p L hL]
    exact (show ‖v‖ < r by simpa using hv).trans_le hrρ
  · change g.cV p (L w) < g.aVj hc C p
    rw [g.d4S p L hL]
    exact (show ‖w‖ < r by simpa using hw).trans_le hrρ
  · rw [g.eKD hc p hR L e he0 hed ow
      (Metric.ball_subset_ball hrR hv),
      g.eKD hc p hR L e he0 hed ow
      (Metric.ball_subset_ball hrR hw)]
    exact heq
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxHeartbeats 600000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oal
    (g : RiemannianMetric n M) (D : aO g)
    {R : ℝ} {e : EuclideanSpace ℝ (Fin n) → M}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (w : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t • v ∈ Metric.ball 0 R) :
    let γ : ℝ → M := fun τ => e (τ • v)
    let J : (τ : ℝ) → TangentSpace (𝓡 n) (γ τ) :=
      fun τ => mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
        (fun s : ℝ => e (τ • (v + s • w))) 0 1
    ah8.afs g γ
        (ah8.afs g γ J 1) 1 t +
      D.curvature (γ t) (J t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) = 0 := by
  have iJ : {z : ℝ × ℝ | v + z.1 • w ∈ Metric.ball 0 R ∧
      z.2 • (v + z.1 • w) ∈ Metric.ball 0 R} ∈ 𝓝 (0, t) := by
    apply IsOpen.mem_nhds
    · exact (Metric.isOpen_ball.preimage (by fun_prop)).inter
        (Metric.isOpen_ball.preimage (by fun_prop))
    · change v + (0 : ℝ) • w ∈ Metric.ball 0 R ∧
        t • (v + (0 : ℝ) • w) ∈ Metric.ball 0 R
      simpa only [zero_smul, add_zero] using And.intro hv ht
  obtain ⟨S, I, hS, h0, hI, htI, hsub⟩ := mem_nhds_prod_iff'.mp iJ
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ => e (z.2 • (v + z.1 • w))) (S ×ˢ I) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact fun z hz => (hsub hz).2
  have be4 : ∀ s ∈ S,
      g.og (fun r : ℝ => e (r • (v + s • w))) I := by
    intro s hs r hr
    have hI4 : v + s • w ∈ Metric.ball 0 R :=
      (hsub (show (s, t) ∈ S ×ˢ I from ⟨hs, htI⟩)).1
    have hdom : r • (v + s • w) ∈ Metric.ball 0 R :=
      (hsub (show (s, r) ∈ S ×ˢ I from ⟨hs, hr⟩)).2
    exact ow (v + s • w) hI4 r hdom
  have hj := ah8.eJo g D hS hI h0
    hsmooth be4 htI
  dsimp only at hj
  rw [show v + (0 : ℝ) • w = v by simp] at hj
  exact hj
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold Topology ContDiff
namespace PoincareMT.dOi
open RiemannianMetric aOe Conjugate.Realization
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
structure crq (g : RiemannianMetric n M) (γ : ℝ → M)
    (V : ℝ → Qa ℝ (Fin n)) (a b : ℝ) (η₀ η₁ : ℝ → M) where
  N : ℕ
  τ : ℕ → ℝ
  β : ℕ → M
  u : ℕ → ℝ × ℝ → Qa ℝ (Fin n)
  ρ : ℝ
  ε : ℝ
  η : ℕ → ℝ → M
  δ : ℕ → ℝ
  N_pos : 0 < N
  b9F : 0 < ρ
  ε_pos : 0 < ε
  d4U : ε ≤ ρ
  left : τ 0 = a
  right : τ N = b
  strict : ∀ i, τ i < τ (i + 1)
  agF : ∀ i ≤ N, τ i ∈ Icc a b
  smooth : ∀ i < N, Qi ℝ 3 (u i)
  iG : ∀ i < N, ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (τ i - ρ) (τ (i + 1) + ρ),
    u i p ∈ (extChartAt (𝓡 n) (β i)).target
  base : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)),
    ∀ᶠ s in 𝓝 t, u i (0, s) = extChartAt (𝓡 n) (β i) (γ s)
  field : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)), ∀ᶠ s in 𝓝 t,
    fderiv ℝ (u i) (0, s) (1, 0) = af5 γ (β i) V s
  dlv : ∀ i < N, ∀ᶠ s in 𝓝 (0 : ℝ),
    u i (s, τ i) = extChartAt (𝓡 n) (β i) (η i s) ∧
      η i s ∈ (extChartAt (𝓡 n) (β i)).source
  dlw : ∀ i < N, ∀ᶠ s in 𝓝 (0 : ℝ),
    u i (s, τ (i + 1)) = extChartAt (𝓡 n) (β i) (η (i + 1) s) ∧
      η (i + 1) s ∈ (extChartAt (𝓡 n) (β i)).source
  δ_pos : ∀ j, 0 < δ j
  d4V : ∀ j, g.og (η j) (Ioo (-δ j) (δ j))
  obk : η 0 = η₀
  obl : η N = η₁
  fcc : ∀ i < N, ∀ t ∈ Icc (τ i - ρ) (τ (i + 1) + ρ),
    γ t ∈ (extChartAt (𝓡 n) (β i)).source
theorem tug [T2Space M]
    (g : RiemannianMetric n M) {γ : ℝ → M}
    {V : ℝ → Qa ℝ (Fin n)} {a b : ℝ} {I : Set ℝ}
    (hab : a < b) (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (ow : g.og γ I)
    (hV : ∀ t ∈ I, Qg ℝ ∞ (af5 γ (γ t) V) t)
    {η₀ η₁ : ℝ → M} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hη₀ : g.og η₀ (Ioo (-δ₀) δ₀))
    (hη₁ : g.og η₁ (Ioo (-δ₁) δ₁))
    (dlu : η₀ 0 = γ a) (dyW : η₁ 0 = γ b)
    (epg : Qk (fun s => extChartAt (𝓡 n) (γ a) (η₀ s)) (V a) 0)
    (fG5 : Qk (fun s => extChartAt (𝓡 n) (γ b) (η₁ s)) (V b) 0) :
    Nonempty (crq g γ V a b η₀ η₁) := by
  classical
  obtain ⟨N, τ, β, r, hN, hr, hτ0, hτN, hmono, fce, cGV⟩ :=
    jnK (I := 𝓡 n) hab hI hsub ow.contMDiffOn.continuousOn
  have fG6 (j : ℕ) : ∃ (δ : ℝ) (η : ℝ → M),
      0 < δ ∧ g.og η (Ioo (-δ) δ) ∧ η 0 = γ (τ j) ∧
      Qk (fun s => extChartAt (𝓡 n) (γ (τ j)) (η s)) (V (τ j)) 0 ∧
      (j = 0 → η = η₀) ∧ (j = N → η = η₁) := by
    by_cases hj0 : j = 0
    · subst j
      exact ⟨δ₀, η₀, hδ₀, hη₀, by simpa [hτ0] using dlu,
        by simpa [hτ0] using epg, fun _ => rfl, fun h => (Nat.ne_of_gt hN h.symm).elim⟩
    · by_cases hjN : j = N
      · subst j
        exact ⟨δ₁, η₁, hδ₁, hη₁, by simpa [hτN] using dyW,
          by simpa [hτN] using fG5, fun h => (hj0 h).elim, fun _ => rfl⟩
      · obtain ⟨δ, η, hδ, hη, hη0, hηv, _⟩ :=
          kUL g (γ (τ j)) (V (τ j))
        exact ⟨δ, η, hδ, hη, hη0, hηv, fun h => (hj0 h).elim,
          fun h => (hjN h).elim⟩
  choose δ η hδ hη hη0 hηv hleft hright using fG6
  have aqP : ∀ i : ℕ, ∃ (u : ℝ × ℝ → Qa ℝ (Fin n)) (ρ ε : ℝ), i < N →
      0 < ρ ∧ ρ < r ∧ 0 < ε ∧ Qi ℝ 3 u ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (τ i - ρ) (τ (i + 1) + ρ),
        u p ∈ (extChartAt (𝓡 n) (β i)).target) ∧
      (∀ t ∈ Icc (τ i) (τ (i + 1)),
        ∀ᶠ s in 𝓝 t, u (0, s) = extChartAt (𝓡 n) (β i) (γ s)) ∧
      (∀ t ∈ Icc (τ i) (τ (i + 1)), ∀ᶠ s in 𝓝 t,
        fderiv ℝ u (0, s) (1, 0) = af5 γ (β i) V s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), u (s, τ i) = extChartAt (𝓡 n) (β i) (η i s) ∧
        η i s ∈ (extChartAt (𝓡 n) (β i)).source) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), u (s, τ (i + 1)) =
        extChartAt (𝓡 n) (β i) (η (i + 1) s) ∧
          η (i + 1) s ∈ (extChartAt (𝓡 n) (β i)).source) := by
    intro i
    by_cases hi : i < N
    · obtain ⟨u, ρ, ε, hp⟩ := kUM (hmono i) hr
        (fun t ht => ow t (cGV i hi t (Ioo_subset_Icc_self ht)).1)
        (fun t ht => hV t (cGV i hi t (Ioo_subset_Icc_self ht)).1)
        (fun t ht => by simpa only [extChartAt_source] using
          (cGV           i hi t (Ioo_subset_Icc_self ht)).2.1)
        (hδ i) (hδ (i + 1)) (hη i) (hη (i + 1)) (hη0 i) (hη0 (i + 1))
        (hηv i) (hηv (i + 1))
      exact ⟨u, ρ, ε, fun _ => hp⟩
    · exact ⟨fun _ => 0, 1, 1, fun h => (hi h).elim⟩
  choose u ρf εf hp using aqP
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
  let ρ := (Finset.range N).inf' hne ρf
  let ε := min ρ ((Finset.range N).inf' hne εf)
  have crX (i : ℕ) (hi : i < N) : ρ ≤ ρf i := Finset.inf'_le _ (Finset.mem_range.mpr hi)
  have hεle (i : ℕ) (hi : i < N) : ε ≤ εf i :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hi))
  have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i hi => (hp i (Finset.mem_range.mp hi)).1
  have hε : 0 < ε := lt_min hρ
    ((Finset.lt_inf'_iff _).mpr fun i hi => (hp i (Finset.mem_range.mp hi)).2.2.1)
  refine ⟨{
    N := N, τ := τ, β := β, u := u, ρ := ρ, ε := ε, η := η, δ := δ
    N_pos := hN, b9F := hρ, ε_pos := hε, d4U := min_le_left _ _
    left := hτ0, right := hτN, strict := hmono, agF := fce
    smooth := fun i hi => (hp i hi).2.2.2.1
    iG := ?_, base := fun i hi => (hp i hi).2.2.2.2.2.1
    field := fun i hi => (hp i hi).2.2.2.2.2.2.1
    dlv := fun i hi => (hp i hi).2.2.2.2.2.2.2.1
    dlw := fun i hi => (hp i hi).2.2.2.2.2.2.2.2
    δ_pos := hδ, d4V := hη
    obk := hleft 0 rfl, obl := hright N rfl
    fcc := ?_ }⟩
  · rintro i hi ⟨s, t⟩ ⟨hs, ht⟩
    exact (hp i hi).2.2.2.2.1 (s, t) ⟨⟨by linarith [hs.1, hεle i hi],
      by linarith [hs.2, hεle i hi]⟩, ⟨by linarith [ht.1, crX i hi],
      by linarith [ht.2, crX i hi]⟩⟩
  · intro i hi t ht
    have hρr := (crX i hi).trans_lt (hp i hi).2.1
    have htr : t ∈ Icc (τ i - r) (τ (i + 1) + r) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [extChartAt_source] using (cGV i hi t htr).2.1
end PoincareMT.dOi
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.cen
open aOe ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem txl
    {E : Type*} [Ql E] [Qw ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v, ajp B y u v =
      ajp B y v u) (u v w : E) :
    be2 B x u v w + be2 B x v w u +
      be2 B x w u v = 0 := by
  have hder (a b : E) : fderiv ℝ (fun y => ajp B y a b) x =
      fderiv ℝ (fun y => ajp B y b a) x :=
    Filter.EventuallyEq.fderiv_eq (hsym.mono fun _ hy => hy a b)
  have hs := hsym.self_of_nhds
  unfold be2
  rw [hder w u, hder w v, hder v u, hs w u, hs w v, hs v u]
  abel
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kVg (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w + D.curvature x v w u + D.curvature x w u v = 0 := by
  let c := extChartAt (𝓡 n) x
  let B := g.c7 c.symm
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hc : c x ∈ c.target := c.map_source hx
  have hs : ∀ᶠ y in 𝓝 (c x), ∀ a b, ajp B y a b =
      ajp B y b a := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hc] with y hy a b
    exact cqW
      (((g.apf x).contDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hy)).differentiableAt (by simp))
      (Filter.Eventually.of_forall fun z a b => g.symm _ _ _) a b
  apply (isInvertible_mfderiv_extChartAt hx).injective
  simp only [map_add, map_zero]
  rw [← dM0 g D x hx,
    ← dM0 g D x hx,
    ← dM0 g D x hx]
  exact txl hs _ _ _
theorem g7t (D : aO g) (x : M)
    (u v T : Qb (𝓡 n) x) :
    g.inner x (D.curvature x u T T) v = g.inner x u (D.curvature x v T T) := by
  have h := congrArg (fun z => g.inner x z T) (kVg D x u T v)
  have h₁ := D.ayW x u T T v
  have h₂ := D.ayW x T v T u
  have h₃ := D.awa x T v u T
  have hz := D.cGe x v u T
  change g.inner x (D.curvature x u T v) T =
    -g.inner x (D.curvature x u T T) v at h₁
  change g.inner x (D.curvature x T v u) T =
    -g.inner x (D.curvature x T v T) u at h₂
  change g.inner x (D.curvature x T v T) u =
    -g.inner x (D.curvature x v T T) u at h₃
  change g.inner x (D.curvature x v u T) T = 0 at hz
  simp only [map_add, map_zero, add_apply, zero_apply] at h
  rw [g.symm x u (D.curvature x v T T)]
  linarith
end PoincareMT.cen
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace Poincare.aCt.Conjugate
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tw5
    (g : PoincareMT.RiemannianMetric n M) (p : M) {R : ℝ}
    {e : Qa ℝ (Fin n) → M}
    (h : ∀ v ∈ Metric.ball 0 R,
      (v = 0 ∨ (v ≠ 0 ∧ ∃ q : ℝ, 1 < q ∧ q * ‖v‖ < R ∧
        g.edist p (e (q • v)) = ENNReal.ofReal (q * ‖v‖))) →
      (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible) :
    ∀ v ∈ aC2 (fun w => g.edist p (e w)) R \
      aVz (aC2 (fun w => g.edist p (e w)) R) R,
      (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
  intro v hv
  apply h v hv.1.1
  by_cases hv0 : v = 0
  · exact Or.inl hv0
  right
  refine ⟨hv0, ?_⟩
  obtain ⟨q, hq, hqR, hqS⟩ : ∃ q : ℚ, 1 < (q : ℝ) ∧ (q : ℝ) * ‖v‖ < R ∧
      (q : ℝ) • v ∈ aC2 (fun w => g.edist p (e w)) R := by
    by_contra hnone
    apply hv.2
    refine ⟨hv.1, hv0, mem_iInter.mpr ?_⟩
    intro q hq
    exact hnone ⟨q, hq⟩
  refine ⟨q, hq, hqR, ?_⟩
  simpa only [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ (q : ℝ))]
    using hqS.2
end Poincare.aCt.Conjugate
end
end
section
set_option autoImplicit true
open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section
namespace PoincareMT.Conjugate.Realization
open RiemannianMetric aOe
theorem twr {F : Type*} {V₀ V₁ : ℝ → F} {c : ℝ}
    (hmatch : V₀ c = V₁ c) {τ : ℕ → ℝ} {k i : ℕ}
    (hmono : ∀ j, τ j < τ (j + 1)) (hτk : τ k = c)
    {s : ℝ} (hs : s ∈ Icc (τ i) (τ (i + 1))) :
    (if s ≤ c then V₀ s else V₁ s) = (if i < k then V₀ else V₁) s := by
  have hm : Monotone τ := (strictMono_nat_of_lt_succ hmono).monotone
  by_cases hi : i < k
  · have hsc : s ≤ c := hs.2.trans ((hm (by omega)).trans_eq hτk)
    simp only [if_pos hi, if_pos hsc]
  · have hcs : c ≤ s := hτk.symm.trans_le ((hm (by omega)).trans hs.1)
    rw [if_neg hi]
    by_cases hsc : s ≤ c
    · have heq : s = c := le_antisymm hsc hcs
      simpa only [heq, if_pos le_rfl] using hmatch
    · rw [if_neg hsc]
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
structure eKO (g : RiemannianMetric n M) (γ : ℝ → M)
    (V₀ V₁ : ℝ → Qa ℝ (Fin n)) (a c b : ℝ) where
  N : ℕ
  τ : ℕ → ℝ
  β : ℕ → M
  u : ℕ → ℝ × ℝ → Qa ℝ (Fin n)
  ρ : ℝ
  ε : ℝ
  k : ℕ
  η : ℕ → ℝ → M
  δ : ℕ → ℝ
  N_pos : 0 < N
  b9F : 0 < ρ
  ε_pos : 0 < ε
  d4U : ε ≤ ρ
  k_pos : 0 < k
  jnV : k < N
  left : τ 0 = a
  right : τ N = b
  corner : τ k = c
  strict : ∀ i, τ i < τ (i + 1)
  agF : ∀ i ≤ N, τ i ∈ Icc a b
  smooth : ∀ i < N, Qi ℝ 3 (u i)
  iG : ∀ i < N, ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (τ i - ρ) (τ (i + 1) + ρ),
    u i p ∈ (extChartAt (𝓡 n) (β i)).target
  base : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)),
    ∀ᶠ s in 𝓝 t, u i (0, s) = extChartAt (𝓡 n) (β i) (γ s)
  field : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)), ∀ᶠ s in 𝓝 t,
    fderiv ℝ (u i) (0, s) (1, 0) = af5 γ (β i) (if i < k then V₀ else V₁) s
  dlv : ∀ i < N, ∀ᶠ s in 𝓝 (0 : ℝ),
    u i (s, τ i) = extChartAt (𝓡 n) (β i) (η i s) ∧
      η i s ∈ (extChartAt (𝓡 n) (β i)).source
  dlw : ∀ i < N, ∀ᶠ s in 𝓝 (0 : ℝ),
    u i (s, τ (i + 1)) = extChartAt (𝓡 n) (β i) (η (i + 1) s) ∧
      η (i + 1) s ∈ (extChartAt (𝓡 n) (β i)).source
  δ_pos : ∀ j, 0 < δ j
  d4V : ∀ j, g.og (η j) (Ioo (-δ j) (δ j))
  kU4 : ∀ j, η j 0 = γ (τ j)
  cPC : ∀ s, η 0 s = γ a
  gqv : ∀ s, η N s = γ b
  fcc : ∀ i < N, ∀ t ∈ Icc (τ i - ρ) (τ (i + 1) + ρ),
    γ t ∈ (extChartAt (𝓡 n) (β i)).source
theorem tws [T2Space M]
    (g : RiemannianMetric n M) {γ : ℝ → M}
    {V₀ V₁ : ℝ → Qa ℝ (Fin n)} {a c b : ℝ} {I : Set ℝ}
    (hac : a < c) (hcb : c < b) (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (ow : g.og γ I)
    (hV₀ : ∀ t ∈ I, Qg ℝ ∞ (af5 γ (γ t) V₀) t)
    (hV₁ : ∀ t ∈ I, Qg ℝ ∞ (af5 γ (γ t) V₁) t)
    (hmatch : V₀ c = V₁ c) (hleft : V₀ a = 0) (hright : V₁ b = 0) :
    Nonempty (eKO g γ V₀ V₁ a c b) := by
  classical
  obtain ⟨N, τ, β, r, k, hN, hr, hτ0, hτN, hk0, hkN, hτk, hmono, fce, cGV⟩ :=
    twt (I := 𝓡 n) hac hcb hI hsub ow.contMDiffOn.continuousOn
  let V : ℝ → Qa ℝ (Fin n) := fun t => if t ≤ c then V₀ t else V₁ t
  choose δ η hδ hη hη0 hηv obW using
    (fun j : ℕ => kUL g (γ (τ j)) (V (τ j)))
  have obX (i : ℕ) {t : ℝ} (ht : t ∈ Icc (τ i) (τ (i + 1))) :
      V t = (if i < k then V₀ else V₁) t := twr hmatch hmono hτk ht
  have aqP : ∀ i : ℕ, ∃ (u : ℝ × ℝ → Qa ℝ (Fin n)) (ρ ε : ℝ), i < N →
      0 < ρ ∧ ρ < r ∧ 0 < ε ∧ Qi ℝ 3 u ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (τ i - ρ) (τ (i + 1) + ρ),
        u p ∈ (extChartAt (𝓡 n) (β i)).target) ∧
      (∀ t ∈ Icc (τ i) (τ (i + 1)),
        ∀ᶠ s in 𝓝 t, u (0, s) = extChartAt (𝓡 n) (β i) (γ s)) ∧
      (∀ t ∈ Icc (τ i) (τ (i + 1)), ∀ᶠ s in 𝓝 t,
        fderiv ℝ u (0, s) (1, 0) = af5 γ (β i) (if i < k then V₀ else V₁) s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), u (s, τ i) = extChartAt (𝓡 n) (β i) (η i s) ∧
        η i s ∈ (extChartAt (𝓡 n) (β i)).source) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), u (s, τ (i + 1)) =
        extChartAt (𝓡 n) (β i) (η (i + 1) s) ∧
          η (i + 1) s ∈ (extChartAt (𝓡 n) (β i)).source) := by
    intro i
    by_cases hi : i < N
    · have hVi : ∀ t ∈ Ioo (τ i - r) (τ (i + 1) + r),
          Qg ℝ ∞ (af5 γ (γ t) (if i < k then V₀ else V₁)) t := by
        intro t ht
        by_cases hik : i < k
        · rw [if_pos hik]; exact hV₀ t (cGV i hi t (Ioo_subset_Icc_self ht)).1
        · rw [if_neg hik]; exact hV₁ t (cGV i hi t (Ioo_subset_Icc_self ht)).1
      obtain ⟨u, ρ, ε, hp⟩ := kUM (hmono i) hr
        (fun t ht => ow t (cGV i hi t (Ioo_subset_Icc_self ht)).1) hVi
        (fun t ht => by simpa only [extChartAt_source] using
          (cGV           i hi t (Ioo_subset_Icc_self ht)).2.1)
        (hδ i) (hδ (i + 1)) (hη i) (hη (i + 1)) (hη0 i) (hη0 (i + 1))
        (by rw [← obX i ⟨le_rfl, (hmono i).le⟩]; exact hηv i)
        (by rw [← obX i ⟨(hmono i).le, le_rfl⟩]; exact hηv (i + 1))
      exact ⟨u, ρ, ε, fun _ => hp⟩
    · exact ⟨fun _ => 0, 1, 1, fun h => (hi h).elim⟩
  choose u ρf εf hp using aqP
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
  let ρ := (Finset.range N).inf' hne ρf
  let ε := min ρ ((Finset.range N).inf' hne εf)
  have crX (i : ℕ) (hi : i < N) : ρ ≤ ρf i := Finset.inf'_le _ (Finset.mem_range.mpr hi)
  have hεle (i : ℕ) (hi : i < N) : ε ≤ εf i :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hi))
  have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i hi => (hp i (Finset.mem_range.mp hi)).1
  have hε : 0 < ε := lt_min hρ
    ((Finset.lt_inf'_iff _).mpr fun i hi => (hp i (Finset.mem_range.mp hi)).2.2.1)
  refine ⟨{
    N := N, τ := τ, β := β, u := u, ρ := ρ, ε := ε, k := k, η := η, δ := δ
    N_pos := hN, b9F := hρ, ε_pos := hε, d4U := min_le_left _ _
    k_pos := hk0, jnV := hkN, left := hτ0, right := hτN, corner := hτk
    strict := hmono, agF := fce, smooth := fun i hi => (hp i hi).2.2.2.1
    iG := ?_, base := fun i hi => (hp i hi).2.2.2.2.2.1
    field := fun i hi => (hp i hi).2.2.2.2.2.2.1
    dlv := fun i hi => (hp i hi).2.2.2.2.2.2.2.1
    dlw := fun i hi => (hp i hi).2.2.2.2.2.2.2.2
    δ_pos := hδ, d4V := hη, kU4 := hη0
    cPC := ?_, gqv := ?_, fcc := ?_ }⟩
  · rintro i hi ⟨s, t⟩ ⟨hs, ht⟩
    exact (hp i hi).2.2.2.2.1 (s, t) ⟨⟨by linarith [hs.1, hεle i hi],
      by linarith [hs.2, hεle i hi]⟩, ⟨by linarith [ht.1, crX i hi],
      by linarith [ht.2, crX i hi]⟩⟩
  · intro s
    have hv : V (τ 0) = 0 := by simp only [V, hτ0, if_pos hac.le, hleft]
    simpa only [hτ0] using obW 0 hv s
  · intro s
    have hv : V (τ N) = 0 := by simp only [V, hτN, if_neg (not_le.mpr hcb), hright]
    simpa only [hτN] using obW N hv s
  · intro i hi t ht
    have hρr := (crX i hi).trans_lt (hp i hi).2.1
    have htr : t ∈ Icc (τ i - r) (τ (i + 1) + r) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [extChartAt_source] using (cGV i hi t htr).2.1
end PoincareMT.Conjugate.Realization
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem hL8
    (g : RiemannianMetric n M) (e : Qa ℝ (Fin n) → M)
    (d7 : ∀ u v : Qa ℝ (Fin n),
      g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
      (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ u v) :
    g.zR e 0 = 1 := by
  have acN : Matrix.of (fun i j : Fin n => g.inner (e 0)
      (mfderiv (𝓡 n) (𝓡 n) e 0 (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) e 0 (EuclideanSpace.basisFun (Fin n) ℝ j))) = 1 := by
    ext i j
    rw [Matrix.of_apply, d7]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j
  simp only [zR, acN, Matrix.det_one, Real.sqrt_one]
theorem obA
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    (θ : Qa ℝ (Fin n)) (m : ℕ) {t : ℝ}
    (he : Qj (𝓡 n) (𝓡 n) ∞ e (t • θ))
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) e (t • θ))) :
    Qg ℝ ∞ (fun s : ℝ =>
      s * g.zR e (s • θ) ^ (1 / (m : ℝ))) t := by
  obtain ⟨hρ, hp⟩ := g.aFq he hi
  have w8 : ContDiffAt ℝ ∞ (fun s : ℝ => s • θ) t := by fun_prop
  exact contDiffAt_id.mul
    ((hρ.comp (f := fun s : ℝ => s • θ) t w8).rpow_const_of_ne hp.ne')
theorem tvo
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    (he : Qj (𝓡 n) (𝓡 n) ∞ e 0)
    (d7 : ∀ u v : Qa ℝ (Fin n),
      g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
      (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ u v)
    (θ : Qa ℝ (Fin n)) (m : ℕ) :
    Qk (fun s : ℝ =>
      s * g.zR e (s • θ) ^ (1 / (m : ℝ))) 1 0 := by
  have hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) e 0) := by
    intro u v huv
    have h := d7 (u - v) (u - v)
    simp only [map_sub, huv, sub_self, map_zero] at h
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)
      (E := Qa ℝ (Fin n))).mp h.symm)
  obtain ⟨hρ, hp⟩ := g.aFq he hi
  have w8 : ContDiffAt ℝ ∞ (fun s : ℝ => s • θ) 0 := by fun_prop
  have hρ0 : Qg ℝ ∞ (fun s : ℝ => g.zR e (s • θ)) 0 := by
    have hρ' : Qg ℝ ∞ (g.zR e) ((0 : ℝ) • θ) := by
      simpa only [zero_smul] using hρ
    exact hρ'.comp (f := fun s : ℝ => s • θ) 0 w8
  have hr := hρ0.rpow_const_of_ne (p := 1 / (m : ℝ)) (by simpa using hp.ne')
  simpa [g.hL8 e d7] using!
    (hasDerivAt_id (0 : ℝ)).mul (hr.differentiableAt (by simp)).hasDerivAt
theorem tu6
    (g : RiemannianMetric n M) (e : Qa ℝ (Fin n) → M)
    (θ : Qa ℝ (Fin n)) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    (t * g.zR e (t • θ) ^ (1 / (m : ℝ))) ^ m =
      t ^ m * g.zR e (t • θ) := by
  have hρ : 0 ≤ g.zR e (t • θ) := Real.sqrt_nonneg _
  have hpow : (g.zR e (t • θ) ^ (1 / (m : ℝ))) ^ m =
      g.zR e (t • θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
  rw [mul_pow, hpow]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tvi
    (g : RiemannianMetric n M) (D : aO g)
    {q : ℝ → M} {I : Set ℝ} {a b t : ℝ}
    (hab : a < b) (hI : IsOpen I)
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) (hsub : Icc a b ⊆ I)
    {P F : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hPi : ∀ s ∈ Icc a b, (P s).IsInvertible)
    (hP : ∀ s ∈ Icc a b, ∀ u,
      ContDiffAt ℝ ∞ (af5 q (q s) (fun r => P r u)) s ∧
      afs g q (fun r => P r u) 1 s = 0)
    (hF : ∀ s ∈ I, ∀ u,
      ContDiffAt ℝ ∞ (af5 q (q s) (fun r => F r u)) s)
    (hjac : ∀ s ∈ Icc a b, ∀ u,
      afs g q (afs g q (fun r => F r u) 1) 1 s =
        -D.curvature (q s) (F s u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1))
    (ht : t ∈ Icc a b) :
    let J := fun s => (P s).inverse.comp (F s)
    let K := (P t).inverse.comp ((g.ckV (q t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)).comp (P t))
    HasDerivAt (deriv J) (-(K.comp (J t))) t := by
  let J := fun s => (P s).inverse.comp (F s)
  let K := (P t).inverse.comp ((g.ckV (q t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)).comp (P t))
  change HasDerivAt (deriv J) (-(K.comp (J t))) t
  have hqt (s : ℝ) (hs : s ∈ I) := hq.contMDiffAt (hI.mem_nhds hs)
  have hJ (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ ∞ J s := by
    apply eJD
    intro u
    exact emX (hqt s (hsub hs)) (hPi s hs)
      (fun v => (hP s hs v).1) (hF s (hsub hs) u)
  have hval (s : ℝ) (hs : s ∈ Icc a b) (u : EuclideanSpace ℝ (Fin n)) :
      deriv J s u = (P s).inverse (afs g q (fun r => F r u) 1 s) := by
    have hd := bZL g hab hs hPi (hqt s (hsub hs))
      (hP s hs) ((hF s (hsub hs) u).differentiableAt (by simp))
    have hdu := ((hJ s hs).differentiableAt (by simp)).hasDerivAt.clm_apply
      (hasDerivAt_const s u)
    simpa only [map_zero, add_zero] using hdu.unique hd
  have hV : ContDiffAt ℝ ∞ (deriv J) t :=
    ((hJ t ht).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hder : deriv (deriv J) t = -(K.comp (J t)) := by
    apply ContinuousLinearMap.ext
    intro u
    have hDJ := djR g hI hq
      (fun s hs => hF s hs u) (hsub ht) (mem_extChartAt_source _)
    have hd := bZL g hab ht hPi (hqt t (hsub ht))
      (hP t ht) (hDJ.differentiableAt (by simp))
    rw [hjac t ht u, map_neg] at hd
    have hdw := hd.hasDerivWithinAt.congr (fun s hs => hval s hs u) (hval t ht u)
    have hvu := (hV.differentiableAt (by simp)).hasDerivAt.clm_apply
      (hasDerivAt_const t u)
    have heq := (hvu.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
      (hdw.derivWithin (uniqueDiffOn_Icc hab t ht))
    simp only [map_zero, add_zero] at heq
    rw [heq]
    change -(P t).inverse (D.curvature (q t) (F t u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) =
      -(P t).inverse (g.ckV (q t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (P t ((P t).inverse (F t u))))
    rw [(hPi t ht).self_apply_inverse, g.eKL D]
  exact hder ▸ (hV.differentiableAt (by simp)).hasDerivAt
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sYy (g : RiemannianMetric n M) (p : M)
    (e : Qt (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {v : Qa ℝ (Fin n)} (hv : v ∈ e.source)
    (afr : ∀ w : Qa ℝ (Fin n),
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner p v w)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e v))
    (heq : (f ∘ e) =ᶠ[𝓝 v] (fun w => g.inner p w w)) :
    g.gradient f (e v) = mfderiv (𝓡 n) (𝓡 n) e v ((2 : ℝ) • v) := by
  let E := Qa ℝ (Fin n)
  have hed : e.MDifferentiable (𝓡 n) (𝓡 n) := ⟨
    fun y hy => (he y hy).mdifferentiableWithinAt (by simp),
    fun y hy => (hei y hy).mdifferentiableWithinAt (by simp)⟩
  have hinv : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := ⟨hed.mfderiv hv, rfl⟩
  apply (g.akx (e v)).injective
  ext z
  let w := (mfderiv (𝓡 n) (𝓡 n) e v).inverse z
  have hw : mfderiv (𝓡 n) (𝓡 n) e v w = z := hinv.self_apply_inverse z
  have hd := congrArg (fun L => L w) (Poincare.aMc heq)
  rw [mvfderiv_comp v (hf.mdifferentiableAt (by simp)) (hed.mdifferentiableAt hv)] at hd
  simp only [ContinuousLinearMap.comp_apply, hw] at hd
  have afR : fderiv ℝ (fun y : E => g.inner p y y) v w = 2 * g.inner p v w := by
    have h := ((g.inner p : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt).clm_apply
      (hasFDerivAt_id v)
    dsimp only [id] at h
    trans g.inner p v w + g.inner p w v
    · exact congrArg (fun A : E →L[ℝ] ℝ => A w) h.fderiv
    rw [g.symm p w v]
    ring
  have glS : mvfderiv (𝓡 n) (fun y : E => g.inner p y y) v w =
      2 * g.inner p v w := by
    simp +instances only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    exact afR
  rw [glS] at hd
  rw [g.aha, ← hw, map_smul, map_smul, smul_apply, smul_eq_mul, afr]
  rw [← hw] at hd
  exact hd
theorem sB6 [T3Space M]
    [PreconnectedSpace M] (g : RiemannianMetric n M) (p : M)
    {f : M → ℝ} (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {X : (y : M) → Qb (𝓡 n) y}
    (aoS : f =ᶠ[𝓝 p] (fun y => (g.edist y p).toReal ^ 2))
    (aaL : ∀ᶠ y in 𝓝 p, X y = (1 / 2 : ℝ) • g.gradient f y) :
    ∃ (e : Qt (Qa ℝ (Fin n)) M) (r : ℝ),
      0 < r ∧ e 0 = p ∧ Metric.ball 0 r ⊆ e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      ∀ v ∈ Metric.ball 0 r,
        X (e v) = mfderiv (𝓡 n) (𝓡 n) e v v := by
  let := g.toMetricSpace
  let E := Qa ℝ (Fin n)
  obtain ⟨e, h0, he0, he, hei, afr, _⟩ := g.eHQ p
  obtain ⟨a, ha, hsource, hdist⟩ :=
    g.fDr p e h0 he0 he hei afr
  have hnorm : Qq (fun v : E => g.cV p v) := by
    unfold cV
    exact Real.continuous_sqrt.comp
      ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
  have cQ : ∀ᶠ v : E in 𝓝 0, g.cV p v < a :=
    (isOpen_lt hnorm continuous_const).mem_nhds (by simpa [cV] using ha)
  have bZ3 : Tendsto e (𝓝 0) (𝓝 p) := by
    simpa only [ContinuousAt, he0] using e.continuousAt h0
  have afR : (f ∘ e) =ᶠ[𝓝 (0 : E)] (fun v => g.inner p v v) := by
    filter_upwards [cQ, bZ3.eventually aoS] with v hv heq
    change f (e v) = _
    rw [heq]
    have hd : (g.edist (e v) p).toReal = g.cV p v := by
      change dist (e v) p = _
      rw [dist_comm, g.toMetricSpace_dist, hdist v hv]
      exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
    rw [hd]
    exact Real.sq_sqrt (by
      by_cases hv0 : v = 0
      · simp [hv0]
      · exact (g.pos p v hv0).le)
  have z4 : {v : E | v ∈ e.source ∧
      X (e v) = (1 / 2 : ℝ) • g.gradient f (e v) ∧
      f (e v) = g.inner p v v} ∈ 𝓝 0 := by
    filter_upwards [e.open_source.mem_nhds h0, bZ3.eventually aaL, afR]
      with v hv hX hq
    exact ⟨hv, hX, hq⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp z4
  refine ⟨e, r, hr, he0, fun v hv => (hball hv).1, he, hei, ?_⟩
  intro v hv
  have heq : (f ∘ e) =ᶠ[𝓝 v] (fun w => g.inner p w w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
    exact (hball hw).2.2
  rw [(hball hv).2.1,
    g.sYy p e he hei (hball hv).1
      (afr v (hball hv).1) (hf _) heq, map_smul, smul_smul]
  norm_num
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
open ah8 Poincare.Riemannian.aVo
variable {E : Type*} [Ql E] [Qw ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
def eol (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (T : E → E →L[ℝ] E) (x d : E) : E →L[ℝ] E :=
  (T x).inverse.comp (fderiv ℝ T x d + (Γ x d).comp (T x))
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem kOw
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {T : E → E →L[ℝ] E} (hT : Qi ℝ ∞ T)
    (hTv : ∀ x v, T x v = field Γ v x) (x d v : E) :
    eol Γ T x d v =
      (T x).inverse (awb Γ (field Γ v) x d) := by
  have hd := ((hT.differentiable (by simp)).differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).fderiv
  have he : (fun y => T y v) = field Γ v := funext fun y => hTv y v
  rw [he] at hd
  have hv := congrArg (fun L => L d) hd
  simp only [ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] at hv
  simp only [eol, ContinuousLinearMap.comp_apply, add_apply,
    awb, hv, hTv]
omit [FiniteDimensional ℝ E] in
theorem sZf
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {T : E → E →L[ℝ] E} (hT : Qi ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible) (x d w : E)
    (hpar : fderiv ℝ T x d = -(Γ x d).comp (T x)) :
    fderiv ℝ (fun y => (T y).inverse w) x d =
      (T x).inverse (Γ x d w) := by
  have h := jjH (Γ := Γ) (q := id)
    (V := fun _ : E => w) (p := x) (d := d) (differentiableAt_const w)
    (hT.differentiable (by simp)).differentiableAt (hTi x)
    (by simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using hpar)
  simpa only [aco, fderiv_const_apply, zero_apply, fderiv_id,
    ContinuousLinearMap.id_apply, zero_add, id_eq] using h
theorem nYP
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qi ℝ ∞ Γ)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0) (x : E) :
    field Γ x x = x := by
  have hY := dNl hΓ x
  have hYd (t : ℝ) : Qk (fun s : ℝ => field Γ x (s • x))
      (-(Γ (t • x) x (field Γ x (t • x)))) t := by
    have hd := (hY.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
    have hp := fFc hΓ x x t
    simpa only [Function.comp_def, id_eq, one_smul,
      eq_neg_of_add_eq_zero_left hp] using hd
  have hA : Qq (fun t : ℝ => -(Γ (t • x) x)) :=
    ((hΓ.continuous.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).neg
  have heq := Poincare.ODE.aOT.fa9
    (A := fun t : ℝ => -(Γ (t • x) x)) (a := -2) (b := 2) (h₀ := 0)
    (Z₂ := fun _ : ℝ => x) (by norm_num) hA.continuousOn
    (fun t _ => hYd t)
    (fun t _ => by simpa only [neg_apply, ow x t, neg_zero] using hasDerivAt_const t x)
    (by simp [goh hΓ]) (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
  simpa only [one_smul] using heq
theorem sZg
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qi ℝ ∞ Γ)
    (hsymm : ∀ x v w : E, Γ x v w = Γ x w v)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0)
    {T : E → E →L[ℝ] E} (hT : Qi ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field Γ v x) (x w : E) :
    fderiv ℝ (fun y => (T y).inverse w) x x + (T x).inverse w =
      w + eol Γ T x w x := by
  have hrad (y : E) : T y y = y :=
    (hTv y y).trans (nYP hΓ ow y)
  have hd := ((hT.differentiable (by simp)).differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_id x)).fderiv
  simp only [id_eq] at hd
  rw [show (fun y => T y y) = id from funext hrad, fderiv_id] at hd
  have hw := congrArg (fun L => L w) hd
  simp only [ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at hw
  have hw' := congrArg (T x).inverse hw
  simp only [map_add, (hTi x).inverse_apply_self] at hw'
  have hpar : fderiv ℝ T x x = -(Γ x x).comp (T x) := by
    simpa only [one_smul] using kOy hΓ hT hTv x 1
  rw [sZf hT hTi x x w hpar]
  simp only [eol, ContinuousLinearMap.comp_apply, add_apply,
    hrad, map_add]
  rw [hsymm x w x, hw']
  abel
omit [FiniteDimensional ℝ E] in
theorem nY5
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qi ℝ ∞ Γ)
    {T : E → E →L[ℝ] E} (hT : Qi ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible) :
    Qi ℝ ∞ (fun z : E × (E × E) =>
      eol Γ T z.1 z.2.1 z.2.2) := by
  have hInv : Qi ℝ ∞ (fun x => (T x).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hTi x).contDiffAt_map_inverse.comp x hT.contDiffAt
  have hdT : ContDiff ℝ ∞ (fderiv ℝ T) := hT.fderiv_right (by simp)
  change ContDiff ℝ ∞ (fun z : E × (E × E) => (T z.1).inverse
    (fderiv ℝ T z.1 z.2.1 z.2.2 + Γ z.1 z.2.1 (T z.1 z.2.2)))
  exact (hInv.comp contDiff_fst).clm_apply
    (((hdT.comp contDiff_fst).clm_apply contDiff_snd.fst |>.clm_apply contDiff_snd.snd).add
      (((hΓ.comp contDiff_fst).clm_apply contDiff_snd.fst).clm_apply
        ((hT.comp contDiff_fst).clm_apply contDiff_snd.snd)))
theorem sZh
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qi ℝ ∞ Γ)
    (hsymm : ∀ x v w : E, Γ x v w = Γ x w v)
    (ow : ∀ x : E, ∀ t : ℝ, Γ (t • x) x x = 0)
    {T : E → E →L[ℝ] E} (hT : Qi ℝ ∞ T)
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field Γ v x) (x w : E) :
    (T x).inverse w = w +
      ∫ t : ℝ in 0..1, eol Γ T (t • x) w (t • x) := by
  have hInv : Qi ℝ ∞ (fun y => (T y).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (hTi y).contDiffAt_map_inverse.comp y hT.contDiffAt
  have hA : Qi ℝ ∞ (fun y => (T y).inverse w) :=
    hInv.clm_apply contDiff_const
  let F : ℝ → E := fun t => eol Γ T (t • x) w (t • x)
  have hF : Qq F :=
    (nY5 hΓ hT hTi).continuous.comp
      ((continuous_id.smul continuous_const).prodMk
        (continuous_const.prodMk (continuous_id.smul continuous_const)))
  have hd (t : ℝ) : Qk (fun s : ℝ => s • (T (s • x)).inverse w)
      (w + F t) t := by
    have h := (hA.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
    have hh := (hasDerivAt_id t).smul h
    have he := sZg hΓ hsymm ow hT hTi hTv (t • x) w
    rw [map_smul] at he
    convert hh using 1
    · rfl
    · simpa only [id_eq, one_smul, Function.comp_def, F] using he.symm
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((continuous_const.add hF).intervalIntegrable (a := 0) (b := 1))
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hF.intervalIntegrable (a := 0) (b := 1))] at hint
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul, zero_smul,
    F] using hint.symm
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.abq
open Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem sZq
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (x w : Qa ℝ (Fin n)) :
    w = ∑ a, b.repr ((T x).inverse w) a •
      field (aaZ g.jd) (b a) x := by
  have h := congrArg (T x) (b.sum_repr ((T x).inverse w))
  rw [(hTi x).self_apply_inverse] at h
  simp only [map_sum, map_smul] at h
  simpa only [hTv] using h.symm
private theorem nZb
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    {k : ℕ} (A : MultilinearMap ℝ (fun _ : Fin k => Qa ℝ (Fin n)) ℝ)
    (x : Qa ℝ (Fin n)) (V : Fin k → Qa ℝ (Fin n)) (i : Fin k) :
    A V = ∑ a, b.repr ((T x).inverse (V i)) a *
      A (Function.update V i (field (aaZ g.jd) (b a) x)) := by
  classical
  have h := congrArg (fun w => A (Function.update V i w))
    (sZq b hTi hTv x (V i))
  simpa only [Function.update_eq_self, MultilinearMap.map_update_sum,
    MultilinearMap.map_update_smul, smul_eq_mul] using h
theorem sZr
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (m : ℕ) (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x d : Qa ℝ (Fin n)) :
    fderiv ℝ (bu7 D m v) x d =
      (∑ a, b.repr ((T x).inverse d) a *
        bu7 D (m + 1) (Fin.cons (b a) v) x) +
      ∑ i, ∑ a, b.repr ((T x).inverse
        (awb (aaZ g.jd)
          (field (aaZ g.jd) (v i)) x d)) a *
        bu7 D m (Function.update v i (b a)) x := by
  classical
  rw [sYz]
  obtain ⟨A, hA⟩ := (D.bdw
    D.cYF m).1 x
  obtain ⟨B, hB⟩ := (D.bdw
    D.cYF (m + 1)).1 x
  congr 1
  · have h := nZb b hTi hTv B x
      (Fin.cons d (fun i => field (aaZ g.jd) (v i) x)) 0
    simp only [Fin.cons_zero, Fin.update_cons_zero] at h
    simp only [bu7, hB]
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    congr 2
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  · apply Finset.sum_congr rfl
    intro i _
    let V : Fin (4 + m) → Qa ℝ (Fin n) :=
      fun j => field (aaZ g.jd) (v j) x
    let w : Qa ℝ (Fin n) :=
      awb (aaZ g.jd)
        (field (aaZ g.jd) (v i)) x d
    change D.aaC D.wX m x
      (Function.update V i w) = _
    refine (hA _).trans ((nZb b hTi hTv A x
      (Function.update V i w) i).trans ?_)
    apply Finset.sum_congr rfl
    intro a _
    simp only [Function.update_self, Function.update_idem, bu7, hA]
    congr 2
    funext j
    by_cases hj : j = i <;> simp [hj, V]
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.abq
open ah8 Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem jjN
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    (v : Qa ℝ (Fin n)) :
    g.cV 0 v = ‖v‖ := by
  unfold RiemannianMetric.cV
  rw [h0, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem sZ1 (D : aO g)
    {x : Qa ℝ (Fin n)}
    (ai3 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      D.laplacian (fun z : Qa ℝ (Fin n) => z i) y = 0)
    {a b K : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (kq : D.iQ x ≤ K) (u v : Qa ℝ (Fin n)) :
    |D.laplacian (fun y => g.inner y u v) x| ≤
      (2 * (n : ℝ) * K * b + (32 * (n : ℝ) ^ 2 * b / a ^ 3) *
        ‖fderiv ℝ g.jd x‖ ^ 2) * ‖u‖ * ‖v‖ := by
  rw [D.sZ2 ai3 u v]
  calc
    _ ≤ |-2 * D.e4 x u v| + |2 * D.fFl x u v| :=
      abs_add_le _ _
    _ = 2 * |D.e4 x u v| + 2 * |D.fFl x u v| := by
      simp only [abs_mul]
      norm_num
    _ ≤ 2 * ((n : ℝ) * K * b * ‖u‖ * ‖v‖) +
        2 * ((16 * (n : ℝ) ^ 2 * b / a ^ 3) *
          ‖fderiv ℝ g.jd x‖ ^ 2 * ‖u‖ * ‖v‖) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (D.sZ3 x
          (zero_le_one.trans hb) j4 kq u v) (by norm_num))
        (mul_le_mul_of_nonneg_left (D.sZ4 x
          ha ha1 hb jG j4 u v) (by norm_num))
    _ = _ := by ring
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open ah8 aOe
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem s0u
    (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {R K : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ u w, g.c7 e 0 u w = inner ℝ u w)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, D.iQ (e (t • v)) ≤ K)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    (w : Qa ℝ (Fin n)) :
    |g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) - ‖w‖| ≤
      ((K * ‖v‖ ^ 2) * Real.exp (max 1 (K * ‖v‖ ^ 2)) / 6) * ‖w‖ := by
  let γ : ℝ → M := fun t => e (t • v)
  let J : (t : ℝ) → Qb (𝓡 n) (γ t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
  obtain ⟨S, a, hS, h0, ha, aev, hdomain⟩ :=
    kOx hv w
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hsmooth : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => e (z.2 • (v + z.1 • w))) (S ×ˢ Ioo (-a) a) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact fun z hz => hdomain z.1 hz.1 z.2 hz.2
  have be4 : ∀ s ∈ S,
      g.og (fun t : ℝ => e (t • (v + s • w))) (Ioo (-a) a) := by
    intro s hs t ht
    exact ow _ (aev s hs) t (hdomain s hs t ht)
  have hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-a) a) := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · intro t ht
      change t • v ∈ Metric.ball 0 R
      simpa only [zero_smul, add_zero] using hdomain 0 h0 t ht
  have hJ : ∀ t ∈ Ioo (-a) a, Qg ℝ ∞ (af5 γ (γ t) J) t := by
    intro t ht
    apply nYS Metric.isOpen_ball he v w
    simpa only [zero_smul, add_zero] using hdomain 0 h0 t ht
  have hjac : ∀ t ∈ Ioo (-a) a,
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
    intro t ht
    have hj := eJo g D hS isOpen_Ioo h0 hsmooth be4 ht
    dsimp only at hj
    rw [show v + (0 : ℝ) • w = v by simp] at hj
    exact eq_neg_of_add_eq_zero_left hj
  have hJ0 : J 0 = 0 := dMn e v w
  obtain ⟨P, hP0, hPi, hP, hpair, hbound⟩ :=
    fa6.jjG D (by norm_num : (0 : ℝ) < 1)
      isOpen_Ioo hγ hJ hsub hjac hK hc hJ0
  have hR : 0 < R := (norm_nonneg v).trans_lt (by simpa using hv)
  have oC := g.kOs
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))) hnorm v w
  have j6 := d2X v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change g.cV (γ 0) (afs g γ J 1 0) = ‖w‖ at oC
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at j6
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have aeF : g.cV (γ 0) ((P 1).inverse (J 1)) =
      g.cV (γ 1) (J 1) := by
    have hp := hpair 1 hone ((P 1).inverse (J 1)) ((P 1).inverse (J 1))
    rw [(hPi 1 hone).self_apply_inverse] at hp
    exact congrArg Real.sqrt hp.symm
  have ano :
      |g.cV (γ 0) ((P 1).inverse (J 1)) -
        g.cV (γ 0) (afs g γ J 1 0)| ≤
      g.cV (γ 0)
        ((show TangentSpace (𝓡 n) (γ 0) from (P 1).inverse (J 1)) -
          afs g γ J 1 0) := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hn (u : Qb (𝓡 n) (γ 0)) : g.cV (γ 0) u = ‖u‖ := by
      change Real.sqrt (inner ℝ u u) = ‖u‖
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    simp only [hn]
    exact abs_norm_sub_norm_le _ _
  have awd := (hbound 1 hone).1
  simp only [mul_one, one_pow, one_smul] at awd
  have zL := ano.trans awd
  rw [aeF, oC, j6] at zL
  have hpoint : γ 1 = e v := by simp [γ]
  have s0v : g.cV (γ 1) (mfderiv (𝓡 n) (𝓡 n) e v w) =
      g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w) :=
    congrArg (fun x : M => g.cV x
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)) hpoint
  rw [s0v] at zL
  exact zL
theorem nYJ
    (g : RiemannianMetric n M) (D : aO g)
    {e : EuclideanSpace ℝ (Fin n) → M} {R K : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ u w, g.c7 e 0 u w = inner ℝ u w)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, D.iQ (e (t • v)) ≤ K)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    (w : EuclideanSpace ℝ (Fin n)) :
    let δ := (K * ‖v‖ ^ 2) * Real.exp (max 1 (K * ‖v‖ ^ 2)) / 6
    |g.c7 e v w w - ‖w‖ ^ 2| ≤ δ * (2 + δ) * ‖w‖ ^ 2 := by
  let δ := (K * ‖v‖ ^ 2) * Real.exp (max 1 (K * ‖v‖ ^ 2)) / 6
  let N := g.cV (e v) (mfderiv (𝓡 n) (𝓡 n) e v w)
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK 0 (by simp))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have zL : |N - ‖w‖| ≤ δ * ‖w‖ :=
    g.s0u D he hnorm ow hv hK hc w
  have hsum : N + ‖w‖ ≤ (2 + δ) * ‖w‖ := by
    have hh := (abs_le.mp zL).2
    nlinarith only [hh]
  have hpos : 0 ≤ g.c7 e v w w := by
    change 0 ≤ g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v w)
      (mfderiv (𝓡 n) (𝓡 n) e v w)
    by_cases hz : mfderiv (𝓡 n) (𝓡 n) e v w = 0
    · simp [hz]
    · exact (g.pos _ _ hz).le
  have aek : g.c7 e v w w = N ^ 2 :=
    (Real.sq_sqrt hpos).symm
  change _ ≤ δ * (2 + δ) * ‖w‖ ^ 2
  rw [aek, show N ^ 2 - ‖w‖ ^ 2 = (N - ‖w‖) * (N + ‖w‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hN (norm_nonneg w))]
  calc
    _ ≤ (δ * ‖w‖) * ((2 + δ) * ‖w‖) :=
      mul_le_mul zL hsum (add_nonneg hN (norm_nonneg w)) (by positivity)
    _ = _ := by ring
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped ContDiff NNReal ENNReal
namespace PoincareMT.atf
open Poincare.acI.Interior
private theorem s4k
    {E F : Type*} [Ql E] [Ql F]
    {f : E → F} {H : ℝ≥0}
    (hf : ∀ x y, ‖f x - f y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) :
    HolderWith H (1 / 2) f := by
  intro x y
  rw [edist_nndist, edist_nndist,
    ← ENNReal.coe_rpow_of_nonneg _ (show (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) by positivity),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm] using hf x y
theorem s37 {n : ℕ} (hn : 2 ≤ n) :
    let V := EuclideanSpace ℝ (Fin n)
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ L U M B : ℝ≥0,
      ∃ H : ℝ≥0, 0 < H ∧
      ∀ (E : V → V →L[ℝ] V) (u : V → ℝ),
        ContDiff ℝ ∞ E → ContDiff ℝ ∞ u → HasCompactSupport u →
        (∀ x, ‖E x‖ ≤ ε) → HolderWith L (1 / 2) E →
        (∀ x, ‖u x‖ ≤ U) → (∀ x, ‖fderiv ℝ u x‖ ≤ M) →
        (∀ x, ‖dNw u (dkK E u)
          (EuclideanSpace.basisFun (Fin n) ℝ) x‖ ≤ B) →
        HolderWith H (1 / 2) (fderiv ℝ u) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨C, hC, alz⟩ := s3u
    (V := EuclideanSpace ℝ (Fin n)) (F := ℝ) (ι := Fin n)
  obtain ⟨T, hT, ayH⟩ := s3h
    (V := EuclideanSpace ℝ (Fin n)) (F := ℝ)
  let c : ℝ≥0 := ⟨C, (zero_le_one.trans hC)⟩
  let d : ℝ≥0 := ⟨T, hT⟩
  have hc : 0 < c := by change (0 : ℝ) < C; linarith
  have hn' : 0 < (n : ℝ≥0) := by exact_mod_cast (show 0 < n by omega)
  let ε : ℝ≥0 := (2 * c * n)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have cQ : c * n * ε = 1 / 2 := by
    dsimp [ε]
    field_simp
    <;> ring
  refine ⟨ε, hε, fun L U M B => ?_⟩
  let b : ℝ≥0 := c * (d * U + B + n * L * M)
  refine ⟨max 1 (b / (1 - (1 / 2 : ℝ≥0))),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun E u hE hu huc b4C s4l cOh hdu hres => ?_⟩
  have hfinal : HolderWith (b / (1 - (1 / 2 : ℝ≥0))) (1 / 2) (fderiv ℝ u) := by
    apply s4m hu huc (by norm_num)
    intro H hH
    let Q := dkK E u
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let G := dNw u Q e
    have hQ (i) : ContDiff ℝ ∞ (Q i) := s4n hE hu i
    have hQc (i) : HasCompactSupport (Q i) := s4o E huc i
    have hG : ContDiff ℝ ∞ G := s3i e hu hQ
    have hGc : HasCompactSupport G := s3j e huc hQc
    let K : ℝ≥0 := d * U + B
    let hlZ : ℝ≥0 := ε * H + L * M
    have aDS (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) (x) :
        ‖fFv u G (x, s)‖ ≤ K := by
      exact ayH u G U B U.coe_nonneg B.coe_nonneg cOh hres (x, s)
    have kPH (i : Fin n) (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) :
        HolderWith hlZ (1 / 2) (fun x => cO5 (Q i) (x, s)) :=
      s3g
        (s4p s4l hH b4C hdu i) s
    have hcoef : c * (K + n * hlZ) = (1 / 2 : ℝ≥0) * H + b := by
      calc
        _ = (c * n * ε) * H + b := by dsimp [K, hlZ, b]; ring
        _ = _ := by rw [cQ]
    apply s4k
    intro x y
    have h := alz (cO5 u) (fFv u G)
      (fun i => cO5 (Q i)) e
      (hkY hu) (n03 huc)
      (s3c u) (s3a hu hG)
      (s3b huc hGc)
      (fun i => hkY (hQ i))
      (fun i => n03 (hQc i))
      (fun i => (e.norm_eq_one i).le)
      (s3l e hu hQ)
      1 zero_lt_one le_rfl K hlZ aDS kPH x y
    have sO : (fun z => cO5 u (z, 1)) = u := funext (s3d u)
    rw [sO, Fintype.card_fin] at h
    have kPI : C * ((K : ℝ) + (n : ℝ) * (hlZ : ℝ)) =
        (((1 / 2 : ℝ≥0) * H + b : ℝ≥0) : ℝ) := by
      have hc' := congrArg (fun z : ℝ≥0 => (z : ℝ)) hcoef
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_mul] at hc'
      dsimp [c] at hc'
      have hcc : (c : ℝ) = C := by rfl
      rw [hcc] at hc'
      exact hc'
    rwa [kPI] at h
  exact hfinal.mono (le_max_right _ _)
end PoincareMT.atf
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff
namespace PoincareMT.atf
variable {n : ℕ}
theorem s32
    {E F : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {u : Qa ℝ (Fin n) → ℝ} {U : Set (Qa ℝ (Fin n))}
    (hsupp : tsupport u ⊆ U) (hEF : EqOn E F U) (i : Fin n) :
    dkK E u i = dkK F u i := by
  funext x
  by_cases hx : x ∈ U
  · simp only [dkK, hEF hx]
  · have hxu : x ∉ tsupport u := fun h => hx (hsupp h)
    have hdu : fderiv ℝ u x = 0 := fderiv_of_notMem_tsupport ℝ hxu
    simp [dkK, gradient, hdu]
end PoincareMT.atf
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem n1t
    (D : aO g) {u : Qa ℝ (Fin n) → ℝ}
    {E : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {U : Set (Qa ℝ (Fin n))} (hu : Qi ℝ ∞ u)
    (hsupp : tsupport u ⊆ U)
    (hE : EqOn E (fun x => ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) -
      g.a7y x) U) (x : Qa ℝ (Fin n)) :
    Poincare.acI.Interior.dNw u
      (atf.dkK E u) (EuclideanSpace.basisFun (Fin n) ℝ) x =
      g.zR id x * D.laplacian u x := by
  have aqc (i : Fin n) := atf.s32 hsupp hE i
  unfold Poincare.acI.Interior.dNw
  simp_rw [aqc]
  change Poincare.acI.Interior.Kernel.cGD (fderiv ℝ (fderiv ℝ u) x) -
    (∑ i, fderiv ℝ (fun y =>
      ((ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) -
        g.a7y y) (_root_.gradient u y)) i) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) = _
  rw [D.s33 hu]
  ring
theorem s34
    (D : aO g) {u : Qa ℝ (Fin n) → ℝ}
    {E : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {U : Set (Qa ℝ (Fin n))} (hu : Qi ℝ ∞ u)
    (hsupp : tsupport u ⊆ U)
    (hE : EqOn E (fun x => ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) -
      g.a7y x) U)
    {x : Qa ℝ (Fin n)} (hx : x ∉ tsupport u) :
    Poincare.acI.Interior.dNw u
      (atf.dkK E u) (EuclideanSpace.basisFun (Fin n) ℝ) x = 0 := by
  rw [D.n1t hu hsupp hE,
    D.dML hx, mul_zero]
theorem s35
    (D : aO g) {u : Qa ℝ (Fin n) → ℝ}
    {E : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {U : Set (Qa ℝ (Fin n))} (hu : Qi ℝ ∞ u)
    (hsupp : tsupport u ⊆ U)
    (hE : EqOn E (fun x => ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) -
      g.a7y x) U)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ tsupport u, |g.zR id x * D.laplacian u x| ≤ B)
    (x : Qa ℝ (Fin n)) :
    ‖Poincare.acI.Interior.dNw u
      (atf.dkK E u) (EuclideanSpace.basisFun (Fin n) ℝ) x‖ ≤ B := by
  by_cases hx : x ∈ tsupport u
  · rw [D.n1t hu hsupp hE,
      Real.norm_eq_abs]
    exact hB x hx
  · rw [D.s34
      hu hsupp hE hx, norm_zero]
    exact hB0
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle BigOperators
namespace PoincareMT.atf
theorem s3N {n : ℕ} (hn : 2 ≤ n)
    {R a b K G : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hG : 0 ≤ G) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        ∀ f : Qa ℝ (Fin n) → ℝ, Qi ℝ ∞ f →
          (∀ x ∈ Metric.ball 0 R, D.laplacian f =ᶠ[𝓝 x] fun _ => 0) →
          (∀ x ∈ Metric.ball 0 R, g.cV x (D.gradient f x) ≤ G) →
          ∀ z ∈ Metric.ball 0 (R / 8),
            g.acp (k := 2) (fun y v => D.k8 f y (v 0) (v 1)) z ≤ L := by
  obtain ⟨A, hA, aqD⟩ := s3G (n := n) ha hb
  obtain ⟨M, hM, aJx⟩ := s3B hn ha hb hK
  let r := R / 4
  let ρ := R / 2
  let V := volume.real (Metric.closedBall (0 : Qa ℝ (Fin n)) ρ)
  let s := (1 + Real.sqrt ((n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * K ^ 2 * G ^ 2)) * r
  let C := M * r ^ (-(n : ℝ)) *
    (A * (K + (ρ ^ 2)⁻¹) * G ^ 2 * V + V * s ^ 2)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hC : 0 ≤ C := by dsimp only [C, V]; positivity
  refine ⟨Real.sqrt C + 1, by linarith [Real.sqrt_nonneg C],
    fun g D hell kq f hf ai3 oR z hz => ?_⟩
  let H : r6 n (Qa ℝ (Fin n)) 2 :=
    fun y v => D.k8 f y (v 0) (v 1)
  let Q := g.aHk H H
  have hH : vX H :=
    D.dMK (contMDiff_iff_contDiff.mpr hf)
  have hQ : Qq Q := (D.eJy hH hH).continuous
  have hQ0 (x) : 0 ≤ Q x := g.hk7 H x
  have hrR : Metric.ball (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by dsimp only [r]; linarith)
  have hz' : ‖z‖ < r / 2 := by
    have hz0 : ‖z‖ < R / 8 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    dsimp only [r]
    linarith
  have hball : Metric.closedBall z (r / 2) ⊆ Metric.ball 0 r := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x - z‖ ≤ r / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have htri := norm_add_le (x - z) z
    rw [sub_add_cancel] at htri
    linarith
  have n1n := aJx r hr (by dsimp only [r]; linarith) g D
    (fun x hx => hell x (hrR hx)) (fun x hx => kq x (hrR hx)) G hG f hf
    (fun x hx => ai3 x (hrR hx)) (fun x hx => oR x (hrR hx)) z hball
  change Q z + s ^ 2 ≤ M * r ^ (-(n : ℝ)) *
    ((∫ x in Metric.closedBall z (r / 2), Q x) +
      volume.real (Metric.closedBall z (r / 2)) * s ^ 2) at n1n
  have hρ2 : 2 * ρ = R := by dsimp only [ρ]; ring
  have n1o := aqD ρ hρ K hK g D
    (by simpa only [hρ2] using hell) (by simpa only [hρ2] using kq)
    f hf G hG (by simpa only [hρ2] using oR) (by simpa only [hρ2] using ai3)
  have hk8 : ρ / 2 = r := by dsimp only [ρ, r]; ring
  rw [hk8] at n1o
  have al5 : (∫ x in Metric.closedBall (0 : Qa ℝ (Fin n)) r, Q x) ≤
      A * (K + (ρ ^ 2)⁻¹) * G ^ 2 * V := by
    simpa [Q, H, V, RiemannianMetric.aHk, pow_two] using n1o
  have hsub : Metric.closedBall z (r / 2) ⊆ Metric.closedBall 0 r :=
    hball.trans Metric.ball_subset_closedBall
  have kPE : (∫ x in Metric.closedBall z (r / 2), Q x) ≤
      A * (K + (ρ ^ 2)⁻¹) * G ^ 2 * V := by
    refine (setIntegral_mono_set
      (hQ.continuousOn.integrableOn_compact (isCompact_closedBall 0 r))
      (Filter.Eventually.of_forall hQ0)
      (Filter.Eventually.of_forall (fun x hx => hsub hx))).trans al5
  have hvol : volume.real (Metric.closedBall z (r / 2)) ≤ V := by
    apply measureReal_mono (hsub.trans (Metric.closedBall_subset_closedBall ?_))
      (isCompact_closedBall (0 : Qa ℝ (Fin n)) ρ).measure_lt_top.ne
    dsimp only [r, ρ]
    linarith
  have hQC : Q z ≤ C := by
    refine (le_add_of_nonneg_right (sq_nonneg s)).trans (n1n.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add kPE (mul_le_mul_of_nonneg_right hvol (sq_nonneg s))
  have hnorm : g.acp H z ≤ Real.sqrt C := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
    change g.acp H z ^ 2 ≤ Real.sqrt C ^ 2
    rw [Real.sq_sqrt hC, ← g.n1p]
    exact hQC
  exact hnorm.trans (le_add_of_nonneg_right zero_le_one)
theorem n1q {n : ℕ} (hn : 2 ≤ n)
    {R a b K : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        (∀ x ∈ Metric.ball 0 R, ∀ i : Fin n,
          D.laplacian (fun y : Qa ℝ (Fin n) => y i) x = 0) →
        ∀ x ∈ Metric.ball 0 (R / 8), ‖fderiv ℝ g.jd x‖ ≤ B := by
  obtain ⟨L, hL, hbound⟩ := s3N hn hR hR1 ha hb hK
    (Real.sqrt_nonneg (1 / a))
  refine ⟨2 * Real.sqrt n * L * b ^ 2 + 1, by positivity,
    fun g D hell kq ai3 x hx => ?_⟩
  have hxR : x ∈ Metric.ball (0 : Qa ℝ (Fin n)) R :=
    Metric.ball_subset_ball (by linarith) hx
  have jU (i : Fin n) : g.acp (k := 2)
      (fun y v => D.k8 (fun z : Qa ℝ (Fin n) => z i) y (v 0) (v 1)) x ≤ L := by
    apply hbound g D hell kq _ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      (fun y hy => ?_) (fun y hy => ?_) x hx
    · filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact ai3 z hz i
    · have r8 : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simpa only [EuclideanSpace.coe_proj, one_mul] using PiLp.norm_apply_le v i
      have zQ := kOT D
        (EuclideanSpace.proj (𝕜 := ℝ) i) y ha (fun v => (hell y hy v).1)
      rw [ContinuousLinearMap.fderiv] at zQ
      have cOK := zQ.trans (div_le_div_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr r8) ha.le)
      simpa only [one_pow, RiemannianMetric.cV] using Real.sqrt_le_sqrt cOK
  exact (D.s2d x hb
    (zero_le_one.trans hL) (fun v => (hell x hxR v).2) jU).trans
      (le_add_of_nonneg_right zero_le_one)
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal BigOperators
namespace PoincareMT.atf
theorem s13 {n : ℕ} (hn : 2 ≤ n)
    {a b K : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R r : ℝ, 0 < r → r ≤ 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Metric.ball 0 R →
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 r, ∀ v : EuclideanSpace ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 r, D.iQ x ≤ K) →
        ∀ z : EuclideanSpace ℝ (Fin n), Metric.closedBall z (r / 2) ⊆ Metric.ball 0 r →
        ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
          (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          ContDiffOn ℝ ∞ f (Metric.ball 0 R) → ContDiff ℝ ∞ X →
          (∀ x ∈ Metric.ball 0 R, D.laplacian f x = 0) →
          ∀ B s : ℝ, 0 < s → r ^ 2 * (n : ℝ) * K * B ≤ s →
            (∀ x ∈ Metric.ball 0 r, g.cV x (X x) ≤ B) →
            (∀ x ∈ Metric.ball 0 r,
              (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
                (D.connection X x (g.orthonormalBasis x i))) ≤ (s / r) ^ 2) →
            let V := fun x => (show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x
            g.inner z (V z) (V z) + s ^ 2 ≤
              C * r ^ (-(n : ℝ)) *
                ((∫ x in Metric.closedBall z (r / 2), g.inner x (V x) (V x)) +
                  volume.real (Metric.closedBall z (r / 2)) * s ^ 2) := by
  obtain ⟨C, hC, aJx⟩ := s1X hn ha hb hK
  refine ⟨C, hC, fun R r hr hr1 hclosed g D hell kq z hball f X hf hX ai3
    B s hs jg hXB hXE => ?_⟩
  obtain ⟨F, hF, -, hFf⟩ := Poincare.acI.Interior.cYK
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r) Metric.isOpen_ball hclosed hf
  have kO4 (x) (hx : x ∈ Metric.ball 0 r) :
      D.laplacian F =ᶠ[𝓝 x] fun _ => 0 := by
    have an3 := Metric.ball_subset_closedBall hx
    filter_upwards [(hFf x an3).eventually_nhds,
      Metric.isOpen_ball.mem_nhds (hclosed an3)] with y hy hyR
    rw [D.aUf hy]
    exact ai3 y hyR
  have oR (x) (hx : x ∈ Metric.closedBall 0 r) : D.gradient F x = D.gradient f x := by
    simp only [aO.gradient, Poincare.aMc (hFf x hx)]
  have h := aJx r hr hr1 g D hell kq z hball F X hF hX kO4
    B s hs jg hXB hXE
  dsimp only at h ⊢
  have hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r :=
    Metric.ball_subset_closedBall (hball (Metric.mem_closedBall_self (by positivity)))
  rw [oR z hz] at h
  have hint : (∫ x in Metric.closedBall z (r / 2),
      g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient F x) - X x)
        ((show EuclideanSpace ℝ (Fin n) from D.gradient F x) - X x)) =
      ∫ x in Metric.closedBall z (r / 2),
        g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)
          ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x) := by
    apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    intro x hx
    dsimp only
    rw [oR x (Metric.ball_subset_closedBall (hball hx))]
  rw [hint] at h
  exact h
end PoincareMT.atf
end
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem sCs (D : aO g)
    (x : M) (u v w z : Qb (𝓡 n) x) :
    D.jW x u v z w + D.jW x v w z u +
      D.jW x w u z v = 0 := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  let Z := FiberBundle.extend (Qa ℝ (Fin n)) w
  have hX := avC x u
  have hY := avC x v
  have hZ := avC x w
  have hx := FiberBundle.mem_baseSet_trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) x
  have hb := D.d28 e.open_baseSet X Y Z hX hY hZ hx
  rw [D.bOc e.open_baseSet X Y Z hX hY hZ hx,
    D.bOc e.open_baseSet Y Z X hY hZ hX hx,
    D.bOc e.open_baseSet Z X Y hZ hX hY hx] at hb
  have hp := congrArg (fun a => g.inner x a z) hb
  simpa only [X, Y, Z, FiberBundle.extend_apply_self, map_add, add_apply,
    map_zero, zero_apply, jW] using hp
theorem cqY (D : aO g)
    (x : M) (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z + D.jW x v w u z +
      D.jW x w u v z = 0 := by
  have h := sCs D x u v w z
  rw [D.ayW x u v z w,
    D.ayW x v w z u,
    D.ayW x w u z v] at h
  linarith
theorem nP7 (D : aO g)
    (x : M) (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z = D.jW x w z u v := by
  have h1 := D.cqY x u v w z
  have h2 := D.cqY x v w z u
  have h3 := D.cqY x w z u v
  have h4 := D.cqY x z u v w
  have s1 := D.ayW x v w z u
  have s2 := D.ayW x w z v u
  have s3 := D.awa x w u v z
  have s4 := D.ayW x u w v z
  have s5 := D.awa x z v w u
  have s6 := D.ayW x v z w u
  have s7 := D.ayW x z u v w
  have s8 := D.ayW x u v z w
  linarith
theorem ena (D : aO g)
    (x : M) (u v : Qb (𝓡 n) x) : D.e4 x u v = D.e4 x v u := by
  unfold e4
  exact Finset.sum_congr rfl fun i _ => D.nP7 x u _ v _
theorem bRZ (D : aO g) :
    D.adt := by
  refine ⟨D.enb, D.c7i,
    fun _ _ h => D.a3P h, ?_, ?_⟩
  · intro x u v w z
    exact ⟨D.ayW x u v w z,
      D.nP7 x u v w z, D.cqY x u v w z,
      D.ena x u v⟩
  · intro U hU X Y Z hX hY hZ x hx
    exact D.bOc hU X Y Z hX hY hZ hx
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tpD
    (g : RiemannianMetric n M) (p : M)
    (e : Qt (Qa ℝ (Fin n)) M)
    (h0 : (0 : Qa ℝ (Fin n)) ∈ e.source) (he0 : e 0 = p)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (he' : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (hd : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v))
      (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) 0)
    {θ : ℝ} (hθ : 1 < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v w : Qa ℝ (Fin n),
      ‖v‖ < ρ → ‖w‖ < ρ →
      g.edist (e v) (e w) ≤ ENNReal.ofReal (θ * g.cV p (w - v)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  have hde : ∀ v : Qa ℝ (Fin n),
      mfderiv (𝓡 n) (𝓡 n) e 0 v = v := by
    intro v
    have lC : Qr (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (e 0) := by
      rw [he0]
      exact (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source _ p)).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp (0 : Qa ℝ (Fin n)) lC
      ((he.contMDiffAt (e.open_source.mem_nhds h0)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hcomp
    change fderiv ℝ (fun v => extChartAt (𝓡 n) p (e v)) 0 = _ at hcomp
    rw [hd.fderiv] at hcomp
    have hv := congr($hcomp v)
    have tpE (u : Qa ℝ (Fin n)) :
        mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (e 0) u = u := by
      rw [he0]
      exact congrArg (fun L => L u) (mfderiv_extChartAt_self (I := 𝓡 n) (x := p))
    simpa only [ContinuousLinearMap.comp_apply, tpE,
      ContinuousLinearMap.id_apply] using hv.symm
  obtain ⟨A, hA, _⟩ := g.dlk (f := e) (x := 0)
    (by intro v w hvw; simpa only [hde] using hvw)
  have bBT (v : Qa ℝ (Fin n)) : ‖A v‖ = g.cV p v := by
    calc
      ‖A v‖ = g.cV (e 0) v := by simpa only [hde] using hA v
      _ = g.cV p v := by unfold cV; rw [he0]
  let K : ℝ≥0 := ⟨θ, (zero_lt_one.trans hθ).le⟩
  have hK : 1 < K := hθ
  obtain ⟨U, hU, h0U, _, hdist⟩ := g.fb5
    e he he' h0 A hK
    (g.eKt (he.contMDiffAt (e.open_source.mem_nhds h0))
      A hA hK)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨ρ, hρ, ?_⟩
  intro v w hv hw
  have hvU : v ∈ U := hρU (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  have hwU : w ∈ U := hρU (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  have hh := (hdist v hvU w hwU).1
  rw [edist_dist, dist_eq_norm', ← map_sub, bBT] at hh
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg] at hh
  exact hh
theorem fb2
    (g : RiemannianMetric n M) (p : M)
    {α β : ℝ → M}
    (hα : g.og α (Icc (0 : ℝ) 1))
    (hβ : g.og β (Icc (0 : ℝ) 1))
    (hα0 : α 0 = p) (hβ0 : β 0 = p)
    {w₁ w₂ : Qa ℝ (Fin n)}
    (hαv : Qk (fun t => extChartAt (𝓡 n) p (α t)) w₁ 0)
    (hβv : Qk (fun t => extChartAt (𝓡 n) p (β t)) w₂ 0)
    (hA : 0 < g.cV p w₁) (hB : 0 < g.cV p w₂)
    (dlj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (α s) (α t) ≤ ENNReal.ofReal (|s - t| * g.cV p w₁))
    (c8I : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (β s) (β t) ≤ ENNReal.ofReal (|s - t| * g.cV p w₂))
    (hdist : g.edist (α 1) (β 1) =
      ENNReal.ofReal (g.cV p w₁ + g.cV p w₂)) :
    (g.cV p w₂)⁻¹ • w₂ = -((g.cV p w₁)⁻¹ • w₁) := by
  obtain ⟨e, h0, he0, he, he', hd, Γ, _, hΓ⟩ := g.nYl p
  obtain ⟨r, hr, hrs⟩ := g.hg8 p
    (e.open_source.mem_nhds h0)
  apply g.toT
    p e hr ?_ (fun θ hθ => g.tpD p e h0 he0 he he' hd hθ)
    hα hβ hα0 hβ0 hαv hβv hA hB dlj c8I hdist
  intro v hv
  obtain ⟨oC, j6, _, aak⟩ := hΓ v (hrs hv)
  obtain ⟨hF5, hstart, abx⟩ := g.gqb p
    (fun t => Γ (v, t)) v oC (fun t ht => ⟨(aak t ht).1, (aak t ht).2.1⟩)
  refine ⟨_, ?_, hstart, abx, j6⟩
  intro t ht
  exact hF5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem n9m
    (g : RiemannianMetric n M) (p q : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qm (closure (g.ball p R)))
    (hq : q ∈ g.ball p R) (hd : 0 < g.edist p q) :
    ∃ v : Qa ℝ (Fin n), ∃ γ : ℝ → M,
      0 < g.cV p v ∧ g.cV p v < (g.edist p q).toReal ∧
      g.og γ (Ioo (-2 : ℝ) 2) ∧ γ 0 = p ∧
      Qk (fun t => extChartAt (𝓡 n) p (γ t)) v 0 ∧
      g.edist p q = ENNReal.ofReal (g.cV p v) + g.edist (γ 1) q := by
  let E := Qa ℝ (Fin n)
  obtain ⟨e, h0, he0, he, he', afr, _, Γ, _, hΓ⟩ :=
    g.eHQ p
  obtain ⟨r, hr, hsource, hdist⟩ :=
    g.fDr p e h0 he0 he he' afr
  have hnorm : Qq (fun v : E => g.cV p v) := by
    unfold cV
    exact Real.continuous_sqrt.comp
      ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
  have hV : {v : E | g.cV p v < r} ∈ 𝓝 0 :=
    (isOpen_lt hnorm continuous_const).mem_nhds (by simpa [cV] using hr)
  have hU : e '' {v : E | g.cV p v < r} ∈ 𝓝 p := by
    rw [← he0]
    have hset : {v : E | g.cV (e 0) v < r} =
        {v : E | g.cV p v < r} := by rw [he0]
    rw [hset]
    exact e.image_mem_nhds h0 hV
  have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt (hq.trans_le le_top)
  have hD : 0 < (g.edist p q).toReal := ENNReal.toReal_pos (ne_of_gt hd) hfinite
  obtain ⟨z, ⟨v, hv, hvz⟩, hzpos, cy5, n9n⟩ :=
    g.toR p q hR hcompact hq hd hU hD
  have a49 : g.edist p z = ENNReal.ofReal (g.cV p v) := by
    rw [← hvz]
    exact hdist v hv
  have dNP := hsource hv
  let γ := fun t => (extChartAt (𝓡 n) p).symm (Γ (v, t)).1
  have hF5 := g.gqb p
    (fun t => Γ (v, t)) v (hΓ v dNP).1 (hΓ v dNP).2.2
  have hγ1 : γ 1 = z := (hΓ v dNP).2.1.trans hvz
  refine ⟨v, γ, ?_, ?_, hF5.1, hF5.2.1, hF5.2.2, ?_⟩
  · exact ENNReal.ofReal_pos.mp (a49 ▸ hzpos)
  · exact (ENNReal.ofReal_lt_ofReal_iff hD).mp (a49 ▸ cy5)
  · rwa [hγ1, ← a49]
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle InnerProductSpace
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [PreconnectedSpace M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem tpu
    (g : RiemannianMetric n M) (p : M) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      Nonempty ((Metric.sphere (0 : Qa ℝ (Fin n)) 1) ≃ₜ
        {y : M // (g.edist p y).toReal = r}) := by
  let := g.toMetricSpace
  let E := Qa ℝ (Fin n)
  obtain ⟨e, h0, he0, he, he', afr, _⟩ := g.eHQ p
  obtain ⟨a, ha, hsource, hdist⟩ :=
    g.fDr p e h0 he0 he he' afr
  obtain ⟨L, hL⟩ := g.eJf p
  have hLn (v : E) : g.cV p (L v) = ‖v‖ := by
    unfold cV
    rw [← g.eJe, hL, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hnorm : Qq (fun v : E => g.cV p v) := by
    unfold cV
    exact Real.continuous_sqrt.comp
      ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
  have hV : {v : E | g.cV p v < a} ∈ 𝓝 0 :=
    (isOpen_lt hnorm continuous_const).mem_nhds (by simpa [cV] using ha)
  have hU : e '' {v : E | g.cV p v < a} ∈ 𝓝 p := by
    simpa only [he0] using e.image_mem_nhds h0 hV
  obtain ⟨b, hb, hcover⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro r hr hrR
  have hra : r < a := hrR.trans_le (min_le_left _ _)
  have hrb : r < b := hrR.trans_le (min_le_right _ _)
  let S := Metric.sphere (0 : E) 1
  let T := {y : M // (g.edist p y).toReal = r}
  have hunit (θ : S) : ‖θ.val‖ = 1 := by
    simpa only [S, Metric.mem_sphere, dist_zero_right] using θ.property
  have ads (θ : S) : g.cV p (L (r • θ.val)) = r := by
    rw [hLn, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hunit, mul_one]
  have n9B (θ : S) : L (r • θ.val) ∈ e.source :=
    hsource (by change g.cV p (L (r • θ.val)) < a; rw [ads]; exact hra)
  have tpv (θ : S) : (g.edist p (e (L (r • θ.val)))).toReal = r := by
    rw [hdist _ (by rw [ads]; exact hra), ads, ENNReal.toReal_ofReal hr.le]
  have himage (y : T) : y.val ∈ e '' {v : E | g.cV p v < a} := by
    apply hcover
    change dist y.val p < b
    rw [dist_comm, g.toMetricSpace_dist, y.property]
    exact hrb
  have htarget (y : T) : y.val ∈ e.target := by
    obtain ⟨v, hv, heq⟩ := himage y
    exact heq ▸ e.map_source (hsource hv)
  have tpw (y : T) : ‖L.symm (e.symm y.val)‖ = r := by
    obtain ⟨v, hv, heq⟩ := himage y
    have hd : g.cV p v = r := by
      have h := y.property
      rw [← heq, hdist v hv] at h
      have hn : 0 ≤ g.cV p v := Real.sqrt_nonneg _
      rwa [ENNReal.toReal_ofReal hn] at h
    rw [← hLn, L.apply_symm_apply, ← heq, e.left_inv (hsource hv), hd]
  let forward : S → T := fun θ => ⟨e (L (r • θ.val)), tpv θ⟩
  let backward : T → S := fun y => ⟨r⁻¹ • L.symm (e.symm y.val), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), tpw, inv_mul_cancel₀ hr.ne']⟩
  have hleft : Function.LeftInverse backward forward := by
    intro θ
    apply Subtype.ext
    change r⁻¹ • L.symm (e.symm (e (L (r • θ.val)))) = θ.val
    rw [e.left_inv (n9B θ), L.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  have hright : Function.RightInverse backward forward := by
    intro y
    apply Subtype.ext
    change e (L (r • (r⁻¹ • L.symm (e.symm y.val)))) = y.val
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, L.apply_symm_apply,
      e.right_inv (htarget y)]
  have yI : Qq forward := by
    apply Continuous.subtype_mk
    exact e.continuousOn.comp_continuous
      (L.continuous.comp (continuous_subtype_val.const_smul r)) n9B
  have aEm : Qq backward := by
    apply Continuous.subtype_mk
    exact (L.symm.continuous.comp
      (e.symm.continuousOn.comp_continuous continuous_subtype_val htarget)).const_smul r⁻¹
  exact ⟨{
    toFun := forward
    invFun := backward
    left_inv := hleft
    right_inv := hright
    continuous_toFun := yI
    continuous_invFun := aEm
  }⟩
theorem sDR
    (g : RiemannianMetric n M) (p : M) :
    ∃ r : ℝ, 0 < r ∧
      Nonempty ((Metric.sphere (0 : Qa ℝ (Fin n)) 1) ≃ₜ
        {y : M // (g.edist p y).toReal = r}) := by
  obtain ⟨R, hR, h⟩ := g.tpu p
  exact ⟨R / 2, half_pos hR, h _ (half_pos hR) (half_lt_self hR)⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem eKp
    {g : RiemannianMetric n M} {p : M} {γ η : ℝ → M}
    (hγ : g.og γ (Icc (0 : ℝ) 1))
    (hη : g.og η (Icc (0 : ℝ) 1))
    (hγ0 : γ 0 = p) (hη0 : η 0 = p)
    {v : Qa ℝ (Fin n)}
    (hγv : Qk (fun t => extChartAt (𝓡 n) p (γ t)) v 0)
    (hηv : Qk (fun t => extChartAt (𝓡 n) p (η t)) v 0) :
    γ 1 = η 1 := by
  have heq := hγ.dNj hη (t₀ := 0) (by simp) p
    (by simpa only [hγ0] using mem_extChartAt_source p)
    (hγ0.trans hη0.symm) (hγv.deriv.trans hηv.deriv.symm)
  exact hγ.eok hη (convex_Icc (0 : ℝ) 1).isPreconnected
    (by simp) heq (by simp)
omit [T2Space M] in
private theorem eKq (g : RiemannianMetric n M)
    (p : M) (v : Qa ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    g.cV p (t • v) = t * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
omit [T2Space M] in
theorem og.toM
    {g : RiemannianMetric n M} {p : M} {γ : ℝ → M} {ε : ℝ}
    (hγ : g.og γ (Ioo (-ε) (1 + ε))) (hε : 0 < ε)
    (hγ0 : γ 0 = p) {v : Qa ℝ (Fin n)}
    (hγv : Qk (fun t => extChartAt (𝓡 n) p (γ t)) v 0) :
    g.pathELength γ 0 1 = ENNReal.ofReal (g.cV p v) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  have hC0 : g.cV p v = C := by
    have h := (hγ.bVJ h0 hγ0 hγv).symm.trans (hC 0 h0)
    simpa only [bHH, cV] using h
  have uj := g.cPA (C := (C : ℝ))
    (fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      hC t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  simpa only [sub_zero, ENNReal.ofReal_one, mul_one, hC0] using uj
private theorem toO
    (g : RiemannianMetric n M) {p q : M} {γ : ℝ → M}
    {ε : ℝ} (hε : 0 < ε)
    (hγ : g.og γ (Ioo (-ε) (1 + ε))) (hγ0 : γ 0 = p)
    {v : Qa ℝ (Fin n)}
    (hγv : Qk (fun t => extChartAt (𝓡 n) p (γ t)) v 0)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p q)
    {V : Set (Qa ℝ (Fin n))} (hV : V ∈ 𝓝 0)
    (e : Qa ℝ (Fin n) → M)
    (hexp : ∀ w ∈ V, ∃ η : ℝ → M,
      g.og η (Icc (0 : ℝ) 1) ∧ η 0 = p ∧
      Qk (fun t => extChartAt (𝓡 n) p (η t)) w 0 ∧ η 1 = e w)
    (a49 : ∀ w ∈ V, g.edist p (e w) = ENNReal.ofReal (g.cV p w)) :
    ENNReal.ofReal (g.cV p v) = g.edist p q := by
  have cQ : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ V :=
    (show ContinuousAt (fun t : ℝ => t • v) 0 by fun_prop).preimage_mem_nhds
      (by simpa only [zero_smul] using hV)
  obtain ⟨a, b, n9l, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp cQ
  let t : ℝ := min b 1 / 2
  have hb : 0 < b := n9l.2
  have ht : 0 < t := by dsimp [t]; positivity
  have htb : t < b := by dsimp [t]; have := min_le_left b 1; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; have := min_le_right b 1; linarith
  have htv : t • v ∈ V := hab ⟨by linarith [n9l.1], htb⟩
  obtain ⟨η, hη, hη0, hηv, hη1⟩ := hexp (t • v) htv
  have jg : g.og (fun u => γ (t * u)) (Icc (0 : ℝ) 1) := by
    intro u hu
    apply hγ.comp_mul t u
    change t * u ∈ Ioo (-ε) (1 + ε)
    have hnonneg := mul_nonneg ht.le hu.1
    have hone := mul_le_one₀ ht1 hu.1 hu.2
    constructor <;> linarith
  have hd : Qk (fun u => extChartAt (𝓡 n) p (γ (t * u)))
      (t • v) 0 := by
    have hd0 : Qk (fun u => extChartAt (𝓡 n) p (γ u)) v (t * 0) := by
      simpa only [mul_zero] using hγv
    simpa only [mul_one, Function.comp_def] using
      hd0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t)
  have heq : γ t = e (t • v) := by
    have h := eKp jg hη
      (by simpa only [mul_zero] using hγ0) hη0 hd hηv
    simpa only [mul_one, hη1] using h
  have hdist := hmin 0 (by simp) t ⟨ht.le, ht1⟩
  rw [hγ0, heq, a49 _ htv, eKq g p v ht.le,
    ENNReal.ofReal_mul ht.le] at hdist
  simp only [zero_sub, abs_neg, abs_of_pos ht] at hdist
  exact (ENNReal.mul_right_inj (by positivity : ENNReal.ofReal t ≠ 0)
    ENNReal.ofReal_ne_top).mp hdist
theorem og.bxn
    {g : RiemannianMetric n M} {p q : M} {γ : ℝ → M} {ε : ℝ}
    (hγ : g.og γ (Ioo (-ε) (1 + ε))) (hε : 0 < ε)
    (hγ0 : γ 0 = p) {v : Qa ℝ (Fin n)}
    (hγv : Qk (fun t => extChartAt (𝓡 n) p (γ t)) v 0)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p q) :
    ENNReal.ofReal (g.cV p v) = g.edist p q := by
  obtain ⟨e, he0, hep, he, he', afr, _, Γ, _, hΓ⟩ :=
    g.eHQ p
  obtain ⟨r, hr, hsource, a49⟩ :=
    g.fDr p e he0 hep he he' afr
  have hV : {w : Qa ℝ (Fin n) | g.cV p w < r} ∈ 𝓝 0 := by
    have hc : Qq (fun w : Qa ℝ (Fin n) => g.cV p w) := by
      unfold cV
      exact Real.continuous_sqrt.comp
        ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
    apply (isOpen_lt hc continuous_const).mem_nhds
    simpa only [mem_ofPred_eq, cV, map_zero, Real.sqrt_zero] using hr
  apply toO g hε hγ hγ0 hγv hmin hV e
  · intro w hw
    obtain ⟨oC, j6, azn⟩ := hΓ w (hsource hw)
    obtain ⟨hη, hη0, hηv⟩ := g.gqb p
      (fun t => Γ (w, t)) w oC azn
    refine ⟨fun t => (extChartAt (𝓡 n) p).symm (Γ (w, t)).1,
      ?_, hη0, hηv, j6⟩
    intro t ht
    exact hη t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact a49
theorem og.hF4
    {g : RiemannianMetric n M} {p q : M} {γ : ℝ → M} {ε : ℝ}
    (hγ : g.og γ (Ioo (-ε) (1 + ε))) (hε : 0 < ε)
    (hγ0 : γ 0 = p)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p q) :
    g.pathELength γ 0 1 = g.edist p q := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hv := (hγ.aQV h0 p
    (by simpa only [hγ0] using mem_extChartAt_source p)).1
  exact (hγ.toM hε hγ0 hv).trans
    (hγ.bxn hε hγ0 hv hmin)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet.Boundary
open Poincare.Analysis.Sobolev
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qn M] [Qu M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
local notation "E" => EuclideanSpace ℝ (Fin n)
private theorem tnW
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (e : Qt E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (χ : M → ℝ) (hχ : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : Qo χ) (hs : tsupport χ ⊆ e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0)
    {U : Set E} (hU : IsOpen U) (hUs : U ⊆ e.source)
    (hone : ∀ z ∈ U, χ (e z) = 1)
    (B : aOi.apg n univ)
    (hBA : EqOn B.a (as3 g e) U)
    (hBρ : EqOn B.c (g.zR e) U) (r : ℕ) :
    ∀ {V : Set E}, IsOpen V → Qm (closure V) → closure V ⊆ U →
      ∀ (k : ℕ) (t : ℝ), 0 < t → ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
        Euclidean.ac4 r 2
          (azX e (fun y => χ y * toL2 D Ω
            (crS D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
              S.isOpen S.isCompact_closure k t f) y))
          (V ∩ {z : E | 0 < z 0}) := by
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := aPG.ayw
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  induction r with
  | zero =>
    intro V _ _ _ k t _ f
    apply Euclidean.ac4.kTy.mpr
    exact (fGM e he hei χ hχ hc hs hflat
      (crS D Ω hn S.isOpen S.isCompact_closure k t f)).1.1.mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)
  | succ r ih =>
    intro V hV hVc hVU k t ht f
    obtain ⟨W, hW, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hVc hU hVU
    have fGQ : W ⊆ U := subset_closure.trans hWU
    let u := crS D Ω hn S.isOpen S.isCompact_closure k t f
    let v := crS D Ω hn S.isOpen S.isCompact_closure (k + 1) t f
    have adR : ∀ w : aeI D Ω,
        ⟪u, w⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω w⟫_ℝ = ⟪toL2 D Ω v, toL2 D Ω w⟫_ℝ := by
      intro w
      have hid := kTk D Ω hn S.isOpen S.isCompact_closure k ht f w
      rw [← toDomainL2_energyHeatSpectralPower D Ω hn S.isOpen S.isCompact_closure k ht f,
        ← toDomainL2_energyHeatSpectralPower D Ω hn S.isOpen S.isCompact_closure (k + 1) ht f,
        enV S.isOpen.measurableSet, enV S.isOpen.measurableSet] at hid
      exact hid
    obtain ⟨hu0, heq⟩ := n9d e he hei χ hχ hc hs hflat
      hW hWc (hWU.trans hUs) (fun z hz => hone z (fGQ hz)) B
      (hBA.mono fGQ) (hBρ.mono fGQ) u v adR
    have hE7 : Qm (closure (W ∩ H)) :=
      hWc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
    have hf := b9A.hE8 r
      (hW.inter hH) hE7 (ih hW hWc hWU (k + 1) t ht f) B.d3A
    exact (aPG.kTz r B hW hV hVc hVW
      hu0 hf heq).le_succ
theorem tnQ (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (x : closure Ω) :
    ∃ (e : Qt E M) (χ : M → ℝ) (V : Set E),
      (x : M) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
      Qm (closure V) ∧ closure V ⊆ e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ Qo χ ∧
      tsupport χ ⊆ e.target ∧ (∀ z ∈ V, χ (e z) = 1) ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      ∀ (r k : ℕ) (t : ℝ), 0 < t → ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
        Euclidean.ac4 r 2
          (azX e (fun y => χ y * toL2 D Ω
            (crS D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
              S.isOpen S.isCompact_closure k t f) y))
          (V ∩ {z : E | 0 < z 0}) := by
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, _⟩ :=
    kTu D S x
  obtain ⟨U, hU, hxU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  have eKn : U ⊆ W := subset_closure.trans hUW
  have hUs : closure U ⊆ e.source := hUW.trans (subset_closure.trans hWs)
  obtain ⟨B, hBA, hBρ⟩ := kTw (g := g) e he hei hUc hUs
  obtain ⟨V, hV, hxV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hU hxU
  refine ⟨e, χ, V, hx, hxV (mem_singleton _), hV, hVc,
    hVU.trans (subset_closure.trans hUs), he, hei, hχ, hc, hs,
    fun z hz => hone z (eKn (hVU (subset_closure hz))), hflat, ?_⟩
  intro r
  exact tnW D S e he hei χ hχ hc hs hflat hU
    (subset_closure.trans hUs) (fun z hz => hone z (eKn hz)) B
    (hBA.mono subset_closure) (hBρ.mono subset_closure) r hV hVc hVU
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
noncomputable section
open Filter PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.avP.aIX
variable {m n : ℕ}
  {g : RiemannianMetric n (Qa ℝ (Fin n))}
  {h : RiemannianMetric m (Qa ℝ (Fin m))}
theorem sXf
    (D : aO g) (D' : aO h)
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {φ : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin m)}
    (hF : Qg ℝ ∞ F x) (hφ : Qg ℝ ∞ φ (F x))
    (u v : Qa ℝ (Fin m)) :
    D'.k8 (φ ∘ F) x u v =
      D.k8 φ (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) +
        fderiv ℝ φ (F x) (ayE D D' F x u v) := by
  have hFd := hF.differentiableAt (by simp)
  have hφd := hφ.differentiableAt (by simp)
  have hF₂ := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hφ₂ := (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : fderiv ℝ (φ ∘ F) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ φ (F y)).comp (fderiv ℝ F y) := by
    filter_upwards [(hF.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      hF.continuousAt.eventually
        ((hφ.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp))] with y hyF hyφ
    exact fderiv_comp y (hyφ.differentiableAt (by simp))
      (hyF.differentiableAt (by simp))
  have h₂ : fderiv ℝ (fderiv ℝ (φ ∘ F)) x u v =
      fderiv ℝ (fderiv ℝ φ) (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) +
        fderiv ℝ φ (F x) (fderiv ℝ (fderiv ℝ F) x u v) := by
    have hc := fderiv_clm_comp (hφ₂.comp x hFd) hF₂
    dsimp only [Function.comp_def] at hc
    rw [he.fderiv_eq, hc, fderiv_fun_comp x hφ₂ hFd]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    abel
  rw [D'.cOA (hφ.comp x hF),
    D.cOA hφ, h₂, fderiv_comp x hφd hFd]
  simp only [ayE, a5a,
    aO.glv,
    abq.cem,
    ContinuousLinearMap.comp_apply, map_add, map_sub]
  ring
end Poincare.Geometry.avP.aIX
namespace PoincareMT.RiemannianMetric.Induced
open Poincare.Geometry.avP.aIX
variable {m n : ℕ} {L M : Type*} [Qc L] [Qc M]
  [Qd (Qa ℝ (Fin m)) L] [Qe (𝓡 m) ∞ L]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {h : RiemannianMetric m L}
private theorem kOd (x : M) :
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x) =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
  have he := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at he
  convert! he using 1
private theorem nYc (D : aO g)
    {gE : RiemannianMetric n (Qa ℝ (Fin n))} (DE : aO gE)
    (x : M)
    (d7 : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x), ∀ a b,
      gE.inner y a b = g.inner ((extChartAt (𝓡 n) x).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y a)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y b))
    {φ : M → ℝ} (hφ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ x)
    (u v : Qb (𝓡 n) x) :
    DE.k8 (φ ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x x) u v =
      D.k8 φ x u v := by
  have hp := (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)
  have hc : Qj (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) x).symm
      (extChartAt (𝓡 n) x x) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have hi : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x),
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x)] with y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  have he := DE.cx3 D hc hi d7
    (by simpa only [hp] using hφ) u v
  rw [kOd] at he
  change DE.k8 (φ ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x x) u v =
    D.k8 φ ((extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)) u v at he
  erw [hp] at he
  exact he
theorem nYd
    (D : aO g) (D' : aO h)
    {F : L → M} (hF : Qh (𝓡 m) (𝓡 n) ∞ F) (x : L)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (mfderiv (𝓡 m) (𝓡 n) F y a) (mfderiv (𝓡 m) (𝓡 n) F y b))
    (u v : Qb (𝓡 m) x) :
    ∃ B : Qb (𝓡 n) (F x),
      (∀ w : Qb (𝓡 m) x,
        g.inner (F x) B (mfderiv (𝓡 m) (𝓡 n) F x w) = 0) ∧
      ∀ (φ : M → ℝ), Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ (F x) →
        D'.k8 (φ ∘ F) x u v =
          D.k8 φ (F x) (mfderiv (𝓡 m) (𝓡 n) F x u)
            (mfderiv (𝓡 m) (𝓡 n) F x v) + g.inner (F x) (D.gradient φ (F x)) B := by
  obtain ⟨gE, DE, hE, DE', hgE, hhE, hind⟩ :=
    kHU g h hF x d7
  let c := extChartAt (𝓡 m) x
  let d := extChartAt (𝓡 n) (F x)
  let FE := a6i (m := m) (n := n) F x
  have hp : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have hq : d.symm (d (F x)) = F x := d.left_inv (mem_extChartAt_source (F x))
  have hFE : FE (c x) = d (F x) := by change d (F (c.symm (c x))) = _; rw [hp]
  have hc : Qj (𝓡 m) (𝓡 m) ∞ c.symm (c x) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have hd : Qj (𝓡 n) (𝓡 n) ∞ d.symm (d (F x)) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) (F x)
      (mem_extChartAt_target (F x))).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target (F x)))
  have nYe : Qg ℝ ∞ FE (c x) :=
    (gkA hF x).self_of_nhds
  have hdf : fderiv ℝ FE (c x) = mfderiv (𝓡 m) (𝓡 n) F x := by
    symm
    unfold mfderiv
    simp only [(hF x).mdifferentiableAt (by simp),
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  have hg0 (a b : Qa ℝ (Fin n)) :
      gE.inner (FE (c x)) a b = g.inner (F x) a b := by
    rw [hFE, hgE.self_of_nhds]
    change g.inner (d.symm (d (F x)))
      (mfderiv (𝓡 n) (𝓡 n) d.symm (d (F x)) a)
      (mfderiv (𝓡 n) (𝓡 n) d.symm (d (F x)) b) = _
    rw [hq, kOd]
    rfl
  let B := ayE DE DE' FE (c x) u v
  refine ⟨B, ?_, ?_⟩
  · intro w
    have hn := c7o DE DE' nYe hind u v w
    rw [hg0, hdf] at hn
    exact hn
  · intro φ hφ
    have hφq : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ (d.symm (d (F x))) := by
      simpa only [hq] using hφ
    have hφE : Qg ℝ ∞ (φ ∘ d.symm) (FE (c x)) := by
      rw [hFE]
      exact contMDiffAt_iff_contDiffAt.mp (hφq.comp _ hd)
    have he : ((φ ∘ d.symm) ∘ FE) =ᶠ[𝓝 (c x)] ((φ ∘ F) ∘ c.symm) := by
      have hn : ∀ᶠ y in 𝓝 (c x), F (c.symm y) ∈ d.source := by
        apply (hF.continuous.continuousAt.comp hc.continuousAt).eventually
        change d.source ∈ 𝓝 (F (c.symm (c x)))
        rw [hp]
        exact (isOpen_extChartAt_source (I := 𝓡 n) (F x)).mem_nhds
          (mem_extChartAt_source (F x))
      filter_upwards [hn] with y hy
      exact congrArg φ (d.left_inv hy)
    have hchain := sXf DE DE' nYe hφE u v
    rw [DE'.dMH he,
      nYc D' DE' x hhE (hφ.comp x (hF x)), hdf] at hchain
    have ha := nYc D DE (F x) hgE hφ
      (mfderiv (𝓡 m) (𝓡 n) F x u) (mfderiv (𝓡 m) (𝓡 n) F x v)
    rw [hFE] at hchain
    change D'.k8 (φ ∘ F) x u v =
      DE.k8 (φ ∘ d.symm) (d (F x))
        (mfderiv (𝓡 m) (𝓡 n) F x u) (mfderiv (𝓡 m) (𝓡 n) F x v) +
      fderiv ℝ (φ ∘ d.symm) (d (F x)) B at hchain
    rw [ha] at hchain
    have hdφ : fderiv ℝ (φ ∘ d.symm) (d (F x)) B =
        g.inner (F x) (D.gradient φ (F x)) B := by
      rw [D.aha]
      have heφ := mfderiv_comp (d (F x))
        (hφq.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at heφ
      have heB := congrArg (fun A => A B) heφ
      change fderiv ℝ (φ ∘ d.symm) (d (F x)) B =
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) φ (d.symm (d (F x)))
          (mfderiv (𝓡 n) (𝓡 n) d.symm (d (F x)) B) at heB
      rw [kOd] at heB
      change fderiv ℝ (φ ∘ d.symm) (d (F x)) B =
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) φ (d.symm (d (F x))) B at heB
      erw [hq] at heB
      exact heB
    rw [hdφ] at hchain
    exact hchain
end PoincareMT.RiemannianMetric.Induced
end
end
section
noncomputable section
open Set Filter Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.RiemannianMetric.svX
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M)
    (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : M) {l H r R T : ℝ}
    (hl : 0 < l) (hH : 0 ≤ H) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (aMU : r + T / l ≤ R)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal R → y ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    let DL := gL.abj
    let φL := φ ∘ incl
    (∀ y : afj f U c, l ≤ gL.cV y (DL.gradient φL y)) →
    (∀ y : afj f U c, ∀ v : TangentSpace (𝓡 m) y,
      mvfderiv (𝓡 m) φL y v = 0 →
        DL.k8 φL y v v ≤ H * gL.inner y v v) →
    ∀ x : afj f U c, g.edist p (incl x) ≤ ENNReal.ofReal r →
      ∃ (ε : ℝ) (γ : ℝ → afj f U c), 0 < ε ∧
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) ∞ γ (Ioo (-ε) (T + ε)) ∧
        γ T = x ∧
        IsMIntegralCurveOn (I := 𝓡 m) γ (DL.aBx φL)
          (Ioo (-ε) (T + ε)) ∧
        ∀ t ∈ Icc 0 T,
          φ (incl (γ t)) = φ (incl x) - T + t ∧
          gL.edist (γ t) x ≤ ENNReal.ofReal ((T - t) / l) ∧
          g.edist p (incl (γ t)) ≤ ENNReal.ofReal (r + (T - t) / l) := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  let DL := gL.abj
  let φL := φ ∘ incl
  dsimp only
  intro oR agQ x hx
  have hincl : ContMDiff (𝓡 m) (𝓡 (m + k)) ∞ incl :=
    aF1 (m := m) hf U hreg c
  have hφL : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ φL := hφ.comp hincl
  have hdist (y z : afj f U c) :
      g.edist (incl y) (incl z) ≤ gL.edist y z :=
    cN9 gL g hincl
      (dMc hf U hreg c g) y z
  let K : Set (afj f U c) := {y | g.edist p (incl y) ≤ ENNReal.ofReal R}
  have hK : IsCompact K := by
    apply (b8O f U c).isCompact_iff.mpr
    have he : incl '' K = {y | g.edist p y ≤ ENNReal.ofReal R} ∩ f ⁻¹' {c} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.2⟩
      · rintro ⟨hy, hfy⟩
        exact ⟨⟨⟨y, hball y hy⟩, hfy⟩, hy, rfl⟩
    rw [show abe f U c '' K = incl '' K from rfl, he]
    exact (g.aEl hc p R).inter_right
      (isClosed_singleton.preimage hf.continuous)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : afj f U c → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : afj f U c → Type _) :=
    ⟨⟨gL.inner, gL.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace (afj f U c) :=
    EMetricSpace.ofRiemannianMetric (𝓡 m) (afj f U c)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have gla : 0 ≤ T / l := div_nonneg hT hl.le
  have hcompact : IsCompact {y | gL.edist x y ≤ ENNReal.ofReal (T / l)} := by
    apply hK.of_isClosed_subset
      (show IsClosed {y | EDist.edist x y ≤ ENNReal.ofReal (T / l)} from
        isClosed_le (continuous_const.edist continuous_id) continuous_const)
    intro y hy
    change g.edist p (incl y) ≤ ENNReal.ofReal R
    have htri : g.edist p (incl y) ≤ g.edist p (incl x) + g.edist (incl x) (incl y) :=
      Manifold.riemannianEDist_triangle
    apply (htri.trans (add_le_add hx ((hdist x y).trans hy))).trans
    rw [← ENNReal.ofReal_add hr gla]
    exact ENNReal.ofReal_le_ofReal aMU
  obtain ⟨ε, γ, hε, hs, j6, _, ho, hb⟩ :=
    DL.sHX
      isOpen_univ hφL.contMDiffOn hl hH (fun y _ => oR y)
      (fun y _ => agQ y) x gla hT le_rfl hcompact (subset_univ _)
  refine ⟨ε, γ, hε, hs, j6, ho, ?_⟩
  intro t ht
  obtain ⟨oW, hlen⟩ := hb t ht
  refine ⟨oW, hlen, ?_⟩
  have htri : g.edist p (incl (γ t)) ≤
      g.edist p (incl x) + g.edist (incl x) (incl (γ t)) :=
    Manifold.riemannianEDist_triangle
  have hsym : gL.edist x (γ t) = gL.edist (γ t) x :=
    Manifold.riemannianEDist_comm
  have hlen' : g.edist (incl x) (incl (γ t)) ≤ ENNReal.ofReal ((T - t) / l) := by
    apply (hdist x (γ t)).trans
    rwa [hsym]
  apply (htri.trans (add_le_add hx hlen')).trans
  rw [← ENNReal.ofReal_add hr (div_nonneg (sub_nonneg.mpr ht.2) hl.le)]
theorem PoincareMT.RiemannianMetric.svT
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M)
    (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : M) {l H r R T : ℝ}
    (hl : 0 < l) (hH : 0 ≤ H) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (aMU : r + T / l ≤ R)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal R → y ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    let DL := gL.abj
    let φL := φ ∘ incl
    (∀ y : afj f U c, l ≤ gL.cV y (DL.gradient φL y)) →
    (∀ y : afj f U c, ∀ v : TangentSpace (𝓡 m) y,
      mvfderiv (𝓡 m) φL y v = 0 →
        DL.k8 φL y v v ≤ H * gL.inner y v v) →
    ∃ (V : Set (afj f U c)) (δ : ℝ)
      (Φ : ℝ × afj f U c → afj f U c),
      IsOpen V ∧ {y | g.edist p (incl y) ≤ ENNReal.ofReal r} ⊆ V ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) ∞ Φ
        (Ioo (-δ) (T + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, IsMIntegralCurveOn (I := 𝓡 m) (fun t => Φ (t, y))
        (DL.aBx φL) (Ioo (-δ) (T + δ))) ∧
      (∀ y ∈ V, ∀ t ∈ Icc 0 T,
        φ (incl (Φ (t, y))) = φ (incl y) + t ∧
        gL.edist y (Φ (t, y)) ≤ ENNReal.ofReal (t / l) ∧
        ∀ v : TangentSpace (𝓡 m) y, mvfderiv (𝓡 m) φL y v = 0 →
          gL.inner (Φ (t, y)) (mfderiv (𝓡 m) (𝓡 m) (fun z => Φ (t, z)) y v)
            (mfderiv (𝓡 m) (𝓡 m) (fun z => Φ (t, z)) y v) ≤
          gL.inner y v v * Real.exp (2 * (H / l ^ 2) * t)) ∧
      ∀ y : afj f U c, g.edist p (incl y) ≤ ENNReal.ofReal r →
        ∀ t ∈ Icc 0 T,
          g.edist p (incl (Φ (t, y))) ≤ ENNReal.ofReal (r + t / l) := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + k))) = m + k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  let DL := gL.abj
  let φL := φ ∘ incl
  dsimp only
  intro oR agQ
  have hincl : ContMDiff (𝓡 m) (𝓡 (m + k)) ∞ incl :=
    aF1 (m := m) hf U hreg c
  have hφL : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ φL := hφ.comp hincl
  have hdist (y z : afj f U c) :
      g.edist (incl y) (incl z) ≤ gL.edist y z :=
    cN9 gL g hincl
      (dMc hf U hreg c g) y z
  let K : Set (afj f U c) := {y | g.edist p (incl y) ≤ ENNReal.ofReal r}
  let S : Set (afj f U c) := {y | g.edist p (incl y) ≤ ENNReal.ofReal R}
  have hcompact (a : ℝ) (ha : a ≤ R) :
      IsCompact {y : afj f U c | g.edist p (incl y) ≤ ENNReal.ofReal a} := by
    apply (b8O f U c).isCompact_iff.mpr
    have he : incl '' {y | g.edist p (incl y) ≤ ENNReal.ofReal a} =
        {y | g.edist p y ≤ ENNReal.ofReal a} ∩ f ⁻¹' {c} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.2⟩
      · rintro ⟨hy, hfy⟩
        exact ⟨⟨⟨y, hball y (hy.trans (ENNReal.ofReal_le_ofReal ha))⟩, hfy⟩, hy, rfl⟩
    change IsCompact (incl '' {y | g.edist p (incl y) ≤ ENNReal.ofReal a})
    rw [he]
    exact (g.aEl hc p a).inter_right
      (isClosed_singleton.preimage hf.continuous)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have gla : 0 ≤ T / l := div_nonneg hT hl.le
  have hrR : r ≤ R := by linarith
  have adr : ∀ x ∈ K, ∀ y, gL.edist x y ≤ ENNReal.ofReal (T / l) → y ∈ S := by
    intro x hx y hy
    have htri : g.edist p (incl y) ≤
        g.edist p (incl x) + g.edist (incl x) (incl y) :=
      Manifold.riemannianEDist_triangle
    apply (htri.trans (add_le_add hx ((hdist x y).trans hy))).trans
    rw [← ENNReal.ofReal_add hr gla]
    exact ENNReal.ofReal_le_ofReal aMU
  obtain ⟨V, δ, Φ, hV, hKV, _, hδ, hs, hi, ho, hb⟩ :=
    DL.jgV isOpen_univ
      hφL.contMDiffOn hl hH (fun y _ => oR y) (fun y _ => agQ y)
      (hcompact r hrR) (hcompact R le_rfl)
      (fun y hy => hy.trans (ENNReal.ofReal_le_ofReal hrR)) (subset_univ _) hT adr
  refine ⟨V, δ, Φ, hV, hKV, hδ, hs, hi, fun y hy => (ho y hy).2, hb, ?_⟩
  intro y hy t ht
  have htri : g.edist p (incl (Φ (t, y))) ≤
      g.edist p (incl y) + g.edist (incl y) (incl (Φ (t, y))) :=
    Manifold.riemannianEDist_triangle
  apply (htri.trans (add_le_add hy
    ((hdist y (Φ (t, y))).trans (hb y (hKV hy) t ht).2.1))).trans
  rw [← ENNReal.ofReal_add hr (div_nonneg ht.1 hl.le)]
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def alG (z : aW) : ℝ := 16 / (‖z‖ ^ 2 + 4) ^ 2
def crd (f : C(aZ, M)) (p : aZ) :
    aW → Qa ℝ (Fin n) :=
  (chartAt (Qa ℝ (Fin n)) (f p)) ∘ f ∘ (chartAt aW p).symm
def a6l (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (u : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n))
    (phi : aW → Qa ℝ (Fin n)) (z : aW) : ℝ :=
  let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
  let Q := ∑ i : Fin 2, G (u z) (V i z) (V i z)
  alpha * (1 + Q / alG z) ^ (alpha - 1) *
    ((∑ i : Fin 2, fderiv ℝ G (u z) (phi z) (V i z) (V i z)) +
      2 * ∑ i : Fin 2, G (u z) (V i z)
        (fderiv ℝ phi z (EuclideanSpace.single i 1)))
structure g9D (g : RiemannianMetric n M) (alpha : ℝ)
    (f : C(aZ, M)) (p : aZ) where
  radius : ℝ
  radius_pos : 0 < radius
  nVO : MapsTo (f ∘ (chartAt aW p).symm)
    (Metric.closedBall ((chartAt aW p) p) radius)
    (chartAt (Qa ℝ (Fin n)) (f p)).source
  a8N : Qp (crd (n := n) f p)
    (Metric.closedBall ((chartAt aW p) p) radius)
  bHT : MemLp (crd (n := n) f p) (ENNReal.ofReal (2 * alpha))
    (volume.restrict (Metric.ball ((chartAt aW p) p) radius))
  column : Fin 2 → aW → Qa ℝ (Fin n)
  bgN : ∀ i, MemLp (column i) (ENNReal.ofReal (2 * alpha))
    (volume.restrict (Metric.ball ((chartAt aW p) p) radius))
  aUg : ∀ (i : Fin 2) (a : Fin n),
    aaK i (fun z => column i z a)
      (fun z => crd (n := n) f p z a)
      (Metric.ball ((chartAt aW p) p) radius)
  gnk : ∀ phi : aW → Qa ℝ (Fin n),
    Qi ℝ ∞ phi → Qo phi →
    tsupport phi ⊆ Metric.ball ((chartAt aW p) p) radius →
    IntegrableOn
      (a6l g (f p) alpha (crd (n := n) f p) column phi)
      (Metric.ball ((chartAt aW p) p) radius)
  variation_zero : ∀ phi : aW → Qa ℝ (Fin n),
    Qi ℝ ∞ phi → Qo phi →
    tsupport phi ⊆ Metric.ball ((chartAt aW p) p) radius →
    (∫ z in Metric.ball ((chartAt aW p) p) radius,
      a6l g (f p) alpha (crd (n := n) f p) column phi z) = 0
structure gmQ (g : RiemannianMetric n M) (a6m alpha : ℝ) where
  kLF : alpha ∈ Ioo 1 (1 + a6m)
  map : C(aZ, M)
  chart : ∀ p : aZ, g9D g alpha map p
structure aRJ (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (u : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n))
    (center : aW) (radius : ℝ) where
  radius_pos : 0 < radius
  b9b : MapsTo u (Metric.closedBall center radius) (extChartAt (𝓡 n) b).target
  a8N : Qp u (Metric.closedBall center radius)
  bHT : MemLp u (ENNReal.ofReal (2 * alpha))
    (volume.restrict (Metric.ball center radius))
  bgN : ∀ i, MemLp (V i) (ENNReal.ofReal (2 * alpha))
    (volume.restrict (Metric.ball center radius))
  aUg : ∀ (i : Fin 2) (a : Fin n),
    aaK i (fun z => V i z a) (fun z => u z a)
      (Metric.ball center radius)
  gnk : ∀ phi : aW → Qa ℝ (Fin n),
    Qi ℝ ∞ phi → Qo phi → tsupport phi ⊆ Metric.ball center radius →
    IntegrableOn (a6l g b alpha u V phi) (Metric.ball center radius)
  variation_zero : ∀ phi : aW → Qa ℝ (Fin n),
    Qi ℝ ∞ phi → Qo phi → tsupport phi ⊆ Metric.ball center radius →
    (∫ z in Metric.ball center radius, a6l g b alpha u V phi z) = 0
def fDZ (g : RiemannianMetric n M) : Prop :=
  ∀ (b : M) (u : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n)) (center : aW) (radius : ℝ),
    aRJ g b 1 u V center radius → Qg ℝ ∞ u center
theorem g9D.nUd {g : RiemannianMetric n M} {alpha : ℝ}
    {f : C(aZ, M)} {p : aZ} (S : g9D g alpha f p) :
    aRJ g (f p) alpha (crd (n := n) f p) S.column
      ((chartAt aW p) p) S.radius where
  radius_pos := S.radius_pos
  b9b := by
    intro z hz
    simpa only [extChartAt_target, modelWithCornersSelf_coe_symm, Set.preimage_id_eq,
      modelWithCornersSelf_coe, Set.range_id, Set.inter_univ, id_eq,
      crd, Function.comp_apply] using
      (chartAt (Qa ℝ (Fin n)) (f p)).map_source (S.nVO hz)
  a8N := S.a8N
  bHT := S.bHT
  bgN := S.bgN
  aUg := S.aUg
  gnk := S.gnk
  variation_zero := S.variation_zero
structure bB4 {m : ℕ}
    (u : aW → Qa ℝ (Fin m))
    (V : Fin 2 → aW → Qa ℝ (Fin m))
    (center : aW) (gnC : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  bgR : radius < gnC
  a8N : Qp u (Metric.closedBall center radius)
  bHT : MemLp u 2 (volume.restrict (Metric.ball center radius))
  bgN : ∀ q : ℝ, 1 ≤ q → ∀ i : Fin 2,
    MemLp (V i) (ENNReal.ofReal q) (volume.restrict (Metric.ball center radius))
  aUg : ∀ (i : Fin 2) (a : Fin m),
    aaK i (fun z => V i z a) (fun z => u z a)
      (Metric.ball center radius)
  k8 : Fin 2 → Fin 2 → aW → Qa ℝ (Fin m)
  k8_memLp : ∀ i j, MemLp (k8 i j) 2
    (volume.restrict (Metric.ball center radius))
  dxU : ∀ (i j : Fin 2) (a : Fin m),
    aaK j (fun z => k8 i j z a) (fun z => V i z a)
      (Metric.ball center radius)
structure bsC {m : ℕ}
    (u : aW → Qa ℝ (Fin m))
    (V : Fin 2 → aW → Qa ℝ (Fin m))
    (center : aW) (radius : ℝ) where
  radius_pos : 0 < radius
  a8N : Qp u (Metric.closedBall center radius)
  bHT : MemLp u 2 (volume.restrict (Metric.ball center radius))
  bgN : ∀ i, MemLp (V i) 2 (volume.restrict (Metric.ball center radius))
  aUg : ∀ (i : Fin 2) (a : Fin m),
    aaK i (fun z => V i z a) (fun z => u z a)
      (Metric.ball center radius)
  cky : ℝ
  nWK : 0 < cky
  b9b : MapsTo u (Metric.closedBall center radius)
    (Metric.ball (u center) (cky / 2))
  asX : (aW × Qa ℝ (Fin m)) →
    (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →
    (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ
  source : (aW × Qa ℝ (Fin m)) →
    (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →
    Qa ℝ (Fin m) →L[ℝ] ℝ
  nu : ℝ
  constant : ℝ
  dxT : 0 < nu
  an2 : 0 < constant
  asX_continuous : Qp (fun z => asX z.1 z.2)
    ((Metric.closedBall center radius ×ˢ Metric.closedBall (u center) cky) ×ˢ univ)
  en7 : Qp (fun z => source z.1 z.2)
    ((Metric.closedBall center radius ×ˢ Metric.closedBall (u center) cky) ×ˢ univ)
  asX_bound : ∀ x ∈ Metric.closedBall center radius ×ˢ
      Metric.closedBall (u center) cky, ∀ q,
    ‖asX x q‖ ≤ constant * (1 + ‖q‖)
  g9M : ∀ x ∈ Metric.closedBall center radius ×ˢ
      Metric.closedBall (u center) cky, ∀ q,
    ‖source x q‖ ≤ constant * (1 + ‖q‖ ^ 2)
  asX_monotone : ∀ x ∈ Metric.closedBall center radius ×ˢ
      Metric.closedBall (u center) cky, ∀ q r,
    nu * ‖q - r‖ ^ 2 ≤ (asX x q - asX x r) (q - r)
  asX_gradient_bound : ∀ x ∈ Metric.closedBall center radius ×ˢ
      Metric.closedBall (u center) cky, ∀ q r,
    ‖asX x q - asX x r‖ ≤ constant * ‖q - r‖
  asX_base_bound : ∀ x ∈ Metric.closedBall center radius ×ˢ
      Metric.closedBall (u center) cky,
    ∀ y ∈ Metric.closedBall center radius ×ˢ Metric.closedBall (u center) cky, ∀ q,
      ‖asX y q - asX x q‖ ≤ constant * (1 + ‖q‖) * ‖y - x‖
  jiR : ∀ x ∈ Metric.closedBall center radius ×ˢ
      Metric.closedBall (u center) cky, ∀ q r,
    ‖source x q - source x r‖ ≤ constant * (1 + ‖q‖ + ‖r‖) * ‖q - r‖
  jiS : ∀ x ∈ Metric.closedBall center radius ×ˢ
      Metric.closedBall (u center) cky,
    ∀ y ∈ Metric.closedBall center radius ×ˢ Metric.closedBall (u center) cky, ∀ q,
      ‖source y q - source x q‖ ≤ constant * (1 + ‖q‖ ^ 2) * ‖y - x‖
  asX_integrable : ∀ phi : aW → Qa ℝ (Fin m),
    Qi ℝ ∞ phi → Qo phi → tsupport phi ⊆ Metric.ball center radius →
    IntegrableOn (fun z => asX (z, u z) (V 0 z, V 1 z)
      (fderiv ℝ phi z (EuclideanSpace.single 0 1),
        fderiv ℝ phi z (EuclideanSpace.single 1 1))) (Metric.ball center radius)
  kNn : ∀ phi : aW → Qa ℝ (Fin m),
    Qi ℝ ∞ phi → Qo phi → tsupport phi ⊆ Metric.ball center radius →
    IntegrableOn (fun z => source (z, u z) (V 0 z, V 1 z) (phi z))
      (Metric.ball center radius)
  equation : ∀ phi : aW → Qa ℝ (Fin m),
    Qi ℝ ∞ phi → Qo phi → tsupport phi ⊆ Metric.ball center radius →
    (∫ z in Metric.ball center radius, asX (z, u z) (V 0 z, V 1 z)
      (fderiv ℝ phi z (EuclideanSpace.single 0 1),
        fderiv ℝ phi z (EuclideanSpace.single 1 1))) =
      ∫ z in Metric.ball center radius, source (z, u z) (V 0 z, V 1 z) (phi z)
end PoincareMT.q6
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Set Filter
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sO2 (D : _root_.PoincareMT.aO g)
    {q : M → ℝ} {φ : ℝ → ℝ} {V : Set ℝ} {x : M}
    (hq : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (hV : IsOpen V) (hφ : Qv ℝ ∞ φ V) (hx : q x ∈ V) :
    D.laplacian (fun y => φ (q y)) x =
      deriv φ (q x) * D.laplacian q x +
        deriv (deriv φ) (q x) * M04.aOX g q x := by
  have hqd (y : M) : Qr (𝓡 n) 𝓘(ℝ, ℝ) q y :=
    (hq y).mdifferentiableAt (by simp)
  have hchain {f : ℝ → ℝ} {y : M} (hf : Qs ℝ f (q y))
      (a : Qb (𝓡 n) y) :
      mvfderiv (𝓡 n) (fun z => f (q z)) y a =
        deriv f (q y) * mvfderiv (𝓡 n) q y a := by
    change mvfderiv (𝓡 n) (f ∘ q) y a = _
    rw [mvfderiv_comp_apply y hf.mdifferentiableAt (hqd y) a]
    simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    exact fderiv_eq_deriv_mul (𝕜 := ℝ)
  have hφ' : Qv ℝ ∞ (deriv φ) V :=
    hφ.deriv_of_isOpen hV (by simp)
  have hφd {y : M} (hy : q y ∈ V) : Qs ℝ φ (q y) :=
    (hφ.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have g9g {y : M} (hy : q y ∈ V) : Qs ℝ (deriv φ) (q y) :=
    (hφ'.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hH (a b : Qb (𝓡 n) x) :
      D.k8 (fun y => φ (q y)) x a b =
        deriv φ (q x) * D.k8 q x a b +
          deriv (deriv φ) (q x) * mvfderiv (𝓡 n) q x a * mvfderiv (𝓡 n) q x b := by
    let X := FiberBundle.extend (Qa ℝ (Fin n)) a
    let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
    let Q := fun y => mvfderiv (𝓡 n) q y (Y y)
    have heq : (fun y => mvfderiv (𝓡 n) (fun z => φ (q z)) y (Y y)) =ᶠ[𝓝 x]
        (fun y => deriv φ (q y) * Q y) := by
      filter_upwards [hq.continuous.continuousAt.preimage_mem_nhds
        (hV.mem_nhds hx)] with y hy
      exact hchain (hφd hy) (Y y)
    have hQd : Qr (𝓡 n) 𝓘(ℝ, ℝ) Q x :=
      (M04.cON (hq x)
        (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
          (EuclideanSpace ℝ (Fin n)) b)).mdifferentiableAt (by simp)
    have hpd : Qr (𝓡 n) 𝓘(ℝ, ℝ) (fun y => deriv φ (q y)) x :=
      (g9g hx).mdifferentiableAt.comp x (hqd x)
    have hder : mvfderiv (𝓡 n)
        (fun y => mvfderiv (𝓡 n) (fun z => φ (q z)) y (Y y)) x a =
        deriv φ (q x) * mvfderiv (𝓡 n) Q x a +
          deriv (deriv φ) (q x) * mvfderiv (𝓡 n) q x a * mvfderiv (𝓡 n) q x b := by
      have he : mvfderiv (𝓡 n)
          (fun y => mvfderiv (𝓡 n) (fun z => φ (q z)) y (Y y)) x =
          mvfderiv (𝓡 n) (fun y => deriv φ (q y) * Q y) x := heq.mfderiv_eq
      rw [he]
      erw [mvfderiv_fun_mul hpd hQd]
      simp only [add_apply, smul_apply, smul_eq_mul, hchain (g9g hx),
        Q, Y, FiberBundle.extend_apply_self]
      ring
    change mvfderiv (𝓡 n)
        (fun y => mvfderiv (𝓡 n) (fun z => φ (q z)) y (Y y)) x (X x) -
        mvfderiv (𝓡 n) (fun z => φ (q z)) x (D.connection Y x (X x)) =
      deriv φ (q x) * (mvfderiv (𝓡 n) Q x (X x) -
        mvfderiv (𝓡 n) q x (D.connection Y x (X x))) + _
    simp only [X, FiberBundle.extend_apply_self]
    rw [hder, hchain (hφd hx)]
    ring
  simp only [aO.laplacian, hH, Finset.sum_add_distrib, ← Finset.mul_sum,
    M04.aOX, pow_two, mul_assoc]
end PoincareMT.q6
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sOy (D : _root_.PoincareMT.aO g) (q : M → ℝ) (p : M) :
    M04.aOX g q p = g.inner p (D.gradient q p) (D.gradient q p) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold M04.aOX
  simp_rw [← D.aha]
  change (∑ i, (inner ℝ (D.gradient q p) (g.orthonormalBasis p i)) ^ 2) =
    inner ℝ (D.gradient q p) (D.gradient q p)
  rw [real_inner_self_eq_norm_sq]
  simpa only [real_inner_comm] using (g.orthonormalBasis p).sum_sq_inner_right (D.gradient q p)
theorem sOz (D : _root_.PoincareMT.aO g) {q : M → ℝ}
    (hq : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (M04.aOX g q) := by
  have heq : M04.aOX g q = fun p => g.inner p (D.gradient q p) (D.gradient q p) :=
    funext (sOy D q)
  rw [heq]
  exact D.bBL hq hq
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.Proofs.lT
export PoincareMT.LoopSpace (lO kJR aoc aDi eHX gl7 dxP bn9 c7z kJT dxo d3m jig jih kMr c7O eIK e9G bR2 ay0 jgz d3l jgA cOw jgB jgx jgw eHW g8k b4w e9F fEm g9q jgp gmc bl5 d3o e9D eIL en2 ceG d3n gnc eIM faC kMs kJ0 amC dj2 cey aPt gl2 bEE aCW cYc gnd jgr gl4 jgv bOf gl6 g8l)
end PoincareMT.Proofs.lT
namespace PoincareMT.Proofs.lT
export PoincareMT (gl3)
end PoincareMT.Proofs.lT
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT.aO
private theorem kKz
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M]
    {f : M → ℝ} {γ : ℝ → M} {W : (y : M) → Qb (𝓡 n) y} {s : ℝ}
    (hf : Qr (𝓡 n) 𝓘(ℝ, ℝ) f (γ s))
    (hγ : IsMIntegralCurveAt (I := 𝓡 n) γ W s) :
    Qk (fun t => f (γ t)) (mvfderiv (𝓡 n) f (γ s) (W (γ s))) s := by
  have hd := hf.hasMFDerivAt.comp s hγ.hasMFDerivAt
  have hd' := (hasMFDerivAt_iff_hasFDerivAt.mp hd).hasDerivAt
  change HasDerivAt (fun t => f (γ t))
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ s) ((1 : ℝ) • W (γ s))) s at hd'
  simpa [mvfderiv, NormedSpace.fromTangentSpace] using hd'
end PoincareMT.aO
theorem PoincareMT.aO.sIm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f h : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ h U)
    {l H c : ℝ} (hl : 0 < l) (hH : 0 ≤ H) (hc : 0 < c)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient h y))
    (e9O : ∀ y ∈ U, g.cV y (D.gradient h y) ≤ 1)
    (ckq : ∀ y ∈ U, g.cV y (D.gradient f y) ≤ 1)
    (agQ : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 n) y,
      mvfderiv (𝓡 n) h y v = 0 → D.k8 h y v v ≤ H * g.inner y v v)
    (hpair : ∀ y ∈ U, g.inner y (D.gradient f y) (D.gradient h y) ≤ -c)
    (hcomplete : PoincareMT.mC g) (p : M)
    {r R T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (aMU : r + T / l ≤ R)
    (hball : {y | g.edist p y ≤ ENNReal.ofReal R} ⊆ U) (t : ℝ) :
    let K := {y | g.edist p y ≤ ENNReal.ofReal r ∧ t ≤ f y ∧ f y ≤ t + c * T}
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M) (σ : M → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (-δ) (T + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, (∀ s ∈ Ioo (-δ) (T + δ), Φ (s, y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) (fun s => Φ (s, y))
          (D.aBx h) (Ioo (-δ) (T + δ))) ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ V ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun y => Φ (σ y, y)) V ∧
      (∀ y ∈ V, σ y ∈ Ioo (-δ) (T + δ) ∧ f (Φ (σ y, y)) = t ∧
        |σ y| ≤ |f y - t| / c ∧ (0 ≤ σ y ↔ t ≤ f y) ∧
        (f y = t → Φ (σ y, y) = y)) ∧
      ∀ y ∈ K, σ y ∈ Icc 0 T ∧
        ∀ v : TangentSpace (𝓡 n) y,
          g.cV (Φ (σ y, y))
              (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (σ z, z)) y v) ≤
            (1 + 1 / c) * Real.exp ((H / l ^ 2) * ((f y - t) / c)) *
              g.cV y v := by
  dsimp only
  let K := {y | g.edist p y ≤ ENNReal.ofReal r ∧ t ≤ f y ∧ f y ≤ t+c*T}
  have mD (y : M) (hy : y ∈ U) :
      mvfderiv (𝓡 n) f y (D.aBx h y) ≤ -c :=
    kKA D f h y hl hc (oR y hy) (e9O y hy) (hpair y hy)
  obtain ⟨W, δ, Φ, hWo, hBW, hWU, hδ, hΦ, hzero, amZ, hexp⟩ :=
    D.nSl
      hU hh hl hH oR agQ hcomplete p hr hT aMU hball
  let F : ℝ × M → ℝ := fun q => f (Φ q)
  let F' : ℝ × M → ℝ := fun q => mvfderiv (𝓡 n) f (Φ q) (D.aBx h (Φ q))
  have bbI : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F
      (Ioo (-δ) (T+δ) ×ˢ W) :=
    hf.comp hΦ (fun q hq => (amZ q.2 hq.2).1 q.1 hq.1)
  have hder (y : M) (hy : y∈W) (s : ℝ) (hs : s∈Ioo (-δ) (T+δ)) :
      HasDerivAt (fun u => F (u,y)) (F' (s,y)) s :=
    kKz
      ((hf.contMDiffAt (hU.mem_nhds ((amZ y hy).1 s hs))).mdifferentiableAt (by simp))
      ((amZ y hy).2.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs))
  have hbound (y : M) (hy : y∈W) (s : ℝ) (hs : s∈Ioo (-δ) (T+δ)) :
      F' (s,y) ≤ -c := mD _ ((amZ y hy).1 s hs)
  obtain ⟨V, σ, hVo, hVW, hKV, hσ, bbG, avE⟩ :=
    Poincare.Manifold.nLy
      hWo hT hδ hc bbI hder hbound t
  have hK : K ⊆ V := by
    intro y hy
    apply hKV
    have hyW := hBW hy.1
    refine ⟨hyW, ?_, ?_⟩
    · simpa only [F, hzero y hyW] using hy.2.1
    · simpa only [F, hzero y hyW] using hy.2.2
  have hR : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun y => Φ (σ y,y)) V :=
    hΦ.comp (hσ.prodMk contMDiffOn_id) (fun y hy => ⟨(bbG y hy).1,hVW hy⟩)
  refine ⟨V, δ, Φ, σ, hVo, hK, hVW.trans hWU, hδ,
    hΦ.mono (prod_mono_right hVW), fun y hy => hzero y (hVW hy),
    fun y hy => amZ y (hVW hy), hσ, hR, ?_, ?_⟩
  · intro y hy
    refine ⟨(bbG y hy).1, (bbG y hy).2.1, ?_, ?_, ?_⟩
    · simpa only [F, hzero y (hVW hy)] using (bbG y hy).2.2.1
    · simpa only [F, hzero y (hVW hy)] using (bbG y hy).2.2.2.1
    · intro hfy
      have heq : F (0,y)=t := by simpa only [F,hzero y (hVW hy)] using hfy
      rw [(bbG y hy).2.2.2.2 heq,hzero y (hVW hy)]
  intro y hy
  have hyV := hK hy
  have hyW := hVW hyV
  have htime : σ y ∈ Icc 0 T := avE y hyV
    (by simpa only [F,hzero y hyW] using hy.2.1)
    (by simpa only [F,hzero y hyW] using hy.2.2)
  refine ⟨htime, ?_⟩
  intro v
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (z : M) (u w : TangentSpace (𝓡 n) z) : ⟪u,w⟫_ℝ=g.inner z u w := rfl
  let z := Φ (σ y,y)
  have hzU : z∈U := (amZ y hyW).1 _ (bbG y hyV).1
  have kKB := (hσ.contMDiffAt (hVo.mem_nhds hyV)).mdifferentiableAt (by simp)
  have hfd := (hf.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
  have oW : (fun q => f (Φ (σ q,q))) =ᶠ[𝓝 y] (fun _ => t) := by
    filter_upwards [hVo.mem_nhds hyV] with q hq
    exact (bbG q hq).2.1
  have hL : ∀ w : TangentSpace (𝓡 n) y, mvfderiv (𝓡 n) h y w=0 →
      g.cV z (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ y,q)) y w) ≤
        Real.exp ((H/l^2)*σ y)*g.cV y w := by
    intro w hw
    have he := (hexp y hyW (σ y) htime).2 w hw
    rw [← hi,← hi,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    have heq : (Real.exp ((H/l^2)*σ y))^2 = Real.exp (2*(H/l^2)*σ y) := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    change ‖mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ y,q)) y w‖ ≤ Real.exp ((H/l^2)*σ y)*‖w‖
    have hpos := mul_nonneg (Real.exp_pos ((H/l^2)*σ y)).le (norm_nonneg w)
    nlinarith [norm_nonneg (mfderiv (𝓡 n) (𝓡 n) (fun q => Φ (σ y,q)) y w)]
  have hd := D.nSq
    hU hWo hh hl oR (by linarith : -δ<0) (by linarith : 0<T+δ)
    hΦ hzero amZ hyW (bbG y hyV).1 kKB hfd oW hc
    (Real.exp_pos _).le (e9O z hzU) (ckq z hzU) (hpair z hzU) hL v
  apply hd.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤1+1/c)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hH (sq_nonneg l))
  have eIc := (bbG y hyV).2.2.1
  simpa only [F,hzero y hyW,abs_of_nonneg htime.1,abs_of_nonneg (sub_nonneg.mpr hy.2.1)]
    using eIc
end
end
section
noncomputable section
open Set Filter PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nSs
    (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qr (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    D.aBx (fun y => -f y) x = -D.aBx f x := by
  have hg : D.gradient (fun y => -f y) x = -D.gradient f x := by
    have hh := D.cx0 hf (differentiableAt_id.neg)
    have hd : deriv (fun r : ℝ => -r) (f x) = -1 := (hasDerivAt_id (f x)).neg.deriv
    change D.gradient (fun y => -f y) x = deriv (fun r : ℝ => -r) (f x) • D.gradient f x at hh
    simpa only [hd, neg_one_smul] using hh
  simp only [aBx, hg, map_neg, neg_apply, neg_neg, smul_neg]
end PoincareMT.aO
namespace PoincareMT.aO
open Poincare.Geometry.Riemannian.e9P.Gradient.Flow
theorem jgX
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (D.aBx f)) U := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro x hx
  have oR := D.aH7 (hf.contMDiffAt (hU.mem_nhds hx))
  have hpair : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x :=
    oR.inner_bundle oR
  have hnonzero : g.inner x (D.gradient f x) (D.gradient f x) ≠ 0 :=
    fun hz => hreg x hx ((nSr D f x).mp hz)
  exact (((contDiffAt_inv ℝ hnonzero).contMDiffAt.comp x hpair).smul_section oR).contMDiffWithinAt
end PoincareMT.aO
open TopologicalSpace Poincare.Geometry.Manifold.ahV
namespace PoincareMT.aO
local instance {n : ℕ} : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem nSt
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    {g : RiemannianMetric (n + 1) M} (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b : ℝ} (hab : a ≤ b) (sW : IsCompact {x | x ∈ U ∧ f x ∈ Icc a b}) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ {x | x ∈ U ∧ f x = a} ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ Φ
        (Ioo (-δ) (b-a+δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0,y) = y) ∧
      (∀ y ∈ V, (∀ t ∈ Ioo (-δ) (b-a+δ), Φ (t,y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 (n + 1)) (fun t => Φ (t,y))
          (D.aBx f) (Ioo (-δ) (b-a+δ))) ∧
      ∀ c ∈ Icc a b,
        letI := ahu hf U hreg n a
        letI := ahu hf U hreg n c
        ∃ e : Diffeomorph (𝓡 n) (𝓡 n) (akZ f U a) (akZ f U c) ∞,
          ∀ x, aai f U c (e x) = Φ (c-a, aai f U a x) := by
  have hcompact (c : ℝ) (hc : c ∈ Icc a b) :
      IsCompact {x | x ∈ U ∧ f x = c} := by
    have hh := sW.inter_right (isClosed_eq hf.continuous continuous_const (f := f) (g := fun _ => c))
    convert hh using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro hx
      exact ⟨⟨hx.1, hx.2 ▸ hc⟩, hx.2⟩
    · exact fun hx => ⟨hx.1.1, hx.2⟩
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  obtain ⟨V, δ, Φ, hV, hKV, hVU, hδ, hΦ, oC, amZ, oW⟩ :=
    D.jgY hf U.isOpen hreg sW
      (hcompact a ha) (fun _ hx => hx.1) (sub_nonneg.mpr hab)
      (fun _ hx => hx.2.ge) (fun x hx => by rw [hx.2]; linarith)
  have hX := (D.jgX U.isOpen hf.contMDiffOn hreg).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hneg : D.aBx (fun x => -f x) = fun x => -D.aBx f x :=
    funext (fun x => D.nSs ((hf x).mdifferentiableAt (by simp)))
  refine ⟨V,δ,Φ,hV,hKV,hVU,hδ,hΦ,oC,amZ,?_⟩
  intro c hc
  let := ahu hf U hreg n a
  let := ahu hf U hreg n c
  have kKD : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun y => -f y) x ≠ 0 := by
    intro x hx
    change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (-f) x ≠ 0
    rw [mfderiv_neg]
    exact neg_ne_zero.mpr (hreg x hx)
  have kKE : IsCompact {x | x ∈ U ∧ -f x ∈ Icc (-b) (-a)} := by
    convert sW using 1
    ext x
    simp only [mem_ofPred_eq, mem_Icc, neg_le_neg_iff]
    tauto
  obtain ⟨W, ε, Ψ, hW, hKW, hWU, hε, hΨ, jgZ, fDM, kKF⟩ :=
    D.jgY hf.neg U.isOpen kKD kKE
      (hcompact c hc) (fun _ hx => hx.1) (sub_nonneg.mpr hc.1)
      (fun x hx => by rw [hx.2]; linarith [hc.2])
      (fun x hx => by rw [hx.2]; linarith)
  let s := c-a
  have hs : s ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr hc.1, sub_le_sub_right hc.2 a⟩
  have hsδ : s ∈ Ioo (-δ) (b-a+δ) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hsε : s ∈ Ioo (-ε) (s+ε) := ⟨by linarith [hs.1],by linarith⟩
  have hxV (x : akZ f U a) : aai f U a x ∈ V := hKV ⟨x.1.2,x.2⟩
  have hyW (y : akZ f U c) : aai f U c y ∈ W := hKW ⟨y.1.2,y.2⟩
  have hfwd (x : akZ f U a) :
      Φ (s,aai f U a x) ∈ U ∧ f (Φ (s,aai f U a x)) = c := by
    refine ⟨(amZ _ (hxV x)).1 s hsδ, ?_⟩
    rw [oW _ (hxV x) s hs, show f (aai f U a x) = a from x.2]
    dsimp [s]
    ring
  have nSu (y : akZ f U c) :
      Ψ (s,aai f U c y) ∈ U ∧ f (Ψ (s,aai f U c y)) = a := by
    refine ⟨(fDM _ (hyW y)).1 s hsε, ?_⟩
    have hh := kKF _ (hyW y) s ⟨hs.1,le_rfl⟩
    change -f (Ψ (s,aai f U c y)) = -f (aai f U c y) + s at hh
    rw [show f (aai f U c y) = c from y.2] at hh
    dsimp [s] at hh
    linarith
  let F : akZ f U a → akZ f U c :=
    fun x => ⟨⟨Φ (s,aai f U a x), (hfwd x).1⟩, (hfwd x).2⟩
  let G : akZ f U c → akZ f U a :=
    fun y => ⟨⟨Ψ (s,aai f U c y), (nSu y).1⟩, (nSu y).2⟩
  have tO : Ioo (-δ) (s+δ) ⊆ Ioo (-δ) (b-a+δ) :=
    Ioo_subset_Ioo le_rfl (by linarith [hs.2])
  have hGF : Function.LeftInverse G F := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    have hh := Poincare.Manifold.kFt U.isOpen hX hs.1 hδ hε
      (fun t ht => (amZ _ (hxV x)).1 t (tO ht))
      ((amZ _ (hxV x)).2.mono tO)
      (by simpa only [hneg] using (fDM _ (hyW (F x))).2)
      (by simpa only [F, aai] using (jgZ _ (hyW (F x))).symm)
    exact hh.trans (oC _ (hxV x))
  have hFG : Function.RightInverse G F := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    have sIo : ContMDiffOn (𝓡 (n + 1)) ((𝓡 (n + 1)).prod (𝓡 (n + 1))) 1
        (T% (fun x => -D.aBx f x)) U := by
      intro x hx
      exact (hX x hx).neg_section
    have hh := Poincare.Manifold.kFt U.isOpen sIo hs.1 hε hδ
      (fDM _ (hyW y)).1
      (by simpa only [hneg] using (fDM _ (hyW y)).2)
      (by simpa only [neg_neg] using ((amZ _ (hxV (G y))).2.mono tO))
      (by simpa only [G, aai] using (oC _ (hxV (G y))).symm)
    exact hh.trans (jgZ _ (hyW y))
  have hFs : ContMDiff (𝓡 n) (𝓡 n) ∞ F := by
    intro x
    apply (cxU hf n c U hreg F x).mpr
    exact (hΦ.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hsδ,hxV x⟩)).comp x
      (contMDiffAt_const.prodMk (aTb hf U hreg n a x))
  have hGs : ContMDiff (𝓡 n) (𝓡 n) ∞ G := by
    intro y
    apply (cxU hf n a U hreg G y).mpr
    exact (hΨ.contMDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨hsε,hyW y⟩)).comp y
      (contMDiffAt_const.prodMk (aTb hf U hreg n c y))
  exact ⟨{ toFun := F
           invFun := G
           left_inv := hGF
           right_inv := hFG
           contMDiff_toFun := hFs
           contMDiff_invFun := hGs }, fun _ => rfl⟩
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [PreconnectedSpace M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem sEa
    (g : RiemannianMetric n M) (p : M) :
    ∃ f : M → ℝ, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y : M, (g.edist y p).toReal < r →
        f y = (g.edist y p).toReal ^ 2 := by
  let := g.toMetricSpace
  let E := Qa ℝ (Fin n)
  obtain ⟨e, h0, he0, he, he', afr, _⟩ := g.eHQ p
  obtain ⟨r, hr, hsource, hdist⟩ :=
    g.fDr p e h0 he0 he he' afr
  let ρ : M → ℝ := fun y => g.inner p (e.symm y) (e.symm y)
  have afR : Qi ℝ ∞ (fun v : E => g.inner p v v) :=
    (contDiff_const.clm_apply contDiff_id).clm_apply contDiff_id
  have hρ : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ e.target :=
    (contMDiff_iff_contDiff.mpr afR).comp_contMDiffOn he'
  obtain ⟨f, hf, heq⟩ := Poincare.Manifold.cXY
    e.open_target hρ (he0 ▸ e.map_source h0)
  have hnorm : Qq (fun v : E => g.cV p v) := by
    unfold cV
    exact Real.continuous_sqrt.comp
      ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
  have hV : {v : E | g.cV p v < r} ∈ 𝓝 0 :=
    (isOpen_lt hnorm continuous_const).mem_nhds (by simpa [cV] using hr)
  have hU : e '' {v : E | g.cV p v < r} ∈ 𝓝 p := by
    simpa only [he0] using e.image_mem_nhds h0 hV
  have sEb : ∀ᶠ y in 𝓝 p, f y = (g.edist y p).toReal ^ 2 := by
    filter_upwards [heq, hU] with y hy hyU
    obtain ⟨v, hv, rfl⟩ := hyU
    rw [hy]
    change g.inner p (e.symm (e v)) (e.symm (e v)) = _
    rw [e.left_inv (hsource hv)]
    have hd : (g.edist (e v) p).toReal = g.cV p v := by
      change dist (e v) p = _
      rw [dist_comm, g.toMetricSpace_dist, hdist v hv]
      exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
    rw [hd]
    exact (Real.sq_sqrt (by
      by_cases hv0 : v = 0
      · simp [hv0]
      · exact (g.pos p v hv0).le)).symm
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp sEb
  exact ⟨f, hf, s, hs, fun y hy => hball hy⟩
theorem nQJ
    (g : RiemannianMetric n M) (p : M) :
    ∃ f : M → ℝ, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      g.gradient f p = 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ y : M, (g.edist y p).toReal < r → f y = (g.edist y p).toReal ^ 2) ∧
      ∀ y : M, (g.edist y p).toReal < r → ∀ γ : ℝ → M,
        g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
        γ (g.edist y p).toReal = p →
        (∀ s ∈ Icc 0 (g.edist y p).toReal,
          g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = 1) →
        (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
        mvfderiv (𝓡 n) f y (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) =
          -2 * (g.edist y p).toReal := by
  let := g.toMetricSpace
  obtain ⟨f, hf, r, hr, heq⟩ := g.sEa p
  have hfp : f p = 0 := by
    have hp := heq p (by simpa only [← g.toMetricSpace_dist, dist_self] using hr)
    simpa only [← g.toMetricSpace_dist, dist_self, zero_pow (by decide : 2 ≠ 0)] using hp
  have hmin : IsLocalMin f p := by
    filter_upwards [Metric.ball_mem_nhds p hr] with y hy
    rw [hfp, heq y hy]
    exact sq_nonneg _
  have hneg := aO.e9w hf.neg hmin.neg
  have nQR : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p = 0 := by
    have cev : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (-f) p = 0 := by
      ext v
      exact congrArg (fun A => A v) hneg
    rwa [mfderiv_neg, neg_eq_zero] at cev
  refine ⟨f, hf, (g.dw2 f p).mpr nQR,
    r, hr, heq, ?_⟩
  intro y hy γ hγ hγ0 hγL _hspeed bgH
  let L := (g.edist y p).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  by_cases hzero : L = 0
  · have hyp : y = p := dist_eq_zero.mp hzero
    rw [hyp]
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p _ = _
    rw [nQR, zero_apply]
    have kJg : (g.edist p p).toReal = 0 := dist_self p
    rw [kJg, mul_zero]
  have alq : 0 < L := lt_of_le_of_ne hL (Ne.symm hzero)
  have hγd := (hγ.contMDiffAt (show (0 : ℝ) ∈ Icc 0 L from
    ⟨le_rfl, hL⟩)).mdifferentiableAt (by simp)
  have hfd := (hf (γ 0)).mdifferentiableAt (by simp)
  have hd := (hasMFDerivAt_iff_hasFDerivAt.mp
    (hfd.hasMFDerivAt.comp 0 hγd.hasMFDerivAt)).hasDerivAt
  have hscalar : Qk (fun t => f (γ t))
      (mvfderiv (𝓡 n) f y (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)) 0 := by
    change HasDerivAt (fun t => f (γ t))
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)) 0 at hd
    rw [hγ0] at hd
    exact hd
  have nQS : ∀ t ∈ Icc 0 L, f (γ t) = (L - t) ^ 2 := by
    intro t ht
    have hdist : (g.edist (γ t) p).toReal = L - t := by
      rw [← hγL, bgH t ht L ⟨hL, le_rfl⟩,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonpos (sub_nonpos.mpr ht.2)]
      ring
    rw [heq (γ t) (by rw [hdist]; dsimp [L] at *; linarith [ht.1]), hdist]
  have am5 : Qk (fun t : ℝ => (L - t) ^ 2) (-2 * L) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).const_sub L).pow 2 using 1
    norm_num
  have ars : HasDerivWithinAt (fun t => f (γ t)) (-2 * L) (Icc 0 L) 0 :=
    am5.hasDerivWithinAt.congr nQS (nQS 0 ⟨le_rfl, hL⟩)
  exact (hscalar.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc alq 0 ⟨le_rfl, hL⟩)).symm.trans
      (ars.derivWithin (uniqueDiffOn_Icc alq 0 ⟨le_rfl, hL⟩))
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sD3
    (D : aO g) {rho : M → ℝ} {U : Set M} {gamma : ℝ → M}
    {L H : ℝ} (hL : 0 ≤ L) (hU : IsOpen U)
    (jD : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U)
    (kN : g.og gamma (Icc (0 : ℝ) L))
    (ckl : ∀ t ∈ Icc (0 : ℝ) L, gamma t ∈ U)
    (oM : ∀ t ∈ Icc (0 : ℝ) L,
      g.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1) = 1)
    (agQ : ∀ t ∈ Ioo (0 : ℝ) L,
      D.k8 rho (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1) ≤ H) :
    rho (gamma L) - rho (gamma 0) ≤
      L * mvfderiv (𝓡 n) rho (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) + H * L ^ 2 / 2 := by
  let F : ℝ → ℝ := rho ∘ gamma
  have fO (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      Qk F (deriv F t) t := by
    apply DifferentiableAt.hasDerivAt
    apply (contMDiffAt_iff_contDiffAt.mp
      (((jD.contMDiffAt (hU.mem_nhds (ckl t ht))).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp t (kN.contMDiffAt ht))).differentiableAt
      (by simp)
  have kJ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) L) :
      Qk (deriv F)
        (D.k8 rho (gamma t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1)) t :=
    D.dMC hU jD kN
      ⟨ht.1.le, ht.2.le⟩ (ckl t ⟨ht.1.le, ht.2.le⟩)
  have afR := Poincare.Analysis.fDs
    (f := F) (f' := deriv F)
    (f'' := fun t => D.k8 rho (gamma t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1))
    hL fO kJ agQ
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) L := ⟨le_rfl, hL⟩
  have hchain := congrArg (fun A => A (1 : ℝ))
    (mfderiv_comp 0
      ((jD.contMDiffAt (hU.mem_nhds (ckl 0 hzero))).mdifferentiableAt (by simp))
      ((kN.contMDiffAt hzero).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at hchain
  change deriv F 0 = mvfderiv (𝓡 n) rho (gamma 0)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) at hchain
  dsimp only [F, Function.comp_apply] at afR hchain ⊢
  rw [hchain] at afR
  linarith
end PoincareMT.aO
end
end
section
noncomputable section
open PoincareMT Filter
open scoped ContDiff Manifold Bundle Topology InnerProductSpace
namespace Poincare.Geometry.Riemannian.akh
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
private theorem nPF {n : ℕ}
    (D : aO (RiemannianMetric.aFI n)) (x u v : E n) :
    D.ajw x u v = 0 := by
  rw [D.glv]
  change abq.aaZ
    (RiemannianMetric.aFI n).jd x u v = 0
  rw [RiemannianMetric.nPG]
  simp
private theorem sBo {n : ℕ}
    (D : aO (RiemannianMetric.aFI n))
    (x u v w z : E n) : D.jW x u v w z = 0 := by
  have he (a b : E n) : D.aeZ a b = fun _ => 0 := by
    funext y
    exact nPF D y a b
  unfold aO.jW
  rw [D.bZJ]
  simp only [he, fderiv_const_apply, zero_apply, add_zero,
    sub_self, RiemannianMetric.a8E, inner_zero_left]
private theorem sBp {m n : ℕ} {F : E m → E n} {x : E m}
    (hF : Qs ℝ F x)
    (hunit : ∀ᶠ y in 𝓝 x, inner ℝ (F y) (F y) = 1) (u : E m) :
    inner ℝ (F x) (fderiv ℝ F x u) = 0 := by
  have hd := (hF.hasFDerivAt.inner ℝ hF.hasFDerivAt).fderiv
  have hz : fderiv ℝ (fun y => inner ℝ (F y) (F y)) x = 0 := by
    have heq : (fun y => inner ℝ (F y) (F y)) =ᶠ[𝓝 x] fun _ => 1 := hunit
    rw [heq.fderiv_eq, fderiv_const_apply]
  have he := congrArg (fun L => L u) hd
  rw [hz] at he
  simp only [zero_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply] at he
  rw [real_inner_comm (F x) (fderiv ℝ F x u)] at he
  linarith
open Poincare.Geometry.avP.aIX in
theorem sBq {m : ℕ}
    {h : RiemannianMetric m (E m)} (D' : aO h)
    {F : E m → E (m + 1)} {x : E m}
    (hF : ∀ᶠ y in 𝓝 x, Qg ℝ ∞ F y)
    (hunit : ∀ᶠ y in 𝓝 x, inner ℝ (F y) (F y) = 1)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b,
      h.inner y a b = inner ℝ (fderiv ℝ F y a) (fderiv ℝ F y b))
    (u v w z : E m) :
    D'.jW x u v w z =
      h.inner x u w * h.inner x v z - h.inner x u z * h.inner x v w := by
  let g := RiemannianMetric.aFI (m + 1)
  let D := g.a6k
  have aMg : ∀ᶠ y in 𝓝 x, ∀ a b,
      h.inner y a b = g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b) := d7
  have hNT : ∀ᶠ y in 𝓝 x, ∀ a, g.inner (F y) (F y) (fderiv ℝ F y a) = 0 := by
    filter_upwards [hF, hunit.eventually_nhds] with y hy hUy a
    exact sBp (hy.differentiableAt (by simp)) hUy a
  have hB (a b : E m) :
      g.inner (F x) (ayE D D' F x a b) (F x) = -h.inner x a b := by
    have he := kGt D D'
      hF.self_of_nhds (hF.self_of_nhds.differentiableAt (by simp)) hNT a b
    rw [dw1] at he
    simp only [awK, nPF,
      add_zero, map_neg, neg_apply] at he
    rw [← aMg.self_of_nhds, g.symm (F x) (F x)] at he
    linarith
  have hL := g7f aMg.self_of_nhds
  have hpair (a b c d : E m) :
      g.inner (F x) (ayE D D' F x a b)
        (ayE D D' F x c d) = h.inner x a b * h.inner x c d := by
    rw [jfo g (F x) (fderiv ℝ F x).toLinearMap hL
      (F x) hunit.self_of_nhds hNT.self_of_nhds _ _
      (c7o D D' hF.self_of_nhds aMg c d)]
    rw [hB, hB, neg_mul_neg]
  rw [g7d D D' hF aMg,
    sBo, zero_add, hpair, hpair]
theorem kIf {n : ℕ}
    (D : aO (ady n)) (x : ajl n)
    (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z =
      (ady n).inner x u w * (ady n).inner x v z -
        (ady n).inner x u z * (ady n).inner x v w := by
  let : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp [E]⟩
  let c := extChartAt (𝓡 n) x
  let y := c x
  let f : ajl n → E (n + 1) := (↑)
  let F : E n → E (n + 1) := f ∘ c.symm
  have hf : Qh (𝓡 n) (𝓡 (n + 1)) ∞ f := contMDiff_coe_sphere
  have hp : c.symm y = x := c.left_inv (mem_extChartAt_source x)
  have hc : Qj (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have glw : ∀ᶠ a in 𝓝 y, Qj (𝓡 n) (𝓡 n) ∞ c.symm a := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x)] with a ha
    exact (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x ha).contMDiffAt
      (extChartAt_target_mem_nhds' ha)
  have hF : ∀ᶠ a in 𝓝 y, Qg ℝ ∞ F a := by
    filter_upwards [glw] with a ha
    exact contMDiffAt_iff_contDiffAt.mp (hf.contMDiffAt.comp a ha)
  have hunit : ∀ᶠ a in 𝓝 y, inner ℝ (F a) (F a) = 1 := by
    apply Filter.Eventually.of_forall
    intro a
    have hnorm : ‖F a‖ = 1 := by
      simpa only [F, Function.comp_apply, f, Metric.mem_sphere, dist_zero_right]
        using (c.symm a).property
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  obtain ⟨gE, DE, d7⟩ := aO.fC0 (ady n) x
  have sBr : ∀ᶠ a in 𝓝 y, ∀ b d,
      gE.inner a b d = inner ℝ (fderiv ℝ F a b) (fderiv ℝ F a d) := by
    filter_upwards [d7, glw] with a hma hca b d
    have hder : fderiv ℝ F a =
        (mfderiv (𝓡 n) (𝓡 (n + 1)) f (c.symm a)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm a) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp a (hf.contMDiffAt.mdifferentiableAt (by simp))
        (hca.mdifferentiableAt (by simp))
    rw [hma, buU, RiemannianMetric.a8E, hder]
    rfl
  have hinv : ∀ᶠ a in 𝓝 y, (mfderiv (𝓡 n) (𝓡 n) c.symm a).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x)] with a ha
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm ha
  have hleft (a : Qb (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) c.symm y (mfderiv (𝓡 n) (𝓡 n) c x a) = a := by
    have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := 𝓡 n) (mem_extChartAt_source x)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
    exact congrArg (fun L => L a) hi
  let L := mfderiv (𝓡 n) (𝓡 n) c x
  have hm (a b : Qb (𝓡 n) x) :
      gE.inner y (L a) (L b) = (ady n).inner x a b := by
    have he := d7.self_of_nhds (L a) (L b)
    change gE.inner y (L a) (L b) = (ady n).inner (c.symm y)
      (mfderiv (𝓡 n) (𝓡 n) c.symm y (L a))
      (mfderiv (𝓡 n) (𝓡 n) c.symm y (L b)) at he
    simp only [L, hleft] at he
    erw [hp] at he
    exact he
  have ht := sBq DE hF hunit sBr (L u) (L v) (L w) (L z)
  rw [hm, hm, hm, hm] at ht
  rw [DE.cqU D hc hinv d7] at ht
  simp only [L, hleft] at ht
  erw [hp] at ht
  exact ht
theorem kIg {n : ℕ}
    (D : aO (ady n)) (x : ajl n)
    (u v : Qb (𝓡 n) x)
    (huv : (ady n).inner x u u * (ady n).inner x v v -
      ((ady n).inner x u v)^2 ≠ 0) :
    D.oH x u v = 1 := by
  unfold aO.oH
  rw [kIf,
    (ady n).symm x v u, ← pow_two]
  exact div_self huv
theorem emZ {n : ℕ} (x : ajl n)
    (u v : Qb (𝓡 n) x)
    (huv : (ady n).inner x u u * (ady n).inner x v v -
      ((ady n).inner x u v)^2 ≠ 0) :
    (ady n).abj.oH x u v = 1 :=
  kIg _ x u v huv
end Poincare.Geometry.Riemannian.akh
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nXG
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hunit : aJ6 D f)
    (hzero : aIC D f) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (D.gradient f) ∧
      g.og γ univ ∧ Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := by
  obtain ⟨γ, ow, hγ0, jU⟩ := g.g9a hc x (D.gradient f x)
  have hs := gnR ow
  have oC : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = D.gradient f (γ 0) := by
    have hx : γ 0 ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      rw [hγ0]
      exact mem_chart_source _ x
    have heq := congrArg (fun L => L 1) (mfderiv_comp 0
      ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hx).mdifferentiableAt (by simp))
      ((hs 0).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change deriv (fun t => extChartAt (𝓡 n) x (γ t)) 0 =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at heq
    rw [jU.deriv, hγ0, mfderiv_extChartAt_self] at heq
    change D.gradient f x = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 at heq
    rw [← hγ0] at heq
    exact heq.symm
  refine ⟨γ, hγ0, ?_, ow, hs⟩
  intro t
  apply ((hs t).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
  ext
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  exact sWc hf hunit hzero ow oC t
theorem sWi
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hunit : aJ6 D f)
    (hzero : aIC D f) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f)) ∧
      (∀ x, g.og (fun t => Φ t x) univ) ∧
      (∀ x, Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun t => Φ t x)) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ t x, f (Φ t x) = f x + t) := by
  choose γ hγ0 hγ ow hs using nXG hc hf hunit hzero
  let Φ : ℝ → M → M := fun t x => γ x t
  refine ⟨Φ, hγ0, hγ, ow, hs, ?_, ?_⟩
  · intro s t x
    have hv : Qh (𝓡 n) (𝓡 n).tangent 1
        (fun y => (⟨y, D.gradient f y⟩ : TangentBundle (𝓡 n) M)) :=
      fun y => (D.aH7 (hf y)).of_le (by simp)
    have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      hv ((hγ x).comp_add t) (hγ (γ x t)) (t₀ := 0) (by simp [hγ0])
    exact congrFun heq s
  · intro t x
    exact kNL hf hunit (hγ x) (hγ0 x) t
end PoincareMT.RiemannianMetric
end
section
set_option maxSynthPendingDepth 8
open Set Filter VectorField
open Poincare.Geometry.avP.aIX
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric.dxY
private theorem jjc {k : ℕ} {P : Type*} [Qc P]
    [Qd (Qa ℝ (Fin k)) P] [Qe (𝓡 k) ∞ P]
    (p : P) {z : Qa ℝ (Fin k)}
    (hz : z ∈ (extChartAt (𝓡 k) p).target) :
    Qj (𝓡 k) (𝓡 k) ∞ (extChartAt (𝓡 k) p).symm z :=
  (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hz).contMDiffAt
    (extChartAt_target_mem_nhds' hz)
private theorem kNQ {k : ℕ} {P : Type*} [Qc P]
    [Qd (Qa ℝ (Fin k)) P] [Qe (𝓡 k) ∞ P]
    (p : P) {z : Qa ℝ (Fin k)}
    (hz : z ∈ (extChartAt (𝓡 k) p).target) :
    (mfderiv (𝓡 k) (𝓡 k) (extChartAt (𝓡 k) p).symm z).IsInvertible := by
  simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm hz
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 (n + 1)) ∞ M] [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric (n + 1) M} {h : RiemannianMetric n N}
def nXN (g : RiemannianMetric (n + 1) M)
    (h : RiemannianMetric n N) (i : N → M) (y : N) : Prop :=
  let c := extChartAt (𝓡 n) y
  let d := extChartAt (𝓡 (n + 1)) (i y)
  let F := a6i (m := n) (n := n + 1) i y
  ∃ (gE : RiemannianMetric (n + 1) (Qa ℝ (Fin (n + 1))))
    (DE : aO gE) (hE : RiemannianMetric n (Qa ℝ (Fin n)))
    (DhE : aO hE),
    (∀ᶠ a in 𝓝 (d (i y)), ∀ b e, gE.inner a b e = g.inner (d.symm a)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm a b)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm a e)) ∧
    (∀ᶠ a in 𝓝 (c y), ∀ b e, hE.inner a b e = h.inner (c.symm a)
      (mfderiv (𝓡 n) (𝓡 n) c.symm a b) (mfderiv (𝓡 n) (𝓡 n) c.symm a e)) ∧
    (∀ᶠ a in 𝓝 (c y), ∀ b e, hE.inner a b e =
      gE.inner (F a) (fderiv ℝ F a b) (fderiv ℝ F a e)) ∧
    ∀ u v, ayE DE DhE F (c y) u v = 0
theorem nXO
    (D : aO g) (Dh : aO h)
    {i : N → M} (hi : Qh (𝓡 n) (𝓡 (n + 1)) ∞ i)
    (d7 : ∀ y u v, h.inner y u v = g.inner (i y)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) i y u) (mfderiv (𝓡 n) (𝓡 (n + 1)) i y v))
    {f : M → ℝ} (hf : Qh (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f)
    (horth : ∀ y u, g.inner (i y) (D.gradient f (i y))
      (mfderiv (𝓡 n) (𝓡 (n + 1)) i y u) = 0)
    (y : N) :
    nXN g h i y ∧ ∀ u v w z : Qb (𝓡 n) y,
      Dh.jW y u v w z = D.jW (i y)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) i y u) (mfderiv (𝓡 n) (𝓡 (n + 1)) i y v)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) i y w) (mfderiv (𝓡 n) (𝓡 (n + 1)) i y z) := by
  obtain ⟨gE, DE, hE, DhE, hgE, hhE, hFE⟩ :=
    kHU g h hi y (Eventually.of_forall d7)
  let c := extChartAt (𝓡 n) y
  let d := extChartAt (𝓡 (n + 1)) (i y)
  let p := c y
  let q := d (i y)
  let F := a6i (m := n) (n := n + 1) i y
  let G : Qa ℝ (Fin (n + 1)) → Qa ℝ (Fin (n + 1)) :=
    mpullback (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm (D.gradient f)
  have hp : c.symm p = y := c.left_inv (mem_extChartAt_source y)
  have hq : d.symm q = i y := d.left_inv (mem_extChartAt_source (i y))
  have hFp : F p = q := by
    change d (i (c.symm p)) = q
    rw [hp]
  have hc := jjc (k := n) y (mem_extChartAt_target y)
  have hd := jjc (k := n + 1) (i y) (mem_extChartAt_target (i y))
  have hF : ∀ᶠ a in 𝓝 p, Qg ℝ ∞ F a :=
    gkA hi y
  have bzN : ContinuousAt F p := hF.self_of_nhds.continuousAt
  have hci : ∀ᶠ a in 𝓝 p, (mfderiv (𝓡 n) (𝓡 n) c.symm a).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target y)] with a ha
    exact kNQ y ha
  have hdi : ∀ᶠ a in 𝓝 q,
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm a).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target (i y))] with a ha
    exact kNQ (i y) ha
  have hfc : ∀ᶠ a in 𝓝 p, i (c.symm a) ∈ d.source := by
    apply (hi.continuous.continuousAt.comp hc.continuousAt).eventually
    change d.source ∈ 𝓝 (i (c.symm p))
    rw [hp]
    exact (isOpen_extChartAt_source (I := 𝓡 (n + 1)) (i y)).mem_nhds
      (mem_extChartAt_source (i y))
  have hcomm : d.symm ∘ F =ᶠ[𝓝 p] i ∘ c.symm := by
    filter_upwards [hfc] with a ha
    exact d.left_inv ha
  have hFt : ∀ᶠ a in 𝓝 p, F a ∈ d.target := by
    filter_upwards [hfc] with a ha
    exact d.map_source ha
  have gnT : ∀ᶠ a in 𝓝 p, ∀ b e : Qa ℝ (Fin (n + 1)),
      gE.inner (F a) b e = g.inner (d.symm (F a))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm (F a) b)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm (F a) e) := by
    have ht : ∀ᶠ a in 𝓝 (F p), ∀ b e : Qa ℝ (Fin (n + 1)),
        gE.inner a b e = g.inner (d.symm a)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm a b)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm a e) := by
      rw [hFp]
      convert! hgE
    exact bzN.eventually ht
  have hdF (a : Qa ℝ (Fin n))
      (hca : a ∈ c.target) (hfa : F a ∈ d.target)
      (hFa : Qg ℝ ∞ F a)
      (jjd : d.symm ∘ F =ᶠ[𝓝 a] i ∘ c.symm)
      (b : Qa ℝ (Fin n)) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm (F a) (fderiv ℝ F a b) =
        mfderiv (𝓡 n) (𝓡 (n + 1)) i (c.symm a) (mfderiv (𝓡 n) (𝓡 n) c.symm a b) := by
    have he := jjd.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 (n + 1))
    rw [mfderiv_comp a ((jjc (i y) hfa).mdifferentiableAt (by simp))
      (hFa.differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_comp a (hi.mdifferentiable (by simp) _)
        ((jjc y hca).mdifferentiableAt (by simp))] at he
    have hea := congrArg (fun A => A b) he
    change mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm (F a)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) F a b) =
      mfderiv (𝓡 n) (𝓡 (n + 1)) i (c.symm a) (mfderiv (𝓡 n) (𝓡 n) c.symm a b) at hea
    rw [mfderiv_eq_fderiv] at hea
    exact hea
  have a6r (a : Qa ℝ (Fin (n + 1))) (ha : a ∈ d.target) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm a (G a) = D.gradient f (d.symm a) := by
    exact (kNQ (i y) ha).self_apply_inverse _
  have hGd : Qs ℝ G q :=
    (g98 hf (i y) (mem_extChartAt_target (i y))).differentiableAt
      (by simp)
  have hνd : Qs ℝ (G ∘ F) p :=
    (hFp.symm ▸ hGd).comp p (hF.self_of_nhds.differentiableAt (by simp))
  have hunit : gE.inner (F p) (G (F p)) (G (F p)) = 1 := by
    rw [hFp, hgE.self_of_nhds, a6r q (mem_extChartAt_target (i y))]
    exact hu _
  have hnormal : ∀ᶠ a in 𝓝 p, ∀ b, gE.inner (F a) ((G ∘ F) a) (fderiv ℝ F a b) = 0 := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target y), hFt, hF,
      hcomm.eventually_nhds, gnT] with a hca hfa hFa jjd hga b
    rw [Function.comp_apply, hga, a6r (F a) hfa, hdF a hca hfa hFa jjd]
    have he : d.symm (F a) = i (c.symm a) := jjd.self_of_nhds
    rw [he]
    exact horth _ _
  have aum : ∀ a, awK DE F (G ∘ F) p a = 0 := by
    intro a
    have he := DE.bZP D hd hdi hgE
      ((D.bp1 hf _).mdifferentiableAt (by simp)) (fderiv ℝ F p a)
    rw [fEU hf hz, map_zero] at he
    change DE.connection G q (fderiv ℝ F p a) = 0 at he
    rw [DE.buP hGd] at he
    rw [awK, fderiv_comp p (hFp.symm ▸ hGd)
      (hF.self_of_nhds.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      Function.comp_apply, hFp]
    exact he
  refine ⟨⟨gE, DE, hE, DhE, hgE, hhE, hFE,
    fun a b => nXL DE DhE
      hF.self_of_nhds hνd hFE hunit hnormal aum a b⟩, ?_⟩
  intro u v w z
  have kq (a b e k : Qa ℝ (Fin n)) :
      DhE.jW p a b e k = DE.jW (F p)
        (fderiv ℝ F p a) (fderiv ℝ F p b) (fderiv ℝ F p e) (fderiv ℝ F p k) :=
    sWq DE DhE hF hνd hFE hunit hnormal aum a b e k
  have hs (a b e k : Qa ℝ (Fin n)) :=
    DhE.cqU Dh hc hci hhE a b e k
  have ha (a b e k : Qa ℝ (Fin (n + 1))) :=
    DE.cqU D hd hdi hgE a b e k
  have kNR := hci.self_of_nhds
  let C : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) c.symm p
  have hC : C.IsInvertible := by convert! kNR
  have aHi (a : Qa ℝ (Fin n)) : C (C.inverse a) = a :=
    hC.self_apply_inverse a
  have hsource := hs (C.inverse u) (C.inverse v) (C.inverse w) (C.inverse z)
  have hrest := kq (C.inverse u) (C.inverse v) (C.inverse w) (C.inverse z)
  rw [hsource, hFp, ha] at hrest
  have hcomp (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm q (fderiv ℝ F p (C.inverse a)) =
        mfderiv (𝓡 n) (𝓡 (n + 1)) i y a := by
    rw [← hFp, hdF p (mem_extChartAt_target y) (hFp.symm ▸ mem_extChartAt_target (i y))
      hF.self_of_nhds hcomm]
    change mfderiv (𝓡 n) (𝓡 (n + 1)) i (c.symm p) (C (C.inverse a)) = _
    erw [aHi, hp]
  change Dh.jW (c.symm p) (C (C.inverse u)) (C (C.inverse v))
    (C (C.inverse w)) (C (C.inverse z)) = D.jW (d.symm q)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm q (fderiv ℝ F p (C.inverse u)))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm q (fderiv ℝ F p (C.inverse v)))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm q (fderiv ℝ F p (C.inverse w)))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.symm q (fderiv ℝ F p (C.inverse z))) at hrest
  simp only [hcomp, aHi] at hrest
  erw [hp, hq] at hrest
  exact hrest
end PoincareMT.RiemannianMetric.dxY
end
section
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology Matrix
namespace PoincareMT.aO
variable {S : Type*} [Qc S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem s6M
    (D : aO g) (x : S)
    {e₁ e₂ : Qb (𝓡 2) x}
    (u v : Qb (𝓡 2) x) :
    D.aF x *
        (g.inner x u e₁ * g.inner x v e₂ -
          g.inner x u e₂ * g.inner x v e₁) =
      -2 * D.jW x u v e₂ e₁ := by
  have h := D.cYp x u v e₂ e₁
  nlinarith [h]
theorem kQk
    (g : RiemannianMetric 2 S) (x : S)
    {e₁ e₂ : Qb (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0)
    (u v : Qb (𝓡 2) x) :
    g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 =
      (g.inner x u e₁ * g.inner x v e₂ -
        g.inner x u e₂ * g.inner x v e₁) ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  let : Fact (Module.finrank ℝ (Qb (𝓡 2) x) = 2) :=
    ⟨hdim⟩
  have hne₁ : e₁ ≠ 0 := by
    intro hzero
    simp [hzero] at he₁
  have hne₂ : e₂ ≠ 0 := by
    intro hzero
    simp [hzero] at he₂
  have cyR : g.inner x e₂ e₁ = 0 := by rw [g.symm]; exact horth
  have hdecomp (z : Qb (𝓡 2) x) :
      z = g.inner x e₁ z • e₁ + g.inner x e₂ z • e₂ := by
    let r := z - g.inner x e₁ z • e₁
    have hr : g.inner x e₁ r = 0 := by
      simp only [r, map_sub, map_smul, smul_eq_mul, he₁, mul_one, sub_self]
    have hs : r ∈ ℝ ∙ e₂ :=
      Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hne₁ hne₂ hr horth
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hs
    have hcc := congrArg (fun w => g.inner x e₂ w) hc
    have hcz : c = g.inner x e₂ z := by
      simp only [r, map_sub, map_smul, smul_eq_mul, cyR, he₂, mul_one] at hcc
      linarith
    have hc' := hc.symm
    rw [sub_eq_iff_eq_add] at hc'
    exact hc'.trans ((add_comm _ _).trans (by rw [hcz]))
  have hinner (a b : Qb (𝓡 2) x) :
      g.inner x a b = g.inner x e₁ a * g.inner x e₁ b +
        g.inner x e₂ a * g.inner x e₂ b := by
    change inner ℝ a b = inner ℝ e₁ a * inner ℝ e₁ b +
      inner ℝ e₂ a * inner ℝ e₂ b
    have ha := congrArg (fun z => g.inner x z b) (hdecomp a)
    change inner ℝ a b = inner ℝ
      (g.inner x e₁ a • e₁ + g.inner x e₂ a • e₂) b at ha
    simp only [inner_add_left, real_inner_smul_left] at ha
    convert ha using 1
    rfl
  rw [hinner u u, hinner v v, hinner u v]
  have hu₁ : g.inner x u e₁ = g.inner x e₁ u := by rw [g.symm]
  have hu₂ : g.inner x u e₂ = g.inner x e₂ u := by rw [g.symm]
  have hv₁ : g.inner x v e₁ = g.inner x e₁ v := by rw [g.symm]
  have hv₂ : g.inner x v e₂ = g.inner x e₂ v := by rw [g.symm]
  rw [hu₁, hu₂, hv₁, hv₂]
  ring_nf
theorem s6N
    (D : aO g) {U : Set S} (hU : IsOpen U) {x : S} (hx : x ∈ U)
    {e₁ e₂ X Y : (x : S) → Qb (𝓡 2) x}
    (he₁ : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (a6p : ∀ y ∈ U, g.inner y (e₁ y) (e₁ y) = 1)
    (a8I : ∀ y ∈ U, g.inner y (e₂ y) (e₂ y) = 1)
    (horth : ∀ y ∈ U, g.inner y (e₁ y) (e₂ y) = 0)
    (hX : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% X) x)
    (hY : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Y) x) :
    D.aF x *
        (g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
          g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x)) =
      -2 * (mvfderiv (𝓡 2) (D.bdu e₁ e₂ Y) x (X x) -
        mvfderiv (𝓡 2) (D.bdu e₁ e₂ X) x (Y x) -
        D.bdu e₁ e₂ (mlieBracket (𝓡 2) X Y) x) := by
  have kq := D.nUG hU hx
    he₁ he₂ a6p a8I horth hX hY
  have hscalar := D.s6M x
    (e₁ := e₁ x) (e₂ := e₂ x) (X x) (Y x)
  rw [kq] at hscalar
  exact hscalar
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qn M] [Qu M] [T3Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kQm (D : aO g) :
    Integrable D.aF g.e6 :=
  g.hn6 D.ayr
    (HasCompactSupport.of_compactSpace _)
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {S : Type*} [Qc S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem hn5 (D : aO g) (x : S) :
    D.iQ x = |D.aF x| := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  change Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
    (D.jW x (b i) (b j) (b k) (b l)) ^ 2) = _
  simp_rw [D.cYp x, hb]
  rw [hd]
  norm_num [Fin.sum_univ_two]
  convert Real.sqrt_sq_eq_abs (D.aF x) using 2
  ring
theorem s6G (D : aO g) :
    Qq D.iQ := by
  change Continuous (fun x => D.iQ x)
  simp_rw [D.hn5]
  exact D.ayr.abs
theorem n2r (D : aO g)
    {K : Set S} (hK : Qm K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, D.iQ x ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image D.s6G.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
theorem s6H [CompactSpace S] (D : aO g) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, D.iQ x ≤ C := by
  obtain ⟨C, hC, hbound⟩ := D.n2r isCompact_univ
  exact ⟨C, hC, fun x => hbound x (mem_univ x)⟩
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {N N' N'' : d9 g}
namespace btt
@[refl] theorem refl (N : d9 g) : N.btt N := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
  intro z _
  simp only [one_mul, Prod.eta]
theorem aaX (h : N.btt N') : N.epsilon = N'.epsilon := h.1
theorem bfG (h : N.btt N') : N.center = N'.center := h.2.2.1
theorem aCZ (h : N.btt N') : N.carrier = N'.carrier := h.2.2.2.1
theorem amF (h : N.btt N') :
    N.lK = N'.lK := h.2.2.2.2.1
theorem isSeparating_iff (h : N.btt N') :
    N.IsSeparating ↔ N'.IsSeparating := by
  simp only [IsSeparating, h.bfG, h.amF]
theorem ac6H (h : N.btt N') :
    N.bAz ↔ N'.bAz := by
  simp only [bAz, h.bfG, h.amF]
end btt
end PoincareMT.d9
end
