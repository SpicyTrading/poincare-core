/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Data.Set.Piecewise
import Mathlib.Analysis.Normed.Group.Bounded
import PoincareCore.Part267
import PoincareCore.Part268
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => IsCompact
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => IsContinuousRiemannianBundle
local notation:max "Qp" => ContDiff
local notation:max "Qq" => IntervalIntegrable
local notation:max "Qr" => ConnectedSpace
local notation:max "Qs" => MeasurableSpace
local notation:max "Qt" => MDifferentiableAt
local notation:max "Qu" => TangentBundle
local notation:max "Qv" => LocallyCompactSpace
local notation:max "Qw" => DifferentiableAt
local notation:max "Qx" => BorelSpace
local notation:max "Qy" => ContMDiffAt
local notation:max "Qz" => UniqueDiffOn
local notation:max "Ja" => Continuous
local notation:max "Jb" => EMetricSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem juh (P : oY.ac5 F circumference)
    (t : ℝ) (q : P.charts.Point) (V : Qb (𝓡 (n + 1)) q) :
    (F.metric t).inner q.1 (P.charts.split q V).1 (P.charts.split q V).1 =
      (P.flow.metric t).inner q V V -
        ((P.flow.metric t).inner q V (P.charts.aWi q)) ^ 2 := by
  let := P.charts.chartedSpace
  have hframe := (oY.ck1 P).d47.gq3 q.2
  have hnonzero : P.circle.frame q.2 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hframe
    norm_num at hframe
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one
    (by simpa +instances only [TangentSpace] using!
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) :
      Module.finrank ℝ (Qb (𝓡 1) q.2) = 1)
    hnonzero (P.charts.split q V).2
  have aJ1 : P.circle.abN.inner q.2
      (P.charts.split q V).2 (P.charts.split q V).2 = r ^ 2 := by
    rw [← hr]
    simp only [map_smul, smul_apply, smul_eq_mul, hframe]
    ring
  have hpair : (P.flow.metric t).inner q V (P.charts.aWi q) = r := by
    rw [P.ahN]
    simp only [oY.bqh.aWi,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add]
    rw [← hr]
    simp only [map_smul, smul_apply, smul_eq_mul, hframe, mul_one]
  rw [hpair, P.ahN, aJ1]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ube (C : oY.a37 circumference)
    (lift : ℝ → ℝ) (hlift : Qp ℝ 2 lift) (x : ℝ) :
    C.abN.inner (C.quotient (lift x))
      (jV (C.quotient ∘ lift) x) (C.frame (C.quotient (lift x))) =
        deriv lift x := by
  let := C.chartedSpace
  have hd := (hlift.differentiable (by norm_num) x).mdifferentiableAt
  have hchain := mfderiv_comp_apply (f := lift) (g := C.quotient) x
    (C.cr3.mdifferentiableAt (by simp)) hd (1 : ℝ)
  change jV (C.quotient ∘ lift) x = _ at hchain
  have abx : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) lift x (1 : ℝ) = deriv lift x := by
    simpa +instances only [mfderiv_eq_fderiv] using!
      (fderiv_apply_one_eq_deriv (f := lift) (x := x))
  erw [abx] at hchain
  rw [hchain]
  change C.abN.inner (lift x : C.Point)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) C.quotient (lift x) (deriv lift x))
    (C.frame (lift x : C.Point)) = deriv lift x
  rw [C.fcD]
  simpa +instances only [mul_one] using!
    C.epV (lift x) (deriv lift x) 1
theorem ubf (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Icc a b) (L : cPI P (fun x => c x t))
    (x : ℝ) :
    aoD P c t x * oc P.flow c t x = deriv L.lift x := by
  let := P.charts.chartedSpace
  have hsnd : Qn (𝓡 (n + 1)) (𝓡 1) ∞
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    contMDiff_snd.comp P.charts.aI7
  have aak := (hc.wA_regular t ht x).mdifferentiableAt (by norm_num)
  have hchain := mfderiv_comp_apply (f := fun y => c y t)
    (g := (Prod.snd : P.charts.Point → P.circle.Point)) x
    (hsnd.mdifferentiableAt (by simp)) aak (1 : ℝ)
  change jV (fun y => (c y t).2) x = _ at hchain
  rw [← P.charts.cG2] at hchain
  have b8K : (fun y => (c y t).2) = P.circle.quotient ∘ L.lift :=
    funext (fun y => (L.fcu y).symm)
  have hpair := ube P.circle L.lift L.regular x
  rw [← b8K] at hpair
  change P.circle.abN.inner ((P.circle.quotient ∘ L.lift) x)
    (jV (fun y => (c y t).2) x)
      (P.circle.frame ((P.circle.quotient ∘ L.lift) x)) = _ at hpair
  rw [← b8K, hchain] at hpair
  unfold aoD afv
  rw [P.ahN]
  simp only [map_smul, oY.bqh.aWi,
    ContinuousLinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd,
    map_zero, zero_add, smul_apply, smul_eq_mul]
  erw [hpair]
  have hv := (oY.aDl P.flow c hc ht x).ne'
  field_simp
theorem ubg
    (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Icc a b) (L : cPI P (fun x => c x t))
    (hdegree : L.degree = 1) (start : ℝ) :
    (∫ x in start..start + c9,
      aoD P c t x * oc P.flow c t x) = circumference := by
  have heq := funext (ubf P c hc ht L)
  rw [heq]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => L.regular.differentiable (by norm_num) x)
    ((L.regular.continuous_deriv (by norm_num)).intervalIntegrable _ _)]
  have hp := L.bz4 start
  rw [hdegree, Nat.cast_one, one_mul] at hp
  linarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.M30
theorem yMi
    {n : ℕ} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (p : ∀ k, M k)
    (D : ∀ k, aO (g k))
    {R rho : ℕ → ℝ} {N : ℕ → ℕ}
    (hsize : ∀ j, 0 < rho j ∧ 2 * rho j < R j ∧ R j < 1)
    (cover : ∀ k j, j ≤ k → axo (fun _ => g k) (p k)
      (-1) 1 ((j : ℝ) + 1) (R j) (rho j) (1 / 4) (9 / 4) (N j))
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (kq : ∀ j m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ x ∈ (g k).ball (p k) ((j : ℝ) + 1 + R j),
        (D k).aah m x ≤ B) :
    ∃ G : bep g p 1,
      G.f9.aio G.adP ∧
        ∀ A : ℝ, 0 < A → ∃ l : ℕ, ∀ᶠ k in atTop,
          (g (G.subsequence k)).ball (p (G.subsequence k)) A ⊆
            G.embedding k '' G.exhaustion l := by
  classical
  let : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  have jD (j : ℕ) : 0 < rho j := (hsize j).1
  have kF (j : ℕ) : rho j / 2 ≤ R j := by
    linarith [(hsize j).1, (hsize j).2.1]
  have aiw (j : ℕ) : (0 : ℝ) < (fun _ : ℕ => (1 / 4 : ℝ)) j := by
    norm_num
  let e := nF.c0T cover
  choose L c hc he jG using
    nF.u75 cover hdist jD aiw
  have hconn (k : ℕ) (x : M k) (r : ℝ) : IsPreconnected (ball x r) := by
    rw [nF.jBa (g := fun k _ => g k) hdist]
    exact (g k).isPreconnected_ball x r
  have aao (k i : ℕ) (x : ball (0 : Qa ℝ (Fin n)) 1) :
      dist (p k) (e k i x) ≤ ((Nat.unpair i).1 : ℝ) + 2 := by
    let j := min (Nat.unpair i).1 k
    let l : Fin (N j + 1) :=
      ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hx := yMj
      (cover k j (min_le_right _ _)) (jD j) (kF j) l x
    have hpoint : e k i x ∈ (g k).ball (p k) ((j : ℝ) + 1 + rho j / 2) := hx
    rw [← nF.jBa (g := fun k _ => g k) hdist] at hpoint
    have hj : (j : ℝ) ≤ ((Nat.unpair i).1 : ℝ) :=
      Nat.cast_le.mpr (min_le_left _ _)
    have cQ := hsize j
    have hp : dist (p k) (e k i x) < (j : ℝ) + 1 + rho j / 2 := by
      simpa only [Metric.mem_ball, dist_comm] using hpoint
    linarith
  have hb (i j : ℕ) (x : ball (0 : Qa ℝ (Fin n)) 1)
      (y : ball (0 : Qa ℝ (Fin n)) 1) :
      ∃ B : ℝ, ∀ k, dist (e k i x) (e k j y) ≤ B := by
    refine ⟨(((Nat.unpair i).1 : ℝ) + 2) + (((Nat.unpair j).1 : ℝ) + 2), ?_⟩
    intro k
    apply (dist_triangle _ (p k) _).trans
    exact add_le_add (by simpa only [dist_comm] using aao k i x) (aao k j y)
  have hcover : ∀ A : ℝ, 0 < A → ∃ s : Finset ℕ,
      ∃ K : ℕ → Set (ball (0 : Qa ℝ (Fin n)) 1),
        (∀ i ∈ s, Qh (K i)) ∧ ∀ᶠ k in atTop,
          ball (e k 0 ⟨0, by simp⟩) A ⊆ ⋃ i ∈ s, e k i '' K i := by
    intro A hA
    have aV7 : ∀ B : ℝ, B < A + 1 → ∃ j : ℕ, B < (j : ℝ) + 1 := by
      intro B _hB
      obtain ⟨j, hj⟩ := exists_nat_gt B
      exact ⟨j, by linarith⟩
    simpa only [e, nF.llA] using
      nF.u76 cover hdist jD aV7 A hA (by linarith)
  have z8 : ∀ j m, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ hjk : j ≤ k,
      (cover k j hjk).idI m B := by
    intro j m
    obtain ⟨B, _hB, htail⟩ := nF.u70
      (g := fun k _ => g k) (T' := -1) (T := 1)
      D (show (0 : ℝ) < (j : ℝ) + 1 by positivity) (jD j)
      (show rho j < R j by linarith [(hsize j).1, (hsize j).2.1]) (kq j) m
    exact ⟨B, htail.mono fun k hk hjk => hk (cover k j hjk)⟩
  have aBS : ∀ i K, Qh K →
      K ⊆ ball (0 : Qa ℝ (Fin n)) 1 →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ (g k).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (e k i)) x v v := by
    intro i K _hK hKU
    obtain ⟨a, ha, htail⟩ :=
      nF.u7E cover jD kF aiw i
    exact ⟨a, ha, htail.mono fun k hk x hx v => hk 0 (by norm_num) x (hKU hx) v⟩
  have abE := yLM
    (fun _ : ℕ => ball (0 : Qa ℝ (Fin n)) 1) (fun _ => isOpen_ball)
    e L (fun k i => he i k) c hc (fun k i => jG i k)
    (nF.u74 cover jD kF) hconn
    (nF.u73 cover jD kF) hb
    (i₀ := 0) ⟨0, by simp⟩ hcover g hdist
    (nF.u7F cover jD kF z8) aBS
  have hbase : (fun k => e k 0 ⟨0, by simp⟩) = p :=
    funext                             (nF.llA cover)
  rw [hbase] at abE
  simpa only [e, nF.llA] using abE
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.M30
set_option maxHeartbeats 800000 in
theorem yRK
    (F : uO.{u}) {epsilon C t : ℝ}
    (htF : t ∈ F.interval) (p9Y : (F.slice t).carrier)
    (hdense : c0I F epsilon C t p9Y)
    {Q T : ℝ} (hQ : 0 < Q) (hT : 0 < T)
    {Y : Type v} [Qc Y]
    [Qd (Qa ℝ (Fin 3)) Y] [Qf (𝓡 3) ∞ Y]
    (P : bY 3 Y (Icc (-T) 0))
    {ι : Type w} [Finite ι]
    (U cvD : ι → Set (Qa ℝ (Fin 3)))
    (hU : ∀ i, IsOpen (U i)) (aHh : ∀ i, Qh (cvD i))
    (hKU : ∀ i, cvD i ⊆ U i)
    (ψ : ι → Qa ℝ (Fin 3) → Y)
    (hψ : ∀ i, Qe (𝓡 3) (𝓡 3) ∞ (ψ i) (U i))
    (K : Set Y) (hK : IsCompact K) (d : ℕ) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ s : ℝ, s ∈ Icc (-T) 0 ∧ -delta < s ∧ t + s / Q ∈ F.interval ∧
      cIf F epsilon C
        (4 * F.scalar ⟨t, p9Y⟩) (t + s / Q) ∧
      (∀ i m, m ≤ d → ∀ z ∈ cvD i,
        ‖iteratedFDeriv ℝ m ((P.metric s).c7 (ψ i)) z -
          iteratedFDeriv ℝ m ((P.metric 0).c7 (ψ i)) z‖ < delta) ∧
      ∀ y ∈ K, |(P.connection s).aF y -
        (P.connection 0).aF y| < delta := by
  let J : Set ℝ := Icc (-T) 0
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith, le_rfl⟩
  have hJ : Qz ℝ J := uniqueDiffOn_Icc (by linarith)
  have nQ (i : ι) (m : ℕ) : ∀ᶠ s in 𝓝[J] (0 : ℝ), ∀ z ∈ cvD i,
      ‖iteratedFDeriv ℝ m ((P.metric s).c7 (ψ i)) z -
        iteratedFDeriv ℝ m ((P.metric 0).c7 (ψ i)) z‖ < delta := by
    have hcoeff := P.smooth.c0S
      (hU i) (hψ i)
    have afe := nF.gxG hJ (hU i) hcoeff m
    obtain ⟨V, hV, lZ⟩ := (aHh i).mem_uniformity_of_prod
      (f := fun s z => iteratedFDeriv ℝ m
        ((P.metric s).c7 (ψ i)) z)
      (s := J) (afe.mono (Set.prod_mono_right (hKU i))) hzero
      (Metric.dist_mem_uniformity hdelta)
    filter_upwards [hV] with s hs
    intro z hz
    simpa only [Set.mem_ofPred_eq, dist_eq_norm] using! lZ s hs z hz
  have hscalar : ∀ᶠ s in 𝓝[J] (0 : ℝ), ∀ y ∈ K,
      |(P.connection s).aF y -
        (P.connection 0).aF y| < delta := by
    have afe := P.bAa.continuousOn
    obtain ⟨V, hV, lZ⟩ := hK.mem_uniformity_of_prod
      (f := fun s y => (P.connection s).aF y)
      (s := J) (afe.mono (Set.prod_mono_right (subset_univ K))) hzero
      (Metric.dist_mem_uniformity hdelta)
    filter_upwards [hV] with s hs
    intro y hy
    simpa only [Set.mem_ofPred_eq, Real.dist_eq] using! lZ s hs y hy
  have hfinite : ∀ᶠ s in 𝓝[J] (0 : ℝ), ∀ i, ∀ m : Fin (d + 1), ∀ z ∈ cvD i,
      ‖iteratedFDeriv ℝ (m : ℕ) ((P.metric s).c7 (ψ i)) z -
        iteratedFDeriv ℝ (m : ℕ) ((P.metric 0).c7 (ψ i)) z‖ < delta :=
    Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun m : Fin (d + 1) => nQ i m
  obtain ⟨radius, aao, iJ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hfinite.and hscalar)
  let b := min T (min delta radius)
  have hb : 0 < b := lt_min hT (lt_min hdelta aao)
  have hbT : b ≤ T := min_le_left _ _
  have yRE : b ≤ delta := (min_le_right _ _).trans (min_le_left _ _)
  have afpb : b ≤ radius := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u, huF, j1e, j4, adX⟩ :=
    hdense t htF le_rfl (t - b / Q) (sub_lt_self _ (div_pos hb hQ))
  let s := Q * (u - t)
  have j1d : -b < s := by
    have hdiv : -b / Q < u - t := by
      rw [neg_div]
      linarith
    have hmul := (div_lt_iff₀ hQ).mp hdiv
    simpa only [s, mul_comm] using hmul
  have c11 : s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hQ.le (sub_nonpos.mpr j4)
  have hsJ : s ∈ J := ⟨by linarith, c11⟩
  have lB : t + s / Q = u := by
    dsimp only [s]
    field_simp [hQ.ne']
    ring
  have dzG : s ∈ Metric.ball (0 : ℝ) radius := by
    change dist s 0 < radius
    rw [Real.dist_eq, sub_zero, abs_of_nonpos c11]
    linarith
  obtain ⟨qO, yRL⟩ := iJ ⟨dzG, hsJ⟩
  refine ⟨s, hsJ, by linarith, ?_, ?_, ?_, yRL⟩
  · rwa [lB]
  · rwa [lB]
  · intro i m hm z hz
    exact qO i ⟨m, by omega⟩ z hz
end PoincareMT.M30
end
section
open Filter
universe u
namespace PoincareMT
namespace gxe
abbrev yLe : Prop :=
  iyl.{u}
end gxe
namespace gxe
theorem wWB
    (P : lku.{u}) :
    yLe.{u} := by
  rcases P.u3Y with ⟨oB, aQs, cQ, estimate⟩
  refine ⟨oB, aQs, cQ, ?_⟩
  intro epsilon hepsilon hle C hC S H A hA
  obtain ⟨D0, D, _hD0, hD, bound⟩ := estimate epsilon hepsilon hle C hC A hA.le
  refine ⟨D, hD, ?_⟩
  filter_upwards [S.bts.eventually_ge_atTop D0] with k hk
  have ajQ : dnj (S.flow k) := by
    rcases H.branch k with aLl | aKe
    · exact aLl.2.weak
    · exact aKe.2
  have htime : (S.base k).1 ∈ (S.flow k).interval :=
    ((S.flow k).aXf _).mp ⟨(S.base k).2⟩
  have jg : 0 ≤ S.scale k := (S.aez k).le
  have aao : A / Real.sqrt (S.scale k) = A * S.scale k ^ (-1 / 2 : ℝ) := by
    rw [neg_div, Real.rpow_neg jg, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv]
  intro x hx
  apply bound (S.flow k) ajQ (S.base k).1 htime
    (S.base k).2 hk (H.canonical k) x
  change x ∈ ((S.flow k).metric (S.base k).1).ball (S.base k).2
    (A * S.scale k ^ (-1 / 2 : ℝ))
  rw [← aao]
  exact hx
end gxe
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qs M] [Qx M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qr M]
structure a9e (K : oz 3 M)
    (S : RiemannianMetric.aHG (K.flow.metric 0)) (epsilon D R : ℝ) where
  b9 : amh K 0 epsilon
  inside : Set M
  outside : Set M
  cl3 : IsOpen inside
  pbx : IsOpen outside
  fg4 : IsConnected inside
  gya : IsConnected outside
  disjoint : Disjoint inside outside
  lDa : inside ∪ outside = b9.adU.lKᶜ
  dDi : frontier inside = b9.adU.lK
  pby : frontier outside = b9.adU.lK
  sides : (b9.adU.region (-epsilon⁻¹) 0 ⊆ inside ∧
      b9.adU.region 0 epsilon⁻¹ ⊆ outside) ∨
    (b9.adU.region (-epsilon⁻¹) 0 ⊆ outside ∧
      b9.adU.region 0 epsilon⁻¹ ⊆ inside)
  gCN : Qh (closure inside)
  lCZ : ((K.flow.metric 0).edist S.center b9.center).toReal =
    R * a5L K S.center ^ (-1 / 2 : ℝ)
  jKf : (8 * Real.pi + 4 * epsilon⁻¹ + 4) * b9.adU.scale <
    R * a5L K S.center ^ (-1 / 2 : ℝ)
  pbz : (K.flow.metric 0).ball S.center
    (D * a5L K S.center ^ (-1 / 2 : ℝ)) ⊆ inside \ b9.adU.carrier
  c1g_ball : inside ∪ b9.adU.carrier ⊆
    (K.flow.metric 0).ball S.center ((2 * R) * a5L K S.center ^ (-1 / 2 : ℝ))
  im6 : ∀ x : M, x ∉ interior (inside \ b9.adU.carrier) →
    ∃ N : amh K 0 epsilon, N.center = x
theorem v7z
    (P : a6Q.{u}) {epsilon D : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ buV) (hD : 1 < D) :
    ∃ R : ℝ, 4 * D ≤ R ∧
      ∀ {M : Type u} [Qc M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qs M] [Qx M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qr M]
        [NoncompactSpace M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {D₁ : ℝ}, jKp K S epsilon D D₁ →
        Nonempty (a9e K S epsilon D R) := by
  obtain ⟨R, hDR, ach⟩ := v8r P hD
    (show 0 ≤ 8 * Real.pi + 4 * epsilon⁻¹ + 4 by positivity)
  refine ⟨R, hDR, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ K S D₁ H
  obtain ⟨N, hcenter, jg⟩ := ach K S H
  have gCS := N.adU.iO
  obtain ⟨A, B, hA, hB, hAc, hBc, hd, hu, hfA, hfB, hc, hp, hi, ho, ao6⟩ :=
    v8E S (K.complete 0 le_rfl) N.adU
      (N.aZU.trans_le cQ)
  have hpos : 0 < a5L K S.center ^ (-1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos H.jJ9 _
  have aja : 0 < R := by linarith
  have v8F := mul_pos aja hpos
  have dTe : 4 * D * a5L K S.center ^ (-1 / 2 : ℝ) ≤
      R * a5L K S.center ^ (-1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hDR hpos.le
  have bdS : ((K.flow.metric 0).edist S.center N.adU.center).toReal =
      R * a5L K S.center ^ (-1 / 2 : ℝ) := N.bhz ▸ hcenter
  have hdiam : (2 * Real.pi + 2 * epsilon⁻¹) * N.adU.scale <
      R * a5L K S.center ^ (-1 / 2 : ℝ) / 2 := by
    nlinarith [N.adU.iO, Real.pi_pos,
      mul_pos Real.pi_pos N.adU.iO]
  have hdist (x : M) (hx : x ∈ N.adU.carrier) :
      ((K.flow.metric 0).edist N.adU.center x).toReal <
        R * a5L K S.center ^ (-1 / 2 : ℝ) / 2 := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (N.adU.eSf hx)
    rw [N.aZU, ENNReal.toReal_ofReal (by positivity)] at hb
    exact hb.trans_lt hdiam
  have kO : Disjoint ((K.flow.metric 0).ball S.center
      (D * a5L K S.center ^ (-1 / 2 : ℝ))) N.adU.carrier := by
    apply Set.disjoint_left.mpr
    intro x hx hn
    have hx' := (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top S.center x)).mp hx
    have ano := abs_le.mp
      ((K.flow.metric 0).cYB S.center N.adU.center x)
    rw [bdS] at ano
    have azo := hdist x hn
    nlinarith
  have hinner : (K.flow.metric 0).ball S.center
      (D * a5L K S.center ^ (-1 / 2 : ℝ)) ⊆ A := by
    intro x hx
    refine hi _ (mul_pos (by linarith : 0 < D) hpos) ?_ ?_
    · rw [bdS]
      have hpi : (2 * Real.pi) * N.adU.scale ≤
          (2 * Real.pi + 2 * epsilon⁻¹) * N.adU.scale := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          gCS.le
      nlinarith
    · exact (ENNReal.lt_ofReal_iff_toReal_lt
        ((K.flow.metric 0).edist_ne_top S.center x)).mp hx
  have v8G : (K.flow.metric 0).ball S.center
      (D * a5L K S.center ^ (-1 / 2 : ℝ)) ⊆ interior (A \ N.adU.carrier) := by
    have hopen : IsOpen ((K.flow.metric 0).ball S.center
        (D * a5L K S.center ^ (-1 / 2 : ℝ))) := by
      let := (K.flow.metric 0).toMetricSpace
      rw [← (K.flow.metric 0).toMetricSpace_ball]
      exact Metric.isOpen_ball
    exact hopen.subset_interior_iff.mpr
      (fun _ hx => ⟨hinner hx, Set.disjoint_left.mp kO hx⟩)
  refine ⟨{
    b9 := N
    inside := A
    outside := B
    cl3 := hA
    pbx := hB
    fg4 := hAc
    gya := hBc
    disjoint := hd
    lDa := hu
    dDi := hfA
    pby := hfB
    sides := by simpa only [N.aZU] using ao6
    gCN := hc
    lCZ := hcenter
    jKf := jg
    pbz := fun _ hx => ⟨hinner hx, Set.disjoint_left.mp kO hx⟩
    c1g_ball := ?_
    im6 := fun x hx => H.lC8 x (fun hb => hx (v8G hb)) }⟩
  · intro x hx
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top S.center x)).mpr
    rcases hx with hx | hx
    · have hb := ho (subset_closure hx)
      change ((K.flow.metric 0).edist S.center x).toReal ≤ _ at hb
      rw [bdS] at hb
      have hpi : (2 * Real.pi) * N.adU.scale ≤
          (2 * Real.pi + 2 * epsilon⁻¹) * N.adU.scale := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          gCS.le
      nlinarith
    · have hb := (K.flow.metric 0).toReal_edist_triangle S.center N.adU.center x
      rw [bdS] at hb
      have := hdist x hx
      nlinarith
namespace a9e
variable {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
theorem v8H : (K.flow.metric 0).ball S.center
    (D * a5L K S.center ^ (-1 / 2 : ℝ)) ⊆
      interior (G.inside \ G.b9.adU.carrier) := by
  have hopen : IsOpen ((K.flow.metric 0).ball S.center
      (D * a5L K S.center ^ (-1 / 2 : ℝ))) := by
    let := (K.flow.metric 0).toMetricSpace
    rw [← (K.flow.metric 0).toMetricSpace_ball]
    exact Metric.isOpen_ball
  exact hopen.subset_interior_iff.mpr G.pbz
theorem v7A (hD : 0 < D) (hscalar : 0 < a5L K S.center) :
    S.center ∈ interior (G.inside \ G.b9.adU.carrier) := by
  apply G.v8H
  change (K.flow.metric 0).edist S.center S.center < _
  simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
  exact ENNReal.ofReal_pos.mpr (mul_pos hD (Real.rpow_pos_of_pos hscalar _))
theorem pa6 :
    Qh (closure (G.inside ∪ G.b9.adU.carrier)) :=
  ((K.flow.metric 0).aLd (K.complete 0 le_rfl)
    S.center ((2 * R) * a5L K S.center ^ (-1 / 2 : ℝ))).of_isClosed_subset
      isClosed_closure (closure_mono G.c1g_ball)
end a9e
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem bz6
    (g : RiemannianMetric n M) {k : ℕ}
    (T : r6 n M k) (hT : vX T)
    (p : M) {K : ℝ}
    (hbound : ∀ v : Fin k → Qb (𝓡 n) p,
      (∀ i, g.cV p (v i) ≤ 1) → |T p v| ≤ K)
    (v : Fin k → Qb (𝓡 n) p) :
    |T p v| ≤ K * ∏ i, g.cV p (v i) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hT.1 p
  have hn (w : Qb (𝓡 n) p) : ‖w‖ = g.cV p w := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have h := A.yTY (K := K) (fun w hw => by
    simpa only [← hA, Real.norm_eq_abs] using
      hbound w (fun i => by simpa only [← hn] using hw i)) v
  simpa only [← hA, Real.norm_eq_abs, hn] using h
set_option maxHeartbeats 800000 in
theorem qaD
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    d5M F c t x +
      2 * ((F.connection t).e4 (c x t) (afv F c t x)
        (adK F c t x)) ^ 2 ≤
      am2 F c t (abB F c t) x -
        2 * (F.metric t).inner (c x t) (bxT F c t x)
          (bxT F c t x) +
        2 * (abB F c t x) ^ 2 +
        aPK K0 K1 K2 * (abB F c t x + ah2 F c t x) := by
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let H := adK F c t x
  let S := afv F c t x
  let q := abB F c t x
  let k := ah2 F c t x
  have ht' := Set.Ioo_subset_Icc_self ht
  have hS : g.cV p S = 1 := bxQ F c hc ht' x
  have hH : g.cV p H = k := rfl
  have hk : 0 ≤ k := bIe F c t x
  have hq : 0 ≤ q := bOJ F c t x
  have hkq : k ^ 2 = q := bLo F c t x
  have m5 (V W : Qb (𝓡 n) p) :
      |D.e4 p V W| ≤ K2 * g.cV p V * g.cV p W := by
    have h := bz6 g D.v9
      (aaH.isSmoothCovariantTensor_ricciEvaluation D) p (K := K2)
      (fun v hv => af6.e4 t ht' p (v 0) (v 1) (hv 0) (hv 1)) ![V, W]
    simpa [aO.v9, Fin.prod_univ_succ, mul_assoc] using h
  have hHH : |D.e4 p H H| ≤ K2 * q := by
    simpa only [hH, mul_assoc, ← pow_two, hkq] using m5 H H
  have hSS : |D.e4 p S S| ≤ K2 := by
    simpa only [hS, mul_one] using m5 S S
  have hSH : |D.e4 p S H| ≤ K2 * k := by
    simpa only [hS, hH, mul_one] using m5 S H
  have hRm : |D.jW p H S H S| ≤ K0 * q := by
    have h := bz6 g D.wX
      (aaH.isSmoothCovariantTensor_riemannEvaluation D) p (K := K0)
      (af6.cPK t ht' p) ![H, S, H, S]
    simpa [aO.wX, Fin.prod_univ_succ, hH, hS,
      ← pow_two, hkq] using h
  have cZr (v : Fin 3 → Qb (𝓡 n) p) :
      |D.j7 D.v9 p v| ≤
        K1 * ∏ i, g.cV p (v i) :=
    bz6 g (D.j7 D.v9)
      (aaH.aBA D
        (aaH.isSmoothCovariantTensor_ricciEvaluation D)) p
      (af6.e4_derivative t ht' p) v
  have jri : |D.j7 D.v9 p ![H, S, S]| ≤
      K1 * k := by simpa [Fin.prod_univ_succ, hH, hS] using cZr ![H, S, S]
  have yTZ : |D.j7 D.v9 p ![S, S, H]| ≤
      K1 * k := by simpa [Fin.prod_univ_succ, hH, hS] using cZr ![S, S, H]
  have yT0 : (D.e4 p S H) ^ 2 ≤ K2 ^ 2 * q := by
    calc
      _ = |D.e4 p S H| ^ 2 := (sq_abs _).symm
      _ ≤ (K2 * k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hSH 2
      _ = _ := by rw [mul_pow, hkq]
  have yT1 : 4 * q * D.e4 p S S ≤ 4 * q * K2 :=
    mul_le_mul_of_nonneg_left (abs_le.mp hSS).2 (by positivity)
  have cGV : 0 ≤ (2 * K0 + 6 * K2 + 2 * K2 ^ 2) * k + 6 * K1 * q := by
    positivity
  dsimp only [d5M, aPK]
  change _ + 2 * (D.e4 p S H) ^ 2 ≤ _
  nlinarith only [(abs_le.mp hHH).1, (abs_le.mp hRm).2,
    (abs_le.mp jri).2, (abs_le.mp yTZ).1, yT0, yT1, cGV]
theorem epX [T2Space M]
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    deriv (fun s => abB F c s x) t ≤
      am2 F c t (abB F c t) x -
        2 * (F.metric t).inner (c x t) (bxT F c t x)
          (bxT F c t x) +
        2 * (abB F c t x) ^ 2 +
        aPK K0 K1 K2 * (abB F c t x + ah2 F c t x) := by
  rw [(epZ F c hc ht x).deriv]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))).trans
    (qaD F c hc h0 h1 h2 af6 ht x)
theorem aRX.yTQ [T2Space M]
    {F : bY n M (Set.Icc a b)} (G : aRX F)
    (c : ℝ → ℝ → M) (hc : aeE F c) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2) :
    okZ G c K0 K1 K2 := by
  intro t x
  dsimp only
  rw [(epZ F c hc t.property x).deriv, G.gsE c hc t x]
  have h := qaD F c hc h0 h1 h2 af6 t.property x
  linarith
end PoincareMT.oY
end
section
noncomputable section
open Filter
open scoped Topology
universe u
namespace PoincareMT.nF
theorem vaw
    {X : Type u} [MetricSpace X]
    {E : UniformSpace.Completion X} {alpha : ℝ}
    [PseudoMetricSpace (au1 E alpha)]
    (abK : ∀ P Q : au1 E alpha, ∀ r s : ℝ, 0 < r → 0 < s → Tendsto
      (fun h : ℝ => dist (P.point (h * r)) (Q.point (h * s)) / h)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt ((r - s) ^ 2 + r * s * dist P Q ^ 2)))) :
    ∀ P Q R : au1 E alpha, ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      aYZ r t (dist P R) ≤
        aYZ r s (dist P Q) + aYZ s t (dist Q R) := by
  intro P Q R r s t hr hs ht
  apply le_of_tendsto_of_tendsto (abK P R r t hr ht)
    ((abK P Q r s hr hs).add (abK Q R s t hs ht))
  filter_upwards [self_mem_nhdsWithin] with h hh
  simpa only [add_div] using div_le_div_of_nonneg_right
    (dist_triangle (P.point (h * r)) (Q.point (h * s)) (R.point (h * t))) hh.le
end PoincareMT.nF
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.nF.au1
variable {X : Type u} [MetricSpace X]
  {E : UniformSpace.Completion X} {alpha : ℝ}
theorem vdE (P Q : au1 E alpha) {K : ℝ}
    (j4 : ∀ s ∈ Ioo (0 : ℝ) P.length, ∀ t ∈ Ioo (0 : ℝ) Q.length,
      bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ K)
    (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) P.length)
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) Q.length) :
    dist (P.point s) (Q.point t) ^ 2 ≤ (s - t) ^ 2 + s * t * K := by
  have hid : Tendsto (fun v : ℝ => v) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_id
  have hunit : ∀ᶠ v : ℝ in 𝓝[<] (1 : ℝ), v ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with v hv0 hv1
    exact ⟨hv0, hv1⟩
  have apA {a l v : ℝ} (ha : a ∈ Ioc (0 : ℝ) l)
      (hv : v ∈ Ioo (0 : ℝ) 1) : v * a ∈ Ioo (0 : ℝ) l := by
    refine ⟨mul_pos hv.1 ha.1, ?_⟩
    have hh : v * a < a := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hv.2 ha.1
    exact hh.trans_le ha.2
  have c02 : Tendsto (fun v : ℝ => v * s) (𝓝[<] (1 : ℝ)) (𝓝 s) := by
    simpa only [one_mul] using hid.mul_const s
  have cHH : Tendsto (fun v : ℝ => v * t) (𝓝[<] (1 : ℝ)) (𝓝 t) := by
    simpa only [one_mul] using hid.mul_const t
  have vdF : Tendsto (fun v : ℝ => v * s) (𝓝[<] (1 : ℝ))
      (𝓝[Ioc (0 : ℝ) P.length] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨c02, ?_⟩
    filter_upwards [hunit] with v hv
    exact ⟨(apA hs hv).1, (apA hs hv).2.le⟩
  have vdG : Tendsto (fun v : ℝ => v * t) (𝓝[<] (1 : ℝ))
      (𝓝[Ioc (0 : ℝ) Q.length] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨cHH, ?_⟩
    filter_upwards [hunit] with v hv
    exact ⟨(apA ht hv).1, (apA ht hv).2.le⟩
  have hp := (P.jBy s hs).tendsto.comp vdF
  have hq := (Q.jBy t ht).tendsto.comp vdG
  have hright : Tendsto
      (fun v : ℝ => (v * s - v * t) ^ 2 + (v * s) * (v * t) * K)
      (𝓝[<] (1 : ℝ)) (𝓝 ((s - t) ^ 2 + s * t * K)) :=
    ((c02.sub cHH).pow 2).add ((c02.mul cHH).mul_const K)
  apply le_of_tendsto_of_tendsto ((hp.dist hq).pow 2) hright
  filter_upwards [hunit] with v hv
  change dist (P.point (v * s)) (Q.point (v * t)) ^ 2 ≤
    (v * s - v * t) ^ 2 + (v * s) * (v * t) * K
  have aDz := j4 (v * s) (apA hs hv) (v * t) (apA ht hv)
  change (dist (P.point (v * s)) (Q.point (v * t)) ^ 2 - (v * s - v * t) ^ 2) /
    ((v * s) * (v * t)) ≤ K at aDz
  have hmul := (div_le_iff₀
    (mul_pos (apA hs hv).1 (apA ht hv).1)).mp aDz
  nlinarith only [hmul]
theorem oPN [PseudoMetricSpace (au1 E alpha)]
    (P Q : au1 E alpha)
    (j4 : ∀ s ∈ Ioo (0 : ℝ) P.length, ∀ t ∈ Ioo (0 : ℝ) Q.length,
      bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2)
    (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) P.length)
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) Q.length) :
    dist (P.point s) (Q.point t) ≤ aYZ s t (dist P Q) :=
  Real.le_sqrt_of_sq_le (P.vdE Q j4 s hs t ht)
end PoincareMT.nF.au1
end
end
section
open Set Filter
open scoped ContDiff Topology
theorem llB
    {E F : ℕ → Type*}
    [∀ i, Qg (E i)] [∀ i, Qk ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, Qg (F i)] [∀ i, Qk ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (S : ∀ i, Set (E i)) [∀ i, Qv (S i)]
    (hconv : ∀ i, Convex ℝ (S i)) (hS : ∀ i, Qz ℝ (S i))
    (f : ∀ i, ℕ → E i → F i) (hf : ∀ i j, Qj ℝ ∞ (f i j) (S i))
    (hbound : ∀ i K, Qh K → K ⊆ S i → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ m (f i j) (S i) x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ G : ∀ i, E i → F i,
      (∀ i, Qj ℝ ∞ (G i) (S i)) ∧
      ∀ i m K, Qh K → K ⊆ S i → TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (f i (σ j)) (S i))
        (iteratedFDerivWithin ℝ m (G i) (S i)) atTop K := by
  obtain ⟨σ, hσ, g, hg⟩ :=
    vdA S hconv hS f hf hbound
  have abE (i : ℕ) := vdy
    (hconv i) (hS i) (fun j => f i (σ j)) (fun j => hf i (σ j)) (g i) (hg i)
  choose G hG qO using abE
  refine ⟨σ, hσ, G, hG, fun i m K hK hKS => ?_⟩
  exact ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((hg i m).mono hKS)).congr_right ((qO i m).symm.mono hKS)
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.Proofs.nF.bvM
variable {ι E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem vdR
    (n : ℕ) {f : ι → E → E} {x : ι → E} {U : ι → Set E}
    {A B : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hU : ∀ i, IsOpen (U i)) (hx : ∀ i, x i ∈ U i)
    (hf : ∀ i, Qj ℝ ∞ (f i) (U i))
    (hA : ∀ i, Qj ℝ ∞ (A i) (U i))
    (hB : ∀ i y, y ∈ U i → Ql ℝ ∞ (B i) (f i y))
    (hAi : ∀ i y, y ∈ U i → (A i y).IsInvertible)
    (hBi : ∀ i y, y ∈ U i → (B i (f i y)).IsInvertible)
    (hBs : ∀ i y, y ∈ U i → ∀ v w, B i (f i y) v w = B i (f i y) w v)
    (d7 : ∀ i y, y ∈ U i → ∀ v w,
      A i y v w = B i (f i y) (fderiv ℝ (f i) y v) (fderiv ℝ (f i) y w))
    (hAj : akd (n + 1) A x)
    (hBj : akd (n + 1) B (fun i => f i (x i)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hAe : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (x i) v v)
    (hBe : ∀ i v, b * ‖v‖ ^ 2 ≤ B i (f i (x i)) v v) :
    akd (n + 1) (fun i => fderiv ℝ (f i)) x := by
  have hf₀ := fun i => (hf i).contDiffAt ((hU i).mem_nhds (hx i))
  have hA₀ := fun i => (hA i).contDiffAt ((hU i).mem_nhds (hx i))
  have hB₀ := fun i => hB i (x i) (hx i)
  have vdS := fun i => abq.aOg
    (hA₀ i) (hAi i (x i) (hx i))
  have vdT := fun i => abq.aOg
    (hB₀ i) (hBi i (x i) (hx i))
  have vdU := oRR hAj hA₀ ha hAe
  have vdV := oRR hBj hB₀ hb hBe
  obtain ⟨C, hC0, hC⟩ := hAj.bp8
  have fO : ∃ K : ℝ, ∀ i, ‖fderiv ℝ (f i) (x i)‖ ≤ K := by
    refine ⟨Real.sqrt (C / b), fun i => ?_⟩
    apply aF4.gn5
      (A i (x i)) (B i (f i (x i))) (fderiv ℝ (f i) (x i)) hb hC0
    · intro v
      have hnorm : ‖A i (x i)‖ ≤ C := by
        simpa only [norm_iteratedFDeriv_zero] using hC 0 (Nat.zero_le _) i
      calc
        A i (x i) v v ≤ ‖A i (x i) v v‖ := le_abs_self _
        _ ≤ ‖A i (x i)‖ * ‖v‖ * ‖v‖ := (A i (x i)).le_opNorm₂ v v
        _ ≤ C * ‖v‖ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖v‖)]
    · exact hBe i
    · exact fun v w => (d7 i (x i) (hx i) v w).symm
  apply vdJ n hf₀ vdS vdT
    vdU vdV fO
  intro i
  filter_upwards [(hU i).mem_nhds (hx i)] with y hy
  have vdW : ∀ᶠ z in 𝓝 y, ∀ v w,
      A i z v w = B i (f i z) (fderiv ℝ (f i) z v) (fderiv ℝ (f i) z w) := by
    filter_upwards [(hU i).mem_nhds hy] with z hz
    exact d7 i z hz
  have hsurj := aF4.faU
    (hAi i y hy) (d7 i y hy)
  intro v w
  exact (aF4.nZm
    (((hA i).contDiffAt ((hU i).mem_nhds hy)).differentiableAt (by simp))
    ((hB i y hy).differentiableAt (by simp)) (hAi i y hy) (hBi i y hy)
    (hBs i y hy) ((hf i).contDiffAt ((hU i).mem_nhds hy)) hsurj
    vdW v w).symm
end PoincareMT.Proofs.nF.bvM
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.Proofs.nF.bvM
variable {ι E F G : Type*}
  [Qg E] [Qk ℝ E]
  [Qg F] [Qk ℝ F]
  [Qg G] [Qk ℝ G]
theorem vdO {f : E → F} {A : F → F →L[ℝ] F →L[ℝ] G}
    {x : E} (hf : Ql ℝ ∞ f x) (hA : Ql ℝ ∞ A (f x)) :
    Ql ℝ ∞ (fun y => (A (f y)).bilinearComp
      (fderiv ℝ f y) (fderiv ℝ f y)) x := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hpre := (hA.comp x hf).clm_comp hD
  let dbi := (ContinuousLinearMap.flipₗᵢ ℝ E F G).toLinearIsometry.toContinuousLinearMap
  let d8h := (ContinuousLinearMap.flipₗᵢ ℝ E E G).toLinearIsometry.toContinuousLinearMap
  have hc₁ : Qp ℝ ∞ dbi :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] G)
      (F := F →L[ℝ] E →L[ℝ] G) dbi
  have hc₂ : Qp ℝ ∞ d8h :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] G)
      (F := E →L[ℝ] E →L[ℝ] G) d8h
  exact hc₂.contDiffAt.comp x ((hc₁.contDiffAt.comp x hpre).clm_comp hD)
theorem akd.lnR {n : ℕ}
    {f : ι → E → F} {A : ι → F → F →L[ℝ] F →L[ℝ] G} {x : ι → E}
    (hf : akd n (fun i => _root_.fderiv ℝ (f i)) x)
    (hA : akd n A (fun i => f i (x i)))
    (hcf : ∀ i, Ql ℝ ∞ (f i) (x i))
    (hcA : ∀ i, Ql ℝ ∞ (A i) (f i (x i))) :
    akd n (fun i y => (A i (f i y)).bilinearComp
      (_root_.fderiv ℝ (f i) y) (_root_.fderiv ℝ (f i) y)) x := by
  have hD : ∀ i, Ql ℝ ∞ (_root_.fderiv ℝ (f i)) (x i) :=
    fun i => (hcf i).fderiv_right (by simp)
  have hAc : ∀ i, Ql ℝ ∞ (fun y => A i (f i y)) (x i) :=
    fun i => (hcA i).comp (x i) (hcf i)
  have vdP : akd n (fun i y => A i (f i y)) x :=
    hf.jCq hA hcf hcA
  have hpre : akd n
      (fun i y => (A i (f i y)).comp (_root_.fderiv ℝ (f i) y)) x :=
    vdP.clm_comp hf hAc hD
  have dxf : ∀ i, Ql ℝ ∞
      (fun y => (A i (f i y)).comp (_root_.fderiv ℝ (f i) y)) (x i) :=
    fun i => (hAc i).clm_comp (hD i)
  let dbi := (ContinuousLinearMap.flipₗᵢ ℝ E F G).toLinearIsometry.toContinuousLinearMap
  let d8h := (ContinuousLinearMap.flipₗᵢ ℝ E E G).toLinearIsometry.toContinuousLinearMap
  have hc₁ : Qp ℝ ∞ dbi :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] G)
      (F := F →L[ℝ] E →L[ℝ] G) dbi
  have hc₂ : Qp ℝ ∞ d8h :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] G)
      (F := E →L[ℝ] E →L[ℝ] G) d8h
  have aCw := hpre.clm (G := F →L[ℝ] E →L[ℝ] G) dxf dbi
  have d38 : ∀ i, Ql ℝ ∞
      (fun y => dbi ((A i (f i y)).comp (_root_.fderiv ℝ (f i) y))) (x i) :=
    fun i => hc₁.contDiffAt.comp (x i) (dxf i)
  have cyK := aCw.clm_comp hf d38 hD
  have eoh : ∀ i, Ql ℝ ∞
      (fun y => (dbi ((A i (f i y)).comp (_root_.fderiv ℝ (f i) y))).comp
        (_root_.fderiv ℝ (f i) y)) (x i) :=
    fun i => (d38 i).clm_comp (hD i)
  exact cyK.clm (G := E →L[ℝ] E →L[ℝ] G) eoh d8h
theorem vdQ (n : ℕ)
    {f : ι → E → F} {A : ι → F → F →L[ℝ] F →L[ℝ] G} {x : ι → E}
    {error : ι → ℝ} (yJ : ∀ i, 0 < error i)
    (hf : akd n (fun i => fderiv ℝ (f i)) x)
    (hcf : ∀ i, Ql ℝ ∞ (f i) (x i))
    (hcA : ∀ i, Ql ℝ ∞ (A i) (f i (x i)))
    (hA : ∀ m, m ≤ n → ∀ i,
      ‖iteratedFDeriv ℝ m (A i) (f i (x i))‖ ≤ error i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, m ≤ n → ∀ i,
      ‖iteratedFDeriv ℝ m (fun y => (A i (f i y)).bilinearComp
        (fderiv ℝ (f i) y) (fderiv ℝ (f i) y)) (x i)‖ ≤ C * error i := by
  let T := fun i y => (error i)⁻¹ • A i y
  have hcT : ∀ i, Ql ℝ ∞ (T i) (f i (x i)) :=
    fun i => (hcA i).const_smul _
  have hT : akd n T (fun i => f i (x i)) := by
    intro m hm
    refine ⟨1, fun i => ?_⟩
    change ‖iteratedFDeriv ℝ m (fun y => (error i)⁻¹ • A i y) (f i (x i))‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply' ((hcA i).of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (yJ i))]
    calc
      _ ≤ (error i)⁻¹ * error i :=
        mul_le_mul_of_nonneg_left (hA m hm i) (inv_nonneg.mpr (yJ i).le)
      _ = 1 := inv_mul_cancel₀ (yJ i).ne'
  obtain ⟨C, hC0, hC⟩ := (hf.lnR hT hcf hcT).bp8
  refine ⟨C, hC0, ?_⟩
  intro m hm i
  have hh := hC m hm i
  have heq : (fun y => (T i (f i y)).bilinearComp
      (fderiv ℝ (f i) y) (fderiv ℝ (f i) y)) =
      (fun y => (error i)⁻¹ • (A i (f i y)).bilinearComp
        (fderiv ℝ (f i) y) (fderiv ℝ (f i) y)) := by
    funext y
    ext u v
    rfl
  rw [heq, iteratedFDeriv_const_smul_apply'
    ((vdO (hcf i) (hcA i)).of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (yJ i))] at hh
  apply (div_le_iff₀ (yJ i)).mp
  simpa only [div_eq_mul_inv, mul_comm] using hh
end PoincareMT.Proofs.nF.bvM
end
section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.nF.Comparison
open RiemannianMetric Conjugate.Realization
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [T2Space M] in
private theorem oRX
    {g : RiemannianMetric n M} {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : g.og γ (Icc a b)) :
    ∃ e > 0, g.og γ (Ioo (a - e) (b + e)) := by
  let O : Set ℝ := {t | ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ g.og γ U}
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨U, hU, htU, eKK⟩
    exact mem_of_superset (hU.mem_nhds htU) (fun s hs => ⟨U, hU, hs, eKK⟩)
  have hsub : Icc a b ⊆ O := by
    intro t ht
    exact hγ.eJj ht
  have vd3 : g.og γ O := by
    rintro t ⟨U, _, htU, eKK⟩
    exact eKK t htU
  obtain ⟨e, he, adr⟩ := obV hO hab hsub
  exact ⟨e, he, fun t ht => vd3 t (adr (Ioo_subset_Icc_self ht))⟩
omit [T2Space M] in
private theorem oRY
    {g : RiemannianMetric n M} {γ : ℝ → M} {S : Set ℝ}
    (hγ : g.og γ S) {t : ℝ} (ht : t ∈ S) :
    Qm (fun u => extChartAt (𝓡 n) (γ t) (γ u))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) t := by
  have hd := (hγ.aQV ht (γ t) (mem_extChartAt_source _)).1
  have hc : Qt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (γ t)) (γ t) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hchain := mfderiv_comp t hc
    ((hγ.contMDiffAt ht).mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv] at hchain
  have hv := congrArg (fun A => A (1 : ℝ)) hchain
  change deriv (fun u => extChartAt (𝓡 n) (γ t) (γ u)) t =
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (γ t)) (γ t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) at hv
  rw [mfderiv_extChartAt_self] at hv
  change deriv (fun u => extChartAt (𝓡 n) (γ t) (γ u)) t =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 at hv
  exact hd.congr_deriv hv
omit [T2Space M] in
private theorem vd4
    (g : RiemannianMetric n M) {β : ℝ → M} {δ : ℝ}
    (hδ : 0 < δ) (hβ : g.og β (Ioo (-δ) δ)) :
    ∃ H : ℝ → ℝ, Ql ℝ 2 H 0 ∧ H 0 = 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), g.edist (β 0) (β s) ≠ ⊤ ∧
        (g.edist (β 0) (β s)).toReal ^ 2 ≤ H s) ∧
      deriv (deriv H) 0 ≤ 2 * g.inner (β 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β 0 1) := by
  let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β 0 1
  let c := g.cV (β 0) w
  let H : ℝ → ℝ := fun s => c ^ 2 * s ^ 2
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = g.inner (β 0) w w := by
    apply Real.sq_sqrt
    by_cases hw : w = 0
    · simp [hw]
    · exact (g.pos (β 0) w hw).le
  have jCs : g.og β (Icc (-δ / 2) (δ / 2)) := by
    intro t ht
    exact hβ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : (0 : ℝ) ∈ Icc (-δ / 2) (δ / 2) := ⟨by linarith, by linarith⟩
  have oM (t : ℝ) (ht : t ∈ Icc (-δ / 2) (δ / 2)) :
      g.cV (β t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β t 1) = c :=
    Poincare.aCt.enu g jCs ht h0
  have iJ : Ioo (-δ / 2) (δ / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have arJ : ∀ᶠ s in 𝓝 (0 : ℝ), g.edist (β 0) (β s) ≠ ⊤ ∧
      (g.edist (β 0) (β s)).toReal ^ 2 ≤ H s := by
    filter_upwards [iJ] with s hs
    have hb : g.edist (β 0) (β s) ≤ ENNReal.ofReal (|s| * c) := by
      simpa only [zero_sub, abs_neg] using
        Poincare.aCt.fDK g jCs oM
          h0 (Ioo_subset_Icc_self hs)
    have hfinite : g.edist (β 0) (β s) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
    have hnonneg : 0 ≤ |s| * c := mul_nonneg (abs_nonneg s) hc
    have hreal : (g.edist (β 0) (β s)).toReal ≤ |s| * c := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      simpa only [ENNReal.toReal_ofReal hnonneg] using hh
    refine ⟨hfinite, ?_⟩
    have aek := mul_le_mul hreal hreal ENNReal.toReal_nonneg hnonneg
    rw [← pow_two, ← pow_two, mul_pow, sq_abs] at aek
    simpa only [H, mul_comm] using aek
  have hH2 : Ql ℝ 2 H 0 := contDiffAt_const.mul (contDiffAt_id.pow 2)
  have hD (s : ℝ) : Qm H (2 * c ^ 2 * s) s := by
    have hd := ((hasDerivAt_id s).pow 2).const_mul (c ^ 2)
    exact hd.congr_deriv (by simp only [id_eq]; ring)
  have hder : deriv H = fun s => 2 * c ^ 2 * s := funext fun s => (hD s).deriv
  have hD2 : deriv (deriv H) 0 = 2 * c ^ 2 := by
    rw [hder]
    exact (hasDerivAt_const_mul (2 * c ^ 2)).deriv
  refine ⟨H, hH2, by simp [H], arJ, ?_⟩
  simpa only [hD2, hc2] using le_refl (2 * g.inner (β 0) w w)
theorem vd5
    (g : RiemannianMetric n M) (D : aO g)
    {p : M} {γ β : ℝ → M} {L : ℝ}
    (hL : 0 ≤ L)
    (hγ : g.og γ (Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = β 0)
    (ahG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * L))
    (hβ : g.og β {0})
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ v w : Qb (𝓡 n) (γ t), 0 ≤ D.jW (γ t) v w v w) :
    ∃ H : ℝ → ℝ, Ql ℝ 2 H 0 ∧ H 0 = L ^ 2 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), g.edist p (β s) ≠ ⊤ ∧
        (g.edist p (β s)).toReal ^ 2 ≤ H s) ∧
      deriv (deriv H) 0 ≤ 2 * g.inner (β 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β 0 1) := by
  subst p
  have hbase : g.edist (γ 0) (β 0) = ENNReal.ofReal L := by
    simpa [hγ1] using ahG 0 (by simp) 1 (by simp)
  have jCs : g.og β (Icc (0 : ℝ) 0) := by
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    exact hβ 0 (by simp)
  obtain ⟨δβ, hδβ, vd6⟩ := oRX (by norm_num : (0 : ℝ) ≤ 0) jCs
  have lnT : g.og β (Ioo (-δβ) δβ) := by
    simpa only [zero_sub, zero_add] using vd6
  by_cases hL0 : L = 0
  · have heq : γ 0 = β 0 := by
      let : Qv M :=
        ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      let : Qo (Qa ℝ (Fin n))
          (Qb (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
      let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      have hd0 : edist (γ 0) (β 0) = 0 := by
        change g.edist (γ 0) (β 0) = 0
        simpa only [hL0, ENNReal.ofReal_zero] using hbase
      exact edist_eq_zero.mp hd0
    obtain ⟨H, hH2, hH0, arJ, ifd⟩ :=
      vd4 g hδβ lnT
    refine ⟨H, hH2, ?_, ?_, ifd⟩
    · simpa [hL0] using hH0
    · simpa only [heq] using arJ
  · obtain ⟨δγ, hδγ, vd7⟩ := oRX (by norm_num : (0 : ℝ) ≤ 1) hγ
    have lnU : g.og γ (Ioo (-δγ) (1 + δγ)) := by
      simpa only [zero_sub] using vd7
    have hγv := oRY hγ (by simp : (0 : ℝ) ∈ Icc 0 1)
    have hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (β 0) := by
      intro s hs t ht
      rw [hbase, ← ENNReal.ofReal_mul (abs_nonneg (s - t))]
      exact ahG s hs t ht
    have bHF : g.cV (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) = L := by
      have hh := lnU.bxn hδγ rfl hγv hmin
      have hn : 0 ≤ g.cV (γ 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) := Real.sqrt_nonneg _
      have vd8 := congrArg ENNReal.toReal (hh.trans hbase)
      simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal hL] using vd8
    have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = L :=
      (Poincare.aCt.enu g hγ ht (by simp)).trans bHF
    let e := δγ / 2
    have he : 0 < e := by dsimp [e]; linarith
    have aFm : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-δγ) (1 + δγ)) := by
      intro t ht
      exact (aVh lnU ht).contMDiffWithinAt
    have gyf : Icc (-e) (1 + e) ⊆ Ioo (-δγ) (1 + δγ) := by
      intro t ht
      dsimp [e] at ht
      constructor <;> linarith [ht.1, ht.2]
    let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β 0 1
    obtain ⟨V, hV, hV0, hV1, hindex⟩ := vd9
      g D he isOpen_Ioo aFm gyf w hsec
    have lnV : g.og γ (Ioo (-e) (1 + e)) :=
      fun t ht => lnU t (gyf (Ioo_subset_Icc_self ht))
    have oRZ : Icc (0 : ℝ) 1 ⊆ Ioo (-e) (1 + e) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have hβv : Qm (fun s => extChartAt (𝓡 n) (γ 1) (β s)) (V 1) 0 := by
      rw [hγ1, hV1]
      exact oRY lnT ⟨by linarith, hδβ⟩
    obtain ⟨R⟩ := ved g
      (by norm_num : (0 : ℝ) < 1) isOpen_Ioo oRZ lnV hV hV0
      hδβ lnT hγ1.symm hβv
    obtain ⟨H, hH2, hH0, arJ, ifd⟩ :=
      R.vee D oRZ lnV hV oM hindex
    refine ⟨H, hH2, hH0, arJ, ?_⟩
    exact ifd.trans_eq (congrArg (fun x : M => 2 * g.inner x w w) hγ1)
end PoincareMT.nF.Comparison
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ENNReal
namespace PoincareMT.nF
theorem u9q
    {S X L : Type*} [MetricSpace X] [MetricSpace L] [CompactSpace L]
    (E : UniformSpace.Completion X) (x : ℕ → S → X) (q : ℕ → X) (R : ℕ → ℝ)
    (aja : ∀ i, 0 < R i) (dRf : Tendsto R atTop atTop)
    {a m : ℝ} (hm : 0 < m) (ham : a ≤ m)
    (hcenter : Tendsto
      (fun i => Real.sqrt (R i) * dist (q i : UniformSpace.Completion X) E)
      atTop (𝓝 m))
    (tO : ∀ᶠ i in atTop, ∀ u : S,
      Real.sqrt (R i) * dist (x i u) (q i) ≤ 3 * a / 64)
    (d : S → S → ℝ≥0∞) (jBs : ∀ u v : S, d u v ≠ ⊤)
    (hsource : ∀ u v : S, Tendsto
      (fun i => Real.sqrt (R i) * dist (x i u) (x i v))
      atTop (𝓝 (d u v).toReal))
    (adp : ∀ z w v : L, ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      aYZ r t (dist z v) ≤
        aYZ r s (dist z w) + aYZ s t (dist w v)) :
    letI := caZ (half_pos hm)
      (show m / 2 ≤ 2 * m by linarith only [hm]) adp
    ∀ F : ℝ → X → b1g L (m / 2) (2 * m),
      (∀ (s : ℝ) (p : X),
        dist (p : UniformSpace.Completion X) E / s ∈ Icc (m / 2) (2 * m) →
          ((F s p).2 : ℝ) = dist (p : UniformSpace.Completion X) E / s) →
      (∀ eta : ℝ, 0 < eta → ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        ∀ p : X, dist (p : UniformSpace.Completion X) E / s ∈ Icc (m / 2) (2 * m) →
        ∀ q : X, dist (q : UniformSpace.Completion X) E / s ∈ Icc (m / 2) (2 * m) →
          0 ≤ dist (F s p) (F s q) - dist p q / s ∧
            dist (F s p) (F s q) - dist p q / s < eta) →
      ∃ j : S → b1g L (m / 2) (2 * m),
        (∀ u : S, Tendsto (fun i => F ((Real.sqrt (R i))⁻¹) (x i u))
          (hyperfilter ℕ : Filter ℕ) (𝓝 (j u))) ∧
        (∀ u v : S, edist (j u) (j v) = d u v) ∧
        ∀ u : S, ((j u).2 : ℝ) ∈ Icc (3 * m / 4) (5 * m / 4) := by
  classical
  have hab : m / 2 ≤ 2 * m := by linarith only [hm]
  let := caZ (half_pos hm) hab adp
  let : CompactSpace (b1g L (m / 2) (2 * m)) := oPH
  intro F ll1 ll2
  let scale (i : ℕ) : ℝ := (Real.sqrt (R i))⁻¹
  have jg : Tendsto scale atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_sqrt_atTop.comp dRf)
  have adr : ∀ᶠ i in atTop, ∀ u : S,
      dist (x i u : UniformSpace.Completion X) E / scale i ∈
        Icc (3 * m / 4) (5 * m / 4) :=
    u9r E x q R aja hm ham hcenter tO
  have oPI {r : ℝ} (hr : r ∈ Icc (3 * m / 4) (5 * m / 4)) :
      r ∈ Icc (m / 2) (2 * m) := by
    constructor <;> linarith only [hr.1, hr.2, hm]
  have aYz : ∀ᶠ i in atTop, ∀ u : S,
      dist (x i u : UniformSpace.Completion X) E / scale i ∈
        Icc (m / 2) (2 * m) :=
    adr.mono fun _ hi u => oPI (hi u)
  let f (i : ℕ) (u : S) := F (scale i) (x i u)
  have htarget : ∀ u v : S, Tendsto (fun i => dist (f i u) (f i v))
      atTop (𝓝 (d u v).toReal) := by
    intro u v
    have yJ : Tendsto
        (fun i => dist (f i u) (f i v) -
          Real.sqrt (R i) * dist (x i u) (x i v)) atTop (𝓝 (0 : ℝ)) := by
      apply Metric.tendsto_nhds.mpr
      intro epsilon hepsilon
      filter_upwards [jg.eventually (ll2 epsilon hepsilon), aYz]
        with i hdist aYz
      have hpair := hdist (x i u) (aYz u) (x i v) (aYz v)
      have hnonneg :
          0 ≤ dist (f i u) (f i v) - Real.sqrt (R i) * dist (x i u) (x i v) := by
        simpa only [f, scale, div_inv_eq_mul, mul_comm] using hpair.1
      have cQ :
          dist (f i u) (f i v) - Real.sqrt (R i) * dist (x i u) (x i v) < epsilon := by
        simpa only [f, scale, div_inv_eq_mul, mul_comm] using hpair.2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      exact cQ
    simpa only [sub_add_cancel, zero_add] using yJ.add (hsource u v)
  have hcompact : ∀ u ∈ (univ : Set S),
      ∃ K : Set (b1g L (m / 2) (2 * m)), IsCompact K ∧
        ∀ᶠ i in atTop, f i u ∈ K := by
    intro u _hu
    exact ⟨univ, isCompact_univ, Eventually.of_forall fun _ => mem_univ _⟩
  obtain ⟨j, hj, ll3⟩ := oPJ
    (univ : Set S) f (fun u v => (d u v).toReal) hcompact
      (fun u _hu v _hv => htarget u v)
  have u9s : ∀ᶠ i in atTop, ∀ u : S,
      ((f i u).2 : ℝ) ∈ Icc (3 * m / 4) (5 * m / 4) := by
    filter_upwards [adr] with i hi
    intro u
    change ((F (scale i) (x i u)).2 : ℝ) ∈ _
    rw [ll1 (scale i) (x i u) (oPI (hi u))]
    exact hi u
  refine ⟨j, fun u => hj u (mem_univ u), ?_, ?_⟩
  · intro u v
    rw [edist_dist, ll3 u (mem_univ u) v (mem_univ v),
      ENNReal.ofReal_toReal (jBs u v)]
  · intro u
    have u9t : Tendsto (fun i => ((f i u).2 : ℝ))
        (hyperfilter ℕ : Filter ℕ) (𝓝 ((j u).2 : ℝ)) :=
      ((oPK (half_pos hm) hab adp).continuous.tendsto
        (j u)).comp (hj u (mem_univ u))
    exact isClosed_Icc.mem_of_tendsto u9t
      ((u9s.mono fun _ hi => hi u).filter_mono Nat.hyperfilter_le_atTop)
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oPk
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M)
    (hJ : Qz ℝ J) (hg : RiemannianMetric.ahF g J)
    (qO : ∀ (x : M) (r : ℕ)
      (K : Set (ℝ × Qa ℝ (Fin n))), Qh K →
      K ⊆ J ×ˢ (extChartAt (𝓡 n) x).target → TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ r
          (fun p : ℝ × Qa ℝ (Fin n) =>
            ((aeN k).metric p.1).c7 (extChartAt (𝓡 n) x).symm p.2)
          (J ×ˢ (extChartAt (𝓡 n) x).target))
        (iteratedFDerivWithin ℝ r
          (fun p : ℝ × Qa ℝ (Fin n) =>
            (g p.1).c7 (extChartAt (𝓡 n) x).symm p.2)
          (J ×ˢ (extChartAt (𝓡 n) x).target)) atTop K) :
    ∃ F : bY n M J, F.metric = g := by
  let B (G : ℝ → RiemannianMetric n M) (x : M)
      (p : ℝ × Qa ℝ (Fin n)) :=
    (G p.1).c7 (extChartAt (𝓡 n) x).symm p.2
  have hsmooth (G : ℝ → RiemannianMetric n M)
      (hG : RiemannianMetric.ahF G J) (x : M) :
      Qj ℝ ∞ (B G x) (J ×ˢ (extChartAt (𝓡 n) x).target) :=
    hG.c0S (isOpen_extChartAt_target x)
      (fun y hy => contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy)
  have yA (x : M)
      (L : (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ)
      (r : ℕ) (K : Set (ℝ × Qa ℝ (Fin n)))
      (hK : Qh K) (hKS : K ⊆ J ×ˢ (extChartAt (𝓡 n) x).target) :=
    (qO x r K hK hKS).u8j L
      (hJ.prod (isOpen_extChartAt_target x).uniqueDiffOn) hKS
      (Eventually.of_forall fun k => hsmooth (aeN k).metric (aeN k).smooth x)
      (hsmooth g hg x)
      (by exact_mod_cast (show (r : ℕ∞) ≤ ⊤ from le_top))
  apply u8i aeN g hJ hg
  · intro t ht x r _ a b
    let L : (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).comp
        (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.basisFun (Fin n) ℝ a))
    have hK : {(t, extChartAt (𝓡 n) x x)} ⊆
        J ×ˢ (extChartAt (𝓡 n) x).target :=
      singleton_subset_iff.mpr ⟨ht, mem_extChartAt_target x⟩
    have h := (yA x L r _ isCompact_singleton hK).bPq
      hJ (isOpen_extChartAt_target x) hK
      (Eventually.of_forall fun k =>
        L.contDiff.comp_contDiffOn (hsmooth (aeN k).metric (aeN k).smooth x))
      (L.contDiff.comp_contDiffOn (hsmooth g hg x))
      (by exact_mod_cast (show (r : ℕ∞) ≤ ⊤ from le_top))
    simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using
      h.tendsto_at (mem_singleton (t, extChartAt (𝓡 n) x x))
  · intro t ht x u v
    let c := extChartAt (𝓡 n) x
    let p := c x
    have hp : c.symm p = x := c.left_inv (mem_extChartAt_source x)
    have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm p).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (mem_extChartAt_target x)
    obtain ⟨e, he⟩ := hi
    let L : (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (e.symm v)).comp
        (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) (e.symm u))
    have heval (G : ℝ → RiemannianMetric n M) (s : ℝ) :
        L (B G x (s, p)) = (G s).inner x u v := by
      change (G s).inner (c.symm p)
        (mfderiv (𝓡 n) (𝓡 n) c.symm p (e.symm u))
        (mfderiv (𝓡 n) (𝓡 n) c.symm p (e.symm v)) = _
      rw [← he]
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (fun y : M => (G s).inner y u v) hp
    have hK : {(t, p)} ⊆ J ×ˢ (extChartAt (𝓡 n) x).target :=
      singleton_subset_iff.mpr ⟨ht, mem_extChartAt_target x⟩
    have h := (yA x L 1 _ isCompact_singleton hK).u8k
      hJ (isOpen_extChartAt_target x) hK
      (Eventually.of_forall fun k =>
        L.contDiff.comp_contDiffOn (hsmooth (aeN k).metric (aeN k).smooth x))
      (L.contDiff.comp_contDiffOn (hsmooth g hg x))
    have hpoint := h.tendsto_at (mem_singleton (t, p))
    change Tendsto
      (fun k => derivWithin (fun s => L (B (aeN k).metric x (s, p))) J t) atTop
      (𝓝 (derivWithin (fun s => L (B g x (s, p))) J t)) at hpoint
    simpa only [heval] using hpoint
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.bY
open aaI aaI.Bootstrap
theorem u8n
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qe (𝓡 n) (𝓡 n) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
    {t : ℝ} (ht : t ∈ interior J) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    deriv (fun s => (F.metric s).c7 e x) t =
      a5C n (aax ((F.metric t).c7 e) x) := by
  obtain ⟨a, b, htab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s, has, hst⟩ := exists_between htab.1
  have hnontriv : (Ioo a b).Nontrivial :=
    ⟨s, ⟨has, hst.trans htab.2⟩, t, htab, ne_of_lt hst⟩
  let F' := Poincare.Geometry.bY.ad8.asr F hsub
    ordConnected_Ioo hnontriv
  exact dRe F' isOpen_Ioo hU he hi htab hx
set_option synthInstance.maxHeartbeats 400000 in
theorem oPj
    {n : ℕ} {α : Type*} {M : α → Type*}
    [∀ w, Qc (M w)]
    [∀ w, Qd (Qa ℝ (Fin n)) (M w)]
    [∀ w, Qf (𝓡 n) ∞ (M w)]
    (l : Filter α) (J : α → Set ℝ) (F : ∀ w, bY n (M w) (J w))
    (U : α → Set (Qa ℝ (Fin n)))
    (e : ∀ w, Qa ℝ (Fin n) → M w)
    (T S : α → Set (ℝ × Qa ℝ (Fin n)))
    (hJ : ∀ w, Qz ℝ (J w)) (hU : ∀ w, IsOpen (U w))
    (he : ∀ w, Qe (𝓡 n) (𝓡 n) ∞ (e w) (U w))
    (hi : ∀ w y, y ∈ U w → (mfderiv (𝓡 n) (𝓡 n) (e w) y).IsInvertible)
    (hT : ∀ w, T w ⊆ interior (J w) ×ˢ U w)
    (hS : ∀ w, S w ⊆ (J w ×ˢ U w) ∩ closure (T w))
    (ag1 : ∀ q, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l, ∀ z ∈ T w, ∀ j ≤ q,
      ‖iteratedFDeriv ℝ j ((F w).metric z.1 |>.c7 (e w)) z.2‖ ≤ B)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ᶠ w in l, ∀ z ∈ T w, ∀ v,
      a * ‖v‖ ^ 2 ≤ ((F w).metric z.1).c7 (e w) z.2 v v) :
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l, ∀ z ∈ S w,
      ‖iteratedFDerivWithin ℝ m
        (fun z => ((F w).metric z.1).c7 (e w) z.2)
        (J w ×ˢ U w) z‖ ≤ B := by
  apply u8l l
    (fun w z => ((F w).metric z.1).c7 (e w) z.2)
    J U T S hJ hU
    (fun w => (F w).smooth.c0S (hU w) (he w))
    hT hS ?_ ?_ ag1 ha hell
  · intro w z hz
    change ((aEy n (ah6 2
      (fun z => ((F w).metric z.1).c7 (e w) z.2) z)).1).IsInvertible
    rw [aRi]
    exact ((F w).metric z.1).aVi (hi w z.2 hz.2).injective
  · intro w z hz
    rw [a0J, Function.comp_apply, aRi]
    exact (F w).u8n
      (hU w) (he w) (hi w) hz.1 hz.2
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.nF
variable {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N]
theorem llw
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ e.target)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y ∈ (U : Set N), ∀ v : Qb (𝓡 3) (e.symm y),
      g.inner (e.symm y) v v ≤ C ^ 2 * h.inner (e (e.symm y))
        (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) v)
        (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) v)) (p q : U) :
    g.edist (e.symm (p : N)) (e.symm (q : N)) ≤
      ENNReal.ofReal C * (ag0 h U).edist p q := by
  let F : U → M := e.symm ∘ Subtype.val
  have hF : Qn (𝓡 3) (𝓡 3) ∞ F := by
    intro z
    exact ((e.symm.contMDiffOn z (hU z.property)).contMDiffAt
      (e.open_target.mem_nhds (hU z.property))).comp z
        (contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt
  have hright : (e ∘ F) = (Subtype.val : U → N) := by
    funext z
    exact e.toPartialEquiv.right_inv (hU z.property)
  apply (ag0 h U).bSm g
    (hF.of_le (by simp)) hC _ p q
  intro z v
  have hcomp := mfderiv_comp z
    (e.mdifferentiableAt (by simp) (e.toPartialEquiv.map_target (hU z.property)))
    (hF.mdifferentiable (by simp) z)
  rw [hright] at hcomp
  have hv : mfderiv (𝓡 3) (𝓡 3) e (F z)
      (mfderiv (𝓡 3) (𝓡 3) F z v) =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → N) z v :=
    (congrArg (fun A => A v) hcomp).symm
  have hb := hbound z z.property (mfderiv (𝓡 3) (𝓡 3) F z v)
  change g.inner (F z) _ _ ≤ C ^ 2 * h.inner (e (F z))
    (mfderiv (𝓡 3) (𝓡 3) e (F z) (mfderiv (𝓡 3) (𝓡 3) F z v))
    (mfderiv (𝓡 3) (𝓡 3) e (F z) (mfderiv (𝓡 3) (𝓡 3) F z v)) at hb
  rw [hv, show e (F z) = (z : N) from congrFun hright z] at hb
  exact hb
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.nF
variable {X : Type u} {N : Type v}
  [Qc X] [Qc N]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ N]
theorem u7R
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 N)
    (W : TopologicalSpace.Opens N) (D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)
    (hinner : ∀ (x : X) (v w : Qb (𝓡 3) x),
      g.inner x v w = h.inner (D x : N)
        (mfderiv (𝓡 3) (𝓡 3) ((Subtype.val : W → N) ∘ D) x v)
        (mfderiv (𝓡 3) (𝓡 3) ((Subtype.val : W → N) ∘ D) x w))
    (x y : X) :
    g.edist x y = (ag0 h W).edist (D x) (D y) := by
  apply RiemannianMetric.cN0 g (ag0 h W) D
  intro z v w
  rw [hinner z v w, gxB]
  have hi : Qt (𝓡 3) (𝓡 3) (Subtype.val : W → N) (D z) :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := W) (n := 1)).mdifferentiable
      one_ne_zero (D z)
  rw [mfderiv_comp z hi (D.mdifferentiable (by simp) z)]
  rfl
omit [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ N] in
theorem llt
    (W : TopologicalSpace.Opens N) (D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((Subtype.val : W → N) ∘ D) := by
  intro x
  exact (D.isLocalDiffeomorph x).comp (𝓡 3) N
    (c0U W (D x))
theorem u7S
    (h : RiemannianMetric 3 N) (W : TopologicalSpace.Opens N)
    (D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) (x y : X) :
    (h.atF ((Subtype.val : W → N) ∘ D)
      (llt W D)).edist x y =
      (ag0 h W).edist (D x) (D y) := by
  apply u7R
  intro z v w
  rfl
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nF
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem u7O
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (Q : ℝ) (hQ : 0 < Q) (p q : U) :
    (ag0 (M13.ado g Q hQ) U).edist p q =
      ENNReal.ofReal (Real.sqrt Q) * (ag0 g U).edist p q := by
  have hh : ame (ag0 g U)
      (ag0 (M13.ado g Q hQ) U)
      (Diffeomorph.refl (𝓡 3) U ∞) Q := by
    intro x v w
    change (ag0 (M13.ado g Q hQ) U).inner x
      (mfderiv (𝓡 3) (𝓡 3) (id : U → U) x v)
      (mfderiv (𝓡 3) (𝓡 3) (id : U → U) x w) =
        Q * (ag0 g U).inner x v w
    rw [mfderiv_id]
    simp only [gxB, M13.bHZ]
    rfl
  exact M13.b0d (ag0 g U)
    (ag0 (M13.ado g Q hQ) U)
    (Diffeomorph.refl (𝓡 3) U ∞) Q hQ hh p q
theorem u7N
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (Q : ℝ) (hQ : 0 < Q) (p q : U) :
    ((ag0 (M13.ado g Q hQ) U).edist p q).toReal =
      Real.sqrt Q * ((ag0 g U).edist p q).toReal := by
  rw [u7O, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg Q)]
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.nF
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem u78
    {n : ℕ} {α : Type*} {M : α → Type*}
    [∀ w, Qc (M w)]
    [∀ w, Qd (Qa ℝ (Fin n)) (M w)]
    [∀ w, Qf (𝓡 n) ∞ (M w)]
    (l : Filter α) {tau : ℝ} (kB : 0 < tau)
    (F : ∀ w, bY n (M w) (Icc (-tau) 0))
    (U V : α → Set (Qa ℝ (Fin n)))
    (e : ∀ w, Qa ℝ (Fin n) → M w)
    (hU : ∀ w, IsOpen (U w)) (hVU : ∀ w, V w ⊆ U w)
    (he : ∀ w, Qe (𝓡 n) (𝓡 n) ∞ (e w) (U w))
    (hi : ∀ w y, y ∈ U w → (mfderiv (𝓡 n) (𝓡 n) (e w) y).IsInvertible)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : ∀ᶠ w in l, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ V w, ∀ v,
      a * ‖v‖ ^ 2 ≤ ((F w).metric t).c7 (e w) x v v ∧
        ((F w).metric t).c7 (e w) x v v ≤ b * ‖v‖ ^ 2)
    (kq : ∀ s, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in l,
      ∀ t ∈ Ioo (-tau) 0, ∀ x ∈ V w,
        ((F w).connection t).aah s (e w x) ≤ K)
    (oC : ∀ m, ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ w in l, ∀ x ∈ V w,
      ‖iteratedFDeriv ℝ m (((F w).metric 0).c7 (e w)) x‖ ≤ Z) :
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l,
      ∀ t ∈ Icc (-tau) 0, ∀ x ∈ V w, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (((F w).metric t).c7 (e w)) x‖ ≤ B := by
  intro m
  induction m with
  | zero =>
      refine ⟨b, hb, hell.mono ?_⟩
      intro w hw t ht x hx j hj
      have hj0 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      exact u79 _ _ _ hb
        (fun v => (hw t ht x hx v).2)
  | succ q ih =>
      obtain ⟨B, hB, jG⟩ := ih
      let A : ℝ := max B 1
      have hA : 1 ≤ A := le_max_right _ _
      choose K hK k2L using kq
      obtain ⟨C, hC, aoC⟩ := u8a
        n q K hK ha hb A hA
      obtain ⟨Z, _hZ, hzero⟩ := oC (q + 1)
      let E : ℝ := max Z 1 * Real.exp ((C + C) * tau)
      have hE : 0 ≤ E := by dsimp [E]; positivity
      refine ⟨max B E, le_max_of_le_left hB, ?_⟩
      filter_upwards [jG, hzero, hell,
        (eventually_all_finite (Set.finite_Iic (q + 1))).mpr
          (fun s _ => k2L s)] with w hw hw0 jBc u8b
      intro t ht x hx j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hjq
      · have hxU : x ∈ U w := hVU w hx
        let : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
          ContinuousLinearMap.toNormedAddCommGroup
        let : Qk ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
          ContinuousLinearMap.toNormedSpace
        let : Qg
            (Qa ℝ (Fin n) →L[ℝ]
              Qa ℝ (Fin n) →L[ℝ] ℝ) :=
          ContinuousLinearMap.toNormedAddCommGroup
        let : Qk ℝ
            (Qa ℝ (Fin n) →L[ℝ]
              Qa ℝ (Fin n) →L[ℝ] ℝ) :=
          ContinuousLinearMap.toNormedSpace
        let f : ℝ → Qa ℝ (Fin n) [×(q + 1)]→L[ℝ]
            (Qa ℝ (Fin n) →L[ℝ]
              Qa ℝ (Fin n) →L[ℝ] ℝ) :=
          fun s => iteratedFDeriv ℝ (q + 1)
            (((F w).metric s).c7 (e w)) x
        have hcont : Qi
            f (Icc (-tau) 0) := by
          dsimp [f]
          exact u8c
            (uniqueDiffOn_Icc (by linarith : -tau < 0)) (hU w)
            ((F w).smooth.c0S (hU w) (he w))
            (q + 1) hxU
        have hdiff : ∀ s ∈ Ioo (-tau) 0, Qw ℝ
            f s := by
          intro s hs
          dsimp [f]
          exact u8d (F w) (hU w) (he w)
            (by simpa only [interior_Icc] using hs) (q + 1) hxU
        have hbound : ∀ s ∈ Ioo (-tau) 0,
            ‖deriv f s‖ ≤ C + C * ‖f s‖ := by
          intro s hs
          dsimp [f]
          have cHQ := Ioo_subset_Icc_self hs
          have h := aoC (F w) (hU w) (he w) (hi w)
            (by simpa only [interior_Icc] using hs) hxU
            (fun v => (jBc s cHQ x hx v).1)
            (fun v => (jBc s cHQ x hx v).2)
            (fun d hd => u8b d hd s hs x hx)
            (fun d hd hdq => (hw s cHQ x hx d hdq).trans
              ((le_max_left B 1).trans (by
                simpa only [pow_one] using pow_le_pow_right₀ hA hd)))
          simpa only [mul_add, mul_one] using h
        have a85 := u8e (f := f) kB.le
          hcont hdiff hC hC (hw0 x hx) hbound ht
        exact a85.trans (le_max_right B E)
      · exact (hw t ht x hx j (by omega)).trans (le_max_left B E)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
theorem jBb (g : RiemannianMetric n M)
    (h : RiemannianMetric n N) {e : M → N} {q x : M} {a b : ℝ}
    (hx : x ∈ (extChartAt (𝓡 n) q).source)
    (he : Qt (𝓡 n) (𝓡 n) e x)
    (hcoeff : ∀ u : Qa ℝ (Fin n),
      a * g.c7 (extChartAt (𝓡 n) q).symm
        ((extChartAt (𝓡 n) q) x) u u ≤
        h.c7 (e ∘ (extChartAt (𝓡 n) q).symm)
          ((extChartAt (𝓡 n) q) x) u u ∧
      h.c7 (e ∘ (extChartAt (𝓡 n) q).symm)
        ((extChartAt (𝓡 n) q) x) u u ≤
        b * g.c7 (extChartAt (𝓡 n) q).symm
          ((extChartAt (𝓡 n) q) x) u u) (v : Qb (𝓡 n) x) :
    a * g.inner x v v ≤ h.inner (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x v) ∧
    h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
      (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ b * g.inner x v v := by
  let c := extChartAt (𝓡 n) q
  have hcx : c.symm (c x) = x := c.left_inv hx
  have htarget : c x ∈ c.target := c.map_source hx
  have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm htarget
  obtain ⟨A, hA⟩ := hi
  let u := A.symm v
  have hAv : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) u = v := by
    rw [← hA]
    exact A.apply_symm_apply v
  have hc : Qt (𝓡 n) (𝓡 n) c.symm (c x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds htarget)).mdifferentiableAt (by simp)
  have he' : Qt (𝓡 n) (𝓡 n) e (c.symm (c x)) := hcx.symm ▸ he
  have hbase : g.c7 c.symm (c x) u u = g.inner x v v := by
    change g.inner (c.symm (c x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) u)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) u) = _
    rw [hAv, hcx]
  have hsource : h.c7 (e ∘ c.symm) (c x) u u =
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x v) := by
    change h.inner (e (c.symm (c x)))
      (mfderiv (𝓡 n) (𝓡 n) (e ∘ c.symm) (c x) u)
      (mfderiv (𝓡 n) (𝓡 n) (e ∘ c.symm) (c x) u) = _
    rw [mfderiv_comp (c x) he' hc]
    change h.inner (e (c.symm (c x)))
      (mfderiv (𝓡 n) (𝓡 n) e (c.symm (c x))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) u))
      (mfderiv (𝓡 n) (𝓡 n) e (c.symm (c x))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) u)) = _
    rw [hAv, hcx]
  dsimp only [c] at hbase hsource
  simpa only [hbase, hsource] using hcoeff u
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
structure asG {n : ℕ} {M : ℕ → Type u}
    [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (p : ∀ k, M k) where
  f9 : d5.{0} n
  adP : f9.metric
  base : f9.carrier
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  exhaustion : ℕ → Set f9.carrier
  ae9 : letI := f9.topologicalSpace
    ∀ j, IsOpen (exhaustion j)
  bhm : letI := f9.topologicalSpace
    ∀ j, IsConnected (exhaustion j)
  a1H : ∀ j, base ∈ exhaustion j
  aWt : letI := f9.topologicalSpace
    ∀ j, Qh (closure (exhaustion j))
  bkG : letI := f9.topologicalSpace
    ∀ j, closure (exhaustion j) ⊆ exhaustion (j + 1)
  aR6 : (⋃ j, exhaustion j) = univ
  embedding : ∀ j, f9.carrier → M (subsequence j)
  bCJ : letI := f9.topologicalSpace
    ∀ j, Topology.IsOpenEmbedding (fun x : exhaustion j => embedding j x)
  aRj : letI := f9.topologicalSpace
    letI := f9.chartedSpace
    ∀ j, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (embedding j) (exhaustion j)
  ay7 : ∀ j, embedding j base = p (subsequence j)
  cRq : letI := f9.topologicalSpace
    letI := f9.chartedSpace
    letI := f9.isManifold
    ∀ q m K, Qh K → K ⊆ (extChartAt (𝓡 n) q).target →
      TendstoUniformlyOn
        (fun j => iteratedFDeriv ℝ m ((g (subsequence j)).c7
          (embedding j ∘ (extChartAt (𝓡 n) q).symm)))
        (iteratedFDeriv ℝ m (adP.c7
          (extChartAt (𝓡 n) q).symm)) atTop K
  gxK : ∀ δ : ℝ, 0 < δ → ∃ j : ℕ, ∀ᶠ k in atTop,
    j ≤ k ∧ aYY (g (subsequence k)) (p (subsequence k)) δ ⊆
      embedding k '' exhaustion j
noncomputable def asG.reindex
    {n : ℕ} {M : ℕ → Type u} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (G : asG (fun k => g (φ k)) (fun k => p (φ k))) :
    asG g p where
  f9 := G.f9
  adP := G.adP
  base := G.base
  subsequence := φ ∘ G.subsequence
  ahP := hφ.comp G.ahP
  exhaustion := G.exhaustion
  ae9 := G.ae9
  bhm := G.bhm
  a1H := G.a1H
  aWt := G.aWt
  bkG := G.bkG
  aR6 := G.aR6
  embedding := G.embedding
  bCJ := G.bCJ
  aRj := G.aRj
  ay7 := G.ay7
  cRq := G.cRq
  gxK := G.gxK
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
theorem u83
    (n : ℕ) {K δ r₀ κ : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hκ : 0 < κ) :
    ∃ R ρ : ℝ, 0 < ρ ∧ 2 * ρ < R ∧ R < δ ∧
      ∀ (M : Type u) [Qc M] [Qs M] [Qx M]
        [T3Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g) (p : M),
      (∀ x ∈ aYY g p (2 * δ), D.iQ x ≤ K) →
      (∀ s : ℝ, 0 < s → s ≤ r₀ → ∀ q ∈ aYY g p s,
        (∀ x ∈ g.ball q s, |D.iQ x| ≤ s⁻¹ ^ 2) →
        ENNReal.ofReal (κ * s ^ n) ≤ g.e6 (g.ball q s)) →
      ∀ q ∈ aYY g p (4 * δ),
        ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
        ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
          Φ.source = Metric.ball 0 R ∧ Φ.target = g.ball q R ∧ Φ 0 = q ∧
          (∀ v w, g.c7 (extChartAt (𝓡 n) q).symm
            (extChartAt (𝓡 n) q q) (L v) (L w) = inner ℝ v w) ∧
          HasFDerivAt (fun w => extChartAt (𝓡 n) q (Φ w)) L.toContinuousLinearMap 0 ∧
          (∀ w ∈ Metric.ball 0 R,
            g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 R}) ∧
          (∀ w ∈ Metric.ball 0 R, g.edist q (Φ w) = ENNReal.ofReal ‖w‖) ∧
          (∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ w,
            (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 Φ x w w ∧
              g.c7 Φ x w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2) ∧
          Φ.target ⊆ aYY g p (2 * δ) := by
  have ePc : 0 < K + 1 := by linarith
  let a := min (δ / 4) (min r₀ (K + 1)⁻¹) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ham : a ≤ min (δ / 4) (min r₀ (K + 1)⁻¹) := half_le_self (by positivity)
  have haδ : a ≤ δ / 4 := ham.trans (min_le_left _ _)
  have u9e : a ≤ r₀ := ham.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haK : a ≤ (K + 1)⁻¹ := ham.trans ((min_le_right _ _).trans (min_le_right _ _))
  have idW : K + 1 ≤ a⁻¹ := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr ePc) ha).mpr haK
  have bKL : K ≤ a⁻¹ ^ 2 :=
    (show K ≤ (K + 1) ^ 2 by nlinarith only [hK, sq_nonneg K]).trans
      (pow_le_pow_left₀ ePc.le idW 2)
  let v := κ * a ^ n
  have hv : 0 < v := by dsimp [v]; positivity
  let R := RiemannianMetric.bz2 n K a v
  have hR : 0 < R := RiemannianMetric.dyU n K ha v
  have hRa : R < a := RiemannianMetric.dOe n K ha v
  obtain ⟨ρ, hρ, hρR, cQ⟩ :=
    RiemannianMetric.fa7 hR K
  refine ⟨R, ρ, hρ, hρR, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ g D p kq ark q hq
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcompact : Qh (closure (g.ball q (3 * a))) :=
    jBq g p (4 * δ) hq (3 * a) (by linarith)
  have hsub : g.ball q (3 * a) ⊆ aYY g p (2 * δ) :=
    jBp g hq (by positivity) (by linarith)
  have z9 : ∀ x ∈ g.ball q a,
      ENNReal.ofReal v ≤ g.e6 (g.ball x a) := by
    intro x hx
    apply ark a ha u9e x
      (jBp g hq ha (by linarith : a + a ≤ 4 * δ) hx)
    intro y hy
    have hyq : y ∈ g.ball q (3 * a) :=
      idK g ha.le ha.le hx (by linarith) hy
    rw [abs_of_nonneg (show 0 ≤ D.iQ y from Real.sqrt_nonneg _)]
    exact (kq y (hsub hyq)).trans bKL
  have aV6 : q ∈ g.ball q a := by
    change g.edist q q < ENNReal.ofReal a
    rw [show g.edist q q = 0 from Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr ha
  obtain ⟨L, Φ, hsource, htarget, hzero, hL, hderiv, ow, hdist, hcoeff⟩ :=
    llu g D q hn hK ha hv ha
      (show a + 2 * a ≤ 3 * a by linarith) rfl hρR cQ hcompact
      (fun x hx => kq x (hsub hx)) z9 q aV6
  refine ⟨L, Φ, hsource, htarget, hzero, hL, hderiv, ow, hdist, hcoeff, ?_⟩
  rw [htarget]
  exact jBp g hq hR (by linarith)
end PoincareMT.nF
end
section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff Bundle
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} [Qc M]
    [Qs M] [Qx M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem u8K
    (g : RiemannianMetric n M) (p : M) (δ : ℝ) {r v V : ℝ}
    (hr : 0 < r) (hv : 0 < v) (hV : 0 ≤ V)
    (j4 : g.e6 univ ≤ ENNReal.ofReal V)
    (jG : ∀ q ∈ aYY g p δ,
      ENNReal.ofReal v ≤ g.e6 (g.ball q (r / 2))) :
    ∃ C : Finset M, (↑C : Set M) ⊆ aYY g p δ ∧
      C.card ≤ ⌈V / v⌉₊ ∧
      (↑C : Set M).Pairwise (fun x y => ENNReal.ofReal r ≤ g.edist x y) ∧
      aYY g p δ ⊆ ⋃ q ∈ C, g.ball q r := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hball (q : M) (s : ℝ) : Metric.eball q (ENNReal.ofReal s) = g.ball q s := by
    ext y
    change g.edist y q < ENNReal.ofReal s ↔ g.edist q y < ENNReal.ofReal s
    rw [show g.edist y q = g.edist q y from Manifold.riemannianEDist_comm]
  have hfinite : g.e6 univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top j4
  have hreal : (g.e6 univ).toReal ≤ V := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top j4).trans_eq
      (ENNReal.toReal_ofReal hV)
  obtain ⟨C, hC, hcard, hsep, hcover⟩ :=
    Poincare.jno (aYY g p δ)
      (ENNReal.ofReal_pos.mpr hr) ⌈V / v⌉₊ (by
        intro C hC hsep
        have hbound := Poincare.MeasureTheory.lly
          g.e6 C (r := ENNReal.ofReal (r / 2)) (U := univ) hv hfinite
          (by
            intro x hx y hy hxy
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show r / 2 + r / 2 = r by ring]
            exact hsep hx hy hxy)
          (fun _ _ => subset_univ _) (by
            intro q hq
            rw [hball]
            exact jG q (hC hq))
        exact_mod_cast (hbound.trans (div_le_div_of_nonneg_right hreal hv.le)).trans
          (Nat.le_ceil (V / v)))
  refine ⟨C, hC, hcard, hsep, ?_⟩
  intro x hx
  obtain ⟨q, hq, hxq⟩ := hcover x hx
  refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
  change g.edist q x < ENNReal.ofReal r
  change g.edist x q < ENNReal.ofReal r at hxq
  simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hxq
end PoincareMT.nF
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qs M] [Qx M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem fOs (N : nJ g) : Disjoint N.core N.j9.carrier := by
  apply disjoint_left.mpr
  intro x hxC hxE
  have hxY : x ∈ N.vQ :=
    interior_subset (N.ar6 ▸ hxC)
  exact (N.al8 ▸ hxY).2 hxE
omit [T2Space M] in
private theorem oSe (N : nJ g)
    {a b : ℝ} (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹)
    (hzero : 0 ∉ Ioo a b) :
    N.tZ.region a b ⊆ N.core ∨
      N.tZ.region a b ⊆ N.j9.carrier := by
  have hconn := N.tZ.dRx
    (by simpa only [N.aA0] using ha)
    (by simpa only [N.aA0] using hb)
  have ln7 : IsOpen N.core := by
    rw [N.ar6]
    exact isOpen_interior
  apply hconn.subset_or_subset ln7 N.j9.rO N.fOs
  intro x hx
  have hxS : x ∉ N.aa4 := by
    intro hxS
    have hz := (N.tZ.bqW hx.1).mp
      (N.ar5 ▸ hxS)
    exact hzero (by simpa only [mem_Ioo, hz] using hx.2)
  by_cases hxY : x ∈ N.vQ
  · left
    rw [N.ar6]
    exact (mem_interior_iff_notMem_frontier hxY).mpr
      (fun hxf => hxS (N.aFw ▸ hxf))
  · right
    by_contra hxE
    apply hxY
    rw [N.al8]
    exact ⟨N.aEz hx.1, hxE⟩
theorem veU (N : nJ g)
    {a b : ℝ} (ha : -N.epsilon⁻¹ ≤ a) (ha0 : a < 0)
    (hb0 : 0 < b) (hb : b ≤ N.epsilon⁻¹) :
    IsPreconnected (N.tZ.region a b ∩ N.j9.carrier) := by
  have oQ : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hm := oSe N ha oQ.le (by simp)
  have hp := oSe N (le_of_lt (neg_neg_of_pos oQ)) hb
    (by simp)
  have veY : IsPreconnected (N.tZ.region a 0) :=
    N.tZ.dRx
      (by simpa only [N.aA0] using ha)
      (by simpa only [N.aA0] using oQ.le)
  have eth : IsPreconnected (N.tZ.region 0 b) :=
    N.tZ.dRx
      (by simpa only [N.aA0] using (neg_neg_of_pos oQ).le)
      (by simpa only [N.aA0] using hb)
  have aqU {x : M} (hx : x ∈ N.tZ.region a b) :
      x ∈ N.tZ.region a 0 ∨ x ∈ N.aa4 ∨
        x ∈ N.tZ.region 0 b := by
    rw [N.tZ.veZ ha0 hb0] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (N.ar5.symm ▸ hx))
    · exact Or.inr (Or.inr hx)
  have hmB : N.tZ.region a 0 ⊆ N.tZ.region a b := by
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans hb0⟩
  have hpB : N.tZ.region 0 b ⊆ N.tZ.region a b := by
    intro x hx
    exact ⟨hx.1, ha0.trans hx.2.1, hx.2.2⟩
  rcases hm with hm | hm <;> rcases hp with hp | hp
  · have bSz : N.tZ.region a b ∩ N.j9.carrier = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxB, hxE⟩
      rcases aqU hxB with hxm | hxS | hxp
      · exact disjoint_left.mp N.fOs (hm hxm) hxE
      · exact disjoint_left.mp N.gyk hxS hxE
      · exact disjoint_left.mp N.fOs (hp hxp) hxE
    rw [bSz]
    exact isPreconnected_empty
  · have hEq : N.tZ.region a b ∩ N.j9.carrier =
        N.tZ.region 0 b := by
      ext x
      constructor
      · rintro ⟨hxB, hxE⟩
        rcases aqU hxB with hxm | hxS | hxp
        · exact False.elim (disjoint_left.mp N.fOs (hm hxm) hxE)
        · exact False.elim (disjoint_left.mp N.gyk hxS hxE)
        · exact hxp
      · intro hx
        exact ⟨hpB hx, hp hx⟩
    rw [hEq]
    exact eth
  · have hEq : N.tZ.region a b ∩ N.j9.carrier =
        N.tZ.region a 0 := by
      ext x
      constructor
      · rintro ⟨hxB, hxE⟩
        rcases aqU hxB with hxm | hxS | hxp
        · exact hxm
        · exact False.elim (disjoint_left.mp N.gyk hxS hxE)
        · exact False.elim (disjoint_left.mp N.fOs (hp hxp) hxE)
      · intro hx
        exact ⟨hmB hx, hm hx⟩
    rw [hEq]
    exact veY
  · have hzS : N.tZ.center ∈ N.aa4 :=
      N.ar5.symm ▸ N.tZ.aay
    have hzB := N.tZ.etg ha0 hb0
      N.tZ.aay
    have bxJ : N.tZ.center ∈ closure N.core :=
      N.ve0 ▸ N.ln8 hzS
    obtain ⟨x, hxB, hxC⟩ := mem_closure_iff.mp bxJ
      (N.tZ.region a b) (N.tZ.aKS a b) hzB
    rcases aqU hxB with hxm | hxS | hxp
    · exact False.elim (disjoint_left.mp N.fOs hxC (hm hxm))
    · have hxf : x ∈ frontier N.vQ := N.aFw.symm ▸ hxS
      exact False.elim (hxf.2 (N.ar6 ▸ hxC))
    · exact False.elim (disjoint_left.mp N.fOs hxC (hp hxp))
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qs M] [Qx M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem veV (N : nJ g) {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    Qh (closure (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b)) ∧
      closure (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b) ⊆ N.carrier := by
  have oQ : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  obtain ⟨W, hW, hYW, _, hWc, hWV⟩ :=
    N.ve1 (a := 0) (b := 0) (neg_neg_of_pos oQ) oQ
  have cW : frontier W ⊆ N.j9.carrier := by
    intro x hx
    have hxV := hWV (frontier_subset_closure hx)
    have ve2 : x ∉ W := (hW.frontier_eq ▸ hx).2
    by_contra hxE
    have hxY : x ∈ N.vQ := by
      rw [N.al8]
      exact ⟨hxV, hxE⟩
    exact ve2 (hYW hxY)
  have hfc : Qh (frontier W) :=
    hWc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfcont : Qi (fun x => (N.j9.dD x).2)
      (frontier W) :=
    (continuous_snd.comp_continuousOn
      N.j9.afX.continuousOn).mono cW
  have an1 : ∀ x ∈ frontier W, -N.epsilon⁻¹ <
      (N.j9.dD x).2 := by
    intro x hx
    simpa only [N.afa] using
      (N.j9.aa3 x (cW hx)).2.1
  obtain ⟨m, hm, hmin⟩ := hfc.exists_forall_le' hfcont an1
  obtain ⟨c, hc, hcm⟩ := exists_between (lt_min hm hb)
  have ln9 : c < m := hcm.trans_le (min_le_left _ _)
  have hcb : c < b := hcm.trans_le (min_le_right _ _)
  have hconn : IsPreconnected (N.j9.region (-N.epsilon⁻¹) c) :=
    N.j9.dRx (by simp only [N.afa, le_refl])
      (by simpa only [N.afa] using (hcb.trans hb').le)
  have hS : N.tZ.center ∈ N.aa4 :=
    N.ar5.symm ▸ N.tZ.aay
  obtain ⟨y, hyW, hyR⟩ := mem_closure_iff.mp
    (N.oSb hc hS) W hW
    (hYW (N.ln8 hS))
  have hinner : N.j9.region (-N.epsilon⁻¹) c ⊆ W := by
    apply hconn.subset_of_closure_inter_subset hW ⟨y, hyR, hyW⟩
    intro x hx
    by_contra hxW
    have hxf : x ∈ frontier W := hW.frontier_eq.symm ▸ ⟨hx.1, hxW⟩
    exact (not_lt_of_ge (hmin x hxf)) (hx.2.2.2.trans ln9)
  let T : Set M := N.j9.cO '' (univ ×ˢ Icc c b)
  have hTc : Qh T := N.j9.cIn
    (by simpa only [N.afa] using hc)
    (by simpa only [N.afa] using hb')
  have hTV : T ⊆ N.carrier :=
    (N.j9.ctQ
      (by simpa only [N.afa] using hc)
      (by simpa only [N.afa] using hb')).trans N.aoh
  have j8 : N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b ⊆ closure W ∪ T := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (subset_closure (hYW hx))
    · by_cases hxc : (N.j9.dD x).2 < c
      · exact Or.inl (subset_closure (hinner ⟨hx.1, hx.2.1, hxc⟩))
      · exact Or.inr ⟨N.j9.dD x,
          ⟨mem_univ _, le_of_not_gt hxc, hx.2.2.le⟩,
          N.j9.aif hx.1⟩
  have hcl := closure_minimal j8 (hWc.union hTc).isClosed
  exact ⟨(hWc.union hTc).of_isClosed_subset isClosed_closure hcl,
    hcl.trans (union_subset hWV hTV)⟩
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set
namespace PoincareMT.Proofs.nF.aUz
theorem cIp {epsilon eta : ℝ} (hepsilon : 0 < epsilon)
    (h : epsilon ≤ eta) : Ioo (-eta⁻¹) eta⁻¹ ⊆ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
  have hinv : eta⁻¹ ≤ epsilon⁻¹ := inv_anti₀ hepsilon h
  intro s hs
  exact ⟨(neg_le_neg hinv).trans_lt hs.1, hs.2.trans_le hinv⟩
theorem ifl {epsilon eta : ℝ} (hepsilon : 0 < epsilon)
    (h : epsilon ≤ eta) : ⌊eta⁻¹⌋₊ ≤ ⌊epsilon⁻¹⌋₊ :=
  Nat.floor_mono (inv_anti₀ hepsilon h)
end PoincareMT.Proofs.nF.aUz
namespace PoincareMT
open Proofs.nF.aUz
theorem akJ.fOw {epsilon eta : ℝ}
    {B : abl} (hB : akJ epsilon B)
    (hepsilon : 0 < epsilon) (h : epsilon ≤ eta) :
    akJ eta B := by
  intro q a b
  apply (hB q a b).mono
  exact Set.prod_mono_right (cIp hepsilon h)
theorem acF.fOw {epsilon eta u : ℝ}
    {B : abl} (hB : acF epsilon u B)
    (hepsilon : 0 < epsilon) (h : epsilon ≤ eta) (hu : u < 1) :
    acF eta u B := by
  rcases hB with ⟨hsmooth, bound, hbound, nQ⟩
  refine ⟨hsmooth.fOw hepsilon h, bound,
    hbound.trans_le (sq_le_sq₀ hepsilon.le (hepsilon.le.trans h) |>.mpr h), ?_⟩
  intro z hz
  exact (dbl hu B
    (ifl hepsilon h) z).trans (nQ z (cIp hepsilon h hz))
theorem jCH {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (jh : epsilon < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (u : ℝ), u < 1 →
      ∀ (B C : abl), acF epsilon u C →
        akJ eta B →
        (∀ z : e8, z.2 ∈ Ioo (-eta⁻¹) eta⁻¹ →
          fOy u B C ⌊eta⁻¹⌋₊ z ≤ delta) →
        acF eta u B := by
  have aek : epsilon ^ 2 < eta ^ 2 :=
    (sq_lt_sq₀ hepsilon.le (hepsilon.trans jh).le).mpr jh
  obtain ⟨theta, lX, o8⟩ := exists_pos_mul_lt (sub_pos.mpr aek) (epsilon ^ 2)
  have b0R : 0 < eta ^ 2 - (1 + theta) * epsilon ^ 2 := by nlinarith
  obtain ⟨delta, hdelta, aed⟩ := exists_pos_mul_lt b0R (1 + theta⁻¹)
  refine ⟨delta, hdelta, ?_⟩
  intro u hu B C hC hB ifm
  rcases hC with ⟨_, bound, hbound, nQ⟩
  refine ⟨hB, (1 + theta) * bound + (1 + theta⁻¹) * delta, ?_, ?_⟩
  · have aqO := mul_lt_mul_of_pos_left hbound (show 0 < 1 + theta by linarith)
    linarith
  · intro z hz
    apply (vfr hu B C ⌊eta⁻¹⌋₊ z lX).trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact (dbl hu C
        (ifl hepsilon jh.le) z).trans
        (nQ z (cIp hepsilon jh.le hz))
    · exact mul_le_mul_of_nonneg_left (ifm z hz) (by positivity)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
open bvM
theorem vfA
    {u : ℝ} (hu : u < 1) (B : abl) (z : e8)
    {k m : ℕ} (hk : k ≤ m) (a : Fin (2 + k) → Fin 3) :
    (abt u
      (chartAt (Qa ℝ (Fin 2)) z.1) B k (0, z.2) a) ^ 2 ≤
      ah1 u B m z / cAN u a := by
  classical
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let T := abt u c B k (0, z.2)
  have horder : akP u c (0, z.2) T ≤
      ah1 u B m z := by
    have h := Finset.single_le_sum
      (f := fun j => akP u c (c z.1, z.2)
        (abt u c B j (c z.1, z.2)))
      (fun j _ => cl6 hu z _)
      (Finset.mem_range.mpr (by omega : k < m + 1))
    simpa only [c, T, ah1, aLa] using h
  have aek : cAN u a * T a ^ 2 ≤
      akP u c (0, z.2) T := by
    have h := fOx hu z T
    rw [aLa] at h
    rw [h]
    exact Finset.single_le_sum
      (fun b _ => mul_nonneg (ePD hu b).le
        (sq_nonneg _)) (Finset.mem_univ a)
  apply (le_div_iff₀ (ePD hu a)).mpr
  simpa only [mul_comm] using aek.trans horder
theorem vfB
    {u : ℝ} (hu : u < 1) (B : abl) (z : e8)
    {k m : ℕ} (hk : k ≤ m) (a : Fin (2 + k) → Fin 3)
    (yJ : ah1 u B m z ≤ 1) :
    |abt u
      (chartAt (Qa ℝ (Fin 2)) z.1) B k (0, z.2) a| ≤
      Real.sqrt (1 / cAN u a) := by
  have hw := ePD hu a
  have hsq := (vfA hu B z hk a).trans
    (div_le_div_of_nonneg_right yJ hw.le)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 1 / cAN u a)]
  exact hsq
theorem oSr
    {ι : Type*} (m : ℕ) (q : ι → aZ) (s : ι → ℝ)
    (B : ι → abl)
    (yJ : ∀ i, ah1 0 (B i) m (q i, s i) ≤ 1)
    {k : ℕ} (hk : k ≤ m) (a : Fin (2 + k) → Fin 3) :
    akd 0 (fun i p => abt 0
      (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k p a)
      (fun i => (0, s i)) := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  refine ⟨Real.sqrt (1 / cAN 0 a), fun i => ?_⟩
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    vfB (by norm_num : (0 : ℝ) < 1)
      (B i) (q i, s i) hk a (yJ i)
end PoincareMT.Proofs.nF.aUz
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT.Proofs.nF.aUz
theorem lok :
    Qp ℝ ∞ bkL := by
  unfold bkL
  exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
    (fun _ => by positivity)
theorem oSt (x : Qa ℝ (Fin 2)) :
    HasFDerivAt bkL
      ((-64 / (‖x‖ ^ 2 + 4) ^ 3) • innerSL ℝ x) x := by
  have hd : ‖x‖ ^ 2 + 4 ≠ 0 := by positivity
  have hsq : HasFDerivAt (fun y : Qa ℝ (Fin 2) => ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hi := (hasFDerivAt_inv hd).comp x (hsq.add_const 4)
  convert! (hi.pow 2).const_mul (16 : ℝ) using 1
  · funext y
    simp [bkL, div_eq_mul_inv, inv_pow]
  · ext h
    simp [innerSL_apply_apply, nsmul_eq_mul]
    field_simp [hd]
    ring
theorem vfL (p h : n6) :
    fderiv ℝ (fun y : n6 => bkL y.1) p h =
      (-64 / (‖p.1‖ ^ 2 + 4) ^ 3) * inner ℝ p.1 h.1 := by
  have hh := ((oSt p.1).comp p
    (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ).hasFDerivAt).fderiv
  exact congrArg (fun L : n6 →L[ℝ] ℝ => L h) hh
theorem vfC {u : ℝ} (hu : u < 1)
    (q : aZ) (p : n6) :
    (ab6 u (chartAt (Qa ℝ (Fin 2)) q) p)⁻¹ =
      Matrix.diagonal ![(2 * (1-u) * bkL p.1)⁻¹,
        (2 * (1-u) * bkL p.1)⁻¹, 1] := by
  rw [fOv]
  have hnonzero : 2 * (1-u) * bkL p.1 ≠ 0 := by
    have hpos := oSq p.1
    positivity
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst b
    fin_cases a
    · change (2 * (1-u) * bkL p.1) *
        (2 * (1-u) * bkL p.1)⁻¹ = 1
      exact mul_inv_cancel₀ hnonzero
    · change (2 * (1-u) * bkL p.1) *
        (2 * (1-u) * bkL p.1)⁻¹ = 1
      exact mul_inv_cancel₀ hnonzero
    · norm_num [Matrix.diagonal]
  · simp [Matrix.diagonal, hab]
theorem vfD (u : ℝ) (q : aZ)
    (p h : n6) (a b : Fin 3) :
    fderiv ℝ (fun y => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) y a b) p h =
      if a = b ∧ a ≠ 2 then
        (-128 * (1-u) / (‖p.1‖ ^ 2 + 4) ^ 3) * inner ℝ p.1 h.1
      else 0 := by
  have hd : Qw ℝ
      (fun y : n6 => bkL y.1) p :=
    (lok.comp contDiff_fst).contDiffAt.differentiableAt (by simp)
  simp_rw [fOv]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.diagonal, fderiv_const_mul hd, vfL] <;>
    ring
end PoincareMT.Proofs.nF.aUz
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
theorem vaL :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qc M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qs M] [Qx M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin 3,
      ‖iteratedFDeriv ℝ r (fun p =>
        vh N.azh
          (chartAt (Qa ℝ (Fin 2)) q) p i j -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j)
        (0, s)‖ ≤ C * N.epsilon := by
  obtain ⟨C₂, hC₂, kJ⟩ :=
    vaM.{u}
  refine ⟨4 + 24 + 9 * C₂, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g N q s hs r hr i j
  have hε := N.epsilon_pos
  let c := chartAt (Qa ℝ (Fin 2)) q
  let E := fun p => vh N.azh c p i j -
    ab6 0 c p i j
  have hN : Ql ℝ ∞ (fun p =>
      vh N.azh c p i j) (0, s) := by
    apply (N.esV.1 q i j).contDiffAt
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩
  have hE : Ql ℝ ∞ E (0, s) :=
    hN.sub (a22 0 q i j).contDiffAt
  have hzero : ‖iteratedFDeriv ℝ 0 E (0, s)‖ ≤ 4 * N.epsilon := by
    rw [norm_iteratedFDeriv_zero]
    have h := N.lmg q hs
      (k := 0) (Nat.zero_le _) ![i, j]
    norm_num only [Nat.add_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    exact h
  have id3 (k : Fin 3) :
      ‖fderiv ℝ E (0, s) (oK k)‖ ≤ 8 * N.epsilon := by
    dsimp only [E]
    rw [fderiv_fun_sub (hN.differentiableAt (by simp))
      ((a22 0 q i j).differentiable (by simp) (0, s)),
      esW, sub_zero]
    exact N.jBF q hs k i j
  have hone : ‖iteratedFDeriv ℝ 1 E (0, s)‖ ≤ 24 * N.epsilon := by
    rw [norm_iteratedFDeriv_one]
    have h := cAB (fderiv ℝ E (0, s))
      (show 0 ≤ 8 * N.epsilon by positivity) id3
    nlinarith
  have hEd : Qw ℝ (fderiv ℝ E) (0, s) :=
    (hE.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have id4 (k l : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, s) (oK k)
        (oK l)‖ ≤ C₂ * N.epsilon := by
    have h := kJ N q hs ![k, l, i, j]
    change |fderiv ℝ (fun p => fderiv ℝ E p
      (oK l)) (0, s) (oK k)| ≤
        C₂ * N.epsilon at h
    rw [fderiv_clm_apply hEd (differentiableAt_const _)] at h
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, Real.norm_eq_abs] using h
  have id5 (k : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, s) (oK k)‖ ≤
        3 * (C₂ * N.epsilon) :=
    cAB _ (by positivity) (id4 k)
  have htwo : ‖iteratedFDeriv ℝ 2 E (0, s)‖ ≤ 9 * C₂ * N.epsilon := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    have h := cAB
      (fderiv ℝ (fderiv ℝ E) (0, s))
      (show 0 ≤ 3 * (C₂ * N.epsilon) by positivity) id5
    nlinarith
  change ‖iteratedFDeriv ℝ r E (0, s)‖ ≤ _
  interval_cases r <;> nlinarith
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem vbr (f : aZ → ℝ)
    (hf : Qn (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun q => N.cO (q, f q)) :=
  N.aMz.jBL N.acz
    N.afX (RiemannianMetric.alu 2) f hf
      (fun q => ⟨mem_univ q, hdom q⟩)
theorem jBI (f₀ f₁ : aZ → ℝ)
    (hf₀ : Qn (𝓡 2) 𝓘(ℝ, ℝ) ∞ f₀)
    (hf₁ : Qn (𝓡 2) 𝓘(ℝ, ℝ) ∞ f₁)
    (h₀ : ∀ q, f₀ q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h₁ : ∀ q, f₁ q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    at2 N.carrier
      (range (fun q => N.cO (q, f₀ q)))
      (range (fun q => N.cO (q, f₁ q))) := by
  let height := fun (z : ℝ × aZ) => (1 - z.1) * f₀ z.2 + z.1 * f₁ z.2
  have hsmooth : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ height :=
    ((contMDiff_const.sub contMDiff_fst).mul (hf₀.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hf₁.comp contMDiff_snd))
  have ju (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (q : aZ) :
      height (t, q) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact convex_Ioo _ _ (h₀ q) (h₁ q) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨fun z => N.cO (z.2, height z), ?_, ?_, ?_, ?_⟩
  · exact N.acz.comp
      (contMDiff_snd.prodMk hsmooth).contMDiffOn
      (fun z hz => ⟨mem_univ _, ju z.1 hz.1 z.2⟩)
  · intro t ht
    refine ⟨N.vbr (fun q => height (t, q))
      (((contMDiff_const.sub contMDiff_const).mul hf₀).add
        (contMDiff_const.mul hf₁)) (ju t ht), ?_⟩
    rintro x ⟨q, rfl⟩
    exact N.acj ⟨mem_univ _, ju t ht q⟩
  · simp only [height, sub_zero, one_mul, zero_mul, add_zero]
  · simp only [height, sub_self, zero_mul, one_mul, zero_add]
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qs M] [Qx M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem ePm (N : d9 g)
    (hsep : N.IsSeparating) (a b : M)
    (ha : a ∈ N.region (-N.epsilon⁻¹) 0)
    (hb : b ∈ N.region 0 N.epsilon⁻¹) :
    ∃ H : M → ℝ,
      Ja H ∧
      (∀ x ∈ N.carrier, H x = (N.dD x).2) ∧
      (∀ x ∈ connectedComponentIn N.lKᶜ a \ N.carrier,
        H x = -N.epsilon⁻¹) ∧
      (∀ x ∈ connectedComponentIn N.lKᶜ b \ N.carrier,
        H x = N.epsilon⁻¹) ∧
      (∀ x, x ∉ connectedComponent N.center → H x = 0) ∧
      (∀ x y : M,
        ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
          |H x - H y|) ≤ g.edist x y) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  let A := connectedComponentIn N.lKᶜ a
  let B := connectedComponentIn N.lKᶜ b
  obtain ⟨a₀, b₀, _, _, hn, hp, hne, _, _, hcover⟩ :=
    N.es2 hsep
  have heA := connectedComponentIn_eq (hn ha)
  have heB := connectedComponentIn_eq (hp hb)
  simp only [heA, heB] at hn hp hne hcover
  change N.region (-N.epsilon⁻¹) 0 ⊆ A at hn
  change N.region 0 N.epsilon⁻¹ ⊆ B at hp
  change A ≠ B at hne
  change A ∪ N.lK ∪ B = connectedComponent N.center at hcover
  have hAB {x : M} (hxA : x ∈ A) (hxB : x ∈ B) : False :=
    hne ((connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm)
  have hAS : A ⊆ N.lKᶜ := connectedComponentIn_subset _ _
  have hBS : B ⊆ N.lKᶜ := connectedComponentIn_subset _ _
  have hAK : A ⊆ connectedComponent N.center := by
    intro x hx
    exact hcover ▸ Or.inl (Or.inl hx)
  have hBK : B ⊆ connectedComponent N.center := by
    intro x hx
    exact hcover ▸ Or.inr hx
  have hAopen : IsOpen A := N.cl2.isOpen_compl.connectedComponentIn
  have hBopen : IsOpen B := N.cl2.isOpen_compl.connectedComponentIn
  have abH {x : M} (hx : x ∈ N.carrier) (hxA : x ∈ A) :
      (N.dD x).2 < 0 := by
    rcases lt_trichotomy (N.dD x).2 0 with h | h | h
    · exact h
    · exact False.elim (hAS hxA ((N.aDr x).mpr ⟨hx, h⟩))
    · exact False.elim (hAB hxA (hp ⟨hx, h, (N.aa3 x hx).2.2⟩))
  have mo {x : M} (hx : x ∈ N.carrier) (hxB : x ∈ B) :
      0 < (N.dD x).2 := by
    rcases lt_trichotomy (N.dD x).2 0 with h | h | h
    · exact False.elim (hAB (hn ⟨hx, (N.aa3 x hx).2.1, h⟩) hxB)
    · exact False.elim (hBS hxB ((N.aDr x).mpr ⟨hx, h⟩))
    · exact h
  let H : M → ℝ := fun x => if x ∈ N.carrier then (N.dD x).2
    else if x ∈ A then -N.epsilon⁻¹ else if x ∈ B then N.epsilon⁻¹ else 0
  have cAH {x : M} (hx : x ∉ connectedComponent N.center) : H x = 0 := by
    simp only [H, if_neg (fun hc => hx (N.a86 hc)),
      if_neg (fun h => hx (hAK h)), if_neg (fun h => hx (hBK h))]
  let c := N.scale * Real.sqrt (1 - N.epsilon)
  have hc : 0 < c :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have akM (δ : ℝ) (hδ : 0 < δ) :
      ∃ G : M → ℝ, Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧
        (∀ x, |G x - H x| < δ) ∧
        (∀ x v, |mvfderiv (𝓡 3) G x v| ≤ (1 / c) * g.cV x v) := by
    obtain ⟨p, q, χ, hpL, hp0, hq0, hqL, hχ, hleft, hright, hderiv, lZ⟩ :=
      Real.vcb hL hδ
    let G : M → ℝ := fun x => if x ∈ N.carrier then χ (N.dD x).2
      else if x ∈ A then χ (-N.epsilon⁻¹) else if x ∈ B then χ N.epsilon⁻¹ else 0
    have anQ {x : M} (hx : x ∉ connectedComponent N.center) : G x = 0 := by
      simp only [G, if_neg (fun hc => hx (N.a86 hc)),
        if_neg (fun h => hx (hAK h)), if_neg (fun h => hx (hBK h))]
    have vcc (x : M) : |G x - H x| < δ := by
      by_cases hx : x ∈ N.carrier
      · simpa only [G, H, if_pos hx] using
          lZ (N.dD x).2 (Ioo_subset_Icc_self (N.aa3 x hx).2)
      · by_cases hxA : x ∈ A
        · simpa only [G, H, if_neg hx, if_pos hxA] using
            lZ (-N.epsilon⁻¹) ⟨le_rfl, by linarith⟩
        · by_cases hxB : x ∈ B
          · simpa only [G, H, if_neg hx, if_neg hxA, if_pos hxB] using
              lZ N.epsilon⁻¹ ⟨by linarith, le_rfl⟩
          · simpa only [G, H, if_neg hx, if_neg hxA, if_neg hxB, sub_self, abs_zero] using hδ
    let C := N.cO '' (univ ×ˢ Icc p q)
    have hC : Qh C := N.aOz hpL hqL
    have hCU : C ⊆ N.carrier := by
      rintro x ⟨z, hz, rfl⟩
      exact N.acj ⟨mem_univ _, hpL.trans_le hz.2.1, hz.2.2.trans_lt hqL⟩
    have jB6 {x : M} (hx : x ∈ N.carrier)
        (hs : (N.dD x).2 ∈ Icc p q) : x ∈ C :=
      ⟨N.dD x, ⟨mem_univ _, hs⟩, N.an7 hx⟩
    have aWl {x : M} (hx : x ∈ N.carrier) :
        G =ᶠ[𝓝 x] fun y => χ (N.dD y).2 := by
      filter_upwards [N.rO.mem_nhds hx] with y hy
      simp only [G, if_pos hy]
    have oQ2 {x : M} (hx : x ∉ N.carrier) :
        ∃ r : ℝ, G =ᶠ[𝓝 x] fun _ => r := by
      have hxC : x ∉ C := fun h => hx (hCU h)
      by_cases hxA : x ∈ A
      · refine ⟨χ (-N.epsilon⁻¹), ?_⟩
        filter_upwards [hAopen.mem_nhds hxA, hC.isClosed.isOpen_compl.mem_nhds hxC]
          with y hyA hyC
        by_cases hy : y ∈ N.carrier
        · have nW : (N.dD y).2 ≤ p := by
            by_contra h
            exact hyC (jB6 hy ⟨(lt_of_not_ge h).le,
              (abH hy hyA).le.trans hq0.le⟩)
          simpa only [G, if_pos hy] using hleft (N.dD y).2 nW
        · simp only [G, if_neg hy, if_pos hyA]
      · by_cases hxB : x ∈ B
        · refine ⟨χ N.epsilon⁻¹, ?_⟩
          filter_upwards [hBopen.mem_nhds hxB, hC.isClosed.isOpen_compl.mem_nhds hxC]
            with y hyB hyC
          have hyA : y ∉ A := fun h => hAB h hyB
          by_cases hy : y ∈ N.carrier
          · have tW : q ≤ (N.dD y).2 := by
              by_contra h
              exact hyC (jB6 hy ⟨hp0.le.trans (mo hy hyB).le,
                (lt_of_not_ge h).le⟩)
            simpa only [G, if_pos hy] using hright (N.dD y).2 tW
          · simp only [G, if_neg hy, if_neg hyA, if_pos hyB]
        · have hxK : x ∉ connectedComponent N.center := by
            intro h
            rcases hcover.symm ▸ h with (h | h) | h
            · exact hxA h
            · exact hx (N.abQ h)
            · exact hxB h
          refine ⟨0, ?_⟩
          filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hxK] with y hy
          exact anQ hy
    have c70 : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := by
      intro x
      by_cases hx : x ∈ N.carrier
      · have mJ := contMDiff_snd.contMDiffAt.comp x
          (N.afX.contMDiffAt (N.rO.mem_nhds hx))
        exact (hχ.contMDiff.contMDiffAt.comp x mJ).congr_of_eventuallyEq (aWl hx)
      · obtain ⟨r, hr⟩ := oQ2 hx
        exact (contMDiffAt_const (c := r)).congr_of_eventuallyEq hr
    refine ⟨G, c70, vcc, ?_⟩
    intro x v
    by_cases hx : x ∈ N.carrier
    · have he : G =ᶠ[𝓝 x] N.boK χ := by
        filter_upwards [N.rO.mem_nhds hx] with y hy
        simp only [G, if_pos hy, N.es1 χ hy]
      have hd : mvfderiv (𝓡 3) G x = mvfderiv (𝓡 3) (N.boK χ) x := by
        unfold mvfderiv
        rw [he.mfderiv_eq, he.eq_of_nhds]
      rw [hd, ← N.connection.aha,
        N.fgU N.connection hχ hx]
      simp only [map_smul, smul_apply, smul_eq_mul, N.connection.aha, abs_mul]
      have hax : |mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v| ≤
          g.cV x v / c :=
        (le_div_iff₀ hc).mpr (by
          simpa only [c, mul_comm] using N.es4 hx v)
      calc
        _ ≤ 1 * (g.cV x v / c) :=
          mul_le_mul (hderiv _) hax (abs_nonneg _) zero_le_one
        _ = _ := by ring
    · obtain ⟨r, hr⟩ := oQ2 hx
      unfold mvfderiv
      rw [hr.mfderiv_eq, hr.eq_of_nhds]
      simp only [mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply, abs_zero]
      exact mul_nonneg (div_nonneg zero_le_one hc.le) (Real.sqrt_nonneg _)
  have hdist (x y : M) : ENNReal.ofReal (c * |H x - H y|) ≤ g.edist x y := by
    by_cases htop : g.edist x y = ⊤
    · rw [htop]
      exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    by_contra hnot
    have o8 : 0 < c * |H x - H y| - (g.edist x y).toReal :=
      sub_pos.mpr (lt_of_not_ge hnot)
    let δ := (c * |H x - H y| - (g.edist x y).toReal) / (4 * c)
    have hδ : 0 < δ := div_pos o8 (mul_pos (by norm_num) hc)
    obtain ⟨G, c70, iJ, oR⟩ := akM δ hδ
    let K : ℝ≥0 := ⟨1 / c, (div_pos zero_lt_one hc).le⟩
    have vcd := g.dxK
      (c70.of_le (by simp)) (K := K) (div_pos zero_lt_one hc) oR x y
    have hK : ENNReal.ofReal (1 / c) = (K : ℝ≥0∞) := by
      change ENNReal.ofReal (K : ℝ) = (K : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    have hbound : ENNReal.ofReal (c * |G x - G y|) ≤ g.edist x y := by
      calc
        _ = ENNReal.ofReal c * EDist.edist (G x) (G y) := by
          rw [ENNReal.ofReal_mul hc.le, edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal c * ((K : ℝ≥0∞) * g.edist x y) :=
          mul_le_mul' le_rfl vcd
        _ = g.edist x y := by
          rw [← hK, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,
            mul_one_div_cancel hc.ne', ENNReal.ofReal_one, one_mul]
    have hreal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hbound
    have hsum : |H x - H y| < |G x - G y| + 2 * δ := by
      have ht := (abs_sub_le (H x) (G x) (H y)).trans
        (add_le_add le_rfl (abs_sub_le (G x) (G y) (H y)))
      rw [abs_sub_comm (H x) (G x)] at ht
      linarith [iJ x, iJ y]
    have c0C : 4 * c * δ = c * |H x - H y| - (g.edist x y).toReal := by
      dsimp only [δ]
      field_simp
    have abK := mul_lt_mul_of_pos_left hsum hc
    nlinarith
  have hcont : Ja H := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qo (Qa ℝ (Fin 3))
        (Qb (𝓡 3) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    let K : ℝ≥0 := ⟨1 / c, (div_pos zero_lt_one hc).le⟩
    have hK : ENNReal.ofReal (1 / c) = (K : ℝ≥0∞) := by
      change ENNReal.ofReal (K : ℝ) = (K : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    have zO : LipschitzWith K H := by
      intro x y
      calc
        EDist.edist (H x) (H y) = ENNReal.ofReal (1 / c) *
            ENNReal.ofReal (c * |H x - H y|) := by
          rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hc.le),
            ← mul_assoc, one_div_mul_cancel hc.ne', one_mul, edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal (1 / c) * g.edist x y := mul_le_mul' le_rfl (hdist x y)
        _ = (K : ℝ≥0∞) * EDist.edist x y := by rw [hK]; rfl
    exact zO.continuous
  refine ⟨H, hcont, ?_, ?_, ?_, ?_, hdist⟩
  · intro x hx
    simp only [H, if_pos hx]
  · intro x hx
    change x ∈ A \ N.carrier at hx
    simp only [H, if_neg hx.2, if_pos hx.1]
  · intro x hx
    change x ∈ B \ N.carrier at hx
    have hxA : x ∉ A := fun h => hAB h hx.1
    simp only [H, if_neg hx.2, if_neg hxA, if_pos hx.1]
  · intro x hx
    exact cAH hx
end PoincareMT.d9
end
section
open scoped BigOperators Topology ContDiff
namespace PoincareMT
theorem va9
    (u : ℝ)
    (c : OpenPartialHomeomorph aZ (Qa ℝ (Fin 2)))
    {r : ℕ} {U : Set n6} (hU : IsOpen U)
    {T T' : n6 → (Fin r → Fin 3) → ℝ}
    (hT : Set.EqOn T T' U) :
    Set.EqOn (awk u c T)
      (awk u c T') U := by
  intro p hp
  funext a
  have hmem : ∀ᶠ x in 𝓝 p, x ∈ U := hU.mem_nhds hp
  have hev : (fun x => T x (fun i => a i.succ)) =ᶠ[𝓝 p]
      (fun x => T' x (fun i => a i.succ)) :=
    hmem.mono fun x hx => congrFun (hT hx) _
  unfold awk
  rw [hev.fderiv_eq, hT hp]
theorem vba
    (q : aZ) (B B' : abl)
    {U : Set n6} (hU : IsOpen U)
    (hcoeff : ∀ p ∈ U, ∀ a b : Fin 3,
      vh B'
          (chartAt (Qa ℝ (Fin 2)) q) p a b =
        bfM a * bfM b *
          vh B
            (chartAt (Qa ℝ (Fin 2)) q)
            (bCM p) a b)
    (k : ℕ) :
    Set.EqOn
      (abt 0
        (chartAt (Qa ℝ (Fin 2)) q) B' k)
      (lmy
        (abt 0
          (chartAt (Qa ℝ (Fin 2)) q) B k)) U := by
  induction k with
  | zero =>
    intro p hp
    funext a
    change vh B' _ p (a 0) (a 1) -
        ab6 0 _ p (a 0) (a 1) =
      bS3 a *
        (vh B _ (bCM p)
            (a 0) (a 1) -
          ab6 0 _ (bCM p) (a 0) (a 1))
    rw [hcoeff p hp, oQr q p]
    have aFt : bS3 a =
        bfM (a 0) * bfM (a 1) :=
      Fin.prod_univ_two _
    rw [aFt]
    ring
  | succ k ih =>
    intro p hp
    funext a
    exact (congrFun (va9 0 _ hU ih hp) a).trans
      (vbb q
        (abt 0 _ B k) p a)
theorem vbc
    (epsilon : ℝ) (B B' : abl)
    (hcoeff : ∀ (q : aZ) (p : n6),
      p ∈ (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
        Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ a b : Fin 3,
        vh B'
            (chartAt (Qa ℝ (Fin 2)) q) p a b =
          bfM a * bfM b *
            vh B
              (chartAt (Qa ℝ (Fin 2)) q)
              (bCM p) a b)
    (order : ℕ) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ah1 0 B' order z =
      ah1 0 B order (z.1, -z.2) := by
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  have hp : p ∈ c.target ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨mem_chart_target _ _, hz⟩
  change (∑ k ∈ Finset.range (order + 1),
      akP 0 c p
        (abt 0 c B' k p)) =
    ∑ k ∈ Finset.range (order + 1),
      akP 0 c (bCM p)
        (abt 0 c B k (bCM p))
  apply Finset.sum_congr rfl
  intro k _
  have nQ := vba z.1 B B'
    (c.open_target.prod isOpen_Ioo) (hcoeff z.1) k hp
  rw [nQ]
  exact vbd z.1 p
    (abt 0 c B k (bCM p))
theorem akJ.iek
    {epsilon : ℝ} {B B' : abl}
    (hB : akJ epsilon B)
    (hcoeff : ∀ (q : aZ) (p : n6),
      p ∈ (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
        Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ a b : Fin 3,
        vh B'
            (chartAt (Qa ℝ (Fin 2)) q) p a b =
          bfM a * bfM b *
            vh B
              (chartAt (Qa ℝ (Fin 2)) q)
              (bCM p) a b) :
    akJ epsilon B' := by
  intro q a b
  let U := (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
    Set.Ioo (-epsilon⁻¹) epsilon⁻¹
  have hmap : Set.MapsTo bCM U U := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    change -epsilon⁻¹ < -p.2 ∧ -p.2 < epsilon⁻¹
    constructor <;> linarith [hp.2.1, hp.2.2]
  have hs : Qj ℝ ∞
      (fun p => bfM a * bfM b *
        vh B
          (chartAt (Qa ℝ (Fin 2)) q)
          (bCM p) a b) U :=
    contDiffOn_const.mul ((hB q a b).comp
      bCM.contDiff.contDiffOn hmap)
  exact hs.congr fun p hp => hcoeff q p hp a b
theorem acF.iek
    {epsilon : ℝ} {B B' : abl}
    (hB : acF epsilon 0 B)
    (hcoeff : ∀ (q : aZ) (p : n6),
      p ∈ (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
        Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ a b : Fin 3,
        vh B'
            (chartAt (Qa ℝ (Fin 2)) q) p a b =
          bfM a * bfM b *
            vh B
              (chartAt (Qa ℝ (Fin 2)) q)
              (bCM p) a b) :
    acF epsilon 0 B' := by
  rcases hB with ⟨hsmooth, bound, hbound, nQ⟩
  refine ⟨hsmooth.iek hcoeff, bound, hbound, ?_⟩
  intro z hz
  rw [vbc epsilon B B' hcoeff _ z hz]
  apply nQ
  constructor <;> dsimp <;> linarith [hz.1, hz.2]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
noncomputable def id7
    {F : ℝ → aZ → aZ}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q)
    (χ : ℝ → ℝ) (hχ : Qp ℝ ∞ χ) :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (aZ × ℝ) (aZ × ℝ) ∞ := by
  let T := ePy hF hFt
  have htime : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : aZ × ℝ => (χ p.2, p.1)) :=
    (hχ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst
  refine
    { toFun := fun p => (F (χ p.2) p.1, p.2)
      invFun := fun p => ((T.symm (χ p.2, p.1)).2, p.2)
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := (hF.comp htime).prodMk contMDiff_snd
      contMDiff_invFun :=
        (contMDiff_snd.comp (T.symm.contMDiff.comp htime)).prodMk contMDiff_snd }
  · intro p
    apply Prod.ext
    · exact congrArg Prod.snd (T.symm_apply_apply (χ p.2, p.1))
    · rfl
  · intro p
    apply Prod.ext
    · have h := congrArg Prod.snd (T.apply_symm_apply (χ p.2, p.1))
      simpa only [T, jCk,
        lnE] using h
    · rfl
@[simp] theorem ae2o
    {F : ℝ → aZ → aZ}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q)
    (χ : ℝ → ℝ) (hχ : Qp ℝ ∞ χ) (p : aZ × ℝ) :
    id7 hF hFt χ hχ p = (F (χ p.2) p.1, p.2) := rfl
@[simp] theorem ae2p
    {F : ℝ → aZ → aZ}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q)
    (χ : ℝ → ℝ) (hχ : Qp ℝ ∞ χ) (p : aZ × ℝ) :
    ((id7 hF hFt χ hχ).symm p).2 = p.2 := rfl
noncomputable def bAx (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((s - a) / (b - a))
theorem dRh (a b : ℝ) : Qp ℝ ∞ (bAx a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))
theorem gxQ (a b s : ℝ) : bAx a b s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem ePe {a b s : ℝ} (hab : a < b) (hs : s ≤ a) :
    bAx a b s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr hab).le)
theorem esX {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    bAx a b s = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right hs a))
namespace cgm
variable {f : aZ → aZ} (D : cgm f)
noncomputable def d8g (a b : ℝ) :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (aZ × ℝ) (aZ × ℝ) ∞ :=
  id7 D.jCf D.jCg
    (bAx a b) (dRh a b)
@[simp] theorem jCl (a b : ℝ) (p : aZ × ℝ) :
    D.d8g a b p = (D.isotopy (bAx a b p.2) p.1, p.2) := rfl
theorem lnF {a b : ℝ} (hab : a < b)
    (p : aZ × ℝ) (hp : p.2 ≤ a) :
    D.d8g a b p = (azv D.isometry p.1, p.2) := by
  rw [D.jCl, ePe hab hp, D.jCh]
theorem vcA {a b : ℝ} (hab : a < b)
    (p : aZ × ℝ) (hp : b ≤ p.2) :
    D.d8g a b p = (f p.1, p.2) := by
  rw [D.jCl, esX hab hp, D.ie6]
@[simp] theorem vcB (a b : ℝ) (p : aZ × ℝ) :
    ((D.d8g a b).symm p).2 = p.2 := rfl
end cgm
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.nF
variable (F : uO.{u}) {ι : Type v} (b : ι → F.alS)
    (t : ℝ) (ht : ∀ i, t ∈ (F.box (b i)).interval)
theorem vhj
    (s : ℝ) (hs : ∀ i, s ∈ (F.box (b i)).interval) (hsF : s ∈ F.interval)
    (γ : ℝ → (F.slice t).carrier) (hγ : Qn 𝓘(ℝ) (𝓡 3) 1 γ)
    (i : ι) (v : ℝ) (hv : γ v ∈ range ((F.box (b i)).forward t (ht i))) :
    (F.metric s).cV (cgr F b t s ht hs hsF (γ v))
        (jV (cgr F b t s ht hs hsF ∘ γ) v) =
      ((F.box (b i)).flow.metric s).cV
        ((F.box (b i)).inverse t (ht i) (γ v))
        (jV ((F.box (b i)).inverse t (ht i) ∘ γ) v) := by
  have hopen := ((F.box (b i)).az5 t (ht i)).isOpen_range
  have hinv := ((F.box (b i)).yF t (ht i)).contMDiffAt
    (hopen.mem_nhds hv)
  have oq := hinv.mdifferentiableAt (by norm_num)
    |>.comp v (hγ.mdifferentiable (by norm_num) v)
  have heq : (cgr F b t s ht hs hsF ∘ γ) =ᶠ[𝓝 v]
      ((F.box (b i)).forward s (hs i) ∘ (F.box (b i)).inverse t (ht i) ∘ γ) := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds hv)]
      with w hw
    obtain ⟨x, hx⟩ := hw
    simp only [Function.comp_apply, ← hx, gyn,
      (F.box (b i)).tA t (ht i) x]
  change (F.metric s).cV ((cgr F b t s ht hs hsF ∘ γ) v)
    ((mfderiv 𝓘(ℝ) (𝓡 3) (cgr F b t s ht hs hsF ∘ γ) v) 1) = _
  rw [heq.eq_of_nhds, heq.mfderiv_eq]
  exact F.vhk (b i) s (hs i)
    ((F.box (b i)).inverse t (ht i) ∘ γ) v oq
theorem vhl
    (J : Set ℝ) (hJF : J ⊆ F.interval)
    (hJ : ∀ s ∈ J, ∀ i, s ∈ (F.box (b i)).interval)
    (γ : ℝ → (F.slice t).carrier) (hγ : Qn 𝓘(ℝ) (𝓡 3) 1 γ) :
    Qi (fun z : J × ℝ =>
      (F.metric z.1.val).cV
        (cgr F b t z.1.val ht (hJ _ z.1.property) (hJF z.1.property) (γ z.2))
        (jV
          (cgr F b t z.1.val ht (hJ _ z.1.property) (hJF z.1.property) ∘ γ)
          z.2))
      (univ ×ˢ (γ ⁻¹' range (dnJ F b t ht))) := by
  rintro ⟨s, v⟩ ⟨_, hv⟩
  obtain ⟨⟨i, x⟩, hx⟩ := hv
  have cgu : γ v ∈ range ((F.box (b i)).forward t (ht i)) := ⟨x, hx⟩
  let V := γ ⁻¹' range ((F.box (b i)).forward t (ht i))
  have hV : IsOpen V :=
    ((F.box (b i)).az5 t (ht i)).isOpen_range.preimage hγ.continuous
  have oq : Qe 𝓘(ℝ) (𝓡 3) 1
      ((F.box (b i)).inverse t (ht i) ∘ γ) V :=
    (((F.box (b i)).yF t (ht i)).of_le (by norm_num)).comp
      hγ.contMDiffOn (fun _ hz => hz)
  have oM := ((F.box (b i)).flow.vhm hV oq)
  have hlocal : Qi (fun z : J × ℝ =>
      ((F.box (b i)).flow.metric z.1.val).cV
        ((F.box (b i)).inverse t (ht i) (γ z.2))
        (jV ((F.box (b i)).inverse t (ht i) ∘ γ) z.2)) (univ ×ˢ V) :=
    oM.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨hJ _ z.1.property i, hz.2⟩)
  have hvV : v ∈ V := cgu
  have biR : univ ×ˢ V ∈ 𝓝 (s, v) :=
    (isOpen_univ.prod hV).mem_nhds ⟨mem_univ s, hvV⟩
  have vhn := hlocal.continuousAt biR
  apply (vhn.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [biR] with z hz
  exact vhj F b t ht z.1.val (hJ _ z.1.property)
    (hJF z.1.property) γ hγ i z.2 hz.2
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nF
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [T2Space M]
  {I : mO} {F : bY n M I.domain}
  {Q a : ℝ} {hQ : 0 < Q}
theorem vg9
    (R : bIN F Q hQ a) (s : ℝ) (m : ℕ) (x : M) :
    (R.flow.connection s).aah m x =
      (Real.sqrt Q)⁻¹ ^ (m + 2) *
        (F.connection (am6 Q a s)).aah m x := by
  let D := F.connection (am6 Q a s)
  let DQ := M13.aol D Q hQ
  have hinv : ∀ y ∈ (univ : Set M),
      (mfderiv (𝓡 n) (𝓡 n) (id : M → M) y).IsInvertible := by
    intro y _
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have d7 : ∀ y ∈ (univ : Set M), ∀ v w : Qb (𝓡 n) y,
      (R.flow.metric s).inner y v w =
        (M13.ado (F.metric (am6 Q a s)) Q hQ).inner y
          (mfderiv (𝓡 n) (𝓡 n) (id : M → M) y v)
          (mfderiv (𝓡 n) (𝓡 n) (id : M → M) y w) := by
    intro y _ v w
    simp only [mfderiv_id]
    change (R.flow.metric s).inner y v w =
      Q * (F.metric (am6 Q a s)).inner y v w
    exact R.ahN s y v w
  have hlocal := (R.flow.connection s).ckG DQ
    isOpen_univ contMDiff_id.contMDiffOn hinv d7 m (mem_univ x)
  change (R.flow.connection s).aah m x =
    DQ.aah m x at hlocal
  rw [hlocal, oS4]
  have hcancel : Q * (Real.sqrt Q)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hQ.le, mul_inv_cancel₀ hQ.ne']
  rw [show 4 + m = 2 + (m + 2) by omega, pow_add, ← mul_assoc Q, hcancel, one_mul]
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology Uniformity
universe u
namespace PoincareMT.nF
open PoincareMT.aaI
private abbrev CE := Qa ℝ (Fin 3)
private abbrev cb := EuclideanSpace.basisFun (Fin 3) ℝ
def ca7 (J : afh 3) : ℝ :=
  Real.sqrt (∑ a : Fin 4 → Fin 3, ∑ b : Fin 4 → Fin 3,
    (∏ i : Fin 4, EuclideanSpace.proj (b i) (J.1.inverse (EuclideanSpace.proj (a i)))) *
      (aY3 J (cb (a 0)) (cb (a 1)) (cb (a 2)) (cb (a 3)) *
        aY3 J (cb (b 0)) (cb (b 1)) (cb (b 2)) (cb (b 3))))
theorem oSF
    {J : afh 3} (hJ : J.1.IsInvertible) :
    ContinuousAt ca7 J := by
  have hI : Ql ℝ ∞ (fun K : afh 3 => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  have hentry (i j : Fin 3) : ContinuousAt
      (fun K : afh 3 => EuclideanSpace.proj j
        (K.1.inverse (EuclideanSpace.proj i))) J := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp J
      (hI.clm_apply contDiffAt_const)).continuousAt
  unfold ContinuousAt ca7
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  apply tendsto_finsetSum
  intro a _
  apply tendsto_finsetSum
  intro b _
  exact (tendsto_finsetProd _ (fun i _ => (hentry (a i) (b i)).tendsto)).mul
    ((d8l hJ _ _ _ _).continuousAt.tendsto.mul
      (d8l hJ _ _ _ _).continuousAt.tendsto)
theorem oSE
    {K : Set (afh 3)} (hK : Qh K)
    (loq : ∀ J ∈ K, J.1.IsInvertible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ J ∈ K, ∀ L : afh 3, dist L J < eta →
        |ca7 L - ca7 J| < delta := by
  have afe : ∀ J ∈ K, ContinuousAt ca7 J := by
    intro J hJ
    exact oSF (loq J hJ)
  have huniform :
      {p : afh 3 × afh 3 |
        p.1 ∈ K → dist (ca7 p.1)
          (ca7 p.2) < delta} ∈ 𝓤 (afh 3) := by
    exact hK.uniformContinuousAt_of_continuousAt ca7
      afe (Metric.dist_mem_uniformity hdelta)
  obtain ⟨eta, jh, iJ⟩ := Metric.mem_uniformity_dist.mp huniform
  refine ⟨eta, jh, ?_⟩
  intro J hJ L hLJ
  have hp : ((J, L) : afh 3 × afh 3) ∈
      {p : afh 3 × afh 3 |
        p.1 ∈ K → dist (ca7 p.1)
          (ca7 p.2) < delta} := by
    exact iJ (by simpa [dist_comm] using hLJ)
  simpa [Real.dist_eq, abs_sub_comm] using hp hJ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem vgc
    {g : RiemannianMetric 3 CE} (D : aO g) (x : CE) :
    ca7 (aax g.jd x) =
      D.iQ x := by
  obtain ⟨A, hA⟩ := D.bRY x
  rw [D.eHI x cb.toBasis A hA]
  have hI (i j : Fin 3) :
      EuclideanSpace.proj j
          ((aax g.jd x).1.inverse (EuclideanSpace.proj i)) =
        (Matrix.of (fun a b => g.inner x (cb a) (cb b)))⁻¹ i j :=
    iG.RiemannianMetric.oSI g x i j
  unfold ca7 cqX
  simp only [hI, dBT D]
  rfl
theorem loo
    {M : Type u} [Qc M]
    [Qd CE M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    {U : Set CE} (hU : IsOpen U) {e : CE → M}
    (he : Qe (𝓡 3) (𝓡 3) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible)
    {x : CE} (hx : x ∈ U) :
    ca7 (aax (g.c7 e) x) =
      D.iQ (e x) := by
  have hcoeff : Qj ℝ ∞ (g.c7 e) U := fun y hy =>
    (g.aii
      (he.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨gE, DE, V, hV, hxV, hVU, heq⟩ :=
    RiemannianMetric.aIZ hU hx
      (g.c7 e) hcoeff
      (fun y _ v w => g.symm (e y) _ _)
      (fun y hy w hw => by
        apply g.pos (e y)
        intro hz
        apply hw
        apply (hi y hy).injective
        rw [map_zero]
        convert! hz using 1)
  have d7 (y : CE) (hy : y ∈ V) (v w : CE) :
      gE.inner y v w = g.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w) :=
    congrArg (fun B => B v w) (heq y hy)
  have hB : gE.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  rw [← dnM hB, vgc DE]
  exact DE.bj7 D hV (he.mono hVU) d7 hxV
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace PoincareMT.nF.iG
open PoincareMT.aaI
private abbrev JE := Qa ℝ (Fin 3)
private abbrev jb := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
private abbrev lsP := aaT 3
local instance : Qg lsP := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qk ℝ lsP := ContinuousLinearMap.toNormedSpace
private abbrev lsQ := JE →L[ℝ] lsP
local instance : Qg lsQ := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qk ℝ lsQ := ContinuousLinearMap.toNormedSpace
private abbrev oWN := JE →L[ℝ] lsQ
local instance : Qg oWN := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qk ℝ oWN := ContinuousLinearMap.toNormedSpace
private def cbe : ℝ :=
  1 + 3 * ‖jb.equivFunL.toContinuousLinearMap‖
private theorem lsR : 1 ≤ cbe := by
  dsimp [cbe]
  linarith [norm_nonneg jb.equivFunL.toContinuousLinearMap]
private theorem eQq {F : Type*}
    [Qg F] [Qk ℝ F]
    (L : JE →L[ℝ] F) {A : ℝ} (hA : 0 ≤ A)
    (hL : ∀ i : Fin 3, ‖L (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ≤ A) :
    ‖L‖ ≤ cbe * A := by
  have h := jb.opNorm_le hA hL
  have h' : ‖L‖ ≤ (3 * ‖jb.equivFunL.toContinuousLinearMap‖) * A := by
    simpa [nsmul_eq_mul] using h
  apply h'.trans
  exact mul_le_mul_of_nonneg_right (by dsimp [cbe]; linarith) hA
theorem oSK :
    ∃ K : ℝ, 0 < K ∧ ∀ (J : afh 3) (A : ℝ), 0 ≤ A →
      (∀ a b : Fin 3,
        |J.1 (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)| ≤ A) →
      (∀ i a b : Fin 3,
        |J.2.1 (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)| ≤ A) →
      (∀ j i a b : Fin 3,
        |J.2.2 (EuclideanSpace.basisFun (Fin 3) ℝ j)
          (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)| ≤ A) →
      ‖J‖ ≤ K * A := by
  have hC : 0 < cbe := lt_of_lt_of_le (by norm_num) lsR
  refine ⟨cbe ^ 4, pow_pos hC _, ?_⟩
  intro J A hA hzero fO kJ
  have h0 : ‖J.1‖ ≤ cbe ^ 2 * A := by
    have h := eQq J.1 (by positivity : 0 ≤ cbe * A)
      (fun a => eQq _ hA (fun b =>
        by simpa only [Real.norm_eq_abs] using hzero a b))
    simpa only [pow_two, mul_assoc] using h
  have h1 : ‖J.2.1‖ ≤ cbe ^ 3 * A := by
    have h := eQq J.2.1
      (by positivity : 0 ≤ cbe * (cbe * A)) (fun i =>
        eQq _ (by positivity : 0 ≤ cbe * A) (fun a =>
          eQq      _ hA (fun b =>
            by simpa only [Real.norm_eq_abs] using fO i a b)))
    convert h using 1
    ring
  have h2 : ‖J.2.2‖ ≤ cbe ^ 4 * A := by
    have h := eQq J.2.2
      (by positivity : 0 ≤ cbe * (cbe * (cbe * A))) (fun j =>
        eQq _
          (by positivity : 0 ≤ cbe * (cbe * A)) (fun i =>
            eQq _ (by positivity : 0 ≤ cbe * A) (fun a =>
              eQq      _ hA (fun b =>
                by simpa only [Real.norm_eq_abs] using kJ j i a b))))
    convert h using 1
    ring
  have h24 : cbe ^ 2 ≤ cbe ^ 4 :=
    pow_le_pow_right₀ lsR (by omega)
  have h34 : cbe ^ 3 ≤ cbe ^ 4 :=
    pow_le_pow_right₀ lsR (by omega)
  change max ‖J.1‖ (max ‖J.2.1‖ ‖J.2.2‖) ≤ _
  exact max_le (h0.trans (mul_le_mul_of_nonneg_right h24 hA))
    (max_le (h1.trans (mul_le_mul_of_nonneg_right h34 hA)) h2)
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Manifold IsManifold
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI PoincareMT.Proofs.nF.aUz
private abbrev dn9 := Qa ℝ (Fin 3)
private abbrev bCW := Qa ℝ (Fin 2)
private abbrev bvN := (𝓡 2).prod 𝓘(ℝ, ℝ)
def bfN (q : aZ)
    (p : n6) : e8 :=
  ((chartAt bCW q).symm p.1, p.2)
private theorem jEp
    (q : aZ) {p : n6}
    (hp : p.1 ∈ (chartAt bCW q).target) :
    Qy 𝓘(ℝ, n6) bvN ∞
      (bfN q) p := by
  have hc : Qy (𝓡 2) (𝓡 2) ∞
      (chartAt bCW q).symm p.1 :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hp
  change ContMDiffAt 𝓘(ℝ, n6) bvN ∞
    (Prod.map (chartAt bCW q).symm id) p
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hc.prodMap (contMDiffAt_id (I := 𝓘(ℝ, ℝ)) (x := p.2))
private theorem oWT
    (q : aZ) {p : n6}
    (hp : p.1 ∈ (chartAt bCW q).target) :
    mfderiv 𝓘(ℝ, n6) bvN
        (bfN q) p =
      (mfderiv (𝓡 2) (𝓡 2) (chartAt bCW q).symm p.1).prodMap
        (ContinuousLinearMap.id ℝ ℝ) := by
  have hc : Qy (𝓡 2) (𝓡 2) ∞
      (chartAt bCW q).symm p.1 :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hp
  change mfderiv 𝓘(ℝ, n6) bvN
      (Prod.map (chartAt bCW q).symm id) p = _
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
    mfderiv_prodMap (hc.mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id]
  rfl
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
omit [Qf (𝓡 3) ∞ M] in
theorem lod {epsilon : ℝ} {f : e8 → M}
    (hf : Qe bvN (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (q : aZ) (s : ℝ) {x : dn9}
    (hx : awU s x ∈
      (chartAt bCW q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    Qy (𝓡 3) (𝓡 3) ∞
      (f ∘ (bfN q ∘ awU s)) x := by
  have aae : Qy (𝓡 3) 𝓘(ℝ, n6) ∞
      (awU s) x :=
    contMDiffAt_iff_contDiffAt.mpr (ePJ s).contDiffAt
  have aaW := jEp q hx.1
  have hmap := hf.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show bfN q (awU s x) ∈
        univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ from ⟨mem_univ _, hx.2⟩))
  exact hmap.comp x (aaW.comp x aae)
omit [Qf (𝓡 3) ∞ M] in
theorem oWU {epsilon : ℝ} {f : e8 → M}
    (hf : Qe bvN (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (q : aZ) (s : ℝ) {x : dn9}
    (hx : awU s x ∈
      (chartAt bCW q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : dn9) :
    mfderiv (𝓡 3) (𝓡 3)
        (f ∘ (bfN q ∘ awU s)) x v =
      mfderiv bvN (𝓡 3) f
        (bfN q (awU s x))
        (mfderiv (𝓡 2) (𝓡 2) (chartAt bCW q).symm
          (awU s x).1 (avt v).1,
          (avt v).2) := by
  have aae : Qy (𝓡 3) 𝓘(ℝ, n6) ∞
      (awU s) x :=
    contMDiffAt_iff_contDiffAt.mpr (ePJ s).contDiffAt
  have aaW := jEp q hx.1
  have hmap := hf.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show bfN q (awU s x) ∈
        univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ from ⟨mem_univ _, hx.2⟩))
  have lsX : mfderiv (𝓡 3) 𝓘(ℝ, n6)
      (awU s) x = avt.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (ePI s x).fderiv
  rw [mfderiv_comp x (hmap.mdifferentiableAt (by simp))
      ((aaW.comp x aae).mdifferentiableAt (by simp)),
    mfderiv_comp x (aaW.mdifferentiableAt (by simp))
      (aae.mdifferentiableAt (by simp)),
    lsX, oWT q hx.1]
  rfl
theorem vt4 {epsilon : ℝ}
    {f : e8 → M}
    (hf : Qe bvN (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (Q : ℝ) (q : aZ) (s : ℝ) {x : dn9}
    (hx : awU s x ∈
      (chartAt bCW q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a b : Fin 3) :
    (Q • g.c7
        (f ∘ (bfN q ∘ awU s)) x)
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      vh
        (fun z v w => Q * oP g f z v w)
        (chartAt bCW q) (awU s x) a b := by
  change Q * g.inner _
      (mfderiv (𝓡 3) (𝓡 3)
        (f ∘ (bfN q ∘ awU s)) x
        (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3)
        (f ∘ (bfN q ∘ awU s)) x
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) = _
  rw [oWU hf q s hx,
    oWU hf q s hx,
    c03, c03]
  rfl
theorem vt5 {epsilon : ℝ}
    {f : e8 → M}
    (hf : Qe bvN (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (Q : ℝ) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (a b : Fin 3) :
    (fun x => (Q • g.c7
        (f ∘ (bfN q ∘ awU s)) x)
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 (0 : dn9)]
      (fun x => vh
        (fun z v w => Q * oP g f z v w)
        (chartAt bCW q) (awU s x) a b) := by
  have hopen : IsOpen ((awU s) ⁻¹'
      ((chartAt bCW q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)) :=
    ((chartAt bCW q).open_target.prod isOpen_Ioo).preimage
      (ePJ s).continuous
  have hzero : awU s 0 ∈
      (chartAt bCW q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    rw [cAM]
    refine ⟨?_, hs⟩
    rw [← aLa q]
    exact (chartAt bCW q).map_source (mem_chart_source _ q)
  filter_upwards [hopen.mem_nhds hzero] with x hx
  exact vt4 hf Q q s hx a b
theorem jCy {epsilon : ℝ}
    {f : e8 → M}
    (hf : Qe bvN (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (Q : ℝ) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (a b : Fin 3) :
    (fun p => vh
        (fun z v w => Q * oP g f z v w)
        (chartAt bCW q) p a b) =ᶠ[𝓝 (0, s)]
      (fun p => Q * g.c7
        (f ∘ (bfN q ∘ awU s))
        (avt.symm (p - (0, s)))
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
  have ht : Ja (fun p : n6 =>
      avt.symm (p - (0, s))) :=
    avt.symm.continuous.comp (continuous_id.sub continuous_const)
  have htend : Tendsto (fun p : n6 =>
      avt.symm (p - (0, s))) (𝓝 (0, s)) (𝓝 0) := by
    simpa only [sub_self, map_zero] using ht.tendsto (0, s)
  have h := (vt5 (g := g) hf Q q hs a b).comp_tendsto htend
  filter_upwards [h] with p hp
  simpa only [Function.comp_apply, awU,
    ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel,
    smul_apply, smul_eq_mul] using hp.symm
def aqY (N : d9 g) (q : aZ) (s : ℝ)
    (x : dn9) : M :=
  N.cO (bfN q (awU s x))
def bTg (N : d9 g) (q : aZ) (s : ℝ) :
    Set dn9 :=
  (awU s) ⁻¹'
    ((chartAt bCW q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
def bmL (N : d9 g) (q : aZ) (s : ℝ) :
    dn9 → aaT 3 :=
  fun x => N.scale⁻¹ ^ 2 • g.c7 (aqY N q s) x
theorem bTf (N : d9 g)
    (q : aZ) (s : ℝ) : IsOpen (bTg N q s) :=
  ((chartAt bCW q).open_target.prod isOpen_Ioo).preimage
    (ePJ s).continuous
theorem cgq (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    0 ∈ bTg N q s := by
  change awU s 0 ∈
    (chartAt bCW q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
  rw [cAM]
  refine ⟨?_, hs⟩
  rw [← aLa q]
  exact (chartAt bCW q).map_source (mem_chart_source _ q)
theorem dRy (N : d9 g) (q : aZ) (s : ℝ) :
    aqY N q s 0 = N.cO (q, s) := by
  have hc : (chartAt bCW q).symm 0 = q := by
    rw [← aLa q]
    exact (chartAt bCW q).left_inv (mem_chart_source _ q)
  simp only [aqY, cAM,
    bfN, hc]
private theorem vt6 (N : d9 g)
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Function.Injective (mfderiv bvN (𝓡 3) N.cO z) := by
  have hmap := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)
  have hinv := N.afX.contMDiffAt
    (N.rO.mem_nhds (N.btu z hz))
  have hleft : (N.dD ∘ N.cO) =ᶠ[𝓝 z]
      (id : e8 → e8) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩]
      with y hy
    exact N.b1l y hy.2
  have hcomp := mfderiv_comp z (hinv.mdifferentiableAt (by simp))
    (hmap.mdifferentiableAt (by simp))
  rw [hleft.mfderiv_eq, mfderiv_id] at hcomp
  intro v w hvw
  have hv := congrArg (fun L : aiK z →L[ℝ]
      aiK z => L v) hcomp
  have hw := congrArg (fun L : aiK z →L[ℝ]
      aiK z => L w) hcomp
  exact hv.trans ((congrArg
    (mfderiv (𝓡 3) bvN N.dD (N.cO z)) hvw).trans hw.symm)
theorem dBS (N : d9 g)
    (q : aZ) (s : ℝ) :
    Qe (𝓡 3) (𝓡 3) ∞ (aqY N q s)
      (bTg N q s) := by
  intro x hx
  have hp : awU s x ∈
      (chartAt bCW q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := hx
  have aae : Qy (𝓡 3) 𝓘(ℝ, n6) ∞
      (awU s) x :=
    contMDiffAt_iff_contDiffAt.mpr (ePJ s).contDiffAt
  have aaW := jEp q hp.1
  have hmap := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show bfN q (awU s x) ∈
        univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, hp.2⟩))
  exact (hmap.comp x (aaW.comp x aae)).contMDiffWithinAt
theorem d8k (N : d9 g)
    (q : aZ) (s : ℝ) {x : dn9}
    (hx : x ∈ bTg N q s) (v : dn9) :
    mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x v =
      mfderiv bvN (𝓡 3) N.cO
        (bfN q (awU s x))
        (mfderiv (𝓡 2) (𝓡 2) (chartAt bCW q).symm
          (awU s x).1 (avt v).1,
          (avt v).2) := by
  have hp : awU s x ∈
      (chartAt bCW q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := hx
  have aae : Qy (𝓡 3) 𝓘(ℝ, n6) ∞
      (awU s) x :=
    contMDiffAt_iff_contDiffAt.mpr (ePJ s).contDiffAt
  have aaW := jEp q hp.1
  have hmap := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show bfN q (awU s x) ∈
        univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, hp.2⟩))
  have lsX : mfderiv (𝓡 3) 𝓘(ℝ, n6)
      (awU s) x = avt.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (ePI s x).fderiv
  change mfderiv (𝓡 3) (𝓡 3)
    (N.cO ∘ (bfN q ∘ awU s)) x v = _
  rw [mfderiv_comp x (hmap.mdifferentiableAt (by simp))
      ((aaW.comp x aae).mdifferentiableAt (by simp)),
    mfderiv_comp x (aaW.mdifferentiableAt (by simp))
      (aae.mdifferentiableAt (by simp)),
    lsX, oWT q hp.1]
  rfl
theorem fhc (N : d9 g)
    (q : aZ) (s : ℝ) {x : dn9}
    (hx : x ∈ bTg N q s) :
    (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x).IsInvertible := by
  have hp : awU s x ∈
      (chartAt bCW q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := hx
  have hc : Function.Injective (mfderiv (𝓡 2) (𝓡 2)
      (chartAt bCW q).symm (awU s x).1) :=
    (mdifferentiable_chart (I := 𝓡 2) q).symm.mfderiv_injective hp.1
  apply RiemannianMetric.fGY
  intro v w hvw
  rw [d8k N q s hx,
    d8k N q s hx] at hvw
  have hpair := (vt6 N
    (z := bfN q (awU s x)) hp.2) hvw
  apply avt.injective
  apply Prod.ext
  · exact hc (congrArg Prod.fst hpair)
  · simpa only using congrArg Prod.snd hpair
theorem eti (N : d9 g)
    (q : aZ) (s : ℝ) :
    Qj ℝ ∞ (bmL N q s)
      (bTg N q s) := by
  intro x hx
  have lC := (dBS N q s).contMDiffAt
    ((bTf N q s).mem_nhds hx)
  exact ((g.aii lC).const_smul
    (N.scale⁻¹ ^ 2)).contDiffWithinAt
theorem vt7 (N : d9 g)
    (q : aZ) (s : ℝ) {x : dn9}
    (hx : x ∈ bTg N q s) (a b : Fin 3) :
    bmL N q s x
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
        (chartAt bCW q) (awU s x) a b := by
  change N.scale⁻¹ ^ 2 * g.inner (aqY N q s x)
      (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x
        (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) = _
  rw [d8k N q s hx,
    d8k N q s hx,
    c03, c03]
  rfl
theorem oWK (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (a b : Fin 3) :
    (fun x => bmL N q s x
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 (0 : dn9)]
      (fun x => vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
        (chartAt bCW q) (awU s x) a b) := by
  filter_upwards [(bTf N q s).mem_nhds
    (cgq N q hs)] with x hx
  exact vt7 N q s hx a b
theorem vt8 [T2Space M]
    (N : d9 g) (D : aO g)
    (q : aZ) (s : ℝ) {x : dn9}
    (hx : x ∈ bTg N q s) :
    aFc (aax (bmL N q s) x) =
      N.scale ^ 2 * D.aF (aqY N q s x) := by
  let Q : ℝ := N.scale⁻¹ ^ 2
  have hQ : 0 < Q := pow_pos (inv_pos.mpr N.iO) 2
  let gs : RiemannianMetric 3 M := M13.ado g Q hQ
  let Ds : aO gs := M13.aol D Q hQ
  have hcoeff : bmL N q s =
      gs.c7 (aqY N q s) := by
    funext y
    ext v w
    rfl
  rw [hcoeff, dBB Ds
    (bTf N q s)
    (dBS N q s)
    (fun _ hy => fhc N q s hy) hx]
  have jg := M13.bgV g gs
    (Diffeomorph.refl (𝓡 3) M ∞) Q hQ
    (M13.aNS g Q hQ) D Ds (aqY N q s x)
  simp only [Diffeomorph.coe_refl, id_eq] at jg
  rw [jg]
  simp only [Q, div_eq_mul_inv, inv_pow, inv_inv, mul_comm]
theorem vtq [T2Space M]
    (N : d9 g) (D : aO g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    aFc (aax (bmL N q s) 0) =
      N.scale ^ 2 * D.aF (N.cO (q, s)) := by
  rw [vt8 N D q s
    (cgq N q hs), dRy]
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nF
structure igu
    {epsilon C A D₀ D : ℝ}
    (E : amR.{u} epsilon C A D₀ D) where
  path : ℝ → (E.flow.slice E.time).carrier
  vqM : path 0 = E.basepoint
  jDU : path 1 = E.endpoint
  byp : Qn 𝓘(ℝ) (𝓡 3) 1 path
  fFG :
    (E.flow.metric E.time).pathELength path 0 1 <
      ENNReal.ofReal (A * E.flow.scalar ⟨E.time, E.basepoint⟩ ^ (-1 / 2 : ℝ))
  dB7 : ℝ
  oVH : dB7 ∈ Icc (0 : ℝ) 1
  level_eq :
    E.flow.scalar ⟨E.time, path dB7⟩ =
      4 * E.flow.scalar ⟨E.time, E.basepoint⟩
  vqN : ∀ v ∈ Icc dB7 1,
    Nonempty (aRg (F := E.flow) E.time
      (path v) epsilon C)
  oVI :
    (E.flow.metric E.time).pathELength path dB7 1 <
      ENNReal.ofReal (A * E.flow.scalar ⟨E.time, E.basepoint⟩ ^ (-1 / 2 : ℝ))
theorem vqO
    (P : kD.{u})
    {epsilon C A D₀ D : ℝ}
    (E : amR.{u} epsilon C A D₀ D)
    (hD₀ : 0 < D₀) (hD : 4 ≤ D) :
    Nonempty (igu E) := by
  let Q : ℝ := E.flow.scalar ⟨E.time, E.basepoint⟩
  have hQ : 0 < Q := lt_of_lt_of_le hD₀ E.fNO
  obtain ⟨γ, hγ0, hγ1, aFm, bxq, _, _⟩ :=
    (E.flow.metric E.time).oO7 E.fgx
  have hstart : E.flow.scalar ⟨E.time, γ 0⟩ ≤ 4 * Q := by
    rw [hγ0]
    dsimp [Q]
    nlinarith
  have j6 : 4 * Q < E.flow.scalar ⟨E.time, γ 1⟩ := by
    rw [hγ1]
    dsimp [Q]
    have hprod : 4 * Q ≤ D * Q := mul_le_mul_of_nonneg_right hD hQ.le
    nlinarith [E.fgy, hprod]
  obtain ⟨s, hs, oW, ae8⟩ :=
    cIf.vhA
      P E.canonical γ aFm.continuous.continuousOn hstart j6
  have dbs :
      (E.flow.metric E.time).pathELength γ s 1 <
        ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) := by
    letI : Bundle.RiemannianBundle
        (Qb (𝓡 3) : (E.flow.slice E.time).carrier → Type _) :=
      ⟨(E.flow.metric E.time).toRiemannianMetric⟩
    exact (Manifold.pathELength_mono hs.1 le_rfl).trans_lt bxq
  refine ⟨{
    path := γ
    vqM := hγ0
    jDU := hγ1
    byp := aFm
    fFG := by simpa [Q] using bxq
    dB7 := s
    oVH := hs
    level_eq := by simpa [Q] using oW
    vqN := ae8
    oVI := by simpa [Q] using dbs }⟩
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qs M] [Qx M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem oTP (N : d9 g)
    (cQ : N.epsilon ≤ (1 / 10000 : ℝ)) {p x : M}
    (hp : p ∈ N.lK) (hx : x ∈ N.carrier)
    (ju : |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4) :
    adk g N.carrier p x <
      ENNReal.ofReal ((151 / 200 : ℝ) * N.scale * N.epsilon⁻¹) := by
  have agt : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hA : (10000 : ℝ) ≤ N.epsilon⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right cQ agt.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at hh
    linarith
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1001 / 1000 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have hconstant : Real.sqrt 2 * (Real.pi + 1) ≤ (10 : ℝ) := by
    have hs : Real.sqrt 2 ≤ (2 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hh := mul_le_mul_of_nonneg_right hs
      (show 0 ≤ Real.pi + 1 by linarith [Real.pi_pos])
    nlinarith only [hh, Real.pi_lt_four]
  have xg : Real.sqrt (1 + N.epsilon) *
      (|(N.dD x).2| + Real.sqrt 2 * (Real.pi + 1)) <
        (151 / 200 : ℝ) * N.epsilon⁻¹ := by
    apply (mul_le_mul_of_nonneg_right hroot (by positivity)).trans_lt
    nlinarith only [ju, hconstant, hA]
  have hp0 := (N.bqW (N.abQ hp)).mp hp
  have hd := N.cma (N.abQ hp) hx
  rw [hp0, sub_zero] at hd
  apply hd.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (mul_pos (by norm_num) N.iO) agt)).mpr
  have hh := mul_lt_mul_of_pos_left xg N.iO
  nlinarith only [hh]
theorem vjS (N : d9 g)
    (cQ : N.epsilon ≤ (1 / 10000 : ℝ)) {p x : M}
    (hp : p ∈ N.lK) (hx : x ∈ N.carrier)
    (ju : |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4) :
    ∃ gamma : ℝ → M, gamma 0 = p ∧ gamma 1 = x ∧
      Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc (0 : ℝ) 1) ∧
      MapsTo gamma (Icc (0 : ℝ) 1) N.carrier ∧
      g.pathELength gamma 0 1 <
        ENNReal.ofReal ((151 / 200 : ℝ) * N.scale * N.epsilon⁻¹) :=
  nF.dRK g
    (N.oTP cQ hp hx ju)
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem oVX
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    {p q : M} {K : Set M} (hK : Qh K) (hKU : K ⊆ (U : Set M))
    {L : ℝ} {γ : ℕ → ℝ → M}
    (hγ : ∀ k, Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ k) (Icc (0 : ℝ) 1))
    (h0 : ∀ k, γ k 0 = p) (h1 : ∀ k, γ k 1 = q)
    (abP : ∀ k, MapsTo (γ k) (Icc (0 : ℝ) 1) K)
    (hbound : ∀ k, g.pathELength (γ k) 0 1 < ENNReal.ofReal L)
    (uj : Tendsto (fun k => g.pathELength (γ k) 0 1) atTop
      (𝓝 (adk g (U : Set M) p q))) :
    ∃ η : ℝ → M, η 0 = p ∧ η 1 = q ∧
      Qi η (Icc (0 : ℝ) 1) ∧ MapsTo η (Icc (0 : ℝ) 1) K ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        adk g (U : Set M) (η s) (η t) =
          ENNReal.ofReal |s - t| * adk g (U : Set M) p q := by
  classical
  let gU := ag0 g U
  let : Qv U := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin 3)) U
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : U → Type _) :=
    ⟨⟨gU.inner, gU.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb U := EMetricSpace.ofRiemannianMetric (𝓡 3) U
  have hpK : p ∈ K := (h0 0) ▸ abP 0 (by norm_num)
  have hqK : q ∈ K := (h1 0) ▸ abP 0 (by norm_num)
  let pU : U := ⟨p, hKU hpK⟩
  let qU : U := ⟨q, hKU hqK⟩
  choose τ hτ heq fL7 using fun k =>
    gxJ g U zero_le_one (hγ k)
      (fun t ht => hKU (abP k ht))
  have hτ0 (k : ℕ) : τ k 0 = pU :=
    Subtype.ext ((heq k (by norm_num)).trans (h0 k))
  have hτ1 (k : ℕ) : τ k 1 = qU :=
    Subtype.ext ((heq k (by norm_num)).trans (h1 k))
  let K' : Set U := (Subtype.val : U → M) ⁻¹' K ∩
    {x | gU.edist pU x ≤ ENNReal.ofReal L}
  have eQm : Qh ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  have hK' : Qh K' := eQm.inter_right
    (isClosed_le (continuous_const.edist continuous_id) continuous_const)
  have hτK (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : τ k t ∈ K' := by
    constructor
    · change (Subtype.val ∘ τ k) t ∈ K
      rw [heq k ht]
      exact abP k ht
    · have hd := gU.crT (hτ k) ht
      rw [hτ0 k, fL7 k] at hd
      exact hd.trans (hbound k).le
  have hfinite (x y : K') : EDist.edist x y ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (edist_triangle x.1 pU y.1)
    apply ENNReal.add_ne_top.mpr
    constructor
    · rw [edist_comm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top x.property.2
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top y.property.2
  let : MetricSpace K' := EMetricSpace.toMetricSpace hfinite
  let : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  have hpK' : pU ∈ K' := (hτ0 0) ▸ hτK 0 (by norm_num)
  have fPC : qU ∈ K' := (hτ1 0) ▸ hτK 0 (by norm_num)
  let pK : K' := ⟨pU, hpK'⟩
  let qK : K' := ⟨qU, fPC⟩
  let σ (k : ℕ) (t : ℝ) : K' :=
    ⟨τ k (projIcc 0 1 zero_le_one t),
      hτK k (projIcc 0 1 zero_le_one t).property⟩
  have hσ (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (σ k t).val = τ k t := by simp [σ, projIcc_of_mem zero_le_one ht]
  have hc (k : ℕ) : Qi (σ k) (Icc (0 : ℝ) 1) := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    exact (hτ k).continuousOn.domRestrict.comp continuous_projIcc
  have hσ0 (k : ℕ) : σ k 0 = pK :=
    Subtype.ext ((hσ k (by norm_num)).trans (hτ0 k))
  have hσ1 (k : ℕ) : σ k 1 = qK :=
    Subtype.ext ((hσ k (by norm_num)).trans (hτ1 k))
  have aRK (k : ℕ) : eVariationOn (σ k) (Icc (0 : ℝ) 1) ≤
      g.pathELength (γ k) 0 1 := by
    rw [← fL7 k]
    apply gU.kTH (hτ k)
    intro s hs t ht
    change gU.edist (σ k s).val (σ k t).val ≤ gU.edist (τ k s) (τ k t)
    rw [hσ k hs, hσ k ht]
  have ao4 : EDist.edist pK qK = adk g (U : Set M) p q :=
    a2Z g U pU qU
  obtain ⟨η, hη0, hη1, _, eKo⟩ :=
    Poincare.b9C.n9k
      (K := (univ : Set K')) isCompact_univ hc hσ0 hσ1
      (fun _ _ _ => mem_univ _) aRK (by simpa only [ao4] using uj)
  have fcH : Qi η (Icc (0 : ℝ) 1) := by
    have hlip : LipschitzOnWith ⟨dist pK qK, dist_nonneg⟩ η (Icc (0 : ℝ) 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [eKo s hs t ht, Real.dist_eq]
      exact (mul_comm _ _).le
    exact hlip.continuousOn
  refine ⟨fun t => ((η t).val : M), congrArg (fun x : K' => (x.val : M)) hη0,
    congrArg (fun x : K' => (x.val : M)) hη1,
    continuous_subtype_val.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn fcH),
    fun t _ => (η t).property.1, ?_⟩
  intro s hs t ht
  rw [← a2Z g U (η s).val (η t).val]
  change EDist.edist (η s) (η t) = _
  rw [edist_dist, eKo s hs t ht,
    ENNReal.ofReal_mul (abs_nonneg _), ← edist_dist, ao4]
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem vjH (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) {p q r : M}
    (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) :
    adk g (U : Set M) p r ≤
      adk g (U : Set M) p q + adk g (U : Set M) q r := by
  let pU : U := ⟨p, hp⟩
  let qU : U := ⟨q, hq⟩
  let rU : U := ⟨r, hr⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : U → Type _) :=
    ⟨(ag0 g U).toRiemannianMetric⟩
  have h := Manifold.riemannianEDist_triangle (I := 𝓡 3)
    (x := pU) (y := qU) (z := rU)
  change (ag0 g U).edist pU rU ≤
    (ag0 g U).edist pU qU +
      (ag0 g U).edist qU rU at h
  simpa only [a2Z, pU, qU, rU] using h
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem oVv (g : RiemannianMetric 3 M)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ Qh (closure (g.ball x R)) ∧
      closure (g.ball x R) ⊆ U := by
  let : Qv M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin 3)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  obtain ⟨c, hc, hball⟩ := setOfPred_riemannianEDist_lt_subset_nhds
    (𝓡 3) (mem_interior_iff_mem_nhds.mp hxK)
  have bSx : g.ball x (c : ℝ) ⊆ K := by
    simpa only [RiemannianMetric.ball, RiemannianMetric.edist,
      ENNReal.ofReal_coe_nnreal] using hball
  have hclosure : closure (g.ball x (c : ℝ)) ⊆ K :=
    closure_minimal bSx hK.isClosed
  exact ⟨c, hc, hK.of_isClosed_subset isClosed_closure hclosure, hclosure.trans hKU⟩
private theorem oWq (g : RiemannianMetric 3 M)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ IsOpen (g.ball x r) ∧ x ∈ g.ball x r ∧ g.ball x r ⊆ U ∧
      (∀ y ∈ g.ball x r, Qh (closure (g.ball y (2 * r))) ∧
        g.ball y (2 * r) ⊆ U) ∧
      ∀ y ∈ g.ball x r, ∀ z ∈ g.ball x r,
        adk g U y z = g.edist y z ∧
          g.edist y z < ENNReal.ofReal (2 * r) := by
  let : Qv M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin 3)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  obtain ⟨R, hR, hcompact, aJ4⟩ := oVv g hU hx
  let r := R / 4
  have hr : 0 < r := div_pos hR (by norm_num)
  have h2r : 0 < 2 * r := by positivity
  have lst : 3 * r < R := by dsimp [r]; linarith
  have aor (y : M) (hy : y ∈ g.ball x r) :
      g.ball y (2 * r) ⊆ g.ball x R := by
    intro w hw
    change edist x w < ENNReal.ofReal R
    calc
      edist x w ≤ edist x y + edist y w := edist_triangle x y w
      _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hy hw
      _ = ENNReal.ofReal (3 * r) := by
        rw [← ENNReal.ofReal_add hr.le h2r.le]
        congr 1
        ring
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr lst
  have amu : IsOpen (g.ball x r) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hxW : x ∈ g.ball x r := by
    change edist x x < ENNReal.ofReal r
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hr
  have hWU : g.ball x r ⊆ U := by
    intro y hy
    apply aJ4
    apply subset_closure
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith))
  refine ⟨r, hr, amu, hxW, hWU, ?_, ?_⟩
  · intro y hy
    exact ⟨hcompact.of_isClosed_subset isClosed_closure (closure_mono (aor y hy)),
      fun z hz => aJ4 (subset_closure (aor y hy hz))⟩
  intro y hy z hz
  have fPD : g.edist y z < ENNReal.ofReal (2 * r) := by
    have hyx : edist y x < ENNReal.ofReal r := by
      change edist x y < ENNReal.ofReal r at hy
      simpa only [edist_comm] using hy
    calc
      g.edist y z ≤ edist y x + edist x z := edist_triangle y x z
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add hyx hz
      _ = ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add hr.le hr.le]
        congr 1
        ring
  refine ⟨?_, fPD⟩
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro l hl
    obtain ⟨α, hα0, hα1, hα, dbw⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt (lt_min hl fPD)
    have lsu : MapsTo α (Icc (0 : ℝ) 1) (g.ball y (2 * r)) := by
      simpa only [hα0] using g.eKs hα
        (dbw.trans_le (min_le_right _ _))
    have hαU : MapsTo α (Icc (0 : ℝ) 1) U :=
      fun t ht => aJ4 (subset_closure (aor y hy (lsu ht)))
    have hinf := bIS g zero_le_one hα hαU
    rw [hα0, hα1] at hinf
    exact hinf.trans (dbw.trans_le (min_le_left _ _)).le
  · rw [adk]
    apply le_sInf
    rintro l ⟨α, hα, hα0, hα1, _, rfl⟩
    exact Manifold.riemannianEDist_le_pathELength hα hα0 hα1 zero_le_one
theorem lma (g : RiemannianMetric 3 M)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, ∀ z ∈ W, adk g U y z = g.edist y z := by
  obtain ⟨r, _, amu, hxW, hWU, _, hpair⟩ := oWq g hU hx
  exact ⟨g.ball x r, amu, hxW, hWU, fun y hy z hz => (hpair y hy z hz).1⟩
theorem vsw (g : RiemannianMetric 3 M)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, ∀ z ∈ W, ∃ γ : ℝ → M,
        γ 0 = y ∧ γ 1 = z ∧
        Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
        MapsTo γ (Icc (0 : ℝ) 1) U ∧
        g.pathELength γ 0 1 = adk g U y z := by
  obtain ⟨r, hr, amu, hxW, hWU, adr, hpair⟩ :=
    oWq g hU hx
  refine ⟨g.ball x r, amu, hxW, hWU, ?_⟩
  intro y hy z hz
  obtain ⟨lq3, b5u⟩ := adr y hy
  obtain ⟨hdist, fPD⟩ := hpair y hy z hz
  have h2r : 0 < 2 * r := by positivity
  obtain ⟨delta, hdelta, γ, ow, hγ0, hγ1, ahG⟩ :=
    g.cro y z h2r lq3 fPD
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-delta) (1 + delta) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hγU : MapsTo γ (Icc (0 : ℝ) 1) U := by
    intro t ht
    apply b5u
    have h := ahG 0 (by norm_num) t ht
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
    have ht1 : ENNReal.ofReal t ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ht.2
    change g.edist y (γ t) < ENNReal.ofReal (2 * r)
    calc
      g.edist y (γ t) = ENNReal.ofReal t * g.edist y z := h
      _ ≤ 1 * g.edist y z := mul_le_mul_left ht1 _
      _ = g.edist y z := one_mul _
      _ < ENNReal.ofReal (2 * r) := fPD
  refine ⟨γ, hγ0, hγ1, ow.contMDiffOn.mono hI, hγU, ?_⟩
  rw [hdist]
  exact ow.hF4 hdelta hγ0 ahG
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nF
variable {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
@[instance_reducible] noncomputable def aD6
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    MetricSpace U := by
  let gU := ag0 g U
  let : Qv U := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin 3)) U
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : U → Type _) :=
    ⟨⟨gU.inner, gU.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb U := EMetricSpace.ofRiemannianMetric (𝓡 3) U
  apply EMetricSpace.toMetricSpace
  intro p q
  change gU.edist p q ≠ ⊤
  rw [a2Z]
  exact hfinite p q
theorem fg9
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (p q : U) :
    letI := aD6 g U hfinite
    edist p q = adk g (U : Set M) (p : M) (q : M) :=
  a2Z g U p q
theorem u7M
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (p q : U) :
    letI := aD6 g U hfinite
    dist p q = (adk g (U : Set M) (p : M) (q : M)).toReal := by
  let := aD6 g U hfinite
  rw [dist_edist, fg9]
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem etC (g : RiemannianMetric 3 M)
    {U : Set M} {γ : ℝ → M} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b)) :
    g.pathELength γ c d = adk g U (γ c) (γ d) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  apply le_antisymm ?_
    (bIS g hcd (hγ.mono hsub)
      (fun _ ht => hγU (hsub ht)))
  by_contra hnot
  have tO : adk g U (γ c) (γ d) < g.pathELength γ c d :=
    lt_of_not_ge hnot
  obtain ⟨α, hα0, hα1, hα, hαU, dbw⟩ :=
    dRK g tO
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, c1d⟩ :=
    oWm g hac hcd hdb hγ hγU
      hα hαU hα0 hα1
  have hleft : g.pathELength γ a c ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite
      (Manifold.pathELength_mono le_rfl (hcd.trans hdb))
  have hright : g.pathELength γ d b ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite
      (Manifold.pathELength_mono (hac.trans hcd) le_rfl)
  have hsplit : g.pathELength γ a c + g.pathELength γ c d +
      g.pathELength γ d b = g.pathELength γ a b := by
    change Manifold.pathELength (𝓡 3) γ a c +
      Manifold.pathELength (𝓡 3) γ c d +
      Manifold.pathELength (𝓡 3) γ d b = Manifold.pathELength (𝓡 3) γ a b
    rw [Manifold.pathELength_add hac hcd,
      Manifold.pathELength_add (hac.trans hcd) hdb]
  have vsx : g.pathELength σ 0 1 < g.pathELength γ a b := by
    rw [c1d, ← hsplit]
    exact ENNReal.add_lt_add_right hright (ENNReal.add_lt_add_left hleft dbw)
  have hbound := bIS g zero_le_one hσ hσU
  rw [hσ0, hσ1, ← hmin] at hbound
  exact (not_lt_of_ge hbound) vsx
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def avK (f : aZ → ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ (N.dD x).2 < f (N.dD x).1}
def aOA (f : aZ → ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ f (N.dD x).1 < (N.dD x).2}
theorem igy (f : aZ → ℝ) (hf : Ja f) :
    IsOpen (N.avK f) := by
  have hc := N.afX.continuousOn.snd.sub
    (hf.comp_continuousOn N.afX.continuousOn.fst)
  have h := hc.isOpen_inter_preimage N.rO (isOpen_Iio (a := (0 : ℝ)))
  convert h using 1
  ext x
  simp [avK]
theorem igw (f : aZ → ℝ) (hf : Ja f) :
    IsOpen (N.aOA f) := by
  have hc := N.afX.continuousOn.snd.sub
    (hf.comp_continuousOn N.afX.continuousOn.fst)
  have h := hc.isOpen_inter_preimage N.rO (isOpen_Ioi (a := (0 : ℝ)))
  convert h using 1
  ext x
  simp [aOA, sub_pos]
theorem dBX (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) {x : M} :
    x ∈ range (fun q : aZ => N.cO (q, f q)) ↔
      x ∈ N.carrier ∧ (N.dD x).2 = f (N.dD x).1 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hz : (q, f q) ∈ N.acG := ⟨mem_univ _, hdom q⟩
    exact ⟨N.acj hz, by rw [N.aib hz]⟩
  · rintro ⟨hx, heq⟩
    refine ⟨(N.dD x).1, ?_⟩
    change N.cO ((N.dD x).1,
      f (N.dD x).1) = x
    rw [← heq, Prod.mk.eta, N.aif hx]
theorem eP2 (f : aZ → ℝ) (hf : Ja f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    IsConnected (N.avK f) := by
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw f hf hdom
  let : Qr aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  let T : Set e8 := univ ×ˢ Ioo (-N.epsilon⁻¹) 0
  let F : e8 → M :=
    fun z => N.cO (Homeomorph.Vertical.c1i r f z)
  have hmem (z : e8) (hz : z ∈ T) :
      Homeomorph.Vertical.c1i r f z ∈ N.acG := by
    refine ⟨mem_univ _, ?_⟩
    exact (Homeomorph.Vertical.gzj hr hrN.le (hbound z.1)).mpr
      ⟨hz.2.1, hz.2.2.trans (inv_pos.mpr N.epsilon_pos)⟩
  have hF : Qi F T := N.acz.continuousOn.comp
    (Homeomorph.Vertical.jEb hf).continuousOn hmem
  have heq : F '' T = N.avK f := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨N.acj (hmem z hz), ?_⟩
      change (N.dD
        (N.cO (Homeomorph.Vertical.c1i r f z))).2 < _
      rw [N.aib (hmem z hz)]
      change Homeomorph.Vertical.move r (f z.1) z.2 < f z.1
      simpa only [Homeomorph.Vertical.etT hr] using
        Homeomorph.Vertical.fhP hr (hbound z.1) hz.2.2
    · rintro ⟨hx, hbelow⟩
      obtain ⟨t, ht⟩ := Homeomorph.Vertical.lsg
        (r := r) (h := f (N.dD x).1) (N.dD x).2
      have hmono := Homeomorph.Vertical.fhP hr (hbound (N.dD x).1)
      have lsh : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
        (Homeomorph.Vertical.gzj hr hrN.le
          (hbound (N.dD x).1)).mp (ht ▸ (N.aa3 x hx).2)
      have aOw : t < 0 := hmono.lt_iff_lt.mp (by
        rw [ht, Homeomorph.Vertical.etT hr]
        exact hbelow)
      refine ⟨((N.dD x).1, t), ⟨mem_univ _, lsh.1, aOw⟩, ?_⟩
      change N.cO ((N.dD x).1,
        Homeomorph.Vertical.move r (f (N.dD x).1) t) = x
      rw [ht, Prod.mk.eta, N.aif hx]
  rw [← heq]
  exact (isConnected_univ.prod (isConnected_Ioo (neg_lt_zero.mpr
    (inv_pos.mpr N.epsilon_pos)))).image _ hF
theorem fO0 (f : aZ → ℝ) (hf : Ja f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    IsConnected (N.aOA f) := by
  have h := N.reversed.eP2 (fun q => -f q) hf.neg (by
    intro q
    simp only [a26, mem_Ioo]
    constructor <;> linarith [(hdom q).1, (hdom q).2])
  convert h using 1
  ext x
  simp only [aOA, avK, mem_ofPred_eq, bkQ,
    bL8, neg_lt_neg_iff]
theorem igx (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (q : aZ) :
    N.cO (q, f q) ∈ closure (N.avK f) := by
  let F : ℝ → M := fun t => N.cO (q, t)
  have hc : ContinuousWithinAt F (Ioo (-N.epsilon⁻¹) (f q)) (f q) :=
    N.acz.continuousOn.continuousAt
      (N.aJf.mem_nhds ⟨mem_univ _, hdom q⟩) |>.comp_continuousWithinAt
        (continuous_const.prodMk continuous_id).continuousWithinAt
  apply closure_mono (t := N.avK f) ?_ (hc.mem_closure_image ?_)
  · rintro x ⟨t, ht, rfl⟩
    have hz : (q, t) ∈ N.acG :=
      ⟨mem_univ _, ht.1, ht.2.trans (hdom q).2⟩
    refine ⟨N.acj hz, ?_⟩
    change (N.dD (N.cO (q, t))).2 < _
    rw [N.aib hz]
    exact ht.2
  · rw [closure_Ioo (hdom q).1.ne]
    exact ⟨(hdom q).1.le, le_rfl⟩
theorem oV8 (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (q : aZ) :
    N.cO (q, f q) ∈ closure (N.aOA f) := by
  have h := N.reversed.igx (fun q => -f q) (by
    intro p
    simp only [a26, mem_Ioo]
    constructor <;> linarith [(hdom p).1, (hdom p).2]) q
  have heq : N.reversed.avK (fun q => -f q) = N.aOA f := by
    ext x
    simp only [aOA, avK, mem_ofPred_eq, bkQ,
      bL8, neg_lt_neg_iff]
  simpa only [eQj, neg_neg, heq] using h
theorem vr4 (f : aZ → ℝ) :
    Disjoint (N.avK f) (N.aOA f) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge (le_of_lt hx.2)) hy.2
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T2Space M] {g : RiemannianMetric 3 M}
theorem gzs (N : d9 g)
    {r : ℝ} (hr : 0 < r) (hrA : r < N.epsilon⁻¹)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qi γ (Icc a b)) (ha : γ a ∈ N.lK)
    (hb : γ b ∉ N.region (-r) r) :
    ∃ c : ℝ, a < c ∧ c ≤ b ∧ MapsTo γ (Icc a c) N.carrier ∧
      |(N.dD (γ c)).2 - (N.dD (γ a)).2| =
        r := by
  let W : Set M := N.region (-r) r
  let S : Set M := N.cO '' (univ ×ˢ Icc (-r) r)
  have hlo : -N.epsilon⁻¹ < -r := neg_lt_neg hrA
  have hhi : r < N.epsilon⁻¹ := hrA
  have hW : IsOpen W := N.aKS _ _
  have hS : Qh S := N.cIn hlo hhi
  have hSN : S ⊆ N.carrier := N.ctQ hlo hhi
  have hWS : W ⊆ S := by
    intro x hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N.aif hx.1⟩
  have hclosure : closure W ⊆ S := closure_minimal hWS hS.isClosed
  have haW : γ a ∈ W :=
    N.etg (neg_lt_zero.mpr hr) hr ha
  let K : Set ℝ := Icc a b ∩ γ ⁻¹' Wᶜ
  have hK : Qh K := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl)
    inter_subset_left
  obtain ⟨c, hc, asM⟩ := hK.exists_isLeast
    ⟨b, right_mem_Icc.mpr hab, hb⟩
  have hac : a < c := lt_of_le_of_ne hc.1.1 (by
    intro heq
    exact hc.2 (heq ▸ haW))
  have hprefix : MapsTo γ (Ico a c) W := by
    intro t ht
    by_contra htW
    have hct : c ≤ t := asM ⟨⟨ht.1, ht.2.le.trans hc.1.2⟩, htW⟩
    exact (not_lt_of_ge hct) ht.2
  have vu9 : Qi γ (closure (Ico a c)) := by
    rw [closure_Ico hac.ne]
    exact hγ.mono (Icc_subset_Icc le_rfl hc.1.2)
  have jEu : MapsTo γ (Icc a c) (closure W) := by
    simpa only [closure_Ico hac.ne] using hprefix.closure_of_continuousOn vu9
  have ls7 : MapsTo γ (Icc a c) N.carrier :=
    fun t ht => hSN (hclosure (jEu ht))
  have hcS : γ c ∈ S := hclosure (jEu (right_mem_Icc.mpr hac.le))
  have hcN : γ c ∈ N.carrier := hSN hcS
  have ha0 : (N.dD (γ a)).2 = 0 :=
    (N.bqW (N.abQ ha)).mp ha
  have ju : (N.dD (γ c)).2 ∈
      Icc (-r) r := by
    obtain ⟨z, hz, hzγ⟩ := hcS
    rw [← hzγ, N.b1l z
      ⟨hlo.trans_le hz.2.1, hz.2.2.trans_lt hhi⟩]
    exact hz.2
  refine ⟨c, hac, hc.1.2, ls7, ?_⟩
  rw [ha0, sub_zero]
  apply le_antisymm (abs_le.mpr ju)
  by_contra cQ
  have lU := abs_lt.mp (lt_of_not_ge cQ)
  exact hc.2 ⟨hcN, lU⟩
theorem oXb (N : d9 g)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qi γ (Icc a b)) (ha : γ a ∈ N.lK)
    (hb : γ b ∉ N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2)) :
    ∃ c : ℝ, a < c ∧ c ≤ b ∧ MapsTo γ (Icc a c) N.carrier ∧
      |(N.dD (γ c)).2 - (N.dD (γ a)).2| =
        N.epsilon⁻¹ / 2 := by
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  exact N.gzs (by positivity) (by linarith) hab hγ ha hb
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vuM (N : d9 g)
    {γ : ℝ → M} {s c b : ℝ} (hsc : s < c)
    (hγ : Qi γ (Icc s c)) (hγs : γ s = N.center)
    (lU : MapsTo γ (Ico s c) N.carrier) (hout : γ c ∉ N.carrier)
    (hbpos : 0 < b) (hb : b < N.epsilon⁻¹) :
    ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
      ∃ v ∈ Ioo s c,
        sigma * (N.dD (γ v)).2 = b ∧
        ∀ t ∈ Ioo v c, b < sigma * (N.dD (γ t)).2 := by
  let K : Set M := N.cO '' (univ ×ˢ Icc (-b) b)
  have hK : Qh K := N.cIn
    (by linarith) hb
  have hKsub : K ⊆ N.carrier := N.ctQ (by linarith) hb
  have dCg : γ c ∈ Kᶜ := fun h => hout (hKsub h)
  have hnhds : γ ⁻¹' Kᶜ ∈ 𝓝[Icc s c] c :=
    (hγ c (right_mem_Icc.mpr hsc.le)).preimage_mem_nhdsWithin
      (hK.isClosed.isOpen_compl.mem_nhds dCg)
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  obtain ⟨u, hu, huc⟩ := exists_between
    (show max s (c - delta) < c from max_lt hsc (by linarith))
  have hsu : s < u := (le_max_left _ _).trans_lt hu
  have hdu : c - u < delta := by
    have h := (le_max_right s (c - delta)).trans_lt hu
    linarith
  have kO (t : ℝ) (ht : t ∈ Ico u c) : γ t ∉ K := by
    apply hball
    refine ⟨?_, ⟨hsu.le.trans ht.1, ht.2.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    linarith [ht.1]
  let axis : ℝ → ℝ := fun t => (N.dD (γ t)).2
  have mJ : Qi axis (Ico s c) :=
    continuous_snd.comp_continuousOn
      (N.afX.continuousOn.comp
        (hγ.mono Ico_subset_Icc_self) lU)
  have habs (t : ℝ) (ht : t ∈ Ico u c) : b < |axis t| := by
    by_contra h
    have hle : |axis t| ≤ b := le_of_not_gt h
    apply kO t ht
    refine ⟨N.dD (γ t), ⟨mem_univ _, ?_⟩,
      N.aif (lU ⟨hsu.le.trans ht.1, ht.2⟩)⟩
    exact abs_le.mp hle
  have hne (t : ℝ) (ht : t ∈ Ico u c) : axis t ≠ 0 := by
    have h := habs t ht
    intro heq
    rw [heq, abs_zero] at h
    exact (not_lt_of_ge hbpos.le) h
  have hsign : ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
      ∀ t ∈ Ico u c, b < sigma * axis t := by
    rcases isPreconnected_Ico.mapsTo_Ioi_or_Iio
      (mJ.mono (Ico_subset_Ico_left hsu.le)) hne with hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro t ht
      simpa only [one_mul, abs_of_pos (show 0 < axis t from hpos ht)] using habs t ht
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro t ht
      simpa only [neg_one_mul, abs_of_neg (show axis t < 0 from hneg ht)] using habs t ht
  obtain ⟨sigma, oO, aIB⟩ := hsign
  have hzero : axis s = 0 := by
    dsimp only [axis]
    rw [hγs]
    exact (N.bqW
      (N.abQ N.aay)).mp N.aay
  have af3 : Qi (fun t => sigma * axis t) (Icc s u) :=
    continuousOn_const.mul (mJ.mono
      (fun t ht => ⟨ht.1, ht.2.trans_lt huc⟩))
  obtain ⟨v, hv, oW, habove⟩ := gxA hsu.le af3
    (show sigma * axis s ≤ b by simpa only [hzero, mul_zero] using hbpos.le)
    (aIB u ⟨le_rfl, huc⟩)
  have hsv : s < v := lt_of_le_of_ne hv.1 (by
    intro heq
    subst v
    have aDA : b = 0 := oW.symm.trans (by rw [hzero, mul_zero])
    exact hbpos.ne' aDA)
  refine ⟨sigma, oO, v, ⟨hsv, hv.2.trans_lt huc⟩, oW, ?_⟩
  intro t ht
  by_cases htu : t ≤ u
  · exact habove t ⟨ht.1, htu⟩
  · exact aIB t ⟨(lt_of_not_ge htu).le, ht.2⟩
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
universe u
namespace PoincareMT.Proofs.nF.fPI
open aUz
private theorem vva (f : Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 2 → Fin 3, f (a 0) (a 1)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ p : Fin 3 × Fin 3, f p.1 p.2 :=
      (finTwoArrowEquiv (Fin 3)).sum_comp (fun p => f p.1 p.2)
    _ = _ := Fintype.sum_prod_type _
private theorem vvb
    (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) (T : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hT : (∑ i, ∑ j, (d i)⁻¹ * (d j)⁻¹ * (T i j) ^ 2) ≤ epsilon ^ 2) :
    |∑ i, ∑ j, T i j * x i * x j| ≤ epsilon * ∑ i, d i * (x i) ^ 2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (Fin 3 × Fin 3))
    (r := fun p => T p.1 p.2 * x p.1 * x p.2)
    (f := fun p => (d p.1)⁻¹ * (d p.2)⁻¹ * (T p.1 p.2) ^ 2)
    (g := fun p => d p.1 * d p.2 * (x p.1 * x p.2) ^ 2)
    (fun p _ => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (hd p.1).le) (inv_nonneg.mpr (hd p.2).le))
      (sq_nonneg _))
    (fun p _ => mul_nonneg (mul_nonneg (hd p.1).le (hd p.2).le) (sq_nonneg _))
    (fun p _ => le_of_eq (by
      field_simp [ne_of_gt (hd p.1), ne_of_gt (hd p.2)]))
  have xg :
      (∑ p : Fin 3 × Fin 3, d p.1 * d p.2 * (x p.1 * x p.2) ^ 2) =
        (∑ i, d i * (x i) ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [xg] at hcs
  simp only [Fintype.sum_prod_type] at hcs
  have hnonneg : 0 ≤ ∑ i, d i * (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hepsilon hnonneg)).mp
  rw [sq_abs, mul_pow]
  exact hcs.trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
set_option backward.isDefEq.respectTransparency false in
private theorem oXd (q : aZ) :
    mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm
      (chartAt (Qa ℝ (Fin 2)) q q) =
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin 2)) := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 2) (x := q)
  have hr : Set.range (𝓡 2) = Set.univ := by ext x; simp
  rw [hr, mfderivWithin_univ] at h
  convert! h using 1
set_option backward.isDefEq.respectTransparency false in
theorem e9Z (q : aZ)
    (v w : Qa ℝ (Fin 2)) :
    inner ℝ (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v)
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q w) =
        inner ℝ v w := by
  have h := loi q v w
  dsimp only at h
  rw [(chartAt (EuclideanSpace ℝ (Fin 2)) q).left_inv (mem_chart_source _ q),
    oXd] at h
  simpa only [ContinuousLinearMap.id_apply] using! h
private theorem vvc (B : abl)
    (z : e8) (a b : Fin 3) :
    vh B (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a b =
        B z (oK a) (oK b) := by
  unfold vh
  dsimp only
  rw [(chartAt (EuclideanSpace ℝ (Fin 2)) z.1).left_inv (mem_chart_source _ z.1),
    oXd]
  rfl
theorem eQr (z : e8)
    (v : n6) :
    a1I z v v = 2 * ‖v.1‖ ^ 2 + v.2 ^ 2 := by
  dsimp only [a1I, ada]
  rw [e9Z, real_inner_self_eq_norm_sq]
  ring
private noncomputable def et4 (v : n6) : Fin 3 → ℝ :=
  ![v.1 0, v.1 1, v.2]
private theorem vvd (v : n6) :
    (∑ i : Fin 3, et4 v i • oK i) = v := by
  apply Prod.ext
  · ext i
    fin_cases i <;>
      simp [et4, oK, Fin.sum_univ_three,
        EuclideanSpace.basisFun_apply]
  · simp [et4, oK, Fin.sum_univ_three]
private theorem vve
    (B : n6 →L[ℝ] n6 →L[ℝ] ℝ)
    (v : n6) :
    B v v = ∑ i, ∑ j, B (oK i)
      (oK j) * et4 v i *
        et4 v j := by
  calc
    B v v = B (∑ i, et4 v i • oK i)
        (∑ j, et4 v j • oK j) := by
      simp only [vvd]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
private noncomputable def lte :
    n6 →L[ℝ] n6 →L[ℝ] ℝ :=
  2 • (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ _ _)
    (ContinuousLinearMap.fst ℝ _ _) +
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ _ _)
    (ContinuousLinearMap.snd ℝ _ _)
private theorem vvf (z : e8)
    (v w : n6) : lte v w = a1I z v w := by
  simp [lte, a1I, ada,
    e9Z, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, mul_comm]
private theorem vvg (z : e8)
    (v : n6) :
    (∑ i, a6L 0 i * (et4 v i) ^ 2) =
      a1I z v v := by
  rw [eQr, EuclideanSpace.real_norm_sq_eq]
  simp [et4, a6L, Fin.sum_univ_three, Fin.sum_univ_two]
  ring
private noncomputable def ltf (z : e8) :
    n6 →L[ℝ] aiK z :=
  (trivializationAt n6
    (Qb ((𝓡 2).prod 𝓘(ℝ, ℝ))) z).symmL ℝ z
set_option backward.isDefEq.respectTransparency false in
private theorem vvh (z : e8)
    (v : n6) : ltf z v = v := by
  unfold ltf
  rw [TangentBundle.symmL_trivializationAt (mem_chart_source _ z),
    mfderivWithin_range_extChartAt_symm]
  rfl
end PoincareMT.Proofs.nF.fPI
namespace PoincareMT.d9
open Proofs.nF.fPI Proofs.nF.aUz
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem lsW (N : d9 g)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : n6) :
    (1 - N.epsilon) * a1I z v v ≤
        N.scale⁻¹ ^ 2 * oP g N.cO z v v ∧
      N.scale⁻¹ ^ 2 * oP g N.cO z v v ≤
        (1 + N.epsilon) * a1I z v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B : abl := fun z v w =>
    N.scale⁻¹ ^ 2 * oP g N.cO z v w
  let D : n6 →L[ℝ] Qb (𝓡 3) (N.cO z) :=
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z).comp
      (ltf z)
  let E : n6 →L[ℝ] n6 →L[ℝ] ℝ :=
    N.scale⁻¹ ^ 2 • (g.inner (N.cO z)).bilinearComp D D - lte
  have hE (v w : n6) : E v w = B z v w - a1I z v w := by
    simp [E, B, D, oP, vvf z, vvh]
  obtain ⟨bound, hbound, lZ⟩ := N.aj0.close.2
  have hzero : ah1 0 B 0 z ≤ N.epsilon ^ 2 :=
    ((dbl (by norm_num) B (Nat.zero_le _) z).trans
      (lZ z hz)).trans hbound.le
  have hcoeff (a : Fin 2 → Fin 3) :
      abt 0
        (chartAt (Qa ℝ (Fin 2)) z.1) B 0
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a =
          E (oK (a 0)) (oK (a 1)) := by
    simp only [abt, ab6,
      vvc, hE, a1I]
  have hsum : (∑ i, ∑ j, (a6L 0 i)⁻¹ *
      (a6L 0 j)⁻¹ *
      (E (oK i) (oK j)) ^ 2) ≤
        N.epsilon ^ 2 := by
    have cZD : (∑ a : Fin 2 → Fin 3, cAN 0 a *
        (E (oK (a 0)) (oK (a 1))) ^ 2) ≤
          N.epsilon ^ 2 := by
      simpa only [ah1, Nat.zero_add, Nat.add_zero,
        Finset.sum_range_one,
        fOx (by norm_num : (0 : ℝ) < 1),
        hcoeff] using hzero
    let F : Fin 3 → Fin 3 → ℝ := fun i j => (a6L 0 i)⁻¹ *
      (a6L 0 j)⁻¹ *
        (E (oK i) (oK j)) ^ 2
    simp only [cAN, Fin.prod_univ_two] at cZD
    change (∑ a : Fin 2 → Fin 3, F (a 0) (a 1)) ≤ N.epsilon ^ 2 at cZD
    rw [vva F] at cZD
    exact cZD
  have h := vvb (a6L 0)
    (jCE (by norm_num))
    (fun i j => E (oK i) (oK j))
    (et4 v) N.epsilon_pos.le hsum
  rw [← vve E v, hE v v, vvg z v] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  change (1 - N.epsilon) * a1I z v v ≤ B z v v ∧
    B z v v ≤ (1 + N.epsilon) * a1I z v v
  constructor
  · calc
      (1 - N.epsilon) * a1I z v v =
          a1I z v v + -(N.epsilon * a1I z v v) := by ring
      _ ≤ a1I z v v + (B z v v - a1I z v v) :=
        add_le_add le_rfl hlo
      _ = B z v v := by ring
  · calc
      B z v v = (B z v v - a1I z v v) + a1I z v v := by ring
      _ ≤ N.epsilon * a1I z v v + a1I z v v :=
        add_le_add hhi le_rfl
      _ = (1 + N.epsilon) * a1I z v v := by ring
theorem fOE (N : d9 g)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : n6) :
    (N.scale / 2) * Real.sqrt (a1I z v v) ≤
        g.cV (N.cO z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) ∧
      g.cV (N.cO z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) ≤
        (2 * N.scale) * Real.sqrt (a1I z v v) := by
  let P := oP g N.cO z v v
  let H := a1I z v v
  have jg : 0 < N.scale := N.iO
  have hP : 0 ≤ P := by
    dsimp [P, oP]
    by_cases hv : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v = 0
    · simp [hv]
    · exact (g.pos _ _ hv).le
  have hH : 0 ≤ H := by
    dsimp only [H]
    rw [eQr]
    positivity
  have hs : N.scale ^ 2 * (N.scale⁻¹ ^ 2 * P) = P := by
    field_simp [ne_of_gt N.iO]
  obtain ⟨hlo, hhi⟩ := N.lsW z hz v
  change (1 - N.epsilon) * H ≤ N.scale⁻¹ ^ 2 * P at hlo
  change N.scale⁻¹ ^ 2 * P ≤ (1 + N.epsilon) * H at hhi
  have nW : (1 / 4 : ℝ) * H ≤ N.scale⁻¹ ^ 2 * P :=
    (mul_le_mul_of_nonneg_right (by linarith only [N.aiJ]) hH).trans hlo
  have tW : N.scale⁻¹ ^ 2 * P ≤ 4 * H :=
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [N.aiJ]) hH)
  have bRW := mul_le_mul_of_nonneg_left nW (sq_nonneg N.scale)
  have b8Y := mul_le_mul_of_nonneg_left tW (sq_nonneg N.scale)
  rw [hs] at bRW b8Y
  change (N.scale / 2) * Real.sqrt H ≤ Real.sqrt P ∧
    Real.sqrt P ≤ (2 * N.scale) * Real.sqrt H
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hH, Real.sq_sqrt hP]
    nlinarith only [bRW]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hH, Real.sq_sqrt hP]
    nlinarith only [b8Y]
theorem vuU (N : d9 g)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : n6) :
    (N.scale / 2) * |v.2| ≤ g.cV (N.cO z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) := by
  have jg : 0 < N.scale := N.iO
  have oq : |v.2| ≤ Real.sqrt (a1I z v v) := by
    rw [eQr]
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg ‖v.1‖]
  exact (mul_le_mul_of_nonneg_left oq (by positivity)).trans
    (N.fOE z hz v).1
theorem vuI (N : d9 g)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (w : Qa ℝ (Fin 2)) :
    g.cV (N.cO z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z (w, 0)) ≤
        4 * N.scale * ‖w‖ := by
  have jg : 0 < N.scale := N.iO
  have oq : Real.sqrt (a1I z (w, 0) (w, 0)) ≤ 2 * ‖w‖ := by
    rw [eQr]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg ‖w‖]
  calc
    _ ≤ (2 * N.scale) * Real.sqrt (a1I z (w, 0) (w, 0)) :=
      (N.fOE z hz (w, 0)).2
    _ ≤ (2 * N.scale) * (2 * ‖w‖) :=
      mul_le_mul_of_nonneg_left oq (by positivity)
    _ = 4 * N.scale * ‖w‖ := by ring
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
def b1v (N : d9 g) (sigma a b : ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ a < sigma * (N.dD x).2 ∧
    sigma * (N.dD x).2 < b}
theorem if8 (N : d9 g) (a b : ℝ) :
    b1v N 1 a b = N.region a b := by
  ext x
  simp only [b1v, d9.region, mem_ofPred_eq, one_mul]
theorem jDu (N : d9 g) (a b : ℝ) :
    b1v N (-1) a b = N.region (-b) (-a) := by
  ext x
  simp only [b1v, d9.region, mem_ofPred_eq, neg_one_mul,
    lt_neg, neg_lt]
  exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
theorem vuQ (N : d9 g) {sigma : ℝ}
    (oO : sigma = 1 ∨ sigma = -1) {x : M} (hx : x ∈ N.carrier) :
    sigma * (N.dD x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  have h := (N.aa3 x hx).2
  rcases oO with rfl | rfl
  · simpa only [one_mul] using h
  · constructor <;> nlinarith [h.1, h.2]
theorem vuR (N : d9 g) (sigma a b : ℝ) :
    IsOpen (b1v N sigma a b) := by
  have h : Qi (fun x => sigma * (N.dD x).2) N.carrier :=
    continuousOn_const.mul
      (continuous_snd.comp_continuousOn N.afX.continuousOn)
  exact h.isOpen_inter_preimage N.rO isOpen_Ioo
theorem oW5 (N : d9 g) {sigma a b : ℝ}
    (oO : sigma = 1 ∨ sigma = -1)
    (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) :
    IsPreconnected (b1v N sigma a b) := by
  rcases oO with rfl | rfl
  · rw [if8]
    exact N.dRx ha hb
  · rw [jDu]
    exact N.dRx (by linarith) (by linarith)
theorem ls8 (N : d9 g) {sigma a : ℝ}
    (oO : sigma = 1 ∨ sigma = -1)
    (ha : sigma * a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {x : M} (hx : x ∈ N.carrier) :
    x ∈ range (fun p : aZ => N.cO (p, sigma * a)) ↔
      sigma * (N.dD x).2 = a := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [N.aib ⟨mem_univ _, ha⟩]
    rcases oO with rfl | rfl <;> ring
  · intro heq
    have mJ : (N.dD x).2 = sigma * a := by
      rcases oO with rfl | rfl <;> nlinarith
    refine ⟨(N.dD x).1, ?_⟩
    rw [← mJ]
    exact N.aif hx
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
noncomputable def gyu (U : TopologicalSpace.Opens M)
    (hne : Nonempty U) : PartialDiffeomorph (𝓡 3) (𝓡 3) U M ∞ :=
  let e := U.openPartialHomeomorphSubtypeCoe hne
  { toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffOn
    contMDiffOn_invFun := by
      change ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target
      rw [show e.target = (U : Set M) from U.openPartialHomeomorphSubtypeCoe_target hne]
      exact idS U hne }
@[simp] theorem ae3x
    (U : TopologicalSpace.Opens M) (hne : Nonempty U) :
    (gyu U hne).source = univ :=
  U.openPartialHomeomorphSubtypeCoe_source hne
@[simp] theorem ae3y
    (U : TopologicalSpace.Opens M) (hne : Nonempty U) :
    (gyu U hne).target = (U : Set M) :=
  U.openPartialHomeomorphSubtypeCoe_target hne
@[simp] theorem ae3z
    (U : TopologicalSpace.Opens M) (hne : Nonempty U) (x : U) :
    gyu U hne x = x.val := rfl
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem fgC (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) (p : V) {r : ℝ}
    (hball : g.ball (p : M) r ⊆ (V : Set M)) :
    (ag0 g V).ball p r =
      (Subtype.val : V → M) ⁻¹' g.ball (p : M) r := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ext q
  change (ag0 g V).edist p q < ENNReal.ofReal r ↔
    g.edist (p : M) (q : M) < ENNReal.ofReal r
  rw [a2Z g V]
  constructor
  · intro hq
    have hle : g.edist (p : M) (q : M) ≤
        adk g (V : Set M) (p : M) (q : M) := by
      rw [adk]
      apply le_sInf
      rintro L ⟨α, hα, hα0, hα1, _, rfl⟩
      exact Manifold.riemannianEDist_le_pathELength hα hα0 hα1 zero_le_one
    exact hle.trans_lt hq
  · intro hq
    obtain ⟨α, hα0, hα1, hα, dbw⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hq
    have lsu : MapsTo α (Icc (0 : ℝ) 1) (g.ball (p : M) r) := by
      simpa only [hα0] using g.eKs hα dbw
    have hinf := bIS g zero_le_one hα
      (fun t ht => hball (lsu ht))
    rw [hα0, hα1] at hinf
    exact hinf.trans_lt dbw
theorem gxM (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) (p : V) {r : ℝ}
    (hball : g.ball (p : M) r ⊆ (V : Set M)) :
    closure ((ag0 g V).ball p r) =
      (Subtype.val : V → M) ⁻¹' closure (g.ball (p : M) r) := by
  rw [fgC g V p hball]
  have hopen := V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  exact (hopen.preimage_closure_eq_closure_preimage continuous_subtype_val _).symm
variable [T3Space M] [Qs M] [Qx M]
theorem nJ.oWt
    {g : RiemannianMetric 3 M} (N : nJ g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (y : V) (hy : (y : M) ∈ N.core) :
    (ag0 g V).ball y (N.ajj y) =
        (Subtype.val : V → M) ⁻¹' g.ball (y : M) (N.ajj y) ∧
      closure ((ag0 g V).ball y (N.ajj y)) =
        (Subtype.val : V → M) ⁻¹' closure (g.ball (y : M) (N.ajj y)) ∧
      Qh (closure ((ag0 g V).ball y (N.ajj y))) ∧
      closure ((ag0 g V).ball y (N.ajj y)) ⊆
        (Subtype.val : V → M) ⁻¹' N.carrier := by
  have hclosure : closure (g.ball (y : M) (N.ajj y)) ⊆ (V : Set M) :=
    (N.aZP y hy).trans hNV
  have hball : g.ball (y : M) (N.ajj y) ⊆ (V : Set M) :=
    subset_closure.trans hclosure
  have lsv := gxM g V y hball
  refine ⟨fgC g V y hball, lsv, ?_, ?_⟩
  · rw [lsv]
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (N.boL y hy)
    intro z hz
    exact ⟨⟨z, hclosure hz⟩, rfl⟩
  · rw [lsv]
    exact preimage_mono (N.aZP y hy)
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nF
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem vsR
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (D : aO g) (DU : aO (ag0 g U))
    (x : U) :
    DU.aaO x ↔ D.aaO (x : M) := by
  exact DU.bOd D
    (f := (Subtype.val : U → M)) isOpen_univ
    (contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem vls
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (D : aO g) (DU : aO (ag0 g U))
    (hD : ∀ x : U, D.aaO (x : M)) :
    DU.ahW := by
  intro x v w
  exact DU.oPO x
    ((vsR g U D DU x).mpr (hD x)) v w
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem lrC (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) {S : Set M} (hSV : S ⊆ (V : Set M))
    (p q : V) :
    adk (ag0 g V) ((Subtype.val : V → M) ⁻¹' S) p q =
      adk g S (p : M) (q : M) := by
  unfold adk
  apply congrArg sInf
  ext L
  constructor
  · rintro ⟨α, hα, hα0, hα1, hαS, hL⟩
    refine ⟨Subtype.val ∘ α,
      (contMDiff_subtype_val (I := 𝓡 3) (U := V)).comp_contMDiffOn hα,
      congrArg Subtype.val hα0, congrArg Subtype.val hα1, ?_, ?_⟩
    · rintro z ⟨t, ht, rfl⟩
      exact hαS ⟨t, ht, rfl⟩
    · exact hL.trans (jDW g V zero_le_one hα)
  · rintro ⟨α, hα, hα0, hα1, hαS, hL⟩
    obtain ⟨β, hβ, heq, uj⟩ :=
      gxJ g V zero_le_one hα
        (fun t ht => hSV (hαS ⟨t, ht, rfl⟩))
    refine ⟨β, hβ, Subtype.ext ((heq (by norm_num)).trans hα0),
      Subtype.ext ((heq (by norm_num)).trans hα1), ?_, hL.trans uj.symm⟩
    rintro z ⟨t, ht, rfl⟩
    change (Subtype.val ∘ β) t ∈ S
    rw [heq ht]
    exact hαS ⟨t, ht, rfl⟩
theorem vsS (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) {S : Set M} (hSV : S ⊆ (V : Set M)) :
    aog (ag0 g V) ((Subtype.val : V → M) ⁻¹' S) =
      aog g S := by
  unfold aog
  apply congrArg sSup
  ext L
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    refine ⟨(⟨(p : V), p.property⟩, ⟨(q : V), q.property⟩), ?_⟩
    exact (lrC g V hSV p q).symm
  · rintro ⟨⟨p, q⟩, rfl⟩
    refine ⟨(⟨⟨(p : M), hSV p.property⟩, p.property⟩,
      ⟨⟨(q : M), hSV q.property⟩, q.property⟩), ?_⟩
    exact lrC g V hSV _ _
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem c1a (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M)
    (DU : aO (ag0 g V))
    (D : aO g) (x : V) :
    DU.aF x = D.aF (x : M) := by
  exact DU.av9 D isOpen_univ
    (contMDiff_subtype_val (I := 𝓡 3) (U := V)).contMDiffOn
    (fun y _ v w => gxB g V y v w) (mem_univ x)
end PoincareMT.nF
namespace PoincareMT.d9
open PoincareMT.nF
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
def jEe (N : d9 g) (V : TopologicalSpace.Opens M)
    (hNV : N.carrier ⊆ (V : Set M)) : V :=
  ⟨N.center, hNV (N.abQ N.aay)⟩
def vsI (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M)) :
    N.carrier ≃ₜ ((Subtype.val : V → M) ⁻¹' N.carrier) where
  toFun x := ⟨⟨x.val, hNV x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun :=
    ((continuous_subtype_val : Ja (fun x : N.carrier => x.val)).subtype_mk
      (fun x => hNV x.property)).subtype_mk (fun x => x.property)
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun x => x.property)
def oWr (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M)) :
    axX N.epsilon ≃ₜ ((Subtype.val : V → M) ⁻¹' N.carrier) :=
  N.coordinate.trans (N.vsI V hNV)
def cAV (N : d9 g) (V : TopologicalSpace.Opens M)
    (hNV : N.carrier ⊆ (V : Set M)) : e8 → V :=
  (V.openPartialHomeomorphSubtypeCoe ⟨N.jEe V hNV⟩).symm ∘
    N.cO
theorem ig4 (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    (N.cAV V hNV z : M) = N.cO z := by
  let e := V.openPartialHomeomorphSubtypeCoe ⟨N.jEe V hNV⟩
  change e (e.symm (N.cO z)) = N.cO z
  exact e.right_inv (by
    simpa only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      using hNV (N.btu z hz))
theorem vsJ (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (z : axX N.epsilon) :
    (N.oWr V hNV z).val =
      N.cAV V hNV (z.1, (z.2 : ℝ)) := by
  apply Subtype.ext
  change (N.coordinate z).val = (N.cAV V hNV _ : M)
  rw [N.ig4 V hNV _ z.2.property]
  exact N.cO_eq z
theorem oWs (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M)) :
    Qe ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (N.cAV V hNV)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
  exact (idS V
    ⟨N.jEe V hNV⟩).comp N.acz
      (fun z hz => hNV (N.btu z hz.2))
theorem vsK (N : d9 g)
    (V : TopologicalSpace.Opens M) :
    Qe (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (N.dD ∘ (Subtype.val : V → M))
      (Subtype.val ⁻¹' N.carrier) := by
  exact N.afX.comp
    (contMDiff_subtype_val (I := 𝓡 3) (U := V)).contMDiffOn
    (fun _ hx => hx)
theorem vsL (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M)) :
    (Subtype.val : V → M) ⁻¹' N.lK =
      N.cAV V hNV '' (univ ×ˢ ({0} : Set ℝ)) := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
    exact ⟨neg_neg_of_pos he, he⟩
  ext x
  constructor
  · intro hx
    change x.val ∈ N.lK at hx
    rw [N.amF] at hx
    rcases hx with ⟨z, hz, hzx⟩
    have hz0 : z.2 = 0 := by simpa using hz.2
    refine ⟨z, hz, Subtype.ext ?_⟩
    rw [N.ig4 V hNV z (by simpa [hz0] using hzero)]
    exact hzx
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z.2 = 0 := by simpa using hz.2
    change (N.cAV V hNV z).val ∈ N.lK
    rw [N.ig4 V hNV z (by simpa [hz0] using hzero),
      N.amF]
    exact ⟨z, hz, rfl⟩
theorem vsM (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    oP (ag0 g V)
        (N.cAV V hNV) z v w =
      oP g N.cO z v w := by
  have hz' : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨mem_univ _, hz⟩
  have aa9 : univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∈ 𝓝 z :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds hz'
  have heq : (Subtype.val ∘ N.cAV V hNV) =ᶠ[𝓝 z]
      N.cO := by
    filter_upwards [aa9] with y hy
    exact N.ig4 V hNV y hy.2
  have fOz :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (Subtype.val ∘ N.cAV V hNV) z v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v := by
    exact congrArg
      (fun L : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z →L[ℝ]
        Qb (𝓡 3) ((Subtype.val ∘ N.cAV V hNV) z) => L v)
      (heq.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  have ifn :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (Subtype.val ∘ N.cAV V hNV) z w =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w := by
    exact congrArg
      (fun L : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z →L[ℝ]
        Qb (𝓡 3) ((Subtype.val ∘ N.cAV V hNV) z) => L w)
      (heq.mfderiv_eq (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  have hf : Qy ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (N.cAV V hNV) z :=
    (N.oWs V hNV z hz').contMDiffAt aa9
  have ifo := mfderiv_comp_apply z
    ((contMDiff_subtype_val (U := V)
      (N.cAV V hNV z)).mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (n := ∞) (by simp)) v
  have ifq := mfderiv_comp_apply z
    ((contMDiff_subtype_val (U := V)
      (N.cAV V hNV z)).mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (n := ∞) (by simp)) w
  change (ag0 g V).inner (N.cAV V hNV z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (N.cAV V hNV) z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (N.cAV V hNV) z w) = _
  rw [gxB, ← ifo, ← ifq,
    fOz, ifn, N.ig4 V hNV z hz]
  rfl
def restrictOpen (N : d9 g) (V : TopologicalSpace.Opens M)
    (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    d9 (ag0 g V) where
  epsilon := N.epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := N.aiJ
  scale := N.scale
  iO := N.iO
  center := N.jEe V hNV
  connection := DU
  aiy := by
    rw [c1a g V DU N.connection]
    exact N.aiy
  aye := by
    rw [c1a g V DU N.connection]
    exact N.aye
  carrier := Subtype.val ⁻¹' N.carrier
  rO := N.rO.preimage continuous_subtype_val
  coordinate := N.oWr V hNV
  cO := N.cAV V hNV
  cO_eq := N.vsJ V hNV
  acz := N.oWs V hNV
  dD := N.dD ∘ Subtype.val
  aa3 := fun x hx => N.aa3 x.val hx
  dD_left := by
    intro z
    change N.dD (N.coordinate z).val = _
    exact N.dD_left z
  dD_right := by
    intro x hx
    apply Subtype.ext
    apply Subtype.ext
    change (N.coordinate _).val = x.val
    exact congrArg Subtype.val (N.dD_right x.val hx)
  afX := N.vsK V
  lK := Subtype.val ⁻¹' N.lK
  amF := N.vsL V hNV
  aay := N.aay
  abQ := fun _ hx => N.abQ hx
  aj0 := ⟨by
    apply jCL N.aj0.close
    intro z hz v w
    rw [N.vsM V hNV z hz v w]⟩
@[simp] theorem vsN (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    (N.restrictOpen V hNV DU).epsilon = N.epsilon := rfl
@[simp] theorem ae3s (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    (N.restrictOpen V hNV DU).scale = N.scale := rfl
@[simp] theorem vsO (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    (N.restrictOpen V hNV DU).connection = DU := rfl
@[simp] theorem ae3t (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    ((N.restrictOpen V hNV DU).center : M) = N.center := rfl
@[simp] theorem vsP (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    (N.restrictOpen V hNV DU).carrier = Subtype.val ⁻¹' N.carrier := rfl
@[simp] theorem ae3u (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    (N.restrictOpen V hNV DU).lK = Subtype.val ⁻¹' N.lK := rfl
@[simp] theorem ae3v (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) (a b : ℝ) :
    (N.restrictOpen V hNV DU).region a b = Subtype.val ⁻¹' N.region a b := rfl
@[simp] theorem ae3w (N : d9 g)
    (V : TopologicalSpace.Opens M) (hNV : N.carrier ⊆ (V : Set M))
    (DU : aO (ag0 g V)) :
    (N.restrictOpen V hNV DU).dD =
      N.dD ∘ Subtype.val := rfl
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem aO.ltq
    (D : aO g) (x : M) {a : ℝ}
    (hsec : ∀ v w, aO.afl g x v w →
      a ≤ D.oH x v w) :
    6 * a ≤ D.aF x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let b := (g.orthonormalBasis x).reindex (finCongr hdim)
  have hb (i j : Fin 3) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    change inner ℝ (b i) (b j) = _
    exact b.inner_eq_ite i j
  have hdiag (i : Fin 3) : D.jW x (b i) (b i) (b i) (b i) = 0 := by
    have h := D.awa x (b i) (b i) (b i) (b i)
    linarith
  have hterm (i j : Fin 3) : (if i = j then 0 else a) ≤
      D.jW x (b i) (b j) (b i) (b j) := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, hdiag, le_refl]
    · have hp : aO.afl g x (b i) (b j) :=
        ⟨by simp only [hb, ite_true], by simp only [hb, ite_true],
          by simp only [hb, hij, ite_false]⟩
      have h := hsec (b i) (b j) hp
      simpa only [aO.oH, hb, hij, ite_false,
        ite_true, mul_one, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] using h
  calc
    6 * a = ∑ i : Fin 3, ∑ j : Fin 3, if i = j then 0 else a := by
      simp [Fin.sum_univ_succ]
      ring
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
        D.jW x (b i) (b j) (b i) (b j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = D.aF x := (D.e8P x b).symm
theorem aBD.vv7
    {D : aO g} {C : ℝ} (N : aBD g D C)
    (hR : Qi D.aF N.carrier)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    6 * D.aF y ≤ C * D.aF x := by
  have hbounded : BddAbove (range (fun z : N.carrier => D.aF z.1)) := by
    obtain ⟨B, hB⟩ := N.compact.bddAbove_image hR
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hB ⟨z.1, z.2, rfl⟩
  have ae3L : D.aF y ≤ aem g D N.carrier :=
    le_csSup hbounded ⟨⟨y, hy⟩, rfl⟩
  have htrace := D.ltq x
    (fun v w hvw => (N.a6h x hx v w hvw).le)
  calc
    6 * D.aF y ≤ 6 * aem g D N.carrier := by
      gcongr
    _ = (6 * (C⁻¹ * aem g D N.carrier)) * C := by
      field_simp [ne_of_gt N.an2]
    _ ≤ D.aF x * C := mul_le_mul_of_nonneg_right htrace N.an2.le
    _ = C * D.aF x := mul_comm _ _
theorem aBD.oV2
    {D : aO g} {C : ℝ} (N : aBD g D C)
    {S : Set M} (hS : IsPreconnected S) (hSN : (S ∩ N.carrier).Nonempty) :
    S ⊆ N.carrier := by
  obtain ⟨z, hzS, hzN⟩ := hSN
  rw [N.arX] at hzN ⊢
  rw [connectedComponent_eq hzN]
  exact hS.subset_connectedComponent hzS
theorem uO.vpy
    (F : uO.{u}) (P : kD.{u})
    (t C : ℝ) {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → (F.slice t).carrier) (hγ : Qi γ (Icc a b))
    (abo : C * F.scalar ⟨t, γ a⟩ < 6 * F.scalar ⟨t, γ b⟩)
    {s : ℝ} (hs : s ∈ Icc a b)
    (N : aBD (F.metric t) (F.connection t) C) :
    γ s ∉ N.carrier := by
  intro hsN
  have hsub : γ '' Icc a b ⊆ N.carrier := N.oV2
    (isPreconnected_Icc.image γ hγ) ⟨γ s, mem_image_of_mem γ hs, hsN⟩
  have hbound := N.vv7 (F.gxz P t).continuousOn
    (hsub (mem_image_of_mem γ (left_mem_Icc.mpr hab)))
    (hsub (mem_image_of_mem γ (right_mem_Icc.mpr hab)))
  exact (not_lt_of_ge hbound) abo
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
private abbrev gyz := Qa ℝ (Fin 3)
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lpw
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (x : N.model.carrier) :
    (mfderiv (𝓡 3) (𝓡 3) N.forward x).IsInvertible := by
  have hopen : IsOpen N.carrier :=
    N.bPm ▸ N.az5.isOpen_range
  have hx : N.forward x ∈ N.carrier :=
    N.bPm ▸ mem_range_self x
  have hcomp := mfderiv_comp x
    ((N.yF.contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt
      (by simp))
    ((N.aa6 x).mdifferentiableAt (by simp))
  have hid : mfderiv (𝓡 3) (𝓡 3)
      (N.inverse ∘ N.forward) x =
      ContinuousLinearMap.id ℝ (Qb (𝓡 3) x) := by
    rw [show N.inverse ∘ N.forward = id by
      funext y
      exact N.tA y, mfderiv_id]
  rw [hid] at hcomp
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) N.forward x) := by
    intro v w hvw
    have hv := congrArg (fun L : Qb (𝓡 3) x →L[ℝ]
        Qb (𝓡 3) x => L v) hcomp
    have hw := congrArg (fun L : Qb (𝓡 3) x →L[ℝ]
        Qb (𝓡 3) x => L w) hcomp
    exact hv.trans ((congrArg
      (mfderiv (𝓡 3) (𝓡 3) N.inverse (N.forward x)) hvw).trans hw.symm)
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qb (𝓡 3) (N.forward x)) := by
    unfold TangentSpace
    infer_instance
  let : T2Space (Qb (𝓡 3) x) :=
    FiberBundle.t2Space (Qa ℝ (Fin 3)) (Qb (𝓡 3)) x
  let : T2Space (Qb (𝓡 3) (N.forward x)) :=
    FiberBundle.t2Space (Qa ℝ (Fin 3))
      (Qb (𝓡 3)) (N.forward x)
  have hfin : Module.finrank ℝ (Qb (𝓡 3) x) =
      Module.finrank ℝ (Qb (𝓡 3) (N.forward x)) := by
    unfold TangentSpace
    rfl
  have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) N.forward x) := by
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact ⟨(LinearEquiv.ofBijective
    (mfderiv (𝓡 3) (𝓡 3) N.forward x).toLinearMap hbij).toContinuousLinearEquiv, rfl⟩
theorem viw
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {U : Set gyz} (hU : IsOpen U)
    {e : gyz → N.model.carrier}
    (he : Qe (𝓡 3) (𝓡 3) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible)
    {x : gyz} (hx : x ∈ U) :
    aFc (aax (N.afY.c7 e) x) = 6 := by
  rw [dBB N.aCP hU he hi hx]
  exact N.vjp (e x)
theorem viy
    [T2Space M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (D : aO g)
    {U : Set gyz} (hU : IsOpen U)
    {e : gyz → N.model.carrier}
    (he : Qe (𝓡 3) (𝓡 3) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible)
    {x : gyz} (hx : x ∈ U) :
    aFc
        (aax (fun y => N.scale •
          g.c7 (N.forward ∘ e) y) x) =
      D.aF (N.forward (e x)) / N.scale := by
  have hsource : Qe (𝓡 3) (𝓡 3) ∞ (N.forward ∘ e) U :=
    N.aa6.comp_contMDiffOn he
  have lpx : ∀ y ∈ U,
      (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ e) y).IsInvertible := by
    intro y hy
    rw [mfderiv_comp y
      ((N.aa6 (e y)).mdifferentiableAt (by simp))
      ((he.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
    exact (lpw N (e y)).comp (hi y hy)
  let gs : RiemannianMetric 3 M :=
    M13.ado g N.scale N.iO
  let Ds : aO gs :=
    M13.aol D N.scale N.iO
  have hcoeff : (fun y => N.scale • g.c7 (N.forward ∘ e) y) =
      gs.c7 (N.forward ∘ e) := by
    funext y
    ext v w
    rfl
  rw [hcoeff, dBB Ds hU hsource lpx hx]
  have jg := M13.bgV g gs
    (Diffeomorph.refl (𝓡 3) M ∞) N.scale N.iO
    (M13.aNS g N.scale N.iO) D Ds (N.forward (e x))
  simpa only [Diffeomorph.coe_refl, id_eq, Function.comp_apply] using jg
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology Uniformity
noncomputable section
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
abbrev oTK := Qa ℝ (Fin 3)
abbrev fhn := aaT 3
local instance ae2Z : Qg fhn :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance ae20 : Qk ℝ fhn :=
  ContinuousLinearMap.toNormedSpace
abbrev d8s := oTK →L[ℝ] fhn
local instance vjs : Qg d8s :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance vjt : Qk ℝ d8s :=
  ContinuousLinearMap.toNormedSpace
abbrev etB := oTK →L[ℝ] d8s
local instance vju : Qg etB :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance vjv : Qk ℝ etB :=
  ContinuousLinearMap.toNormedSpace
local instance ae21 : AddCommMonoid d8s :=
  vjs.toAddCommMonoid
local instance ae22 : AddCommMonoid etB :=
  vju.toAddCommMonoid
local instance ae23 : Module ℝ d8s := vjt.toModule
local instance ae24 : Module ℝ etB := vjv.toModule
local instance ae25 : Module.Finite ℝ fhn :=
  ContinuousLinearMap.instModuleFinite
local instance ae26 : Module.Finite ℝ d8s :=
  ContinuousLinearMap.instModuleFinite
local instance ae27 : Module.Finite ℝ etB :=
  ContinuousLinearMap.instModuleFinite
local instance ae28 : Module.Finite ℝ (d8s × etB) :=
  Module.Finite.prod
local instance ae29 : Module.Finite ℝ (fhn × (d8s × etB)) :=
  Module.Finite.prod
local instance ae3a : ProperSpace (afh 3) :=
  FiniteDimensional.proper ℝ _
noncomputable def jC2 : fhn :=
  (innerSL ℝ).toLinearMap.toContinuousLinearMap
def ePT (B₁ B₂ : ℝ) : Set (afh 3) :=
  {J | J.1 = jC2 ∧
    ‖J.2.1‖ ≤ B₁ ∧ ‖J.2.2‖ ≤ B₂}
def lpu (B₁ B₂ : ℝ) : Set (afh 3) :=
  {J | J ∈ ePT B₁ B₂ ∧ aFc J = 6}
theorem vjw :
    jC2.IsInvertible := by
  apply PoincareMT.Proofs.M03.d7Y
  intro v hv
  change inner ℝ v v > 0
  exact real_inner_self_pos.mpr hv
theorem vjx (B₁ B₂ : ℝ) :
    Qh (ePT B₁ B₂) := by
  have hprod : Qh
      (({jC2} : Set fhn) ×ˢ
        (Metric.closedBall (0 : d8s) B₁ ×ˢ
          Metric.closedBall (0 : etB) B₂)) := by
    exact isCompact_singleton.prod
      ((isCompact_closedBall (0 : d8s) B₁).prod
        (isCompact_closedBall (0 : etB) B₂))
  have heq : ePT B₁ B₂ =
      (({jC2} : Set fhn) ×ˢ
        (Metric.closedBall (0 : d8s) B₁ ×ˢ
          Metric.closedBall (0 : etB) B₂)) := by
    ext J
    simp [ePT, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact hprod
theorem vjy (B₁ B₂ : ℝ) :
    lpu B₁ B₂ ⊆ ePT B₁ B₂ := by
  intro J hJ
  exact hJ.1
theorem viu
    (B₁ B₂ : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ J ∈ lpu B₁ B₂,
        ∀ L : afh 3, dist L J < eta →
          |aFc L - 6| < delta := by
  have hcompact : Qh (ePT B₁ B₂) :=
    vjx B₁ B₂
  have bEO : ∀ J ∈ ePT B₁ B₂,
      J.1.IsInvertible := by
    intro J hJ
    rw [hJ.1]
    exact vjw
  obtain ⟨eta, jh, hmod⟩ :=
    llF
      (K := ePT B₁ B₂) hcompact bEO hdelta
  refine ⟨eta, jh, ?_⟩
  intro J hJ L hLJ
  have hbase := hmod J (vjy B₁ B₂ hJ)
    L hLJ
  have lpy : aFc J = 6 := hJ.2
  simpa [lpy] using hbase
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.nF.iG
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem vjb
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (x : N.model.carrier) :
    lpn N 0 x < epsilon := by
  obtain ⟨bound, hbound, d7⟩ := N.aj0
  exact oTA N.afY N.aCP
    (fun y v => N.scale * bax g N.forward y v)
    ⌊epsilon⁻¹⌋₊ 0 x (Nat.zero_le _) N.epsilon_pos (d7 x) hbound
theorem vjc
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (x : N.model.carrier)
    (v w : Qb (𝓡 3) x) :
    |N.scale * g.inner (N.forward x)
        (mfderiv (𝓡 3) (𝓡 3) N.forward x v)
        (mfderiv (𝓡 3) (𝓡 3) N.forward x w) - N.afY.inner x v w| ≤
      epsilon * N.afY.cV x v * N.afY.cV x w := by
  let T : r6 3 N.model.carrier 2 :=
    fun y a => N.scale * bax g N.forward y a -
      N.afY.inner y (a 0) (a 1)
  let A : MultilinearMap ℝ
      (fun _ : Fin 2 => Qb (𝓡 3) x) ℝ :=
    MultilinearMap.mk' (T x)
      (by
        intro a i u v
        fin_cases i <;>
          simp [T, bax, map_add, mul_add] <;> ring)
      (by
        intro a i r v
        fin_cases i <;>
          simp [T, bax, map_smul, mul_sub] <;> ring)
  have h := bSa N.afY T x A
    (fun _ => rfl) ![v, w]
  have hn := vjb N x
  change N.afY.acp T x < epsilon at hn
  have hN : 0 ≤ N.afY.cV x v *
      N.afY.cV x w :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod := mul_le_mul_of_nonneg_right hn.le hN
  exact h.trans (by
    simpa [T, bax, Fin.prod_univ_succ, mul_assoc] using hprod)
theorem vjd
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (x : N.model.carrier)
    (v : Qb (𝓡 3) x) :
    (1 - epsilon) * N.afY.inner x v v ≤
        N.scale * g.inner (N.forward x)
          (mfderiv (𝓡 3) (𝓡 3) N.forward x v)
          (mfderiv (𝓡 3) (𝓡 3) N.forward x v) ∧
      N.scale * g.inner (N.forward x)
          (mfderiv (𝓡 3) (𝓡 3) N.forward x v)
          (mfderiv (𝓡 3) (𝓡 3) N.forward x v) ≤
        (1 + epsilon) * N.afY.inner x v v := by
  have h := vjc N x v v
  have hpos : 0 ≤ N.afY.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (N.afY.pos x v hv).le
  have hs : N.afY.cV x v ^ 2 =
      N.afY.inner x v v := Real.sq_sqrt hpos
  rw [mul_assoc, ← sq, hs] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  constructor <;> nlinarith
end PoincareMT.nF.iG
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nF
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem vje
    {F : ℝ × aZ → E₃}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E₃) ∞ F)
    (t₀ : ℝ) (U : Set E₃)
    (hlocal : ∀ q : aZ, ∃ (V : Set E₃) (r : E₃ → aZ),
      IsOpen V ∧ F (t₀, q) ∈ V ∧ V ⊆ U ∧
      Qe 𝓘(ℝ, E₃) (𝓡 2) ∞ r V ∧
      ∀ z : aZ, F (t₀, z) ∈ V → r (F (t₀, z)) = z) :
    ∃ (K : Set E₃) (J : Set ℝ), Qh K ∧ K ⊆ U ∧ IsOpen J ∧ t₀ ∈ J ∧
      ∀ s ∈ J, ∀ t ∈ J, ∃ e : E₃ ≃ₜ E₃,
        Qp ℝ ∞ e ∧ Qp ℝ ∞ e.symm ∧
        (∀ q : aZ, e (F (s, q)) = F (t, q)) ∧
        ∀ x : E₃, x ∉ K → e x = x := by
  obtain ⟨D, K, hD, hK, hKU, hsupport, hzero, hagree⟩ :=
    vif hF t₀ U hlocal
  have iJ := vic
    hD hK hsupport hzero
  obtain ⟨J, hJ, hJo, ht₀⟩ := mem_nhds_iff.mp iJ
  refine ⟨K, J, hK, hKU, hJo, ht₀, ?_⟩
  intro s hs t ht
  obtain ⟨es, hes, aze, vjf, vjg⟩ := hJ hs
  obtain ⟨et, het, vjh, vji, vjj⟩ := hJ ht
  have lnA (q : aZ) : es (F (t₀, q)) = F (s, q) :=
    (congrFun hes (F (t₀, q))).trans (hagree s q)
  have vjk (q : aZ) : et (F (t₀, q)) = F (t, q) :=
    (congrFun het (F (t₀, q))).trans (hagree t q)
  refine ⟨es.symm.trans et, vjh.comp vjf, aze.comp vji, ?_, ?_⟩
  · intro q
    change et (es.symm (F (s, q))) = F (t, q)
    rw [← lnA q, es.symm_apply_apply, vjk]
  · intro x hx
    have hsi : es.symm x = x := by
      calc
        es.symm x = es.symm (es x) := congrArg es.symm (vjg x hx).symm
        _ = x := es.symm_apply_apply x
    change et (es.symm x) = x
    rw [hsi, vjj x hx]
theorem vjl
    {F : ℝ × aZ → E₃}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E₃) ∞ F)
    (U : Set E₃)
    (hlocal : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : aZ,
      ∃ (V : Set E₃) (r : E₃ → aZ),
        IsOpen V ∧ F (t, q) ∈ V ∧ V ⊆ U ∧
        Qe 𝓘(ℝ, E₃) (𝓡 2) ∞ r V ∧
        ∀ z : aZ, F (t, z) ∈ V → r (F (t, z)) = z) :
    ∃ (K : Set E₃) (e : E₃ ≃ₜ E₃),
      Qh K ∧ K ⊆ U ∧ Qp ℝ ∞ e ∧ Qp ℝ ∞ e.symm ∧
      (∀ q : aZ, e (F (0, q)) = F (1, q)) ∧
      ∀ x : E₃, x ∉ K → e x = x := by
  classical
  let T : Type := ↥(Icc (0 : ℝ) 1)
  have iJ (t : T) :=
    vje hF t.1 U (hlocal t.1 t.2)
  choose K J hK hKU hJo hJt aeF using iJ
  let cover : T → Set T := fun t => (Subtype.val : T → ℝ) ⁻¹' J t
  have vjm (t : T) : IsOpen (cover t) :=
    (hJo t).preimage continuous_subtype_val
  have hcover : (univ : Set T) ⊆ ⋃ t : T, cover t := by
    intro t _
    exact mem_iUnion.mpr ⟨t, hJt t⟩
  obtain ⟨τ, hτ₀, gqx, ⟨n, hn⟩, hpart⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval vjm hcover
  choose c hc using hpart
  have hleft (i : ℕ) : (τ i : ℝ) ∈ J (c i) :=
    hc i (left_mem_Icc.mpr (gqx (Nat.le_succ i)))
  have hright (i : ℕ) : (τ (i + 1) : ℝ) ∈ J (c i) :=
    hc i (right_mem_Icc.mpr (gqx (Nat.le_succ i)))
  have hstep (i : ℕ) :=
    aeF (c i) (τ i) (hleft i) (τ (i + 1)) (hright i)
  choose e hes hei heq a4o using hstep
  let compose : ℕ → E₃ ≃ₜ E₃ :=
    Nat.rec (Homeomorph.refl E₃) (fun i previous => previous.trans (e i))
  have hsmooth (i : ℕ) :
      Qp ℝ ∞ (compose i) ∧ Qp ℝ ∞ (compose i).symm := by
    induction i with
    | zero => exact ⟨contDiff_id, contDiff_id⟩
    | succ i hi => exact ⟨(hes i).comp hi.1, hi.2.comp (hei i)⟩
  have abf (i : ℕ) (q : aZ) :
      compose i (F (0, q)) = F ((τ i : ℝ), q) := by
    induction i with
    | zero =>
        change F (0, q) = F ((τ 0 : ℝ), q)
        rw [hτ₀]
        rfl
    | succ i hi =>
        change e i (compose i (F (0, q))) = F ((τ (i + 1) : ℝ), q)
        rw [hi, heq i q]
  have hfix (i : ℕ) (x : E₃) (hx : ∀ j < i, x ∉ K (c j)) : compose i x = x := by
    induction i with
    | zero => rfl
    | succ i hi =>
        change e i (compose i x) = x
        rw [hi (fun j hj => hx j (Nat.lt_succ_of_lt hj)), a4o i x (hx i (Nat.lt_succ_self i))]
  let dnQ : Set E₃ := ⋃ i : Fin n, K (c i.1)
  have hcompact : Qh dnQ := isCompact_iUnion (fun i : Fin n => hK (c i.1))
  have hsubset : dnQ ⊆ U := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact hKU (c i.1) hxi
  refine ⟨dnQ, compose n, hcompact, hsubset, (hsmooth n).1, (hsmooth n).2, ?_, ?_⟩
  · intro q
    simpa only [hn n le_rfl, Set.Icc.coe_one] using abf n q
  · intro x hx
    apply hfix n x
    intro j hj hxj
    exact hx (mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩)
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {P : Type v} [Qg P] [Qk ℝ P]
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vFv (j5 : aaM.{u} n)
    (R : agU G p) (γ : ℝ × P → G.Point) {C : Set ℝ} {U : Set P}
    (hU : IsOpen U)
    (hγ : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞ γ (C ×ˢ U))
    (hsub : nU a b ⊆ C)
    (lB : ∀ s ∈ C, ∀ z ∈ U, G.e9.rW (γ (s, z)) = T - s ^ 2)
    (z d : P) (hz : z ∈ U)
    (hzero : ∀ s ∈ nU a b, γ (s, z) = R.curve s) :
    ∃ V : aoo G p R,
      (∀ u ∈ V.afZ, z + u • d ∈ U) ∧
      ∀ s ∈ nU a b, ∀ u, V.wJ s u = γ (s, z + u • d) := by
  have w8 : Qp ℝ ∞ (fun u : ℝ => z + u • d) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have iJ : {u : ℝ | z + u • d ∈ U} ∈ 𝓝 0 :=
    (hU.preimage w8.continuous).mem_nhds (by
      change z + (0 : ℝ) • d ∈ U
      simpa only [zero_smul, add_zero] using hz)
  obtain ⟨ρ, hρ, czd⟩ := Metric.mem_nhds_iff.mp iJ
  have u7 (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) : z + u • d ∈ U := by
    apply czd
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hu
  let H := fun w : ℝ × ℝ => γ (w.1, z + w.2 • d)
  have hk : Qn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) ∞ (fun w : ℝ × ℝ => (w.1, z + w.2 • d)) := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod,
      chartedSpaceSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))).contMDiff
  have hH : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU a b ×ˢ Ioo (-ρ) ρ) :=
    hγ.comp hk.contMDiffOn (fun w hw => ⟨hsub hw.1, u7 w.2 hw.2⟩)
  have htime (s : ℝ) (hs : s ∈ nU a b)
      (u : ℝ) (hu : u ∈ Ioo (-ρ) ρ) : G.e9.rW (H (s, u)) = T - s ^ 2 :=
    lB s (hsub hs) _ (u7 u hu)
  have hbase (s : ℝ) (hs : s ∈ nU a b) : H (s, 0) = R.curve s := by
    simpa only [H, zero_smul, add_zero] using hzero s hs
  obtain ⟨V, lwF, hV⟩ := iix j5 R H hρ hH htime hbase
  exact ⟨V, fun u hu => u7 u (lwF ▸ hu), hV⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
theorem iib
    (j5 : aaM.{u} n) (R : agU G p) :
    Qj ℝ ∞ (fun s => afA G.wC (R.curve s))
      (nU τ₁ τ₂) := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  exact (H.bdO.comp_contMDiffOn (R.smooth.mono R.adn)).contDiffOn
theorem jEU (R : agU G p) :
    Qj ℝ ∞ (fun s => G.e9.q8.inner (R.curve s)
      (R.zP s) (R.zP s))
      (nU τ₁ τ₂) := by
  have hR := R.smooth.mono R.adn
  have hA := gzV R
  have hpair := (G.e9.q8.contMDiff.comp_contMDiffOn hR).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial G.Point ℝ) hA hA
  apply ContMDiffOn.contDiffOn
  intro s hs
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffWithinAt_totalSpace.mp (hpair s hs)).2
set_option backward.isDefEq.respectTransparency false in
theorem oX9
    (j5 : aaM.{u} n) (R : agU G p)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    HasDerivWithinAt (fun r => afA G.wC (R.curve r))
      (2 * s * aQB G (afA G.wC) (R.curve s) +
        aKR G (R.curve s) (R.zP s).val)
      (nU τ₁ τ₂) s := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hR := ((R.smooth.mono R.adn) s hs).mdifferentiableWithinAt (by simp)
  have hd := (H.bdO.mdifferentiable (by simp) (R.curve s)).hasMFDerivAt
  have hcomp := hd.comp_hasMFDerivWithinAt s hR.hasMFDerivWithinAt
  have hscalar := hcomp.hasFDerivWithinAt.hasDerivWithinAt
  change HasDerivWithinAt (fun r => afA G.wC (R.curve r))
    (aKR G (R.curve s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) R.curve
        (nU τ₁ τ₂) s (1 : ℝ))) _ s at hscalar
  rw [R.a5B s hs, map_add, map_smul, smul_eq_mul] at hscalar
  convert hscalar using 1
  unfold aQB aKR
  ring
theorem oXV (R : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (aCz : ∀ W, aCy G R E s W = 0) :
    HasDerivWithinAt (fun r => G.e9.q8.inner (R.curve r)
      (R.zP r) (R.zP r))
      (4 * s ^ 2 * aKR G (R.curve s)
          (R.zP s).val -
        4 * s * arB G.wC (R.curve s)
          (R.zP s) (R.zP s))
      (nU τ₁ τ₂) s := by
  have h := jFB R E E hs
  have hE := aCz (R.zP s)
  unfold aCy cAy at hE
  rw [G.e9.q8.symm (R.curve s) (R.zP s)] at h
  convert h using 1
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
noncomputable def cbi (F : ald n X time I)
    (q z : F.Point) : ℝ≥0∞ :=
  let : Bundle.RiemannianBundle (Qb (gI n) : F.Point → Type _) :=
    ⟨(bCY F).toRiemannianMetric⟩
  riemannianEDist (gI n) q z
theorem lt6 (F : ald n X time I)
    (q : F.Point) : cbi F q q = 0 := by
  let : Bundle.RiemannianBundle (Qb (gI n) : F.Point → Type _) :=
    ⟨(bCY F).toRiemannianMetric⟩
  exact riemannianEDist_self
theorem oXU (F : ald n X time I)
    (q z : F.Point) : cbi F q z = cbi F z q := by
  let : Bundle.RiemannianBundle (Qb (gI n) : F.Point → Type _) :=
    ⟨(bCY F).toRiemannianMetric⟩
  exact riemannianEDist_comm
theorem vxK (F : ald n X time I)
    (q z w : F.Point) : cbi F q w ≤
      cbi F q z + cbi F z w := by
  let : Bundle.RiemannianBundle (Qb (gI n) : F.Point → Type _) :=
    ⟨(bCY F).toRiemannianMetric⟩
  exact riemannianEDist_triangle
theorem vxL (F : ald n X time I)
    (q : F.Point) : Ja (cbi F q) := by
  let : Bundle.RiemannianBundle (Qb (gI n) : F.Point → Type _) :=
    ⟨(bCY F).toRiemannianMetric⟩
  let : Jb F.Point := .ofRiemannianMetric (gI n) F.Point
  exact continuous_const.edist continuous_id
theorem vxM (F : ald n X time I)
    {q : F.Point} {U : Set F.Point} (hU : U ∈ 𝓝 q) :
    ∃ ε : ℝ, 0 < ε ∧ {z | cbi F q z < ENNReal.ofReal ε} ⊆ U := by
  let : Bundle.RiemannianBundle (Qb (gI n) : F.Point → Type _) :=
    ⟨(bCY F).toRiemannianMetric⟩
  obtain ⟨ε, hε, hsub⟩ := setOfPred_riemannianEDist_lt_subset_nhds
    (gI n) hU
  refine ⟨ε, hε, ?_⟩
  simpa only [cbi, ENNReal.ofReal_coe_nnreal] using hsub
theorem vxN
    (F : ald n X time I) {γ : ℝ → F.Point} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hγ : Qe 𝓘(ℝ, ℝ) (gI n) 1 γ (Icc a b))
    (hv : ∀ s ∈ Ioo a b, dCj F (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1) ≤ C ^ 2) :
    cbi F (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
  let : Bundle.RiemannianBundle (Qb (gI n) : F.Point → Type _) :=
    ⟨(bCY F).toRiemannianMetric⟩
  apply (riemannianEDist_le_pathELength hγ rfl rfl hab).trans
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    _ ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal C := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have h := hv s hs
      have heq : dCj F (γ s)
          (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1) =
          ‖mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1‖ ^ 2 :=
        real_inner_self_eq_norm_sq (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)
      rw [heq] at h
      nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, ℝ) (gI n) γ s 1)]
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.ofReal_mul hC]
variable {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vxO (R : agU G p)
    {s : ℝ} (hs : s ∈ nU a b) :
    dCj G.e9 (R.curve s)
      (mfderivWithin 𝓘(ℝ, ℝ) (gI n) R.curve
        (nU a b) s 1)
      (mfderivWithin 𝓘(ℝ, ℝ) (gI n) R.curve
        (nU a b) s 1) =
      G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s) + 4 * s ^ 2 := by
  rw [lt7, ← d80 R hs,
    jET R hs]
  ring
theorem vxP (R : agU G p)
    {r t C : ℝ} (hr : Real.sqrt a ≤ r) (ht : t ≤ Real.sqrt b)
    (hrt : r ≤ t) (hC : 0 ≤ C)
    (zQ : ∀ s ∈ Ioo r t, G.e9.q8.inner (R.curve s)
      (R.zP s) (R.zP s) + 4 * s ^ 2 ≤ C ^ 2) :
    cbi G.e9 (R.curve r) (R.curve t) ≤
      ENNReal.ofReal (C * (t - r)) := by
  have hsub : Icc r t ⊆ nU a b :=
    fun _ hs => ⟨hr.trans hs.1, hs.2.trans ht⟩
  apply vxN G.e9 hrt hC
    ((R.smooth.mono (hsub.trans R.adn)).of_le (by simp))
  intro s hs
  have kL : nU a b ∈ 𝓝 s :=
    Icc_mem_nhds (hr.trans_lt hs.1) (hs.2.trans_le ht)
  have hnorm := vxO R (hsub ⟨hs.1.le, hs.2.le⟩)
  rw [mfderivWithin_of_mem_nhds kL] at hnorm
  exact hnorm.trans_le (zQ s hs)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
private theorem vyb {q r : G.Point} (h : q = r)
    {v : Qb (gI n) q} {w : Qb (gI n) r}
    (hv : HEq v w) :
    HEq (G.e9.aou q v) (G.e9.aou r w) := by
  cases h
  cases hv
  rfl
private theorem fPZ {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : HEq v w) :
    G.e9.q8.inner q v v =
      G.e9.q8.inner r w w := by
  cases h
  cases hv
  rfl
theorem vyc (R : agU G p)
    (hp : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n)
      p.curve (Icc a b) a)
    (hderiv : mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve (Icc a b) a 1 =
      -G.e9.ajt (p.curve a) + (p.zP a).val) :
    HEq (R.zP (Real.sqrt a))
      ((2 * Real.sqrt a) • p.zP a) := by
  let C := nU a b
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hs : Real.sqrt a ∈ C := ⟨le_rfl, hab.le⟩
  have hC : UniqueDiffWithinAt ℝ C (Real.sqrt a) := uniqueDiffOn_Icc hab _ hs
  have hmaps : C ⊆ (fun r : ℝ => r ^ 2) ⁻¹' Icc a b := by
    intro r hr
    have hr0 := (Real.sqrt_nonneg a).trans hr.1
    constructor
    · nlinarith [Real.sq_sqrt p.akW, Real.sqrt_nonneg a, hr.1]
    · nlinarith [Real.sq_sqrt (p.akW.trans p.ad4.le),
        Real.sqrt_nonneg b, hr.2]
  have hsq : Qm (fun r : ℝ => r ^ 2) (2 * Real.sqrt a) (Real.sqrt a) := by
    simpa using hasDerivAt_pow 2 (Real.sqrt a)
  have c7G : mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2)
      C (Real.sqrt a) 1 = 2 * Real.sqrt a := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (mfderivWithin_eq_fderivWithin (𝕜 := ℝ) (f := fun r : ℝ => r ^ 2)
        (s := C) (x := Real.sqrt a))
    exact h.trans (hsq.hasDerivWithinAt.derivWithin hC)
  have hcomp := mfderivWithin_comp_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (I'' := gI n) hp hsq.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      hmaps hC.uniqueMDiffWithinAt (Real.sq_sqrt p.akW)
  have heq := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := gI n)
    R.agrees hs
  have hd : mfderivWithin (𝓘(ℝ, ℝ)) (gI n) R.curve C (Real.sqrt a) 1 =
      (2 * Real.sqrt a) •
        (-G.e9.ajt (p.curve a) + (p.zP a).val) := by
    have h₁ := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1) heq
    have h₂ := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1) hcomp
    change mfderivWithin (𝓘(ℝ, ℝ)) (gI n) (fun r => p.curve (r ^ 2))
      C (Real.sqrt a) 1 = mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve
        (Icc a b) a (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2)
          C (Real.sqrt a) 1) at h₂
    rw [c7G] at h₂
    apply h₁.trans (h₂.trans ?_)
    calc
      _ = (2 * Real.sqrt a) • mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
          p.curve (Icc a b) a 1 := by
        simpa only [smul_eq_mul, mul_one] using
          (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve (Icc a b) a).map_smul
            (2 * Real.sqrt a) 1
      _ = _ := by rw [hderiv]
  have hpoint : R.curve (Real.sqrt a) = p.curve a := by
    rw [R.agrees _ hs, Real.sq_sqrt p.akW]
  rw [d80 R hs]
  have r8 := vyb (G := G) hpoint (heq_of_eq hd)
  simpa only [map_smul, map_add, map_neg, iih,
    neg_zero, zero_add, G.e9.bIL] using r8
theorem vyd (R : agU G p)
    (hp : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n)
      p.curve (Icc a b) a)
    (hderiv : mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve (Icc a b) a 1 =
      -G.e9.ajt (p.curve a) + (p.zP a).val) :
    G.e9.q8.inner (R.curve (Real.sqrt a))
        (R.zP (Real.sqrt a)) (R.zP (Real.sqrt a)) =
      4 * a * G.e9.q8.inner (p.curve a)
        (p.zP a) (p.zP a) := by
  have hpoint : R.curve (Real.sqrt a) = p.curve a := by
    rw [R.agrees _ ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩,
      Real.sq_sqrt p.akW]
  rw [fPZ hpoint (vyc R hp hderiv)]
  simp only [map_smul, smul_apply, smul_eq_mul]
  calc
    _ = 4 * (Real.sqrt a) ^ 2 * G.e9.q8.inner (p.curve a)
        (p.zP a) (p.zP a) := by ring
    _ = _ := by rw [Real.sq_sqrt p.akW]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJi (E : acB G T x)
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (W : G.Horizontal x) {s d M : ℝ} (hs : 0 < s) (hsd : s ≤ d)
    (hD : (W, s) ∈ E.domain)
    (jU : Qj ℝ ∞ (fun r => (lift (E.gamma W r)).2.val) (Icc 0 d))
    (hM : ∀ r ∈ Icc 0 d,
      ‖derivWithin (fun t => (lift (E.gamma W t)).2.val) (Icc 0 d) r‖ ≤ M) :
    ∀ r ∈ Icc 0 s,
      ‖derivWithin (fun t => (lift ((E.path W s hD hs).curve (t ^ 2))).2.val)
        (Icc 0 s) r‖ ≤ M := by
  have hsub : Icc 0 s ⊆ Icc 0 d := fun _ hr => ⟨hr.1, hr.2.trans hsd⟩
  have heq : EqOn (fun t => (lift ((E.path W s hD hs).curve (t ^ 2))).2.val)
      (fun t => (lift (E.gamma W t)).2.val) (Icc 0 s) := by
    intro t ht
    have hsq : t ^ 2 ∈ Icc 0 (s ^ 2) :=
      ⟨sq_nonneg t, (sq_le_sq₀ ht.1 hs.le).mpr ht.2⟩
    change (lift ((E.path W s hD hs).curve (t ^ 2))).2.val = (lift (E.gamma W t)).2.val
    rw [E.cH8 W s hD hs (t ^ 2) hsq, Real.sqrt_sq ht.1]
  intro r hr
  rw [derivWithin_congr heq (heq hr), derivWithin_subset hsub
    (uniqueDiffOn_Icc hs r hr) ((jU r (hsub hr)).differentiableWithinAt (by simp))]
  exact hM r (hsub hr)
end PoincareMT.k6
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT
  (lut fiu aaf a36 eQP dCx fQg fQv jFW lv4 luZ luU jFj luX fiE jFR lwh ijc c1v lv7 gAk ijv eQZ dCA lwz lt0 fis dSf lwg c9g lwA aWu jFv lv5 euj lt8 jFk jFl cmz luW gzU jFi b1D luV lv2 lwo bAF lvS lw3 bvQ gAs gAh lw4 lw5 dCn d82 cmB jFX)
end PoincareMT.Proofs.M09
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem vAB {a l c r : ℝ}
    (hal : a ≤ l) (hlc : l < c) (hcr : c < r)
    {P Q : ∀ s, G.Horizontal (R.curve s)}
    (hP : bFV R a c P)
    (hQ : bFV R l r Q)
    (heq : ∀ s ∈ Icc l c, P s = Q s) :
    bFV R a r (fun s => if s ≤ c then P s else Q s) := by
  let U := fun s => if s ≤ c then P s else Q s
  have har : a < r := (hal.trans_lt hlc).trans hcr
  have hUC : Icc a r ⊆ nU τ₁ τ₂ := by
    intro s hs
    by_cases hsc : s ≤ c
    · exact hP.adn ⟨hs.1, hsc⟩
    · exact hQ.adn ⟨hlc.le.trans (le_of_not_ge hsc), hs.2⟩
  have hU := luS R.curve hlc P Q hP.smooth hQ.smooth heq
  obtain ⟨E⟩ := dok har hU
  have hR := R.smooth.mono (hUC.trans R.adn)
  have hlocal {d e : ℝ} (hde : bFV R d e U)
      (hsub : Icc d e ⊆ Icc a r) :
      ∀ s ∈ Icc d e, ∀ W : G.Horizontal (R.curve s),
        G.e9.q8.inner (R.curve s)
          (as7 G R.curve (Icc a r) U E s) W =
            -(2 * s) * arB G.wC (R.curve s) (U s) W := by
    intro s hs W
    rw [cRV E hsub
      (uniqueDiffOn_Icc hde.ordered s hs) ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))]
    exact hde.oYG (bXg E hsub) s hs W
  have hleft : bFV R a c U := hP.congr (by
    intro s hs
    simp only [U, if_pos hs.2])
  have hright : bFV R l r U := hQ.congr (by
    intro s hs
    dsimp only [U]
    split_ifs with hsc
    · exact (heq s ⟨hs.1, hsc⟩).symm
    · rfl)
  refine ⟨har, hUC, hU, E, ?_⟩
  intro s hs W
  by_cases hsc : s ≤ c
  · exact hlocal hleft (Icc_subset_Icc le_rfl hcr.le) s ⟨hs.1, hsc⟩ W
  · exact hlocal hright (Icc_subset_Icc hal le_rfl) s
      ⟨hlc.le.trans (le_of_not_ge hsc), hs.2⟩ W
theorem vAm (R : agU G p) :
    luT (bFV R) where
  restrict hac hcd hdb h := h.restrict hac hcd hdb
  paste hal hlc hcr hP hQ heq := vAB hal hlc hcr hP hQ heq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
theorem lvB
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (x : G.jN.wA b)
    (v : Qb (gI n) (t, x)) :
    G.e9.aou ((G.jN.cylinder b).tol9 (t, x))
      (mfderiv (gI n) (gI n)
        (G.jN.cylinder b).tol9 (t, x) v) =
      (G.jN.metric b).abS t x v.2 := by
  let D := G.oZ.interval (G.jN.interval b)
  have ht : v.1 = D.aWs t v.1 • D.apD t := by
    apply (D.aWs t).injective
    simp only [map_smul, ayA.apD,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hd := mfderiv_prod_eq_add_apply (p := (t, x))
    ((G.jN.cylinder b).smooth.mdifferentiableAt (by simp)) (v := (v.1, v.2))
  rw [ht, map_smul, (G.jN.cylinder b).bqJ,
    ← (G.jN.metric b).abS_eq] at hd
  change G.e9.aou _
    (mfderiv (gI n) (gI n)
      (G.jN.cylinder b).tol9 (t, x) (v.1, v.2)) = _
  rw [ht, hd, map_add, map_smul, iih,
    smul_zero, zero_add, G.e9.bIL]
theorem jFD
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b} {J : Set ℝ} {s : ℝ}
    (hβ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) β J s)
    (hJ : UniqueDiffWithinAt ℝ J s) :
    bcs G (fun r => (G.jN.cylinder b).tol9 (β r)) J s =
      (G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin (fun r => (β r).2.val) J s) := by
  have hd := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp_mfderivWithin s
      ((G.jN.cylinder b).smooth.mdifferentiableAt (by simp))
      hβ hJ.uniqueMDiffWithinAt)
  have hsp := congrArg (fun L => (L (1 : ℝ)).2)
    (mfderivWithin_prodMk hβ.fst hβ.snd hJ.uniqueMDiffWithinAt)
  change (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) β J s (1 : ℝ)).2 =
    mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) (fun r => (β r).2) J s (1 : ℝ) at hsp
  rw [(G.jN.wA b).oZo hβ.snd hJ] at hsp
  unfold bcs
  dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply] at hd
  erw [hd, lvB b, hsp]
private theorem lvC {q r : G.Point} (h : q = r)
    {v : Qb (gI n) q} {w : Qb (gI n) r}
    (hv : HEq v w) :
    HEq (G.e9.aou q v) (G.e9.aou r w) := by
  cases h
  cases hv
  rfl
theorem d9d {γ β : ℝ → G.Point} {J : Set ℝ}
    (h : EqOn γ β J) {s : ℝ} (hs : s ∈ J) :
    HEq (bcs G γ J s) (bcs G β J s) := by
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := gI n) h hs
  unfold bcs
  apply lvC (G := G) (h hs)
  exact heq_of_eq (congrArg (fun L => L (1 : ℝ)) hd)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
theorem vzI {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hη : Qp ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ tsupport η, ∀ v ∈ Ioo (-r) r,
      (lift (R.curve s)).2.val + v • η s ∈ G.jN.wA b := by
  let J := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∩ R.curve ⁻¹' U
  have hR : Qi R.curve (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :=
    R.smooth.continuousOn.mono (Ioo_subset_Icc_self.trans R.adn)
  have hJ : IsOpen J := hR.isOpen_inter_preimage isOpen_Ioo hU
  have hL : Qi (fun s => lift (R.curve s)) J :=
    hlift.continuousOn.comp (hR.mono inter_subset_left) (fun _ hs => hs.2)
  have hshift : Qi
      (fun z : ℝ × ℝ => (lift (R.curve z.1)).2.val + z.2 • η z.1) (J ×ˢ univ) :=
    ((continuous_subtype_val.comp_continuousOn hL.snd).comp continuousOn_fst
      (fun _ hz => hz.1)).add
        (continuousOn_snd.smul (hη.continuous.comp continuous_fst).continuousOn)
  let Ω := (J ×ˢ univ) ∩
    (fun z : ℝ × ℝ => (lift (R.curve z.1)).2.val + z.2 • η z.1) ⁻¹'
      (G.jN.wA b : Set (Qa ℝ (Fin n)))
  have hΩ : IsOpen Ω :=
    hshift.isOpen_inter_preimage (hJ.prod isOpen_univ) (G.jN.wA b).isOpen
  have hK : Qh (tsupport η) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport η) (hsupport.trans Ioo_subset_Icc_self)
  have hzero : tsupport η ×ˢ {(0 : ℝ)} ⊆ Ω := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    have hv0 : v = 0 := mem_singleton_iff.mp hv
    refine ⟨⟨⟨hsupport hs, hsrc s hs⟩, mem_univ v⟩, ?_⟩
    change (lift (R.curve s)).2.val + v • η s ∈ G.jN.wA b
    simpa only [hv0, zero_smul, add_zero] using (lift (R.curve s)).2.property
  obtain ⟨r, hr, _, hKr⟩ := M08.gzP hK hΩ hzero zero_lt_one
  exact ⟨r, hr, fun s hs v hv => (hKr (show (s, v) ∈ tsupport η ×ˢ Ioo (-r) r
    from ⟨hs, hv⟩)).2⟩
theorem jE5 (j5 : aaM.{u} n)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qp ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U) :
    ∃ V : aoo G p R, b1C V ∧
      ∀ s v, V.wJ s v = bI1 R b lift η (s, v) := by
  obtain ⟨r, hr, hshift⟩ := vzI R b lift η hU hlift hη
    hsupport hsrc
  have hH := vzJ R b lift η hU hlift hright hη
    hsupport hsrc hshift
  have lB : ∀ s ∈ nU τ₁ τ₂, ∀ v ∈ Ioo (-r) r,
      G.e9.rW (bI1 R b lift η (s, v)) = T - s ^ 2 := by
    intro s hs v _
    apply vzK R b lift η (fun t ht => ?_) hs
    exact ((G.jN.cylinder b).asE (lift (R.curve t))).symm.trans
      (congrArg G.e9.rW (hright _ (hsrc t ht)))
  have hzero := vzL R b lift η (fun s hs => hright _ (hsrc s hs))
  refine ⟨gzQ j5 R (bI1 R b lift η) r hr hH lB hzero,
    ?_, fun _ _ => rfl⟩
  apply oYv
  · intro v _
    have hs : Real.sqrt τ₁ ∉ tsupport η := fun hs => (lt_irrefl _ (hsupport hs).1)
    rw [d83 R b lift η hs,
      R.agrees _ ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩, Real.sq_sqrt p.akW]
  · intro v _
    have hs : Real.sqrt τ₂ ∉ tsupport η := fun hs => (lt_irrefl _ (hsupport hs).2)
    rw [d83 R b lift η hs,
      R.agrees _ ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩,
      Real.sq_sqrt (p.akW.trans p.ad4.le)]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
private theorem dor (V : aoo G p R) :
    IsOpen V.afZ := by
  rw [V.afZ_eq]
  exact isOpen_Ioo
private theorem iiu (V : aoo G p R) :
    (0 : ℝ) ∈ V.afZ := by
  rw [V.afZ_eq]
  exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
theorem oYn (V : aoo G p R) :
    Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × ℝ => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (V.wJ z.1 z.2)
          (cmw V z.1 z.2))
      (nU τ₁ τ₂ ×ˢ V.afZ) := by
  have hI : Qz ℝ (nU τ₁ τ₂) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have afm := V.azM.mono V.aA2
  have aks := afm.luy hI (dor V) (1 : ℝ)
      (k := ∞) (by simp)
  have r8 : Qn (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qu (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj
          (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  exact r8.comp_contMDiffOn aks
theorem oYo (V : aoo G p R) :
    Qe (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (R.curve s) (axO V s))
      (nU τ₁ τ₂) := by
  have hv := (oYn V).comp
    (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn
      (fun _ hs => ⟨hs, iiu V⟩)
  apply hv.congr
  intro s _
  apply Bundle.TotalSpace.ext (V.a0M s).symm
  simp only [axO, cmw, Function.comp_apply, id_eq]
  have aeF {q r : G.Point} (h : q = r) (v : G.Horizontal q) :
      HEq (h.symm ▸ v : G.Horizontal r) v := by
    cases h
    rfl
  exact aeF (V.a0M s) _
theorem vzr (V : aoo G p R) :
    Nonempty (ahK G R.curve
      (nU τ₁ τ₂) (axO V)) :=
  dok (Real.sqrt_lt_sqrt p.akW p.ad4)
    (oYo V)
theorem vzs (V : aoo G p R)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    Nonempty (ahK G (fun u => V.wJ s u)
      V.afZ (cmw V s)) := by
  apply gzN (dor V)
  exact (oYn V).comp
    ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
      (fun _ hu => ⟨hs, hu⟩)
theorem cgG (V : aoo G p R) :
    Nonempty (a0L V) := by
  classical
  obtain ⟨vzt⟩ := dCl R
  obtain ⟨vzu⟩ := vzr V
  exact ⟨{
    bXf := vzt
    aD9 := vzu
    c1o := fun _ hs => Classical.choice (vzs V hs)
  }⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
noncomputable def b6d (V : aoo G p R) (s u : ℝ) :
    G.Horizontal (V.wJ s u) :=
  G.e9.aou (V.wJ s u)
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) (fun r => V.wJ r u)
      (nU τ₁ τ₂) s (1 : ℝ))
theorem oYt (V : aoo G p R) :
    Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × ℝ => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (V.wJ z.1 z.2) (b6d V z.1 z.2))
      (nU τ₁ τ₂ ×ˢ V.afZ) := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have aks := (V.azM.mono V.aA2).gzO
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)) hP.uniqueDiffOn
    (1 : ℝ) (k := ∞) (by simp)
  have r8 : Qn (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qu (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  exact r8.comp_contMDiffOn aks
theorem vzC (V : aoo G p R)
    {u τ : ℝ} (hu : u ∈ V.afZ) (hτ : τ ∈ Set.Ioo τ₁ τ₂) :
    Qt (𝓘(ℝ, ℝ)) (gI n) (fun r => V.family r u) τ := by
  by_contra hnot
  have hz := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1)
    (mfderiv_zero_of_not_mdifferentiableAt hnot)
  change mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun r => V.family r u) τ (1 : ℝ) = 0 at hz
  rw [V.fP4 u hu τ hτ] at hz
  let dt : ahC n →L[ℝ] ℝ :=
    mfderiv (gI n) 𝓘(ℝ) G.e9.rW (V.family τ u)
  have ht := congrArg dt hz
  have hc : dt (G.e9.ajt (V.family τ u)) = 1 :=
    G.e9.ajt_normalized (V.family τ u)
  have hv : dt (V.dbK u τ).val = 0 := (V.dbK u τ).property
  norm_num only [map_add, map_neg, map_zero, hc, hv, add_zero, neg_eq_zero, one_ne_zero] at ht
private theorem vzD (V : aoo G p R)
    {s u : ℝ} (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hu : u ∈ V.afZ) :
    mfderivWithin (𝓘(ℝ, ℝ)) (gI n) (fun r => V.wJ r u)
        (nU τ₁ τ₂) s (1 : ℝ) =
      (2 * s) • mfderiv (𝓘(ℝ, ℝ)) (gI n)
        (fun r => V.family r u) (s ^ 2) (1 : ℝ) := by
  have hs0 : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
  have hτ : s ^ 2 ∈ Set.Ioo τ₁ τ₂ :=
    ⟨Real.lt_sq_of_sqrt_lt hs.1, (Real.lt_sqrt hs0.le).mp hs.2⟩
  have iJ : (fun r => V.wJ r u) =ᶠ[𝓝 s] fun r => V.family (r ^ 2) u :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
      (fun r hr => V.azL r ⟨hr.1.le, hr.2.le⟩ u hu)
  have hg := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1)
    (iJ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n))
  have hw := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1)
    (mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := gI n)
      (f := fun r => V.wJ r u) (Icc_mem_nhds hs.1 hs.2))
  have hsq : Qm (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have fP8 : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2) s (1 : ℝ) = 2 * s := by
    have hm := hsq.hasFDerivAt.hasMFDerivAt.mfderiv
    have hv := congrArg (fun L : Qb (𝓘(ℝ, ℝ)) s →L[ℝ]
      Qb (𝓘(ℝ, ℝ)) (s ^ 2) => L 1) hm
    change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s)) (1 : ℝ) at hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hv
  have anc : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (2 * s) • (1 : Qb (𝓘(ℝ, ℝ)) s) := by
    rw [fP8]
    simp
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ => r ^ 2)
    (g := fun r => V.family r u) (vzC V hu hτ)
    hsq.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [anc, map_smul] at hchain
  exact hw.trans (hg.trans hchain)
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal r) : (h.symm ▸ v : G.Horizontal q).val = v.val := by
  cases h
  rfl
theorem vzE (V : aoo G p R)
    {s u : ℝ} (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hu : u ∈ V.afZ) :
    b6d V s u =
      (V.azL s ⟨hs.1.le, hs.2.le⟩ u hu).symm ▸
        ((2 * s) • V.dbK u (s ^ 2)) := by
  apply Subtype.ext
  rw [cIK (V.azL s ⟨hs.1.le, hs.2.le⟩ u hu)]
  unfold b6d
  rw [vzD V hs hu, V.azL s ⟨hs.1.le, hs.2.le⟩ u hu]
  have hs0 : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
  rw [V.fP4 u hu (s ^ 2)
    ⟨Real.lt_sq_of_sqrt_lt hs.1, (Real.lt_sqrt hs0.le).mp hs.2⟩,
    map_smul, map_add, map_neg, iih,
    neg_zero, zero_add, G.e9.bIL]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
theorem oZM (j5 : aaM.{u} n)
    (hmin : ajV p) :
    Qe (𝓘(ℝ, ℝ)) (gI n) ∞ p.curve (Ioo τ₁ τ₂) := by
  intro t ht
  obtain ⟨b, U, lift, hU, htU, hlift, hright, _⟩ := cbj G (p.curve t)
  let J := Ioo τ₁ τ₂ ∩ p.curve ⁻¹' U
  have hJ : IsOpen J := p.a2Y.continuousOn.isOpen_inter_preimage isOpen_Ioo hU
  have htJ : t ∈ J := ⟨ht, htU⟩
  obtain ⟨a, c, jDP, ii0, dCv⟩ := exists_Icc_mem_subset_of_mem_nhds (hJ.mem_nhds htJ)
  have hac : a < c := (Icc_mem_nhds_iff.mp ii0).1.trans (Icc_mem_nhds_iff.mp ii0).2
  have hu := (oZN p b lift (lift (p.curve t)).2 j5 hmin
    hU hlift hright hJ inter_subset_left (fun _ hs => hs.2) hac dCv).1
  have hs : ContMDiffWithinAt (𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun s => (lift (p.curve s)).2) (Icc a c) t :=
    (ContMDiffWithinAt.subtypeVal_comp_iff (G.jN.wA b) _ _ t).mp
      (hu.contMDiffOn t jDP)
  have hθ := iiX p b lift hright
    (show J ⊆ Icc τ₁ τ₂ from inter_subset_left.trans Ioo_subset_Icc_self)
    (fun _ hs => hs.2)
  have hpair := ((hθ t htJ).contMDiffAt (hJ.mem_nhds htJ)).prodMk (hs.contMDiffAt ii0)
  have aAA := (G.jN.cylinder b).smooth.contMDiffAt.comp t hpair
  have heq : p.curve =ᶠ[𝓝 t]
      (fun s => (G.jN.cylinder b).tol9 (lift (p.curve s))) := by
    filter_upwards [hJ.mem_nhds htJ] with s hs
    exact (hright _ hs.2).symm
  exact (aAA.congr_of_eventuallyEq heq).contMDiffWithinAt
theorem vC0 (j5 : aaM.{u} n)
    (hmin : ajV p) :
    Qe (𝓘(ℝ, ℝ)) ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (p.curve s) (p.zP s)) (Ioo τ₁ τ₂) := by
  have hv := lvz isOpen_Ioo.uniqueDiffOn
    (oZM p j5 hmin)
  apply hv.congr
  intro s hs
  simp only [eQK p hs, bcs,
    aEb, mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)]
theorem vC1 (j5 : aaM.{u} n)
    (hmin : ajV p) :
    Nonempty (ahK G p.curve (Ioo τ₁ τ₂) p.zP) :=
  gzN isOpen_Ioo
    (vC0 p j5 hmin)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
private noncomputable local instance cIM :
    Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qg
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qg (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qk ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vA5 (x₀ : G.jN.wA b)
    (j5 : aaM.{u} n) {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {J : Set ℝ} (hJ : IsOpen J) (hJsub : J ⊆ Ioo τ₁ τ₂)
    (hsrc : ∀ t ∈ J, p.curve t ∈ U) {s : ℝ} (hs : s ∈ J) (hη : ContDiff ℝ ∞ η) :
    let u := fun t => (lift (p.curve t)).2.val
    let B := bTo (G.jN.wA b) (G.jN.metric b).metric
      T x₀
    let V := cgH b (fun t => (lift (p.curve t)).1) x₀
    HasDerivAt (fun v => aD5 G (bhw p b lift η v)
      (aEb G (bhw p b lift η v)) s)
      (M08.aAB B (s, u s) (η s) (deriv u s) (deriv u s) / 2 +
        B (s, u s) (deriv u s) (deriv η s) + M08.aAB V (s, u s) (η s)) 0 := by
  let u := fun t => (lift (p.curve t)).2.val
  let B := bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgH b (fun t => (lift (p.curve t)).1) x₀
  let Ω := J ×ˢ (G.jN.wA b : Set (EuclideanSpace ℝ (Fin n)))
  have hΩ : IsOpen Ω := hJ.prod (G.jN.wA b).isOpen
  have hpos : ∀ t ∈ J, 0 < t := fun _ ht => p.akW.trans_lt (hJsub ht).1
  have htime : ∀ t ∈ J, T - t ∈ (G.jN.interval b).domain := by
    intro t ht
    rw [← c1u p b lift hright (Ioo_subset_Icc_self (hJsub ht)) (hsrc t ht)]
    exact (lift (p.curve t)).1.property
  have hB : ContDiffOn ℝ ∞ B Ω := gzY
    (G.jN.wA b) (G.jN.metric b).metric (G.jN.metric b).smooth
      T x₀ hpos htime
  have hθ := iiX p b lift hright
    (hJsub.trans Ioo_subset_Icc_self) hsrc
  have hV : ContDiffOn ℝ ∞ V Ω :=
    jE6 b (fun t => (lift (p.curve t)).1) x₀ j5 hθ hpos
  have hmem : (s, u s) ∈ Ω := ⟨hs, (lift (p.curve s)).2.property⟩
  have hBd := M08.bPA hΩ B hB hmem
  have hVd := M08.bPA hΩ V hV hmem
  have zF := M08.gAe (fun z => B (s, z)) (fun z => V (s, z))
    (M08.aAB B (s, u s)) (M08.aAB V (s, u s))
    (u s) (η s) (deriv u s) (deriv η s) 0
    (by simpa only [zero_smul, add_zero] using hBd)
    (by simpa only [zero_smul, add_zero] using hVd)
    (fun v w => lvy
      (G.jN.wA b) (G.jN.metric b).metric T x₀ _ v w)
  simp only [zero_smul, add_zero] at zF
  apply zF.congr_of_eventuallyEq
  have hshift : ∀ᶠ v : ℝ in 𝓝 0, u s + v • η s ∈ G.jN.wA b := by
    have hc : ContinuousAt (fun v : ℝ => u s + v • η s) 0 := by fun_prop
    exact hc.preimage_mem_nhds ((G.jN.wA b).isOpen.mem_nhds
      (by
        change (lift (p.curve s)).2.val + (0 : ℝ) • η s ∈ G.jN.wA b
        rw [zero_smul, add_zero]
        exact (lift (p.curve s)).2.property))
  filter_upwards [hshift] with v hv
  have hp := (p.a2Y s (hJsub hs)).contMDiffAt (isOpen_Ioo.mem_nhds (hJsub hs))
  have heq : bhw p b lift η v =ᶠ[𝓝 s]
      cA3 p b lift η v := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (hU.mem_nhds (hsrc s hs))] with t ht
    exact fh6 p b lift η (hright _ ht) v
  rw [d86 heq]
  exact lvA p b lift η x₀ hU hlift hright hη (hJsub hs)
    (hsrc s hs) hv
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {α : ℝ × ℝ → G.Point} {J P : Set ℝ} {T s v : ℝ}
theorem oYR (j5 : aaM.{u} n)
    (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    (lB : ∀ z ∈ J ×ˢ P, G.e9.rW (α z) = T - z.1)
    (hs : s ∈ J) (hv : v ∈ P)
    (E : ahK G (fun u => α (s, u)) P (fun u => bfR α s u)) :
    Qm
      (fun u => aD5 G (fun r => α (r, u)) (fun r => bfR α r u) s)
      (Real.sqrt s *
        (aKR G (α (s, v)) (bq3 α s v).val +
        2 * G.e9.q8.inner (α (s, v)) (bfR α s v)
          (as7 G (fun u => α (s, u)) P
            (fun u => bfR α s u) E v))) v := by
  have hγ := (((hα _ ⟨hs, hv⟩).contMDiffAt ((hJ.prod hP).mem_nhds ⟨hs, hv⟩)).mdifferentiableAt
    (by simp)).comp v (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := ((H.bdO.mdifferentiable (by simp) (α (s, v))).hasMFDerivAt.comp v
    hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun u => afA G.wC (α (s, u)))
    (aKR G (α (s, v))
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => α (s, u)) v 1)) v at hscalar
  rw [← oZP hJ hP hα lB hs hv] at hscalar
  have d7 := iiA E E hv
    (hP.uniqueDiffOn v hv) hγ.mdifferentiableWithinAt
  rw [mfderivWithin_of_mem_nhds (hP.mem_nhds hv),
    oZR hJ hP hα lB hs hv, mul_zero, zero_mul, sub_zero,
    G.e9.q8.symm (α (s, v))
      (as7 G (fun u => α (s, u)) P
        (fun u => bfR α s u) E v)] at d7
  have hd := (hscalar.add (d7.hasDerivAt (hP.mem_nhds hv))).const_mul (Real.sqrt s)
  convert hd using 1 <;> first | rfl | ring
theorem oYS (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    (lB : ∀ z ∈ J ×ˢ P, G.e9.rW (α z) = T - z.1)
    (hs : s ∈ J) (hv : v ∈ P) (agR : 0 < s)
    (E : ahK G (fun r => α (r, v)) J (fun r => bfR α r v))
    (F : ahK G (fun r => α (r, v)) J (fun r => bq3 α r v)) :
    Qm
      (fun r => 2 * Real.sqrt r * G.e9.q8.inner (α (r, v))
        (bfR α r v) (bq3 α r v))
      ((1 / Real.sqrt s) * G.e9.q8.inner (α (s, v))
          (bfR α s v) (bq3 α s v) +
        2 * Real.sqrt s *
          (G.e9.q8.inner (α (s, v))
              (as7 G (fun r => α (r, v)) J
                (fun r => bfR α r v) E s) (bq3 α s v) +
            G.e9.q8.inner (α (s, v)) (bfR α s v)
              (as7 G (fun r => α (r, v)) J
                (fun r => bq3 α r v) F s) +
            2 * arB G.wC (α (s, v))
              (bfR α s v) (bq3 α s v))) s := by
  have hγ := (((hα _ ⟨hs, hv⟩).contMDiffAt ((hJ.prod hP).mem_nhds ⟨hs, hv⟩)).mdifferentiableAt
    (by simp)).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have d7 := iiA E F hs
    (hJ.uniqueDiffOn s hs) hγ.mdifferentiableWithinAt
  rw [mfderivWithin_of_mem_nhds (hJ.mem_nhds hs), vC6 hJ hP hα lB hs hv]
    at d7
  have aiL : Qm (fun r : ℝ => 2 * Real.sqrt r) (1 / Real.sqrt s) s := by
    convert (Real.hasDerivAt_sqrt agR.ne').const_mul 2 using 1 <;> first | rfl | ring
  convert aiL.mul (d7.hasDerivAt (hJ.mem_nhds hs)) using 1 <;> first | rfl | ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
theorem vCF {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hη : Qp ℝ ∞ η) {P : Set ℝ} {z : ℝ × ℝ}
    (hs : z.1 ∈ nU τ₁ τ₂) (hz : R.curve z.1 ∈ U)
    (hshift : (lift (R.curve z.1)).2.val + z.2 • η z.1 ∈ G.jN.wA b) :
    ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (c1p R b lift η) (nU τ₁ τ₂ ×ˢ P) z := by
  have hR : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun w : ℝ × ℝ => R.curve w.1) (nU τ₁ τ₂ ×ˢ P) z :=
    (R.smooth.mono R.adn _ hs).comp z contMDiffWithinAt_fst
      (fun _ hw => hw.1)
  have hL := ((hlift _ hz).contMDiffAt (hU.mem_nhds hz)).comp_contMDiffWithinAt z hR
  have hv : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Qa ℝ (Fin n))) ∞ (fun w : ℝ × ℝ => w.2 • η w.1)
      (nU τ₁ τ₂ ×ˢ P) z :=
    contMDiffWithinAt_snd.smul
      (hη.contMDiff.contMDiffAt.comp_contMDiffWithinAt z contMDiffWithinAt_fst)
  have hS := (((G.jN.wA b).dCp _ hshift).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hshift)).comp_contMDiffWithinAt
      z (hL.snd.prodMk hv)
  exact (G.jN.cylinder b).smooth.contMDiffAt.comp_contMDiffWithinAt z
    (hL.fst.prodMk hS)
theorem vCE {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qp ℝ ∞ η)
    (hsrc : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, R.curve s ∈ U)
    {P : Set ℝ}
    (hshift : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, ∀ v ∈ P,
      (lift (R.curve s)).2.val + v • η s ∈ G.jN.wA b) :
    Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (bI1 R b lift η) (nU τ₁ τ₂ ×ˢ P) := by
  have hbase : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => R.curve z.1) (nU τ₁ τ₂ ×ˢ P) :=
    (R.smooth.mono R.adn).comp contMDiffOn_fst (fun _ hz => hz.1)
  intro z hz
  by_cases hs : z.1 ∈ tsupport η
  · have hmem := hsrc z.1 ⟨hz.1, hs⟩
    have heq : bI1 R b lift η
        =ᶠ[𝓝[nU τ₁ τ₂ ×ˢ P] z] c1p R b lift η := by
      filter_upwards [(hbase z hz).continuousWithinAt.preimage_mem_nhdsWithin
        (hU.mem_nhds hmem)] with w hw
      exact eQI R b lift η (hright _ hw)
    exact (vCF R b lift η hU hlift hη hz.1 hmem
      (hshift _ ⟨hz.1, hs⟩ _ hz.2)).congr_of_eventuallyEq heq
        (eQI R b lift η (hright _ hmem))
  · have heq : bI1 R b lift η =ᶠ[𝓝 z] fun w => R.curve w.1 := by
      filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage continuous_fst).mem_nhds
        hs] with w hw
      exact d83 R b lift η hw
    exact (hbase z hz).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
end PoincareMT.k6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem wWe
    {J : Set ℝ} [Qr M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (T iE : ℝ) (hT : T ∈ J) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (jo : kD.{u}) :
    Nonempty (an6 F T iE) := by
  refine ⟨{
    lQY := ?_
    d7X := ?_
    fNH := ?_
    iir := ?_
    yVt := ?_
    qa6 := ?_
    c0N := ?_
    iis := ?_
    yVu := ?_
  }⟩
  · intro τ₁ τ₂ hτ₁ aj4 hτ₂ p₁ p₂
    exact acL.qa7
      jo hT ko acn hτ₁ aj4 hτ₂ p₁ p₂
  · intro τ₁ τ₂ _ _ hτ₂ p hp
    exact acL.qa8 jo ko acn hτ₂ p hp
  · intro τ₁ τ₂ _ _ hτ₂ p hp
    exact acL.gL5 jo ko acn hτ₂ p hp
  · intro τ₁ τ₂ _ _ hτ₂ p V
    exact acL.yVD jo ko hτ₂ V
  · intro τ₁ τ₂ _ _ hτ₂ p hp V
    have aCz := acL.qa8 jo ko acn hτ₂ p hp
    obtain ⟨R⟩ := acL.gL5 jo ko acn hτ₂ p aCz
    exact acL.yVE jo hp R V
  · intro τ₁ τ₂ hτ₁ _ hτ₂ p hp
    exact acL.yVF jo ko acn hτ₁ hτ₂ p hp
  · intro τ hτ aaJ p q
    exact acL.yVG
      (acL.qa7 jo hT ko acn le_rfl hτ aaJ p q)
  · intro τ₁ τ₂ _ _ hτ₂ p hp V
    obtain ⟨R⟩ := acL.gL5 jo ko acn hτ₂ p hp
    exact acL.yVH jo V R
  · intro τ₁ τ₂ _ _ _ p R Z
    exact acL.yVI F jo p R Z
end PoincareMT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
  {E : Type} [Qg E] [Qk ℝ E] [FiniteDimensional ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem mlG [Qr M]
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qb (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (f : E × ℝ → M) (U : Set (E × ℝ)) (hU : IsOpen U)
    (hf : Qe (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U)
    (x0 v : E) (ahG : ∀ s ∈ Set.Icc 0 (Real.sqrt b), (x0, s) ∈ U)
    (hcenter : ∀ s ∈ Set.Icc 0 (Real.sqrt b), f (x0, s) = A.wJ Z s) :
    fderiv ℝ (fun x ↦ ag4 F T 0 b (fun t ↦ f (x, Real.sqrt t))) x0 v =
      (F.metric (T - b)).inner (A.wJ Z (Real.sqrt b))
        (jV (A.wJ Z) (Real.sqrt b))
        (jV (fun r ↦ f (x0 + r • v, Real.sqrt b)) 0) -
      (F.metric T).inner p ((2 : ℝ) • Z)
        (jV (fun r ↦ f (x0 + r • v, 0)) 0) := by
  let B : E → ℝ := fun x ↦ ag4 F T 0 b (fun t ↦ f (x, Real.sqrt t))
  have hsmooth : Ql ℝ ∞ B x0 := by
    have h := f1Y F jo T iE aaJ ko
      f U hU hf (x0, b) ⟨hb, hmax⟩ (fun r hr ↦ ahG _
        ⟨mul_nonneg (Real.sqrt_nonneg b) hr.1,
          mul_le_of_le_one_right (Real.sqrt_nonneg b) hr.2⟩)
    exact h.comp x0 (contDiffAt_id.prodMk contDiffAt_const)
  have w8 : Qm (fun r : ℝ ↦ x0 + r • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x0
  have adD : Qm (fun r : ℝ ↦ B (x0 + r • v)) (fderiv ℝ B x0 v) 0 := by
    have hB : Qw ℝ B (x0 + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hsmooth.differentiableAt (by simp)
    simpa only [Function.comp_def, zero_smul, add_zero] using
      hB.hasFDerivAt.comp_hasDerivAt (0 : ℝ) w8
  let k : ℝ × ℝ → E × ℝ := fun z ↦ (x0 + z.2 • v, z.1)
  let U' := k ⁻¹' U
  have hk : Qp ℝ ∞ k :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_fst
  have hU' : IsOpen U' := hU.preimage hk.continuous
  have hf' : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ (f ∘ k) U' := by
    convert! hf.comp hk.contMDiff.contMDiffOn (fun _ hz ↦ hz) using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have iJ : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s ∈ Set.Icc 0 (Real.sqrt b), (s, r) ∈ U' := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hmem : (s, (0 : ℝ)) ∈ U' := by
      simpa only [U', Set.mem_preimage, k, zero_smul, add_zero] using ahG s hs
    exact continuous_swap.continuousAt.preimage_mem_nhds (hU'.mem_nhds hmem)
  obtain ⟨ρ, hρ, czd⟩ := Metric.mem_nhds_iff.mp iJ
  have agg : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ U' := by
    intro z hz
    apply czd (show z.2 ∈ Metric.ball (0 : ℝ) ρ from ?_) z.1 hz.1
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using hz.2
  have hc : ∀ s ∈ Set.Icc 0 (Real.sqrt b), (f ∘ k) (s, 0) = A.wJ Z s := by
    intro s hs
    simpa only [Function.comp_apply, k, zero_smul, add_zero] using hcenter s hs
  have fO := j2Y jo hL aaJ ko
    A Z b hb hmax (f ∘ k) U' hU' hf' ρ hρ agg hc
  exact adD.unique fO
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qr M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
  {E : Type} [Qg E] [Qk ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem y77
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qb (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (f : E × ℝ → M) (Ω : Set (E × ℝ)) (hΩ : IsOpen Ω)
    (hf : Qe (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f Ω)
    (ahG : ∀ s ∈ Set.Icc 0 (Real.sqrt b), ((0 : E), s) ∈ Ω)
    (hbase : ∀ s, f (0, s) = A.wJ Z s)
    (nT : ∀ x, f (x, 0) = p)
    (hbij : Function.Bijective (mfderiv (𝓘(ℝ, E)) (𝓡 n)
      (fun x ↦ f (x, Real.sqrt b)) 0)) :
    ∃ (B : cKD F T p (A.gamma Z b) b)
      (e : OpenPartialHomeomorph (E × ℝ) (M × ℝ)),
      ((0 : E), b) ∈ e.source ∧
      e.source ⊆ eXJ Ω iE ∧
      Set.EqOn e (fun z ↦ (f (z.1, Real.sqrt z.2), z.2)) e.source ∧
      B.neighborhood = e.target ∧
      Qe ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
        B.representative B.neighborhood ∧
      ∀ z ∈ e.source, B.representative (f (z.1, Real.sqrt z.2), z.2) =
        ag4 F T 0 z.2 (fun t ↦ f (z.1, Real.sqrt t)) /
          (2 * Real.sqrt z.2) := by
  let S := eXJ Ω iE
  have hzS : ((0 : E), b) ∈ S := by
    refine ⟨⟨hb, hmax⟩, fun r hr ↦ ahG _ ?_⟩
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) hr.1,
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hr.2⟩
  obtain ⟨e, hze, hsub, he, hinv⟩ := y78
    f Ω hΩ hf iE ((0 : E), b) hzS hbij
  have ao4 : f (0, Real.sqrt b) = A.gamma Z b := by
    rw [hbase, A.azL Z (Real.sqrt b)
      ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt hb.le hmax⟩, Real.sq_sqrt hb.le]
  have bEB : e (0, b) = (A.gamma Z b, b) := by
    simpa only [ao4] using he hze
  have qfZ : (A.gamma Z b, b) ∈ e.target := bEB ▸ e.map_source hze
  have y79 : e.symm (A.gamma Z b, b) = (0, b) := by
    rw [← bEB, e.left_inv hze]
  let Q : E × ℝ → ℝ := fun z ↦
    ag4 F T 0 z.2 (fun t ↦ f (z.1, Real.sqrt t)) / (2 * Real.sqrt z.2)
  have hQ : Qj ℝ ∞ Q S := by
    intro z hz
    have y8a := f1Y F jo T iE aaJ ko
      f Ω hΩ hf z hz.1 hz.2
    exact (y8a.div (contDiffAt_const.mul (contDiffAt_snd.sqrt hz.1.1.ne'))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hz.1.1).ne')).contDiffWithinAt
  let C : M × ℝ → ℝ := fun w ↦ Q (e.symm w)
  have hC : Qe ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞ C e.target :=
    hQ.contMDiffOn.comp hinv (fun w hw ↦ hsub (e.map_target hw))
  have acM (z : E × ℝ) (hz : z ∈ S) :
      aat F T p (f (z.1, Real.sqrt z.2)) z.2 ≤ Q z := by
    let D := (fun s : ℝ ↦ (z.1, s)) ⁻¹' Ω
    have hD : IsOpen D := hΩ.preimage (continuous_const.prodMk continuous_id)
    have hKD : Set.Icc 0 (Real.sqrt z.2) ⊆ D := by
      intro s hs
      have hc : 0 < Real.sqrt z.2 := Real.sqrt_pos.mpr hz.1.1
      have hr : s / Real.sqrt z.2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hc.le, (div_le_one hc).mpr hs.2⟩
      change (z.1, s) ∈ Ω
      simpa only [mul_div_cancel₀ s hc.ne'] using hz.2 (s / Real.sqrt z.2) hr
    have hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun s ↦ f (z.1, s)) D :=
      hf.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun _ hs ↦ hs)
    obtain ⟨P, hP, _⟩ := fND F jo T iE aaJ
      ko z.2 hz.1.1 hz.1.2 (fun s ↦ f (z.1, s)) D hD hKD hα
    have hP0 : P.curve 0 = p := by simp only [hP, Real.sqrt_zero, nT]
    have hPe : P.curve z.2 = f (z.1, Real.sqrt z.2) := congrFun hP z.2
    have h := cve hL hz.1.1 hz.1.2.le P hP0 hPe
    simpa only [hP, Q] using h
  have ayF : C (A.gamma Z b, b) = aat F T p (A.gamma Z b) b := by
    change Q (e.symm (A.gamma Z b, b)) = _
    rw [y79]
    have hact : ag4 F T 0 b (fun t ↦ f (0, Real.sqrt t)) = A.action Z b := by
      apply dEu F T 0 b hb.le
      intro t ht
      change f (0, Real.sqrt t) = A.gamma Z t
      rw [hbase, A.azL Z (Real.sqrt t)
        ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt ht.1.le (ht.2.trans hmax)⟩,
        Real.sq_sqrt ht.1.le]
    have qf0 := mkW (p := p) (q := A.gamma Z b)
      hL hb hmax.le (A.path Z b hb hmax)
      (by rw [A.aFA]; exact A.bfQ Z) (by rw [A.aFA]) hmin
    rw [A.aFA] at qf0
    exact (congrArg (fun a : ℝ ↦ a / (2 * Real.sqrt b)) hact).trans qf0.symm
  have hdom (w : M × ℝ) (hw : w ∈ e.target) : aat F T p w.1 w.2 ≤ C w := by
    have aae : (f ((e.symm w).1, Real.sqrt (e.symm w).2), (e.symm w).2) = w :=
      (he (e.map_target hw)).symm.trans (e.right_inv hw)
    have h := acM (e.symm w) (hsub (e.map_target hw))
    change aat F T p w.1 w.2 ≤ Q (e.symm w)
    convert h using 1
    exact congrArg₂ (fun x t ↦ aat F T p x t)
      (congrArg Prod.fst aae).symm (congrArg Prod.snd aae).symm
  have hcenter := hC.contMDiffAt (e.open_target.mem_nhds qfZ)
  have htime : ∃ d : ℝ, Qm (fun t ↦ C (A.gamma Z b, t)) d b := by
    have h := (hcenter.comp b (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt
    exact ⟨_, (h.differentiableAt (by simp)).hasDerivAt⟩
  let B : cKD F T p (A.gamma Z b) b := {
    neighborhood := e.target
    a5x := e.open_target
    aCc := qfZ
    representative := C
    touches := ayF
    dominates := hdom
    eQ7 := hcenter
    eQ8 := hC.comp
      (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hx ↦ hx)
    dSj := hcenter.comp (A.gamma Z b)
      (contMDiffAt_id.prodMk contMDiffAt_const)
    fUl_derivative := htime
  }
  refine ⟨B, e, hze, hsub, he, rfl, hC, ?_⟩
  intro z hz
  change Q (e.symm (f (z.1, Real.sqrt z.2), z.2)) = Q z
  have hez : e z = (f (z.1, Real.sqrt z.2), z.2) := he hz
  rw [← hez, e.left_inv hz]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qr M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y7S
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qb (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hqO : A.gamma Z b ∈ O)
    (hf : Qe (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (hdf : ∀ v : Qb (𝓡 n) (A.gamma Z b),
      mvfderiv (𝓡 n) f (A.gamma Z b) v =
        (F.metric (T - b)).inner (A.gamma Z b) (jV (A.gamma Z) b) v)
    (V : b2D F T 0 b (A.path Z b hb hmax))
    (hbase : V.toaqx.ac1 = A.wJ Z)
    (hpull : (fun u ↦ f (V.wJ (Real.sqrt b) u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u ↦ brw V.toaqx u / (2 * Real.sqrt b))) :
    ∃ D : aHY V.toaqx,
      (F.connection (T - b)).k8 f (A.gamma Z b)
        (atq V.toaqx (Real.sqrt b))
        (atq V.toaqx (Real.sqrt b)) =
          by1 V.toaqx D / (2 * Real.sqrt b) := by
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have hcK : c ∈ abF 0 b := ⟨Real.sqrt_le_sqrt hb.le, le_rfl⟩
  let I := V.toaqx.afZ
  have hI : IsOpen I := isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  let η := V.wJ c
  let S := brw V.toaqx
  let g : ℝ → ℝ := fun u ↦ f (η u)
  have hη : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ η I :=
    qeV V.toaqx c hcK
  have hη0 : η 0 = A.gamma Z b := by
    change V.toaqx.ac1 c = A.gamma Z b
    rw [hbase, A.azL Z c ⟨hc.le, Real.sqrt_lt_sqrt hb.le hmax⟩, hc2]
  have hS : Ql ℝ ∞ S 0 :=
    qeW jo aaJ ko hb hmax V.toaqx 0 h0I
  have hg : Ql ℝ ∞ g 0 :=
    ((hf.contMDiffAt (hO.mem_nhds (hη0.symm ▸ hqO))).comp 0
      (hη.contMDiffAt (hI.mem_nhds h0I))).contDiffAt
  obtain ⟨D, Q, hQ, aoW⟩ := hL.iis 0 b le_rfl hb hmax.le
    (A.path Z b hb hmax) (hL.d7X 0 b le_rfl hb hmax.le _ hmin) V.toaqx
  have hchain := qfX F (T - c ^ 2) η I hI hη
    (D.c1o c hcK) 0 h0I f O hO (hη0.symm ▸ hqO) hf
  change deriv (deriv g) 0 =
    (F.connection (T - c ^ 2)).k8 f (η 0)
      (atq V.toaqx c) (atq V.toaqx c) +
    mvfderiv (𝓡 n) f (η 0) (cCU V.toaqx D c hcK) at hchain
  rw [hc2, hη0, hdf] at hchain
  have abK : S =ᶠ[𝓝 (0 : ℝ)] (fun u ↦ (2 * c) * g u) := by
    filter_upwards [hpull] with u hu
    change g u = S u / (2 * c) at hu
    rw [hu, mul_div_cancel₀ _ (mul_pos zero_lt_two hc).ne']
  have hgd : Qm (deriv g) (deriv (deriv g) 0) 0 :=
    ((hg.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hgn : ∀ᶠ u in 𝓝 (0 : ℝ), Qw ℝ g u :=
    ((hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun u hu ↦ hu.differentiableAt (by simp))
  have y73 : (fun u ↦ (2 * c) * deriv g u) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun u ↦ (2 * c) * g u) := by
    filter_upwards [hgn] with u hu
    exact (hu.hasDerivAt.const_mul (2 * c)).deriv.symm
  have kJ : Qm (deriv S) ((2 * c) * deriv (deriv g) 0) 0 :=
    (hgd.const_mul (2 * c)).congr_of_eventuallyEq (abK.deriv.trans y73.symm)
  have adD := hQ.unique kJ
  rw [aoW, hchain,
    qe6 A Z b hb hmax V D hbase] at adD
  refine ⟨D, (eq_div_iff (mul_pos zero_lt_two hc).ne').mpr ?_⟩
  nlinarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qr M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem qfk {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) (p q : M) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    ∃ N : Set (M × ℝ), IsOpen N ∧ (q, b) ∈ N ∧
      N ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      ∃ B : M × ℝ → ℝ,
        Qe ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞ B N ∧
        B (q, b) = 2 * Real.sqrt b * aat F T p q b ∧
        ∀ w ∈ N, ∃ P : adA F T 0 w.2,
          P.curve 0 = p ∧ P.curve w.2 = w.1 ∧ ag4 F T 0 w.2 P.curve = B w := by
  obtain ⟨P, hP0, hPb, eOX, hPl⟩ := hL.c0N b hb hmax.le p q
  obtain ⟨R⟩ := hL.fNH 0 b le_rfl hb hmax.le P
    (hL.d7X 0 b le_rfl hb hmax.le P eOX)
  let H := Real.sqrt b
  have hH : 0 < H := Real.sqrt_pos.mpr hb
  let γ : ℝ → M := fun r ↦ R.path.curve (H * r)
  let D := (fun r : ℝ ↦ H * r) ⁻¹' R.path.domain
  have hi : Qp ℝ ∞ (fun r : ℝ ↦ H * r) := contDiff_const.mul contDiff_id
  have hD : IsOpen D := R.path.acq.preimage hi.continuous
  have hI : Set.Icc (0 : ℝ) 1 ⊆ D := by
    intro r hr
    apply R.path.adn
    simpa only [abF, Real.sqrt_zero] using
      (show H * r ∈ Set.Icc 0 H from
        ⟨mul_nonneg hH.le hr.1, mul_le_of_le_one_right hH.le hr.2⟩)
  have hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ D :=
    R.path.smooth.comp hi.contMDiff.contMDiffOn (fun _ hr ↦ hr)
  have hγ0 : γ 0 = p := by
    have hr := R.path.agrees 0 (by simp [abF, Real.sqrt_nonneg b])
    have hr' : R.path.curve 0 = P.curve 0 := by simpa only [zero_pow two_ne_zero] using hr
    simpa only [γ, mul_zero] using hr'.trans hP0
  have hγ1 : γ 1 = q := by
    have hr := R.path.agrees H (by simp [abF, H, Real.sqrt_nonneg b])
    have hr' : R.path.curve H = P.curve b := by
      simpa only [H, Real.sq_sqrt hb.le] using hr
    simpa only [γ, mul_one] using hr'.trans hPb
  obtain ⟨f, U, V, hU, hV, hyV, bP9, hVU, hf, hstart, j6, hcenter⟩ :=
    qf7 γ D hD hI hγ
  simp only [hγ0] at hstart
  simp only [hγ1] at hyV bP9 j6 hcenter
  let e := chartAt E q
  let c : M × ℝ → E × ℝ := fun w ↦ (e w.1, w.2)
  let iFE : Set (M × ℝ) := e.source ×ˢ Set.univ
  let A : E × ℝ → ℝ := fun z ↦ ag4 F T 0 z.2
    (fun τ ↦ f (z.1, Real.sqrt τ / Real.sqrt z.2))
  let N := iFE ∩ c ⁻¹' (V ×ˢ Set.Ioo 0 iE)
  let B : M × ℝ → ℝ := fun w ↦ A (c w)
  have hc : Qe ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, E × ℝ)) ∞ c iFE :=
    (contMDiffOn_chart.comp contMDiffOn_fst (fun w hw ↦ hw.1)).prodMk_space contMDiffOn_snd
  have hN : IsOpen N := hc.continuousOn.isOpen_inter_preimage
    (e.open_source.prod isOpen_univ) (hV.prod isOpen_Ioo)
  have hqN : (q, b) ∈ N := ⟨⟨mem_chart_source E q, Set.mem_univ _⟩, hyV, hb, hmax⟩
  have hA : Qj ℝ ∞ A (V ×ˢ Set.Ioo 0 iE) :=
    qfV F jo T iE aaJ ko f U hU hf V hV hVU
  have hB : Qe ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞ B N :=
    hA.contMDiffOn.comp (hc.mono Set.inter_subset_left) (fun w hw ↦ hw.2)
  refine ⟨N, hN, hqN, (fun w hw ↦ ⟨Set.mem_univ _, hw.2.2⟩), B, hB, ?_, ?_⟩
  · have heq : Set.EqOn (fun τ ↦ f (e q, Real.sqrt τ / H)) P.curve (Set.Ioo 0 b) := by
      intro τ hτ
      have hr : Real.sqrt τ / H ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Real.sqrt_nonneg _) hH.le,
          (div_le_one hH).mpr (Real.sqrt_le_sqrt hτ.2.le)⟩
      change f ((chartAt E q) q, Real.sqrt τ / H) = P.curve τ
      rw [hcenter (Real.sqrt τ / H) hr]
      change R.path.curve (H * (Real.sqrt τ / H)) = P.curve τ
      rw [mul_div_cancel₀ _ hH.ne']
      have hs : Real.sqrt τ ∈ abF 0 b := by
        simpa only [abF, Real.sqrt_zero] using
          (show Real.sqrt τ ∈ Set.Icc 0 (Real.sqrt b) from
            ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hτ.2.le⟩)
      simpa only [Real.sq_sqrt hτ.1.le] using R.path.agrees (Real.sqrt τ) hs
    have afT := dEu F T 0 b hb.le _ P.curve heq
    change ag4 F T 0 b (fun τ ↦ f (e q, Real.sqrt τ / H)) = _
    rw [afT, hPl, mul_div_cancel₀ _ (mul_pos zero_lt_two hH).ne']
  · intro w hw
    obtain ⟨Q, hQ⟩ := qfW F jo T iE aaJ ko
      f U hU hf (e w.1) (fun r hr ↦ hVU ⟨hw.2.1, hr⟩) w.2 hw.2.2.1 hw.2.2.2
    refine ⟨Q, ?_, ?_, ?_⟩
    · simp only [hQ, Real.sqrt_zero, zero_div, hstart]
    · rw [hQ]
      change f (e w.1, Real.sqrt w.2 / Real.sqrt w.2) = w.1
      rw [div_self (Real.sqrt_pos.mpr hw.2.2.1).ne', j6]
      exact e.left_inv hw.1.1
    · rw [hQ]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qr M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => TangentSpace (𝓡 n) p × ℝ
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem y7Y
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z0 : TangentSpace (𝓡 n) p)
    (b0 : ℝ) (hb0 : 0 < b0) (cbd : b0 < iE) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    let e := chartAt E (A.gamma Z0 b0)
    ∃ (W : Set P) (V : Set (P × E)) (C : (P × E) × ℝ → ℝ),
      IsOpen W ∧ (Z0, b0) ∈ W ∧ W ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      IsOpen V ∧ V ⊆ W ×ˢ e.target ∧
      ContDiffOn ℝ ∞ C (V ×ˢ Set.Ioo 0 iE) ∧
      ∀ a ∈ W, A.gamma a.1 a.2 ∈ e.source ∧ (a, e (A.gamma a.1 a.2)) ∈ V ∧
        ∀ (ha : 0 < a.2) (hmax : a.2 < iE),
          aEx F T 0 a.2 (A.path a.1 a.2 ha hmax) →
          ∃ B : cKD F T p (A.gamma a.1 a.2) a.2,
            B.representative = fun w ↦ C ((a, e w.1), w.2) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace (𝓡 n) : M → Type _) p
  let e := chartAt E (A.gamma Z0 b0)
  let S : Set (P × ℝ) := (Set.univ ×ˢ Set.Ioo 0 iE) ×ˢ Set.univ
  let Φ : P × ℝ → TangentSpace (𝓡 n) p × ℝ :=
    fun z ↦ (z.1.1, Real.sqrt z.1.2 * z.2)
  let D := S ∩ Φ ⁻¹' A.awH
  let γ : P × ℝ → M := fun z ↦ A.wJ z.1.1 (Real.sqrt z.1.2 * z.2)
  have hS : IsOpen S := (isOpen_univ.prod isOpen_Ioo).prod isOpen_univ
  have hΦ : ContDiffOn ℝ ∞ Φ S := contDiff_fst.fst.contDiffOn.prodMk
    ((contDiff_fst.snd.contDiffOn.sqrt (fun z hz ↦ hz.1.2.1.ne')).mul contDiffOn_snd)
  have hD : IsOpen D := hΦ.continuousOn.isOpen_inter_preimage hS A.aKW
  have hA : ContMDiffOn (𝓘(ℝ, TangentSpace (𝓡 n) p × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.wJ z.1 z.2) A.awH := by
    convert! A.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hγ : ContMDiffOn (𝓘(ℝ, P × ℝ)) (𝓡 n) ∞ γ D :=
    hA.comp (hΦ.mono Set.inter_subset_left).contMDiffOn (fun z hz ↦ hz.2)
  have hI : ∀ r ∈ Set.Icc (0 : ℝ) 1, ((Z0, b0), r) ∈ D := by
    intro r hr
    refine ⟨⟨⟨Set.mem_univ _, hb0, cbd⟩, Set.mem_univ _⟩, ?_⟩
    exact A.aA2 ⟨Set.mem_univ _, mul_nonneg (Real.sqrt_nonneg _) hr.1,
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hr.2).trans_lt
        (Real.sqrt_lt_sqrt hb0.le cbd)⟩
  have y7Z (a : P) : γ (a, 0) = p := by
    simp only [γ, mul_zero, A.bFX]
  have cX7 (a : P) (ha : 0 < a.2) (hmax : a.2 < iE) :
      γ (a, 1) = A.gamma a.1 a.2 := by
    dsimp only [γ]
    rw [mul_one, A.azL a.1 (Real.sqrt a.2)
      ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt ha.le hmax⟩, Real.sq_sqrt ha.le]
  obtain ⟨f, Ω, V, W, hΩ, hV, hW, haW, haV, hVe, hVΩ, hf,
      hstart, j6, hWD, r7, hcenter⟩ :=
    y70 γ D hD hγ (Z0, b0) hI
  have y71 := cX7 (Z0, b0) hb0 cbd
  rw [y71] at haV hVe j6 r7 hcenter
  have hWt : W ⊆ Set.univ ×ˢ Set.Ioo 0 iE := by
    intro a ha
    exact (hWD (show (a, (0 : ℝ)) ∈ W ×ˢ Set.Icc 0 1 from
      ⟨ha, le_rfl, zero_le_one⟩)).1.1
  have cZ8 (a : P) (ha : a ∈ W) : (a, e (A.gamma a.1 a.2)) ∈ V := by
    have h := r7 a ha
    rwa [cX7 a (hWt ha).2.1 (hWt ha).2.2] at h
  have hsource (a : P) (ha : a ∈ W) : A.gamma a.1 a.2 ∈ e.source := by
    have hy : e (A.gamma a.1 a.2) ∈ e.target := (hVe (cZ8 a ha)).2
    have heq : e.symm (e (A.gamma a.1 a.2)) = A.gamma a.1 a.2 := by
      have h := hcenter a ha 1 ⟨zero_le_one, le_rfl⟩
      rw [cX7 a (hWt ha).2.1 (hWt ha).2.2, j6] at h
      exact h
    rw [← heq]
    exact e.map_target hy
  let L : (P × E) × ℝ → ℝ := fun z ↦ ag4 F T 0 z.2
    (fun t ↦ f (z.1, Real.sqrt t / Real.sqrt z.2))
  let C : (P × E) × ℝ → ℝ := fun z ↦ L z / (2 * Real.sqrt z.2)
  have y72 : ContDiffOn ℝ ∞ L (V ×ˢ Set.Ioo 0 iE) :=
    qfV F jo T iE aaJ ko f Ω hΩ hf V hV hVΩ
  have hroot : ContDiffOn ℝ ∞ (fun z : (P × E) × ℝ ↦ Real.sqrt z.2)
      (V ×ˢ Set.Ioo 0 iE) := contDiffOn_snd.sqrt (fun z hz ↦ hz.2.1.ne')
  have hC : ContDiffOn ℝ ∞ C (V ×ˢ Set.Ioo 0 iE) :=
    y72.div (contDiffOn_const.mul hroot)
      (fun z hz ↦ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hz.2.1)).ne')
  refine ⟨W, V, C, hW, haW, hWt, hV, hVe, hC, ?_⟩
  intro a ha
  refine ⟨hsource a ha, cZ8 a ha, ?_⟩
  intro ht hmax hmin
  let q := A.gamma a.1 a.2
  let c : M × ℝ → (P × E) × ℝ := fun w ↦ ((a, e w.1), w.2)
  let iFE : Set (M × ℝ) := e.source ×ˢ Set.univ
  let N := iFE ∩ c ⁻¹' (V ×ˢ Set.Ioo 0 iE)
  let B : M × ℝ → ℝ := fun w ↦ C (c w)
  have hc : ContMDiffOn ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, (P × E) × ℝ)) ∞ c iFE :=
    (contMDiffOn_const.prodMk_space
      (contMDiffOn_chart.comp contMDiffOn_fst (fun w hw ↦ hw.1))).prodMk_space contMDiffOn_snd
  have hN : IsOpen N := hc.continuousOn.isOpen_inter_preimage
    (e.open_source.prod isOpen_univ) (hV.prod isOpen_Ioo)
  have hqN : (q, a.2) ∈ N := ⟨⟨hsource a ha, Set.mem_univ _⟩, cZ8 a ha, ht, hmax⟩
  have hB : ContMDiffOn ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞ B N :=
    hC.contMDiffOn.comp (hc.mono Set.inter_subset_left) (fun w hw ↦ hw.2)
  have g9P := hB.contMDiffAt (hN.mem_nhds hqN)
  have ep0 : ∃ d : ℝ, HasDerivAt (fun s ↦ B (q, s)) d a.2 := by
    have h := (g9P.comp a.2 (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt
    exact ⟨_, (h.differentiableAt (by simp)).hasDerivAt⟩
  refine ⟨{
    neighborhood := N
    a5x := hN
    aCc := hqN
    representative := B
    touches := ?_
    dominates := ?_
    eQ7 := g9P
    eQ8 := hB.comp
      (contMDiffOn_id.prodMk contMDiffOn_const) (fun x hx ↦ hx)
    dSj := g9P.comp q (contMDiffAt_id.prodMk contMDiffAt_const)
    fUl_derivative := ep0 }, rfl⟩
  · have heq : Set.EqOn (fun t ↦ f ((a, e q), Real.sqrt t / Real.sqrt a.2))
        (A.gamma a.1) (Set.Ioo 0 a.2) := by
      intro t htt
      have hr : Real.sqrt t / Real.sqrt a.2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
          (div_le_one (Real.sqrt_pos.mpr ht)).mpr (Real.sqrt_le_sqrt htt.2.le)⟩
      have h := hcenter a ha (Real.sqrt t / Real.sqrt a.2) hr
      rw [cX7 a ht hmax] at h
      change f ((a, e q), Real.sqrt t / Real.sqrt a.2) =
        A.wJ a.1 (Real.sqrt a.2 * (Real.sqrt t / Real.sqrt a.2)) at h
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr ht).ne',
        A.azL a.1 (Real.sqrt t)
          ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt htt.1.le (htt.2.trans hmax)⟩,
        Real.sq_sqrt htt.1.le] at h
      exact h
    change ag4 F T 0 a.2
      (fun t ↦ f ((a, e q), Real.sqrt t / Real.sqrt a.2)) / (2 * Real.sqrt a.2) = _
    rw [dEu F T 0 a.2 ht.le _ _ heq]
    exact ((iFq hL A a.1 a.2 ht hmax).mpr hmin).symm
  · intro w hw
    obtain ⟨Q, hQ⟩ := qfW F jo T iE aaJ ko
      f Ω hΩ hf (a, e w.1) (fun r hr ↦ hVΩ ⟨hw.2.1, hr⟩)
      w.2 hw.2.2.1 hw.2.2.2
    have hQ0 : Q.curve 0 = p := by
      rw [hQ]
      simpa only [Real.sqrt_zero, zero_div, hstart] using y7Z a
    have hQw : Q.curve w.2 = w.1 := by
      rw [hQ]
      change f ((a, e w.1), Real.sqrt w.2 / Real.sqrt w.2) = w.1
      have hwt : 0 < w.2 := hw.2.2.1
      rw [div_self (Real.sqrt_pos.mpr hwt).ne', j6]
      exact e.left_inv hw.1.1
    have h := cve hL hw.2.2.1 hw.2.2.2.le Q hQ0 hQw
    simpa only [hQ] using h
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem fVB {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (α : ℝ → M) (D : Set ℝ) (hD : IsOpen D) (hI : Set.Icc 0 (Real.sqrt b) ⊆ D)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D) :
    Qq (aM7 F T α) MeasureTheory.volume 0 (Real.sqrt b) := by
  let U := D ∩ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hU : IsOpen U := hD.inter isOpen_Ioo
  have hIU : Set.Icc 0 (Real.sqrt b) ⊆ U := by
    intro s hs
    exact ⟨hI hs, (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  exact ((ix1 F jo T iE aaJ ko α U hU
    (hα.mono Set.inter_subset_left) Set.inter_subset_right).continuousOn.mono hIU).intervalIntegrable_of_Icc
      (Real.sqrt_nonneg b)
theorem lkU {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (α β : ℝ → M) (D : Set ℝ) (hD : IsOpen D) (hI : Set.Icc 0 (Real.sqrt b) ⊆ D)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (hβ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β D)
    (c : ℝ) (hc : c ∈ Set.Ioo 0 (Real.sqrt b)) (heq : α c = β c)
    (η : ℝ) (hη : 0 < η) :
    ∃ P : adA F T 0 b, P.curve 0 = α 0 ∧ P.curve b = β (Real.sqrt b) ∧
      ag4 F T 0 b P.curve ≤
        (∫ s in 0..c, aM7 F T α s) +
          (∫ s in c..Real.sqrt b, aM7 F T β s) + η := by
  let U := D ∩ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hU : IsOpen U := hD.inter isOpen_Ioo
  have hIU : Set.Icc 0 (Real.sqrt b) ⊆ U := by
    intro s hs
    exact ⟨hI hs, (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hαU := hα.mono (show U ⊆ D from Set.inter_subset_left)
  have hβU := hβ.mono (show U ⊆ D from Set.inter_subset_left)
  obtain ⟨r, hr, hrc, hcr, C, hC, hjoin⟩ := l1N
    F jo T iE aaJ ko α β U hU hαU hβU Set.inter_subset_right
      (Real.sqrt b) c hIU hc heq
  let d := min (r / 2) (η / (8 * (C + 1)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have yJ : 4 * C * d ≤ η := by
    have hden : 0 < 8 * (C + 1) := by positivity
    have cQ : d * (8 * (C + 1)) ≤ η :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith [mul_nonneg hC hd.le]
  obtain ⟨γ, hγ, hleft, hright, hbound⟩ := hjoin d hd hdr
  obtain ⟨P, hP, fNI⟩ := fND F jo T iE
    aaJ ko b hb hmax γ U hU hIU hγ
  have hiα := fVB F jo T iE aaJ ko
    b hb hmax α U hU hIU hαU
  have hiβ := fVB F jo T iE aaJ ko
    b hb hmax β U hU hIU hβU
  have hiγ := fVB F jo T iE aaJ ko
    b hb hmax γ U hU hIU hγ
  have cNY : Set.EqOn (aM7 F T γ) (aM7 F T α)
      (Set.Ioo 0 (c - d)) := by
    intro s hs
    apply gIx
    filter_upwards [gt_mem_nhds hs.2] with t ht
    exact hleft ht.le
  have cqI : Set.EqOn (aM7 F T γ) (aM7 F T β)
      (Set.Ioo (c + d) (Real.sqrt b)) := by
    intro s hs
    apply gIx
    filter_upwards [lt_mem_nhds hs.1] with t ht
    exact hright ht.le
  have aWf := l1O (aM7 F T α)
    (aM7 F T β) (aM7 F T γ)
    0 (Real.sqrt b) c d C hd (by linarith) (by linarith) hiα hiβ hiγ cNY cqI hbound
  refine ⟨P, ?_, ?_, ?_⟩
  · simp only [hP, Real.sqrt_zero]
    exact hleft (by change (0 : ℝ) ≤ c - d; linarith)
  · rw [hP]
    exact hright (by change c + d ≤ Real.sqrt b; linarith)
  · change ag4 F T 0 b P.curve ≤ _
    rw [fNI]
    change (∫ s in 0..Real.sqrt b, aM7 F T γ s) ≤ _
    have hle := (le_abs_self ((∫ s in 0..Real.sqrt b, aM7 F T γ s) -
      ((∫ s in 0..c, aM7 F T α s) +
        ∫ s in c..Real.sqrt b, aM7 F T β s))).trans aWf
    linarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y6u
    (A : apa F T iE p) (Z W : Qb (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) (s : ℝ)
    (hs : s ∈ abF 0 b) (x : M)
    (hx : A.wJ Z s ∈ (chartAt Q x).source) :
    Ql ℝ ∞ (fun r ↦ eXC A Z W x (s, r)) 0 := by
  let V := (bGx A Z W b hb hmax).toaqx
  let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  let Ω := V.awH ∩ H ⁻¹' (chartAt Q x).source
  have hH : Qe (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hΩ : IsOpen Ω := hH.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt Q x).open_source
  have hmem : (s, (0 : ℝ)) ∈ Ω := by
    refine ⟨V.aA2 ⟨hs, neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩, ?_⟩
    change A.wJ (Z + (0 : ℝ) • W) s ∈ (chartAt Q x).source
    simpa only [zero_smul, add_zero] using hx
  exact ((mkq A Z W b hb hmax x).contDiffAt
    (hΩ.mem_nhds hmem)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
set_option backward.isDefEq.respectTransparency false in
theorem y6v (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (c : ℝ) (hc : 0 < c) (hmax : c < iE)
    (hker : A.aGm Z c W = 0) : deriv (cct A Z W c) 0 = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let q := A.wJ Z (Real.sqrt c)
  let β : ℝ → M := fun r ↦ A.gamma (Z + r • W) c
  have heq (Y : Qb (𝓡 n) p) : A.wJ Y (Real.sqrt c) = A.gamma Y c := by
    simpa only [Real.sq_sqrt hc.le] using A.azL Y (Real.sqrt c)
      ⟨Real.sqrt_nonneg c, Real.sqrt_lt_sqrt hc.le hmax⟩
  have sO := (ijv A Z c hc hmax).mdifferentiableAt
    (by simp)
  have w8 : Qm (fun r : ℝ ↦ Z + r • W) W 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Z
  have c8R : Qt (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n)
      (fun Y ↦ A.gamma Y c) (Z + (0 : ℝ) • W) := by
    simpa only [zero_smul, add_zero] using sO
  have hβ : Qt (𝓘(ℝ, ℝ)) (𝓡 n) β 0 :=
    c8R.comp 0 w8.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hv : (jV (n := n) β 0 : Q) = 0 :=
    (d6j (fun Y ↦ A.gamma Y c) Z W sO).trans hker
  have hβ0 : β 0 = q := by
    simpa only [β, zero_smul, add_zero, q] using (heq Z).symm
  have hx : β 0 ∈ (chartAt Q q).source := hβ0.symm ▸ mem_chart_source Q q
  have hd := bWa q β 0 hx hβ
  rw [hv, map_zero] at hd
  have jU : cct A Z W c = fun r ↦ (chartAt Q q) (β r) := by
    funext r
    exact congrArg (chartAt Q q) (heq (Z + r • W))
  rw [jU]
  exact hd.deriv
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
noncomputable def cUc {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (p : M) (Z : Qb (𝓡 n) p) : ℝ → M :=
  fqa F T b 0 ⟨p, (2 : ℝ) • Z⟩
theorem qgu {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (Z : Qb (𝓡 n) p) :
    aQr (n := n) (cUc F T b p Z) 0 =
      (⟨p, (2 : ℝ) • Z⟩ : Qu (𝓡 n) M) :=
  (j3e F jo T b hb ko 0
    ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr hb), Real.sqrt_pos.mpr hb⟩ ⟨p, (2 : ℝ) • Z⟩).cT9
theorem qgt {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (Z : Qb (𝓡 n) p) : cUc F T b p Z 0 = p :=
  congrArg Bundle.TotalSpace.proj (qgu F jo T b hb ko p Z)
set_option backward.isDefEq.respectTransparency false in
theorem y9D {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (Z0 : TangentSpace (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ∃ (W : Set (TangentSpace (𝓡 n) p)) (d : ℝ), IsOpen W ∧ Z0 ∈ W ∧
      0 < d ∧ d < Real.sqrt b ∧
      ContMDiffOn (𝓘(ℝ, TangentSpace (𝓡 n) p × ℝ)) (𝓡 n) ∞
        (fun z ↦ cUc F T b p z.1 z.2) (W ×ˢ Set.Ioo (-d) d) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  obtain ⟨A⟩ := y9x F jo T b hb ko p Z0
  let I := Set.Ioo (-A.radius) A.radius
  let d := min A.radius (Real.sqrt b / 2)
  let K := Set.Ioo (-d) d
  have yT : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hd : 0 < d := lt_min A.radius_pos (by positivity)
  have hdr : d ≤ A.radius := min_le_left _ _
  have hdb : d < Real.sqrt b := (min_le_right _ _).trans_lt (by linarith)
  have hKI : K ⊆ I := by intro s hs; constructor <;> linarith [hs.1, hs.2]
  have htime : K ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have h0 : (0 : ℝ) ∈ K := ⟨neg_lt_zero.mpr hd, hd⟩
  have hsmooth (Z : TangentSpace (𝓡 n) p) (hZ : Z ∈ A.neighborhood) :
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.curve Z) I :=
    A.f18.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun s hs ↦ ⟨hZ, hs⟩)
  have zW (Z : TangentSpace (𝓡 n) p) (hZ : Z ∈ A.neighborhood) :
      aQr (n := n) (A.curve Z) 0 =
        (⟨p, (2 : ℝ) • Z⟩ : TangentBundle (𝓡 n) M) := by
    have hcast (x y : M) (h : x = y) (v : TangentSpace (𝓡 n) x) :
        (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
      cases h
      rfl
    have hv := A.doj Z hZ
    rw [hcast _ _ (A.aTy Z hZ) (jV (n := n) (A.curve Z) 0)] at hv
    exact Bundle.TotalSpace.ext (A.aTy Z hZ) (heq_of_eq hv)
  have heq (Z : TangentSpace (𝓡 n) p) (hZ : Z ∈ A.neighborhood) :
      Set.EqOn (cUc F T b p Z) (A.curve Z) K := by
    let S : cKF F T b 0 ⟨p, (2 : ℝ) • Z⟩ := {
      domain := K
      acq := isOpen_Ioo
      blx := isPreconnected_Ioo
      bbc := h0
      agF := htime
      curve := A.curve Z
      isLocal := {
        smooth := (hsmooth Z hZ).mono hKI
        equation := fun s hs ↦ (f17 F jo T b hb ko
          (A.curve Z) I I isOpen_Ioo (Set.Subset.refl _) isOpen_Ioo.uniqueDiffOn
          (hsmooth Z hZ) (A.aNZ Z hZ) s (hKI hs) (htime hs)).mp
            (A.equation Z hZ s (hKI hs))
      }
      cT9 := zW Z hZ
    }
    exact qfI F jo T b hb ko 0 ⟨p, (2 : ℝ) • Z⟩ S
  have acg : ContMDiffOn (𝓘(ℝ, TangentSpace (𝓡 n) p × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.curve z.1 z.2) (A.neighborhood ×ˢ I) := by
    convert! A.f18 using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine ⟨A.neighborhood, d, A.a5x, A.aCc, hd, hdb, ?_⟩
  apply (acg.mono (Set.prod_mono (Set.Subset.refl _) hKI)).congr
  intro z hz
  exact heq z.1 hz.1 hz.2
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qr M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem mkU (jo : kD.{u})
    (hL : an6 F T iE) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (τ : ℝ) (ht : 0 < τ) (hm : τ < iE) :
    A.dCG Z τ ↔
      aEx F T 0 τ (A.path Z τ ht hm) ∧
      ∀ W, A.gamma W τ = A.gamma Z τ →
        aEx F T 0 τ (A.path W τ ht hm) → W = Z := by
  constructor
  · rintro ⟨ht', hm', hmin, huniq⟩
    refine ⟨hmin, ?_⟩
    intro W j6 eXE
    have heq := huniq (A.path W τ ht hm)
      ((congrFun (A.aFA W τ ht hm) 0).trans (A.bfQ W))
      ((congrFun (A.aFA W τ ht hm) τ).trans j6) eXE
    rw [A.aFA] at heq
    exact j2W A W Z τ ht hm heq
  · rintro ⟨hmin, hvec⟩
    refine ⟨ht, hm, hmin, ?_⟩
    intro q hq0 hqτ aKC
    obtain ⟨W, heq, _⟩ := gMK jo hL aaJ ko
      A τ ht hm q hq0 aKC
    have aeG : Set.EqOn q.curve (A.path W τ ht hm).curve (Set.Icc 0 τ) := by
      rw [A.aFA]
      exact heq
    have eXE := (j26 q (A.path W τ ht hm) aeG).mp aKC
    have j6 : A.gamma W τ = A.gamma Z τ :=
      (heq (show τ ∈ Set.Icc 0 τ from ⟨ht.le, le_rfl⟩)).symm.trans hqτ
    simpa only [hvec W j6 eXE] using heq
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local instance afsV : Qg (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsW : Qk ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afsX : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsY : Qk ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem aL5.za8 {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M)
    (P Q : ∀ s, Qb (𝓡 n) (γ s)) (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    {s : ℝ} (hs : s ∈ U) :
    Qm (fun r ↦ (F.metric (T - r ^ 2)).inner (γ r) (P r) (Q r)) 0 s := by
  let x := γ s
  let V := U ∩ γ ⁻¹' (chartAt E x).source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E x).open_source
  have hsV : s ∈ V := ⟨hs, mem_chart_source E x⟩
  let y : ℝ → E := fun r ↦ extChartAt (𝓡 n) x (γ r)
  have hy : Qj ℝ ∞ y V := by
    apply ContMDiffOn.contDiffOn
    exact (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp
      (hγ.mono inter_subset_left) (fun r hr ↦ by
        simpa only [extChartAt_source, mem_preimage] using hr.2)
  let v := b2F x γ P
  let w := b2F x γ Q
  have hz : (s, y s) ∈ aVU F T x :=
    ⟨htime s hs, (extChartAt (𝓡 n) x).map_source (by
      simpa only [extChartAt_source, mem_preimage] using hsV.2)⟩
  let G := ac9 F T x
  have hG : Qw ℝ G (s, y s) :=
    (((bhO F T x) _ hz).contDiffAt
      ((aTO F T x).mem_nhds hz)).differentiableAt (by simp)
  have hyr := ((hy s hsV).contDiffAt (hV.mem_nhds hsV)).differentiableAt (by simp)
  have hc := hG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hyr.hasDerivAt)
  have hdv := hP.equation s hs x hsV.2
  have hdw := hQ.equation s hs x hsV.2
  have hp := (hc.clm_apply hdv).clm_apply hdw
  have hsym : ∀ᶠ z in 𝓝 (s, y s), ∀ v w, G z v w = G z w v := by
    filter_upwards [(aTO F T x).mem_nhds hz] with z hz'
    exact eXr F T x hz'
  have hzero := qgZ G (s, y s) hG hsym
    (drD F T x hz) (deriv y s) (v s) (w s)
  have hp' : Qm (fun r ↦ G (r, y r) (v r) (w r)) 0 s := by
    apply hp.congr_deriv
    simpa only [Function.comp_def, id_eq, add_apply] using hzero
  apply hp'.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hsV] with r hr
  symm
  change ac9 F T x (r, extChartAt (𝓡 n) x (γ r))
    (b2F x γ P r) (b2F x γ Q r) = _
  rw [a5H F T hr.2,
    fqe x γ P hr.2, fqe x γ Q hr.2]
theorem aL5.mkE {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M)
    (P Q : ∀ s, Qb (𝓡 n) (γ s)) (U : Set ℝ) (hU : IsOpen U)
    (hconn : IsPreconnected U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    (s t : ℝ) (hs : s ∈ U) (ht : t ∈ U) :
    (F.metric (T - s ^ 2)).inner (γ s) (P s) (Q s) =
      (F.metric (T - t ^ 2)).inner (γ t) (P t) (Q t) := by
  have hd (r : ℝ) (hr : r ∈ U) :=
    aL5.za8 F T γ P Q U hU htime hγ hP hQ hr
  exact hU.is_const_of_deriv_eq_zero
    (f := fun r ↦ (F.metric (T - r ^ 2)).inner (γ r) (P r) (Q r)) hconn
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hd r hr).deriv) hs ht
end PoincareMT.aaE.Variation.Frame
namespace PoincareMT.aaE.Variation.Frame
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
theorem zao
    (F : bY 2 M (Iic 0)) (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ U)
    (c : ℝ) (hc : 0 ≤ c) (hCU : Icc 0 c ⊆ U) :
    ∃ (D : Set ℝ) (P : Fin 2 → ∀ s, Qb (𝓡 2) (γ s)),
      IsOpen D ∧ IsPreconnected D ∧ Icc 0 c ⊆ D ∧ D ⊆ U ∧
        (∀ i, aL5 F 0 γ (P i) D) ∧
        ∀ s ∈ D, ∀ i j, (F.metric (0 - s ^ 2)).inner (γ s) (P i s) (P j s) =
          if i = j then 1 else 0 := by
  classical
  let g := F.metric (0 - (0 : ℝ) ^ 2)
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 2) (γ 0)) = 2 := finrank_euclideanSpace_fin
  let e : Fin 2 → Qb (𝓡 2) (γ 0) :=
    fun i ↦ g.orthonormalBasis (γ 0) (Fin.cast hdim.symm i)
  have he (i j : Fin 2) : g.inner (γ 0) (e i) (e j) = if i = j then 1 else 0 := by
    change inner ℝ (g.orthonormalBasis (γ 0) (Fin.cast hdim.symm i))
      (g.orthonormalBasis (γ 0) (Fin.cast hdim.symm j)) = _
    simpa using (g.orthonormalBasis (γ 0)).inner_eq_ite
      (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)
  choose D P hD hconn hCD hDU hP₀ hP using fun i : Fin 2 ↦
    mkC F 0 γ U hU (fun s _ ↦ ml6 s)
      hγ 0 c 0 hCU ⟨le_rfl, hc⟩ (e i)
  let W := ⋂ i : Fin 2, D i
  have hW : IsOpen W := isOpen_iInter_of_finite hD
  have eOP : IsPreconnected W :=
    (Set.ordConnected_iInter fun i ↦ (hconn i).ordConnected).isPreconnected
  have hCW : Icc 0 c ⊆ W := fun s hs ↦ mem_iInter.mpr (fun i ↦ hCD i hs)
  have hWi (i : Fin 2) : W ⊆ D i := fun _ hs ↦ mem_iInter.mp hs i
  have hWU : W ⊆ U := (hWi 0).trans (hDU 0)
  have hPW (i : Fin 2) := (hP i).mono (hWi i)
  refine ⟨W, P, hW, eOP, hCW, hWU, hPW, ?_⟩
  intro s hs i j
  have hp := aL5.mkE F 0 γ (P i) (P j) W hW eOP
    (fun r _ ↦ ml6 r) (hγ.mono hWU)
    (hPW i) (hPW j) s 0 hs (hCW ⟨le_rfl, hc⟩)
  rw [hp, hP₀ i, hP₀ j]
  exact he i j
end PoincareMT.aaE.Variation.Frame
end
end
section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
theorem mkb {J : Set ℝ} {F : bY 2 M J}
    {T τ₁ τ₂ : ℝ}
    (aoS : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    (lB : ∀ s ∈ abF τ₁ τ₂,
      s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J))
    (htime : ∀ r ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂), T - r ^ 2 ∈ interior J)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V)
    (atM : ∀ r ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      ∀ W : Qb (𝓡 2) (V.ac1 r),
        aUN F T V.ac1
          (abF τ₁ τ₂) D.aNZ r W = 0) :
    Qq (bDB V D) volume (Real.sqrt τ₁) (Real.sqrt τ₂) := by
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  let C := abF τ₁ τ₂
  let raw := fun s ↦ a2O C V.afZ
    (a2O C V.afZ (aME V)) (s, 0)
  let B := bC0 V D
  let dB := derivWithin B C
  let idx := bDB V D
  have hab : a < b := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have hC : Qz ℝ C := uniqueDiffOn_Icc hab
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have z8 : Qi raw C :=
    (b0C hC isOpen_Ioo _
      (b0C hC isOpen_Ioo _
        (b6e aoS V))).continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, hzero⟩)
  have hB : Qj ℝ ∞ B C := gzS V D lB
  have hdB : ContinuousOn dB C := (hB.derivWithin hC (m := ∞) (by simp)).continuousOn
  have dCu : Qq raw volume a b := z8.intervalIntegrable_of_Icc hab.le
  have b1E : Qq dB volume a b := hdB.intervalIntegrable_of_Icc hab.le
  have hid (s : ℝ) (hs : s ∈ Ioo a b) : raw s = dB s + idx s :=
    j1Y aoS htime V D atM hs
  apply (dCu.sub b1E).congr_uIoo
  intro s hs
  rw [uIoo_of_le hab.le] at hs
  have h := hid s hs
  linarith
theorem iEl {J : Set ℝ} {F : bY 2 M J}
    {T τ₁ τ₂ : ℝ}
    (aoS : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    (lB : ∀ s ∈ abF τ₁ τ₂,
      s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J))
    (htime : ∀ r ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂), T - r ^ 2 ∈ interior J)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V)
    (atM : ∀ r ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      ∀ W : Qb (𝓡 2) (V.ac1 r),
        aUN F T V.ac1
          (abF τ₁ τ₂) D.aNZ r W = 0) :
    Qm (fun u ↦ deriv (cC2 V) u)
      (cKx V D + by1 V D) 0 := by
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  let C := abF τ₁ τ₂
  let raw := fun s ↦ a2O C V.afZ
    (a2O C V.afZ (aME V)) (s, 0)
  let B := bC0 V D
  let dB := derivWithin B C
  let idx := bDB V D
  have hab : a < b := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have hC : Qz ℝ C := uniqueDiffOn_Icc hab
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have z8 : Qi raw C :=
    (b0C hC isOpen_Ioo _
      (b0C hC isOpen_Ioo _
        (b6e aoS V))).continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, hzero⟩)
  have hB : Qj ℝ ∞ B C := gzS V D lB
  have hdB : ContinuousOn dB C := (hB.derivWithin hC (m := ∞) (by simp)).continuousOn
  have dCu : Qq raw volume a b := z8.intervalIntegrable_of_Icc hab.le
  have b1E : Qq dB volume a b := hdB.intervalIntegrable_of_Icc hab.le
  have hid (s : ℝ) (hs : s ∈ Ioo a b) : raw s = dB s + idx s :=
    j1Y aoS htime V D atM hs
  have mip : Qq idx volume a b := by
    apply (dCu.sub b1E).congr_uIoo
    intro s hs
    rw [uIoo_of_le hab.le] at hs
    have h := hid s hs
    linarith
  have avp : (∫ s in a..b, dB s) = B b - B a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB.continuousOn
      (fun s hs ↦ (((hB s (Ioo_subset_Icc_self hs)).differentiableWithinAt
        (by simp)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) b1E
  have hvalue : (∫ s in a..b, raw s) =
      cKx V D + by1 V D := by
    calc
      (∫ s in a..b, raw s) = ∫ s in a..b, dB s + idx s :=
        intervalIntegral.integral_congr_Ioo_of_le hab.le hid
      _ = (∫ s in a..b, dB s) + ∫ s in a..b, idx s :=
        intervalIntegral.integral_add b1E mip
      _ = _ := by rw [avp, iiC]; rfl
  have h := zav aoS V hzero
  change HasDerivAt (fun u ↦ deriv (cC2 V) u) (∫ s in a..b, raw s) 0 at h
  rwa [hvalue] at h
end PoincareMT.aaE.Variation.Geometry
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [T2Space M]
theorem y7G {J : Set ℝ}
    {F : bY n M J} {T b s0 : ℝ} {q0 : Qu (𝓡 n) M}
    (jo : kD.{u}) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J)
    (A : cKF F T b s0 q0) (s : ℝ) (hs : s ∈ A.domain)
    (B : cKF F T b s (aQr (n := n) A.curve s)) :
    ∃ C : cKF F T b s0 q0,
      C.domain = A.domain ∪ B.domain ∧
      Set.EqOn C.curve A.curve A.domain ∧ Set.EqOn C.curve B.curve B.domain := by
  classical
  have hp := mlq F jo T b hb ko A.curve B.curve
    (A.domain ∩ B.domain) (A.acq.inter B.acq)
    (A.blx.ordConnected.inter B.blx.ordConnected).isPreconnected
    (fun _ ht ↦ A.agF ht.1) (A.isLocal.mono Set.inter_subset_left)
    (B.isLocal.mono Set.inter_subset_right) s ⟨hs, B.bbc⟩ B.cT9.symm
  let c := A.domain.piecewise A.curve B.curve
  have heA : Set.EqOn c A.curve A.domain := Set.piecewise_eqOn ..
  have heB : Set.EqOn c B.curve B.domain := by
    intro t ht
    by_cases htA : t ∈ A.domain
    · exact (heA htA).trans (congrArg Bundle.TotalSpace.proj (hp ⟨htA, ht⟩))
    · exact Set.piecewise_eq_of_notMem A.domain A.curve B.curve htA
  have hgA : ∀ t ∈ A.domain, c =ᶠ[𝓝 t] A.curve := by
    intro t ht
    filter_upwards [A.acq.mem_nhds ht] with r hr using heA hr
  have hgB : ∀ t ∈ B.domain, c =ᶠ[𝓝 t] B.curve := by
    intro t ht
    filter_upwards [B.acq.mem_nhds ht] with r hr using heB hr
  have hc : cC1 F T c (A.domain ∪ B.domain) := by
    apply cC1.fp8
    intro t ht
    rcases ht with ht | ht
    · exact ⟨A.curve, A.domain, A.acq, ht, A.isLocal, hgA t ht⟩
    · exact ⟨B.curve, B.domain, B.acq, ht, B.isLocal, hgB t ht⟩
  let C : cKF F T b s0 q0 := {
    domain := A.domain ∪ B.domain
    acq := A.acq.union B.acq
    blx := A.blx.union s hs B.bbc B.blx
    bbc := Or.inl A.bbc
    agF := fun _ ht ↦ ht.elim (fun h ↦ A.agF h) (fun h ↦ B.agF h)
    curve := c
    isLocal := hc
    cT9 := (mlf (hgA s0 A.bbc)).eq_of_nhds.trans
      A.cT9
  }
  exact ⟨C, rfl, heA, heB⟩
theorem y7H {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (s0 : ℝ) (hs0 : s0 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (q0 : Qu (𝓡 n) M) (s : ℝ)
    (hs : s ∈ dGo F T b s0 q0)
    (B : cKF F T b s
      (aQr (n := n) (fqa F T b s0 q0) s)) :
    B.domain ⊆ dGo F T b s0 q0 := by
  let A := j3e F jo T b hb ko s0 hs0 q0
  obtain ⟨C, hC, _, _⟩ := y7G jo hb ko A s hs B
  intro t ht
  exact C.eep (hC.symm ▸ Or.inr ht)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y6I {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (b : ℝ) (hb : 0 < b) (hbmax : b < iE) (a : ℝ) (_ha : 0 ≤ a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Z : Qb (𝓡 n) p),
      (F.metric T).cV p Z ≤ a → ∀ t, 0 < t → t ≤ b →
        |A.action Z t| ≤ D * Real.sqrt t := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qb (𝓡 n) p
  letI : FiniteDimensional ℝ E :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  let K := Metric.closedBall (0 : E) a ×ˢ Set.Icc 0 (Real.sqrt b)
  let U := A.awH ∩ (Set.univ ×ˢ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
  let f : E × ℝ → M := fun z ↦ A.wJ z.1 z.2
  let H := iFr F T f
  have hK : Qh K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hU : IsOpen U := A.aKW.inter (isOpen_univ.prod isOpen_Ioo)
  have hKU : K ⊆ U := by
    intro z hz
    have hlt := hz.2.2.trans_lt (Real.sqrt_lt_sqrt hb.le hbmax)
    exact ⟨A.aA2 ⟨Set.mem_univ _, hz.2.1, hlt⟩,
      Set.mem_univ _, (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hz.2.1, hlt⟩
  have hf : Qe (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f A.awH := by
    convert! A.azM using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hH : Qj ℝ ∞ H U :=
    mk8 F jo T iE aaJ ko f U hU
      (hf.mono Set.inter_subset_left) (fun z hz ↦ hz.2.2)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hKU)
  refine ⟨max 0 D, le_max_left _ _, ?_⟩
  intro Z hZ t ht htb
  have hZn : ‖Z‖ ≤ a := by
    rw [norm_eq_sqrt_real_inner]
    exact hZ
  rw [fp4 A Z t ht (htb.trans_lt hbmax)]
  have hbound : ∀ s ∈ Set.uIoc 0 (Real.sqrt t), ‖H (Z, s)‖ ≤ max 0 D := by
    intro s hs
    rw [Set.uIoc_of_le (Real.sqrt_nonneg t)] at hs
    exact (hD (Z, s) ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hZn,
      hs.1.le, hs.2.trans (Real.sqrt_le_sqrt htb)⟩).trans (le_max_right _ _)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg (Real.sqrt_nonneg t)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
theorem y6l [Qr M]
    [T3Space M] [SecondCountableTopology M] {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (p : M) (A : apa F T iE p)
    (b : ℝ) (hb : 0 < b) (hbmax : b < iE) (a : ℝ) (ha : 0 ≤ a) :
    ∃ R : ℝ, 0 ≤ R ∧ a ≤ R ∧ ∀ Z : Qb (𝓡 n) p,
      (F.metric T).cV p Z ≤ a → ∀ t (ht : 0 < t) (htb : t ≤ b),
      ∀ W : Qb (𝓡 n) p, A.gamma W t = A.gamma Z t →
        aEx F T 0 t (A.path W t ht (htb.trans_lt hbmax)) →
          (F.metric T).cV p W ≤ R := by
  obtain ⟨D, hD, hbound⟩ := y6I jo aaJ
    ko A b hb hbmax a ha
  obtain ⟨B, C, hB, hC, atg⟩ := qfi
    F jo T iE aaJ ko acn b hb hbmax
  let K := Real.exp (B * Real.sqrt b) * (2 * D + 4 * C * b + 1)
  refine ⟨max a (Real.sqrt K), ha.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro Z hZ t ht htb W j6 hmin
  have hmax := htb.trans_lt hbmax
  have acM : A.action W t ≤ A.action Z t := by
    have h := hmin (A.path Z t ht hmax)
      (by simp only [A.aFA, A.bfQ])
      (by simpa only [A.aFA] using j6.symm)
    simpa only [A.aFA, apa.action] using h
  have afT : A.action W t ≤ D * Real.sqrt t :=
    acM.trans ((le_abs_self _).trans (hbound Z hZ t ht htb))
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have zQ : 0 ≤ (F.metric T).inner p W W := by
    rcases eq_or_ne W 0 with rfl | hne
    · simp
    · exact ((F.metric T).pos p W hne).le
  have j4 : 4 * (F.metric T).inner p W W + 1 ≤
      Real.exp (B * Real.sqrt t) * (2 * D + 4 * C * t + 1) := by
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      _ ≤ Real.exp (B * Real.sqrt t) *
          (2 * A.action W t + 4 * C * (Real.sqrt t) ^ 3 + Real.sqrt t) :=
        atg p A W t ht htb
      _ ≤ Real.exp (B * Real.sqrt t) *
          (2 * (D * Real.sqrt t) + 4 * C * (Real.sqrt t) ^ 3 + Real.sqrt t) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith
      _ = Real.sqrt t *
          (Real.exp (B * Real.sqrt t) * (2 * D + 4 * C * t + 1)) := by
        have gML : (Real.sqrt t) ^ 3 = Real.sqrt t * t := by
          calc
            _ = Real.sqrt t * (Real.sqrt t) ^ 2 := by ring
            _ = Real.sqrt t * t := by rw [Real.sq_sqrt ht.le]
        rw [gML]
        ring
  have hconstant : Real.exp (B * Real.sqrt t) * (2 * D + 4 * C * t + 1) ≤ K := by
    apply mul_le_mul
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htb) hB.le)
    · have hc := mul_le_mul_of_nonneg_left htb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
      linarith
    · positivity
    · exact Real.exp_nonneg _
  have heK : (F.metric T).inner p W W ≤ K := by
    linarith [j4.trans hconstant]
  exact (Real.sqrt_le_sqrt heK).trans (le_max_right _ _)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
noncomputable def cvH {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M) (t : ℝ) : ℝ :=
  -((F.connection (T - t)).laplacian (F.connection (T - t)).aF (γ t) +
    2 * (F.connection (T - t)).z6 (γ t))
set_option backward.isDefEq.respectTransparency false in
theorem qht {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (s : ℝ) (hs : s ∈ Set.Ioo 0 (Real.sqrt b)) :
    s ^ 2 * s * c1z F T (A.gamma Z)
        (cvH F T (A.gamma Z)) (s ^ 2) =
      -s * (F.connection (T - s ^ 2)).aF (A.wJ Z s) -
        (s ^ 2 / 2) * deriv (fun r ↦
          (F.connection (T - r ^ 2)).aF (A.wJ Z r)) s -
        deriv (blb F T (A.wJ Z)) s / 8 := by
  have aJh : s ∈ Set.Ioo 0 (Real.sqrt iE) :=
    ⟨hs.1, hs.2.trans (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hbase := A.azL Z s ⟨hs.1.le, aJh.2⟩
  have abx := gMH A Z s aJh
  have hα := (dCA A Z s
    ⟨hs.1.le, aJh.2⟩).mdifferentiableAt (by simp)
  have hS := (qeM F jo T iE b hb hmax ko
    (A.wJ Z) s hs hα).deriv
  have hE := (qeN jo aaJ ko
    A Z b hb hmax s (Set.Ioo_subset_Icc_self hs)).deriv
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let q := A.gamma Z (s ^ 2)
  let B := dCn g D.v9 (jo.acO n M g D).2.1 q
  have hB (v w : Qb (𝓡 n) q) : D.e4 q v w = B v w :=
    (d82 g D.v9 (jo.acO n M g D).2.1 q v w).symm
  have m5 (v : Qb (𝓡 n) q) :
      D.e4 q ((2 * s) • v) ((2 * s) • v) = (2 * s) ^ 2 * D.e4 q v v := by
    rw [hB, hB]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hbase] at hS hE ⊢
  rw [abx, map_smul, smul_eq_mul] at hS hE
  rw [m5] at hE
  rw [hS, hE]
  unfold c1z cvH
  dsimp only [D, q] at *
  field_simp [hs.1.ne'] <;> ring
theorem y6S {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    Qq (fun t ↦ t * Real.sqrt t * c1z F T (A.gamma Z)
      (cvH F T (A.gamma Z)) t) MeasureTheory.volume 0 b := by
  let U := ((fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH) ∩
    Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hU : IsOpen U := (A.aKW.preimage
    (continuous_const.prodMk continuous_id)).inter isOpen_Ioo
  have hKU : Set.Icc 0 (Real.sqrt b) ⊆ U := by
    intro s hs
    have aJh := hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact ⟨A.aA2 ⟨Set.mem_univ _, hs.1, aJh⟩,
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1, aJh⟩
  have hα := (eTZ A Z).mono
    (show U ⊆ (fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH from Set.inter_subset_left)
  let S : ℝ → ℝ := fun s ↦ (F.connection (T - s ^ 2)).aF (A.wJ Z s)
  let E := blb F T (A.wJ Z)
  have hS : Qj ℝ ∞ S U :=
    ((eXA F jo T iE aaJ ko).comp
      (contMDiffOn_id.prodMk hα) (fun s hs ↦ ⟨hs.2, Set.mem_univ _⟩)).contDiffOn
  have hE : Qj ℝ ∞ E U := mki F T iE aaJ ko
    (A.wJ Z) U hU hα Set.inter_subset_right
  let H : ℝ → ℝ := fun s ↦ -s * S s - (s ^ 2 / 2) * deriv S s - deriv E s / 8
  have hH : Qi H U :=
    ((continuousOn_id.neg.mul hS.continuousOn).sub
      (((continuousOn_id.pow 2).div_const 2).mul
        (hS.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn)).sub
          ((hE.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn.div_const 8)
  have hcomp : Qi (fun t ↦ H (Real.sqrt t)) (Set.Icc 0 b) :=
    (hH.mono hKU).comp Real.continuous_sqrt.continuousOn
      (fun t ht ↦ ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2⟩)
  apply (hcomp.intervalIntegrable_of_Icc hb.le).congr_uIoo
  intro t ht
  have ht' : t ∈ Set.Ioo 0 b := by simpa only [Set.uIoo_of_le hb.le] using ht
  have h := qht jo aaJ ko A Z b hb hmax
    (Real.sqrt t) ⟨Real.sqrt_pos.mpr ht'.1, Real.sqrt_lt_sqrt ht'.1.le ht'.2⟩
  simpa only [H, S, E, Real.sq_sqrt ht'.1.le] using h.symm
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
def cC0 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0)) : Set ℝ :=
  ⋃ A : bGA F T γ U s0 v0, A.domain
noncomputable def dVV {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0))
    (s : ℝ) : Qb (𝓡 n) (γ s) := by
  classical
  exact if hs : s ∈ cC0 F T γ U s0 v0 then
    (Classical.choose (Set.mem_iUnion.mp hs)).field s else 0
theorem mky {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0)) :
    IsOpen (cC0 F T γ U s0 v0) := isOpen_iUnion fun A ↦ A.acq
theorem mkz {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0)) :
    IsPreconnected (cC0 F T γ U s0 v0) :=
  isPreconnected_iUnion ⟨s0, Set.mem_iInter.mpr (fun A ↦ A.bbc)⟩
    (fun A ↦ A.blx)
theorem mkA {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (U : Set ℝ) (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0)) :
    cC0 F T γ U s0 v0 ⊆ U := by
  intro s hs
  obtain ⟨A, hsA⟩ := Set.mem_iUnion.mp hs
  exact A.aIH hsA
theorem bGA.eep {J : Set ℝ}
    {F : bY n M J} {T : ℝ} {γ : ℝ → M} {U : Set ℝ} {s0 : ℝ}
    {v0 : Qb (𝓡 n) (γ s0)} (A : bGA F T γ U s0 v0) :
    A.domain ⊆ cC0 F T γ U s0 v0 :=
  fun _ hs ↦ Set.mem_iUnion.mpr ⟨A, hs⟩
theorem iFk {J : Set ℝ} [T2Space M] (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0))
    (A : bGA F T γ U s0 v0) :
    ∀ s ∈ A.domain, dVV F T γ U s0 v0 s = A.field s := by
  intro s hs
  have hsD := A.eep hs
  let B := Classical.choose (Set.mem_iUnion.mp hsD)
  have hsB : s ∈ B.domain := Classical.choose_spec (Set.mem_iUnion.mp hsD)
  unfold dVV
  rw [dif_pos hsD]
  exact B.eqOn A b hb ko htime hγ s ⟨hsB, hs⟩
theorem y52 {J : Set ℝ} [T2Space M] (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0))
    (A : bGA F T γ U s0 v0) (s : ℝ) (hs : s ∈ A.domain) :
    ∀ᶠ t in 𝓝 s, dVV F T γ U s0 v0 t = A.field t := by
  filter_upwards [A.acq.mem_nhds hs] with t ht
  exact iFk F T b hb ko γ U htime hγ s0 v0 A t ht
theorem mkB {J : Set ℝ} [T2Space M] (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (s0 : ℝ) (v0 : Qb (𝓡 n) (γ s0)) :
    aL5 F T γ (dVV F T γ U s0 v0)
      (cC0 F T γ U s0 v0) := by
  apply aL5.fp8
  intro s hs
  obtain ⟨A, hsA⟩ := Set.mem_iUnion.mp hs
  exact ⟨A.field, A.domain, A.acq, hsA, A.adapted,
    y52 F T b hb ko γ U htime hγ s0 v0 A s hsA⟩
noncomputable def iFl {J : Set ℝ} [T2Space M] (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (s0 : ℝ) (hs0 : s0 ∈ U) (v0 : Qb (𝓡 n) (γ s0)) :
    bGA F T γ U s0 v0 where
  domain := cC0 F T γ U s0 v0
  acq := mky F T γ U s0 v0
  blx := mkz F T γ U s0 v0
  bbc := by
    obtain ⟨A⟩ := iFm F T b hb ko γ U hU htime hγ s0 hs0 v0
    exact A.eep A.bbc
  aIH := mkA F T γ U s0 v0
  field := dVV F T γ U s0 v0
  adapted := mkB F T b hb ko γ U htime hγ s0 v0
  cn8 := by
    obtain ⟨A⟩ := iFm F T b hb ko γ U hU htime hγ s0 hs0 v0
    exact (iFk F T b hb ko γ U htime hγ s0 v0 A s0
      A.bbc).trans A.cn8
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5F
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (c : ℝ) (hc : c ∈ abF 0 b) (x0 : M)
    (hx0 : A.wJ Z c ∈ (chartAt Q x0).source)
    (hzero : deriv (fun u ↦ eXC A Z W x0 (c, u)) 0 = 0) : W = 0 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let V := (bGx A Z W b hb hmax).toaqx
  let K := abF 0 b
  let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  let P : M → ℝ × ℝ → Q × Q := eXC A Z W
  let D : M → ℝ → Q × Q := fun x s ↦ deriv (fun u ↦ P x (s, u)) 0
  let Ω : M → Set (ℝ × ℝ) := fun x ↦ V.awH ∩ H ⁻¹' (chartAt Q x).source
  let U : M → Set ℝ := fun x ↦ ((fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' Ω x) ∩
    Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hH : Qe (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hΩ (x : M) : IsOpen (Ω x) := hH.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt Q x).open_source
  have hU (x : M) : IsOpen (U x) :=
    ((hΩ x).preimage (continuous_id.prodMk continuous_const)).inter isOpen_Ioo
  have hP (x : M) : Qj ℝ ∞ (P x) (Ω x) :=
    mkq A Z W b hb hmax x
  have hD (x : M) : Qj ℝ ∞ (D x) (U x) :=
    (qeU (P x) (Ω x) (hΩ x) (hP x)).mono Set.inter_subset_left
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp only [K, abF, Real.sqrt_zero]
  have hKU (s : ℝ) (hs : s ∈ K) (x : M) (hx : A.wJ Z s ∈ (chartAt Q x).source) :
      s ∈ U x := by
    refine ⟨⟨V.aA2 ⟨hs, neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩, ?_⟩, ?_⟩
    · change A.wJ (Z + (0 : ℝ) • W) s ∈ (chartAt Q x).source
      simpa only [zero_smul, add_zero] using hx
    · rw [hK] at hs
      exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
        hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hsource (x : M) (s : ℝ) (hs : s ∈ U x) :
      A.wJ Z s ∈ (chartAt Q x).source := by
    have h := hs.1.2
    change A.wJ (Z + (0 : ℝ) • W) s ∈ (chartAt Q x).source at h
    simpa only [zero_smul, add_zero] using h
  have u7 (x : M) (s : ℝ) (hs : s ∈ U x) :
      Qm (fun u ↦ P x (s, u)) (D x s) 0 :=
    (d4W (P x) s 0
      (((hP x).contDiffAt ((hΩ x).mem_nhds hs.1)).differentiableAt (by simp))).differentiableAt.hasDerivAt
  have zW (s : ℝ) (hs : s ∈ K) :
      ContinuousAt (fun u ↦ fp7 A Z W (s, u)) 0 := by
    have hmem : (s, (0 : ℝ)) ∈ V.awH :=
      V.aA2 ⟨hs, neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
    exact (((y5z A Z W b hb hmax).contMDiffAt
      (V.aKW.mem_nhds hmem)).comp 0
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).continuousAt
  have aE3 (s : ℝ) (hs : s ∈ K) (x y : M)
      (hx : A.wJ Z s ∈ (chartAt Q x).source)
      (hy : A.wJ Z s ∈ (chartAt Q y).source) (hz : D x s = 0) : D y s = 0 := by
    have hx' : (fp7 A Z W (s, 0)).proj ∈ (chartAt Q x).source := by
      simpa only [fp7, aQr, zero_smul, add_zero] using hx
    have hy' : (fp7 A Z W (s, 0)).proj ∈ (chartAt Q y).source := by
      simpa only [fp7, aQr, zero_smul, add_zero] using hy
    have hdx := u7 x s (hKU s hs x hx)
    rw [hz] at hdx
    exact (y5G x y
      (fun u ↦ fp7 A Z W (s, u)) 0 (zW s hs) hx' hy' hdx).deriv
  have hlocal (x : M) (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U x) (hz : D x s = 0) :
      D x =ᶠ[𝓝[K] s] (fun _ ↦ (0 : Q × Q)) := by
    let B := aWu (aqy F T x) (a3n F T x)
    let S : Set (ℝ × (Q × Q)) :=
      {z | z.1 ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ∧ z.2.1 ∈ (chartAt Q x).target}
    have hS : IsOpen S := (isOpen_Ioo.prod (chartAt Q x).open_target).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hB : Qj ℝ ∞ B S := euj _ _
      (Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt Q x).target)
      (isOpen_Ioo.prod (chartAt Q x).open_target)
      (bGy F T iE aaJ ko x)
      (dGm F jo T iE aaJ ko x)
      (fun z hz v hv ↦ bUs F T x z hz.2 v hv)
    have hPc : Qj ℝ ∞ (fun t ↦ P x (t, 0)) (U x) :=
      (hP x).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht ↦ ht.1)
    let C : ℝ × (Q × Q) → Q × Q := fun z ↦ fderiv ℝ B (z.1, P x (z.1, 0)) (0, z.2)
    have hpoint : Qj ℝ ∞ (fun z : ℝ × (Q × Q) ↦ (z.1, P x (z.1, 0)))
        (U x ×ˢ Set.univ) := contDiff_fst.contDiffOn.prodMk
      (hPc.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1))
    have hmap : Set.MapsTo (fun z : ℝ × (Q × Q) ↦ (z.1, P x (z.1, 0)))
        (U x ×ˢ Set.univ) S := by
      intro z hz
      exact ⟨hz.1.2, (chartAt Q x).map_source hz.1.1.2⟩
    have hC : Qj ℝ ∞ C (U x ×ˢ Set.univ) :=
      ((hB.fderiv_of_isOpen hS (m := ∞) (by simp)).comp hpoint hmap).clm_apply
        (contDiff_const.prodMk contDiff_snd).contDiffOn
    have azn : ∀ᶠ t in 𝓝[K] s,
        (t, D x t) ∈ U x ×ˢ Set.univ ∧ Qm (D x) (C (t, D x t)) t := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((hU x).mem_nhds hsU)] with t htK htU
      exact ⟨⟨htU, Set.mem_univ _⟩,
        y5D jo aaJ ko A Z W b hb hmax
          x t htK (hsource x t htU)⟩
    have y5H : ∀ᶠ t in 𝓝[K] s,
        (t, (0 : Q × Q)) ∈ U x ×ˢ Set.univ ∧
          Qm (fun _ : ℝ ↦ (0 : Q × Q)) (C (t, 0)) t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hU x).mem_nhds hsU)] with t ht
      refine ⟨⟨ht, Set.mem_univ _⟩, ?_⟩
      simpa only [C, show ((0 : ℝ), (0 : Q × Q)) = 0 from rfl, map_zero] using
        hasDerivAt_const t (0 : Q × Q)
    exact qe2 (U x ×ˢ Set.univ) ((hU x).prod isOpen_univ)
      C (hC.of_le (by simp)) K (hK ▸ Set.ordConnected_Icc) (D x) (fun _ ↦ 0) s hs
      ⟨hsU, Set.mem_univ _⟩ hz
      (((hD x).contDiffAt ((hU x).mem_nhds hsU)).continuousAt.continuousWithinAt)
      continuousWithinAt_const azn y5H
  let S : Set K := {s | ∀ x, A.wJ Z s ∈ (chartAt Q x).source → D x s = 0}
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    let x := A.wJ Z s
    have hx : A.wJ Z s ∈ (chartAt Q x).source := mem_chart_source Q x
    have hsU := hKU s s.property x hx
    have iJ := hlocal x s s.property hsU (hs x hx)
    apply (eventually_nhds_subtype_iff K s
      (fun t ↦ ∀ y, A.wJ Z t ∈ (chartAt Q y).source → D y t = 0)).mpr
    filter_upwards [iJ, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hU x).mem_nhds hsU)] with t ht htK htU
    intro y hy
    exact aE3 t htK x y (hsource x t htU) hy ht
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hnot : ¬ ∀ x, A.wJ Z s ∈ (chartAt Q x).source → D x s = 0 := hs
    push_neg at hnot
    obtain ⟨x, hx, hne⟩ := hnot
    have hsU := hKU s s.property x hx
    have y5I : ∀ᶠ t in 𝓝 (s : ℝ), D x t ≠ 0 :=
      (((hD x).contDiffAt ((hU x).mem_nhds hsU)).continuousAt).eventually_ne hne
    apply (eventually_nhds_subtype_iff K s
      (fun t ↦ ¬ ∀ y, A.wJ Z t ∈ (chartAt Q y).source → D y t = 0)).mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds y5I,
      mem_nhdsWithin_of_mem_nhds ((hU x).mem_nhds hsU)] with t ht htU
    intro h
    exact ht (h x (hsource x t htU))
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp (hK ▸ isPreconnected_Icc)
  have hSc : (⟨c, hc⟩ : K) ∈ S := by
    intro x hx
    exact aE3 c hc x0 x hx0 hx hzero
  have bFk : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨c, hc⟩, hSc⟩
  have h0K : (0 : ℝ) ∈ K := by rw [hK]; exact ⟨le_rfl, Real.sqrt_nonneg b⟩
  have h0S : (⟨0, h0K⟩ : K) ∈ S := by rw [bFk]; trivial
  have h0p : A.wJ Z 0 ∈ (chartAt Q p).source := by
    rw [A.bFX]
    exact mem_chart_source Q p
  have hD0 : D p 0 = 0 := h0S p h0p
  let L : Qb (𝓡 n) p →L[ℝ] Q := mfderiv (𝓡 n) (𝓡 n) (chartAt Q p) p
  have w8 : Qm (fun u : ℝ ↦ Z + u • W) W 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Z
  have nQ : Qm (fun u : ℝ ↦ ((chartAt Q p) p, L ((2 : ℝ) • (Z + u • W))))
      (0, L ((2 : ℝ) • W)) 0 :=
    (hasDerivAt_const 0 ((chartAt Q p) p)).prodMk
      (L.hasFDerivAt.comp_hasDerivAt 0 (w8.const_smul (2 : ℝ)))
  have heq : (fun u ↦ P p (0, u)) =
      (fun u : ℝ ↦ ((chartAt Q p) p, L ((2 : ℝ) • (Z + u • W)))) := by
    funext u
    change ((chartAt Q p) (A.wJ (Z + u • W) 0),
      (mfderiv (𝓡 n) (𝓡 n) (chartAt Q p) (A.wJ (Z + u • W) 0))
        (jV (n := n) (A.wJ (Z + u • W)) 0 : Q)) = _
    rw [eQZ, A.bFX]
    rfl
  have hj : (0, L ((2 : ℝ) • W)) = (0 : Q × Q) := by
    rw [← hD0]
    change (0, L ((2 : ℝ) • W)) = deriv (fun u ↦ P p (0, u)) 0
    rw [heq, nQ.deriv]
  have bZW : L ((2 : ℝ) • W) = L 0 := by
    exact (show L ((2 : ℝ) • W) = 0 from congrArg Prod.snd hj).trans (map_zero L).symm
  have aRb : (2 : ℝ) • W = 0 :=
    (mdifferentiable_chart (I := 𝓡 n) p).mfderiv_bijective (mem_chart_source Q p) |>.injective bZW
  exact (smul_eq_zero.mp aRb).resolve_left (by norm_num)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem gME
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (Y : ∀ s, Qb (𝓡 n) (A.wJ Z s)) (U : Set ℝ)
    (hU : IsOpen U) (hKU : Set.Icc 0 (Real.sqrt b) ⊆ U)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) U)
    (hY : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨A.wJ Z s, Y s⟩ : Qu (𝓡 n) M)) U)
    (hY0 : Y 0 = 0) :
    ∃ V : b2D F T 0 b (A.path Z b hb hmax),
      V.toaqx.ac1 = A.wJ Z ∧
        ∀ s ∈ Set.Icc 0 (Real.sqrt b), (atq V.toaqx s : E) = Y s := by
  let eeo : ∀ s, ℝ →L[ℝ] Qb (𝓡 n) (A.wJ Z s) :=
    fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (Y s)
  have mku (z : ℝ) : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨A.wJ Z s, eeo s z⟩ : Qu (𝓡 n) M)) U :=
    f1U (A.wJ Z) Y (fun _ ↦ z) U hU hα contDiffOn_const hY
  obtain ⟨f, Ω, N, hΩ, hN, h0N, hKN, hf, hcenter, nT, aev⟩ :=
    j2M (A.wJ Z) eeo U
      (Set.Icc 0 (Real.sqrt b)) hU isCompact_Icc hKU hα mku
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds h0N)
  have u7 : Set.Ioo (-ρ) ρ ⊆ N := by
    intro z hz
    apply hρN
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hz
  have bOP : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ Ω :=
    fun z hz ↦ hKN ⟨hz.1, u7 hz.2⟩
  have hf' : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ f Ω := by
    convert! hf using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have mkv : eeo 0 = 0 := by
    ext z
    simp [eeo, hY0]
  obtain ⟨V, _, hVf, _, _⟩ := j20
    jo aaJ ko A Z b hb hmax f Ω hΩ hf' ρ hρ bOP
    (fun s _ ↦ hcenter s) (fun z _ ↦ (nT 0 mkv z).trans (hcenter 0).symm)
  refine ⟨V, funext (fun s ↦ (hVf s 0).trans (hcenter s)), ?_⟩
  intro s hs
  have aaL : (atq V.toaqx s : E) =
      jV (n := n) (fun z ↦ f (s, z)) 0 :=
    congrArg (fun γ : ℝ → M ↦ (jV γ 0 : E)) (funext (hVf s))
  rw [aaL]
  have hc : (fun u : ℝ ↦ f (s, u • (1 : ℝ))) = (fun u ↦ f (s, u)) := by
    funext u
    simp only [smul_eq_mul, mul_one]
  have hv := aev s hs (1 : ℝ)
  rw [hc] at hv
  simpa only [eeo, ContinuousLinearMap.toSpanSingleton_apply_one] using hv
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] {ι : Type v} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qey (α : ℝ → M)
    (P : ι → ∀ t, Qb (𝓡 n) (α t))
    (U : Set ℝ) (hU : IsOpen U)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hP : ∀ i, Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨α t, P i t⟩ : Qu (𝓡 n) M)) U) :
    Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨α t, ∑ i, P i t⟩ : Qu (𝓡 n) M)) U := by
  intro s hs
  let p := α s
  let V := U ∩ α ⁻¹' (chartAt E p).source
  have hV : IsOpen V := hα.continuousOn.isOpen_inter_preimage hU (chartAt E p).open_source
  have hsV : s ∈ V := ⟨hs, mem_chart_source E p⟩
  let v : ι → ℝ → E := fun i t ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (α t) (P i t)
  have hv (i : ι) : Qj ℝ ∞ (v i) V :=
    fpZ p α (P i) V ((hP i).mono Set.inter_subset_left)
      (fun _ ht ↦ ht.2)
  have hsum : Qj ℝ ∞ (fun t ↦ ∑ i, v i t) V :=
    ContDiffOn.sum (fun i _ ↦ hv i)
  have hlocal : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨α t, aaf p (∑ i, v i t) (α t)⟩ : Qu (𝓡 n) M)) V :=
    (dy6 p (fun t ↦ ∑ i, v i t) V hsum).comp
      (contMDiffOn_id.prodMk (hα.mono Set.inter_subset_left)) (fun _ ht ↦ ⟨ht, ht.2⟩)
  apply ((hlocal.contMDiffAt (hV.mem_nhds hsV)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hV.mem_nhds hsV] with t ht
  have heq : aaf p (∑ i, v i t) (α t) = ∑ i, P i t := by
    change (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (α t)).inverse (∑ i, v i t) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ bms p (α t) (P i t) ht.2)
  rw [heq]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5d {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) (u v w : E) :
    (F.connection (T - s ^ 2)).curvature ((chartAt E p).symm y)
        (aaf p u ((chartAt E p).symm y))
        (aaf p v ((chartAt E p).symm y))
        (aaf p w ((chartAt E p).symm y)) =
      aaf p (j2R (aqy F T p) (s, y) u v w)
        ((chartAt E p).symm y) := by
  let C := a36 (aqy F T p)
  let Ω := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  have hC : Qw ℝ C (s, y) :=
    ((dCx (aqy F T p) Ω
      (isOpen_Ioo.prod (chartAt E p).open_target)
      (bGy F T b hb ko p)
      (fun z hz a ha ↦ bUs F T p z hz.2 a ha)).contDiffAt
      ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds ⟨hs, hy⟩)).differentiableAt
        (by simp)
  have h := mkh F jo T b hb ko p s hs y hy u v w
  dsimp only [ccr] at h
  rw [b4S C s y hC] at h
  exact h
set_option backward.isDefEq.respectTransparency false in
theorem qeL {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (s : ℝ) (y : E) (hy : y ∈ (chartAt E p).target) (v w : E) :
    aqy F T p (s, y) v w =
      (F.metric (T - s ^ 2)).inner ((chartAt E p).symm y)
        (aaf p v ((chartAt E p).symm y))
        (aaf p w ((chartAt E p).symm y)) := by
  rw [aUn p v y hy, aUn p w y hy]
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem y44 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) (a v w : E) :
    j2T (aqy F T p) (a3n F T p) (s, y) a v w =
      b7d F T ((chartAt E p).symm y) s
        (aaf p a ((chartAt E p).symm y))
        (aaf p v ((chartAt E p).symm y))
        (aaf p w ((chartAt E p).symm y)) := by
  let q := (chartAt E p).symm y
  let D := F.connection (T - s ^ 2)
  have kq : aqy F T p (s, y)
      (j2R (aqy F T p) (s, y) v a v) a =
      D.jW q (aaf p v q) (aaf p a q)
        (aaf p a q) (aaf p v q) := by
    rw [qeL F T p s y hy,
      ← y5d F jo T b hb ko p s hs y hy v a v]
    rfl
  unfold j2T b7d
  rw [kq, qeL F T p s y hy,
    y4Z F jo T b hb ko p s hs y hy,
    qeH F jo T b hb ko p s hs y hy,
    qeH F jo T b hb ko p s hs y hy]
  ring
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qeF
    (A : apa F T iE p) (Z : Qb (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (Y : ∀ s, Qb (𝓡 n) (A.wJ Z s))
    (HY : agB (n := n) (abF 0 b)
      (A.wJ Z) Y)
    (V : aqx F T 0 b (A.path Z b hb hmax))
    (hbase : V.ac1 = A.wJ Z)
    (aaL : ∀ s ∈ abF 0 b, (atq V s : E) = Y s)
    (D : aHY V) (s : ℝ) (hs : s ∈ abF 0 b) :
    bDB V D s =
      b7d F T (A.wJ Z s) s
        (jV (A.wJ Z) s) (Y s)
        (ajM F (fun r ↦ T - r ^ 2) (A.wJ Z) Y
          (abF 0 b) HY s) := by
  have hKd : Qz ℝ (abF 0 b) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (le_refl 0) hb)
  have hs' : s ∈ Set.Ico 0 (Real.sqrt iE) :=
    ⟨by simpa only [abF, Real.sqrt_zero] using hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hα := (dCA A Z s hs').mdifferentiableAt
    (by simp)
  have hpull := y4O F (fun r ↦ T - r ^ 2)
    V.ac1 (A.wJ Z) (atq V) Y
    (abF 0 b) D.aD9 HY hbase aaL s hs (hKd s hs) hα
  have abx : (acy V.ac1 (abF 0 b) s : E) =
      jV (A.wJ Z) s := by
    rw [hbase]
    exact cnv _ _ _ (hKd s hs) hα
  rw [qeP]
  let Q : M → E → E → E → ℝ := fun q a y w ↦
    b7d F T q s a y w
  exact congrArg₂ (fun q a ↦ Q q a
      (atq V s) (ajM F (fun r ↦ T - r ^ 2)
        V.ac1 (atq V) (abF 0 b)
        D.aD9 s)) (congrFun hbase s) abx |>.trans
    (congrArg₂ (Q (A.wJ Z s) (jV (A.wJ Z) s))
      (aaL s hs) hpull)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5p
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    dVO F T 0 b (A.path Z b hb hmax)
      (aTj (bGx A Z W b hb hmax).toaqx) := by
  let V := (bGx A Z W b hb hmax).toaqx
  let R := j2U jo aaJ ko A Z b hb hmax
  let K := abF 0 b
  obtain ⟨Q⟩ := y4Q iE aaJ hmax ko R.path V
  refine ⟨R, Q, jF6 A Z W b hb hmax, ?_⟩
  intro s hs y5q
  let x0 := R.path.curve s
  let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  let Ω := V.awH ∩ H ⁻¹' (chartAt E x0).source
  let U0 := (fun r : ℝ ↦ (r, (0 : ℝ))) ⁻¹' Ω
  let U := (U0 ∩ R.path.domain) ∩ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  let x : ℝ → E := fun r ↦ (chartAt E x0) (R.path.curve r)
  let v : ℝ → E := fun r ↦ deriv (fun u ↦ (chartAt E x0) (V.wJ r u)) 0
  let C := a36 (aqy F T x0)
  let d : ℝ → E := fun r ↦ deriv v r + C (r, x r) (deriv x r) (v r)
  obtain ⟨hU0, hbase, hq0, hv0, aaL⟩ := y4T V x0
  have fHy : V.ac1 = R.path.curve :=
    j2O A Z W b hb hmax
  have hx_eq : x = fun r ↦ (chartAt E x0) (A.wJ Z r) := rfl
  have hv_eq : v = fun r ↦
      deriv (fun u : ℝ ↦ (chartAt E x0) (A.wJ (Z + u • W) r)) 0 := by
    funext r
    simp only [v, V, qeD]
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have y5r : s ∈ U0 := by
    refine ⟨V.aA2 ⟨hs, neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩, ?_⟩
    change V.ac1 s ∈ (chartAt E x0).source
    rw [fHy]
    exact mem_chart_source E x0
  have hU : IsOpen U := (hU0.inter R.path.acq).inter isOpen_Ioo
  have hsU : s ∈ U := ⟨⟨y5r, R.path.adn hs⟩, htime⟩
  have hUR : U ⊆ R.path.domain := fun _ hr ↦ hr.1.2
  have hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ R.path.curve U := R.path.smooth.mono hUR
  have hq : ∀ r ∈ U, R.path.curve r ∈ (chartAt E x0).source := by
    intro r hr
    rw [← fHy]
    exact hq0 r hr.1.1
  have hv : Qj ℝ ∞ v U := hv0.mono (fun _ hr ↦ hr.1.1)
  have hx : Qj ℝ ∞ x U := (contMDiffOn_chart.comp hγ hq).contDiffOn
  have hcast (q q' : M) (h : q = q') (w : Qb (𝓡 n) q) :
      (h ▸ w : TangentSpace (𝓡 n) q') = (show TangentSpace (𝓡 n) q' from w) := by
    cases h
    rfl
  have heq : ∀ r ∈ K ∩ U, aaf x0 (v r) (R.path.curve r) = Q.field r := by
    intro r hr
    have hf := aaL r hr.2.1.1
    change (aaf x0 (v r) (V.ac1 r) : E) = atq V r at hf
    rw [fHy] at hf
    have hQ := Q.agrees r hr.1
    simp only [hcast] at hQ
    exact hf.trans ((qeA V r hr.1).trans hQ.symm)
  have hKd : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (by norm_num) hb)
  have qeS := hx.contDiffAt (hU.mem_nhds hsU)
  have g8M := hv.contDiffAt (hU.mem_nhds hsU)
  have hxd := qeS.differentiableAt (by simp)
  have hvd := g8M.differentiableAt (by simp)
  have hx2 := (qeS.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hv2 := (g8M.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hgd := (hγ.contMDiffAt (hU.mem_nhds hsU)).mdifferentiableAt (by simp)
  have abx := (cnv R.path.curve K s (hKd s hs) hgd).trans
    (bOK x0 R.path.curve s (deriv x s) (hq s hsU) hgd
      hxd.hasDerivAt).symm
  have dkS : (acy (n := n) R.path.curve K s : E) = deriv x s := by
    have h := congrArg (fun z : Qb (𝓡 n) (R.path.curve s) ↦ (z : E)) abx
    simpa only [x0, ccs] using h
  have fL9 : (Q.field s : E) = v s := by
    have h := congrArg (fun z : Qb (𝓡 n) (R.path.curve s) ↦ (z : E))
      (heq s ⟨hs, hsU⟩).symm
    simpa only [x0, ccs] using h
  have fO := fp6 F T iE aaJ ko x0
    R.path.curve Q.field K U Q.extension hU hγ hq v hv heq s hs hsU (hKd s hs) htime
  have a1l : (Q.cCV s : E) = d s := by
    have h := congrArg (fun z : Qb (𝓡 n) (R.path.curve s) ↦ (z : E)) fO
    simpa only [bJJ.cCV, d, C, x, x0,
      eQP, ccs] using h
  have kJ := y5s iE aaJ ko R.path
    (aTj V) Q x0 U hU hUR hq (fun _ hr ↦ hr.2) v hv heq s hs hsU
  have bVN : (Q.eyX s : E) =
      deriv d s + C (s, x s) (deriv x s) (d s) := by
    have h := congrArg (fun z : Qb (𝓡 n) (R.path.curve s) ↦ (z : E)) kJ
    simpa only [d, C, x, x0, eQP,
      ccs] using h
  have lgG := mkl jo aaJ ko A Z b hb hmax
    x0 s hs (mem_chart_source E x0)
  have zW : deriv (deriv x) s =
      (aWu (aqy F T x0) (a3n F T x0)
        (s, (x s, deriv x s))).2 := by
    have hd := (lgG.hasFDerivAt.snd).hasDerivAt
    have hd' : Qm (deriv x)
        (aWu (aqy F T x0) (a3n F T x0)
          (s, (x s, deriv x s))).2 s := by
      simpa [hx_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply] using hd
    exact hd'.deriv
  have mkm := y5t jo aaJ ko A
    Z W b hb hmax x0 s hs (mem_chart_source E x0)
  dsimp only at mkm
  simp only [cmB, zero_smul, add_zero] at mkm
  have aj7 : deriv (deriv v) s =
      (fderiv ℝ (aWu (aqy F T x0)
        (a3n F T x0)) (s, (x s, deriv x s)) (0, (v s, deriv v s))).2 := by
    have hd := (mkm.hasFDerivAt.snd).hasDerivAt
    have hd' : Qm (deriv v)
        (fderiv ℝ (aWu (aqy F T x0)
          (a3n F T x0)) (s, (x s, deriv x s)) (0, (v s, deriv v s))).2 s := by
      simpa [hx_eq, hv_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply] using hd
    exact hd'.deriv
  have hres := y5u F jo T iE aaJ ko x0 x v s
    htime rfl hxd hx2 hvd hv2 zW aj7 y5q
  unfold fpP
  dsimp only
  rw [dkS, fL9, a1l, bVN]
  exact hres
theorem y5v
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    ∃ Y : ∀ τ, Qb (𝓡 n) ((A.path Z b hb hmax).curve τ),
      dVO F T 0 b (A.path Z b hb hmax) Y ∧
      f1h (A.cKE Z b hb hmax) Y
        (((congrFun (A.aFA Z b hb hmax) 0).trans (A.bfQ Z)).symm ▸ ((2 : ℝ) • W)) ∧
      ∀ τ ∈ Set.Icc 0 b,
        ((congrFun (A.aFA Z b hb hmax) τ) ▸ Y τ : Qb (𝓡 n) (A.gamma Z τ)) =
          A.aGm Z τ W := by
  exact ⟨aTj (bGx A Z W b hb hmax).toaqx,
    y5p jo aaJ ko A Z W b hb hmax,
    y5l aaJ ko A Z W b hb hmax,
    y5o A Z W b hb hmax⟩
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.afB
variable (S : afB.{u})
theorem eV3 {epsilon : ℝ}
    (he : epsilon ≤ S.aiz.dVe) :
    anJ * epsilon ≤ S.aiz.cKf.l8 :=
  (mul_le_mul_of_nonneg_left he cf6.le).trans
    S.aiz.l6H
theorem ysG :
    anJ * S.setup.epsilon ≤ S.aiz.cKf.l8 := by
  apply S.eV3
  linarith [S.aiz.jXc, S.setup.epsilon_pos]
section maU
end maU
theorem ysH (rho delta : ℝ) (hr : 0 < rho) (hd : 0 < delta) :
    S.setup.selector.h rho delta ≤ min (rho * delta) (rho / (2 * S.setup.C)) := by
  rw [S.aiz.jXe]
  exact le_min (S.aiz.fZA.h_le rho delta hr hd)
    (S.aiz.fZA.ecS rho delta hr hd)
end PoincareMT.afB
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Function
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}} (G : boH F)
theorem yjK {T a b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T a b x y) {s : ℝ} (hs : s ∈ Ioo a b) :
    dre G.realization (p.curve s)
        (mfderiv 𝓘(ℝ, ℝ) (gI 3) p.curve s 1)
        (mfderiv 𝓘(ℝ, ℝ) (gI 3) p.curve s 1) =
      G.toacL.e9.q8.inner (p.curve s)
        (p.zP s) (p.zP s) := by
  change G.toacL.e9.q8.inner (p.curve s)
      (k6.aEb G.toacL p.curve s)
      (k6.aEb G.toacL p.curve s) = _
  rw [← k6.eQK p hs]
theorem yjo
    (j5 : aaM.{u} 3)
    {C : l5.{u}} {origin scale : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    (aMI : RiemannianMetric 3 C.carrier) {mu : ℝ} (hmu : 0 < mu)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : Qb (𝓡 3) z.val),
      scale * (mu * aMI.inner z.val v v) ≤ e.abL s hs z.val v v)
    {T tau a b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (ha : 0 < a) (hab : a < b) (a8a : b ≤ tau)
    (himage : MapsTo p.curve (Ioo a b) (range (ato G.realization e))) :
    ∃ beta : ℝ → (G.realization.oZ.interval
        (ap5 origin scale e.iO J)).Point × U,
      EqOn (ato G.realization e ∘ beta) p.curve (Ioo a b) ∧
        Qi beta (Ioo a b) ∧
        Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => (beta t).2.val) (Ioo a b) ∧
        (∀ t ∈ Ioo a b, (beta t).1.val = G.realization.e9.rW (p.curve t)) ∧
        (∀ t ∈ Ioo a b,
          mu * M08.apu aMI (fun r => (beta r).2.val) t ≤
            bwk p t) ∧
        Qq (M08.apu aMI (fun t => (beta t).2.val)) volume a b ∧
        mu * (∫ t in a..b, M08.apu aMI (fun r => (beta r).2.val) t) ≤
          ∫ t in a..b, bwk p t := by
  have hsub : Ioo a b ⊆ Ioo 0 tau := Ioo_subset_Ioo ha.le a8a
  obtain ⟨beta, heq, hcont, l7, lB, zQ⟩ :=
    pYz G e hI aMI mu hbound (nonempty_Ioo.mpr hab)
      isOpen_Ioo (p.a2Y.mono hsub) himage
  have mo := ixJ j5 p ha hab.le a8a
  have hpoint : ∀ t ∈ Ioo a b,
      mu * M08.apu aMI (fun r => (beta r).2.val) t ≤
        bwk p t := by
    intro t ht
    apply ((zQ t ht).trans_eq (yjK G p (hsub ht))).trans
    exact le_add_of_nonneg_left (le_max_right _ _)
  obtain ⟨hint, yjL⟩ := l9c aMI hab.le hmu
    l7 (bwk p) mo hpoint
  exact ⟨beta, heq, hcont, l7, lB, hpoint, hint, yjL⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M13
export PoincareMT.aDq.aXs (dFd)
end PoincareMT.M13
namespace PoincareMT.Proofs.wI
variable {F : kW.{u}} {window : al9 F}
theorem ymb (R : cnN window)
    {C : l5.{u}} {origin d duration : ℝ}
    (hd : 0 < d) (a1V : d < duration)
    {J : mO} (hJ : J.domain = Icc (-d) 0)
    {U : TopologicalSpace.Opens C.carrier}
    (e : rJ F C origin 1 (Icc (-duration) 0) U)
    (htime : ∀ s ∈ J.domain, origin + s / 1 ∈ R.history.generalized.interval) :
    ∃ lifted : abI R.history.generalized C origin 1 J.domain U,
      (∀ s hs x, x ∈ U →
        R.history.history.forward (origin + s / 1) (htime s hs)
          (lifted.forward s hs x) = e.forward s
            (show s ∈ Icc (-duration) 0 from by
              have h := hJ ▸ hs; exact ⟨by linarith [h.1], h.2⟩) x) ∧
      (∀ s hs x, x ∈ U → ∀ v w : Qb (𝓡 3) x,
        lifted.abL s hs x v w = e.abL s
          (show s ∈ Icc (-duration) 0 from by
            have h := hJ ▸ hs; exact ⟨by linarith [h.1], h.2⟩) x v w) := by
  have hsub : J.domain ⊆ Icc (-duration) 0 := by
    rw [hJ]
    exact Icc_subset_Icc (by linarith) le_rfl
  let short := e.restrict hsub J.ordConnected (Subset.refl (U : Set C.carrier))
  have l7 (s : ℝ) (hs : s ∈ J.domain) :
      short.forward s hs '' U ⊆ aUP F (origin + s / 1) := by
    have hsJ : s ∈ Icc (-d) 0 := hJ ▸ hs
    exact e.dds (hsub hs)
      ⟨-duration, ⟨le_rfl, by linarith⟩, by linarith [hsJ.1]⟩
  exact R.history.cJP C origin 1 J.domain U U.isOpen htime short l7
theorem ymc (P : aBn.{u})
    (R : cnN window)
    {C : l5.{u}} {origin : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI R.history.generalized C origin 1 J.domain U)
    (s : ℝ) (hs : s ∈ J.domain) (htime : origin + s / 1 ∈ R.history.generalized.interval)
    (x : U) :
    afA R.geometry.toacL.wC (e.aaF s hs x.val) =
      (F.connection (origin + s / 1)).aF
        (R.history.history.forward (origin + s / 1) htime (e.forward s hs x.val)) := by
  change afA R.geometry.wC
    (⟨origin + s / 1, e.forward s hs x.val⟩ : R.history.generalized.point) = _
  rw [M13.dFd R.geometry P.m13,
    ← R.history.aBH (origin + s / 1) htime]
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M45
theorem yoN :
    ∃ aLZ : ℝ, 0 < aLZ ∧ fW9.{u} aLZ := by
  obtain ⟨aLZ, hpos, _, hbound⟩ :=
    RiemannianMetric.lFL.{u}
  refine ⟨aLZ, hpos, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ g D hcomplete mo epsilon hepsilon cQ
  cases isEmpty_or_nonempty M with
  | inl hempty =>
    exact ⟨1, zero_lt_one, fun N _ _ => isEmptyElim N.center⟩
  | inr hnonempty =>
    obtain ⟨jXb, if3, jg⟩ := hbound M g D hcomplete
      (fun x v w hv hw hvw => mo x v w ⟨hv, hw, hvw⟩)
      epsilon hepsilon cQ
    exact ⟨jXb, if3, fun N _ hN => jg N hN⟩
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem rOV : N.btt N := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
  intro z hz
  simp only [one_mul]
private theorem kxP {i : ℤ}
    (hi : i ∈ (ae6.finite 0 0).active)
    (hj : i + 1 ∈ (ae6.finite 0 0).active) : False := by
  simp only [ae6.active, Set.mem_Icc] at hi hj
  omega
def ac7h : aaz g N.epsilon where
  shape := .finite 0 0
  b9 := fun _ => N
  axq := {N}
  selected := fun _ _ => ⟨N, rfl, N.rOV⟩
  aBj := ⟨0, le_rfl, le_rfl⟩
  aaX := fun _ _ => rfl
  boJ := by
    intro i hi j hj hij
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
  aX5 := fun _ hi hj => (kxP hi hj).elim
  aBY := fun _ hi hj => (kxP hi hj).elim
  aGi := fun _ hi hj => (kxP hi hj).elim
  bcp := by
    intro i hi j hj hij
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
  bkI := fun _ hi hj => (kxP hi hj).elim
end PoincareMT.d9
end
