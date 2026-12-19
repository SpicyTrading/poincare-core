/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Countable.Defs
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import PoincareCore.Part354
import PoincareCore.Part355
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => ContDiff
local notation:max "Qi" => Continuous
local notation:max "Qj" => ConnectedSpace
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => MeasurableSpace
local notation:max "Qm" => IsCompact
local notation:max "Qn" => MDifferentiableAt
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => HasDerivAt
local notation:max "Qq" => IntervalIntegrable
local notation:max "Qr" => BorelSpace
local notation:max "Qs" => AddCircle
local notation:max "Qt" => ContDiffOn
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => HasCompactSupport
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter MeasureTheory
open PoincareMT Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open scoped Manifold ContDiff Bundle Topology
universe u
theorem PoincareMT.nMy :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [Ql M] [Qr M]
        [T3Space M] [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M]
        (g : PoincareMT.RiemannianMetric 3 M) (D : PoincareMT.aO g),
        PoincareMT.mC g →
        (∀ (x : M) (v w : Qf (𝓡 3) x),
          -1 ≤ D.oH x v w) →
        ∀ p : M,
          (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  classical
  let δ : ℝ := 1/512
  let θ : ℝ := 1/8192
  let aMd := 1-δ^2/16
  let c := 1-δ^2/32
  let aJv := 1-δ^2/64
  have hδ : 0<δ := by norm_num [δ]
  have aqC : δ≤1/256 := by norm_num [δ]
  have hθ : 0<θ := by norm_num [θ]
  have bN7 : θ<Real.pi/2 := by
    dsimp [θ]
    linarith [Real.pi_gt_three]
  have iJ : 1-δ^2/8<aMd := by norm_num [aMd,δ]
  have aec : aMd<c := by norm_num [aMd,c,δ]
  have aeB : c<aJv := by norm_num [c,aJv,δ]
  have cx1 : aJv<1 := by norm_num [aJv,δ]
  have hc : 0≤c := by norm_num [c,δ]
  have hcθ : c<Real.cos (2*θ) := by
    have hcos := Real.one_sub_sq_div_two_le_cos (x := 2*θ)
    norm_num [c,δ,θ] at hcos ⊢
    linarith
  obtain ⟨_, dwZ⟩ := sqZ 3
    (by norm_num) θ hθ
  by_contra aKA
  obtain ⟨A, S, kZ, ow, hconv, hdiv, _, _, _, _, hmax⟩ := dwZ aKA
  let : ProperSpace S.aoy.carrier := kZ
  have abo : ∀ K : ℝ, ∃ j, K < (A j).eG7 := by
    intro K
    obtain ⟨j,hj⟩ := ((tendsto_atTop.1 hdiv) (K+1)).exists
    exact ⟨j,by linarith⟩
  obtain ⟨B,y,b,ρ,φ,ref,q,hB,dw0,hBmax,hy,cj4,hb,bBN,hρ,hρb,
      aLC,hφ,href,eG8,hq,hpos,hazero,aeWs,ajO,al5⟩ :=
    RiemannianMetric.sq3
      (fun j => (A j).metric) (fun j => (A j).connection)
      (fun j => (A j).complete) (fun j => (A j).a6h)
      (fun j => (A j).point) hconv ow
      hδ aqC iJ aec aeB cx1
      (by norm_num : (0:ℝ)<1) le_rfl (by norm_num : (1:ℝ)<2) abo
  let : ProperSpace (S.aoy.bsk y).carrier := by
    change ProperSpace S.aoy.carrier
    exact kZ
  obtain ⟨_, hgrowth⟩ :=
    RiemannianMetric.sq4
      3 (by norm_num) θ hθ bN7
  obtain ⟨ψ,hpos',rest⟩ := hgrowth
    (fun j => (A (φ j)).metric) (fun j => (A (φ j)).connection)
    (fun j => (A (φ j)).complete) (fun j => (A (φ j)).a6h)
    ref q eG8 (σ := 1/4) (by norm_num) hc hcθ aec aeB
    hρ (by linarith) bBN aLC B hBmax
    (fun z hz => by
      change (1/4:ℝ)*B z ≤ dist z y
      simpa only [div_eq_mul_inv,mul_comm,one_mul] using cj4 z hz)
    (fun j => (hq j).1) (fun j => (hq j).2.1) (fun j => (hq j).2.2) al5
  let a : ℕ → ℝ := fun j => letI := (A (φ j)).metric.toMetricSpace
    aoR c b (q j)
  let G := fun j => ac3 (A (φ (ψ j))).metric ((4*a (ψ j))^2)⁻¹
    (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) (hpos' j))))
  let DS := fun j => asA (A (φ (ψ j))).metric
    (A (φ (ψ j))).connection ((4*a (ψ j))^2)⁻¹
    (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) (hpos' j))))
  obtain ⟨S',hψ,cQ,a3J,cqJ,c68,_,_,_,_,hrank,fCw⟩ := rest
  have hsec' (j : ℕ) (x : (A (φ (ψ j))).carrier)
      (v w : Qf (𝓡 3) x) : -1 ≤ (DS j).oH x v w := by
    have hh := kGj (A (φ (ψ j))).metric
      (A (φ (ψ j))).connection ((4*a (ψ j))^2)⁻¹
      (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) (hpos' j)))) 1
      (A (φ (ψ j))).a6h x v w
    simp only [one_div,inv_inv] at hh
    have hrpos : 0<4*a (ψ j) := mul_pos (by norm_num) (hpos' j)
    have bxh : 4*a (ψ j)≤1 := cQ j
    change -1 ≤ (asA _ _ _ _).oH x v w
    nlinarith
  let A' : ℕ → cX0 3 := fun j =>
    { carrier := (A (φ (ψ j))).carrier
      metric := G j
      connection := DS j
      point := q (ψ j)
      complete := cj3 (A (φ (ψ j))).metric _ _
        (A (φ (ψ j))).complete
      a6h := hsec' j }
  have j4 := hmax A' S' a3J cqJ c68 fCw
  exact (not_lt_of_ge j4) hrank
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
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uuV
    (A : agw g c0 c1) {v : ℝ → aW → M}
    (hbase : ∀ p, v 0 p = A.map p)
    (aDY : ∀ t x y, v t (g8 (x + c9) y) =
      v t (g8 x y))
    (hc : ∀ i : Fin 2, Qg (bCy g v i) pJ)
    (hA : Qe (𝓡 2) (𝓡 n) ∞ A.map
      {p : aW | p 1 ∈ Ioo (0 : ℝ) 1}) (i : Fin 2) :
    ∀ y ∈ Icc (0 : ℝ) 1,
      bCy g v i (g8 c9 y) =
        bCy g v i (g8 0 y) := by
  have p8 : 0 ≤ c9 := by unfold c9; positivity
  have aa9 : IsOpen {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (by fun_prop)
  have w8 (x : ℝ) : Qi (fun y : ℝ => g8 x y) := by
    unfold g8
    fun_prop
  have hclosed (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c9) :
      Qg (fun y => bCy g v i (g8 x y))
        (Icc (0 : ℝ) 1) :=
    (hc i).comp (w8 x).continuousOn (fun _ hy => ⟨hx.1, hx.2, hy.1, hy.2⟩)
  have heq : EqOn
      (fun y => bCy g v i (g8 c9 y))
      (fun y => bCy g v i (g8 0 y)) (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hcol (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c9) :
        mfderivWithin (𝓡 2) (𝓡 n) (v 0) pJ (g8 x y)
          (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        mfderiv (𝓡 2) (𝓡 n) A.map (g8 x y)
          (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      rw [show v 0 = A.map from funext hbase]
      rw [mfderivWithin_eq_mfderiv
        (k6P.uniqueMDiffOn _ ⟨hx.1, hx.2, hy.1.le, hy.2.le⟩)
        ((hA.contMDiffAt (aa9.mem_nhds (show g8 x y ∈
          {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} from hy))).mdifferentiableAt (by simp))]
    have hshift : g8 c9 0 + g8 0 y =
        g8 c9 y := by
      ext j
      fin_cases j <;> simp [g8]
    have hd := uuW A (g8 0 y)
    rw [hshift] at hd
    have htime : (fun t => v t (g8 c9 y)) =
        fun t => v t (g8 0 y) := by
      funext t
      simpa only [zero_add] using aDY t 0 y
    have aev := congrArg (fun f : ℝ → M =>
      (jV (n := n) f 0 : Qa ℝ (Fin n))) htime
    have z4 : (v 0 (g8 c9 y),
        (jV (fun t => v t (g8 c9 y)) 0 :
          Qa ℝ (Fin n)),
        (mfderivWithin (𝓡 2) (𝓡 n) (v 0) pJ (g8 c9 y)
          (EuclideanSpace.basisFun (Fin 2) ℝ i) : Qa ℝ (Fin n))) =
      (v 0 (g8 0 y),
        (jV (fun t => v t (g8 0 y)) 0 : Qa ℝ (Fin n)),
        (mfderivWithin (𝓡 2) (𝓡 n) (v 0) pJ (g8 0 y)
          (EuclideanSpace.basisFun (Fin 2) ℝ i) : Qa ℝ (Fin n))) := by
      refine Prod.ext (congrFun htime 0) (Prod.ext aev ?_)
      rw [hcol c9 ⟨p8, le_rfl⟩, hcol 0 ⟨le_rfl, p8⟩, hd]
      rfl
    exact congrArg (fun q : M × Qa ℝ (Fin n) × Qa ℝ (Fin n) =>
      g.inner q.1 q.2.1 q.2.2) z4
  exact heq.of_subset_closure (hclosed c9 ⟨p8, le_rfl⟩)
    (hclosed 0 ⟨le_rfl, p8⟩) Ioo_subset_Icc_self
    (by rw [closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)])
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
theorem oAV
    (g : RiemannianMetric n M) {v : ℝ → aW → M}
    {ell : ℝ → aW} {x : ℝ} (i : Fin 2)
    (hJ : Qu ℝ (bCy g v i) (ell x))
    (hell : ∀ y, Qp ell (EuclideanSpace.basisFun (Fin 2) ℝ i) y)
    (lU : ∀ᶠ y in 𝓝 x, ell y ∈ interior pJ)
    (hbase : ∀ᶠ y in 𝓝 x, Qn (𝓡 2) (𝓡 n) (v 0) (ell y)) :
    Qp
      (fun y => g.inner (v 0 (ell y)) (jV (fun s => v s (ell y)) 0)
        (jV (fun z => v 0 (ell z)) y))
      (fderiv ℝ (bCy g v i) (ell x)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) x := by
  have hd := hJ.hasFDerivAt.comp_hasDerivAt x (hell x)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lU, hbase] with y hy hby
  have w8 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ell y 1 =
      EuclideanSpace.basisFun (Fin 2) ℝ i := by
    rw [mfderiv_eq_fderiv, (hell y).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hchain := mfderiv_comp_apply y hby (hell y).differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [w8] at hchain
  have abx : jV (n := n) (fun z => v 0 (ell z)) y =
      mfderiv (𝓡 2) (𝓡 n) (v 0) (ell y) (EuclideanSpace.basisFun (Fin 2) ℝ i) := hchain
  rw [abx]
  exact (oAW g v i hy).symm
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
def guV (F : bY k N (Icc a b))
    (time : ℝ) (dQ : ℝ × M → N) (r : ℝ) (f : aW → M)
    (w : ℝ × aW) : ℝ :=
  r * d6F (n := n) F time dQ (w.1, cZ1 f 0 w.2) +
    r⁻¹ * d6F (n := n) F time dQ (w.1, cZ1 f 1 w.2)
def lav (F : bY k N (Icc a b))
    (time : ℝ) (dQ : ℝ × M → N) (r : ℝ) (f : aW → M)
    (w : ℝ × aW) : ℝ :=
  r * deriv (fun s => d6F (n := n) F time dQ
    (s, cZ1 f 0 w.2)) w.1 +
    r⁻¹ * deriv (fun s => d6F (n := n) F time dQ
      (s, cZ1 f 1 w.2)) w.1
omit [Qd (𝓡 n) ∞ M] in
theorem oAQ (F : bY k N (Icc a b))
    (time : ℝ) {T : Set ℝ} (hT : IsOpen T) {O : Set M} (hO : IsOpen O)
    (dQ : ℝ × M → N)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) ∞ dQ (T ×ˢ O))
    (r : ℝ) {f : aW → M}
    (hf : Qe (𝓡 2) (𝓡 n) 1 f pJ)
    (hfO : MapsTo f pJ O)
    {s : ℝ} (hs : s ∈ T) {p : aW} (hp : p ∈ interior pJ) :
    guV (n := n) F time dQ r f (s, p) =
      aE9 (F.metric (time + s)) r (fun y => dQ (s, f y)) p := by
  have hn : pJ ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
  have hd := (hf.contMDiffAt hn).mdifferentiableAt one_ne_zero
  have hP := (aaV.contMDiffAt (x := (s, f p)) ((hT.prod hO).mem_nhds
    ⟨hs, hfO (interior_subset hp)⟩)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp p hP (mdifferentiableAt_const.prodMk hd)
  have hcol (i : Fin 2) : mfderiv (𝓡 2) (𝓡 k) (fun y => dQ (s, f y)) p
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) dQ (s, f p)
        (0, (cZ1 (n := n) f i p).snd) := by
    rw [mfderiv_prodMk mdifferentiableAt_const hd, mfderiv_const] at hchain
    have hh := congrArg (fun L : aW →L[ℝ] Qf (𝓡 k) (dQ (s, f p)) =>
      L (EuclideanSpace.basisFun (Fin 2) ℝ i)) hchain
    simpa +instances only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, cZ1,
      mfderivWithin_of_mem_nhds hn] using! hh
  simp only [guV, d6F,
    jv2, cZ1, aE9,
    xZ, hcol]
  ring
theorem uuX (F : bY k N (Icc a b))
    (time : ℝ) {T : Set ℝ} (hT : IsOpen T) {O : Set M} (hO : IsOpen O)
    (hTF : ∀ s ∈ T, time + s ∈ Ioo a b) (dQ : ℝ × M → N)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) ∞ dQ (T ×ˢ O))
    (r : ℝ) {f : aW → M}
    (hf : Qe (𝓡 2) (𝓡 n) 1 f pJ)
    (hfO : MapsTo f pJ O) :
    Qg (guV (n := n) F time dQ r f)
        (T ×ˢ pJ) ∧
      Qg (lav (n := n) F time dQ r f)
        (T ×ˢ pJ) := by
  have hK := oAR F time hT hO hTF dQ aaV
  have hV : IsOpen {v : TangentBundle (𝓡 n) M | v.proj ∈ O} :=
    hO.preimage (FiberBundle.continuous_proj (Qa ℝ (Fin n))
      (Qf (𝓡 n)))
  have hKt := uuY hT hV
    (d6F F time dQ) (hK.of_le (by simp))
  have harg (i : Fin 2) : Qg
      (fun w : ℝ × aW => (w.1, cZ1 (n := n) f i w.2))
      (T ×ˢ pJ) :=
    continuousOn_fst.prodMk ((guU hf i).comp
      continuousOn_snd (fun _ hw => hw.2))
  have hE (i : Fin 2) : Qg
      (fun w : ℝ × aW => d6F (n := n) F time dQ
        (w.1, cZ1 f i w.2)) (T ×ˢ pJ) :=
    hK.continuousOn.comp (harg i) (fun _ hw => ⟨hw.1, hfO hw.2⟩)
  have hD (i : Fin 2) : Qg
      (fun w : ℝ × aW => deriv (fun s => d6F (n := n) F time dQ
        (s, cZ1 f i w.2)) w.1) (T ×ˢ pJ) := by
    convert! hKt.comp (harg i) (fun _ hw => ⟨hw.1, hfO hw.2⟩) using 1
  exact ⟨((hE 0).const_mul r).add ((hE 1).const_mul r⁻¹),
    ((hD 0).const_mul r).add ((hD 1).const_mul r⁻¹)⟩
theorem oAS (F : bY k N (Icc a b))
    (time : ℝ) {T : Set ℝ} (hT : IsOpen T) {O : Set M} (hO : IsOpen O)
    (hTF : ∀ s ∈ T, time + s ∈ Ioo a b) (dQ : ℝ × M → N)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) ∞ dQ (T ×ˢ O))
    (r : ℝ) (f : aW → M) {s : ℝ} (hs : s ∈ T)
    (p : aW) (hp : f p ∈ O) :
    Qp (fun z => guV (n := n) F time dQ r f (z, p))
      (lav (n := n) F time dQ r f (s, p)) s := by
  have hK := oAR F time hT hO hTF dQ aaV
  have hV : IsOpen {v : TangentBundle (𝓡 n) M | v.proj ∈ O} :=
    hO.preimage (FiberBundle.continuous_proj (Qa ℝ (Fin n))
      (Qf (𝓡 n)))
  have hi (i : Fin 2) : Qp
      (fun z => d6F (n := n) F time dQ (z, cZ1 f i p))
      (deriv (fun z => d6F (n := n) F time dQ
        (z, cZ1 f i p)) s) s := by
    have h := (hK.contMDiffAt (x := (s, cZ1 f i p))
      ((hT.prod hV).mem_nhds ⟨hs, hp⟩)).comp s
        (contMDiffAt_id.prodMk (contMDiffAt_const (c := cZ1 f i p)))
    exact (h.contDiffAt.differentiableAt (by simp)).hasDerivAt
  exact ((hi 0).const_mul r).add ((hi 1).const_mul r⁻¹)
end PoincareMT
end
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
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uvi
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → P.charts.Point}
    (hf : Qe (𝓡 2) (𝓡 (n + 1)) 1 f pJ)
    (hfi : Qe (𝓡 2) (𝓡 (n + 1)) ∞ f ay3)
    {c : ℝ} (zW : ∀ p ∈ pJ,
      (f p).2 = P.circle.quotient (c * p 1)) :
    ∀ p ∈ pJ,
      (P.flow.metric t).inner (f p)
        (mfderivWithin (𝓡 2) (𝓡 (n + 1)) f pJ p
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) (P.charts.aWi (f p)) = c := by
  let : Bundle.RiemannianBundle (Qf (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨(P.flow.metric t).toRiemannianMetric⟩
  let J : aW → ℝ := fun p => (P.flow.metric t).inner (f p)
    (mfderivWithin (𝓡 2) (𝓡 (n + 1)) f pJ p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)) (P.charts.aWi (f p))
  have hc : Qg J pJ :=
    (guU hf 1).inner_bundle
      ((oY.ck1 P).c8V.continuous.comp_continuousOn
        hf.continuousOn)
  have hsub : ay3 ⊆ pJ := by
    rw [← dPK]
    exact subset_closure
  have heq : EqOn J (fun _ => c) ay3 := by
    intro p hp
    let L : aW →L[ℝ] ℝ := c • EuclideanSpace.proj (1 : Fin 2)
    have hquot : P.circle.quotient ∘ L =ᶠ[𝓝 p] Prod.snd ∘ f := by
      filter_upwards [a8W.mem_nhds hp] with q hq
      exact (zW q (hsub hq)).symm
    have h := otT P t
      ((hfi.contMDiffAt (a8W.mem_nhds hp)).mdifferentiableAt (by simp))
      L.differentiableAt hquot 1
    have hd : fderiv ℝ L p (EuclideanSpace.single (1 : Fin 2) 1) = c := by
      rw [L.fderiv]
      simp [L]
    rw [hd] at h
    have hpi := (interior_maximal hsub a8W) hp
    dsimp only [J]
    rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpi)]
    simpa only [eML, EuclideanSpace.basisFun_apply] using h.symm
  exact heq.of_subset_closure hc continuousOn_const hsub
    (by rw [dPK])
theorem uuS
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → P.charts.Point}
    (hf : Qe (𝓡 2) (𝓡 (n + 1)) 1 f pJ)
    (hfi : Qe (𝓡 2) (𝓡 (n + 1)) ∞ f ay3)
    {c : ℝ} (hc : c ≠ 0) (zW : ∀ p ∈ pJ,
      (f p).2 = P.circle.quotient (c * p 1)) :
    ∀ p ∈ pJ,
      mfderivWithin (𝓡 2) (𝓡 (n + 1)) f pJ p
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) ≠ 0 := by
  intro p hp hz
  have h := uvi P t hf hfi zW p hp
  rw [hz, map_zero, zero_apply] at h
  exact hc h.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
theorem jvw {x r : ℝ} {p : aW}
    (hp : p ∈ closedBall (g8 x 0) r ∩ S) :
    p - g8 x 0 ∈ closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} := by
  constructor
  · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hp.1
  · have hpos := ((aZJ p).mp hp.2).2.2.1
    change 0 ≤ (p - g8 x 0) 1
    simpa [g8] using hpos.le
theorem uph {x r : ℝ}
    (hx : r < x) (hP : x + r < c9) (hr : r < 1) :
    (fun z : aW => z + g8 x 0) ⁻¹'
      (closedBall (g8 x 0) r ∩ S) =ᵐ[volume]
        (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} : Set aW) := by
  have hK : MeasurableSet (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) :=
    measurableSet_closedBall.inter
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hbase := (ae_restrict_iff' hK).mp (guy hx hP hr)
  filter_upwards [hbase] with z hz
  apply propext
  constructor
  · intro hmem
    change z ∈ closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
    simpa only [add_sub_cancel_right] using jvw hmem
  · intro hmem
    refine ⟨?_, hz hmem⟩
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hmem.1
theorem k86 {E : Type*} [Qo E]
    [Qx ℝ E] {x r : ℝ}
    (hx : r < x) (hP : x + r < c9) (hr : r < 1) (f : aW → E) :
    (∫ p in closedBall (g8 x 0) r ∩ S, f p) =
      ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        f (z + g8 x 0) := by
  have ht := (measurePreserving_add_right volume (g8 x 0)).setIntegral_preimage_emb
    (Homeomorph.addRight (g8 x 0)).measurableEmbedding f
    (closedBall (g8 x 0) r ∩ S)
  exact ht.symm.trans (setIntegral_congr_set (uph hx hP hr))
theorem feB {E : Type*} [Qo E]
    {x r : ℝ} {f : aW → E}
    (hf : MemLp f 2 (volume.restrict
      (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}))) :
    MemLp (fun p => f (p - g8 x 0)) 2
      (volume.restrict (closedBall (g8 x 0) r ∩ S)) := by
  have hK : MeasurableSet (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) :=
    measurableSet_closedBall.inter
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have a5u : MeasurableSet (closedBall (g8 x 0) r ∩ S) :=
    measurableSet_closedBall.inter isOpen_interior.measurableSet
  have ht : MeasurePreserving (fun p : aW => p - g8 x 0) volume volume := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure aW) (-g8 x 0))
  exact (h7L ht hK
    (ae_restrict_of_forall_mem a5u (fun _ hp => jvw hp)) hf).1
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
namespace PoincareMT
local notation "v" => g8 (c9 / 2) 0
def cZV {M : Type*} (f g : aW → M) (p : aW) : M :=
  if p 0 = 0 then g (p + v) else if p 0 = c9 then g (p - v) else f p
theorem juL {M : Type*} (f g : aW → M)
    {p : aW} (hp : p 0 ∈ Ioo (0 : ℝ) c9) :
    cZV f g p = f p := by
  simp only [cZV, if_neg hp.1.ne', if_neg hp.2.ne]
theorem h6Y {M : Type*} (f g : aW → M) (y : ℝ) :
    cZV f g (g8 0 y) =
        g (g8 (c9 / 2) y) ∧
      cZV f g (g8 c9 y) =
        g (g8 (c9 / 2) y) := by
  have hP : c9 ≠ 0 := by unfold c9; positivity
  have hleft : g8 0 y + v = g8 (c9 / 2) y := by
    ext i; fin_cases i <;> simp [g8]
  have hright : g8 c9 y - v = g8 (c9 / 2) y := by
    ext i; fin_cases i <;> simp [g8]; ring
  simp only [cZV, g8, Matrix.cons_val_zero, if_neg hP]
  exact ⟨congrArg g hleft, congrArg g hright⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
theorem k87 {n : ℕ} {K : Set aW}
    (hK : IsClosed K) {u : aW → Qa ℝ (Fin n)}
    (hu : Qg u K) :
    ∃ v : aW → Qa ℝ (Fin n), Qi v ∧ EqOn v u K := by
  let : TietzeExtension (Qa ℝ (Fin n)) := TietzeExtension.of_homeo
    (Module.finBasis ℝ (Qa ℝ (Fin n))).equivFun.toContinuousLinearEquiv.toHomeomorph
  let uK : C(K, Qa ℝ (Fin n)) :=
    ⟨fun p => u p, continuousOn_iff_continuous_domRestrict.mp hu⟩
  obtain ⟨v, hv⟩ := uK.exists_restrict_eq hK
  exact ⟨v, v.continuous, fun p hp => ContinuousMap.congr_fun hv ⟨p, hp⟩⟩
theorem oyO {n : ℕ}
    {S : Set aW} (hS : Qm S)
    {u phi : aW → Qa ℝ (Fin n)}
    (hu : Qg u S) (hp : Qg phi S)
    {T : Set (Qa ℝ (Fin n))} (hT : IsOpen T) (huT : MapsTo u S T) :
    ∃ (delta : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))), 0 < delta ∧
      Qm K ∧ K ⊆ T ∧
      ∀ t : ℝ, |t| < delta → MapsTo (fun p => u p + t • phi p) S K := by
  have hKu : Qm (u '' S) := hS.image_of_continuousOn hu
  obtain ⟨eta, jh, aby⟩ := hKu.exists_cthickening_subset_open hT
    (by rintro _ ⟨p, hp, rfl⟩; exact huT hp)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hp
  let B := max C 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨eta / B, Metric.cthickening eta (u '' S), div_pos jh hB,
    hKu.cthickening, aby, ?_⟩
  intro t ht p hpS
  apply Metric.mem_cthickening_of_dist_le _ (u p) _ _ (mem_image_of_mem _ hpS)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hCB : ‖phi p‖ ≤ B := (hC p hpS).trans (by dsimp [B]; linarith [le_max_left C 0])
  exact (mul_le_mul_of_nonneg_left hCB (abs_nonneg t)).trans
    (le_of_lt ((lt_div_iff₀ hB).mp ht))
theorem oyP {O : Set aW} {i : Fin 2}
    {u v W Z : aW → ℝ}
    (hu : MemLp u 2 (volume.restrict O)) (hv : MemLp v 2 (volume.restrict O))
    (hW : MemLp W 2 (volume.restrict O)) (hZ : MemLp Z 2 (volume.restrict O))
    (hw : aaK i W u O) (hz : aaK i Z v O) :
    aaK i (fun p => W p + Z p) (fun p => u p + v p) O := by
  intro phi hp hc hs
  have hm := (hp.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
    ).mono_measure (Measure.restrict_le_self (s := O))
  have hdm := (((hp.continuous_fderiv (by simp)).clm_apply continuous_const
    ).memLp_of_hasCompactSupport (μ := volume) (p := 2)
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))
    ).mono_measure (Measure.restrict_le_self (s := O))
  simp only [add_mul]
  have hl := integral_add (hu.integrable_mul hdm) (hv.integrable_mul hdm)
  have hr := integral_add (hW.integrable_mul hm) (hZ.integrable_mul hm)
  simp only [Pi.mul_apply] at hl hr
  rw [hl, hr, hw phi hp hc hs, hz phi hp hc hs]
  ring
theorem upi {O : Set aW} {i : Fin 2}
    {u W : aW → ℝ} (hw : aaK i W u O) (t : ℝ) :
    aaK i (fun p => t * W p) (fun p => t * u p) O := by
  intro phi hp hc hs
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, hw phi hp hc hs, mul_neg]
theorem k88 {n : ℕ}
    {u phi : aW → Qa ℝ (Fin n)}
    {W : Fin 2 → aW → Qa ℝ (Fin n)}
    {a : aW} {R : ℝ}
    (hu : Qg u (Metric.closedBall a R)) (hp : Qh ℝ ∞ phi)
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (Metric.ball a R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j)
      (Metric.ball a R)) (t : ℝ) :
    Qg (fun p => u p + t • phi p) (Metric.closedBall a R) ∧
      (∀ i, MemLp (fun p => W i p + t • fderiv ℝ phi p (EuclideanSpace.single i 1)) 2
        (volume.restrict (Metric.ball a R))) ∧
      ∀ i j, aaK i
        (fun p => (W i p + t • fderiv ℝ phi p (EuclideanSpace.single i 1)) j)
        (fun p => (u p + t • phi p) j) (Metric.ball a R) := by
  have hm := eM6 hu 2
  have hpm := eM6 hp.continuous.continuousOn 2
    (a := a) (R := R)
  have hdm (i : Fin 2) := eM6
    ((hp.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn 2
      (a := a) (R := R) (u := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1))
  refine ⟨hu.add (hp.continuous.const_smul t).continuousOn,
    (fun i => (hW i).add ((hdm i).const_smul t)), ?_⟩
  intro i j
  let P := EuclideanSpace.proj (𝕜 := ℝ) j
  have aaj : aaK i
      (fun p => P (fderiv ℝ phi p (EuclideanSpace.single i 1))) (P ∘ phi)
      (Metric.ball a R) := by
    have h := aaK.of_contDiff (Ω := Metric.ball a R) Metric.isOpen_ball
      ((P.contDiff.comp hp).of_le (m := 1) (by simp)) (i := i)
    simpa only [fderiv_comp _ P.differentiableAt (hp.differentiable (by simp) _),
      P.fderiv, ContinuousLinearMap.comp_apply] using h
  exact oyP (P.comp_memLp' hm)
    ((P.comp_memLp' hpm).const_mul t) (P.comp_memLp' (hW i))
    ((P.comp_memLp' (hdm i)).const_mul t) (hw i j) (upi aaj t)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem amP.uo9
    (A : amP (n := n) e c0 c1)
    {O : Set aW} (hO : IsOpen O) (a : aW)
    {rho : ℝ} (jD : 0 < rho) (hKO : Metric.closedBall a rho ⊆ O)
    (hKS : Metric.closedBall a rho ⊆ S)
    (f : aW → M) (V : Fin 2 → aW → E)
    (hf : MemLp (e ∘ f) 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i b, aaK i (fun p => V i p b) (fun p => e (f p) b) O)
    (ht : ∀ i, ∀ᵐ p ∂volume.restrict O,
      V i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f p)))
    (hmatch : ∀ p : aW, rho * Real.exp (-1) ≤ dist p a →
      dist p a ≤ rho → f p = A.map p) :
    ∃ r : ℝ, 0 < r ∧ rho * Real.exp (-1) ≤ r ∧ r ≤ rho ∧
      ∃ B : amP (n := n) e c0 c1,
        B.map = (Metric.closedBall a r).piecewise f A.map ∧
        ∀ i, (B.column i : aW → E) =ᵐ[volume.restrict S]
          (Metric.closedBall a r).piecewise (V i) (A.column i) := by
  classical
  have upa := h7E isOpen_interior a jD hKS
    (e ∘ A.map) (fun i p => A.column i p) A.a5r
    (fun i => Lp.memLp (A.column i)) A.bIp
  have upb := h7E hO a jD hKO
    (e ∘ f) V hf hV hw
  obtain ⟨s, hs, upc, upe⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Icc (0 : ℝ) 1) ≠ 0 by simp) (upa.and upb)
  let r := rho * Real.exp (-s)
  have hr : 0 < r := mul_pos jD (Real.exp_pos _)
  have nW : rho * Real.exp (-1) ≤ r :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hs.2)) jD.le
  have tW : r ≤ rho := mul_le_of_le_one_right jD.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
  have cQ : Metric.closedBall a r ⊆ Metric.closedBall a rho :=
    Metric.closedBall_subset_closedBall tW
  have k85 := cQ.trans hKO
  have bu8 := cQ.trans hKS
  have alh (phi : aW → ℝ) (jw : Qh ℝ 1 phi) (i : Fin 2) :
      (∫ p in Metric.closedBall a r, phi p • V i p) +
        (∫ p in Metric.closedBall a r,
          fderiv ℝ phi p (EuclideanSpace.single i 1) • e (f p)) =
      (∫ p in Metric.closedBall a r, phi p • A.column i p) +
        (∫ p in Metric.closedBall a r,
          fderiv ℝ phi p (EuclideanSpace.single i 1) • e (A.map p)) := by
    refine (upe phi jw i).trans ((congrArg (fun v : E => r • v) ?_).trans
      (upc phi jw i).symm)
    apply integral_congr_ae
    filter_upwards with x
    have hdist : dist (a + r • lO (x - Real.pi)) a = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, amC, mul_one]
    have heq := hmatch (a + r • lO (x - Real.pi))
      (by rw [hdist]; exact nW) (by rw [hdist]; exact tW)
    dsimp only [r] at heq
    simp only [Function.comp_apply, heq]
  refine ⟨r, hr, nW, tW, ?_⟩
  exact A.replace Metric.isClosed_closedBall.measurableSet bu8 f V
    (hf.mono_measure (Measure.restrict_mono k85 le_rfl))
    (fun i => (hV i).mono_measure (Measure.restrict_mono k85 le_rfl))
    (fun i => (ht i).filter_mono (ae_mono (Measure.restrict_mono k85 le_rfl))) alh
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
theorem fKt {O : Set aW} (hO : IsOpen O)
    {u W : aW → ℝ} {i : Fin 2} (hu : Qt ℝ 1 u O)
    (hW : MemLp W 2 (volume.restrict O)) (hw : aaK i W u O) :
    W =ᵐ[volume.restrict O] (fun p => fderiv ℝ u p (EuclideanSpace.single i 1)) := by
  let D := fun p => fderiv ℝ u p (EuclideanSpace.single i 1)
  have hDc : Qg D O :=
    (hu.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hloc : LocallyIntegrableOn (fun p => W p - D p) O volume :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hW.locallyIntegrable (by norm_num))).sub
      (hDc.locallyIntegrableOn hO.measurableSet)
  have hzero := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hO.measurableSet] with p hp hpO
    exact sub_eq_zero.mp (hp hpO)
  intro phi hp hc hs
  have hpM := (hp.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
    ).mono_measure (Measure.restrict_le_self (s := O))
  have hWi : Integrable (fun p => phi p * W p) (volume.restrict O) := by
    have h := hpM.integrable_mul hW
    change Integrable (fun p => phi p * W p) (volume.restrict O) at h
    exact h
  have hDi : Integrable (fun p => phi p * D p) (volume.restrict O) := by
    have h := (enJ hO hp.continuous hc hs hDc).integrableOn (s := O)
    change Integrable (fun p => phi p * D p) (volume.restrict O) at h
    exact h
  have alR := enI hO hu hp hc hs (EuclideanSpace.single i 1)
  have aaj := hw phi hp hc hs
  have abY (p : aW) (hpO : p ∉ O) : phi p * (W p - D p) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hpS => hpO (hs hpS)), zero_mul]
  change (∫ p, phi p * (W p - D p)) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero abY]
  simp_rw [mul_sub]
  rw [integral_sub hWi hDi]
  change (∫ p in O, u p * fderiv ℝ phi p (EuclideanSpace.single i 1)) =
    -(∫ p in O, W p * phi p) at aaj
  rw [show (∫ p in O, u p * fderiv ℝ phi p (EuclideanSpace.single i 1)) =
      ∫ p in O, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p from
        integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _),
    show (∫ p in O, W p * phi p) = ∫ p in O, phi p * W p from
      integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)] at aaj
  change (∫ p in O, phi p * D p) =
    -(∫ p in O, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) at alR
  linarith
theorem uoO {m : ℕ} {O : Set aW}
    (hO : IsOpen O) {u : aW → Qa ℝ (Fin m)}
    {W : Fin 2 → aW → Qa ℝ (Fin m)}
    (hu : Qt ℝ 1 u O) (hW : ∀ i, MemLp (W i) 2 (volume.restrict O))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) O) :
    ∀ i, W i =ᵐ[volume.restrict O] (fun p => fderiv ℝ u p (EuclideanSpace.single i 1)) := by
  intro i
  have jU (j : Fin m) : (fun p => W i p j) =ᵐ[volume.restrict O]
      (fun p => (fderiv ℝ u p (EuclideanSpace.single i 1)) j) := by
    let P := EuclideanSpace.proj (𝕜 := ℝ) j
    have h := fKt hO
      (P.contDiff.comp_contDiffOn hu) (P.comp_memLp' (hW i)) (hw i j)
    filter_upwards [h, ae_restrict_mem hO.measurableSet] with p hp hpO
    change P (W i p) = fderiv ℝ (P ∘ u) p (EuclideanSpace.single i 1) at hp
    change P (W i p) = P (fderiv ℝ u p (EuclideanSpace.single i 1))
    rw [hp, fderiv_comp p P.differentiableAt
      ((hu.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)), P.fderiv]
    rfl
  filter_upwards [ae_all_iff.mpr jU] with p hp
  exact PiLp.ext hp
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
omit [Qd (𝓡 n) ∞ M] in
theorem amP.h6R
    (A : amP (n := n) e c0 c1)
    (he : Qk (𝓡 n) (𝓡 m) 1 e) (hA : Qe (𝓡 2) (𝓡 n) 1 A.map S) :
    ∀ i, (A.column i : aW → E) =ᵐ[volume.restrict S]
      (fun p => fderiv ℝ (e ∘ A.map) p (EuclideanSpace.single i 1)) := by
  have hu : Qt ℝ 1 (e ∘ A.map) S := by
    intro p hp
    exact (contMDiffAt_iff_contDiffAt.mp ((he _).comp p
      (hA.contMDiffAt (isOpen_interior.mem_nhds hp)))).contDiffWithinAt
  exact uoO isOpen_interior hu
    (fun i => Lp.memLp (A.column i)) A.bIp
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
theorem agw.boa
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1) :
    IntegrableOn (agl g A.map) pJ volume := by
  obtain ⟨m, e, he, hei, yA⟩ := q6.fEa (n := n) (M := M)
  have he1 : ContMDiff (𝓡 n) (𝓡 m) 1 e := he.of_le (by simp)
  obtain ⟨B, K, hB, -, hb, -, -, acN⟩ := juM g e he1 yA
  obtain ⟨W, hmap, hcol⟩ := juK A e he1
  have hdiag := h6Z g e he1 B acN
  have hae := unr A e he1 B hdiag W hmap hcol
  change Integrable _ (volume.restrict pJ)
  rw [dAh]
  exact (W.boa B hB hei.isEmbedding hb).congr hae
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "O" => bWu
theorem ovC {x0 width : ℝ}
    (hw : 0 < width) (hx : width < x0) (hP : x0 + width < c9) (hw1 : width < 1) :
    closedBall (g8 x0 0) (width / 2) ⊆ O := by
  intro p hp
  have h0 := (guz p (g8 x0 0) 0).trans
    (mem_closedBall.mp hp)
  have h1 := (guz p (g8 x0 0) 1).trans
    (mem_closedBall.mp hp)
  change |p 0 - x0| ≤ width / 2 at h0
  change |p 1 - 0| ≤ width / 2 at h1
  rw [sub_zero] at h1
  obtain ⟨h0l, h0r⟩ := abs_le.mp h0
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem ugZ
    (F : aW → ℝ) (hF : IntegrableOn F S) (bxp : ∀ p, 0 ≤ F p)
    {x0 width beta K0 q : ℝ} (hw : 0 < width) (hx : width < x0)
    (hP : x0 + width < c9) (hw1 : width < 1)
    (aam : 0 < beta) (hK0 : 0 ≤ K0) (hq : 0 < q) (hq1 : q < 1)
    (u6 : ∀ x ∈ Icc (x0 - width) (x0 + width), ∀ r ∈ Ioc (0 : ℝ) width,
      (∫ p in closedBall (g8 x 0) r ∩ S, F p) ≤ K0 * r ^ beta)
    (ate : ∀ (b : aW) (r : ℝ), 0 < r → closedBall b r ⊆ S →
      (∫ p in closedBall b (r * Real.exp (-1)), F p) ≤ q * ∫ p in closedBall b r, F p) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ b ∈ closedBall (g8 x0 0) (width / 8), ∀ r ∈ Ioc (0 : ℝ) (width / 8),
        (∫ p in closedBall b r ∩ S, F p) ≤ K * r ^ gamma := by
  let E := fun (b : aW) (r : ℝ) => ∫ p in closedBall b r ∩ S, F p
  let gamma := min beta (-Real.log q)
  have kN : 0 < gamma := lt_min aam (neg_pos.mpr (Real.log_neg hq hq1))
  have usF : gamma ≤ beta := min_le_left _ _
  have hgq : gamma ≤ -Real.log q := min_le_right _ _
  let fKA := K0 * width ^ (beta - gamma)
  have h8a : 0 ≤ fKA := by dsimp only [fKA]; positivity
  have oz1 (x : ℝ) (hxI : x ∈ Icc (x0 - width) (x0 + width))
      (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) width) :
      E (g8 x 0) r ≤ fKA * r ^ gamma :=
    uol (u6 x hxI r hr) hK0 hw hr.1 hr.2 kN usF
  have acM {b z : aW} {r s : ℝ} (hsub : closedBall b r ⊆ closedBall z s) :
      E b r ≤ E z s :=
    setIntegral_mono_set (hF.mono_set inter_subset_right) (ae_of_all _ bxp)
      (ae_of_all _ (inter_subset_inter_left _ hsub))
  have heq {b : aW} {r : ℝ} (hball : closedBall b r ⊆ S) :
      E b r = ∫ p in closedBall b r, F p := by
    dsimp only [E]
    rw [inter_eq_left.mpr hball]
  have hO := ovC hw hx hP hw1
  let Kn := fKA * (3 : ℝ) ^ gamma
  let Ku := fKA * (4 : ℝ) ^ gamma / Real.exp (-gamma)
  have hKn : 0 ≤ Kn := by dsimp only [Kn]; positivity
  have hKu : 0 ≤ Ku := by dsimp only [Ku]; positivity
  refine ⟨gamma, kN, Kn + Ku, by positivity, ?_⟩
  intro b hba r hr
  let z := g8 (b 0) 0
  have jU := (guz b (g8 x0 0) 0).trans
    (mem_closedBall.mp hba)
  change |b 0 - x0| ≤ width / 8 at jU
  have hxI : b 0 ∈ Icc (x0 - width) (x0 + width) := by
    constructor <;> linarith [(abs_le.mp jU).1, (abs_le.mp jU).2]
  have ju := (uo5 (show (g8 x0 0) 1 = 0 from rfl)
    hba).1
  have fKm (s : ℝ) (hs : s ≤ width / 8) : closedBall b s ⊆ O :=
    (closedBall_subset_closedBall' (show s + dist b (g8 x0 0) ≤ width / 2 from by
      linarith [mem_closedBall.mp hba])).trans hO
  have hpow : 0 ≤ r ^ gamma := Real.rpow_nonneg hr.1.le _
  by_cases iJ : |b 1| ≤ 2 * r
  · have hsub : closedBall b r ⊆ closedBall z (3 * r) :=
      closedBall_subset_closedBall' (by rw [k83]; linarith)
    have hn := (acM hsub).trans
      (oz1 (b 0) hxI (3 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    calc
      _ ≤ fKA * (3 * r) ^ gamma := hn
      _ = Kn * r ^ gamma := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.1.le]
        dsimp only [Kn]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hpow
  · have acH : 2 * r < |b 1| := lt_of_not_ge iJ
    by_cases j4 : 0 < b 1
    · let s := b 1 / 2
      have hs : 0 < s := half_pos j4
      have usG : s ≤ width / 8 := by
        rw [abs_of_pos j4] at ju
        dsimp only [s]
        linarith
      have hrs : r ≤ s := by
        rw [abs_of_pos j4] at acH
        dsimp only [s]
        linarith
      have hbs : closedBall b s ⊆ S :=
        uo6 (fKm s usG) (half_lt_self j4)
      have hbase : E b s ≤ fKA * (4 * s) ^ gamma := by
        apply (acM (z := z) (s := 4 * s) ?_).trans
          (oz1 (b 0) hxI (4 * s) ⟨by positivity, by linarith⟩)
        apply closedBall_subset_closedBall'
        rw [k83, abs_of_pos j4]
        dsimp only [s]
        linarith
      have hmono : MonotoneOn (E b) (Ioc (0 : ℝ) s) := by
        intro u _ v _ huv
        exact acM (closedBall_subset_closedBall huv)
      have hstep (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) s) :
          E b (t * Real.exp (-1)) ≤ q * E b t := by
        have hbt := (closedBall_subset_closedBall ht.2).trans hbs
        have cQ : closedBall b (t * Real.exp (-1)) ⊆ S :=
          (closedBall_subset_closedBall (mul_le_of_le_one_right ht.1.le
            (Real.exp_le_one_iff.mpr (by norm_num)))).trans hbt
        rw [heq cQ, heq hbt]
        exact ate b t ht.1 hbt
      have hu := uoC hs hq h8a kN hgq hmono
        (fun t _ => integral_nonneg bxp) hbase hstep ⟨hr.1, hrs⟩
      exact hu.trans (mul_le_mul_of_nonneg_right (show Ku ≤ Kn + Ku by linarith) hpow)
    · have usH : r < -b 1 := by
        rw [abs_of_nonpos (le_of_not_gt j4)] at acH
        linarith [hr.1]
      have hbelow := uo7 (fKm r hr.2) usH
      have hempty : closedBall b r ∩ S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact lt_asymm ((guA p).mp (hbelow hp.1)).2.2.2
          ((aZJ p).mp hp.2).2.2.1
      rw [hempty, setIntegral_empty]
      positivity
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "K" => pJ
local notation "a" => c9 / 2
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
def clE (j : ℕ) (f g : aW → ℝ) (p : aW) : ℝ :=
  f p + cHG j p * (g p - f p)
def cQD (f g : aW → ℝ) (p : aW) : ℝ :=
  if p 0 < c9 / 2 then f p else g p
theorem h8d {f g : aW → ℝ}
    (hf : Qh ℝ 1 f) (hg : Qh ℝ 1 g) (j : ℕ) :
    Qh ℝ 1 (clE j f g) :=
  hf.add (((lae j).of_le (by simp)).mul (hg.sub hf))
theorem oAv {f g : aW → ℝ}
    (hf : Qh ℝ 1 f) (hg : Qh ℝ 1 g) (j : ℕ) (p : aW) (i : Fin 2) :
    fderiv ℝ (clE j f g) p (ei i) =
      fderiv ℝ f p (ei i) + cHG j p *
        (fderiv ℝ g p (ei i) - fderiv ℝ f p (ei i)) +
          fderiv ℝ (cHG j) p (ei i) * (g p - f p) := by
  rw [show clE j f g =
      (fun q => f q + cHG j q * (g q - f q)) from rfl]
  have hsub : Qu ℝ (fun q => g q - f q) p :=
    (hg.differentiable (by simp) p).sub (hf.differentiable (by simp) p)
  have hmul : Qu ℝ (fun q => cHG j q * (g q - f q)) p :=
    ((lae j).differentiable (by simp) p).mul hsub
  rw [fderiv_fun_add (hf.differentiable (by simp) p)
    hmul, fderiv_fun_mul ((lae j).differentiable (by simp) p) hsub,
    fderiv_fun_sub (hg.differentiable (by simp) p) (hf.differentiable (by simp) p)]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring
theorem jvQ {f g : aW → ℝ}
    (hf : Qh ℝ 1 f) (hg : Qh ℝ 1 g) {p : aW}
    (hp : p 0 ≠ a) (i : Fin 2) :
    ∀ᶠ j : ℕ in atTop,
      clE j f g p = cQD f g p ∧
        fderiv ℝ (clE j f g) p (ei i) =
          cQD (fun q => fderiv ℝ f q (ei i))
            (fun q => fderiv ℝ g q (ei i)) p := by
  filter_upwards [oAw hp,
    utJ hp i] with j hj hd
  rw [oAv hf hg]
  simp only [clE, hj, hd, zero_mul, add_zero, cQD]
  split_ifs <;> constructor <;> ring
theorem k92 {f g : aW → ℝ} (j : ℕ) (s : ℝ) :
    clE j f g (g8 0 s) = f (g8 0 s) ∧
      clE j f g (g8 c9 s) =
        g (g8 c9 s) := by
  simp [clE, (oAx j s).1,
    (oAx j s).2]
theorem k91 {f g : aW → ℝ}
    (hf : Qi f) (hg : Qi g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j p, p ∈ K → |clE j f g p| ≤ C := by
  obtain ⟨B, hB⟩ := aR3.exists_bound_of_continuousOn
    ((hf.norm.add hg.norm).continuousOn)
  refine ⟨max (3 * B) 0, le_max_right _ _, ?_⟩
  intro j p hp
  have hsum : |f p| + |g p| ≤ B := by
    have h := hB p hp
    change ‖‖f p‖ + ‖g p‖‖ ≤ B at h
    simp only [Real.norm_eq_abs] at h
    rwa [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h
  have hχ := utK j p
  have hprod : |cHG j p * (g p - f p)| ≤ |g p| + |f p| := by
    rw [abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans (abs_sub _ _)
  exact ((abs_add_le _ _).trans (by linarith [hprod, abs_nonneg (f p), abs_nonneg (g p)])).trans
    (le_max_left _ _)
theorem utL {f g : aW → ℝ}
    (hf : Qh ℝ 1 f) (hg : Qh ℝ 1 g)
    (hmatch : ∀ s ∈ Icc (0 : ℝ) 1, f (g8 a s) = g (g8 a s)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ K, |g p - f p| ≤ L * |p 0 - a| := by
  obtain ⟨L, hL⟩ := (hg.sub hf).contDiffOn.exists_lipschitzOnWith
    (by norm_num : (1 : ℕ∞ω) ≠ 0) gtY aR3
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro p hp
  have hP : 0 < c9 := by unfold c9; positivity
  have hq : g8 a (p 1) ∈ K :=
    ⟨by change 0 ≤ c9 / 2; positivity,
      by change c9 / 2 ≤ c9; linarith, hp.2.2⟩
  have hnorm : ‖p - g8 a (p 1)‖ = |p 0 - a| := by
    have heq : p - g8 a (p 1) = EuclideanSpace.single (0 : Fin 2) (p 0 - a) := by
      ext i
      fin_cases i <;> simp [g8]
    rw [heq]
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) 0 (p 0 - a)
  have h := hL.dist_le_mul p hp (g8 a (p 1)) hq
  simpa only [Pi.sub_apply, hmatch (p 1) hp.2.2, sub_self, Real.dist_eq,
    sub_zero, dist_eq_norm, hnorm, Real.norm_eq_abs] using h
theorem utM {f g : aW → ℝ}
    (hf : Qh ℝ 1 f) (hg : Qh ℝ 1 g) (i : Fin 2)
    (hmatch : i = 1 ∨
      ∀ s ∈ Icc (0 : ℝ) 1, f (g8 a s) = g (g8 a s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j p, p ∈ K →
      |fderiv ℝ (clE j f g) p (ei i)| ≤ C := by
  obtain ⟨B, hB0, hB⟩ := k91
    ((hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ei i)))
    ((hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ei i)))
  have h8i : ∃ C : ℝ, 0 ≤ C ∧ ∀ j p, p ∈ K →
      |fderiv ℝ (cHG j) p (ei i) * (g p - f p)| ≤ C := by
    rcases hmatch with rfl | hmatch
    · refine ⟨0, le_rfl, ?_⟩
      intro j p _
      norm_num [jvV]
    · obtain ⟨C, hC, hbound⟩ := utN
      obtain ⟨L, hL, o8⟩ := utL hf hg hmatch
      refine ⟨C * L, mul_nonneg hC hL, ?_⟩
      intro j p hp
      fin_cases i
      · exact utO hC hL hbound j p (o8 p hp)
      · norm_num [jvV]
        exact mul_nonneg hC hL
  obtain ⟨C, hC, hc⟩ := h8i
  refine ⟨B + C, add_nonneg hB0 hC, ?_⟩
  intro j p hp
  rw [oAv hf hg]
  exact (abs_add_le _ _).trans (add_le_add (hB j p hp) (hc j p hp))
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "I" => Icc (0 : ℝ) c9
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem ox6
    {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict I))
    {phi : aW → ℝ} (jw : Qh ℝ 1 phi) :
    (∫ p in S, fderiv ℝ phi p e1 * q (p 0)) =
      ∫ x in I, phi (g8 x 1) * q x -
        phi (g8 x 0) * q x := by
  have hqP : MemLp (fun p : aW => q (p 0)) 2 (volume.restrict S) :=
    hq.comp_measurePreserving guw
  have hd : Qi (fun p : aW => fderiv ℝ phi p e1) :=
    (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : IntegrableOn (fun p => fderiv ℝ phi p e1 * q (p 0)) S :=
    (biZ hd).integrable_mul hqP
  rw [fej _ hi]
  apply integral_congr_ae
  filter_upwards [] with x
  have hd' : Qi (fun s : ℝ => fderiv ℝ phi (g8 x s) e1) := by
    apply hd.comp
    unfold g8
    fun_prop
  have hder (s : ℝ) : Qp (fun t => phi (g8 x t))
      (fderiv ℝ phi (g8 x s) e1) s :=
    (jw.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
      (cZT x s)
  change (∫ s in Icc (0 : ℝ) 1,
    fderiv ℝ phi (g8 x s) e1 * q x) = _
  rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hd'.intervalIntegrable 0 1)]
  ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
theorem utk
    (b q : ℝ → ℝ) (hb : Monotone b) (hq : Qh ℝ 1 q)
    {x d T : ℝ} (hx : 0 < x) (hT : x < T) (hd : 0 < d)
    (hq0 : q 0 = 0) (hqT : q T = 0)
    (hqle : ∀ t, q t ≤ 1)
    (hflat : ∀ t ∈ Icc (x - d) (x + d), q t = 1)
    (hleft : MonotoneOn q (Iic x)) (hright : AntitoneOn q (Ici x)) :
    (b (x + d) - b (x - d)) ^ 2 ≤ (∫ t in Icc (0 : ℝ) T, deriv q t * b t) ^ 2 := by
  have hdc : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have hI (a c : ℝ) : Qq (fun t => deriv q t * b t) volume a c :=
    hb.intervalIntegrable.continuousOn_mul hdc.continuousOn
  have avp (a c : ℝ) : (∫ t in a..c, deriv q t) = q c - q a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hq.differentiable (by simp) t).hasDerivAt) (hdc.intervalIntegrable a c)
  have h8j (t : ℝ) (ht : t ∈ Icc (x - d) (x + d)) : deriv q t = 0 := by
    apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun s => by rw [hflat t ht]; exact hqle s)
  have hl (t : ℝ) (ht : t < x) : 0 ≤ deriv q t := by
    rw [← derivWithin_of_mem_nhds (Iic_mem_nhds ht)]
    exact hleft.derivWithin_nonneg
  have hr (t : ℝ) (ht : x < t) : deriv q t ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hright.derivWithin_nonpos
  have jqD : q x = 1 := hflat x ⟨by linarith, by linarith⟩
  have hL : (∫ t in (0 : ℝ)..x, deriv q t * b t) ≤ b (x - d) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..x, deriv q t * b (x - d) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le (hI 0 x)
          ((hdc.intervalIntegrable 0 x).mul_const _)
        intro t ht
        by_cases htt : t ≤ x - d
        · exact mul_le_mul_of_nonneg_left (hb htt) (hl t ht.2)
        · rw [h8j t ⟨by linarith, by linarith [ht.2]⟩]
          simp
      _ = _ := by rw [intervalIntegral.integral_mul_const, avp, jqD, hq0]; ring
  have hR : (∫ t in x..T, deriv q t * b t) ≤ -b (x + d) := by
    calc
      _ ≤ ∫ t in x..T, deriv q t * b (x + d) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hT.le (hI x T)
          ((hdc.intervalIntegrable x T).mul_const _)
        intro t ht
        by_cases htt : x + d ≤ t
        · exact mul_le_mul_of_nonpos_left (hb htt) (hr t ht.1)
        · rw [h8j t ⟨by linarith [ht.1], by linarith⟩]
          simp
      _ = _ := by rw [intervalIntegral.integral_mul_const, avp, jqD, hqT]; ring
  have hsum := intervalIntegral.integral_add_adjacent_intervals (hI 0 x) (hI x T)
  have hn : 0 ≤ b (x + d) - b (x - d) := sub_nonneg.mpr (hb (by linarith))
  have aqc : b (x + d) - b (x - d) ≤ -(∫ t in (0 : ℝ)..T, deriv q t * b t) := by
    linarith
  have hsq := (sq_le_sq₀ hn (hn.trans aqc)).mpr aqc
  simpa only [neg_sq, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T),
    ← integral_Icc_eq_integral_Ioc] using hsq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.M64
local notation "S" => interior pJ
theorem oAb
    {E : Type*} [Qo E] [Qx ℝ E]
    (x : ℝ) {rho : ℝ} (jD : 0 < rho) {F : aW → E}
    (hF : IntegrableOn F (cQC x rho)) :
    IntegrableOn (fun p => F (bLK x rho p)) S := by
  let P := bLK x rho
  let J := fun p : aW => (rho * Real.exp (-p 1)) ^ 2 / 2
  let c := (rho * Real.exp (-1)) ^ 2 / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hw := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    isOpen_interior.measurableSet
    (fun p _ => ((k9H x rho).differentiable (by simp) p)
      |>.hasFDerivAt.hasFDerivWithinAt) (k9I x jD) F).mp
    (hF.mono_set (ozA x jD).image_subset)
  have hdet (p : aW) : |(fderiv ℝ P p).det| = J p := by
    rw [ozz, abs_of_nonneg (by positivity)]
  have hw' : IntegrableOn (fun p => J p • F (P p)) S := by
    change IntegrableOn (fun p => |(fderiv ℝ P p).det| • F (P p)) S at hw
    simpa only [hdet] using hw
  have hJ : Qi (fun p => (J p)⁻¹) := by
    apply Continuous.inv₀
    · dsimp only [J]; fun_prop
    · intro p; dsimp only [J]; positivity
  have hb : ∀ᵐ p ∂volume.restrict S, ‖(J p)⁻¹‖ ≤ c⁻¹ := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    have hs := (aZJ p).mp hp
    have hr : rho * Real.exp (-1) ≤ rho * Real.exp (-p 1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.2.2.2])) jD.le
    have hj : c ≤ J p := div_le_div_of_nonneg_right
      ((sq_le_sq₀ (by positivity) (by positivity)).mpr hr) (by norm_num)
    rw [Real.norm_eq_abs, abs_of_pos (by dsimp only [J]; positivity)]
    exact inv_anti₀ hc hj
  have hi := hw'.bdd_smul c⁻¹ hJ.aestronglyMeasurable hb
  have heq : (fun p => (J p)⁻¹ • (J p • F (P p))) = (fun p => F (P p)) := by
    funext p
    rw [smul_smul, inv_mul_cancel₀ (by dsimp only [J]; positivity), one_smul]
  change IntegrableOn (fun p => (J p)⁻¹ • (J p • F (P p))) S at hi
  rwa [heq] at hi
theorem oz4
    {E : Type*} [Qo E] [Qx ℝ E]
    (x : ℝ) {rho : ℝ} (jD : 0 < rho) {F : aW → E}
    (hF : MemLp F 2 (volume.restrict (cQC x rho))) :
    MemLp (fun p => F (bLK x rho p)) 2 (volume.restrict S) := by
  let : IsFiniteMeasure (volume.restrict (cQC x rho)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (isCompact_closedBall (g8 x 0) rho).measure_lt_top.ne
      (measure_mono (fun _ hp => hp.1.1)))
  have hi := oAb x jD (hF.integrable (by norm_num))
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  exact oAb x jD hF.norm.integrable_sq
theorem usX (x : ℝ) {rho : ℝ} (jD : 0 < rho)
    {q : aW → Prop} (hq : ∀ᵐ p ∂volume.restrict (cQC x rho), q p) :
    ∀ᵐ p ∂volume.restrict S, q (bLK x rho p) := by
  classical
  let F := fun p : aW => if q p then (0 : ℝ) else 1
  have hz : F =ᵐ[volume.restrict (cQC x rho)] (fun _ => (0 : ℝ)) :=
    hq.mono (fun p hp => by simp [F, hp])
  have hi : IntegrableOn F (cQC x rho) := (integrable_zero _ _ _).congr hz.symm
  have hpos (p : aW) : 0 ≤ F p := by dsimp only [F]; split_ifs <;> norm_num
  obtain ⟨hwi, hle⟩ := ozB x jD hi hpos
  have hzero : (∫ p in cQC x rho, F p) = 0 := by
    simpa only [integral_zero] using integral_congr_ae hz
  rw [hzero] at hle
  have heq := le_antisymm hle (integral_nonneg (fun p => mul_nonneg (by positivity) (hpos _)))
  have adX := (integral_eq_zero_iff_of_nonneg
    (fun p => mul_nonneg (by positivity) (hpos _)) hwi).mp heq
  filter_upwards [adX] with p hp
  by_contra hnot
  have hj : 0 < (rho * Real.exp (-p 1)) ^ 2 / 2 := by positivity
  simp only [F, if_neg hnot, mul_one, Pi.zero_apply] at hp
  exact hj.ne' hp
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff
namespace PoincareMT
def fKD (R h : ℝ) : Set aW :=
  {p | p 0 ∈ Icc 0 h ∧ p 1 ∈ Icc (-R) R}
theorem oAI (R h : ℝ) :
    volume (fKD R h) = ENNReal.ofReal h * ENNReal.ofReal (2 * R) := by
  let e : aW → (Fin 2 → ℝ) := @WithLp.ofLp 2 (Fin 2 → ℝ)
  let q : (Fin 2 → ℝ) → ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hq : MeasurePreserving q volume volume := volume_preserving_finTwoArrow ℝ
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) h ×ˢ Icc (-R) R
  have hK : NullMeasurableSet K volume := by measurability
  have hpre := (hq.comp he).measure_preimage hK
  have heq : (q ∘ e) ⁻¹' K = fKD R h := by
    ext p
    simp [q, e, K, fKD, MeasurableEquiv.finTwoArrow_apply,
      and_assoc, and_left_comm]
  rw [heq] at hpre
  rw [hpre]
  dsimp only [K]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  congr 2 <;> ring
theorem us3 (R h : ℝ) :
    volume (fKD R h) ≠ ⊤ := by
  rw [oAI]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
theorem us4 {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h) :
    volume.real (fKD R h) = 2 * R * h := by
  rw [Measure.real, oAI, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal (by positivity)]
  ring
theorem us2 {u : aW → ℝ}
    (hu : Qi u) (hc : Qv u)
    (hzero : ∀ p : aW, p 0 = 0 → u p = 0) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ p : aW, |p 0| < delta → ‖u p‖ < epsilon := by
  obtain ⟨delta, hd, lZ⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hu) epsilon he
  refine ⟨delta, hd, ?_⟩
  intro p hp
  let q := p - p 0 • (EuclideanSpace.single 0 1 : aW)
  have hq : q 0 = 0 := by simp [q]
  have hdist : dist p q = |p 0| := by
    simp [q, norm_smul, Real.norm_eq_abs]
  have hh := lZ (show dist p q < delta from hdist ▸ hp)
  simpa only [hzero q hq, dist_zero_right] using hh
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak bOV
local notation "S" => interior pJ
theorem utT
    (u : ℕ → aW → ℝ) (hw : ∀ j, aLN 2 (u j) S)
    {A C : ℝ} (hA : ∀ j, (∫ p in S, (u j p) ^ 2) ≤ A)
    (hC : ∀ j i, (∫ p in S, ((hw j).ak8 p i) ^ 2) ≤ C) :
    ∃ rho : aW → ℝ, Qh ℝ ∞ rho ∧
      (∀ p ∈ S, 0 < rho p) ∧ (∀ p, rho p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p ∉ S, rho p = 0) ∧
      ∃ hF : ∀ j, MemLp (fun p => rho p * u j p) 2 volume,
        Qm (closure (range (fun j => (hF j).toLp (fun p => rho p * u j p)))) := by
  obtain ⟨rho, hsupp, jD, hrange⟩ :=
    isOpen_interior.exists_contDiff_support_eq (n := (⊤ : ℕ∞)) (s := S)
  have h01 (p : aW) : rho p ∈ Icc (0 : ℝ) 1 := hrange (mem_range_self p)
  have hout (p : aW) (hp : p ∉ S) : rho p = 0 := by
    apply Function.notMem_support.mp
    rwa [hsupp]
  have hin (p : aW) (hp : p ∈ S) : 0 < rho p :=
    lt_of_le_of_ne (h01 p).1 (Ne.symm (by
      change p ∈ Function.support rho
      rwa [hsupp]))
  have hS : MeasurableSet S := isOpen_interior.measurableSet
  have hU (j : ℕ) : MemLp ((S).indicator (u j)) 2 volume :=
    (memLp_indicator_iff_restrict hS).mpr (hw j).memLp
  have hF (j : ℕ) : MemLp (fun p => rho p * u j p) 2 volume := by
    have heq : (fun p => rho p * u j p) = fun p => rho p * (S).indicator (u j) p := by
      funext p
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp]
      · rw [hout p hp, zero_mul, zero_mul]
    rw [heq]
    apply (hU j).of_le_mul (jD.continuous.aestronglyMeasurable.mul (hU j).aestronglyMeasurable)
      (c := 1)
    filter_upwards with p
    simp only [Pi.mul_apply]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h01 p).1]
    exact mul_le_mul_of_nonneg_right (h01 p).2 (norm_nonneg _)
  let F (j : ℕ) := (hF j).toLp (fun p => rho p * u j p)
  have hA0 : 0 ≤ A := (integral_nonneg (fun p => sq_nonneg (u 0 p))).trans (hA 0)
  have hTB : TotallyBounded (range F) := by
    apply Metric.totallyBounded_iff.mpr
    intro epsilon hepsilon
    let delta := epsilon / (2 * (Real.sqrt A + 1))
    have hdelta : 0 < delta := div_pos hepsilon (by positivity)
    let K := pJ ∩ {p : aW | delta ≤ rho p}
    have hK : Qm K := aR3.inter_right
      (isClosed_le continuous_const jD.continuous)
    have hKS : K ⊆ S := by
      intro p hp
      by_contra hn
      have hh : delta ≤ rho p := hp.2
      rw [hout p hn] at hh
      exact (not_le_of_gt hdelta) hh
    obtain ⟨radius, psi, -, -, aad, hc, utU, hone, hsupport⟩ :=
      Poincare.Analysis.Sobolev.Euclidean.gmA
        hK isOpen_interior hKS
    let theta := fun p => psi p * rho p
    have lX : Qh ℝ (⊤ : ℕ∞) theta := aad.mul jD
    obtain ⟨hV, hcompact⟩ := oxT isOpen_interior u hw
      hA hC theta lX hc.mul_right (tsupport_mul_subset_left.trans hsupport)
    let V (j : ℕ) := (hV j).toLp (fun p => theta p * u j p)
    have yJ (j : ℕ) : dist (F j) (V j) < epsilon / 2 := by
      rw [dist_eq_norm]
      apply (sq_lt_sq₀ (norm_nonneg _) (half_pos hepsilon).le).mp
      let w := fun p => rho p * u j p - theta p * u j p
      have hwL : MemLp w 2 volume := (hF j).sub (hV j)
      have hpoint (p : aW) : w p ^ 2 ≤ delta ^ 2 * ((S).indicator (u j) p) ^ 2 := by
        by_cases hp : p ∈ S
        · rw [indicator_of_mem hp]
          by_cases hpK : p ∈ K
          · have utV := hone p (Metric.self_subset_cthickening K hpK)
            simp only [w, theta, utV, one_mul, sub_self, zero_pow (by decide : 2 ≠ 0)]
            positivity
          · have hr : rho p < delta := by
              apply lt_of_not_ge
              intro hh
              exact hpK ⟨interior_subset hp, hh⟩
            have hps := utU (mem_range_self p)
            have eph : 0 ≤ rho p * (1 - psi p) :=
              mul_nonneg (h01 p).1 (sub_nonneg.mpr hps.2)
            have hcoef : rho p * (1 - psi p) ≤ delta := by nlinarith [hps.1, (h01 p).1]
            have aek := (sq_le_sq₀ eph hdelta.le).mpr hcoef
            have hmul := mul_le_mul_of_nonneg_right aek (sq_nonneg (u j p))
            dsimp only [w, theta]
            nlinarith
        · simp only [w, theta, hout p hp, mul_zero, zero_mul, sub_self,
            indicator_of_notMem hp, zero_pow (by decide : 2 ≠ 0), le_refl]
      have djC : (∫ p, ((S).indicator (u j) p) ^ 2) ≤ A := by
        have heq : (fun p => ((S).indicator (u j) p) ^ 2) =
            (S).indicator (fun p => (u j p) ^ 2) := by
          funext p
          by_cases hp : p ∈ S <;> simp [hp]
        rw [heq, integral_indicator hS]
        exact hA j
      have cQ : delta ^ 2 * A < (epsilon / 2) ^ 2 := by
        have yT := Real.sq_sqrt hA0
        have feH := Real.sqrt_nonneg A
        have hden : Real.sqrt A + 1 ≠ 0 := by positivity
        dsimp only [delta]
        field_simp
        nlinarith [sq_pos_of_pos hepsilon]
      calc
        ‖F j - V j‖ ^ 2 = ∫ p, w p ^ 2 := by
          dsimp only [F, V]
          rw [← MemLp.toLp_sub, eqI]
          rfl
        _ ≤ ∫ p, delta ^ 2 * ((S).indicator (u j) p) ^ 2 :=
          integral_mono hwL.integrable_sq ((hU j).integrable_sq.const_mul _) hpoint
        _ ≤ delta ^ 2 * A := by rw [integral_const_mul]; gcongr
        _ < _ := cQ
    obtain ⟨centers, akf, hcover⟩ := Metric.totallyBounded_iff.mp hcompact.totallyBounded
      (epsilon / 2) (half_pos hepsilon)
    refine ⟨centers, akf, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover (subset_closure (mem_range_self j)))
    obtain ⟨k8H, hv⟩ := mem_iUnion.mp hv
    apply mem_iUnion.mpr
    refine ⟨v, mem_iUnion.mpr ⟨k8H, ?_⟩⟩
    rw [Metric.mem_ball] at hv ⊢
    exact (dist_triangle (F j) (V j) v).trans_lt (by linarith [yJ j])
  exact ⟨rho, jD, hin, h01, hout, hF, hTB.closure.isCompact_of_isClosed isClosed_closure⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Proofs.lT
variable {M : Type*} [Qb M]
theorem uhP
    (H : ℝ × (M × M) → M) (center : M) (gamma : ℝ → M)
    (kN : Qi gamma) (p8 : Function.Periodic gamma c9)
    (h0 : ∀ x, H (0, center, gamma x) = center)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ContinuousAt H (t, center, gamma x)) :
    Qi (bIq H center gamma) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have hc : ContinuousAt (fun _ : aW => center) 0 := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : aW)
      (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact juP H center gamma h0 (mem_ball_zero_iff.mp hw).le
  · obtain ⟨theta, lX, aA8⟩ := g8p hz
    have htime : ContinuousAt (fun w : aW => 1 - ay0 ‖w‖) z :=
      continuousAt_const.sub (eHX.continuous.continuousAt.comp
        continuous_norm.continuousAt)
    have ht : 1 - ay0 ‖z‖ ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hlo, hhi⟩ := d3l ‖z‖
      constructor <;> linarith
    have harg : ContinuousAt (fun w : aW =>
        (1 - ay0 ‖w‖, center, gamma (theta w))) z :=
      htime.prodMk (continuousAt_const.prodMk
        (kN.continuousAt.comp lX.continuousAt))
    have hc : ContinuousAt (fun w : aW =>
        H (1 - ay0 ‖w‖, center, gamma (theta w))) z :=
      (hH _ ht (theta z)).comp
        (f := fun w : aW => (1 - ay0 ‖w‖, center, gamma (theta w))) harg
    apply hc.congr_of_eventuallyEq
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := hw
    rw [bIq, if_neg hw0,
      k7S p8 hw0 (aA8 w)]
theorem uhQ
    (H : ℝ × (M × M) → M) (center : ℕ → M) (gamma : ℕ → ℝ → M)
    (c : M) (u : ℝ → M) (hc : Tendsto center atTop (𝓝 c))
    (hu : ∀ x, Tendsto (fun j => gamma j x) atTop (𝓝 (u x)))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ContinuousAt H (t, c, u x))
    (z : aW) :
    Tendsto (fun j => bIq H (center j) (gamma j) z) atTop
      (𝓝 (bIq H c u z)) := by
  classical
  by_cases hz : z = 0
  · simpa only [bIq, if_pos hz] using hc
  · have ht : 1 - ay0 ‖z‖ ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hlo, hhi⟩ := d3l ‖z‖
      constructor <;> linarith
    have harg : Tendsto (fun j =>
        (1 - ay0 ‖z‖, center j, gamma j (cez z))) atTop
        (𝓝 (1 - ay0 ‖z‖, c, u (cez z))) :=
      tendsto_const_nhds.prodMk_nhds (hc.prodMk_nhds (hu (cez z)))
    have hlim := (hH _ ht (cez z)).tendsto.comp harg
    simpa only [bIq, if_neg hz, Function.comp_def] using hlim
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem uie
    (g : RiemannianMetric n M) (T : E → M) (w : ℝ → E) {B : ℝ} (x : ℝ)
    (hT : Qn (𝓡 m) (𝓡 n) T (w x))
    (hw : Qu ℝ w x)
    (hbound : ∀ v : E, g.cV (T (w x))
      (mfderiv (𝓡 m) (𝓡 n) T (w x) v) ≤ B * ‖v‖) :
    g.cV (T (w x)) (jV (T ∘ w) x) ≤ B * ‖deriv w x‖ := by
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 m) w x 1 = deriv w x := by
    simpa +instances only [mfderiv_eq_fderiv] using!
      (fderiv_apply_one_eq_deriv : fderiv ℝ w x 1 = deriv w x)
  unfold jV
  erw [mfderiv_comp_apply x hT hw.mdifferentiableAt (1 : ℝ), hd]
  exact hbound _
theorem uig
    (w : ℕ → ℝ → E) (u : ℝ → E)
    (p8 : ∀ j, Function.Periodic (w j) c9)
    (hlim : TendstoUniformlyOn w u atTop (Icc (0 : ℝ) c9))
    (c : E) {r : ℝ} (hr : 0 < r)
    (hu : ∀ x ∈ Icc (0 : ℝ) c9, dist (u x) c < r / 2) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ x : ℝ, w j x ∈ closedBall c r := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hlim) (r / 2) (half_pos hr))
  have hP : 0 < c9 := by unfold c9; positivity
  refine ⟨k, fun j hj x => ?_⟩
  let y := toIcoMod hP 0 x
  have hy : y ∈ Icc (0 : ℝ) c9 :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x)
  have heq : w j y = w j x := by
    simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
      ((p8 j).zsmul (-toIcoDiv hP 0 x)) x
  rw [← heq]
  apply mem_closedBall.mpr
  have hdist := hk j hj y hy
  have adp := dist_triangle (w j y) (u y) c
  rw [dist_comm (w j y) (u y)] at adp
  linarith [hu y hy]
theorem uhM
    (g : RiemannianMetric n M) (e : M → E) (he : Qk (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) (p : M)
    (O : Set M) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (U : Set M) (B : ℝ), IsOpen U ∧ p ∈ U ∧ 0 ≤ B ∧
      ∀ (gamma : ℝ → M), Function.Periodic gamma c9 → (∀ x, gamma x ∈ U) →
        ∀ (w : ℕ → ℝ → E), (∀ j, Qh ℝ 1 (w j)) →
          (∀ j, Function.Periodic (w j) c9) →
          TendstoUniformlyOn w (e ∘ gamma) atTop (Icc (0 : ℝ) c9) →
          ∃ (k : ℕ) (f : ℕ → ℝ → M),
            (∀ j, Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 (f j)) ∧
            (∀ j, Function.Periodic (f j) c9) ∧
            (∀ x, Tendsto (fun j => f j x) atTop (𝓝 (gamma x))) ∧
            (∀ j x, f j x ∈ O) ∧
            TendstoUniformlyOn (fun j => e ∘ f j) (e ∘ gamma) atTop
              (Icc (0 : ℝ) c9) ∧
            ∀ j x, g.cV (f j x) (jV (f j) x) ≤
              B * ‖deriv (w (j + k)) x‖ := by
  obtain ⟨U, r, B, T, hU, hp, hr, hB, hfix, hmap, hT, hbound⟩ :=
    uih g e he yA p O hO hpO
  refine ⟨U, B, hU, hp, hB, ?_⟩
  intro gamma cQu ckl w hw hwP hlim
  obtain ⟨k, hk⟩ := uig w (e ∘ gamma) hwP
    hlim (e p) hr (fun x _ => (hfix _ (ckl x)).2)
  let f : ℕ → ℝ → M := fun j => T ∘ w (j + k)
  have hmem (j : ℕ) (x : ℝ) : w (j + k) x ∈ closedBall (e p) r :=
    hk _ (Nat.le_add_left k j) x
  have hP : 0 < c9 := by unfold c9; positivity
  have hpoint (x : ℝ) : Tendsto (fun j => w j x) atTop (𝓝 (e (gamma x))) := by
    let y := toIcoMod hP 0 x
    have hy : y ∈ Icc (0 : ℝ) c9 :=
      Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x)
    have fJv (j : ℕ) : w j y = w j x := by
      simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
        ((hwP j).zsmul (-toIcoDiv hP 0 x)) x
    have hgxy : gamma y = gamma x := by
      simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
        (cQu.zsmul (-toIcoDiv hP 0 x)) x
    simpa only [Function.comp_apply, fJv, hgxy] using hlim.tendsto_at hy
  refine ⟨k, f, ?_, ?_, ?_, fun j x => hmap (hmem j x), ?_, ?_⟩
  · intro j x
    exact (hT _ (hmem j x)).comp x (hw (j + k)).contMDiff.contMDiffAt
  · intro j x
    change T (w (j + k) (x + c9)) = T (w (j + k) x)
    rw [hwP (j + k) x]
  · intro x
    have lU : e (gamma x) ∈ closedBall (e p) r := by
      exact mem_closedBall.mpr ((hfix _ (ckl x)).2.le.trans (by linarith))
    have ht := ((hT _ lU).continuousAt.tendsto).comp
      ((hpoint x).comp (tendsto_add_atTop_nat k))
    change Tendsto (fun j => T (w (j + k) x)) atTop (𝓝 (T (e (gamma x)))) at ht
    rw [(hfix _ (ckl x)).1] at ht
    exact ht
  · have htc : Qg (e ∘ T) (closedBall (e p) r) := fun y hy =>
      (he.continuous.continuousAt.comp (hT y hy).continuousAt).continuousWithinAt
    have huni := (isCompact_closedBall (e p) r).uniformContinuousOn_of_continuous htc
    have htail : TendstoUniformlyOn (fun j => w (j + k)) (e ∘ gamma) atTop
        (Icc (0 : ℝ) c9) := fun V hV =>
      (tendsto_add_atTop_nat k).eventually (hlim V hV)
    have lU (x : ℝ) (_ : x ∈ Icc (0 : ℝ) c9) :
        e (gamma x) ∈ closedBall (e p) r :=
      mem_closedBall.mpr ((hfix _ (ckl x)).2.le.trans (by linarith))
    have akj := huni.comp_tendstoUniformlyOn_eventually
      (Eventually.of_forall fun j x _ => hmem j x) lU htail
    have juS (x : ℝ) : T (e (gamma x)) = gamma x := (hfix _ (ckl x)).1
    simpa only [f, Function.comp_def, juS] using akj
  · intro j x
    exact uie g T (w (j + k)) x
      ((hT _ (hmem j x)).mdifferentiableAt one_ne_zero)
      ((hw (j + k)).differentiable (by simp) x) (hbound _ (hmem j x))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
open Proofs.lT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
theorem uhD
    (H : ℝ × (M × M) → M) (center : M) (gamma : ℝ → M)
    (p8 : Function.Periodic gamma c9) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hF : Qn (𝓡 2) (𝓡 n)
      (bIq H center gamma) (r • lO t))
    (hH : Qn 𝓘(ℝ, ℝ) (𝓡 n)
      (fun s => H (s, center, gamma t)) (1 - ay0 r)) :
    mfderiv (𝓡 2) (𝓡 n) (bIq H center gamma)
        (r • lO t) (lO t) =
      -deriv ay0 r • mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
        (fun s => H (s, center, gamma t)) (1 - ay0 r) 1 := by
  let delta : ℝ → aW := fun s => s • lO t
  have hd : HasDerivAt delta (lO t) r := by
    simpa +instances only [one_smul] using! (hasDerivAt_id r).smul_const (lO t)
  have hdv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) delta r 1 = lO t := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hd.deriv
  let oF : ℝ → ℝ := fun s => 1 - ay0 s
  have hc : Qp oF (-deriv ay0 r) r := by
    simpa +instances only [zero_sub] using! (hasDerivAt_const r (1 : ℝ)).sub
      (eHX.differentiable (by simp) r).hasDerivAt
  have hcv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) oF r 1 = -deriv ay0 r := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hc.deriv
  have heq : (bIq H center gamma ∘ delta) =ᶠ[𝓝 r]
      ((fun s => H (s, center, gamma t)) ∘ oF) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact h7a H center gamma p8 hs t
  have he := congrArg (fun D => D (1 : ℝ))
    (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n))
  erw [mfderiv_comp_apply r hF hd.differentiableAt.mdifferentiableAt, hdv,
    mfderiv_comp_apply r hH hc.differentiableAt.mdifferentiableAt, hcv] at he
  apply he.trans
  simpa +instances only [smul_eq_mul, mul_one] using! (map_smul
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, center, gamma t))
      (1 - ay0 r)) (-deriv ay0 r) (1 : ℝ))
theorem uhE
    (H : ℝ × (M × M) → M) (center : M) (gamma : ℝ → M)
    (p8 : Function.Periodic gamma c9) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (kN : Qn 𝓘(ℝ, ℝ) (𝓡 n) gamma t)
    (hF : Qn (𝓡 2) (𝓡 n)
      (bIq H center gamma) (r • lO t))
    (hH : Qn (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
      (1 - ay0 r, center, gamma t)) :
    mfderiv (𝓡 2) (𝓡 n) (bIq H center gamma)
        (r • lO t) (r • aoc t) =
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
        (1 - ay0 r, center, gamma t) (0, 0, jV gamma t) := by
  let delta : ℝ → aW := fun s => r • lO s
  have hd : HasDerivAt delta (r • aoc t) t :=
    (b4w t).const_smul r
  have hdv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) delta t 1 = r • aoc t := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hd.deriv
  have anc : Qn 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n)))
      (fun s => (1 - ay0 r, center, gamma s)) t :=
    mdifferentiableAt_const.prodMk (mdifferentiableAt_const.prodMk kN)
  have heq : bIq H center gamma ∘ delta =
      (fun s => H (1 - ay0 r, center, gamma s)) :=
    funext (h7a H center gamma p8 hr)
  have he := mfderiv_comp_apply t hF hd.differentiableAt.mdifferentiableAt (1 : ℝ)
  erw [heq, hdv] at he
  have hc := mfderiv_comp_apply_of_eq t hH anc rfl (1 : ℝ)
  erw [mfderiv_prodMk mdifferentiableAt_const (mdifferentiableAt_const.prodMk kN),
    mfderiv_prodMk mdifferentiableAt_const kN] at hc
  simp only [mfderiv_const] at hc
  exact he.symm.trans hc
variable [Qd (𝓡 n) ∞ M]
theorem uhF (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) (t : ℝ) :
    agl g f z =
      ((g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z (lO t))) ^ 2 +
        (g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z (aoc t))) ^ 2) / 2 := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := mfderiv (𝓡 2) (𝓡 n) f z
  let B : LinearMap.BilinForm ℝ aW :=
    (g.inner (f z)).toBilinForm.compl₁₂ D.toLinearMap D.toLinearMap
  let w : Fin 2 → aW := ![lO t, aoc t]
  have hw (i j : Fin 2) : inner ℝ (w i) (w j) =
      (1 : ℝ) * (if i = j then 1 else 0) := by
    fin_cases i <;> fin_cases j <;>
      simp only [PiLp.inner_apply, Fin.sum_univ_two] <;>
      norm_num [w, lO, aoc] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hh := q6.e9Y B (EuclideanSpace.basisFun (Fin 2) ℝ)
    w (by simp) zero_lt_one hw
  simp only [B, w, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.compl₁₂_apply, Fin.sum_univ_two, ContinuousLinearMap.coe_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hh
  have hinner (v : aW) : g.inner (f z) (D v) (D v) =
      (g.cV (f z) (D v)) ^ 2 := by
    change inner ℝ (D v) (D v) = ‖D v‖ ^ 2
    exact real_inner_self_eq_norm_sq _
  erw [hinner (lO t), hinner (aoc t)] at hh
  unfold agl
  rw [Matrix.trace_fin_two]
  change (1 / 2 : ℝ) * (g.inner (f z) (D _) (D _) + g.inner (f z) (D _) (D _)) = _
  erw [← hh]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "O" => bWu
local notation "R" => aPu
local notation "T" => a4b
local notation "v" => eMS
theorem uhy (p : aW) : T (v + p) = R p := by
  ext i
  fin_cases i <;> simp [fKh, eMS,
    cOz, g8]
private theorem uhz
    {E : Type*} [Qo E] [Qx ℝ E]
    (V : aW → E) {epsilon : ℝ} (he : ‖epsilon‖ = 1)
    {p : aW} (hp : p ∈ O) (n8 : p 1 ≠ 0) :
    ‖cQt (fun z => epsilon • V (T z)) V p‖ ^ 2 =
      ‖(S).indicator V p‖ ^ 2 + ‖(S).indicator V (R p)‖ ^ 2 := by
  classical
  by_cases hneg : p 1 < 0
  · have aSL : p ∉ S := fun h => lt_asymm hneg
      ((aZJ p).mp h).2.2.1
    have hRp : R p ∈ S := by
      apply (aZJ _).mpr
      simpa only [cOz, ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        using And.intro hp.1 (And.intro hp.2.1
          (And.intro (neg_pos.mpr hneg) (by linarith [hp.2.2.1] : -p 1 < 1)))
    simp only [cQt, if_pos hneg, uhy,
      indicator_of_notMem aSL, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add,
      indicator_of_mem hRp, norm_smul, he, one_mul]
  · have hpos : 0 < p 1 := lt_of_le_of_ne (le_of_not_gt hneg) n8.symm
    have hpS : p ∈ S := (aZJ p).mpr
      ⟨hp.1, hp.2.1, hpos, hp.2.2.2⟩
    have uhA : R p ∉ S := by
      intro hh
      have h := ((aZJ _).mp hh).2.2.1
      simp only [cOz, if_neg (by decide : (1 : Fin 2) ≠ 0)] at h
      linarith
    simp only [cQt, if_neg hneg, indicator_of_mem hpS,
      indicator_of_notMem uhA, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero]
theorem uhB
    {E : Type*} [Qo E] [Qx ℝ E]
    {V : aW → E} (hV : MemLp V 2 (volume.restrict S))
    {epsilon : ℝ} (he : ‖epsilon‖ = 1) {b : aW} {r : ℝ}
    (hball : closedBall b r ⊆ O) :
    (∫ p in closedBall b r,
      ‖cQt (fun z => epsilon • V (T z)) V p‖ ^ 2) =
      (∫ p in closedBall b r ∩ S, ‖V p‖ ^ 2) +
        ∫ p in closedBall (R b) r ∩ S, ‖V p‖ ^ 2 := by
  classical
  let U := (S).indicator V
  have hU := (memLp_indicator_iff_restrict isOpen_interior.measurableSet).mpr hV
  have hi : Integrable (fun p => ‖U p‖ ^ 2) volume := hU.norm.integrable_sq
  have hir : Integrable (fun p => ‖U (R p)‖ ^ 2) volume :=
    aPu.measurePreserving.integrable_comp_of_integrable hi
  have n8 : ∀ᵐ p : aW ∂volume, p 1 ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using gtZ 0
  have hpoint : (fun p => ‖cQt (fun z => epsilon • V (T z)) V p‖ ^ 2)
      =ᵐ[volume.restrict (closedBall b r)] (fun p => ‖U p‖ ^ 2 + ‖U (R p)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae n8, ae_restrict_mem measurableSet_closedBall] with p hn hp
    exact uhz V he (hball hp) hn
  have hpre : R ⁻¹' closedBall (R b) r = closedBall b r := by
    ext p
    change dist (R p) (R b) ≤ r ↔ dist p b ≤ r
    rw [LinearIsometryEquiv.dist_map]
  have jke (z : aW) : (∫ p in closedBall z r, ‖U p‖ ^ 2) =
      ∫ p in closedBall z r ∩ S, ‖V p‖ ^ 2 := by
    have heq : (fun p => ‖U p‖ ^ 2) = (S).indicator (fun p => ‖V p‖ ^ 2) := by
      funext p
      by_cases hp : p ∈ S <;> simp [U, hp]
    rw [heq, setIntegral_indicator isOpen_interior.measurableSet]
  rw [integral_congr_ae hpoint, integral_add hi.integrableOn hir.integrableOn, jke]
  congr 1
  calc
    _ = ∫ p in closedBall (R b) r, ‖U p‖ ^ 2 := by
      rw [← hpre]
      exact aPu.measurePreserving.setIntegral_preimage_emb
        aPu.toHomeomorph.measurableEmbedding
        (fun p => ‖U p‖ ^ 2) (closedBall (R b) r)
    _ = _ := jke _
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open scoped Manifold ContDiff
namespace PoincareMT
theorem umP {n m : ℕ} {M : Type*}
    [Qb M] [Qc (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (e : M → Qa ℝ (Fin m))
    (he : Qk (𝓡 n) (𝓡 m) 1 e)
    (B : M → Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qf (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    {f : aW → M} {p : aW} (hf : Qn (𝓡 2) (𝓡 n) f p)
    {bound : ℝ} (hb : ‖B (f p)‖ ≤ bound) :
    agl g f p ≤ (bound / 2) *
      ∑ i : Fin 2, ‖fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1)‖ ^ 2 := by
  have hterm (i : Fin 2) : xZ g f p i i ≤
      bound * ‖fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1)‖ ^ 2 := by
    rw [← eMN g e he B hdiag hf i]
    let v := fderiv ℝ (e ∘ f) p (EuclideanSpace.single i 1)
    calc
      B (f p) v v ≤ |B (f p) v v| := le_abs_self _
      _ ≤ ‖B (f p)‖ * ‖v‖ * ‖v‖ := (B (f p)).le_opNorm₂ v v
      _ = ‖B (f p)‖ * ‖v‖ ^ 2 := by ring
      _ ≤ bound * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)
  simp only [agl, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  linarith [hterm 0, hterm 1]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.amP
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "O" => bWu
local notation "T" => a4b
local notation "v" => eMS
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
def fez (A : amP (n := n) e c0 c1) : aW → E :=
  cQt ((e ∘ A.map) ∘ T) (e ∘ A.map)
def dmC (A : amP (n := n) e c0 c1) (i : Fin 2) :
    aW → E := cQt
  (fun p => (if i = 0 then (1 : ℝ) else -1) • A.column i (T p)) (A.column i)
theorem eM2 (A : amP (n := n) e c0 c1) :
    MemLp A.fez 2 (volume.restrict O) ∧
      ∀ i, MemLp (A.dmC i) 2 (volume.restrict O) := by
  refine ⟨h7C
    (A.a5r.comp_measurePreserving dPZ)
    A.a5r, ?_⟩
  intro i
  exact h7C
    (by simpa +instances only [Pi.smul_apply, Function.comp_apply] using!
      ((Lp.memLp (A.column i)).comp_measurePreserving
        dPZ).const_smul
          (if i = 0 then (1 : ℝ) else -1)) (Lp.memLp (A.column i))
private theorem oxJ
    (A : amP (n := n) e c0 c1)
    {phi : aW → ℝ} (hp : Qh ℝ 1 phi)
    (ht : ∀ x, phi (g8 x 1) = 0)
    (hl : ∀ s, phi (g8 0 s) = 0)
    (hr : ∀ s, phi (g8 c9 s) = 0) (i : Fin 2) :
    (∫ p in S, phi p • A.column i p) +
      (∫ p in S, fderiv ℝ phi p (ei i) • e (A.map p)) =
      if i = 1 then -(∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 0) • e (c0 x)) else 0 := by
  fin_cases i
  · exact A.aAh phi hp (fun s _ => by rw [hl, hr])
  · simpa [ht, integral_neg] using A.boundary phi hp
theorem umI (A : amP (n := n) e c0 c1)
    {phi : aW → ℝ} (hp : Qh ℝ 1 phi)
    (hc : Qv phi) (hs : tsupport phi ⊆ O) (i : Fin 2) :
    (∫ p in O, phi p • A.dmC i p) +
      (∫ p in O, fderiv ℝ phi p (ei i) • A.fez p) = 0 := by
  let azE := fun p => fderiv ℝ phi p (ei i)
  let psi := fun p => phi (p - v)
  have aad : Qh ℝ 1 psi := hp.comp (contDiff_id.sub contDiff_const)
  have hder (p : aW) : fderiv ℝ psi p (ei i) = azE (p - v) :=
    oxK hp v p (ei i)
  obtain ⟨htop, acR, hleft, hright⟩ := oxL hs
  have hpM : MemLp phi 2 (volume.restrict O) :=
    (hp.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hdM : MemLp azE 2 (volume.restrict O) :=
    (((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).mono_measure Measure.restrict_le_self
  have hF := A.a5r.comp_measurePreserving
    dPZ
  have hW : MemLp (fun p => (if i = 0 then (1 : ℝ) else -1) • A.column i (T p))
      2 (volume.restrict S) := by
    simpa +instances only [Pi.smul_apply, Function.comp_apply] using!
      ((Lp.memLp (A.column i)).comp_measurePreserving
        dPZ).const_smul
          (if i = 0 then (1 : ℝ) else -1)
  have hbelow : (∫ p in S, psi p • ((if i = 0 then (1 : ℝ) else -1) • A.column i (T p))) +
      (∫ p in S, azE (p - v) • e (A.map (T p))) =
      if i = 1 then ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 0) • e (c0 x) else 0 := by
    have aCw := fey (e ∘ A.map) (A.column i) aad i
    have jh : Qh ℝ 1 (psi ∘ T) :=
      aad.comp (eM1.of_le (by simp))
    have he := A.oxJ jh
      (fun x => by simp only [Function.comp_apply, psi, cZX,
        feA, sub_self, zero_sub, acR])
      (fun s => by simp only [Function.comp_apply, psi, cZX,
        feA, hleft])
      (fun s => by simp only [Function.comp_apply, psi, cZX,
        feA, hright]) i
    simp only [hder] at aCw
    dsimp only [Function.comp_apply] at aCw he
    rw [he] at aCw
    fin_cases i <;> simpa [Function.comp_apply, psi, cZX,
      feA] using aCw
  have hcol := jvh hW (Lp.memLp (A.column i)) hpM
  have hval := jvh hF A.a5r hdM
  rw [dmC, fez, hcol, hval]
  have habove := A.oxJ hp htop hleft hright i
  dsimp only [Function.comp_apply] at *
  change (∫ p in S, phi p • A.column i p) +
    (∫ p in S, psi p • ((if i = 0 then (1 : ℝ) else -1) • A.column i (T p))) +
    ((∫ p in S, azE p • e (A.map p)) + ∫ p in S, azE (p - v) • e (A.map (T p))) = 0
  calc
    _ = ((∫ p in S, phi p • A.column i p) + ∫ p in S, azE p • e (A.map p)) +
        ((∫ p in S, psi p • ((if i = 0 then (1 : ℝ) else -1) • A.column i (T p))) +
          ∫ p in S, azE (p - v) • e (A.map (T p))) := by abel
    _ = 0 := by rw [habove, hbelow]; split_ifs <;> abel
theorem oxM (A : amP (n := n) e c0 c1)
    (i : Fin 2) (b : Fin m) :
    aaK i (fun p => A.dmC i p b)
      (fun p => A.fez p b) O := by
  intro phi hp hc hs
  have hpM : MemLp phi 2 (volume.restrict O) :=
    (hp.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hdM : MemLp (fun p => fderiv ℝ phi p (ei i)) 2 (volume.restrict O) :=
    (((hp.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).mono_measure Measure.restrict_le_self
  let L := EuclideanSpace.proj (𝕜 := ℝ) b
  have r8 (f : aW → E) (hf : MemLp f 2 (volume.restrict O))
      (psi : aW → ℝ) (aad : MemLp psi 2 (volume.restrict O)) :
      L (∫ p in O, psi p • f p) = ∫ p in O, psi p * f p b := by
    simpa only [map_smul, smul_eq_mul, L, EuclideanSpace.coe_proj] using
      (L.integral_comp_comm (bLJ hf aad)).symm
  have h := congrArg L (A.umI (hp.of_le (by simp)) hc hs i)
  simp only [map_add, map_zero] at h
  rw [r8 _ (A.eM2.2 i) _ hpM,
    r8 _ A.eM2.1 _ hdM] at h
  simp only [mul_comm] at h ⊢
  linarith
end PoincareMT.amP
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem juJ
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (gamma : ℝ → P.charts.Point)
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (a0y : aKM P gamma time) (q : Q.circle.Point) (p : ℝ) :
    let C := fun s => anB Q q (gamma (s + p))
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 2 C ∧
      ∀ s, jV (n := (n + 1) + 1) C s ≠ 0 := by
  let c := anB Q q ∘ gamma
  have adi : ContMDiff (𝓡 (n + 1)) (𝓡 ((n + 1) + 1)) 2
      (anB Q q) :=
    (csI Q q).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 2 c :=
    adi.comp kN
  have hne (x : ℝ) : jV (n := (n + 1) + 1) c x ≠ 0 := by
    intro hz
    have h := juE Q q
      (kN.mdifferentiable (by norm_num) x)
    change Q.charts.split _ (jV c x) = _ at h
    rw [hz, map_zero] at h
    exact u9.c8W P a0y x (congrArg Prod.fst h).symm
  refine ⟨hc.comp (contMDiff_iff_contDiff.mpr
    (contDiff_id.add contDiff_const)), ?_⟩
  intro s
  change jV (fun y => c (y + p)) s ≠ 0
  rw [u9.b47 (phi := fun y : ℝ => y + p) (x := s)
    (hc.mdifferentiable (by norm_num) (s + p))
    ((hasDerivAt_id s).add_const p), one_smul]
  exact hne (s + p)
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def a1C (H : Plane → ℝ) (V : Cover → ℝ) (P : ℝ)
    (z : Cover) : Cover := (H (afM z), V z / P)
theorem k8e {H : Plane → ℝ} (hHc : Qi H)
    {V : Cover → ℝ} (hVc : Qg V ajY) (P : ℝ) :
    Qg (a1C H V P) ajY :=
  (hHc.comp bfx.continuous).continuousOn.prodMk
    (hVc.div_const P)
theorem uml {V : Cover → ℝ}
    (hVc : Qg V ajY) {P : ℝ}
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P)
    {a b : ℝ} (ha : 1 < a) (hb : b < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Cover, z.1 ∈ Icc a b → |V z - P * z.2| ≤ C := by
  let K : Set Cover := Icc (a, 0) (b, 1)
  have hKsub : K ⊆ ajY :=
    fun z hz => ⟨ha.trans_le hz.1.1, hz.2.1.trans_lt hb⟩
  have hfc : Qg (fun z : Cover => V z - P * z.2) K :=
    (hVc.mono hKsub).sub (continuous_const.mul continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := (show IsCompact K from isCompact_Icc).exists_bound_of_continuousOn hfc
  refine ⟨max 0 C, le_max_left _ _, fun z hz => ?_⟩
  have hp : Function.Periodic (fun t : ℝ => V (z.1, t) - P * t) 1 := by
    intro t
    have hd := av3 (z.1, t) ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
    simp only [Prod.mk_add_mk, add_zero] at hd
    dsimp only
    rw [hd]
    ring
  have heq : V (z.1, Int.fract z.2) - P * Int.fract z.2 = V z - P * z.2 := by
    simpa only [Int.fract, mul_one, Prod.eta] using hp.sub_int_mul_eq (Int.floor z.2)
  have hmem : (z.1, Int.fract z.2) ∈ K :=
    ⟨⟨hz.1, Int.fract_nonneg _⟩, ⟨hz.2, (Int.fract_lt_one _).le⟩⟩
  have hbound := hC _ hmem
  rw [Real.norm_eq_abs, heq] at hbound
  exact hbound.trans (le_max_right _ _)
theorem ujN {H : Plane → ℝ}
    (hHc : Qi H)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {V : Cover → ℝ} (hVc : Qg V ajY) {P : ℝ} (hP : 0 < P)
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P)
    {K : Set Cover} (hK : Qm K) (hKsub : K ⊆ {y : Cover | y.1 ∈ Ioo (0 : ℝ) 1}) :
    Qm (ajY ∩ a1C H V P ⁻¹' K) := by
  obtain ⟨a, b, ha, -, hb, hab⟩ := ulu
    hHc hinner o9 (hK.image continuous_fst) (by
      rintro u ⟨y, hy, rfl⟩
      exact hKsub hy)
  obtain ⟨C, hC, aDz⟩ := uml hVc av3 ha hb
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  let T : ℝ := max 0 B + C / P
  let S : Set Cover := Icc (a, -T) (b, T)
  have hSsub : S ⊆ ajY :=
    fun z hz => ⟨ha.trans_le hz.1.1, hz.2.1.trans_lt hb⟩
  have hbound : ajY ∩ a1C H V P ⁻¹' K ⊆ S := by
    intro z hz
    have hr : z.1 ∈ Icc a b := by
      have hn := hab (afM z) (bWw hz.1) ⟨_, hz.2, rfl⟩
      simpa only [afM, csN,
        abs_of_pos (zero_lt_one.trans hz.1.1)] using hn
    have hV : |V z / P| ≤ max 0 B := by
      have h := hB _ hz.2
      exact (show |V z / P| ≤ B from h).trans (le_max_right _ _)
    have ht : |z.2| ≤ T := by
      calc
        |z.2| = |V z / P - (V z - P * z.2) / P| := by
          congr 1
          field_simp
          ring
        _ ≤ |V z / P| + |(V z - P * z.2) / P| := abs_sub _ _
        _ ≤ max 0 B + C / P := by
          apply add_le_add hV
          rw [abs_div, abs_of_pos hP]
          exact div_le_div_of_nonneg_right (aDz z hr) hP.le
    exact ⟨⟨hr.1, (abs_le.mp ht).1⟩, ⟨hr.2, (abs_le.mp ht).2⟩⟩
  have heq : ajY ∩ a1C H V P ⁻¹' K =
      S ∩ a1C H V P ⁻¹' K := by
    ext z
    exact ⟨fun hz => ⟨hbound hz, hz.2⟩, fun hz => ⟨hSsub hz.1, hz.2⟩⟩
  rw [heq]
  have hFc : Qg (a1C H V P) S :=
    (k8e hHc hVc P).mono hSsub
  have hclosed := hFc.preimage_isClosed_of_isClosed
    (show IsClosed S from isClosed_Icc) hK.isClosed
  exact (show IsCompact S from isCompact_Icc).of_isClosed_subset hclosed inter_subset_left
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
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ui7 {H : Plane → ℝ}
    (hHc : Qi H)
    (hHs : Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP)
    (hJ : IntegrableOn (b5y D H)
      (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1))
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, b5y D H z) =
      bmD D H (3 / 2) := by
  let epsilon : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) / 4
  have hepsilon (n : ℕ) : 0 < epsilon n := by dsimp only [epsilon]; positivity
  have bIr (n : ℕ) : epsilon n ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
    apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have k73 : Tendsto epsilon atTop (𝓝 0) := by
    simpa only [epsilon, zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4
  have dmx (n : ℕ) : ∃ a ∈ Ioo (1 : ℝ) 2,
      a - 1 < epsilon n ∧ |bSC D H a| < epsilon n ∧
      ∃ b ∈ Ioo (1 : ℝ) 2, 2 - b < epsilon n ∧
        |bmD D H b - bSC D H b| < epsilon n := by
    obtain ⟨⟨a, ha, juX, k74⟩, ⟨b, hb, juY, k75⟩⟩ :=
      k76 D hHc hHs ab7 hE hinner o9
        (hepsilon n) (hepsilon n)
    exact ⟨a, ha, juX, k74, b, hb, juY, k75⟩
  choose a ha juX k74 b hb juY k75 using dmx
  have bEX : Tendsto a atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) k73
    simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (ha n).1)] using (juX n).le
  have c90 : Tendsto b atTop (𝓝 2) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) k73
    have h := (juY n).le
    simpa only [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (hb n).2), neg_sub] using h
  have hab (n : ℕ) : a n ≤ b n := by
    have haN := juX n
    have hbN := juY n
    have hbound := bIr n
    linarith
  let J := b5y D H
  let I : ℕ → ℝ := fun n => ∫ z in Icc (a n) (b n) ×ˢ Ioo (0 : ℝ) 1, J z
  have alh (n : ℕ) : I n =
      bSC D H (b n) - bSC D H (a n) := by
    have hAE : (Icc (a n) (b n) ×ˢ Ioo (0 : ℝ) 1 : Set Cover) =ᵐ[volume]
        Icc (a n, (0 : ℝ)) (b n, 1) := by
      rw [Icc_prod_eq, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq EventuallyEq.rfl Ioo_ae_eq_Icc
    change (∫ z in Icc (a n) (b n) ×ˢ Ioo (0 : ℝ) 1, b5y D H z) = _
    rw [setIntegral_congr_set hAE]
    exact k77 D hHs ab7 (ha n) (hb n) (hab n)
  have kL := ui8 hJ (fun n => (ha n).1)
    (fun n => (hb n).2) bEX c90
  have p8 : Tendsto I atTop (𝓝 (bmD D H (3 / 2))) := by
    apply Metric.tendsto_atTop.mpr
    intro delta hdelta
    have hev : ∀ᶠ n in atTop, epsilon n < delta / 2 :=
      (tendsto_order.mp k73).2 _ (half_pos hdelta)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, alh, abs_lt]
    have haF := abs_lt.mp (k74 n)
    have hbF := k75 n
    rw [k78 D hHs ab7 (hb n) (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 2)]
      at hbF
    have hbF' := abs_lt.mp hbF
    constructor <;> linarith [hN n hn]
  exact tendsto_nhds_unique kL p8
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal Convolution
namespace PoincareMT.agK
open Poincare.Analysis.Sobolev ContinuousLinearMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {m n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem ula
    (g : RiemannianMetric n M) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qe (𝓡 m) (𝓡 n) 1 f U)
    {u : Plane → E} {L : ℝ≥0} (hu : LipschitzWith L u)
    {K : Set Plane} (hK : Qm K) (huK : MapsTo u K U)
    {rho : Plane → ℝ} (jD : Qh ℝ ∞ rho)
    (hcompact : Qv rho) (hrange : ∀ x, rho x ∈ Icc 0 1) :
    ∃ v : ℕ → Plane → E, ∃ B : ℝ≥0,
      (∀ j, LipschitzWith B (v j)) ∧
      (∀ j, MapsTo (v j) K U) ∧
      (∀ j x, x ∉ tsupport rho → v j =ᶠ[𝓝 x] u) ∧
      (∀ j x, Qw ℝ 1 u x → Qw ℝ 1 (v j) x) ∧
      (∀ j x, rho =ᶠ[𝓝 x] 1 → Qw ℝ ∞ (v j) x) ∧
      TendstoUniformly v u atTop ∧
      (∀ᵐ x ∂volume, ∀ i : Fin 2, Tendsto
        (fun j => fderiv ℝ (v j) x (EuclideanSpace.single i 1)) atTop
        (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1)))) ∧
      Tendsto (fun j => ∫ x in K, abV g (f ∘ v j) x) atTop
        (𝓝 (∫ x in K, abV g (f ∘ u) x)) := by
  have himage : Qm (u '' K) := hK.image hu.continuous
  obtain ⟨delta, hdelta, aby⟩ := himage.exists_cthickening_subset_open hU
    (by rintro _ ⟨x, hx, rfl⟩; exact huK hx)
  let a : ℝ := min 1 (delta / ((L : ℝ) + 1))
  have ha : 0 < a := lt_min (by norm_num) (div_pos hdelta (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have umt : (L : ℝ) * a ≤ delta := by
    calc
      _ ≤ (L : ℝ) * (delta / ((L : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) L.coe_nonneg
      _ ≤ delta := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
        nlinarith
  let r := fun j : ℕ => a * (1 / 2 : ℝ) ^ (j + 1)
  have hr (j : ℕ) : 0 < r j := mul_pos ha (pow_pos (by norm_num) _)
  have hra (j : ℕ) : r j ≤ a := mul_le_of_le_one_right ha.le
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hr1 (j : ℕ) : r j ≤ 1 := (hra j).trans ha1
  have hrd (j : ℕ) : (L : ℝ) * r j ≤ delta :=
    (mul_le_mul_of_nonneg_left (hra j) L.coe_nonneg).trans umt
  have hz : Tendsto r atTop (𝓝 0) := by
    simpa only [r, pow_succ, mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2)).const_mul a
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact jD (by simp)
  let v := fun j => M40.aVn rho u (azq (hr j) ⋆[lsmul ℝ ℝ, volume] u)
  let B : ℝ≥0 := L + A * L
  let Q := Metric.cthickening delta (u '' K)
  have hQ : Qm Q := himage.cthickening
  have huQ : MapsTo u K Q := fun x hx =>
    Metric.self_subset_cthickening _ (mem_image_of_mem u hx)
  have hvQ (j : ℕ) : MapsTo (v j) K Q := by
    intro x hx
    exact Metric.mem_cthickening_of_dist_le (v j x) (u x) delta (u '' K)
      (mem_image_of_mem u hx)
      ((M40.faA (hrange x) (juU hu (hr j) x)).trans
        (hrd j))
  have hv (j : ℕ) : LipschitzWith B (v j) :=
    uiD hu hA hrange (hr j) (hr1 j)
  have hval : TendstoUniformly v u atTop := uiF hu hrange hr hz
  have hcol : ∀ᵐ x ∂volume, ∀ i : Fin 2, Tendsto
      (fun j => fderiv ℝ (v j) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1))) :=
    uiG hu jD hr hz
  refine ⟨v, B, hv, (fun j _ hx => aby (hvQ j hx)),
    (fun j _ hx => uiL u rho (hr j) hx),
    (fun j _ hx => uiJ hu jD (hr j) hx),
    (fun j _ hx => uiK hu (hr j) hx), hval, hcol, ?_⟩
  exact uj9 g hU hf hQ aby hK
    (hu.weaken (le_add_of_nonneg_right (by positivity))) hv huQ hvQ
    (fun x _ => hval.tendsto_at x) hcol
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem ouH
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qi Q)
    {C : ℝ} (hb : ∀ q, ‖Q q‖ ≤ C)
    {K : Set aW} (f : aW → M)
    (hf : AEStronglyMeasurable f (volume.restrict K))
    (V : Fin 2 → aW → E) (hV : ∀ i, MemLp (V i) 2 (volume.restrict K)) :
    IntegrableOn (fun p => (Q (f p) (V 0 p) (V 0 p) + Q (f p) (V 1 p) (V 1 p)) / 2)
      K volume := by
  have hi (i : Fin 2) : IntegrableOn (fun p => Q (f p) (V i p) (V i p)) K volume := by
    have hc : Qi (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    have hm := hc.comp_aestronglyMeasurable
      ((hQ.comp_aestronglyMeasurable hf).prodMk (hV i).aestronglyMeasurable)
    have hv := (memLp_two_iff_integrable_sq_norm (hV i).aestronglyMeasurable).mp (hV i)
    apply (hv.const_mul C).mono' hm
    filter_upwards [] with p
    change ‖Q (f p) (V i p) (V i p)‖ ≤ C * ‖V i p‖ ^ 2
    have hnorm := (Q (f p)).le_opNorm₂ (V i p) (V i p)
    have hmul := mul_le_mul_of_nonneg_right (hb (f p)) (sq_nonneg ‖V i p‖)
    nlinarith
  exact ((hi 0).add (hi 1)).div_const 2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local instance ae04 :
    Qo (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance ae05 :
    Qx ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem unG
    (g : RiemannianMetric n M) (b : M)
    {U V : aW → E} {a : aW} {R : ℝ}
    (hU : Qg U (ball a R)) (hV : MemLp V 2 (volume.restrict (ball a R)))
    {K : Set E} (hK : Qm K) (hKt : K ⊆ (extChartAt (𝓡 n) b).target)
    (hrange : MapsTo U (ball a R) K) :
    IntegrableOn (fun p => g.c7 (extChartAt (𝓡 n) b).symm (U p) (V p) (V p))
      (ball a R) := by
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  have hG : Qg G K := (g.apf b).continuousOn.mono hKt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG
  have hGm := (hG.comp hU hrange).aestronglyMeasurable (μ := volume) measurableSet_ball
  have hm : AEStronglyMeasurable (fun p => G (U p) (V p) (V p)) (volume.restrict (ball a R)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hGm.prodMk hV.aestronglyMeasurable)).prodMk hV.aestronglyMeasurable)
  have hs : IntegrableOn (fun p => ‖V p‖ ^ 2) (ball a R) := by
    simpa only [pow_two, IntegrableOn] using memLp_one_iff_integrable.mp (hV.norm.mul' hV.norm)
  apply (hs.const_mul C).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
  calc
    _ ≤ ‖G (U p)‖ * ‖V p‖ * ‖V p‖ := (G (U p)).le_opNorm₂ _ _
    _ ≤ C * ‖V p‖ * ‖V p‖ := by gcongr; exact hC _ (hrange hp)
    _ = _ := by ring
set_option maxHeartbeats 1000000 in
theorem unH
    (g : RiemannianMetric n M) (b : M) (modulus : ℝ)
    (u phi : aW → E) (hu : Continuous u) (jw : ContDiff ℝ ∞ phi)
    (V : Fin 2 → aW → E) (a : aW) (R : ℝ)
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball a R)))
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 n) b).target)
    {delta : ℝ} (hdelta : 0 < delta)
    (hrange : ∀ t : ℝ, |t| < delta → ∀ p ∈ closedBall a R, u p + t • phi p ∈ K) :
    let G := g.c7 (extChartAt (𝓡 n) b).symm
    let D := fun (i : Fin 2) (p : aW) => fderiv ℝ phi p (EuclideanSpace.single i 1)
    let J := fun (t : ℝ) (p : aW) =>
      (modulus * G (u p + t • phi p) (V 0 p + t • D 0 p) (V 0 p + t • D 0 p) +
        modulus⁻¹ * G (u p + t • phi p) (V 1 p + t • D 1 p) (V 1 p + t • D 1 p)) / 2
    let rate := fun p =>
      (modulus * (fderiv ℝ G (u p) (phi p) (V 0 p) (V 0 p) +
          2 * G (u p) (V 0 p) (D 0 p)) +
        modulus⁻¹ * (fderiv ℝ G (u p) (phi p) (V 1 p) (V 1 p) +
          2 * G (u p) (V 1 p) (D 1 p))) / 2
    IntegrableOn rate (ball a R) ∧
      HasDerivAt (fun t : ℝ => ∫ p in ball a R, J t p) (∫ p in ball a R, rate p) 0 := by
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let D := fun (i : Fin 2) (p : aW) => fderiv ℝ phi p (EuclideanSpace.single i 1)
  let J := fun (i : Fin 2) (t : ℝ) (p : aW) =>
    G (u p + t • phi p) (V i p + t • D i p) (V i p + t • D i p)
  let dJ := fun (i : Fin 2) (p : aW) =>
    fderiv ℝ G (u p) (phi p) (V i p) (V i p) + 2 * G (u p) (V i p) (D i p)
  have hD (i : Fin 2) : Continuous (D i) :=
    (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcol (i : Fin 2) : IntegrableOn (dJ i) (ball a R) ∧
      HasDerivAt (fun t : ℝ => ∫ p in ball a R, J i t p) (∫ p in ball a R, dJ i p) 0 := by
    have h := um5 g b u phi (V i) (D i)
      hu jw.continuous (hD i) a R (hV i) hK hKt hdelta hrange
    have heq : (fun p => fderiv ℝ G (u p) (phi p) (V i p) (V i p) +
        G (u p) (D i p) (V i p) + G (u p) (V i p) (D i p)) = dJ i := by
      funext p
      have hsymm : G (u p) (D i p) (V i p) = G (u p) (V i p) (D i p) := g.symm _ _ _
      dsimp only [dJ]
      rw [hsymm]
      ring
    change IntegrableOn _ (ball a R) ∧ HasDerivAt _ _ (0 : ℝ) at h
    rw [heq] at h
    exact h
  have hJI (i : Fin 2) (t : ℝ) (ht : |t| < delta) : IntegrableOn (J i t) (ball a R) := by
    have hDM := eM6 (hD i).continuousOn 2 (a := a) (R := R)
    exact unG g b (hu.add (jw.continuous.const_smul t)).continuousOn
      ((hV i).add (hDM.const_smul t)) hK hKt
      (fun p hp => hrange t ht p (ball_subset_closedBall hp))
  have apU : IntegrableOn (fun p => (modulus * dJ 0 p + modulus⁻¹ * dJ 1 p) / 2)
      (ball a R) :=
    (((hcol 0).1.const_mul modulus).add ((hcol 1).1.const_mul modulus⁻¹)).div_const 2
  have hh := (((hcol 0).2.const_mul modulus).add ((hcol 1).2.const_mul modulus⁻¹)).div_const 2
  have hr : (modulus * (∫ p in ball a R, dJ 0 p) +
      modulus⁻¹ * (∫ p in ball a R, dJ 1 p)) / 2 =
      ∫ p in ball a R, (modulus * dJ 0 p + modulus⁻¹ * dJ 1 p) / 2 := by
    rw [integral_div, integral_add ((hcol 0).1.const_mul _) ((hcol 1).1.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hr] at hh
  refine ⟨apU, hh.congr_of_eventuallyEq ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℝ) hdelta] with t ht
  have ht' : |t| < delta := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  change (∫ p in ball a R, (modulus * J 0 t p + modulus⁻¹ * J 1 t p) / 2) = _
  rw [integral_div, integral_add ((hJI 0 t ht').const_mul _) ((hJI 1 t ht').const_mul _),
    integral_const_mul, integral_const_mul]
  rfl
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
private theorem oGP
    {gamma : ℝ → d6} {T a b q : ℝ}
    {U : Set d6} (hU : IsOpen U)
    (cW : frontier U = gamma '' Icc 0 T)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) {delta : ℝ}
    (hdelta : 0 < delta)
    (hsource : Icc a b ×ˢ Ioo (-delta) delta ⊆ H.source)
    (hmap : ∀ z, H z = bkz gamma z)
    (w8 : ∀ z ∈ H.source, H z ∈ gamma '' Icc 0 T ↔ z.2 = 0)
    (hq : q ∈ Icc a b)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma q + r • ajJ (deriv gamma q) ∈ U) :
    ∀ t ∈ Icc a b, ∀ r ∈ Ioo (0 : ℝ) delta, H (t, r) ∈ U := by
  let S := Icc a b ×ˢ Ioo (0 : ℝ) delta
  have hS : S ⊆ H.source :=
    fun _ hz => hsource ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hconn : IsPreconnected (H '' S) :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image H (H.continuousOn.mono hS)
  have cQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) delta :=
    Ioo_mem_nhdsGT hdelta
  obtain ⟨r, hr, hrU⟩ := (cQ.and acX).exists
  have hp : H (q, r) ∈ U := by simpa only [hmap, bkz] using hrU
  have hsub : H '' S ⊆ U := hconn.subset_of_closure_inter_subset hU
    ⟨H (q, r), ⟨(q, r), ⟨hq, hr⟩, rfl⟩, hp⟩ (by
      rintro z ⟨hz, p, hpS, rfl⟩
      by_contra hn
      have hf : H p ∈ frontier U := ⟨hz, by simpa only [hU.interior_eq] using hn⟩
      rw [cW] at hf
      exact hpS.2.1.ne' ((w8 p (hS hpS)).mp hf))
  exact fun t ht r hr => hsub ⟨(t, r), ⟨ht, hr⟩, rfl⟩
theorem uCW
    {gamma : ℝ → d6} (hg : Qh ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) :
    ∃ g : ℝ → d6,
      (g = gamma ∨ g = fun t => gamma (T - t)) ∧
      Qh ℝ ∞ g ∧ g 0 = g T ∧ InjOn g (Ico 0 T) ∧
      g '' Icc 0 T = gamma '' Icc 0 T ∧
      (∀ t ∈ Ioo (0 : ℝ) T, deriv g t ≠ 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        g t + r • ajJ (deriv g t) ∈ U := by
  have hab : T / 3 < 2 * T / 3 := by linarith
  have ha : 0 < T / 3 := by positivity
  have hb : 2 * T / 3 < T := by linarith
  obtain ⟨g, l, u, aAg, hg', bvD, hinj', kL, hl, hlu, hu, _, acX⟩ :=
    uGO hg j6 hinj hab ha hb
      (fun t ht => l7 t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)
      hU hV hdisj hfU hfV
  have hreg : ∀ t ∈ Ioo (0 : ℝ) T, deriv g t ≠ 0 := by
    rcases aAg with rfl | rfl
    · exact l7
    · intro t ht
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.mpr (l7 (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  let q := (l + u) / 2
  have hq : q ∈ Icc l u := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hq0 : 0 < q := hl.trans_le hq.1
  have hqT : q < T := hq.2.trans_lt hu
  have cW : frontier U = g '' Icc 0 T := hfU.trans kL.symm
  refine ⟨g, aAg, hg', bvD, hinj', kL, hreg, ?_⟩
  intro t ht
  have ha' : 0 < min q t := lt_min hq0 ht.1
  have hb' : max q t < T := max_lt hqT ht.2
  obtain ⟨delta, hdelta, H, hsource, hmap, _, _, w8⟩ :=
    jxm hg' bvD hinj'
      (min_le_max : min q t ≤ max q t) ha' hb'
      (fun s hs => hreg s ⟨ha'.trans_le hs.1, hs.2.trans_lt hb'⟩)
  have lU := oGP hU cW H hdelta hsource hmap w8
    (show q ∈ Icc (min q t) (max q t) from ⟨min_le_left _ _, le_max_left _ _⟩)
    (acX q hq)
  have cQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) delta :=
    Ioo_mem_nhdsGT hdelta
  filter_upwards [cQ] with r hr
  simpa only [hmap, bkz] using lU t ⟨min_le_right _ _, le_max_right _ _⟩ r hr
theorem uCN
    {gamma : ℝ → d6} (hg : Qh ℝ ∞ gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hab : a ≤ b) (ha : 0 < a) (hb : b < T)
    (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0)
    {U : Set d6} (hU : IsOpen U)
    (cW : frontier U = gamma '' Icc 0 T)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma a + r • ajJ (deriv gamma a) ∈ U) :
    ∃ delta > 0, ∃ H : OpenPartialHomeomorph (ℝ × ℝ) d6,
      (∀ q, H q = bkz gamma q) ∧
      Qt ℝ ∞ H H.source ∧ Qt ℝ ∞ H.symm H.target ∧
      ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) delta,
        (t, r) ∈ H.source ∧ H (t, r) ∈ closure U ∧ (0 < r → H (t, r) ∈ U) := by
  obtain ⟨rho, jD, H, hsource, hmap, hH, hHi, w8⟩ :=
    jxm hg j6 hinj hab ha hb l7
  have lU := oGP hU cW H jD hsource hmap w8
    (left_mem_Icc.mpr hab) acX
  refine ⟨rho / 2, half_pos jD, H, hmap, hH, hHi, ?_⟩
  intro t ht r hr
  have hr' : r < rho := hr.2.trans_lt (half_lt_self jD)
  have hs : (t, r) ∈ H.source := hsource ⟨ht, ⟨by linarith [hr.1], hr'⟩⟩
  refine ⟨hs, ?_, fun hp => lU t ht r ⟨hp, hr'⟩⟩
  rcases hr.1.eq_or_lt with hz | hp
  · apply frontier_subset_closure
    rw [cW]
    exact (w8 (t, r) hs).mpr hz.symm
  · exact subset_closure (lU t ht r ⟨hp, hr'⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem ery
    (N : ajz) {q : ℝ → d6} {I : Set ℝ} {b : ℝ}
    (hb : 0 < b) (ow : N.metric.og q I) (hsub : Icc (0 : ℝ) b ⊆ I)
    (hzero : N.metric.inner (q 0) (jV (n := 2) q 0)
      (jV (n := 2) q 0) = 1) :
    ∀ t ∈ Icc (0 : ℝ) b,
      N.metric.inner (q t) (jV (n := 2) q t) (jV (n := 2) q t) = 1 := by
  let speed : ℝ → ℝ := fun t => N.metric.cV (q t) (jV (n := 2) q t)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : Qp speed 0 t :=
    ow.b8X (hsub ht)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hs0 : speed 0 = 1 := by
    change Real.sqrt (N.metric.inner (q 0)
      (jV (n := 2) q 0) (jV (n := 2) q 0)) = 1
    rw [hzero, Real.sqrt_one]
  intro t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs' => (hs s hs').hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) (convex_Icc (0 : ℝ) b) hz ht
  have heq : speed t = 1 := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, hs0] using h
  change Real.sqrt (N.metric.inner (q t)
    (jV (n := 2) q t) (jV (n := 2) q t)) = 1 at heq
  have hpos := (Real.sqrt_pos.mp (show 0 < Real.sqrt _ from heq.symm ▸ zero_lt_one)).le
  have hsq := Real.sq_sqrt hpos
  rw [heq] at hsq
  simpa only [one_pow] using hsq.symm
theorem uOi
    (N : ajz) {u : ℝ × ℝ → d6} {a t : ℝ}
    (hu : Qu ℝ u (a, t))
    (hunit : N.metric.inner (u (a, t))
      (jV (n := 2) (fun r => u (a, r)) t)
      (jV (n := 2) (fun r => u (a, r)) t) = 1)
    (horth : N.metric.inner (u (a, t))
      (jV (n := 2) (fun r => u (a, r)) t)
      (jV (n := 2) (fun s => u (s, t)) a) = 0)
    (v : ℝ × ℝ) :
    N.metric.inner (u (a, t)) (fderiv ℝ u (a, t) v) (fderiv ℝ u (a, t) v) =
      v.1 ^ 2 * N.metric.inner (u (a, t))
        (jV (n := 2) (fun s => u (s, t)) a)
        (jV (n := 2) (fun s => u (s, t)) a) + v.2 ^ 2 := by
  let X : d6 := jV (n := 2) (fun s => u (s, t)) a
  let T : d6 := jV (n := 2) (fun r => u (a, r)) t
  let L := fderiv ℝ u (a, t)
  change N.metric.inner (u (a, t)) T T = 1 at hunit
  change N.metric.inner (u (a, t)) T X = 0 at horth
  have hfst : L (1, 0) = X := by
    have h := hu.hasFDerivAt.comp_hasDerivAt (l := u) (f := fun s => (s, t)) a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a t))
    exact h.deriv.symm.trans (a4e _ _).symm
  have hsnd : L (0, 1) = T := by
    have h := hu.hasFDerivAt.comp_hasDerivAt (l := u) (f := fun r => (a, r)) t
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
    exact h.deriv.symm.trans (a4e _ _).symm
  have hL : L v = v.1 • X + v.2 • T := by
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    calc
      L v = L (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg L hv
      _ = _ := by rw [map_add, map_smul, map_smul, hfst, hsnd]
  have cyR : N.metric.inner (u (a, t)) X T = 0 := by
    rw [N.metric.symm]
    exact horth
  change N.metric.inner (u (a, t)) (L v) (L v) = _
  rw [hL]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    cyR, horth, hunit, mul_zero, mul_one, zero_add, add_zero]
  ring
theorem uOj
    (N : ajz) {u : ℝ × ℝ → d6} {a t c speed : ℝ}
    (hu : Qu ℝ u (a, t)) (hc : 0 < c) (hc1 : c ≤ 1) (oM : 0 < speed)
    (hunit : N.metric.inner (u (a, t))
      (jV (n := 2) (fun r => u (a, r)) t)
      (jV (n := 2) (fun r => u (a, r)) t) = 1)
    (horth : N.metric.inner (u (a, t))
      (jV (n := 2) (fun r => u (a, r)) t)
      (jV (n := 2) (fun s => u (s, t)) a) = 0)
    (jG : c * speed ≤ N.metric.cV (u (a, t))
      (jV (n := 2) (fun s => u (s, t)) a)) :
    (∀ v : ℝ × ℝ,
      c ^ 2 * (speed ^ 2 * v.1 ^ 2 + v.2 ^ 2) ≤
        N.metric.inner (u (a, t)) (fderiv ℝ u (a, t) v) (fderiv ℝ u (a, t) v)) ∧
      Function.Injective (fderiv ℝ u (a, t)) := by
  let X : d6 := jV (n := 2) (fun s => u (s, t)) a
  have mo : 0 < N.metric.cV (u (a, t)) X :=
    (mul_pos hc oM).trans_le jG
  have hxx : 0 ≤ N.metric.inner (u (a, t)) X X := (Real.sqrt_pos.mp mo).le
  have hsq : c ^ 2 * speed ^ 2 ≤ N.metric.inner (u (a, t)) X X := by
    have dz0 := Real.sq_sqrt hxx
    change (N.metric.cV (u (a, t)) X) ^ 2 = _ at dz0
    nlinarith [mul_pos hc oM]
  have hbound (v : ℝ × ℝ) :
      c ^ 2 * (speed ^ 2 * v.1 ^ 2 + v.2 ^ 2) ≤
        N.metric.inner (u (a, t)) (fderiv ℝ u (a, t) v) (fderiv ℝ u (a, t) v) := by
    rw [uOi N hu hunit horth v]
    have hx := mul_le_mul_of_nonneg_left hsq (sq_nonneg v.1)
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have ht := mul_le_mul_of_nonneg_right hc2 (sq_nonneg v.2)
    nlinarith
  refine ⟨hbound, (injective_iff_map_eq_zero (fderiv ℝ u (a, t))).mpr ?_⟩
  intro v hv
  have h := hbound v
  rw [hv, map_zero] at h
  have hz : speed ^ 2 * v.1 ^ 2 + v.2 ^ 2 ≤ 0 :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp (by simpa only [mul_zero] using h)
  have hv2 : v.2 = 0 := by nlinarith [mul_nonneg (sq_nonneg speed) (sq_nonneg v.1)]
  have hv1 : v.1 = 0 := by
    have hx : speed ^ 2 * v.1 ^ 2 ≤ 0 := by nlinarith
    have hvs : v.1 ^ 2 ≤ 0 := by
      exact (mul_le_mul_iff_right₀ (sq_pos_of_pos oM)).mp
        (by simpa only [mul_zero] using hx)
    nlinarith [sq_nonneg v.1]
  exact Prod.ext hv1 hv2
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
theorem uBv
    {M : Type u} [Qb M] [T2Space M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qm (univ : Set M))
    (X : Set (yW (M := M))) (hX : Qm X)
    {zeta : ℝ} (axi : 0 < zeta) :
    ∃ N0 : ℕ, 0 < N0 ∧
      ∀ N : ℕ, N0 ≤ N → ∀ gamma : yW (M := M), gamma ∈ X →
        ∃ polygon : aO2 g D N,
          csF gamma polygon ∧
          (∀ other : aO2 g D N, csF gamma other →
            ∀ x, other.map x = polygon.map x) ∧
          Nonempty (eqS polygon) ∧
          (0 ≤ ayZ g gamma - dmo polygon ∧
            ayZ g gamma - dmo polygon < zeta) ∧
          ∃ A : agw g (qo gamma) polygon.map,
            eqT A ∧ eqU D A ∧
              0 ≤ A.area ∧ A.area < zeta := by
  obtain ⟨NU, hNU, huniq⟩ :=
    uB3 g D hcompact X hX
  obtain ⟨NC, _hNC, ahd⟩ :=
    uBZ (g := g) hcompact X hX zeta axi
  obtain ⟨NA, _hNA, csG⟩ :=
    uB4 g D hcompact X hX axi
  refine ⟨max NU (max NC NA), hNU.trans_le (le_max_left _ _), ?_⟩
  intro N cfS gamma kN
  have oDb : NU ≤ N := (le_max_left _ _).trans cfS
  have jwN : NC ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans cfS)
  have h8O : NA ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans cfS)
  have hN : 0 < N := hNU.trans_le oDb
  obtain ⟨polygon, bWD, fq⟩ :=
    oC3 (g := g) (D := D) hcompact gamma N hN
  refine ⟨polygon, bWD, ?_, fq, ?_, ?_⟩
  · intro other abZ
    exact huniq N oDb gamma kN polygon other bWD abZ
  · rw [oC8 polygon hN (qo gamma)
      (Proofs.lT.bEE gamma)
      (Proofs.lT.bn9 gamma) bWD]
    exact ahd N jwN gamma kN
  · exact csG N h8O gamma kN polygon bWD
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem uBw
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qm (univ : Set M))
    (Gamma : ContinuousMap abk (yW (M := M)))
    (aag : a0w Gamma) {zeta : ℝ} (axi : 0 < zeta) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ∃ A : feb g D Gamma zeta, A.count = N := by
  classical
  let fHA : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := fHA.compactSpace
  obtain ⟨_hbounded, _hattained, hL, uj⟩ := joX g Gamma
  obtain ⟨NC, hNC, ahd⟩ :=
    u9.od1 g hcompact Gamma axi
  obtain ⟨kWu, hOY, hhom⟩ :=
    u9.odY (Z := abk) g hcompact
  obtain ⟨b0r, b0s, aeW⟩ :=
    od2 g hcompact
      (Lambda := 2 * cr1 g Gamma) (mul_nonneg (by norm_num) hL) axi
  obtain ⟨NS, hNS, hsmooth⟩ := uB5
    g D hcompact Gamma (lt_min hOY b0s)
  obtain ⟨NA, hNA, csG⟩ := oDc
    g D hcompact Gamma Gamma.continuous axi
  refine ⟨max NC (max NS NA), hNC.trans_le (le_max_left _ _), ?_⟩
  intro N cfS
  have jwN : NC ≤ N := (le_max_left _ _).trans cfS
  have uB6 : NS ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans cfS)
  have h8O : NA ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans cfS)
  have hN : 0 < N := hNC.trans_le jwN
  obtain ⟨polygon, bE4, family, aTm, uB7, fO, kJ, lZ⟩ :=
    hsmooth N uB6
  have kWv (z : abk) (x : q9) :
      g.edist (family z x) (Gamma z x) < ENNReal.ofReal kWu :=
    (lZ z x).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have kWw (z : abk) (x : q9) :
      g.edist (family z x) (Gamma z x) < ENNReal.ofReal b0r :=
    (lZ z x).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have oDd (z : abk) :
      ayZ g (family z) = dmo (polygon z) :=
    uBz hN (polygon z) (family z) (aTm z)
  have gqU (z : abk) : ayZ g (family z) =
      ∑ j : Fin N, (g.edist
        (qo (Gamma z) (acv N j))
        (qo (Gamma z) (acv N (finRotate N j)))).toReal := by
    rw [oDd z]
    exact oC8 (polygon z) hN
      (qo (Gamma z)) (Proofs.lT.bEE (Gamma z))
      (Proofs.lT.bn9 (Gamma z)) (bE4 z)
  have bdl (z : abk) :
      0 ≤ ayZ g (Gamma z) - ayZ g (family z) ∧
      ayZ g (Gamma z) - ayZ g (family z) < zeta := by
    rw [gqU z]
    exact ahd N jwN z
  obtain ⟨kWx, aE3⟩ := hhom Gamma family kWv
  have fHu : a0w family := fun z => aE3 z (aag z)
  have oDe (z : abk) :
      |als g (family z) - als g (Gamma z)| < zeta := by
    apply aeW (Gamma z) (family z) (aag z) (fHu z) (kWw z)
    linarith only [uj z, (bdl z).1]
  let boundary : ∀ z, eqS (polygon z) :=
    fun z => Classical.choice (bIv (polygon z))
  let reparam := lbG N hN
  have fq (z : abk) (w : q9) :
      (boundary z).map w = family z (reparam.map w) :=
    uAY hN (aTm z) w
  have oDf : Qi
      (fun p : abk × q9 => (boundary p.1).map p.2) := by
    have h : Qi (fun p : abk × q9 =>
        family p.1 (reparam.map p.2)) :=
      Proofs.lT.d3m.comp
        ((family.continuous.comp continuous_fst).prodMk
          (reparam.continuous_map.comp continuous_snd))
    exact h.congr (fun p => (fq p.1 p.2).symm)
  have hangle : Qi bWs := by
    change Continuous (fun x : ℝ =>
      (⟨Proofs.lT.lO x, Proofs.lT.amC x⟩ : q9))
    exact Proofs.lT.aDi.continuous.subtype_mk _
  have uB8 : Qi
      (fun p : abk × ℝ => (polygon p.1).map p.2) :=
    (oDf.comp (continuous_fst.prodMk (hangle.comp continuous_snd))).congr
      (fun p => (boundary p.1).eK4 p.2)
  have hsource (z : abk) : fDC g (family z) :=
    Classical.choice (kJ2 g (family z) (fHu z))
  let lbR : ∀ z : abk, eMH g (boundary z).map :=
    fun z => oCW reparam (fq z)
      (Classical.choice (hsource z).nonempty)
  choose annulus uB9 beR aKe cQ using
    fun z => csG N h8O z (polygon z) (bE4 z)
  refine ⟨{
    count := N
    gqK := hN
    polygon := polygon
    otp := bE4
    boundary := boundary
    ubQ := uB8
    ubR := oDf
    k6o := fun z => jwL (polygon z) hN
    ubS := fun z => uAZ
      (fHu z) reparam (fq z)
    ony := fun z =>
      Classical.choice (kJ2 g (Gamma z) (aag z))
    ubT := fun z => ⟨lbR z⟩
    ubU := fun z => uAV (lbR z)
    ubV := fun z => uAW (lbR z)
    ubW := ?_
    annulus := annulus
    ubX := uB9
    ubY := beR
    ubZ := fun z => ⟨aKe z, cQ z⟩
    family := family
    eK3 := fHu
    homotopic := kWx
    eK4 := aTm
    dOn := uB7
    gqL := fO
    gqM := kJ
    kWm := oDd
    ub0 := hsource
    ub3 := fun z =>
      oCX reparam (fq z)
    gqN := bdl
    eK5 := oDe }, rfl⟩
  intro z
  rw [uAU reparam (fq z)]
  exact oDe z
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem oBE
    (F : bY n M (Icc a b))
    {time : ℝ} (htime : time ∈ Icc a b)
    {e : M → W} (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qe 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {gamma : ℝ → M} (kN : Qk 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (hp : Function.Periodic gamma c9)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ sigma : ℝ → M,
      Qk 𝓘(ℝ, ℝ) (𝓡 n) 2 sigma → Function.Periodic sigma c9 →
      (∀ x, jV (n := n) sigma x ≠ 0) →
      (∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < delta ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < delta ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < delta) →
      ∃ A : agw (F.metric time) gamma sigma, A.area < epsilon := by
  obtain ⟨hO, speed, _density, oM, _hdensity, adD⟩ :=
    jwb F he hU heU jD hre htime
  have hsource := guZ F he hU heU jD hre htime kN ajq
  obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image
    (hsource.1.continuousOn : Qg (oc F (fun y _ => gamma y) time)
      (Icc (0 : ℝ) c9))
  obtain ⟨radius, aao, C, hC, ad6⟩ :=
    uf3 (F.metric time) isCompact_univ (S + 1)
  let displacement := min radius (epsilon / (2 * C))
  have bWB : 0 < displacement := lt_min aao (by positivity)
  obtain ⟨uw9, uxa, d7⟩ :=
    uxb (F.metric time) he hU heU jD hre bWB
  have hc : Qh ℝ 2 (e ∘ gamma) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp kN).contDiff
  have p8 : 0 < c9 := by unfold c9; positivity
  obtain ⟨jwd, laT, laU⟩ :=
    h8v hO oM p8 hc (hp.comp e)
      (fun x => (adD gamma kN ajq x).1) (show (0 : ℝ) < 1 by norm_num)
  let delta := min uw9 jwd
  refine ⟨delta, lt_min uxa laT, ?_⟩
  intro sigma oO dP5 fKJ iJ
  have hsn := laU (e ∘ sigma) (fun x =>
    ⟨(iJ x).1.trans_le (min_le_right _ _), (iJ x).2.1.trans_le (min_le_right _ _),
      (iJ x).2.2.trans_le (min_le_right _ _)⟩)
  have cHl (x : ℝ) : |oc F (fun y _ => sigma y) time x -
      oc F (fun y _ => gamma y) time x| < 1 := by
    simpa only [(adD sigma oO fKJ x).2.1,
      (adD gamma kN ajq x).2.1] using hsn x
  have uxc (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c9) :
      (F.metric time).cV (gamma x) (jV gamma x) ≤ S + 1 := by
    have h := hS (mem_image_of_mem (oc F (fun y _ => gamma y) time) hx)
    change oc F (fun y _ => gamma y) time x ≤ S + 1
    linarith
  have uxd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c9) :
      (F.metric time).cV (sigma x) (jV sigma x) ≤ S + 1 := by
    have h := hS (mem_image_of_mem (oc F (fun y _ => gamma y) time) hx)
    have hdiff := (abs_lt.mp (cHl x)).2
    change oc F (fun y _ => sigma y) time x ≤ S + 1
    linarith
  have lZ (x : ℝ) : (F.metric time).edist (gamma x) (sigma x) ≤
      ENNReal.ofReal displacement := by
    apply (d7 (gamma x) (sigma x) ?_).le
    rw [norm_sub_rev]
    exact (iJ x).1.trans_le (min_le_left _ _)
  obtain ⟨A, hA⟩ := ad6 gamma sigma (kN.of_le (by norm_num))
    (oO.of_le (by norm_num)) hp dP5 uxc uxd displacement
    bWB.le (min_le_left _ _) lZ
  refine ⟨A, hA.trans_lt ?_⟩
  calc
    C * displacement ≤ C * (epsilon / (2 * C)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    _ = epsilon / 2 := by field_simp
    _ < epsilon := half_lt_self hepsilon
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
  {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem uxj
    (P : oY.ac5 F circumference)
    {time : ℝ} (htime : time ∈ Icc a b)
    {e : P.charts.Point → W} (he : Qk (𝓡 (n + 1)) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → P.charts.Point}
    (jD : Qe 𝓘(ℝ, W) (𝓡 (n + 1)) ∞ rho U)
    (hre : ∀ p, rho (e p) = p)
    {gamma : ℝ → P.charts.Point}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (hp : Function.Periodic gamma c9) (a0y : aKM P gamma time)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ sigma : ℝ → P.charts.Point, Qk 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ sigma ∧
      Function.Periodic sigma c9 ∧ aKM P sigma time ∧
      (∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < epsilon) ∧
      (∀ x, |oc P.flow (fun y _ => sigma y) time x -
        oc P.flow (fun y _ => gamma y) time x| < epsilon) ∧
      ∀ x, |ah2 P.flow (fun y _ => sigma y) time x *
          oc P.flow (fun y _ => sigma y) time x -
        ah2 P.flow (fun y _ => gamma y) time x *
          oc P.flow (fun y _ => gamma y) time x| < epsilon := by
  obtain ⟨hO, speed, density, oM, hdensity, adD⟩ :=
    jwb P.flow he hU heU jD hre htime
  have ajq := u9.c8W P a0y
  have hc : Qh ℝ 2 (e ∘ gamma) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp kN).contDiff
  have p8 : 0 < c9 := by unfold c9; positivity
  have nQ := fun x => (adD gamma kN ajq x).1
  obtain ⟨jwd, laT, laU⟩ :=
    h8v hO oM p8 hc (hp.comp e) nQ hepsilon
  obtain ⟨oBP, uxy, uxz⟩ :=
    h8v hO hdensity p8 hc (hp.comp e) nQ hepsilon
  let tolerance := min epsilon (min jwd oBP)
  have a2B : 0 < tolerance := lt_min hepsilon (lt_min laT uxy)
  have laY : tolerance ≤ jwd :=
    (min_le_right _ _).trans (min_le_left _ _)
  have aR4 : tolerance ≤ oBP :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨sigma, oO, dP5, fKK, iJ⟩ :=
    uxg P time he hU heU jD hre
      kN hp a0y a2B
  have hs2 : Qk 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 sigma :=
    oO.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have fKJ := u9.c8W P fKK
  have cHl := laU (e ∘ sigma) (fun x =>
    ⟨(iJ x).1.trans_le laY, (iJ x).2.1.trans_le laY,
      (iJ x).2.2.trans_le laY⟩)
  have laZ := uxz (e ∘ sigma) (fun x =>
    ⟨(iJ x).1.trans_le aR4, (iJ x).2.1.trans_le aR4,
      (iJ x).2.2.trans_le aR4⟩)
  refine ⟨sigma, oO, dP5, fKK, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(iJ x).1.trans_le (min_le_left _ _),
      (iJ x).2.1.trans_le (min_le_left _ _),
      (iJ x).2.2.trans_le (min_le_left _ _)⟩
  · intro x
    simpa only [(adD sigma hs2 fKJ x).2.1,
      (adD gamma kN ajq x).2.1] using cHl x
  · intro x
    simpa only [(adD sigma hs2 fKJ x).2.2,
      (adD gamma kN ajq x).2.2] using laZ x
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexConjugate
namespace Complex
private theorem orv {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt aKd
      (-(aKd z) ^ 2 • conjCLE.toContinuousLinearMap) z := by
  have hh := ((hasDerivAt_inv (star_ne_zero.mpr hz)).hasFDerivAt.restrictScalars ℝ).comp z
    conjCLE.hasFDerivAt
  convert! hh using 1
  ext v
  change -(aKd z) ^ 2 * conj v = conj v * (-(conj z ^ 2)⁻¹)
  simp only [aKd, inv_pow]
  ring
private theorem t63 (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (hf : Differentiable ℝ (f : ℂ → ℂ)) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (b0G f) z v =
      -(aKd (f (aKd z))) ^ 2 *
        conj (fderiv ℝ (f : ℂ → ℂ) (aKd z)
          (-(aKd z) ^ 2 * conj v)) := by
  have hne : f (aKd z) ≠ 0 := by
    intro hh
    exact hz ((h6l z).mp (f.injective (hh.trans hf0.symm)))
  have hd := (orv hne).comp z
    ((hf (aKd z)).hasFDerivAt.comp z (orv hz))
  change fderiv ℝ (aKd ∘ f ∘ aKd) z v = _
  rw [hd.fderiv]
  rfl
theorem t64 (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (hf : Qh ℝ ∞ (f : ℂ → ℂ)) (μ : ℂ → ℂ)
    (hμ : Qv μ) (hμ0 : μ 0 = 0)
    (heq : ∀ z, fderiv ℝ (f : ℂ → ℂ) z 1 + I * fderiv ℝ (f : ℂ → ℂ) z I =
      μ z * (fderiv ℝ (f : ℂ → ℂ) z 1 - I * fderiv ℝ (f : ℂ → ℂ) z I))
    (href : ∀ z ≠ 0, μ z = (z / conj z) ^ 2 * conj (μ (aKd z))) :
    ∀ z, fderiv ℝ (fJQ f hf0 : ℂ → ℂ) z 1 +
        I * fderiv ℝ (fJQ f hf0 : ℂ → ℂ) z I =
      μ z * (fderiv ℝ (fJQ f hf0 : ℂ → ℂ) z 1 -
        I * fderiv ℝ (fJQ f hf0 : ℂ → ℂ) z I) := by
  intro z
  change fderiv ℝ (b0G f) z 1 +
      I * fderiv ℝ (b0G f) z I =
    μ z * (fderiv ℝ (b0G f) z 1 -
      I * fderiv ℝ (b0G f) z I)
  by_cases hz : z = 0
  · subst z
    have hh := orw f hf0
      (orx f μ
        (hf.differentiable (by simp)) hμ heq)
    rw [(hh.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv, hμ0]
    change 1 * deriv (b0G f) 0 +
      I * (I * deriv (b0G f) 0) = 0 * _
    simp only [one_mul, ← mul_assoc, I_mul_I, neg_one_mul, add_neg_cancel, zero_mul]
  · let u := aKd z
    let A := -(aKd (f u)) ^ 2
    let B := -u ^ 2
    let w := (fderiv ℝ (f : ℂ → ℂ) u 1 - I * fderiv ℝ (f : ℂ → ℂ) u I) / 2
    have hcoeff : conj B * μ z = conj (μ u) * B := by
      dsimp only [B, u]
      rw [href z hz]
      simp only [aKd, map_neg, map_pow, map_inv₀, conj_conj]
      have hc : conj z ≠ 0 := star_ne_zero.mpr hz
      field_simp
    have hd (v : ℂ) : fderiv ℝ (b0G f) z v =
        (A * conj w * conj B) * (v + μ z * conj v) := by
      rw [t63 f hf0 (hf.differentiable (by simp)) hz v]
      change A * conj (fderiv ℝ (f : ℂ → ℂ) u (B * conj v)) = _
      rw [orp _ (μ u) (heq u)]
      change A * conj (w * (B * conj v + μ u * conj (B * conj v))) = _
      simp only [map_mul, map_add, conj_conj]
      calc
        _ = (A * conj w * conj B) * v +
            (A * conj w) * (conj (μ u) * B) * conj v := by ring
        _ = _ := by rw [← hcoeff]; ring
    rw [hd 1, hd I]
    simp only [map_one, conj_I]
    ring_nf
    simp only [I_sq]
    ring
end Complex
end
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
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ua4
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    ajm P.flow c t x + abB P.flow c t x =
      fd9 F p (t, (chartAt (Qa ℝ (Fin n)) p) (c x t).1)
        (bWr P c p 0 t x) (bWr P c p 0 t x) +
      bAd F p (t, (chartAt (Qa ℝ (Fin n)) p) (c x t).1)
        (bWr P c p 1 t x) (bWr P c p 1 t x) +
      (deriv (aoD P c t) x / oc P.flow c t x) ^ 2 := by
  have aJ1 : deriv (aoD P c t) x / oc P.flow c t x =
      (P.flow.metric t).inner (c x t) (adK P.flow c t x)
        (P.charts.aWi (c x t)) := by
    rw [div_eq_iff (oY.aDl P.flow c hc (Ioo_subset_Icc_self ht) x).ne']
    simpa only [mul_comm] using (jui P c hc (Ioo_subset_Icc_self ht) x).deriv
  rw [aJ1]
  change _ = fd9 F p _
    (mfderiv (𝓡 n) (𝓡 n) _ _
      (P.charts.split (c x t) (afv P.flow c t x)).1)
    (mfderiv (𝓡 n) (𝓡 n) _ _
      (P.charts.split (c x t) (afv P.flow c t x)).1) +
    bAd F p _
      (mfderiv (𝓡 n) (𝓡 n) _ _
        (P.charts.split (c x t) (adK P.flow c t x)).1)
      (mfderiv (𝓡 n) (𝓡 n) _ _
        (P.charts.split (c x t) (adK P.flow c t x)).1) + _
  rw [otg F p ht hx,
    gtN F p t hx]
  exact osY P c t x
theorem ua3
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Icc a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    bWr P c p 0 t x = (oc P.flow c t x)⁻¹ •
      deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1) x := by
  rw [(gtR P c hc p ht hx).deriv, smul_smul,
    inv_mul_cancel₀ (oY.aDl P.flow c hc ht x).ne', one_smul]
theorem uaZ [T2Space M]
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    bWr P c p 1 t x =
      (let q : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun y => (chartAt (EuclideanSpace ℝ (Fin n)) p) (c y t).1
       (oc P.flow c t x ^ 2)⁻¹ •
          (deriv (deriv q) x +
            M04.axl (F.connection t) (chartAt (EuclideanSpace ℝ (Fin n)) p)
              (q x) (deriv q x) (deriv q x)) -
         (deriv (oc P.flow c t) x / oc P.flow c t x ^ 3) • deriv q x) := by
  exact (k6h P c hc p ht hx).unique
    (ua7 P c hc p ht hx)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.bSv
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M]
theorem tUi (g : RiemannianMetric 3 M)
    {f : aW → M} (hf : Qe (𝓡 2) (𝓡 3) 1 f n7)
    (W : (p : M) → Qf (𝓡 3) p)
    (hW : Qi (fun p => (⟨p, W p⟩ : TangentBundle (𝓡 3) M))) :
    Qq (fun theta => g.inner (f (Proofs.lT.lO theta))
      (W (f (Proofs.lT.lO theta)))
      (mfderivWithin (𝓡 2) (𝓡 3) f n7 (Proofs.lT.lO theta)
        (Proofs.lT.lO theta))) volume (-Real.pi) Real.pi := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle lQ (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hang := Proofs.lT.aDi.continuous
  have hmem (theta : ℝ) : Proofs.lT.lO theta ∈ n7 := by
    change ‖Proofs.lT.lO theta - 0‖ ≤ 1
    rw [sub_zero, Proofs.lT.amC]
  have tUj : Qi (fun theta => f (Proofs.lT.lO theta)) :=
    hf.continuousOn.comp_continuous hang hmem
  have harg : Qi (fun theta =>
      (⟨Proofs.lT.lO theta, Proofs.lT.lO theta⟩ :
        TangentBundle (𝓡 2) aW)) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp (hang.prodMk hang)
  have hrad : Qi (fun theta =>
      (⟨f (Proofs.lT.lO theta),
        mfderivWithin (𝓡 2) (𝓡 3) f n7 (Proofs.lT.lO theta)
          (Proofs.lT.lO theta)⟩ : TangentBundle (𝓡 3) M)) :=
    (hf.continuousOn_tangentMapWithin le_rfl h4n).comp_continuous
      harg hmem
  exact ((hW.comp tUj).inner_bundle hrad).intervalIntegrable _ _
theorem tUk [T2Space M]
    {g : RiemannianMetric 3 M} {D : aO g}
    {gamma : yW (M := M)} (S : aAy g D gamma)
    (hsmooth : Qk (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ x, jV (n := 3) (qo gamma) x ≠ 0)
    (W H : (p : M) → Qf (𝓡 3) p) {epsilon : ℝ}
    (aVp : ∀ x, g.cV (qo gamma x)
      (W (qo gamma x) - H (qo gamma x)) ≤ epsilon)
    (hWI : Qq (fun theta =>
      g.inner (S.disk.map (Proofs.lT.lO theta))
        (W (S.disk.map (Proofs.lT.lO theta)))
        (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 (Proofs.lT.lO theta)
          (Proofs.lT.lO theta))) volume (-Real.pi) Real.pi)
    (hHI : Qq (fun theta =>
      g.inner (S.disk.map (Proofs.lT.lO theta))
        (H (S.disk.map (Proofs.lT.lO theta)))
        (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 (Proofs.lT.lO theta)
          (Proofs.lT.lO theta))) volume (-Real.pi) Real.pi) :
    (∫ theta in (-Real.pi)..Real.pi,
      g.inner (S.disk.map (Proofs.lT.lO theta))
        (W (S.disk.map (Proofs.lT.lO theta)))
        (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 (Proofs.lT.lO theta)
          (Proofs.lT.lO theta))) ≤
      (∫ theta in (-Real.pi)..Real.pi,
        g.inner (S.disk.map (Proofs.lT.lO theta))
          (H (S.disk.map (Proofs.lT.lO theta)))
          (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 (Proofs.lT.lO theta)
            (Proofs.lT.lO theta))) + epsilon * ayZ g gamma := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨lift, _hlift, htrace, _horient⟩ := jsh S hsmooth l7
  obtain ⟨hNI, uj⟩ := tTZ S hsmooth l7
  have hpoint (theta : ℝ) :
      let p := S.disk.map (Proofs.lT.lO theta)
      let v := mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
        (Proofs.lT.lO theta) (Proofs.lT.lO theta)
      g.inner p (W p) v ≤ g.inner p (H p) v + epsilon * g.cV p v := by
    dsimp only
    let p := S.disk.map (Proofs.lT.lO theta)
    let v := mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
      (Proofs.lT.lO theta) (Proofs.lT.lO theta)
    have hn : ‖W p - H p‖ ≤ epsilon := by
      change g.cV p (W p - H p) ≤ epsilon
      dsimp only [p]
      rw [htrace theta]
      exact aVp (lift theta)
    have hh := (real_inner_le_norm (W p - H p) v).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
    change g.inner p (W p - H p) v ≤ epsilon * g.cV p v at hh
    rw [map_sub, sub_apply] at hh
    exact sub_le_iff_le_add'.mp hh
  have hle := intervalIntegral.integral_mono_on
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) hWI (hHI.add (hNI.const_mul epsilon))
    (fun theta _ => hpoint theta)
  rw [intervalIntegral.integral_add hHI (hNI.const_mul epsilon),
    intervalIntegral.integral_const_mul, uj] at hle
  exact hle
theorem tUl [CompactSpace M]
    {a b : ℝ} (F : bY 3 M (Icc a b)) {q : ℝ} (hq : q ∈ Icc a b)
    {gamma : yW (M := M)}
    (S : aAy (F.metric q) (F.connection q) gamma) :
    IntegrableOn (fun z => (F.connection q).aF (S.disk.map z) *
      abV (F.metric q) S.disk.map z / 2) n7 volume ∧
    aSJ F q * als (F.metric q) gamma / 2 ≤
      ∫ z in n7, (F.connection q).aF (S.disk.map z) *
        abV (F.metric q) S.disk.map z / 2 := by
  have hR : Qi (F.connection q).aF :=
    (F.atH q hq).continuous
  have hA := omG (F.metric q) S.cQf
  have hI : IntegrableOn (fun z => (F.connection q).aF (S.disk.map z) *
      abV (F.metric q) S.disk.map z / 2) n7 volume :=
    (IntegrableOn.continuousOn_mul
      (hR.comp_continuousOn S.cQf.continuousOn) hA
      (isCompact_closedBall (0 : aW) 1)).div_const 2
  have hbelow : BddBelow (range (F.connection q).aF) :=
    (isCompact_range hR).bddBelow
  have hmin (p : M) : aSJ F q ≤
      (F.connection q).aF p := csInf_le hbelow (mem_range_self p)
  have hle := integral_mono ((hA.const_mul (aSJ F q)).div_const 2) hI
    (fun z => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hmin (S.disk.map z)) (Real.sqrt_nonneg _)) (by norm_num))
  rw [integral_div, integral_const_mul] at hle
  change aSJ F q * S.disk.area / 2 ≤ _ at hle
  rw [S.k20] at hle
  exact ⟨hI, hle⟩
end PoincareMT.bSv
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT
def olS {M : Type u} [Qb M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) : Prop :=
  ∀ (gamma : yW (M := M)) (S : aAy g D gamma),
    Qk (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma) →
    (∀ x, jV (n := 3) (qo gamma) x ≠ 0) →
    Function.Injective (gamma : q9 → M) →
    ∀ H : (p : M) → Qf (𝓡 3) p,
      (∀ x, H (qo gamma x) = bSv.dzK D gamma x) →
      let Q := fun z => c9x D S.disk.map z -
        D.aF (S.disk.map z) * abV g S.disk.map z / 2
      let B := fun theta => g.inner (S.disk.map (Proofs.lT.lO theta))
        (H (S.disk.map (Proofs.lT.lO theta)))
        (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
          (Proofs.lT.lO theta) (Proofs.lT.lO theta))
      IntegrableOn Q n7 volume ∧
        Qq B volume (-Real.pi) Real.pi ∧
        2 * Real.pi ≤ (∫ z in n7, Q z) -
          ∫ theta in (-Real.pi)..Real.pi, B theta
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff Manifold Bundle BigOperators
namespace PoincareMT.aAy
open amO atB
variable {M : Type*} [Qb M] [T2Space M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
set_option maxHeartbeats 1600000 in
theorem ol7 (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {x : aW} (hx : ‖x‖ = 1) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let p := e.symm x
    let chart := chartAt lQ (S.disk.map x)
    let P := e ∘ awh p
    let H := chart ∘ S.disk.map ∘ P
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE)
      (r : ℝ) (m : ℕ) (Q : ℂ → Fin 3 → ℂ), 0 < r ∧
      let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
      MapsTo P K n7 ∧ MapsTo (S.disk.map ∘ P) K chart.source ∧
      ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (chart.symm y)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y b)) ∧
      (∀ z ∈ K, ∀ v : ℂ,
        gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
          bLu g S.disk.map (P z) *
            ‖Complex.I * awh p z‖ ^ 2 * ‖v‖ ^ 2) ∧
      (∀ z ∈ W, ahO (amD H) z =
        bfp DE H z (amD H z)) ∧
      ContinuousOn Q K ∧ ContDiffOn ℝ 1 Q W ∧
      (∀ z ∈ K, Q z ≠ 0) ∧
      (∀ z ∈ K, aEQ H r z = z ^ m • Q z) ∧
      MemLp (fun z => fderiv ℝ Q z 1) 2 (volume.restrict W) ∧
      MemLp (fun z => fderiv ℝ Q z Complex.I) 2 (volume.restrict W) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ w ∈ K,
        ‖Q z - Q w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  let f := S.disk.map
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let chart := chartAt lQ (f x)
  let G := chart ∘ f
  let P := e ∘ awh p
  let H := G ∘ P
  have hp : ‖p‖ = 1 := by
    change ‖orthonormalBasisOneI.repr.symm x‖ = 1
    rw [orthonormalBasisOneI.repr.symm.norm_map, hx]
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  have hxK : x ∈ n7 := by
    rw [n7, mem_closedBall_zero_iff, hx]
  obtain ⟨gE, DE, O, hO, xQ, hsource, hG, hGi, d7, heq⟩ :=
    k2h connection S.clj S.cQf S.harmonic hxK
  let xC : q9 := ⟨x, hx⟩
  obtain ⟨s, hs⟩ := dzI.2 (S.disk.reparameterization.map xC)
  have c9u : gamma (al7 s) = f x := by
    rw [hs, ← S.disk.aBy xC]
  have k2u : gamma (al7 s) ∈ chart.source := by
    rw [c9u]
    exact mem_chart_source lQ (f x)
  obtain ⟨j, U, J, sigma, V, hI, hc, hU, hcs, hsig, hV, yQ, z4,
      _hUtarg, k2v⟩ := olx gamma.continuous hinj hsmooth l7
        (f x) k2u
  have hcenter : G (e p) ∈ U := by
    change chart (f (e (e.symm x))) ∈ U
    rw [e.apply_symm_apply]
    simpa only [Function.comp_apply, c9u] using hcs
  obtain ⟨r, hr, a98, b0D, hHU, hH, hHi, aYL⟩ :=
    olt DE hO hp
      (by change e p ∈ O; simpa only [p, e.apply_symm_apply] using xQ)
      hG hGi heq hU hcenter
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have hPK : MapsTo P K n7 := fun _ hz => (a98 hz).1
  have fIW : UniqueDiffOn ℝ K := (bsY hr).2.2.1
  have ep5 (z : ℂ) (hz : z ∈ K) : f (P z) ∈ chart.source := hsource (a98 hz)
  have b94 (z : ℂ) (hz : z ∈ K) (v : ℂ) :
      gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
        bLu g f (P z) * ‖Complex.I * awh p z‖ ^ 2 * ‖v‖ ^ 2 :=
    h4j g gE (f x) S.cQf S.dmb
      (fIW z hz) hz (d5X p z) hPK (ep5 z hz)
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
      H (t : ℂ) ∈ (chart ∘ gamma ∘ al7) '' J := by
    have htK : (t : ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr ht, by simp⟩
    apply k2v _ (hHU htK)
    change chart.symm (chart (f (P (t : ℂ)))) ∈ range gamma
    rw [chart.left_inv (ep5 (t : ℂ) htK)]
    have hPt : ‖P (t : ℂ)‖ = 1 := by
      change ‖orthonormalBasisOneI.repr (awh p (t : ℂ))‖ = 1
      rw [orthonormalBasisOneI.repr.norm_map, fIU hp]
      simp
    exact ⟨S.disk.reparameterization.map ⟨P (t : ℂ), hPt⟩,
      (S.disk.aBy ⟨P (t : ℂ), hPt⟩).symm⟩
  have dzJ (z : ℂ) (hz : z ∈ K) : fderivWithin ℝ H K z = 0 ↔
      mfderivWithin (𝓡 2) (𝓡 3) f n7 (P z) = 0 :=
    ole (f x) S.cQf (fIW z hz) hz
      (d5X p z)
      (mul_ne_zero Complex.I_ne_zero (mul_ne_zero hp0 (Complex.exp_ne_zero _))) hPK (ep5 z hz)
  have hnot : ¬∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, fderivWithin ℝ H K z = 0 := by
    intro hzero
    obtain ⟨V0, hV0, bWj⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hzero
    have hball : ball (0 : ℂ) r ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hr)
    obtain ⟨δ, hδ, hall⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hV0 (inter_mem (k2B hp0) hball))
    let T := ball (0 : ℂ) δ ∩ {z | 0 < z.im}
    have hTK (z : ℂ) (hz : z ∈ T) : z ∈ K :=
      ⟨ball_subset_closedBall (hall hz.1).2.2, (show 0 < z.im from hz.2).le⟩
    have aGz (z : ℂ) (hz : z ∈ T) : fderivWithin ℝ H K z = 0 :=
      bWj ⟨(hall hz.1).1, (show 0 < z.im from hz.2).le⟩
    have hPT : P '' T ⊆ {y : aW | y ∈ n7 ∧
        mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 y = 0} := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hPK (hTK z hz), (dzJ z (hTK z hz)).mp (aGz z hz)⟩
    have h4M : InjOn P T := by
      intro z hz w hw hzw
      have hc := e.injective hzw
      have hh := congrArg (clk p) hc
      rw [(hall hz.1).2.1, (hall hw.1).2.1] at hh
      exact hh
    have hfinite : T.Finite := (S.jrR.subset hPT).of_finite_image h4M
    have hTop : IsOpen T := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
    have hzT : ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ T := by
      constructor
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      · simpa using half_pos hδ
    exact (infinite_of_mem_nhds (((δ / 2 : ℝ) : ℂ) * Complex.I) (hTop.mem_nhds hzT)) hfinite
  obtain ⟨d, m, Q, hd, hdr, hQc, hQi, bb6, xg, hQ1, hQI, aru⟩ :=
    tSu DE hr j hI hU hc hsig hV hH hHi hHU
      (fun y hy => (z4 y hy).1) yQ (fun y hy => (z4 y hy).2.1)
      (fun y hy => (z4 y hy).2.2) aPM k2w aYL hnot
  let Kd := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
  let Wd := ball (0 : ℂ) d ∩ {z | 0 < z.im}
  have hKd : Kd ⊆ K :=
    inter_subset_inter (closedBall_subset_closedBall hdr.le) Subset.rfl
  have hWd : Wd ⊆ ball (0 : ℂ) r ∩ {z | 0 < z.im} :=
    inter_subset_inter (ball_subset_ball hdr.le) Subset.rfl
  have hder (z : ℂ) (hz : z ∈ Kd) :
      fderivWithin ℝ H Kd z = fderivWithin ℝ H K z :=
    fderivWithin_subset hKd ((bsY hd).2.2.1 z hz)
      ((hH z (hKd hz)).differentiableWithinAt one_ne_zero)
  refine ⟨gE, DE, d, m, Q, hd, hPK.mono hKd Subset.rfl,
    (fun z hz => ep5 z (hKd hz)), hH.mono hKd, hHi.mono hWd,
    (fun z hz => d7 (P z) (a98 (hKd hz))), ?_,
    (fun z hz => aYL z (hWd hz)), hQc, hQi, bb6, ?_, hQ1, hQI, aru⟩
  · intro z hz v
    change gE.inner (H z) (fderivWithin ℝ H Kd z v) (fderivWithin ℝ H Kd z v) = _
    rw [hder z hz]
    exact b94 z (hKd hz) v
  · intro z hz
    change aTt (fderivWithin ℝ H Kd z 1) -
        Complex.I • aTt (fderivWithin ℝ H Kd z Complex.I) = _
    rw [hder z hz]
    exact xg z hz
theorem tSv (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {x : aW} (hx : ‖x‖ = 1) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let p := e.symm x
    let chart := chartAt lQ (S.disk.map x)
    let P := e ∘ awh p
    let H := chart ∘ S.disk.map ∘ P
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE)
      (r : ℝ) (m : ℕ) (Q : ℂ → Fin 3 → ℂ), 0 < r ∧
      let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
      MapsTo P K n7 ∧ MapsTo (S.disk.map ∘ P) K chart.source ∧
      ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (chart.symm y)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y b)) ∧
      (∀ z ∈ K, ∀ v : ℂ,
        gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
          bLu g S.disk.map (P z) *
            ‖Complex.I * awh p z‖ ^ 2 * ‖v‖ ^ 2) ∧
      (∀ z ∈ W, ahO (amD H) z =
        bfp DE H z (amD H z)) ∧
      ContinuousOn Q K ∧ ContDiffOn ℝ 1 Q W ∧
      (∀ z ∈ K, Q z ≠ 0) ∧
      (∀ z ∈ K, aEQ H r z = z ^ m • Q z) ∧
      MemLp (fun z => fderiv ℝ Q z 1) 2 (volume.restrict W) ∧
      MemLp (fun z => fderiv ℝ Q z Complex.I) 2 (volume.restrict W) := by
  obtain ⟨gE, DE, r, m, Q, hr, hP, hsrc, hH, hHi, hg, hn, heq,
      hQc, hQi, bb6, hf, h1, hI, _⟩ :=
    S.ol7 hinj hsmooth l7 hx
  exact ⟨gE, DE, r, m, Q, hr, hP, hsrc, hH, hHi, hg, hn, heq,
    hQc, hQi, bb6, hf, h1, hI⟩
end PoincareMT.aAy
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Complex
open scoped Topology ContDiff
namespace PoincareMT.ak2
private theorem olI (B : Finset ℂ) (m : ℂ → ℕ)
    {x : ℂ} (hx : x ∉ B) :
    Qw ℝ 1 (fun z : ℂ => ∑ a ∈ B, (m a : ℝ) * Real.log ‖z - a‖) x := by
  apply ContDiffAt.sum
  intro a ha
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr (fun h => hx (h.symm ▸ ha))
  have hsub : Qw ℝ 1 (fun z : ℂ => z - a) x := contDiffAt_id.sub contDiffAt_const
  exact contDiffAt_const.mul
    ((hsub.norm ℝ hxa).log (norm_ne_zero_iff.mpr hxa))
theorem tRs (B : Finset ℂ) (m : ℂ → ℕ)
    (lambda : ℂ → ℝ) (rho : ℂ → ℂ → ℝ) {U : Set ℂ} (hU : IsOpen U)
    (aaY : Qt ℝ 1 lambda U)
    (hpos : ∀ z ∈ U, z ∉ B → 0 < lambda z)
    (ajQ : ∀ a ∈ B, a ∈ U → Qw ℝ 1 (rho a) a ∧ 0 < rho a a ∧
      ∀ᶠ z in 𝓝 a, lambda z = ‖z - a‖ ^ (2 * m a) * rho a z) :
    ∃ u : ℂ → ℝ, Qt ℝ 1 u U ∧
      (∀ z ∈ U, z ∉ B →
        u z = Real.log (lambda z) / 2 - ∑ a ∈ B, (m a : ℝ) * Real.log ‖z - a‖) ∧
      ∀ a ∈ B, a ∈ U →
        u a = Real.log (rho a a) / 2 -
          ∑ b ∈ B.erase a, (m b : ℝ) * Real.log ‖a - b‖ := by
  classical
  let base := fun z => Real.log (lambda z) / 2 -
    ∑ a ∈ B, (m a : ℝ) * Real.log ‖z - a‖
  let u := fun z => if z ∈ B then Real.log (rho z z) / 2 -
    ∑ a ∈ B.erase z, (m a : ℝ) * Real.log ‖z - a‖ else base z
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x hxU
    apply ContDiffAt.contDiffWithinAt
    by_cases hxB : x ∈ B
    · obtain ⟨jD, mo, xg⟩ := ajQ x hxB hxU
      let germ := fun z => Real.log (rho x z) / 2 -
        ∑ a ∈ B.erase x, (m a : ℝ) * Real.log ‖z - a‖
      have hlocal : Qw ℝ 1 germ x :=
        ((jD.log mo.ne').div_const 2).sub
          (olI (B.erase x) m (by simp))
      apply hlocal.congr_of_eventuallyEq
      have iJ : ∀ᶠ z in 𝓝 x, z ∉ B.erase x :=
        (B.erase x).finite_toSet.isClosed.compl_mem_nhds (by simp)
      have tRw : ∀ᶠ z in 𝓝 x, 0 < rho x z :=
        jD.continuousAt.eventually (lt_mem_nhds mo)
      filter_upwards [iJ, xg, tRw] with z hz hf hp
      by_cases hzx : z = x
      · subst z
        simp only [u, if_pos hxB, germ]
      · have hzB : z ∉ B := fun h => hz (Finset.mem_erase.mpr ⟨hzx, h⟩)
        have hs : (∑ a ∈ B, (m a : ℝ) * Real.log ‖z - a‖) =
            (∑ a ∈ B.erase x, (m a : ℝ) * Real.log ‖z - a‖) +
              (m x : ℝ) * Real.log ‖z - x‖ :=
          (Finset.sum_erase_add B (fun a => (m a : ℝ) * Real.log ‖z - a‖) hxB).symm
        have hn : ‖z - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx)
        dsimp only [u]
        rw [if_neg hzB]
        dsimp only [base, germ]
        rw [hf, hs, Real.log_mul (pow_ne_zero _ hn) hp.ne', Real.log_pow]
        push_cast
        ring
    · have hbase : Qw ℝ 1 base x :=
        ((((aaY.contDiffAt (hU.mem_nhds hxU)).log (hpos x hxU hxB).ne').div_const 2).sub
          (olI B m hxB))
      apply hbase.congr_of_eventuallyEq
      filter_upwards [B.finite_toSet.isClosed.compl_mem_nhds hxB] with z hz
      exact if_neg hz
  · intro z _ hz
    exact if_neg hz
  · intro a ha _
    exact if_pos ha
end PoincareMT.ak2
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.atB
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem tQ3 (D : aO g)
    {f : aW → M}
    (hf : Qe (𝓡 2) (𝓡 3) ∞ f (Metric.ball (0 : aW) 1))
    (hb : Qe (𝓡 2) (𝓡 3) 1 f n7)
    (ai3 : ∀ z ∈ Metric.ball (0 : aW) 1, b91 D f z = 0)
    {x : aW} (hx : x ∈ Metric.ball (0 : aW) 1)
    (hzero : ∀ᶠ y in 𝓝 x, mfderiv (𝓡 2) (𝓡 3) f y = 0) :
    ∀ z ∈ Metric.ball (0 : aW) 1, mfderiv (𝓡 2) (𝓡 3) f z = 0 := by
  let A : Set aW := {z | ∀ᶠ y in 𝓝 z, mfderiv (𝓡 2) (𝓡 3) f y = 0}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hcl : closure A ∩ Metric.ball (0 : aW) 1 ⊆ A := by
    intro z hz
    by_contra hn
    have c9w := (olj D hf hb ai3 hz.2).resolve_left hn
    have hnot : ∀ᶠ y in 𝓝 z, y ∉ A := by
      filter_upwards [c9w] with y hy hyA
      have hdy : mfderiv (𝓡 2) (𝓡 3) f y = 0 :=
        mem_of_mem_nhds (s := {w : aW | mfderiv (𝓡 2) (𝓡 3) f w = 0}) hyA
      exact hn ((hy hdy) ▸ hyA)
    exact (mem_closure_iff_frequently.mp hz.1) hnot
  have hall := (convex_ball (0 : aW) 1).isPreconnected.subset_of_closure_inter_subset
    hA ⟨x, hx, hzero⟩ hcl
  intro z hz
  exact mem_of_mem_nhds (s := {w : aW | mfderiv (𝓡 2) (𝓡 3) f w = 0}) (hall hz)
theorem olC [T2Space M] (D : aO g)
    {N : ℕ} {e : M → Qa ℝ (Fin N)}
    (he : Qk (𝓡 3) (𝓡 N) ∞ e) (hei : Function.Injective e)
    {f : aW → M}
    (hf : Qe (𝓡 2) (𝓡 3) ∞ f (Metric.ball (0 : aW) 1))
    (hb : Qe (𝓡 2) (𝓡 3) 1 f n7)
    (ai3 : ∀ z ∈ Metric.ball (0 : aW) 1, b91 D f z = 0)
    {gamma : q9 → M} (kN : Function.Injective gamma)
    {beta : q9 → q9} (aam : Function.Surjective beta)
    (htrace : ∀ z : q9, f z = gamma (beta z))
    {x : aW} (hx : x ∈ Metric.ball (0 : aW) 1) :
    ¬∀ᶠ y in 𝓝 x, mfderiv (𝓡 2) (𝓡 3) f y = 0 := by
  intro hzero
  have hD := tQ3 D hf hb ai3 hx hzero
  have hG : Qt ℝ ∞ (e ∘ f) (Metric.ball (0 : aW) 1) :=
    (he.comp_contMDiffOn hf).contDiffOn
  have hDG (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) :
      fderiv ℝ (e ∘ f) z = 0 := by
    have hd := mfderiv_comp z ((he (f z)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, hD z hz, ContinuousLinearMap.comp_zero] at hd
    exact hd
  have h0 : (0 : aW) ∈ Metric.ball (0 : aW) 1 := Metric.mem_ball_self zero_lt_one
  have hconst : EqOn f (fun _ => f 0) (Metric.ball (0 : aW) 1) := by
    intro z hz
    apply hei
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball (0 : aW) 1).isPreconnected (hG.differentiableOn (by simp))
      (fun w hw => hDG w hw) hz h0
  have hclosed : EqOn f (fun _ => f 0) n7 :=
    hconst.of_subset_closure hb.continuousOn continuousOn_const Metric.ball_subset_closedBall (by
      rw [closure_ball (0 : aW) one_ne_zero]
      exact Subset.rfl)
  have hne : al7 0 ≠ al7 Real.pi := by
    intro hh
    have hc := congrArg (fun z : q9 => (z : aW) 0) hh
    norm_num [al7, Proofs.lT.lO] at hc
  obtain ⟨a, ha⟩ := aam (al7 0)
  obtain ⟨b, hb'⟩ := aam (al7 Real.pi)
  have agL (z : q9) : (z : aW) ∈ n7 := by
    simpa only [n7, mem_closedBall_zero_iff, z.property] using (le_refl (1 : ℝ))
  apply hne
  apply kN
  rw [← ha, ← hb', ← htrace a, ← htrace b, hclosed (agL a), hclosed (agL b)]
end PoincareMT.atB
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace PoincareMT.aqW
section Normed
variable {E : Type*} [Qo E] [Qx ℝ E]
noncomputable def aW4 (g : Qa ℝ (Fin 3) → E)
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v d : ℝ → Qa ℝ (Fin 3)) (s θ : ℝ) (i : Fin 2) : E :=
  r⁻¹ • (Proofs.lT.lO θ i •
      fderiv ℝ g (asZ r v0 v s θ) (v θ - v0) +
    Proofs.lT.aoc θ i •
      fderiv ℝ g (asZ r v0 v s θ) (d θ))
theorem k3q {g : Qa ℝ (Fin 3) → E}
    (r : ℝ) (v0 : Qa ℝ (Fin 3)) (v : ℝ → Qa ℝ (Fin 3))
    (s θ : ℝ) (hg : Qu ℝ g (asZ r v0 v s θ)) :
    Qp (fun q => g (asZ r v0 v q θ))
      (r⁻¹ • fderiv ℝ g (asZ r v0 v s θ) (v θ - v0)) s := by
  simpa only [Function.comp_def, map_smul] using
    hg.hasFDerivAt.comp_hasDerivAt s (onL r v0 v s θ)
end Normed
variable {E : Type*} [Qo E] [InnerProductSpace ℝ E]
theorem k3r (g : Qa ℝ (Fin 3) → E)
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v d : ℝ → Qa ℝ (Fin 3)) (s θ : ℝ) :
    (∑ i : Fin 2, ‖aW4 g r v0 v d s θ i‖ ^ 2) =
      (r⁻¹) ^ 2 *
        (‖fderiv ℝ g (asZ r v0 v s θ) (v θ - v0)‖ ^ 2 +
          ‖fderiv ℝ g (asZ r v0 v s θ) (d θ)‖ ^ 2) := by
  simp only [Fin.sum_univ_two, aW4, Proofs.lT.lO,
    Proofs.lT.aoc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right]
  calc
    _ = (r⁻¹) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
        (‖fderiv ℝ g (asZ r v0 v s θ) (v θ - v0)‖ ^ 2 +
          ‖fderiv ℝ g (asZ r v0 v s θ) (d θ)‖ ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
theorem jsB (g : Qa ℝ (Fin 3) → E)
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v d : ℝ → Qa ℝ (Fin 3)) (s θ : ℝ) {K : ℝ}
    (hg : ‖fderiv ℝ g (asZ r v0 v s θ)‖ ≤ K) :
    (∑ i : Fin 2, ‖aW4 g r v0 v d s θ i‖ ^ 2) ≤
      (r⁻¹) ^ 2 * K ^ 2 * (‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2) := by
  let A := fderiv ℝ g (asZ r v0 v s θ)
  have hbound (z : Qa ℝ (Fin 3)) : ‖A z‖ ^ 2 ≤ K ^ 2 * ‖z‖ ^ 2 := by
    have h := A.le_opNorm z |>.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg z))
    simpa only [← sq, mul_pow] using mul_self_le_mul_self (norm_nonneg (A z)) h
  rw [k3r]
  calc
    _ ≤ (r⁻¹) ^ 2 * (K ^ 2 * ‖v θ - v0‖ ^ 2 + K ^ 2 * ‖d θ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (hbound _) (hbound _)) (sq_nonneg _)
    _ = _ := by ring
end PoincareMT.aqW
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.aLT
set_option maxHeartbeats 1800000 in
theorem tXZ
    {gE : RiemannianMetric 3 (Qa ℝ (Fin 3))} (DE : aO gE)
    (x : aW) {R : ℝ} (hR : 0 < R)
    (X : atO (fun y : Qa ℝ (Fin 3) => y) (ball x (8 * R)))
    (hX : Qt ℝ ∞ X.value (ball x (8 * R)))
    (aaj : ∀ (k : Fin 3) (φ : 𝓢(aW, ℝ)), Qv φ →
      tsupport φ ⊆ ball x R →
      (∫ z in closedBall x (2 * R), ∑ i : Fin 2,
        fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (X.derivative i z) k) =
        ∫ z in closedBall x (2 * R), φ z * ∑ i : Fin 2,
          (ak2.ajw DE (X.value z)
            (X.derivative i z) (X.derivative i z)) k) :
    (∑ i : Fin 2, ak2.a5a DE X.value x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  have h28 : closedBall x (2 * R) ⊆ ball x (8 * R) :=
    closedBall_subset_ball (by linarith)
  have h18 : ball x R ⊆ ball x (8 * R) := ball_subset_ball (by linarith)
  have h12 : ball x R ⊆ closedBall x (2 * R) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hD (i : Fin 2) :
      (fun z => fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        =ᵐ[volume.restrict (closedBall x (2 * R))] X.derivative i := by
    apply ae_restrict_of_ae_restrict_of_subset h28
    exact jsE isOpen_ball X X.value
      (hX.of_le (by simp)) Filter.EventuallyEq.rfl i
  apply tX0 DE isOpen_ball X.value (hX.mono h18) _ (mem_ball_self hR)
  intro k φ hc hs
  let L (z : aW) := ∑ i : Fin 2,
    fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
      (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i)) k
  let Q (z : aW) := φ z * ∑ i : Fin 2,
    (ak2.ajw DE (X.value z)
      (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i))) k
  have hL0 (z : aW) (hz : z ∉ ball x R) : L z = 0 := by
    simp only [L, fderiv_of_notMem_tsupport ℝ (fun hm => hz (hs hm)),
      zero_apply, zero_mul, Finset.sum_const_zero]
  have hQ0 (z : aW) (hz : z ∉ ball x R) : Q z = 0 := by
    simp only [Q, image_eq_zero_of_notMem_tsupport (fun hm => hz (hs hm)), zero_mul]
  change (∫ z in ball x R, L z) = ∫ z in ball x R, Q z
  have hLc : (∫ z in ball x R, L z) = ∫ z in closedBall x (2 * R), L z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hL0,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hL0 z (fun hm => hz (h12 hm)))]
  have hQc : (∫ z in ball x R, Q z) = ∫ z in closedBall x (2 * R), Q z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hQ0,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hQ0 z (fun hm => hz (h12 hm)))]
  rw [hLc, hQc]
  calc
    _ = ∫ z in closedBall x (2 * R), ∑ i : Fin 2,
        fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (X.derivative i z) k := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hD] with z hz
      simp only [L, hz]
    _ = ∫ z in closedBall x (2 * R), φ z * ∑ i : Fin 2,
        (ak2.ajw DE (X.value z)
          (X.derivative i z) (X.derivative i z)) k := aaj k φ hc hs
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hD] with z hz
      simp only [Q, hz]
theorem tWX {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {N : ℕ} {g : RiemannianMetric 3 M} (D : aO g)
    (e : M → Qa ℝ (Fin N)) (he : Qk (𝓡 3) (𝓡 N) ∞ e)
    (cqH : Function.Injective e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    {U : Set aW} (hU : IsOpen U) (F : atO e U)
    (hmin : czI g F) (q : aW → M)
    (hqs : Qe (𝓡 2) (𝓡 3) ∞ q U)
    (hq : q =ᵐ[volume.restrict U] F.value) {x : aW} (hx : x ∈ U) :
    b91 D q x = 0 := by
  obtain ⟨R, ε, hR, hε, hRU, gE, DE, X, hX, _hXc, hsource, _hcap,
    d7, _hfields, aaj⟩ :=
    oob g e he cqH hinj hU F hmin q hqs.continuousOn hq hx
  have tX1 : Qt ℝ ∞ X.value (ball x (8 * R)) := by
    have hh := (contMDiffOn_extChartAt (I := 𝓡 3) (x := q x)).comp
      (hqs.mono (ball_subset_closedBall.trans hRU))
      (fun z hz => by simpa only [mem_preimage, extChartAt_source] using hsource z hz)
    exact hh.contDiffOn.congr (fun z _ => hX z)
  have hzero := tXZ DE x hR X tX1
    (fun k φ hc hs => (aaj k φ hc hs).2)
  let c := chartAt (Qa ℝ (Fin 3)) (q x)
  have bLc : X.value = c ∘ q := by
    funext z
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
      Function.comp_apply, id_eq, c] using hX z
  have aMg : ∀ᶠ y in 𝓝 (c (q x)), ∀ a b : Qa ℝ (Fin 3),
      gE.inner y a b = g.inner (c.symm y)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y a) (mfderiv (𝓡 3) (𝓡 3) c.symm y b) := by
    have hh := mem_of_superset (ball_mem_nhds _ hε) (fun y hy => (d7 y hy).2)
    simpa +instances only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq, c] using! hh
  have hsum : b91 D q x = mfderiv (𝓡 3) (𝓡 3) c.symm (c (q x))
      (∑ i : Fin 2, ak2.a5a DE X.value x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    rw [map_sum, olD]
    apply Finset.sum_congr rfl
    intro i _
    rw [bLc]
    exact ak2.k2l D DE (q x) hU hqs hx
      (mem_chart_source _ _) aMg _ _
  rw [hsum, hzero, map_zero]
end PoincareMT.aLT
end
end
section
noncomputable section
open Set Metric Filter Complex
open scoped Topology
universe u
namespace PoincareMT
private theorem t0i {N : ℕ}
    (Γ : q9 → Qa ℝ (Fin N))
    (hΓ : Qi Γ) (hinj : Function.Injective Γ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x y : q9, ‖Γ x - Γ y‖ < δ → dist x y < η := by
  let E := (hΓ.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let : CompactSpace (range Γ) := E.compactSpace
  have hu := CompactSpace.uniformContinuous_of_continuous E.symm.continuous
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu η hη
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have hdist : dist (E x) (E y) < δ := by
    change dist (Γ x) (Γ y) < δ
    rwa [dist_eq_norm]
  simpa only [Homeomorph.symm_apply_apply] using
    hd (a := E x) (b := E y) hdist
private theorem t0j (B : ℝ) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε < R ∧ 2 * Real.pi * B < η ^ 2 * Real.log (R / ε) := by
  let K := 2 * Real.pi * (max B 0 + 1) / η ^ 2 + 1
  have am1 : 0 < max B 0 + 1 := by linarith [le_max_right B 0]
  have hK : 0 < K := by dsimp only [K]; positivity
  let ε := R / Real.exp K
  have hε : 0 < ε := div_pos hR (Real.exp_pos _)
  have hεR : ε < R := (div_lt_self hR (Real.one_lt_exp_iff.mpr hK))
  have hratio : R / ε = Real.exp K := by dsimp only [ε]; field_simp
  have hprod : η ^ 2 * K = 2 * Real.pi * (max B 0 + 1) + η ^ 2 := by
    dsimp only [K]
    field_simp
  refine ⟨ε, hε, hεR, ?_⟩
  rw [hratio, Real.log_exp, hprod]
  nlinarith [le_max_left B 0, Real.pi_pos, sq_pos_of_pos hη]
private theorem oo4 (c : ℂ) (hc : c = I ∨ c = -I) :
    ∀ i j : Fin 3, i ≠ j → 1 ≤ ‖(![1, -1, c] : Fin 3 → ℂ) i - ![1, -1, c] j‖ := by
  rcases hc with rfl | rfl <;> intro i j hij <;> fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | norm_num [Complex.norm_def, Complex.normSq_apply]
private theorem t0k {M : Type u} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) {a b c : q9} (hF : F.Normalized a b c) :
    ∃ p : Fin 3 → q9, (∀ i j : Fin 3, i ≠ j → 1 ≤ dist (p i) (p j)) ∧
      ∀ i, F.parameter (p i) = (![a, b, c] : Fin 3 → q9) i := by
  let p : q9 := ⟨orthonormalBasisOneI.repr 1, by simp⟩
  let n : q9 := ⟨orthonormalBasisOneI.repr (-1), by simp⟩
  let ip : q9 := ⟨orthonormalBasisOneI.repr I, by simp⟩
  let im : q9 := ⟨orthonormalBasisOneI.repr (-I), by simp⟩
  change F.parameter p = a ∧ F.parameter n = b ∧
    (F.parameter ip = c ∨ F.parameter im = c) at hF
  obtain ⟨ha, hb, hc⟩ := hF
  rcases hc with hc | hc
  · refine ⟨![p, n, ip], ?_, ?_⟩
    · intro i j hij
      have hp (k : Fin 3) : ((![p, n, ip] : Fin 3 → q9) k : aW) =
          orthonormalBasisOneI.repr ((![1, -1, I] : Fin 3 → ℂ) k) := by fin_cases k <;> rfl
      rw [Subtype.dist_eq, hp i, hp j]
      rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
      exact oo4 I (Or.inl rfl) i j hij
    · intro i
      fin_cases i <;> assumption
  · refine ⟨![p, n, im], ?_, ?_⟩
    · intro i j hij
      have hp (k : Fin 3) : ((![p, n, im] : Fin 3 → q9) k : aW) =
          orthonormalBasisOneI.repr ((![1, -1, -I] : Fin 3 → ℂ) k) := by fin_cases k <;> rfl
      rw [Subtype.dist_eq, hp i, hp j]
      rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
      exact oo4 (-I) (Or.inr rfl) i j hij
    · intro i
      fin_cases i <;> assumption
set_option maxHeartbeats 1200000 in
theorem t0l
    {M : Type u} [Qb M] {N : ℕ} {ι : Type*}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : ι → awE e γ) (he : Qi e) (hγ : Qi γ)
    (fJs : Function.Injective (e ∘ γ))
    {a b c : q9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (b0E : ∀ i, (F i).Normalized a b c) (B : ℝ)
    (hB : ∀ i, ‖(F i).derivative 0‖ ^ 2 + ‖(F i).derivative 1‖ ^ 2 ≤ B) :
    Equicontinuous (fun i z => (F i).parameter z) := by
  intro z
  apply Metric.equicontinuousAt_iff_right.mpr
  intro η hη
  have hq : Function.Injective (![a, b, c] : Fin 3 → q9) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨δ, hδ, adh⟩ := t0m ![a, b, c] hq hη
  obtain ⟨ξ, hξ, yQ⟩ := t0i (e ∘ γ) (he.comp hγ) fJs hδ
  obtain ⟨ε, hε, hεR, hlog⟩ := t0j B (R := 1 / 4) (by norm_num) hξ
  have hε1 : ε ≤ 1 := by linarith
  have hdε := (js7 hε hε1).1
  obtain ⟨α, hα⟩ := dzI.2 z
  let U := al7 '' Ioo (α - cah ε) (α + cah ε)
  have hU : IsOpen U := jr4 _ isOpen_Ioo
  have hzU : z ∈ U := ⟨α, ⟨by linarith, by linarith⟩, hα⟩
  filter_upwards [hU.mem_nhds hzU] with y hy
  intro i
  obtain ⟨v, hv, rfl⟩ := hy
  let θ := α - Real.pi
  have hθ : θ + Real.pi = α := by dsimp only [θ]; ring
  have aed : 2 * Real.pi * (‖(F i).derivative 0‖ ^ 2 + ‖(F i).derivative 1‖ ^ 2) <
      ξ ^ 2 * Real.log ((1 / 4) / ε) :=
    (mul_le_mul_of_nonneg_left (hB i) (by positivity)).trans_lt hlog
  obtain ⟨r, hr, o8⟩ := t0c (F i) he hγ θ
    hε hεR (by norm_num : (1 / 4 : ℝ) ≤ 1) aed
  have hrpos : 0 < r := hε.trans_le hr.1
  have hr1 : r ≤ 1 := by linarith [hr.2]
  let d := cah r
  let s := fun t => al7 (θ + Real.pi + t)
  obtain ⟨hs, hsi, hleft, hright⟩ := t0n θ hrpos hr1
  have akF : 0 < d := (js7 hrpos hr1).1
  have hsub : cah ε ≤ d := t0o hr.1
  have j6 : dist ((F i).parameter (s (-d))) ((F i).parameter (s d)) < δ := by
    apply yQ
    change s (-d) = _ at hleft
    change s d = _ at hright
    rw [hleft, hright]
    exact (sq_lt_sq₀ (norm_nonneg _) hξ.le).mp o8
  obtain ⟨p, t0p, fJu⟩ := t0k (F i) (b0E i)
  have hdiam : ∀ x ∈ Icc (-d) d, ∀ y ∈ Icc (-d) d, dist (s x) (s y) < 1 := by
    intro x hx y hy
    have hx' := oo5 θ hrpos hr1 hx
    have hy' := oo5 θ hrpos hr1 hy
    have htri := dist_triangle (s x) (al7 (θ + Real.pi)) (s y)
    rw [dist_comm (al7 (θ + Real.pi)) (s y)] at htri
    change dist (s x) (al7 (θ + Real.pi)) ≤ r at hx'
    change dist (s y) (al7 (θ + Real.pi)) ≤ r at hy'
    linarith [hr.2]
  have hz : s 0 = z := by dsimp only [s]; rw [hθ, add_zero, hα]
  have hyv : s (v - α) = al7 v := by
    dsimp only [s]
    rw [hθ]
    congr 1
    ring
  have h0 : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, akF.le⟩
  have hv' : v - α ∈ Icc (-d) d := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hfinal := adh (F i).parameter (F i).cZG p t0p fJu s (-d) d
    (by linarith) hs.continuousOn hsi hdiam j6 0 h0 (v - α) hv'
  rwa [hz, hyv] at hfinal
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
variable {M : Type u} [Qb M] [Qc lQ M]
  {n : ℕ}
theorem k5Y
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (aam : ∀ i, Qh ℝ ∞ (beta i))
    (hbound : ∀ i x, |beta i x| ≤ 1) (L : List (Fin n)) (x : ℝ) (y : M) :
    ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (𝓡 3) ∞
      (fun p => bmA dQ beta L p x y) 0 := by
  have h : ContMDiffAt
      ((𝓘(ℝ, Fin n → ℝ)).prod ((𝓘(ℝ, ℝ)).prod (𝓡 3))) (𝓡 3) ∞
      (fun z : (Fin n → ℝ) × (ℝ × M) => bmA dQ beta L z.1 z.2.1 z.2.2)
      (0, x, y) :=
    (orZ dQ beta d aaV aam hbound L).contMDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_self hd, mem_univ (x, y)⟩)
  exact h.comp 0 (contMDiff_id.prodMk contMDiff_const).contMDiffAt
theorem t8A
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (L : List (Fin n)) (hL : L.Nodup) (j : Fin n) (hj : j ∈ L)
    (x : ℝ) (y : M) :
    jV (n := 3) (fun r => bmA dQ beta L (Pi.single j r) x y) 0 =
      beta j x • jV (n := 3) (fun r => dQ j (y, r)) 0 := by
  have w8 : Qn 𝓘(ℝ, ℝ) (𝓡 3) (fun r => dQ j (y, r)) 0 := by
    have h : ContMDiffAt ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ j) (y, 0) :=
      (aaV j).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ y, neg_neg_of_pos hd, hd⟩)
    exact (h.comp 0 (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt
      (by simp)
  have aiL : Qp (fun r : ℝ => beta j x * r) (beta j x) 0 := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (0 : ℝ)).const_mul (beta j x)
  have hchain := fJa
    (by simpa only [mul_zero] using w8) aiL
  have hfun : (fun r => bmA dQ beta L (Pi.single j r) x y) =
      (fun r => dQ j (y, r)) ∘ (fun r => beta j x * r) := by
    funext r
    exact t8c dQ beta hzero L hL j hj r x y
  rw [hfun]
  have hv : (jV (n := 3) (fun r => dQ j (y, r)) (beta j x * 0) : lQ) =
      jV (n := 3) (fun r => dQ j (y, r)) 0 :=
    congrArg (fun t => (jV (n := 3) (fun r => dQ j (y, r)) t : lQ))
      (mul_zero (beta j x))
  exact hchain.trans (congrArg (fun v : lQ => beta j x • v) hv)
variable [Qd (𝓡 3) ∞ M]
theorem t8B
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (aam : ∀ i, Qh ℝ ∞ (beta i))
    (hbound : ∀ i x, |beta i x| ≤ 1)
    (L : List (Fin n)) (hL : L.Nodup) (j : Fin n) (hj : j ∈ L)
    (x : ℝ) (y : M) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 3)
      (fun p => bmA dQ beta L p x y) 0 (Pi.single j 1) =
      beta j x • jV (n := 3) (fun r => dQ j (y, r)) 0 := by
  have hf := (k5Y dQ beta d hd aaV aam hbound L x y).mdifferentiableAt
    (by simp)
  have w8 := Proofs.M09.d6j
    (fun p => bmA dQ beta L p x y) 0 (Pi.single j 1) hf
  have af9 : (fun r : ℝ => (0 : Fin n → ℝ) + r • Pi.single j 1) =
      (fun r => (Pi.single j r : Fin n → ℝ)) := by
    funext r i
    by_cases hij : i = j <;> simp [hij]
  rw [show (fun r => bmA dQ beta L (0 + r • Pi.single j 1) x y) =
      (fun r => bmA dQ beta L (Pi.single j r) x y) from
        congrArg (fun line : ℝ → (Fin n → ℝ) =>
          fun r => bmA dQ beta L (line r) x y) af9] at w8
  exact w8.symm.trans (t8A dQ beta d hd aaV hzero L hL j hj x y)
theorem ose
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (aam : ∀ i, Qh ℝ ∞ (beta i))
    (hbound : ∀ i x, |beta i x| ≤ 1)
    (L : List (Fin n)) (hL : L.Nodup) (j : Fin n) (hj : j ∈ L)
    (x : ℝ) (y q : M) (hy : y ∈ (chartAt lQ q).source) :
    fderiv ℝ (fun p => (chartAt lQ q) (bmA dQ beta L p x y)) 0
      (Pi.single j 1) =
      beta j x • mfderiv (𝓡 3) (𝓡 3) (chartAt lQ q) y
        (jV (n := 3) (fun r => dQ j (y, r)) 0) := by
  have hf := (k5Y dQ beta d hd aaV aam hbound L x y).mdifferentiableAt
    (by simp)
  have hpoint : bmA dQ beta L 0 x y = y :=
    h6r dQ beta hzero L 0 x y (fun _ _ => rfl)
  have he : Qn (𝓡 3) (𝓡 3) (chartAt lQ q)
      (bmA dQ beta L 0 x y) := by
    rw [hpoint]
    exact mdifferentiableAt_atlas (chart_mem_atlas lQ q) hy
  have hchain := mfderiv_comp_apply (f := fun p => bmA dQ beta L p x y)
    (g := chartAt lQ q) 0 he hf (Pi.single j 1)
  have aPw := t8B dQ beta d hd aaV hzero aam hbound
    L hL j hj x y
  have lC := mfderiv_congr_point (I := 𝓡 3) (I' := 𝓡 3)
    (f := chartAt lQ q) hpoint
  simpa +instances only [mfderiv_eq_fderiv, Function.comp_def, aPw, lC, map_smul]
    using! hchain
end PoincareMT.aKP
end
end
section
noncomputable section
open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
variable {M : Type u} {n : ℕ}
theorem t8H
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ)
    (aam : ∀ i, Function.Periodic (beta i) c9)
    (L : List (Fin n)) (p : Fin n → ℝ) (c : ℝ → M)
    (hc : Function.Periodic c c9) :
    Function.Periodic (fun x => bmA dQ beta L p x (c x)) c9 := by
  intro x
  change bmA dQ beta L p (x + c9) (c (x + c9)) = _
  rw [hc x]
  exact t8d dQ beta aam L p (c x) x
variable [Qb M] [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {a b : ℝ} {J : Set ℝ}
theorem osf (F : bY 3 M (Icc a b))
    (C : bFj F J)
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (aam : ∀ i, Qh ℝ ∞ (beta i))
    (hbound : ∀ i x, |beta i x| ≤ 1) (L : List (Fin n)) :
    Qe 𝓘(ℝ, (Fin n → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => bmA dQ beta L z.1 z.2.1 (qo (C.loops z.2.2) z.2.1))
      (ball 0 d ×ˢ (univ ×ˢ J)) := by
  have hC : Qe 𝓘(ℝ, (Fin n → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z : (Fin n → ℝ) × (ℝ × ℝ) => qo (C.loops z.2.2) z.2.1)
      (ball 0 d ×ˢ (univ ×ˢ J)) :=
    C.aoa.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
  exact (orZ dQ beta d aaV aam hbound L).comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (contDiff_snd.fst.contMDiff.contMDiffOn.prodMk hC))
    (fun _ hz => ⟨hz.1, mem_univ _⟩)
set_option maxHeartbeats 600000 in
theorem t8w (F : bY 3 M (Icc a b))
    (C : bFj F J)
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (aam : ∀ i, Qh ℝ ∞ (beta i))
    (p8 : ∀ i, Function.Periodic (beta i) c9)
    (hbound : ∀ i x, |beta i x| ≤ 1) (L : List (Fin n)) :
    ∃ Gamma : (Fin n → ℝ) → ℝ → yW (M := M),
      (∀ p ∈ ball 0 d, ∀ q ∈ J, ∀ x,
        qo (Gamma p q) x =
          bmA dQ beta L p x (qo (C.loops q) x)) ∧
      Qe 𝓘(ℝ, (Fin n → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
        (fun z => qo (Gamma z.1 z.2.2) z.2.1)
        (ball 0 d ×ˢ (univ ×ˢ J)) ∧
      ∀ q ∈ J, ∀ x, qo (Gamma 0 q) x = qo (C.loops q) x := by
  classical
  let c (p : Fin n → ℝ) (q x : ℝ) :=
    bmA dQ beta L p x (qo (C.loops q) x)
  have hsmooth := osf F C dQ beta d aaV aam hbound L
  have aak (p : Fin n → ℝ) (q : ℝ) (hp : p ∈ ball 0 d) (hq : q ∈ J) :
      Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 (c p q) := by
    have hinj : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin n → ℝ) × (ℝ × ℝ)) ∞
        (fun x : ℝ => (p, x, q)) :=
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contMDiff
    have sO : Qe 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c p q) univ :=
      hsmooth.comp hinj.contMDiffOn (fun _ _ => ⟨hp, mem_univ _, hq⟩)
    exact (contMDiffOn_univ.mp sO).of_le (by simp)
  have hper (p : Fin n → ℝ) (q : ℝ) : Function.Periodic (c p q) c9 :=
    t8H dQ beta p8 L p _
      (Proofs.lT.bEE (C.loops q))
  let Gamma (p : Fin n → ℝ) (q : ℝ) : yW (M := M) :=
    if h : p ∈ ball 0 d ∧ q ∈ J then jt9 (c p q) (aak p q h.1 h.2) (hper p q)
    else C.loops q
  have hvalue (p : Fin n → ℝ) (hp : p ∈ ball 0 d) (q : ℝ) (hq : q ∈ J) (x : ℝ) :
      qo (Gamma p q) x = c p q x := by
    dsimp only [Gamma]
    rw [dif_pos (show p ∈ ball 0 d ∧ q ∈ J from ⟨hp, hq⟩)]
    exact k5Z _ _ _ x
  refine ⟨Gamma, hvalue, ?_, ?_⟩
  · exact hsmooth.congr (fun z hz => hvalue z.1 hz.1 z.2.2 hz.2.2 z.2.1)
  · intro q hq x
    rw [hvalue 0 (mem_ball_self hd) q hq x]
    exact h6r dQ beta hzero L 0 x _ (fun _ _ => rfl)
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
open Proofs.lT
theorem tCM
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Icc a b))
    (hcompact : IsCompact (univ : Set M))
    {Gamma : C(abk, yW (M := M))} {zeta : ℝ}
    (A : cGY F Gamma zeta) {circumference : ℝ}
    (P : oY.ac5 F circumference) :
    let c0 : abk → ℝ → ℝ → P.charts.Point :=
      fun z x _ => aOo P (qo (A.family z)) x
    ∃ nu0 V0 B0 m R0 : ℝ,
      0 < nu0 ∧ 0 ≤ V0 ∧ 0 ≤ B0 ∧ 0 < m ∧ 0 ≤ R0 ∧
        ∀ z x,
          nu0 ≤ oc P.flow (c0 z) a x ∧
          oc P.flow (c0 z) a x ≤ V0 ∧
          |deriv (oc P.flow (c0 z) a) x| ≤ B0 ∧
          m ≤ aoD P (c0 z) a x ∧
          bml P (c0 z) 1 a x ≤ R0 := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let z0 : abk := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
  let : Nonempty M := ⟨qo (A.family z0) 0⟩
  let kWX : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := kWX.compactSpace
  let gamma : abk → ℝ → P.charts.Point :=
    fun z => aOo P (qo (A.family z))
  let c0 : abk → ℝ → ℝ → P.charts.Point := fun z x _ => gamma z x
  let kappa := circumference / c9
  have aaS : 0 < kappa := div_pos P.circle.positive Real.two_pi_pos
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have kN (z : abk) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (3 + 1)) ∞ (gamma z) :=
    jo7 P le_rfl (A.dOn z)
  have ajq (z : abk) (x : ℝ) :
      jV (n := 3 + 1) (gamma z) x ≠ 0 :=
    c8W P (kWW P
      ((A.dOn z).mdifferentiable (by simp)) a) x
  obtain ⟨N, e, he, kWY, kWZ⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 (3 + 1)) (M := P.charts.Point)
  obtain ⟨U, rho, hU, heU, jD, bEJ, _hmin, _hunique⟩ :=
    czj e kWY he kWZ
  let W := EuclideanSpace ℝ (Fin N)
  let f : abk → ℝ → W := fun z x => e (gamma z x)
  let p : abk → ℝ → W := fun z => deriv (f z)
  let q : abk → ℝ → W := fun z => deriv (p z)
  let v : abk → ℝ → ℝ := fun z => oc P.flow (c0 z) a
  obtain ⟨hf0, hf1, hf2⟩ := oem F hcompact A P he
  have hf (z : abk) : ContDiff ℝ 2 (f z) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp
      ((kN z).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))).contDiff
  have hfd (z : abk) (x : ℝ) : HasDerivAt (f z) (p z x) x :=
    ((hf z).differentiable (by norm_num) x).hasDerivAt
  have hpd (z : abk) (x : ℝ) : HasDerivAt (p z) (q z x) x :=
    (((hf z).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have cZk (z : abk) (x : ℝ) : kappa ≤ v z x := by
    change kappa ≤ oc P.flow
      (fun y _ => aOo P (qo (A.family z)) y) a x
    rw [kWU P ((A.dOn z).mdifferentiableAt (by simp))]
    calc
      kappa = Real.sqrt (kappa ^ 2) := (Real.sqrt_sq aaS.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by
        dsimp only [kappa]
        linarith [sq_nonneg (oc F
          (fun y _ => qo (A.family z) y) a x)])
  have alA (z : abk) (x : ℝ) : 0 < v z x := aaS.trans_le (cZk z x)
  have hpush (z : abk) (x : ℝ) : p z x =
      (mfderiv (𝓡 (3 + 1)) 𝓘(ℝ, W) e (gamma z x)
        (jV (n := 3 + 1) (gamma z) x) : W) := by
    have hchain : fderiv ℝ (f z) x =
        (mfderiv (𝓡 (3 + 1)) 𝓘(ℝ, W) e (gamma z x)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (3 + 1)) (gamma z) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((kN z).mdifferentiableAt (by simp))
    exact congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain
  have hleft := (boq he hU heU jD bEJ).2.2
  have aqe (z : abk) (x : ℝ) :
      mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho (f z x) (p z x) =
        jV (n := 3 + 1) (gamma z) x := by
    dsimp only [f]
    rw [hpush]
    exact hleft (gamma z x) (jV (n := 3 + 1) (gamma z) x)
  let O : Set (W × W) := U ×ˢ univ
  have hO : IsOpen O := hU.prod isOpen_univ
  let B : W × W → ℝ := fun z => (P.flow.metric a).inner (rho z.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho z.1 z.2)
    (mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho z.1 z.2)
  have d7 := (cG1 P.flow hU jD
    (f := fun _ => 0) contMDiff_const).1
  have hB : ContDiffOn ℝ ∞ B O :=
    d7.comp (s := O)
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨⟨ha, hz.1⟩, hz.2⟩)
  have fcB (z : abk) (x : ℝ) : B (f z x, p z x) =
      (P.flow.metric a).inner (gamma z x)
        (jV (n := 3 + 1) (gamma z) x)
        (jV (n := 3 + 1) (gamma z) x) := by
    dsimp only [B, f]
    rw [hpush]
    erw [hleft (gamma z x) (jV (n := 3 + 1) (gamma z) x), bEJ (gamma z x)]
  have am1 (z : abk) (x : ℝ) : 0 < B (f z x, p z x) := by
    rw [fcB]
    exact (P.flow.metric a).pos _ _ (ajq z x)
  have bvh (z : abk) (x : ℝ) : v z x = Real.sqrt (B (f z x, p z x)) := by
    rw [fcB]
    rfl
  let input : abk × ℝ → W × W := fun z => (f z.1 z.2, p z.1 z.2)
  have anc : Continuous input := hf0.prodMk hf1
  have hmem (z : abk × ℝ) : input z ∈ O :=
    ⟨heU (mem_range_self _), mem_univ _⟩
  have hvc : Continuous (fun z : abk × ℝ => v z.1 z.2) :=
    (Real.continuous_sqrt.comp (hB.continuousOn.comp_continuous
      (f := input) anc hmem)).congr (fun z => (bvh z.1 z.2).symm)
  have hDB : ContinuousOn (fderiv ℝ B) O :=
    hB.continuousOn_fderiv_of_isOpen hO (by simp)
  let g : abk → ℝ → ℝ := fun z x =>
    fderiv ℝ B (f z x, p z x) (p z x, q z x) / (2 * v z x)
  have hgc : Continuous (fun z : abk × ℝ => g z.1 z.2) :=
    ((hDB.comp_continuous (f := input) anc hmem).clm_apply (hf1.prodMk hf2)).div
      (continuous_const.mul hvc) (fun z => mul_ne_zero (by norm_num) (alA z.1 z.2).ne')
  have hgd (z : abk) (x : ℝ) : HasDerivAt (v z) (g z x) x := by
    have hd := ((hB.contDiffAt (hO.mem_nhds (hmem (z, x)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x ((hfd z x).prodMk (hpd z x))
    have hs : HasDerivAt (v z)
        (fderiv ℝ B (f z x, p z x) (p z x, q z x) /
          (2 * Real.sqrt (B (f z x, p z x)))) x :=
      (hd.sqrt (am1 z x).ne').congr_of_eventuallyEq
        (Eventually.of_forall (bvh z))
    simpa only [g, bvh z x] using hs
  let Omega : Set (W × W) :=
    {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho z.1 z.2 ≠ 0}
  let alpha := fun z : W × W => awC P.flow rho a z.1 z.2
  let beta := fun z : W × W => aHn P.flow e rho a z.1 z.2
  let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
    (fderiv ℝ alpha z).comp (ContinuousLinearMap.inr ℝ W W)
  let eta := fun z : W × W => fderiv ℝ alpha z (z.2, 0) / 2
  let C : W × W → W →L[ℝ] W :=
    fun z => alpha z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
  let d : W × W → W := fun z => beta z + eta z • z.2
  obtain ⟨_hLam, _hEta, hC, hd, oA⟩ :=
    gq4 P.flow he hU heU jD bEJ ha
  let D : Set ((W × W) × W) := {z | z.1 ∈ Omega}
  let aZz : (W × W) × W → W := fun z => C z.1 z.2 + d z.1
  let Q : (W × W) × W → ℝ := fun z => B (z.1.1, aZz z)
  have tCN : ContinuousOn aZz D :=
    ((hC.comp continuous_fst.continuousOn (fun _ hz => hz)).clm_apply
      continuousOn_snd).add (hd.comp continuous_fst.continuousOn (fun _ hz => hz))
  have hQ : ContinuousOn Q D :=
    hB.continuousOn.comp (continuousOn_fst.fst.prodMk tCN)
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have anG (z : abk) (x : ℝ) : (f z x, p z x) ∈ Omega := by
    refine ⟨heU (mem_range_self _), ?_⟩
    rw [aqe]
    exact ajq z x
  have nT (z : abk) (x : ℝ) : f z x = e (rho (f z x)) := by
    dsimp only [f]
    rw [bEJ]
  let k : abk → ℝ → ℝ := fun z x => Q ((f z x, p z x), q z x)
  have hkc : Continuous (fun z : abk × ℝ => k z.1 z.2) :=
    hQ.comp_continuous ((hf0.prodMk hf1).prodMk hf2) (fun z => anG z.1 z.2)
  have gq5 (z : abk) (x : ℝ) :
      k z x = abB P.flow (c0 z) a x := by
    have kq := (oA (f z) (hf z) (anG z) (nT z) x).2
    have wL : mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho (f z x)
        (mfderiv (𝓡 (3 + 1)) 𝓘(ℝ, W) e (rho (f z x))
          (adK P.flow (fun y (_ : ℝ) => rho (f z y)) a x)) =
        adK P.flow (fun y (_ : ℝ) => rho (f z y)) a x := by
      let jo8 : W → W →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
        fun w => mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho w
      have heq : jo8 (f z x) = jo8 (e (rho (f z x))) :=
        congrArg jo8 (nT z x)
      change jo8 (f z x) _ = _
      rw [heq]
      exact hleft (rho (f z x))
        (adK P.flow (fun y (_ : ℝ) => rho (f z y)) a x)
    change (P.flow.metric a).inner (rho (f z x))
      (mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho (f z x)
        (C (f z x, p z x) (q z x) + d (f z x, p z x)))
      (mfderiv 𝓘(ℝ, W) (𝓡 (3 + 1)) rho (f z x)
        (C (f z x, p z x) (q z x) + d (f z x, p z x))) = _
    rw [← kq, wL]
    change abB P.flow (fun y (_ : ℝ) => rho (f z y)) a x = _
    rw [show (fun y (_ : ℝ) => rho (f z y)) = c0 z from
      funext (fun y => funext (fun _ => bEJ (gamma z y)))]
  have hfper (z : abk) : Function.Periodic (f z) c9 :=
    fun x => congrArg e (jo9 P (bEE (A.family z)) x)
  have d48 (z : abk) : Function.Periodic (p z) c9 :=
    (hfper z).a2J ((hf z).differentiable (by norm_num))
  have b9K (z : abk) : Function.Periodic (q z) c9 :=
    (d48 z).a2J (((hf z).deriv' (n := 1)).differentiable (by norm_num))
  have cPQ (z : abk) : Function.Periodic (v z) c9 := by
    intro x
    rw [bvh z (x + c9), bvh z x, hfper z x, d48 z x]
  have jpa (z : abk) : Function.Periodic (g z) c9 := by
    have h := (cPQ z).a2J (fun x => (hgd z x).differentiableAt)
    rwa [show deriv (v z) = g z from funext (fun x => (hgd z x).deriv)] at h
  have tCO (z : abk) : Function.Periodic (k z) c9 := by
    intro x
    dsimp only [k]
    rw [hfper z x, d48 z x, b9K z x]
  have bound (w : abk → ℝ → ℝ)
      (hw : Continuous (fun z : abk × ℝ => w z.1 z.2))
      (hper : ∀ z, Function.Periodic (w z) c9) :
      ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ z x, w z x ≤ B0 := by
    obtain ⟨B0, hB0⟩ := (isCompact_univ.prod (isCompact_Icc :
      IsCompact (Icc (0 : ℝ) c9))).bddAbove_image hw.continuousOn
    refine ⟨max 0 B0, le_max_left _ _, ?_⟩
    intro z x
    obtain ⟨y, hy, hxy⟩ := (hper z).exists_mem_Ico₀ Real.two_pi_pos x
    rw [hxy]
    exact (hB0 ⟨(z, y), ⟨mem_univ _, Ico_subset_Icc_self hy⟩, rfl⟩).trans
      (le_max_right _ _)
  obtain ⟨Bv, _hBv, hBv⟩ := bound v hvc cPQ
  obtain ⟨Bg, hBg, tCP⟩ := bound (fun z x => |g z x|) hgc.abs
    (fun z x => congrArg abs (jpa z x))
  obtain ⟨Q0, _hQ0, jpb⟩ := bound k hkc tCO
  let V0 := max 1 Bv
  have hV0 : 0 < V0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have jpc (z : abk) (x : ℝ) : v z x ≤ V0 :=
    (hBv z x).trans (le_max_right _ _)
  let m := kappa / V0
  have hm : 0 < m := div_pos aaS hV0
  have hslope (z : abk) (x : ℝ) : aoD P (c0 z) a x = kappa / v z x := by
    let phi : ℝ → ℝ := fun y => circumference * y / c9
    have jw : Differentiable ℝ phi :=
      ((differentiable_const circumference).mul differentiable_id).div_const _
    have c7M : HasDerivAt phi kappa x := by
      simpa +instances only [phi, kappa, mul_one] using!
        ((hasDerivAt_id x).const_mul circumference).div_const c9
    rw [jo6 P
      ((kN z).mdifferentiable (by simp)) jw (fun _ => rfl), c7M.deriv]
  have kW0 (z : abk) (x : ℝ) : m ≤ aoD P (c0 z) a x := by
    rw [hslope]
    exact div_le_div_of_nonneg_left aaS.le (alA z x) (jpc z x)
  let R0 := Real.sqrt (Q0 + 1) / m
  have hR0 : 0 ≤ R0 := div_nonneg (Real.sqrt_nonneg _) hm.le
  refine ⟨kappa, V0, Bg, m, R0, aaS, hV0.le, hBg, hm, hR0, ?_⟩
  intro z x
  refine ⟨cZk z x, jpc z x, ?_, kW0 z x, ?_⟩
  · rw [(hgd z x).deriv]
    exact tCP z x
  · have hnum : ati P.flow (c0 z) 1 a x ≤ Real.sqrt (Q0 + 1) := by
      change Real.sqrt (abB P.flow (c0 z) a x + 1 ^ 2) ≤ _
      rw [one_pow, ← gq5]
      exact Real.sqrt_le_sqrt (add_le_add (jpb z x) le_rfl)
    have hu : 0 < aoD P (c0 z) a x := hm.trans_le (kW0 z x)
    exact (div_le_div_of_nonneg_right hnum hu.le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hm (kW0 z x))
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT
open oY
variable {n : Nat} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa Real (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : Real}
theorem tNz
    (F : bY n M (Icc a b)) (c : Real → Real → M)
    (hc : aeE F c) {K : Real} (hK : 0 ≤ K)
    (af6 : awg F K K K)
    (bFf : ∀ t ∈ Icc a b, ∀ p : M,
      ∀ v : Fin 5 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric t).cV p (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).wX p v| ≤ K)
    (aZC : ∀ t ∈ Icc a b, ∀ p : M,
      ∀ v : Fin 4 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric t).cV p (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) p v| ≤ K)
    {s T : Real} (hs : a ≤ s) (hsT : s < T) (hT : T ≤ b)
    (eLP : T - s ≤ 1)
    (bdD : ∀ t ∈ Ioo s T, ∀ x,
      abB F c t x ≤ 2 / (t - s)) :
    let B := (272 + 17 * aPK K K K) * (114 + 10 * K) +
      2048 + 992 * K + 160000 * K ^ 2
    ∀ alpha beta : Real, alpha ≤ beta →
      |abB F c T beta - abB F c T alpha| ≤
        (4 * Real.sqrt B / ((T - s) * Real.sqrt (T - s))) *
          akH F c T alpha beta := by
  let u := T - s
  let C0 := aPK K K K
  let B := (272 + 17 * C0) * (114 + 10 * K) + 2048 + 992 * K + 160000 * K ^ 2
  let l := s + 3 * u / 4
  let czA := s + u / 4
  let R := 8 / u
  let lam := 1 + (14 * R + 10 * K + 1) * u
  let D0 := 4 * R ^ 2 + C0 * (2 * R + 1)
  let G := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
  have hu : 0 < u := sub_pos.mpr hsT
  have hu1 : u ≤ 1 := eLP
  have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu.le, hu1]
  have hu3 : u ^ 3 ≤ 1 := by
    calc
      u ^ 3 = u ^ 2 * u := by ring
      _ ≤ 1 * 1 := mul_le_mul hu2 hu1 hu.le zero_le_one
      _ = 1 := mul_one 1
  have hC0 : 0 ≤ C0 := by dsimp only [C0, aPK]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have aq3 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hsa : s < czA := by dsimp only [czA]; linarith only [hu]
  have k0X : czA < T := by dsimp only [czA, u]; linarith only [hsT]
  have hlT : l < T := by dsimp only [l, u]; linarith only [hsT]
  have hsl : s < l := by dsimp only [l]; linarith only [hu]
  have hsub : Icc czA T ⊆ Icc a b := fun t ht =>
    ⟨hs.trans (hsa.le.trans ht.1), ht.2.trans hT⟩
  let F' := bkh F czA T hsub k0X
  have hc' : aeE F' c :=
    bLl (gqP.mpr hc) czA T hsub k0X
  have bl8 (t : Real) (ht : t ∈ Ioo czA T) (x : Real) :
      abB F' c t x ≤ R := by
    have ht' : t ∈ Ioo s T := ⟨hsa.trans ht.1, ht.2⟩
    have hden : u / 4 ≤ t - s := by dsimp only [czA] at ht; linarith only [ht.1]
    change abB F c t x ≤ R
    calc
      _ ≤ 2 / (t - s) := bdD t ht' x
      _ ≤ 2 / (u / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = R := by dsimp only [R]; ring
  have ojM : lam ≤ 114 + 10 * K := by
    have heq : lam = 113 + (10 * K + 1) * u := by
      dsimp only [lam, R]
      field_simp
      ring
    rw [heq]
    have h := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 10 * K + 1 by positivity)
    linarith only [h]
  have hD0 : D0 ≤ (256 + 17 * C0) / u ^ 2 := by
    apply (le_div_iff₀ (pow_pos hu 2)).mpr
    have heq : D0 * u ^ 2 = 256 + C0 * (16 * u + u ^ 2) := by
      dsimp only [D0, R]
      field_simp
      ring
    rw [heq]
    have am5 : 16 * u + u ^ 2 ≤ 17 := by linarith only [hu1, hu2]
    have h := mul_le_mul_of_nonneg_left am5 hC0
    linarith only [h]
  have hG : u * G ≤ (2048 + 992 * K + 160000 * K ^ 2) / u ^ 2 := by
    apply (le_div_iff₀ (pow_pos hu 2)).mpr
    have heq : u * G * u ^ 2 = 2048 + 896 * K * u + 96 * K * u ^ 2 +
        K ^ 2 * (135424 * u + 23552 * u ^ 2 + 1024 * u ^ 3) := by
      dsimp only [G, R]
      field_simp
      ring
    rw [heq]
    have fO := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 896 * K by positivity)
    have kJ := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 96 * K by positivity)
    have am5 : 135424 * u + 23552 * u ^ 2 + 1024 * u ^ 3 ≤ 160000 := by
      linarith only [hu1, hu2, hu3]
    have apq := mul_le_mul_of_nonneg_left am5 (sq_nonneg K)
    linarith only [fO, kJ, apq]
  have hq1 (t : Real) (ht : t ∈ Ioo l T) (x : Real) :
      aiN F c 1 t x ≤ B / u ^ 2 := by
    have fdh : czA < t := by dsimp only [czA, l] at *; linarith only [ht.1, hu]
    have aoM : u / 2 ≤ t - czA := by
      dsimp only [czA, l] at *
      linarith only [ht.1]
    have gsn : t - czA ≤ u := by
      dsimp only [czA, u]
      linarith only [ht.2, hsT]
    have z8 := gq7 F' c hc' hK hR
      (dlF af6 czA T hsub k0X)
      (fun r hr p v hv => bFf r (hsub hr) p v hv)
      (fun r hr p v hv => aZC r (hsub hr) p v hv)
      bl8 hu.le x t ⟨fdh, ht.2⟩ gsn
    change aiN F c 1 t x ≤
      lam * R / (t - czA) + (u * G + lam * D0) at z8
    have hterm : lam * R / (t - czA) ≤ 16 * (114 + 10 * K) / u ^ 2 := by
      calc
        _ ≤ lam * R / (u / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg aq3 hR) (by positivity) aoM
        _ = 16 * lam / u ^ 2 := by dsimp only [R]; field_simp; ring
        _ ≤ 16 * (114 + 10 * K) / u ^ 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ojM (by norm_num)) (sq_nonneg u)
    have ojN : lam * D0 ≤ (114 + 10 * K) * (256 + 17 * C0) / u ^ 2 := by
      calc
        _ ≤ lam * ((256 + 17 * C0) / u ^ 2) := mul_le_mul_of_nonneg_left hD0 aq3
        _ ≤ (114 + 10 * K) * ((256 + 17 * C0) / u ^ 2) :=
          mul_le_mul_of_nonneg_right ojM (by positivity)
        _ = _ := by ring
    calc
      _ ≤ lam * R / (t - czA) + (u * G + lam * D0) := z8
      _ ≤ 16 * (114 + 10 * K) / u ^ 2 +
          ((2048 + 992 * K + 160000 * K ^ 2) / u ^ 2 +
            (114 + 10 * K) * (256 + 17 * C0) / u ^ 2) :=
        add_le_add hterm (add_le_add hG ojN)
      _ = B / u ^ 2 := by dsimp only [B]; ring
  let C := 4 * Real.sqrt B / (u * Real.sqrt u)
  have hderiv (t : Real) (ht : t ∈ Ioo l T) (x : Real) :
      |deriv (abB F c t) x| ≤ C * oc F c t x := by
    have ht' : t ∈ Ioo a b := ⟨hs.trans_lt (hsl.trans ht.1), ht.2.trans_le hT⟩
    have bdF := Ioo_subset_Icc_self ht'
    have hv : 0 < oc F c t x := aDl F c hc bdF x
    have hden : u / 2 ≤ t - s := by dsimp only [l] at ht; linarith only [ht.1, hu]
    have hq0 : abB F c t x ≤ 4 / u := by
      calc
        _ ≤ 2 / (t - s) := bdD t ⟨hsl.trans ht.1, ht.2⟩ x
        _ ≤ 2 / (u / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = 4 / u := by ring
    have hk : ah2 F c t x ≤ 2 / Real.sqrt u := by
      change Real.sqrt (abB F c t x) ≤ 2 / Real.sqrt u
      have h := Real.sqrt_le_sqrt hq0
      simpa only [Real.sqrt_div (by norm_num : (0 : Real) ≤ 4),
        show Real.sqrt 4 = 2 from by norm_num] using h
    have hj : (F.metric t).cV (c x t) (abb F c 1 t x) ≤
        Real.sqrt B / u := by
      change Real.sqrt (aiN F c 1 t x) ≤ Real.sqrt B / u
      have h := Real.sqrt_le_sqrt (hq1 t ht x)
      simpa only [Real.sqrt_div hB, Real.sqrt_sq hu.le] using h
    let H := abb F c 0 t x
    let J := abb F c 1 t x
    have afn : ab4 F c t (abB F c t) x =
        2 * (F.metric t).inner (c x t) H J := by
      have czg := u9.bsO F c hc 0
      have h := cPY F c hc
        (fun z => abb F c 0 z.2 z.1)
        (fun z => abb F c 0 z.2 z.1) czg czg ht' x
      change ab4 F c t (abB F c t) x =
        (F.metric t).inner (c x t) J H + (F.metric t).inner (c x t) H J at h
      rw [(F.metric t).symm (c x t) J H] at h
      linarith only [h]
    have hdx : oc F c t x * ab4 F c t (abB F c t) x =
        deriv (abB F c t) x := by
      unfold ab4
      rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    have hn (Z : TangentSpace (𝓡 n) (c x t)) : ‖Z‖ = (F.metric t).cV (c x t) Z := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    have hpair : |(F.metric t).inner (c x t) H J| ≤
        ah2 F c t x * (F.metric t).cV (c x t) J := by
      change |inner Real H J| ≤ _
      have hHN : (F.metric t).cV (c x t) H = ah2 F c t x := rfl
      simpa only [hn, hHN] using abs_real_inner_le_norm H J
    rw [← hdx, afn, abs_mul, abs_of_pos hv, abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)]
    calc
      _ ≤ oc F c t x * (2 *
          (ah2 F c t x * (F.metric t).cV (c x t) J)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair (by norm_num)) hv.le
      _ ≤ oc F c t x * (2 * ((2 / Real.sqrt u) * (Real.sqrt B / u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hk hj (Real.sqrt_nonneg _) (by positivity)) (by norm_num)) hv.le
      _ = C * oc F c t x := by dsimp only [C]; field_simp; ring
  change ∀ alpha beta : Real, alpha ≤ beta →
    |abB F c T beta - abB F c T alpha| ≤
      C * akH F c T alpha beta
  intro alpha beta hab
  have hinter (t : Real) (ht : t ∈ Ioo l T) :
      |abB F c t beta - abB F c t alpha| ≤
        C * akH F c t alpha beta := by
    have ht' : t ∈ Ioo a b := ⟨hs.trans_lt (hsl.trans ht.1), ht.2.trans_le hT⟩
    have hq : ContDiff Real ∞ (abB F c t) :=
      (cG9 F c hc).comp_contDiff
        (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht'⟩)
    have hv : Continuous (oc F c t) :=
      (bdE F c hc).comp_continuous
        (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, Ioo_subset_Icc_self ht'⟩)
    have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab hq.continuous.continuousOn
      (hq.differentiable (by simp)).differentiableOn
      (Eventually.of_forall fun x _ => by simpa only [Real.norm_eq_abs] using hderiv t ht x)
      ((hv.intervalIntegrable alpha beta).const_mul C)
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul, akH] using h
  have bZu (x : Real) :
      ContinuousOn (fun t => abB F c t x) (Icc a b) :=
    (c8X F c hc).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨mem_univ _, ht⟩)
  have ojO : Icc l T ⊆ Icc a b := fun t ht =>
    ⟨hs.trans (hsl.le.trans ht.1), ht.2.trans hT⟩
  apply le_on_closure hinter
  · simpa only [closure_Ioo hlT.ne, Pi.sub_apply] using
      (((bZu beta).sub (bZu alpha)).abs.mono ojO)
  · simpa only [closure_Ioo hlT.ne, Pi.mul_apply, C] using!
      ((continuousOn_const.mul (k0Y F c hc alpha beta)).mono ojO)
  · simpa only [closure_Ioo hlT.ne] using (show T ∈ Icc l T from ⟨hlT.le, le_rfl⟩)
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
set_option maxHeartbeats 3200000 in
theorem of7 [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qm (univ : Set M))
    {R delta : ℝ} (hR : 0 ≤ R) (hdelta : 0 < delta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ → ℝ → M, aeE F c →
      (∀ s ∈ Ioo a b, ∀ y, aiN F c 0 s y ≤ R) →
      ∀ x t, t ∈ Ioo a b → delta ≤ t - a →
        aiN F c 2 t x ≤ C := by
  have hab : a < b := by
    obtain ⟨s, hs, r, hr, hne⟩ := F.nontrivial
    by_contra! h
    exact hne (by linarith [hs.1, hs.2, hr.1, hr.2])
  let H := b - a
  have hH : 0 ≤ H := sub_nonneg.mpr hab.le
  by_cases abo : H ≤ delta
  · refine ⟨0, le_rfl, ?_⟩
    intro c hc kq x t ht kB
    exact False.elim (by dsimp only [H] at abo; linarith only [abo, kB, ht.2])
  have cQ : delta < H := lt_of_not_ge abo
  obtain ⟨K0, hK0, hE0, tNc, tNd⟩ := epA F hcompact
  have hsmooth {d : ℕ} (t : ℝ) (Q : r6 n M d)
      (hQ : vX Q) (m : ℕ) :
      vX ((F.connection t).aaC Q m) := by
    induction m with
    | zero => exact hQ
    | succ m ih => exact M04.aBA (F.connection t) ih
  obtain ⟨K1, hK1, tNe⟩ := dlN F hcompact
    (fun t => (F.connection t).aaC
      (F.connection t).wX 2)
    (fun t => hsmooth t _ (M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t)) 2)
    (fun U hU X hX => M04.dzv F
      (fun t => M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t))
      (fun V hV Y hY => M04.epW F hV Y hY) 2 hU hX)
  obtain ⟨K2, hK2, tNf⟩ := dlN F hcompact
    (fun t => (F.connection t).aaC
      (F.connection t).v9 3)
    (fun t => hsmooth t _ (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t)) 3)
    (fun U hU X hX => M04.dzv F
      (fun t => M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t))
      (fun V hV Y hY => M04.contMDiffOn_flow_ricciEvaluation F hV hY) 3 hU hX)
  let K := K0 + K1 + K2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have b9V : K0 ≤ K := by dsimp only [K]; linarith only [hK1, hK2]
  have h2E : K1 ≤ K := by dsimp only [K]; linarith only [hK0, hK2]
  have h2G : K2 ≤ K := by dsimp only [K]; linarith only [hK0, hK1]
  have af6 : awg F K K K := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs p v hv
      exact (hE0.cPK s hs p v hv).trans b9V
    · intro s hs p v hv
      exact (hE0.e4_derivative s hs p v hv).trans b9V
    · intro s hs p v w hv hw
      exact (hE0.e4 s hs p v w hv hw).trans b9V
  have bFf (s : ℝ) (hs : s ∈ Icc a b) (p : M)
      (v : Fin 5 → Qf (𝓡 n) p) (hv : ∀ i, (F.metric s).cV p (v i) ≤ 1) :
      |(F.connection s).j7 (F.connection s).wX p v| ≤ K :=
    (tNc s hs p v hv).trans b9V
  have aZC (s : ℝ) (hs : s ∈ Icc a b) (p : M)
      (v : Fin 4 → Qf (𝓡 n) p) (hv : ∀ i, (F.metric s).cV p (v i) ≤ 1) :
      |(F.connection s).j7
        ((F.connection s).j7 (F.connection s).v9) p v| ≤ K :=
    (tNd s hs p v hv).trans b9V
  let A1 := 14 * R + 10 * K + 1
  let G1 := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
  let lambda := 1 + A1 * H
  let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
  let D1 := H * G1 + lambda * D0
  let B := 2 * lambda * R / delta + D1
  let P0 := K * (4 + 32 * (R + 1) + 27 * (B + 1) + 46 * R +
    33 * (R + 1) * (B + 1) + 10 * (R + 1) ^ 3) + 20 * (R + 1) * B
  let C1 := A1 + G1
  let C2 := 16 * K + 28 * R + 12 * (B + 1) + 1 + P0 ^ 2
  let Alpha := C1 + C2
  let Beta := D0 + C1 * H + C2 * H ^ 2
  let Cw := 3 + Alpha * H
  let Dw := Alpha * Cw ^ 2 * R + Beta * (Cw ^ 2 + Cw + 1)
  have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
  have hA1 : 0 ≤ A1 := by dsimp only [A1]; positivity
  have hG1 : 0 ≤ G1 := by dsimp only [G1]; positivity
  have aaY : 0 ≤ lambda := by dsimp only [lambda]; positivity
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hD1 : 0 ≤ D1 := by dsimp only [D1]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC1 : 0 ≤ C1 := add_nonneg hA1 hG1
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  have dO4 : 0 ≤ Alpha := add_nonneg hC1 hC2
  have h2I : 0 ≤ Beta :=
    add_nonneg (add_nonneg hD0 (mul_nonneg hC1 hH)) (mul_nonneg hC2 (sq_nonneg H))
  have hCw : 0 ≤ Cw := add_nonneg (by norm_num) (mul_nonneg dO4 hH)
  have hDw : 0 ≤ Dw :=
    add_nonneg (mul_nonneg (mul_nonneg dO4 (sq_nonneg Cw)) hR)
      (mul_nonneg h2I (add_nonneg (add_nonneg (sq_nonneg Cw) hCw) zero_le_one))
  refine ⟨4 * (Cw ^ 2 * R + Dw * H) / delta ^ 2, by positivity, ?_⟩
  intro c hc kq x t ht aoM
  let tau := a + delta / 2
  have biQ : a < tau := by dsimp only [tau]; linarith only [hdelta]
  have cPP : tau < b := by
    dsimp only [tau]
    dsimp only [H] at cQ
    linarith only [cQ, hdelta]
  have hsub : Icc tau b ⊆ Icc a b := fun s hs => ⟨biQ.le.trans hs.1, hs.2⟩
  let F' := bkh F tau b hsub cPP
  have hc' : aeE F' c :=
    bLl (gqP.mpr hc) tau b hsub cPP
  have nQ (i : ℕ) (s y : ℝ) : abb F' c i s y = abb F c i s y := by
    induction i generalizing y with
    | zero => rfl
    | succ i ih =>
      change arh F c s (fun z => abb F' c i s z) y =
        arh F c s (fun z => abb F c i s z) y
      rw [show (fun z => abb F' c i s z) =
        (fun z => abb F c i s z) from funext ih]
  have hsq (i : ℕ) : aiN F' c i = aiN F c i := by
    funext s y
    simp only [aiN, nQ]
    rfl
  have hinner (s : ℝ) (hs : s ∈ Ioo tau b) : s ∈ Ioo a b :=
    ⟨biQ.trans hs.1, hs.2⟩
  have fO (s : ℝ) (hs : s ∈ Ioo tau b) (y : ℝ) :
      aiN F c 1 s y ≤ B := by
    have h := gq7 F c hc hK hR af6
      bFf aZC kq hH y s (hinner s hs) (sub_le_sub_right hs.2.le a)
    change aiN F c 1 s y ≤ lambda * R / (s - a) + D1 at h
    have hden : delta / 2 ≤ s - a := by dsimp only [tau] at hs; linarith only [hs.1]
    have hratio : lambda * R / (s - a) ≤ 2 * lambda * R / delta := by
      calc
        _ ≤ lambda * R / (delta / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg aaY hR) (by positivity) hden
        _ = _ := by field_simp
    exact h.trans (add_le_add hratio le_rfl)
  have dzw (i : ℕ) (s y : ℝ) : 0 ≤ aiN F c i s y :=
    ((F.metric s).toRiemannianMetric.toCore (c y s)).re_inner_nonneg _
  have hzero (s : ℝ) (hs : s ∈ Ioo a b) (y : ℝ) :
      deriv (fun r => aiN F c 0 r y) s -
          am2 F c s (aiN F c 0 s) y ≤
        -2 * aiN F c 1 s y + D0 := by
    have z8 := epX F c hc hK hK hK af6 hs y
    have hsplit := gsi F c hc hs y
    have hqR := kq s hs y
    change abB F c s y ≤ R at hqR
    have hkR : ah2 F c s y ≤ R + 1 := by
      nlinarith only [bLo F c s y, hqR, sq_nonneg (ah2 F c s y - 1)]
    have hsum : abB F c s y + ah2 F c s y ≤ 2 * R + 1 := by
      linarith only [hqR, hkR]
    have hq2 : abB F c s y ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (bOJ F c s y) hqR 2
    change aiN F c 1 s y =
      (F.metric s).inner (c y s) (bxT F c s y)
        (bxT F c s y) + abB F c s y ^ 2 at hsplit
    change deriv (fun r => abB F c r y) s -
      am2 F c s (abB F c s) y ≤ _
    dsimp only [D0]
    nlinarith only [z8, hsplit, hq2, mul_le_mul_of_nonneg_left hsum hC0]
  have eLN : ∀ i ≤ 2, ∀ s ∈ Ioo tau b, s - tau ≤ H → ∀ y,
      deriv (fun r => aiN F' c i r y) s -
          am2 F' c s (aiN F' c i s) y ≤
        -aiN F' c (i + 1) s y +
          Alpha * aiN F' c i s y + Beta / (s - tau) ^ i := by
    intro i hi s hs hsH y
    simp only [hsq]
    change deriv (fun r => aiN F c i r y) s -
        am2 F c s (aiN F c i s) y ≤
      -aiN F c (i + 1) s y +
        Alpha * aiN F c i s y + Beta / (s - tau) ^ i
    have hst : 0 < s - tau := sub_pos.mpr hs.1
    interval_cases i
    · have h := hzero s (hinner s hs) y
      have boc : D0 ≤ Beta := by
        exact (le_add_of_nonneg_right (mul_nonneg hC1 hH)).trans
          (le_add_of_nonneg_right (mul_nonneg hC2 (sq_nonneg H)))
      simp only [pow_zero, div_one, Nat.zero_add]
      apply h.trans
      calc
        -2 * aiN F c 1 s y + D0 ≤
            -aiN F c 1 s y + Beta :=
          add_le_add (by linarith only [dzw 1 s y]) boc
        _ ≤ _ := add_le_add
          (le_add_of_nonneg_right (mul_nonneg dO4 (dzw 0 s y))) le_rfl
    · have h := k0H F c hc hK hR af6 (hinner s hs) y
        (kq s (hinner s hs) y)
        (bFf s (Ioo_subset_Icc_self (hinner s hs)) (c y s))
        (aZC s (Ioo_subset_Icc_self (hinner s hs)) (c y s))
      have h' : deriv (fun r => aiN F c 1 r y) s -
          am2 F c s (aiN F c 1 s) y ≤
        -aiN F c 2 s y +
          C1 * aiN F c 1 s y + C1 := by
        simpa only [C1, A1, G1, add_assoc] using h
      have boc : C1 ≤ Beta / (s - tau) := by
        apply (le_div_iff₀ hst).mpr
        exact (mul_le_mul_of_nonneg_left hsH hC1).trans
          ((le_add_of_nonneg_left hD0).trans
            (le_add_of_nonneg_right (mul_nonneg hC2 (sq_nonneg H))))
      simp only [pow_one]
      exact h'.trans (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hC2) (dzw 1 s y))) boc)
    · have h := tNg F c hc hK hR hB af6 (hinner s hs) y
        (kq s (hinner s hs) y) (fO s hs y)
        (bFf s (Ioo_subset_Icc_self (hinner s hs)) (c y s))
        (fun v hv => (tNe s (Ioo_subset_Icc_self (hinner s hs)) (c y s) v hv).trans h2E)
        (aZC s (Ioo_subset_Icc_self (hinner s hs)) (c y s))
        (fun v hv => (tNf s (Ioo_subset_Icc_self (hinner s hs)) (c y s) v hv).trans h2G)
      change _ ≤ -aiN F c 3 s y +
        C2 * aiN F c 2 s y + C2 at h
      have boc : C2 ≤ Beta / (s - tau) ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hst)).mpr
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hst.le hsH 2) hC2).trans
          (le_add_of_nonneg_left (add_nonneg hD0 (mul_nonneg hC1 hH)))
      exact h.trans (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC1) (dzw 2 s y))) boc)
  have hfinite := k0I F' c hc' 2
    dO4 h2I hR hH (fun s hs _ y => by rw [hsq]; exact kq s (hinner s hs) y) eLN
  have tNh : tau < t := by dsimp only [tau]; linarith only [aoM, hdelta]
  have hth : t - tau ≤ H := by dsimp only [tau, H]; linarith only [ht.2, hdelta]
  have hfin : aiN F c 2 t x ≤
      (Cw ^ 2 * R + Dw * (t - tau)) / (t - tau) ^ 2 := by
    have h := hfinite x t ⟨tNh, ht.2⟩ hth
    rw [hsq] at h
    convert h using 1
    norm_num [Cw, Dw, Finset.sum_range_succ]
  have hden : delta / 2 ≤ t - tau := by dsimp only [tau]; linarith only [aoM]
  have hnum : 0 ≤ Cw ^ 2 * R + Dw * H := by positivity
  calc
    _ ≤ (Cw ^ 2 * R + Dw * (t - tau)) / (t - tau) ^ 2 := hfin
    _ ≤ (Cw ^ 2 * R + Dw * H) / (t - tau) ^ 2 :=
      div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hth hDw)) (sq_nonneg _)
    _ ≤ (Cw ^ 2 * R + Dw * H) / (delta / 2) ^ 2 :=
      div_le_div_of_nonneg_left hnum (by positivity)
        (pow_le_pow_left₀ (by positivity) hden 2)
    _ = _ := by
      rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_div_eq_mul_div, mul_comm _ 4]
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
theorem gq6 [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qm (univ : Set M))
    (m : ℕ) {alpha B R delta : ℝ}
    (d5P : a ≤ alpha) (tOB : alpha < B) (hBb : B ≤ b)
    (hR : 0 ≤ R) (hdelta : 0 < delta) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℝ, alpha < s → s ≤ B →
      ∀ c : ℝ → ℝ → M, bxP F c (Icc alpha s) →
        (∀ t ∈ Ioo alpha s, ∀ x, aiN F c 0 t x ≤ R) →
        ∀ t ∈ Ioo alpha s, delta ≤ t - alpha → ∀ x,
          aiN F c m t x ≤ C := by
  classical
  let H : ℝ := B - alpha
  have hH : 0 ≤ H := sub_nonneg.mpr tOB.le
  obtain ⟨cHj, k1D, jrp, okq, okr⟩ :=
    epA F hcompact
  have hsmooth {k : ℕ} (t : ℝ) (Q : r6 n M k)
      (hQ : vX Q) (d : ℕ) :
      vX ((F.connection t).aaC Q d) := by
    induction d with
    | zero => exact hQ
    | succ d ih => exact M04.aBA (F.connection t) ih
  have hbound (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ p : M,
      (∀ v : Fin (4 + d) → Qf (𝓡 n) p,
        (∀ i, (F.metric t).cV p (v i) ≤ 1) →
        |(F.connection t).aaC
          (F.connection t).wX d p v| ≤ K) ∧
      (∀ v : Fin (2 + d) → Qf (𝓡 n) p,
        (∀ i, (F.metric t).cV p (v i) ≤ 1) →
        |(F.connection t).aaC
          (F.connection t).v9 d p v| ≤ K) := by
    obtain ⟨KR, hKR, hRm⟩ := dlN F hcompact
      (fun t => (F.connection t).aaC
        (F.connection t).wX d)
      (fun t => hsmooth t _ (M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t)) d)
      (fun U hU X hX => M04.dzv F
        (fun t => M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t))
        (fun V hV Y hY => M04.epW F hV Y hY) d hU hX)
    obtain ⟨KC, _hKC, hRc⟩ := dlN F hcompact
      (fun t => (F.connection t).aaC
        (F.connection t).v9 d)
      (fun t => hsmooth t _ (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t)) d)
      (fun U hU X hX => M04.dzv F
        (fun t => M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t))
        (fun V hV Y hY => M04.contMDiffOn_flow_ricciEvaluation F hV hY) d hU hX)
    refine ⟨max KR KC, hKR.trans (le_max_left _ _), ?_⟩
    intro t ht p
    exact ⟨fun v hv => (hRm t ht p v hv).trans (le_max_left _ _),
      fun v hv => (hRc t ht p v hv).trans (le_max_right _ _)⟩
  choose czD cQb bqm using hbound
  have nQ (l u : ℝ) (hsub : Icc l u ⊆ Icc a b) (hlu : l < u)
      (c : ℝ → ℝ → M) (i : ℕ) (t x : ℝ) :
      abb (bkh F l u hsub hlu) c i t x =
        abb F c i t x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      change arh F c t
        (fun y => abb (bkh F l u hsub hlu) c i t y) x =
        arh F c t (fun y => abb F c i t y) x
      rw [show (fun y => abb (bkh F l u hsub hlu) c i t y) =
        (fun y => abb F c i t y) from funext ih]
  have hsq (l u : ℝ) (hsub : Icc l u ⊆ Icc a b) (hlu : l < u)
      (c : ℝ → ℝ → M) (i : ℕ) :
      aiN (bkh F l u hsub hlu) c i =
        aiN F c i := by
    funext t x
    simp only [aiN, nQ]
    rfl
  induction m using Nat.strong_induction_on generalizing delta with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst m
      refine ⟨R, hR, ?_⟩
      intro s has hsB c hc kq t ht _hage x
      exact kq t ht x
    by_cases abo : H ≤ delta
    · refine ⟨0, le_rfl, ?_⟩
      intro s has hsB c hc kq t ht aoM x
      exact False.elim (by dsimp only [H] at abo; linarith only [ht.2, hsB, aoM, abo])
    by_cases hm1 : m = 1
    · subst m
      let A := 14 * R + 10 * cHj + 1
      let G := 4 * R ^ 3 + 2 * R * cHj * (7 * R + 6) +
        (cHj * (46 * R + 32)) ^ 2
      let lam := 1 + A * H
      let D0 := 4 * R ^ 2 + aPK cHj cHj cHj * (2 * R + 1)
      let D := H * G + lam * D0
      have hC0 : 0 ≤ aPK cHj cHj cHj := by unfold aPK; positivity
      have hA : 0 ≤ A := by dsimp only [A]; positivity
      have hG : 0 ≤ G := by dsimp only [G]; positivity
      have aq3 : 0 ≤ lam := by dsimp only [lam]; positivity
      have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
      have hD : 0 ≤ D := by dsimp only [D]; positivity
      refine ⟨lam * R / delta + D, by positivity, ?_⟩
      intro s has hsB c hc kq t ht aoM x
      have hsub : Icc alpha s ⊆ Icc a b := fun u hu =>
        ⟨d5P.trans hu.1, hu.2.trans (hsB.trans hBb)⟩
      let Fs := bkh F alpha s hsub has
      have hcs : aeE Fs c := bLl hc alpha s Subset.rfl has
      have h := gq7 Fs c hcs k1D hR
        (dlF jrp alpha s hsub has)
        (fun u hu p v hv => okq u (hsub hu) p v hv)
        (fun u hu p v hv => okr u (hsub hu) p v hv)
        (fun u hu y => kq u hu y) hH x t ht (by
          dsimp only [H]
          linarith only [ht.2, hsB])
      rw [hsq] at h
      change aiN F c 1 t x ≤ lam * R / (t - alpha) + D at h
      exact h.trans (add_le_add
        (div_le_div_of_nonneg_left (mul_nonneg aq3 hR) hdelta aoM) le_rfl)
    have hI (i : Fin m) := ih i i.isLt (delta := delta / 2) (by positivity)
    choose Ci hCi hYQ using hI
    let L := 1 + ∑ i : Fin m, Real.sqrt (Ci i)
    have hL : 1 ≤ L := le_add_of_nonneg_right
      (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg (Ci i)))
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    let K := cHj + ∑ d ∈ Finset.range (m + 2), czD d
    have hK : 0 ≤ K := add_nonneg k1D (Finset.sum_nonneg (fun d _ => cQb d))
    have h3O : cHj ≤ K := le_add_of_nonneg_right
      (Finset.sum_nonneg (fun d _ => cQb d))
    have fIN (d : ℕ) (hd : d ≤ m + 1) : czD d ≤ K :=
      (Finset.single_le_sum (fun i _ => cQb i)
        (Finset.mem_range.mpr (by omega : d < m + 2))).trans (le_add_of_nonneg_left k1D)
    have af6 : awg F K K K := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu p v hv
        exact (jrp.cPK u hu p v hv).trans h3O
      · intro u hu p v hv
        exact (jrp.e4_derivative u hu p v hv).trans h3O
      · intro u hu p v w hv hw
        exact (jrp.e4 u hu p v w hv hw).trans h3O
    let c0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
    let A1 := 14 * R + 10 * K + 1
    let G1 := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + (K * (46 * R + 32)) ^ 2
    let c1 := A1 + G1
    let D0 : ℕ → ℝ := fun i => (Nat.factorial (i + 3) : ℝ) * K * L ^ (i + 3) +
      (2 : ℝ) ^ (i + 1) * L ^ 2
    let D1 : ℕ → ℝ := fun i => (2 : ℝ) ^ (i + 2) * D0 i * L +
      (cZA i : ℝ) * K * L ^ (i + 3)
    let T0 : ℕ → ℝ := fun i => (2 : ℝ) ^ (i + 1) * L ^ 3
    let coeff : ℕ → ℝ := fun i =>
      if i = 0 then c0 else if i = 1 then c1 else 2 * K + 4 * D1 i + T0 i ^ 2
    have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
    have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
    have hA1 : 0 ≤ A1 := by dsimp only [A1]; positivity
    have hG1 : 0 ≤ G1 := by dsimp only [G1]; positivity
    have hc1 : 0 ≤ c1 := add_nonneg hA1 hG1
    have hcoeff (i : ℕ) : 0 ≤ coeff i := by
      by_cases hi0 : i = 0
      · simpa only [coeff, if_pos hi0] using hc0
      by_cases hi1 : i = 1
      · simpa only [coeff, if_neg hi0, if_pos hi1] using hc1
      simp only [coeff, if_neg hi0, if_neg hi1]
      dsimp only [D0, D1, T0]
      positivity
    let Alpha : ℝ := ∑ i ∈ Finset.range (m + 1), coeff i
    let Beta : ℝ := ∑ i ∈ Finset.range (m + 1), coeff i * H ^ i
    let W : ℝ := (m : ℝ) + 1 + Alpha * H
    let D : ℝ := Alpha * W ^ m * R + Beta * ∑ i ∈ Finset.range (m + 1), W ^ (m - i)
    have dO4 : 0 ≤ Alpha := Finset.sum_nonneg (fun i _ => hcoeff i)
    have h2I : 0 ≤ Beta := Finset.sum_nonneg
      (fun i _ => mul_nonneg (hcoeff i) (pow_nonneg hH i))
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    have hD : 0 ≤ D := add_nonneg
      (mul_nonneg (mul_nonneg dO4 (pow_nonneg hW m)) hR)
      (mul_nonneg h2I (Finset.sum_nonneg (fun i _ => pow_nonneg hW _)))
    refine ⟨(W ^ m * R + D * H) / (delta / 2) ^ m, by positivity, ?_⟩
    intro s has hsB c hc kq t ht aoM x
    let tau := alpha + delta / 2
    have jrq : alpha < tau := by dsimp only [tau]; linarith only [hdelta]
    have bdG : tau < t := by dsimp only [tau]; linarith only [hdelta, aoM]
    have a0z : tau < s := bdG.trans ht.2
    have hsub : Icc tau s ⊆ Icc alpha s := fun u hu => ⟨jrq.le.trans hu.1, hu.2⟩
    have kL : Icc tau s ⊆ Icc a b := fun u hu =>
      ⟨d5P.trans (hsub hu).1, hu.2.trans (hsB.trans hBb)⟩
    let F' := bkh F tau s kL a0z
    have hc' : aeE F' c := bLl hc tau s hsub a0z
    have hinner (u : ℝ) (hu : u ∈ Ioo tau s) : u ∈ Ioo alpha s :=
      ⟨jrq.trans hu.1, hu.2⟩
    have bl8 (u : ℝ) (hu : u ∈ Ioo tau s) (y : ℝ) :
        aiN F' c 0 u y ≤ R := kq u (hinner u hu) y
    have a6x (i : ℕ) (hi : i < m) (u : ℝ) (hu : u ∈ Ioo tau s) (y : ℝ) :
        (F'.metric u).cV (c y u) (abb F' c i u y) ≤ L := by
      let ii : Fin m := ⟨i, hi⟩
      have hb := hYQ ii s has hsB c hc kq u (hinner u hu) (by
        dsimp only [tau] at hu
        linarith only [hu.1]) y
      have hn := Real.sqrt_le_sqrt hb
      change (F.metric u).cV (c y u) (abb F c i u y) ≤
        Real.sqrt (Ci ii) at hn
      change (F.metric u).cV (c y u)
        (abb (bkh F tau s kL a0z) c i u y) ≤ L
      rw [nQ]
      exact hn.trans ((Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (Ci j))
        (Finset.mem_univ ii)).trans (le_add_of_nonneg_left zero_le_one))
    have eLE : awg F' K K K :=
      dlF af6 tau s kL a0z
    have dzw (i : ℕ) (u y : ℝ) : 0 ≤ aiN F' c i u y :=
      ((F'.metric u).toRiemannianMetric.toCore (c y u)).re_inner_nonneg _
    have hzero (u : ℝ) (hu : u ∈ Ioo tau s) (y : ℝ) :
        deriv (fun r => aiN F' c 0 r y) u -
            am2 F' c u (aiN F' c 0 u) y ≤
          -2 * aiN F' c 1 u y + c0 := by
      have z8 := epX F' c hc' hK hK hK eLE hu y
      have hsplit := gsi F' c hc' hu y
      have hqR : abB F' c u y ≤ R := bl8 u hu y
      have hkR : ah2 F' c u y ≤ R + 1 := by
        nlinarith only [bLo F' c u y, hqR, sq_nonneg (ah2 F' c u y - 1)]
      have hsum : abB F' c u y + ah2 F' c u y ≤ 2 * R + 1 := by
        linarith only [hqR, hkR]
      have hq2 : abB F' c u y ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (bOJ F' c u y) hqR 2
      change aiN F' c 1 u y =
        (F'.metric u).inner (c y u) (bxT F' c u y)
          (bxT F' c u y) + abB F' c u y ^ 2 at hsplit
      change deriv (fun r => abB F' c r y) u -
        am2 F' c u (abB F' c u) y ≤ _
      dsimp only [c0]
      nlinarith only [z8, hsplit, hq2, mul_le_mul_of_nonneg_left hsum hC0]
    have hpoint (i : ℕ) (hi : i ≤ m) (u : ℝ) (hu : u ∈ Ioo tau s) (y : ℝ) :
        deriv (fun r => aiN F' c i r y) u -
            am2 F' c u (aiN F' c i u) y ≤
          -aiN F' c (i + 1) u y +
            coeff i * aiN F' c i u y + coeff i := by
      by_cases hi0 : i = 0
      · subst i
        simp only [coeff, if_pos rfl, Nat.zero_add]
        have h := hzero u hu y
        nlinarith only [h, dzw 1 u y, mul_nonneg hc0 (dzw 0 u y)]
      by_cases hi1 : i = 1
      · subst i
        have h := k0H F' c hc' hK hR eLE hu y
          (bl8 u hu y)
          (fun v hv => (okq u (kL (Ioo_subset_Icc_self hu)) (c y u) v hv).trans h3O)
          (fun v hv => (okr u (kL (Ioo_subset_Icc_self hu)) (c y u) v hv).trans h3O)
        simpa only [coeff, if_neg (by omega : (1 : ℕ) ≠ 0), if_pos rfl,
          if_true, Nat.reduceAdd, c1, A1, G1, add_assoc] using h
      have hi2 : 2 ≤ i := by omega
      have h := (tOC F' c hc' i hi2 hK hL hu y
        (fun j hj => a6x j (lt_of_lt_of_le hj hi) u hu y)
        (fun d hd v hv =>
          ((bqm d u (kL (Ioo_subset_Icc_self hu)) (c y u)).1 v hv).trans
            (fIN d (by omega)))
        (fun d hd v hv =>
          ((bqm d u (kL (Ioo_subset_Icc_self hu)) (c y u)).2 v hv).trans
            (fIN d (by omega)))).2
      simpa only [coeff, if_neg hi0, if_neg hi1, D0, D1, T0] using h
    have eLN : ∀ i ≤ m, ∀ u ∈ Ioo tau s, u - tau ≤ H → ∀ y,
        deriv (fun r => aiN F' c i r y) u -
            am2 F' c u (aiN F' c i u) y ≤
          -aiN F' c (i + 1) u y +
            Alpha * aiN F' c i u y + Beta / (u - tau) ^ i := by
      intro i hi u hu huH y
      have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have tOD : coeff i ≤ Alpha := Finset.single_le_sum (fun j _ => hcoeff j) hmem
      have tOE : coeff i * H ^ i ≤ Beta := Finset.single_le_sum
        (fun j _ => mul_nonneg (hcoeff j) (pow_nonneg hH j)) hmem
      have oks : 0 < u - tau := sub_pos.mpr hu.1
      have boc : coeff i ≤ Beta / (u - tau) ^ i := by
        apply (le_div_iff₀ (pow_pos oks i)).mpr
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ oks.le huH i) (hcoeff i)).trans tOE
      exact (hpoint i hi u hu y).trans (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right tOD (dzw i u y))) boc)
    have htH : t - tau ≤ H := by
      dsimp only [tau, H]
      linarith only [ht.2, hsB, hdelta]
    have hfinite : aiN F' c m t x ≤
        (W ^ m * R + D * (t - tau)) / (t - tau) ^ m :=
      k0I F' c hc' m
        (A := Alpha) (B := Beta) (R := R) (H := H)
        dO4 h2I hR hH (fun u hu _ y => bl8 u hu y) eLN x t ⟨bdG, ht.2⟩ htH
    rw [hsq] at hfinite
    change aiN F c m t x ≤
      (W ^ m * R + D * (t - tau)) / (t - tau) ^ m at hfinite
    have hden : delta / 2 ≤ t - tau := by dsimp only [tau]; linarith only [aoM]
    have hnum : 0 ≤ W ^ m * R + D * H :=
      add_nonneg (mul_nonneg (pow_nonneg hW m) hR) (mul_nonneg hD hH)
    have kF : 0 < delta / 2 := half_pos hdelta
    calc
      _ ≤ (W ^ m * R + D * (t - tau)) / (t - tau) ^ m := hfinite
      _ ≤ (W ^ m * R + D * H) / (t - tau) ^ m := div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left htH hD))
        (pow_nonneg (sub_nonneg.mpr bdG.le) m)
      _ ≤ (W ^ m * R + D * H) / (delta / 2) ^ m :=
        div_le_div_of_nonneg_left hnum (pow_pos kF m)
          (pow_le_pow_left₀ kF.le hden m)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tI4 (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {K : Set (W × W)} (hK : IsCompact K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (w : S) {a5n : ℝ} (bLs : 0 < a5n) (dlT : a5n < b - a) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let jet := fun (u : S) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x))
    (∀ x, jet w x ∈ K) →
    (∀ x, awC F ρ a (jet w x).1 (jet w x).2 = 1) →
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ a5n ∧ T ≤ 1 ∧
      ∃ (F0 : aiB ((ℤ × Fin 2) × ι) T) (u : S → aiB ((ℤ × Fin 2) × ι) T),
        u w = F0 ∧ ContDiffAt ℝ ∞ u w ∧
        ContDiffAt ℝ ∞ (fun w' => avR lambda w' hT.le (u w')) w ∧
        (∀ᶠ s : ℝ in 𝓝 0,
          u (arK (L := L) s w) =
            (arK (L := L) s).compLpL 2 (aeL T) F0) ∧
        (∀ t : Icc (0 : ℝ) T, ∀ x, let j := jet (avR lambda w hT.le F0 t) x
          j.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ j.1 j.2 ≠ 0) ∧
        ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ x i,
          let j := jet (avR lambda w hT.le F0 ⟨t, ht⟩) x
          akB (L := L) 0 0 (by omega) (F0 t) x i =
            (awC F ρ (a + t) j.1 j.2 - 1) *
              akB (L := L) 2 2 (by omega)
                (aII lambda w t + awD hT.le lambda F0 t) x i +
              aHn F e ρ (a + t) j.1 j.2 i := by
  classical
  dsimp only
  intro nQ hunit
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let jet := fun (v : S) (x : AddCircle L) =>
    (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) v x),
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) v x))
  obtain ⟨O, hO, hw, hOU, G, Q, hG, hQ, hzero, zO, aWj, hext⟩ :=
    ohH (L := L) F he hU hρ hK hsub w bLs dlT
      nQ hunit
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : SecondCountableTopology (lp (fun _ : ℤ => ℂ) 2) :=
    ohI
      (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℤ => ℂ) 2)))
  obtain ⟨eLC, bKX, _hBnorm, hreal⟩ := ohw (L := L) (ι := ι)
  obtain ⟨T, hT, dOM, hT1, F0, u, _hFcap, huw, hu, abf, heq, hunique,
      lU, _htraceBound⟩ :=
    tF4 lambda w bLs (c9a := 1) zero_lt_one
      eLC G Q hG hQ hzero zO hO hw hext
  have hM := ohJ eLC bKX
  let coord : ((Fin 2 × ι) → ℝ) → W × W := fun j =>
    (WithLp.toLp 2 (fun i => j (0, i)), WithLp.toLp 2 (fun i => j (1, i)))
  let g := fun t j => 1 - awC F ρ (a + t) (coord j).1 (coord j).2
  let q := fun t j i => aHn F e ρ (a + t) (coord j).1 (coord j).2 i
  have kZx (t : ℝ) (v : S) (ht : 0 ≤ t) (hv : (t, v) ∈ O) (x : AddCircle L) :
      aAw (L := L) 0 0 (by omega) (G (t, v)) x =
        (g t (fun j => akB (L := L) 1 j.1 (by omega) v x j.2) : ℂ) ∧
      ∀ i, aAw (L := L) 0 0 (by omega)
          (aDm.symm (aC4 ℝ (Q (t, v)) i)) x =
        (q t (fun j => akB (L := L) 1 j.1 (by omega) v x j.2) i : ℂ) :=
    aWj                                        t v ht hv x
  have hcoeff := fun s t v ht hv hsv =>
    ohK G Q g q kZx s
      (t := t) (u := v) ht hv hsv
  have heq0 := heq.self_of_nhds
  rw [huw] at heq0
  have ajQ := ohq eLC G Q hM hO hcoeff
    hT.le w F0 u heq0 hunique lU
  refine ⟨T, hT, dOM, hT1, F0, u, huw, hu, abf, ajQ, ?_, ?_⟩
  · intro t x
    exact (hOU _ (lU t)).2 x
  · filter_upwards [heq0, (dOA lambda w hT.le F0).2.2.2]
      with t hsource tW
    intro ht x i
    let V := avR lambda w hT.le F0 ⟨t, ht⟩
    let H := aII lambda w t + awD hT.le lambda F0 t
    have hlocal := ogG (L := L)
      H V (Q (t, V)) (G (t, V))
      (fun x => awC F ρ (a + t) (jet V x).1 (jet V x).2)
      (fun x => aHn F e ρ (a + t) (jet V x).1 (jet V x).2)
      eLC (tW ht)
      (fun x => (aWj t V ht.1 (lU ⟨t, ht⟩) x).1)
      (fun x i => (aWj t V ht.1 (lU ⟨t, ht⟩) x).2 i) hreal x i
    rw [hsource ht]
    exact hlocal
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory AddCircle
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [T2Space M] {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
theorem tEG
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : IsCompact (univ : Set M)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {K R J m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    (af6 : awg F K K K) (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    (c : ℕ → ℝ → ℝ → M) (hc : ∀ j, aeE F (c j))
    (v0 : ℕ → ℝ) (hv0 : ∀ j, v0 j ∈ Icc m0 V0)
    (z5 : ∀ j x, oc F (c j) a x = v0 j)
    (kq : ∀ j t, t ∈ Ioo a b → ∀ x, abB F (c j) t x ≤ R)
    (nQ : ∀ j t, t ∈ Ioo a b → ∀ x,
      (F.metric t).cV (c j x t) (abb F (c j) 1 t x) ≤
        J / Real.sqrt (t - a))
    (H : ℕ → ℝ → X) (h0 : X)
    (hrep : ∀ j t, t ∈ Icc a b → ∀ x : ℝ, H j t (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x))
    (hstart : Tendsto (fun j => H j a) atTop (𝓝 h0)) :
    let _ : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    (∀ t ∈ Ioc a b, CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℝ (H j t))) →
    (∀ d ∈ Ioc a b, ∀ eps > 0, ∃ eta > 0, ∀ j s, s ∈ Icc d b →
      ∀ t ∈ Icc d b, |t - s| < eta → ‖H j t - H j s‖ < eps) →
    ∃ h : ℝ → X, ContinuousOn h (Icc a b) ∧ h a = h0 ∧
      TendstoUniformlyOn H h atTop (Icc a b) ∧
      ∀ eps > 0, ∃ d > 0, ∀ t ∈ Icc a b, t - a < d → ‖h t - h0‖ < eps := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  intro hL2 bVS
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hcont (j : ℕ) : ContinuousOn (H j) (Icc a b) := by
    obtain ⟨h, h1, h2, aFr, hh, _, _, _, hval, _⟩ :=
      jpx F (c j) hab (hc j) he
    apply hh.congr
    intro t ht
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (hrep j t ht x).trans (hval t ht x).symm
  obtain ⟨E1, E2, E3, ⟨hE1, hE2, hE3⟩, hE⟩ :=
    epv F hcompact he
  let V := V0 * Real.exp ((K + R) * (b - a))
  have hV : 0 ≤ V := mul_nonneg (hm0.le.trans hmV) (Real.exp_pos _).le
  have ag1 (d : ℝ) (hd : a < d) :
      ∃ C : ℝ≥0, ∀ j t, t ∈ Ioo d b →
        LipschitzWith C (fun x : ℝ => H j t (x : AddCircle c9)) := by
    let C := V * (E1 * (J / Real.sqrt (d - a)) + E2 * Real.sqrt R)
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨⟨C, hC⟩, ?_⟩
    intro j t ht
    have ht' : t ∈ Ioo a b := ⟨hd.trans ht.1, ht.2⟩
    have bdF := Ioo_subset_Icc_self ht'
    have hreal : (fun x : ℝ => H j t (x : AddCircle c9)) =
        fun x => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t)
          (adK F (c j) t x) : W) := funext (hrep j t bdF)
    rw [hreal]
    apply lipschitzWith_of_nnnorm_deriv_le
    · intro x
      exact (gqX F (c j) (hc j) he ht' x).differentiableAt
    · intro x
      have hbound := (kXV F (c j) (hc j) he
        hK hK hK af6 ht' x hE1 hE2 hE3
        (fun Y => (hE t bdF (c j x t) Y 0 0).1)
        (fun Y Z => (hE t bdF (c j x t) Y Z 0).2.1)
        (fun Y Z A => (hE t bdF (c j x t) Y Z A).2.2)).1
      have hv := (dy5 F (c j) (hc j) af6 x
        (fun r hr => kq j r hr x) ha bdF ht'.1.le).2
      rw [z5 j x] at hv
      have hvV : oc F (c j) t x ≤ V := hv.trans (by
        apply mul_le_mul (hv0 j).2
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (sub_le_sub_right ht'.2.le a) (add_nonneg hK hR)))
          (Real.exp_pos _).le (hm0.le.trans hmV))
      have hk : ah2 F (c j) t x ≤ Real.sqrt R := by
        nlinarith only [bLo F (c j) t x, kq j t ht' x,
          Real.sq_sqrt hR, Real.sqrt_nonneg R, bIe F (c j) t x]
      have hJd : (F.metric t).cV (c j x t)
          (abb F (c j) 1 t x) ≤ J / Real.sqrt (d - a) :=
        (nQ j t ht' x).trans (div_le_div_of_nonneg_left hJ
          (Real.sqrt_pos.mpr (sub_pos.mpr hd))
          (Real.sqrt_le_sqrt (sub_le_sub_right ht.1.le a)))
      change ‖deriv (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j y t)
          (adK F (c j) t y) : W)) x‖ ≤ C
      apply hbound.trans
      dsimp only [C]
      gcongr
      exact add_nonneg
        (mul_nonneg hE1 (Real.sqrt_nonneg _))
        (mul_nonneg hE2 (bIe F (c j) t x))
  have zO (t : ℝ) (ht : t ∈ Ioc a b) :
      ∃ C : ℝ≥0, ∀ j, LipschitzWith C (fun x : ℝ => H j t (x : AddCircle c9)) := by
    let d := (a + t) / 2
    have had : a < d := by dsimp only [d]; linarith [ht.1]
    have hdt : d < t := by dsimp only [d]; linarith [ht.1]
    have hdb : d < b := hdt.trans_le ht.2
    obtain ⟨C, bpU⟩ := ag1 d had
    refine ⟨C, ?_⟩
    intro j
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hclosed : ContinuousOn (fun r =>
        ‖H j r (x : AddCircle c9) - H j r (y : AddCircle c9)‖)
        (Icc d b) :=
      (((ContinuousMap.evalCLM ℝ (x : AddCircle c9)).continuous.comp_continuousOn
        ((hcont j).mono (Icc_subset_Icc had.le le_rfl))).sub
        ((ContinuousMap.evalCLM ℝ (y : AddCircle c9)).continuous.comp_continuousOn
          ((hcont j).mono (Icc_subset_Icc had.le le_rfl)))).norm
    have hle : ∀ r ∈ Ioo d b,
        ‖H j r (x : AddCircle c9) - H j r (y : AddCircle c9)‖ ≤
          C * |x - y| := by
      intro r hr
      simpa only [dist_eq_norm, Real.norm_eq_abs] using (bpU j r hr).dist_le_mul x y
    have hfinal := le_on_closure hle
      (by simpa only [closure_Ioo hdb.ne] using hclosed) continuousOn_const
      (show t ∈ closure (Ioo d b) by rw [closure_Ioo hdb.ne]; exact ⟨hdt.le, ht.2⟩)
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hfinal
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ z : X, Tendsto (fun j => H j t) atTop (𝓝 z) := by
    by_cases hta : t = a
    · subst t
      exact ⟨h0, hstart⟩
    · have hpos : t ∈ Ioc a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩
      obtain ⟨C, hC⟩ := zO t hpos
      exact cauchySeq_tendsto_of_complete
        (ofL (H · t) (hL2 t hpos) hC)
  choose hsub tEH using fun t : Icc a b => hpoint t t.property
  let h : ℝ → X := fun t => if ht : t ∈ Icc a b then hsub ⟨t, ht⟩ else 0
  have abE (t : ℝ) (ht : t ∈ Icc a b) : Tendsto (fun j => H j t) atTop (𝓝 (h t)) := by
    simpa only [h, dif_pos ht] using tEH ⟨t, ht⟩
  have hzero : h a = h0 := tendsto_nhds_unique (abE a ha) hstart
  have aYI (eps : ℝ) (oQ : 0 < eps) :
      ∃ d > 0, ∀ j t, t ∈ Icc a b → t - a < d → ‖H j t - H j a‖ < eps := by
    obtain ⟨d, hd, hmod⟩ := tEq
      F hab hcompact he hK hR hJ af6 hm0 hmV hstart.isCompact_insert_range oQ
    refine ⟨d, hd, ?_⟩
    intro j t ht htd
    exact hmod (c j) (hc j) (v0 j) (hv0 j) (z5 j) (kq j) (nQ j)
      (H j) (hrep j) (mem_insert_of_mem _ (mem_range_self j)) t ht htd
  have kL : Equicontinuous (fun j (t : Icc a b) => H j t) := by
    intro t
    apply Metric.equicontinuousAt_iff.mpr
    intro eps oQ
    by_cases hta : (t : ℝ) = a
    · obtain ⟨d, hd, hmod⟩ := aYI eps oQ
      refine ⟨d, hd, ?_⟩
      intro s hst j
      have iJ : (s : ℝ) - a < d := by
        simpa only [Subtype.dist_eq, Real.dist_eq, hta,
          abs_of_nonneg (sub_nonneg.mpr s.property.1)] using hst
      rw [dist_eq_norm, hta, norm_sub_rev]
      exact hmod j s s.property iJ
    · let d := (a + (t : ℝ)) / 2
      have hat : a < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm hta)
      have had : a < d := by dsimp only [d]; linarith
      have hdt : d < (t : ℝ) := by dsimp only [d]; linarith
      obtain ⟨eta, jh, cQ⟩ := bVS d ⟨had, hdt.le.trans t.property.2⟩ eps oQ
      refine ⟨min eta ((t : ℝ) - d), lt_min jh (sub_pos.mpr hdt), ?_⟩
      intro s hst j
      have hdist : |(s : ℝ) - (t : ℝ)| < min eta ((t : ℝ) - d) := hst
      have hsd : d ≤ (s : ℝ) := by
        have hleft := (abs_lt.mp (hdist.trans_le (min_le_right _ _))).1
        linarith
      rw [dist_eq_norm, norm_sub_rev]
      exact cQ j t ⟨hdt.le, t.property.2⟩ s ⟨hsd, s.property.2⟩
        (hdist.trans_le (min_le_left _ _))
  have bZF : TendstoUniformly (fun j (t : Icc a b) => H j t)
      (fun t : Icc a b => h t) atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.mp
      ((kL.tendsto_uniformFun_iff_pi atTop (fun t : Icc a b => h t)).mpr
        (tendsto_pi_nhds.mpr fun t => abE t t.property))
  have huniform : TendstoUniformlyOn H h atTop (Icc a b) :=
    tendstoUniformlyOn_iff_restrict.mpr bZF
  refine ⟨h, huniform.continuousOn (Eventually.of_forall hcont).frequently,
    hzero, huniform, ?_⟩
  intro eps oQ
  obtain ⟨d, hd, hmod⟩ := aYI (eps / 2) (half_pos oQ)
  refine ⟨d, hd, ?_⟩
  intro t ht htd
  have hb := le_of_tendsto' ((abE t ht).sub hstart).norm
    (fun j => (hmod j t ht htd).le)
  exact hb.trans_lt (half_lt_self oQ)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle L, W)
local notation "J" => ((X × X) × X) × ℝ
theorem tGs
    (F : bY n M (Icc a b)) {tau : ℝ} (kB : tau ∈ Icc a b)
    {e : M → W} (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {K : Set J} (hK : Qm K)
    (qO : ∀ p ∈ K, ∀ x : ℝ,
      Qp (fun y : ℝ => p.1.1.1 (y : Qs L))
        (p.1.1.2 (x : Qs L)) x ∧
      Qp (fun y : ℝ => p.1.1.2 (y : Qs L))
        (p.1.2 (x : Qs L)) x)
    (anG : ∀ p ∈ K, ∀ x : ℝ,
      p.1.1.1 (x : Qs L) ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (p.1.1.1 (x : Qs L))
        (p.1.1.2 (x : Qs L)) ≠ 0)
    (nT : ∀ p ∈ K, ∀ x : ℝ,
      p.1.1.1 (x : Qs L) = e (ρ (p.1.1.1 (x : Qs L)))) :
    ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ p ∈ K, ∀ κ : ℝ, 0 < κ → ∀ x : ℝ,
      abB F
        (fun y (_ : ℝ) => ρ (p.1.1.1 ((κ * y : ℝ) : Qs L))) tau x ≤ R0 := by
  classical
  let f : J → ℝ → W := fun p x => p.1.1.1 (x : Qs L)
  let f1 : J → ℝ → W := fun p x => p.1.1.2 (x : Qs L)
  let f2 : J → ℝ → W := fun p x => p.1.2 (x : Qs L)
  have hder (p : J) (hp : p ∈ K) : deriv (f p) = f1 p :=
    funext fun x => (qO p hp x).1.deriv
  have eIO (p : J) (hp : p ∈ K) : deriv (deriv (f p)) = f2 p := by
    rw [hder p hp]
    exact funext fun x => (qO p hp x).2.deriv
  have hf1 (p : J) (hp : p ∈ K) : Qh ℝ 1 (f1 p) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    exact ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (f2 p x),
      (ContinuousLinearMap.smulRightL ℝ ℝ W 1).continuous.comp
        (p.1.2.continuous.comp (AddCircle.continuous_mk' L)),
      fun x => (qO p hp x).2.hasFDerivAt⟩
  have hf (p : J) (hp : p ∈ K) : Qh ℝ 2 (f p) := by
    apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
    exact ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (f1 p x),
      (ContinuousLinearMap.smulRightL ℝ ℝ W 1).contDiff.comp (hf1 p hp),
      fun x => (qO p hp x).1.hasFDerivAt⟩
  have dOI (p : J) (hp : p ∈ K) (x : ℝ) :
      f p x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f p x) (deriv (f p) x) ≠ 0 := by
    rw [hder p hp]
    exact anG p hp x
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let α := fun z : W × W => awC F ρ tau z.1 z.2
  let β := fun z : W × W => aHn F e ρ tau z.1 z.2
  let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
    (fderiv ℝ α z).comp (ContinuousLinearMap.inr ℝ W W)
  let η := fun z : W × W => fderiv ℝ α z (z.2, 0) / 2
  let C : W × W → W →L[ℝ] W :=
    fun z => α z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
  let d : W × W → W := fun z => β z + η z • z.2
  obtain ⟨_hLam, _hη, hC, hd, oA⟩ :=
    gq4 F he hU heU hρ hρe kB
  let D : Set ((W × W) × W) := {z | z.1 ∈ Ω}
  let P : (W × W) × W → W := fun z => C z.1 z.2 + d z.1
  let k : (W × W) × W → ℝ := fun z => (F.metric tau).inner (ρ z.1.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.1 (P z))
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.1 (P z))
  have hP : Qg P D :=
    ((hC.comp continuous_fst.continuousOn (fun _ hz => hz)).clm_apply
      continuousOn_snd).add (hd.comp continuous_fst.continuousOn (fun _ hz => hz))
  have hk : Qg k D := by
    have d7 := (cG1 F hU hρ
      (f := fun _ => 0) contMDiff_const).1.continuousOn
    exact d7.comp
      ((continuousOn_const.prodMk continuousOn_fst.fst).prodMk hP)
      (fun z hz => ⟨⟨kB, hz.1⟩, mem_univ _⟩)
  let eval : J × Qs L → (W × W) × W :=
    fun z => ((z.1.1.1.1 z.2, z.1.1.1.2 z.2), z.1.1.2 z.2)
  have heval : Qi eval :=
    ((continuous_fst.fst.fst.fst.eval continuous_snd).prodMk
      (continuous_fst.fst.fst.snd.eval continuous_snd)).prodMk
      (continuous_fst.fst.snd.eval continuous_snd)
  let kZq : Set ((W × W) × W) := eval '' (K ×ˢ univ)
  have hcompact : Qm kZq := (hK.prod isCompact_univ).image heval
  have hsub : kZq ⊆ D := by
    rintro z ⟨⟨p, q⟩, hp, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact anG p hp.1 x
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image (hk.mono hsub)
  have hleft := (boq he hU heU hρ hρe).2.2
  have ad5 (p : J) (hp : p ∈ K) (x : ℝ) :
      k ((f p x, deriv (f p) x), deriv (deriv (f p)) x) =
        abB F (fun y (_ : ℝ) => ρ (f p y)) tau x := by
    have kq := (oA (f p) (hf p hp) (dOI p hp) (nT p hp) x).2
    have aqe : mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f p x)
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (f p x))
          (adK F (fun y (_ : ℝ) => ρ (f p y)) tau x)) =
        adK F (fun y (_ : ℝ) => ρ (f p y)) tau x := by
      let dρ : W → W →L[ℝ] Qa ℝ (Fin n) :=
        fun z => mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z
      have heq : dρ (f p x) = dρ (e (ρ (f p x))) := congrArg dρ (nT p hp x)
      change dρ (f p x)
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (f p x))
          (adK F (fun y (_ : ℝ) => ρ (f p y)) tau x)) = _
      rw [heq]
      exact hleft (ρ (f p x))
        (adK F (fun y (_ : ℝ) => ρ (f p y)) tau x)
    change (F.metric tau).inner (ρ (f p x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f p x)
        (C (f p x, deriv (f p) x) (deriv (deriv (f p)) x) + d (f p x, deriv (f p) x)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f p x)
        (C (f p x, deriv (f p) x) (deriv (deriv (f p)) x) + d (f p x, deriv (f p) x))) = _
    rw [← kq, aqe]
    rfl
  have hbound (p : J) (hp : p ∈ K) (x : ℝ) :
      abB F (fun y (_ : ℝ) => ρ (f p y)) tau x ≤ max 1 B := by
    have hmem : ((f p x, deriv (f p) x), deriv (deriv (f p)) x) ∈ kZq := by
      rw [eIO p hp, hder p hp]
      exact mem_image_of_mem eval
        (show (p, (x : AddCircle L)) ∈ K ×ˢ univ from ⟨hp, mem_univ _⟩)
    calc
      _ = k ((f p x, deriv (f p) x), deriv (deriv (f p)) x) := (ad5 p hp x).symm
      _ ≤ B := hB (mem_image_of_mem k hmem)
      _ ≤ max 1 B := le_max_right _ _
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro p hp κ hκ x
  let c := fun y (_ : ℝ) => ρ (f p y)
  have hc : Qk 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => c y tau) :=
    (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
      (hf p hp).contMDiff (fun y => (dOI p hp y).1)
  have abx (y : ℝ) : jV (n := n) (fun z => c z tau) y =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f p y) (deriv (f p) y) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ f p) y) 1 = _
    erw [mfderiv_comp y
      ((hρ.contMDiffAt (hU.mem_nhds (dOI p hp y).1)).mdifferentiableAt (by simp))
      (((hf p hp).contMDiff y).mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have ajq (y : ℝ) : jV (n := n) (fun z => c z tau) y ≠ 0 := by
    rw [abx]
    exact (dOI p hp y).2
  have hS := b9M F c (t := tau) hc ajq
  have hlin (y : ℝ) : Qp (fun z : ℝ => κ * z) κ y := by
    simpa +instances only [id_eq, mul_one] using! (hasDerivAt_id y).const_mul κ
  change abB F (fun y s => c (κ * y) s) tau x ≤ max 1 B
  rw [fcZ F c (hc.mdifferentiable (by norm_num))
    (fun y => (hlin y).differentiableAt) (fun y => by rw [(hlin y).deriv]; exact hκ)
    ((hS (κ * x)).mdifferentiableAt (by norm_num))]
  exact hbound p hp (κ * x)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {I : Type w} [Countable I] [Nonempty I]
  {a b L T : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tGh
    (F : bY n M (Icc a b)) (hcompact : IsCompact (univ : Set M))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (hL : 0 < L) (hT : 0 < T) (hT1 : T ≤ 1) (hTb : a + T ≤ b)
    (q : I → ℝ → ℝ → W)
    (hq : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (q i)) (Icc 0 T ×ˢ univ))
    (hper : ∀ i, ∀ t ∈ Icc 0 T, Function.Periodic (q i t) L)
    (anG : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, q i t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q i t x) (deriv (q i t) x) ≠ 0)
    (nT : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, q i t x = e (ρ (q i t x)))
    (htime : ∀ i, ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => q i s x)
      (awC F ρ (a + t) (q i t x) (deriv (q i t) x) •
          deriv (deriv (q i t)) x +
        aHn F e ρ (a + t) (q i t x) (deriv (q i t) x)) t)
    (m : I → ℝ) (hm : ∀ i, (1 / 2 : ℝ) ≤ m i ∧ m i ≤ 3 / 2)
    (oM : ∀ i x, oc F (fun y _ => ρ (q i 0 y)) a x = m i)
    {R0 : ℝ} (hR0 : 0 ≤ R0)
    (oC : ∀ i x, abB F
      (fun y (_ : ℝ) => ρ (q i 0 ((L / c9) * y))) a x ≤ R0) :
    let κ := L / c9
    let A := fun i t x =>
      awC F ρ (a + t) (q i t x) (deriv (q i t) x)
    ∃ ψ : I → ℝ → ℝ → ℝ,
      let c := fun i x t => ρ (q i (t - a) (ψ i (t - a) (κ * x)))
      (∀ i,
        (∀ x, ψ i 0 x = x) ∧
        (∀ t ∈ Icc 0 (T / 4), ∀ x, ψ i t (x + L) = ψ i t x + L) ∧
        ContDiffOn ℝ ∞ (Function.uncurry (ψ i)) (Icc 0 (T / 4) ×ˢ univ) ∧
        (∀ t ∈ Icc 0 (T / 4), ∀ x, HasDerivWithinAt (fun s => ψ i s x)
          (deriv (A i t) (ψ i t x) / 2) (Icc 0 (T / 4)) t) ∧
        (∀ t ∈ Icc 0 (T / 4), ∀ x, 0 < deriv (ψ i t) x) ∧
        (∀ t ∈ Icc 0 (T / 4), Function.Bijective (ψ i t)) ∧
        bxP F (c i) (Icc a (a + T / 4)) ∧
        (∀ x, c i x a = ρ (q i 0 (κ * x))) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
          (fun z : ℝ × ℝ => c i z.1 z.2) (univ ×ˢ Icc a (a + T / 4))) ∧
      (∀ i x, oc F (c i) a x = κ * m i) ∧
      (∀ i x, κ / 2 ≤ oc F (c i) a x ∧
        oc F (c i) a x ≤ 3 * κ / 2) ∧
      ∃ delta : ℝ, 0 < delta ∧ a + 2 * delta ≤ a + T / 4 ∧
        a + 2 * delta < b ∧ 2 * delta ≤ 1 ∧
        ∃ R J : ℝ, 0 ≤ R ∧ 0 ≤ J ∧
          (∀ i, ∀ t ∈ Icc a (a + 2 * delta), ∀ x,
            abB F (c i) t x ≤ R) ∧
          (∀ i, ∀ t ∈ Ioo a (a + 2 * delta), ∀ x,
            (F.metric t).cV (c i x t)
              (abb F (c i) 1 t x) ≤ J / Real.sqrt (t - a)) := by
  classical
  dsimp only
  let κ := L / c9
  have hκ : 0 < κ := div_pos hL Real.two_pi_pos
  have hS : 0 < T / 4 := by positivity
  have hS1 : T / 4 ≤ 1 / 2 := by linarith only [hT1]
  have ae0 (i : I) := oe1
    F he hU heU hρ hρe hL hT hS hTb le_rfl hS1
      (hq i) (hper i) (anG i) (nT i) (htime i)
  choose ψ aV4 grc eLf fHO dOz kXG hc hc0 cPV using ae0
  let c : I → ℝ → ℝ → M := fun i x t => ρ (q i (t - a) (ψ i (t - a) (κ * x)))
  have d5l (i : I) : ContDiff ℝ ∞ (q i 0) := by
    have hmap : ContDiff ℝ ∞ (fun x : ℝ => ((0 : ℝ), x)) :=
      contDiff_const.prodMk contDiff_id
    exact (hq i).comp_contDiff hmap (fun _ => ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩)
  have ag1 (i : I) : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun x => ρ (q i 0 x)) := by
    intro x
    exact ((hρ.contMDiffAt (hU.mem_nhds (anG i 0 ⟨le_rfl, hT.le⟩ x).1)).mdifferentiableAt
      (by simp)).comp x ((d5l i).contMDiff.mdifferentiable (by simp) x)
  have ogJ (i : I) (x : ℝ) : oc F (c i) a x = κ * m i := by
    calc
      _ = oc F (fun y (_ : ℝ) => ρ (q i 0 (κ * y))) a x :=
        d5e F (hc0 i)
      _ = κ * oc F (fun y (_ : ℝ) => ρ (q i 0 y)) a (κ * x) :=
        cr5 F (fun y (_ : ℝ) => ρ (q i 0 y)) (t := a) (x := x)
          (ag1 i _) (by
          simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul κ) hκ.le
      _ = κ * m i := congrArg (κ * ·) (oM i _)
  have tGi (i : I) (x : ℝ) :
      κ / 2 ≤ oc F (c i) a x ∧ oc F (c i) a x ≤ 3 * κ / 2 := by
    rw [ogJ]
    have hlo := mul_le_mul_of_nonneg_left (hm i).1 hκ.le
    have hhi := mul_le_mul_of_nonneg_left (hm i).2 hκ.le
    constructor <;> linarith only [hlo, hhi]
  have jpS : a + T / 4 < b := by linarith only [hT, hTb]
  obtain ⟨en, hen⟩ := exists_surjective_nat I
  have z5 (j : ℕ) (x : ℝ) : abB F (c (en j)) a x ≤ R0 := by
    rw [fH7 F
      (d := fun y (_ : ℝ) => ρ (q (en j) 0 (κ * y))) (hc0 (en j))]
    exact oC (en j) x
  obtain ⟨delta, hdelta, csb, hone, R, _J, hR, _hJ, tGj, _hjetn⟩ :=
    ogK F hcompact
      (by linarith only [hS] : a < a + T / 4) jpS.le
      (fun j => c (en j)) (fun j => hc (en j)) hR0 z5
  have hcap (i : I) (t : ℝ) (ht : t ∈ Icc a (a + 2 * delta)) (x : ℝ) :
      abB F (c i) t x ≤ R := by
    obtain ⟨j, rfl⟩ := hen i
    exact tGj j t ht x
  have haD : a < a + 2 * delta := by linarith only [hdelta]
  have hDb : a + 2 * delta < b := csb.trans_lt jpS
  have hsub : Icc a (a + 2 * delta) ⊆ Icc a (a + T / 4) :=
    Icc_subset_Icc_right csb
  have fH8 : Icc a (a + 2 * delta) ⊆ Icc a b := Icc_subset_Icc_right hDb.le
  let czn := bkh F a (a + 2 * delta) fH8 haD
  have tGk (i : I) : aeE czn (c i) :=
    bLl (hc i) a (a + 2 * delta) hsub haD
  obtain ⟨C0, hC0, nQ⟩ := kYk czn hcompact hR
  refine ⟨ψ, fun i => ⟨aV4 i, grc i, eLf i, fHO i,
    dOz i, kXG i, hc i, hc0 i, cPV i⟩, ogJ, tGi,
    delta, hdelta, csb, hDb, hone, R, Real.sqrt C0, hR, Real.sqrt_nonneg _, hcap, ?_⟩
  intro i t ht x
  have aoM : t - a ≤ 1 := by linarith only [ht.2, hone]
  have hbound := nQ (c i) (tGk i)
    (fun s hs y => hcap i s (Ioo_subset_Icc_self hs) y) x t ht aoM
  change Real.sqrt (aiN czn (c i) 1 t x) ≤
    Real.sqrt C0 / Real.sqrt (t - a)
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_div hC0 _)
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
theorem fH5 (F : bY n M (Icc a b))
    (hcompact : Qm (univ : Set M))
    {s T : ℝ} {c d : ℝ → ℝ → M}
    (hc : akG F c (Icc s T))
    (hd : akG F d (Icc s T))
    (oC : ∀ x, c x s = d x s) :
    ∀ t ∈ Icc s T, ∀ x, c x t = d x t := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Nonempty M := ⟨c 0 s⟩
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  exact tKL he hU heU hρ hρe hc hd oC
theorem tGl (F : bY n M (Icc a b))
    (hcompact : Qm (univ : Set M))
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    {c d : ℝ → ℝ → M}
    (hc : akG F c (Ico a T))
    (hd : akG F d (Ico a T))
    (oC : ∀ x, c x a = d x a) :
    ∀ t ∈ Ico a T, ∀ x, c x t = d x t := by
  exact tKg
    (fun _ _ _ _ _ hc hd oC => fH5 F hcompact hc hd oC)
    haT hTb hc hd oC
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
theorem ojy (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T)) (hT : a < T) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg P.flow K0 K1 K2)
    (hE : dlE P.flow c T K0 K1 K2) {m R0 : ℝ} (hm : 0 < m)
    (oC : ∀ x, m ≤ aoD P c a x)
    (hR : ∀ x, bml P c 1 a x ≤ R0) :
    ∀ t ∈ Icc a T, ∀ x,
      bml P c 1 t x ≤
        (R0 + aAS K0 K1 K2 * Real.exp (K2 * (T - a)) / m * (t - a)) *
          Real.exp ((aAS K0 K1 K2 + K2) * (t - a)) := by
  let := P.charts.chartedSpace
  have hC : 0 ≤ aAS K0 K1 K2 := by
    dsimp only [aAS, aPK]
    positivity
  have jG := jq4 P hlocal c hc hT af6 hm.le oC
  have hu : ∀ t ∈ Icc a T, ∀ x, 0 < aoD P c t x :=
    fun t ht x => (mul_pos hm (Real.exp_pos _)).trans_le (jG t ht x)
  have hS := h1X P hlocal af6 c hc hT
  have boc (t : ℝ) (ht : t ∈ Icc a T) (x : ℝ) :
      aAS K0 K1 K2 / aoD P c t x ≤
        aAS K0 K1 K2 * Real.exp (K2 * (T - a)) / m := by
    have hmin : m * Real.exp (-K2 * (T - a)) ≤ aoD P c t x := by
      apply le_trans _ (jG t ht x)
      apply mul_le_mul_of_nonneg_left _ hm.le
      exact Real.exp_le_exp.mpr (by nlinarith only [ht.2, h2])
    calc
      _ ≤ aAS K0 K1 K2 / (m * Real.exp (-K2 * (T - a))) :=
        div_le_div_of_nonneg_left hC (mul_pos hm (Real.exp_pos _)) hmin
      _ = _ := by
        rw [show -K2 * (T - a) = -(K2 * (T - a)) by ring, Real.exp_neg]
        field_simp
  have hw (t : ℝ) (ht : t ∈ Ioo a T) :
      Qh ℝ 1 (fun x => (oc P.flow c t x)⁻¹) :=
    ((jq3 P.flow c hc hlocal ht).1).inv
      (fun x => (h1W P.flow c hc (Ioo_subset_Icc_self ht) x).ne')
  have hq' (t : ℝ) (ht : t ∈ Ioo a T) : Qh ℝ 1 (deriv (bml P c 1 t)) :=
    (tM5 P hlocal c hc (by norm_num : (0 : ℝ) < 1) ht
      (fun x => (hu t (Ioo_subset_Icc_self ht) x).ne')).deriv'
  have h := Poincare.acI.jqY
    (F := fun x t => bml P c 1 t x)
    (V := fun x t => deriv (fun s => bml P c 1 s x) t)
    (w := fun x t => (oc P.flow c t x)⁻¹)
    (B := fun x t => 2 * ab4 P.flow c t (aoD P c t) x /
      aoD P c t x) (p := c9) (K := aAS K0 K1 K2 + K2)
    (d := aAS K0 K1 K2 * Real.exp (K2 * (T - a)) / m) (R := R0)
    (by unfold c9; positivity) hT (add_nonneg hC h2)
    (div_nonneg (mul_nonneg hC (Real.exp_pos _).le) hm.le)
    (tM4 P c hc hT hu 1)
    (fun t ht => ojz P hlocal c hc hT 1 ht)
    (fun x t ht => (ojA P c hE hS (by norm_num)
      ht x (hu t (Ioo_subset_Icc_self ht) x).ne').hasDerivAt)
    (fun x t ht => (hw t ht).differentiable (by norm_num) x)
    (fun x t ht => (hq' t ht).differentiable (by norm_num) x)
    (fun x t ht => (oju P hlocal c hc hT af6 hE hu
      (by norm_num) ht x).trans
        (add_le_add le_rfl (boc t (Ioo_subset_Icc_self ht) x))) hR
  exact fun t ht x => h x t ht
theorem kXo (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T)) (hT : a < T) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg P.flow K0 K1 K2)
    (hE : dlE P.flow c T K0 K1 K2) {m R0 : ℝ} (hm : 0 < m)
    (oC : ∀ x, m ≤ aoD P c a x)
    (hR : ∀ x, bml P c 1 a x ≤ R0) :
    ∀ t ∈ Icc a T, ∀ x,
      ah2 P.flow c t x ≤
        (R0 + aAS K0 K1 K2 * Real.exp (K2 * (T - a)) / m * (t - a)) *
          Real.exp ((aAS K0 K1 K2 + K2) * (t - a)) := by
  intro t ht x
  have hu : 0 < aoD P c t x := (mul_pos hm (Real.exp_pos _)).trans_le
    (jq4 P hlocal c hc hT af6 hm.le oC t ht x)
  have hu1 := (abs_le.mp (ojw P c hc ht x)).2
  calc
    _ ≤ ati P.flow c 1 t x := oY.fIA P.flow c 1 t x
    _ ≤ bml P c 1 t x :=
      le_div_self (oY.d5I P.flow c (by norm_num : (0 : ℝ) < 1) t x).le hu hu1
    _ ≤ _ := ojy P hlocal c hc hT h0 h1 h2 af6 hE hm oC hR t ht x
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.b2k
variable {d : ℕ} (H : b2k.{u} d)
  {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Ql M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
include H
theorem yyq (K : oz 3 M) (p z : M)
    (aqD : aat K.flow 0 p z 1 ≤ 3)
    (hscalar : ∀ x ∈ (K.flow.metric (-1)).ball z 1,
      (K.flow.connection (-1)).aF x ≤ 2) :
    ∀ y ∈ (K.flow.metric (-1)).ball z (1 / 2),
      aat K.flow 0 p y 2 ≤ dFT := by
  have ko : Icc (0 - (3 : ℝ)) 0 ⊆ Iic (0 : ℝ) := fun _ ht => ht.2
  obtain ⟨L⟩ := H.eTv.m08 M (Iic 0) K.flow 0 3
    (by simp) (by norm_num) ko (H.p24 K ko)
  intro y hy
  obtain ⟨W, hW, hIW, q, hq, ewG, mb6, yyN, oM⟩ :=
    H.yyO K z y hy hscalar
  exact L.yyP (by norm_num) (by simp)
    (fun s hs => show 0 - s ≤ 0 by linarith [hs.1])
    (H.azp 3 M (Iic 0) K.flow).continuousOn
    p z y aqD q hW hIW hq ewG mb6 yyN oM
end PoincareMT.b2k
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {L : Type v} [MetricSpace L]
theorem u9L
    (P : kD.{u}) {t0 t1 : ℝ} (htime : t0 < t1)
    (F : bY 3 M (Icc t0 t1))
    (yZ : ∀ t ∈ Icc t0 t1, ∀ x,
      (F.connection t).aaO x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (adp : ∀ x y z : L, ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      aYZ r t (dist x z) ≤
        aYZ r s (dist x y) + aYZ s t (dist y z))
    (K : Set M) (V : TopologicalSpace.Opens M) (hVK : (V : Set M) ⊆ K)
    (jK : K → b1g L a b) :
    letI := caZ ha hab adp
    (∀ x y : K, edist (jK x) (jK y) = (F.metric t1).edist (x : M) (y : M)) →
    (∀ x : K, ((jK x).2 : ℝ) ∈ Ioo a b) →
    ∀ p : V, 0 < (F.connection t1).aF (p : M) → False := by
  let := caZ ha hab adp
  intro d7 aby p hscalar
  let D (t : ℝ) : aO (ag0 (F.metric t) V) :=
    Classical.choice (ctC (ag0 (F.metric t) V))
  let G : bY 3 V (Icc t0 t1) :=
    F.caM (Subtype.val : V → M)
      (c0U V) D
  have cZi : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : V → M) :=
    contMDiff_subtype_val
  have cgg : ∀ t ∈ Icc t0 t1, ∀ x : V,
      (G.connection t).aaO x := by
    intro t ht x
    apply ((G.connection t).bOd
      (F.connection t) (f := (Subtype.val : V → M)) isOpen_univ
      cZi.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)).mpr
    exact yZ t ht (x : M)
  have fNY : 0 < (G.connection t1).aF p := by
    have yA := (G.connection t1).av9
      (F.connection t1) (f := (Subtype.val : V → M)) isOpen_univ
      cZi.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ p)
    exact yA.symm ▸ hscalar
  let B : ℝ≥0 := ⟨b, (ha.trans_le hab).le⟩
  have hbound (x : b1g L a b) : |(x.2 : ℝ)| ≤ (B : ℝ) := by
    rw [abs_of_nonneg (ha.le.trans x.2.property.1)]
    exact x.2.property.2
  have be4 :
      let j : V → b1g L a b := fun x => jK ⟨x, hVK x.property⟩
      ∀ x z y : V, ∀ᶠ c : ℝ in 𝓝 1, ∃ w : b1g L a b,
        dist (j x) w ^ 2 = c ^ 2 * ((j z).2 : ℝ) ^ 2 + ((j x).2 : ℝ) ^ 2 -
          c * (((j z).2 : ℝ) ^ 2 + ((j x).2 : ℝ) ^ 2 - dist (j x) (j z) ^ 2) ∧
        dist (j y) w ^ 2 = c ^ 2 * ((j z).2 : ℝ) ^ 2 + ((j y).2 : ℝ) ^ 2 -
          c * (((j z).2 : ℝ) ^ 2 + ((j y).2 : ℝ) ^ 2 - dist (j y) (j z) ^ 2) := by
    intro j x z y
    exact u9U ha hab adp
      (j x) (j z) (j y) (aby ⟨z, hVK z.property⟩)
  obtain ⟨zO, afR, _hsmooth⟩ := u9V
    (F.metric t1) K V hVK jK d7 (fun x => (x.2 : ℝ))
    (oPK ha hab adp) hbound be4
  exact u9u P htime G cgg
    (fun x : V => ((jK ⟨x, hVK x.property⟩).2 : ℝ) ^ 2 / 2)
    zO afR p fNY
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.nF
private theorem vrn
    {Y : Type*} (z : Fin 3 → Y) (hz : Function.Injective z) (x y : Y) :
    ∃ i, z i ≠ x ∧ z i ≠ y := by
  classical
  by_contra h
  have ae5 (i : Fin 3) : z i = x ∨ z i = y := by
    by_cases hix : z i = x
    · exact Or.inl hix
    · right
      by_contra hiy
      exact h ⟨i, hix, hiy⟩
  have h01 : z 0 ≠ z 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hz h)
  have h02 : z 0 ≠ z 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hz h)
  have h12 : z 1 ≠ z 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hz h)
  rcases ae5 0 with h0 | h0 <;>
    rcases ae5 1 with h1 | h1 <;>
    rcases ae5 2 with h2 | h2
  all_goals first
    | exact h01 (h0.trans h1.symm)
    | exact h02 (h0.trans h2.symm)
    | exact h12 (h1.trans h2.symm)
private theorem oV5
    {Y : Type*} [MetricSpace Y] {S : Set ℝ} {gamma : ℝ → Y}
    (d7 : ∀ s ∈ S, ∀ t ∈ S, dist (gamma s) (gamma t) = |s - t|) :
    Qg gamma S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have fPr : Isometry (fun t : S => gamma t.1) := by
    apply Isometry.of_dist_eq
    intro s t
    change dist (gamma s.1) (gamma t.1) = dist s.1 t.1
    simpa only [Real.dist_eq] using d7 s.1 s.2 t.1 t.2
  exact fPr.continuous
variable {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem vro
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) {a : ℝ} {gamma : ℝ → U}, 0 < a →
      (∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
        dist (gamma s) (gamma t) = |s - t|) →
      (∀ t ∈ Ico (0 : ℝ) a,
        dist (gamma t : UniformSpace.Completion U) E = a - t) →
      ∃ q : U,
        a / 4 < dist (q : UniformSpace.Completion U) E ∧
        dist (q : UniformSpace.Completion U) E < 3 * a / 4 ∧
        q ∉ gamma '' Ico (0 : ℝ) a := by
  let := aD6 g U hfinite
  intro E a gamma ha d7 aao
  let gU := ag0 g U
  have hmid : a / 2 ∈ Ico (0 : ℝ) a := ⟨(half_pos ha).le, half_lt_self ha⟩
  obtain ⟨delta, hdelta, aGb, z, hz, vrp⟩ :=
    gU.vqv (gamma (a / 2))
      (show 0 < a / 4 by positivity)
  have a49 (x y : U) : gU.edist x y = ENNReal.ofReal (dist x y) := by
    rw [a2Z, ← fg9 g U hfinite,
      edist_dist]
  have fCP (i : Fin 3) : dist (gamma (a / 2)) (z i) = delta := by
    have h := vrp i
    rw [a49] at h
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg hdelta.le).mp h
  obtain ⟨i, vrq, vrr⟩ := vrn z hz
    (gamma (a / 2 - delta)) (gamma (a / 2 + delta))
  have hoff : z i ∉ gamma '' Ico (0 : ℝ) a := by
    rintro ⟨t, ht, htz⟩
    have igB : |a / 2 - t| = delta := by
      rw [← d7 (a / 2) hmid t ht, htz]
      exact fCP i
    rcases (abs_eq hdelta.le).mp igB with aec | aeB
    · have htime : t = a / 2 - delta := by linarith only [aec]
      exact vrq (htz.symm.trans (congrArg gamma htime))
    · have htime : t = a / 2 + delta := by linarith only [aeB]
      exact vrr (htz.symm.trans (congrArg gamma htime))
  have ads := abs_dist_sub_le (z i : UniformSpace.Completion U)
    (gamma (a / 2) : UniformSpace.Completion U) E
  rw [UniformSpace.Completion.dist_eq, dist_comm (z i) (gamma (a / 2)),
    fCP i, aao (a / 2) hmid] at ads
  obtain ⟨hlo, hhi⟩ := abs_le.mp ads
  exact ⟨z i, by linarith only [hlo, aGb],
    by linarith only [hhi, aGb], hoff⟩
theorem vrs
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ {a b : ℝ} {gamma mu : ℝ → U}, 0 < b → b < a →
      (∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
        dist (gamma s) (gamma t) = |s - t|) →
      (∀ s ∈ Ico (0 : ℝ) b, ∀ t ∈ Ico (0 : ℝ) b,
        dist (mu s) (mu t) = |s - t|) →
      mu 0 ∉ gamma '' Ico (0 : ℝ) a →
      ∀ c : ℝ, 0 < c → ∃ s ∈ Ioo (0 : ℝ) (min c b),
        gamma (a - s) ≠ mu (b - s) := by
  classical
  let := aD6 g U hfinite
  intro a b gamma mu hb hba kN hmu hoff c hc
  let gU := ag0 g U
  let G : ℝ → U := fun s => gamma (a - s)
  let H : ℝ → U := fun s => mu (b - s)
  have feT := (jD6 g U hfinite kN).1
  have vrt := (jD6 g U hfinite hmu).1
  have hG : gU.og G (Ioo (0 : ℝ) b) := by
    intro s hs
    have ht : a - s ∈ Ioo (0 : ℝ) a := by
      constructor <;> linarith only [hba, hs.1, hs.2]
    simpa only [G, neg_one_mul, neg_add_eq_sub] using
      feT.bip (-1) a s
        (by simpa only [Set.mem_preimage, neg_one_mul, neg_add_eq_sub] using ht)
  have hH : gU.og H (Ioo (0 : ℝ) b) := by
    intro s hs
    have ht : b - s ∈ Ioo (0 : ℝ) b := by
      constructor <;> linarith only [hs.1, hs.2]
    simpa only [H, neg_one_mul, neg_add_eq_sub] using
      vrt.bip (-1) b s
        (by simpa only [Set.mem_preimage, neg_one_mul, neg_add_eq_sub] using ht)
  by_contra hnone
  have vru : EqOn G H (Ioo (0 : ℝ) (min c b)) := by
    intro s hs
    by_contra hne
    exact hnone ⟨s, hs, hne⟩
  have hmin : 0 < min c b := lt_min hc hb
  have htime : min c b / 2 ∈ Ioo (0 : ℝ) b :=
    ⟨half_pos hmin, (half_lt_self hmin).trans_le (min_le_right _ _)⟩
  have iJ : G =ᶠ[𝓝 (min c b / 2)] H := by
    filter_upwards [Ioo_mem_nhds (half_pos hmin) (half_lt_self hmin)] with s hs
    exact vru hs
  have heq := hG.eok hH (convex_Ioo (0 : ℝ) b).isPreconnected
    htime iJ
  have iak := oV5 kN
  have vrv := oV5 hmu
  have vrw : ContinuousOn G (Icc (b / 2) b) :=
    iak.comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => ⟨by linarith only [hba, hs.2], by linarith only [hb, hs.1]⟩)
  have vrx : ContinuousOn H (Icc (b / 2) b) :=
    vrv.comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => ⟨sub_nonneg.mpr hs.2, by linarith only [hb, hs.1]⟩)
  have vry : EqOn G H (Ioo (b / 2) b) :=
    fun s hs => heq ⟨(half_pos hb).trans hs.1, hs.2⟩
  have vrz : EqOn G H (Icc (b / 2) b) :=
    vry.of_subset_closure vrw vrx Ioo_subset_Icc_self (by
      rw [closure_Ioo (half_lt_self hb).ne])
  have j6 := vrz (show b ∈ Icc (b / 2) b from
    ⟨(half_lt_self hb).le, le_rfl⟩)
  change gamma (a - b) = mu (b - b) at j6
  rw [sub_self] at j6
  exact hoff ⟨a - b, ⟨(sub_pos.mpr hba).le, sub_lt_self a hb⟩, j6⟩
theorem vrA
    {g : RiemannianMetric 3 M} {X : Set M}
    (T : auu g X) (C : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ), 0 < alpha →
      E ∉ Set.range ((↑) : U → UniformSpace.Completion U) →
      let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
      (∀ p : U, r p < alpha → 0 < f p) →
      (∀ p : U, 0 < f p → ∃ gamma : ℝ → U,
        gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
        (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
          dist (gamma s) (gamma t) = |s - t|) ∧
        (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
        ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (C.inverse (gamma t)).2) →
      ∃ p q : U, ∃ gamma mu : ℝ → U,
        0 < r p ∧ r p < alpha / 4 ∧ r p / 4 < r q ∧ r q < 3 * r p / 4 ∧
        (gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
          (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
            dist (gamma s) (gamma t) = |s - t|) ∧
          (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
          ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (C.inverse (gamma t)).2) ∧
        (mu 0 = q ∧ Isometry (fun t : Ico (0 : ℝ) (r q) => mu t.1) ∧
          (∀ s ∈ Ico (0 : ℝ) (r q), ∀ t ∈ Ico (0 : ℝ) (r q),
            dist (mu s) (mu t) = |s - t|) ∧
          (∀ t ∈ Ico (0 : ℝ) (r q), r (mu t) = r q - t) ∧
          ∀ t ∈ Ico (0 : ℝ) (r q), (3 / 4 : ℝ) ≤ (C.inverse (mu t)).2) ∧
        q ∉ gamma '' Ico (0 : ℝ) (r p) ∧
        ∀ c : ℝ, 0 < c → ∃ s ∈ Ioo (0 : ℝ) (min c (r q)),
          gamma (r p - s) ≠ mu (r q - s) := by
  classical
  let := aD6 g U hfinite
  intro E alpha aal abY
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  dsimp only
  intro avZ dAv
  have mo (x : U) : 0 < r x :=
    dist_pos.mpr fun hx => abY ⟨x, hx⟩
  obtain ⟨p, hp⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt E
    (show 0 < alpha / 4 by positivity)
  have igC : r p < alpha / 4 := by
    simpa only [r, dist_comm E (p : UniformSpace.Completion U)] using hp
  have fPs : 0 < r p := mo p
  have gyg : r p < alpha := by linarith only [igC, aal]
  obtain ⟨gamma, axj, lrY, eQg, da9, fNZ⟩ :=
    dAv p (avZ p gyg)
  obtain ⟨q, jD7, jD8, hoff⟩ :=
    vro g U hfinite E fPs
      eQg da9
  have lrZ : 0 < r q := (by positivity : 0 < r p / 4).trans jD7
  have hqp : r q < r p := by linarith only [jD8, fPs]
  have lnY : r q < alpha := hqp.trans gyg
  obtain ⟨mu, eQh, vrB, gzi, ePB, igD⟩ :=
    dAv q (avZ q lnY)
  refine ⟨p, q, gamma, mu, fPs, igC, jD7, jD8,
    ⟨axj, lrY, eQg, da9, fNZ⟩,
    ⟨eQh, vrB, gzi, ePB, igD⟩, hoff, ?_⟩
  apply vrs g U hfinite lrZ hqp
    eQg gzi
  simpa only [eQh] using hoff
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
theorem vqy :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [Ql M] [Qr M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (H : avV g) (_R : cIv g H),
        H.epsilon ≤ l8 →
        ∀ (Q A : ℝ) (η : ℝ → M) (a b : ℝ), 0 < Q → a ≤ b →
          Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) → MapsTo η (Icc a b) H.X →
          g.pathELength η a b < ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) →
          D.aF (η a) = 8 * Q →
          32 * (max H.aan 2) ^ 4 * Q < D.aF (η b) →
          ∃ U : Set M, IsOpen U ∧ H.X ⊆ U ∧
            ∃ γ : ℝ → M,
              D.aF (γ 0) ≤ 8 * max H.aan 2 * Q ∧
              32 * (max H.aan 2) ^ 3 * Q < D.aF (γ 1) ∧
              D.aF (η b) ≤ max H.aan 2 * D.aF (γ 1) ∧
              Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
              MapsTo γ (Icc (0 : ℝ) 1) U ∧
              g.pathELength γ 0 1 = adk g U (γ 0) (γ 1) ∧
              g.pathELength γ 0 1 ≠ ⊤ ∧
              g.pathELength γ 0 1 <
                ENNReal.ofReal ((A + 2 * bhq H.epsilon H.aan) *
                  Q ^ (-1 / 2 : ℝ)) := by
  classical
  obtain ⟨byq, aIi, vqR, ajU⟩ := vhQ.{u}
  obtain ⟨cHi, alq, _, vqS⟩ := vqT.{u}
  obtain ⟨dB1, a8C, _, vqU⟩ := vqV.{u}
  obtain ⟨b1j, aF8, _, vqW⟩ := vqX.{u}
  let l8 := min byq (min cHi (min dB1 b1j))
  refine ⟨l8, lt_min aIi (lt_min alq (lt_min a8C aF8)),
    (min_le_left _ _).trans vqR, ?_⟩
  intro M _ _ _ _ _ _ _ g D H R cQ Q A η a b hQ hab hη hηX hηL hz hy
  have vqY : H.epsilon ≤ byq := cQ.trans (min_le_left _ _)
  have vqZ : H.epsilon ≤ cHi :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have lrN : H.epsilon ≤ dB1 :=
    cQ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have d6D : H.epsilon ≤ b1j :=
    cQ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let B := max H.aan 2
  have hB : 1 ≤ B := le_trans (by norm_num) (le_max_right H.aan 2)
  have cF7 : 0 ≤ B := le_trans zero_le_one hB
  have hC2 : H.aan ^ 2 ≤ B ^ 2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self H.axN.le (le_max_left H.aan 2)
  have vq0 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have vq1 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have abo : H.aan ^ 2 * D.aF (η a) < D.aF (η b) := by
    calc
      H.aan ^ 2 * D.aF (η a) = H.aan ^ 2 * (8 * Q) := by
        rw [hz]
      _ ≤ B ^ 2 * (8 * Q) := mul_le_mul_of_nonneg_right hC2 (by positivity)
      _ ≤ B ^ 4 * (8 * Q) := mul_le_mul_of_nonneg_right vq0 (by positivity)
      _ ≤ 32 * B ^ 4 * Q := by nlinarith only [mul_nonneg (pow_nonneg cF7 4) hQ.le]
      _ < D.aF (η b) := hy
  have hshape := vq2 H D R
    (hηX (left_mem_Icc.mpr hab)) (hηX (right_mem_Icc.mpr hab)) abo
  have hfinite : g.pathELength η a b ≠ ⊤ := ne_top_of_lt (hηL.trans_le le_top)
  have nW : D.aF (η a) ≤ 8 * B * Q := by
    rw [hz]
    nlinarith only [mul_le_mul_of_nonneg_right hB hQ.le]
  have tW : 32 * B ^ 3 * Q < D.aF (η b) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left vq1 (by norm_num : (0 : ℝ) ≤ 32)) hQ.le).trans_lt hy
  have vq3 : 0 < D.aF (η b) :=
    lt_of_le_of_lt (by positivity : 0 ≤ 32 * B ^ 4 * Q) hy
  have mK : D.aF (η b) ≤ B * D.aF (η b) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hB vq3.le
  have uj : g.pathELength η a b <
      ENNReal.ofReal ((A + 2 * bhq H.epsilon H.aan) *
        Q ^ (-1 / 2 : ℝ)) := by
    apply hηL.trans_le
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hQ.le _)
    linarith only [oTk (C := H.aan) H.epsilon_pos]
  rcases R with ⟨region, lV⟩
  cases region with
  | cRN _ _ _ _ _ _ => exact False.elim hshape
  | dCc _ _ => exact False.elim hshape
  | cRO T _ _ an4 =>
      obtain ⟨γ, hγ0, hγ1, hγ, hγU, hmin, cl7, hle⟩ :=
        T.lpi hab hη (fun t ht => an4 (hηX ht)) hfinite
      refine ⟨T.carrier, T.ifJ, an4, γ, ?_, ?_, ?_,
        hγ, hγU, ?_, cl7, hle.trans_lt uj⟩
      · simpa only [hγ0] using nW
      · simpa only [hγ1] using tW
      · simpa only [hγ1] using mK
      · simpa only [hγ0, hγ1] using hmin
  | fibration T =>
      have an4 : H.X ⊆ T.carrier := lV.2
      obtain ⟨γ, hγ0, hγ1, hγ, hγU, hmin, cl7, hle⟩ :=
        T.lpi hab hη (fun t ht => an4 (hηX ht)) hfinite
      refine ⟨T.carrier, T.ifJ, an4, γ, ?_, ?_, ?_,
        hγ, hγU, ?_, cl7, hle.trans_lt uj⟩
      · simpa only [hγ0] using nW
      · simpa only [hγ1] using tW
      · simpa only [hγ1] using mK
      · simpa only [hγ0, hγ1] using hmin
  | iG T =>
      have hepsilon : T.epsilon = H.epsilon := lV
      obtain ⟨_, _, _, _, γ, _, _, hlo, hhi, acM, hγ, hγU, hmin, cl7, hbound⟩ :=
        ajU M g D H.X T (hepsilon.trans_le vqY) H.aan Q A η a b hQ hab hη
          (fun t ht => T.aCA (hηX ht)) hηL hz hy
      refine ⟨T.carrier, T.rO, T.aCA, γ, hlo, hhi, acM,
        hγ, hγU, hmin, cl7, ?_⟩
      simpa only [hepsilon] using hbound
  | dRQ T an4 =>
      obtain ⟨_, hepsilon, hcap, _⟩ := lV
      have hopen : IsOpen T.carrier := by
        rw [T.aCZ_union]
        exact T.cap.rO.union T.iG.rO
      have hηU : MapsTo η (Icc a b) T.carrier := fun t ht => an4 (hηX ht)
      have hpa : η a ∈ T.cap.carrier ∪ T.iG.carrier := by
        rw [← T.aCZ_union]
        exact hηU (left_mem_Icc.mpr hab)
      have hpb : η b ∈ T.cap.carrier ∪ T.iG.carrier := by
        rw [← T.aCZ_union]
        exact hηU (right_mem_Icc.mpr hab)
      by_cases bCD : η a ∈ T.cap.carrier
      · by_cases bqO : η b ∈ T.cap.carrier
        · have hbound := T.cap.lrO T.cap D hcap hcap
            ⟨η a, bCD, bCD⟩ (Or.inl bCD) (Or.inl bqO)
          exact False.elim ((not_lt_of_ge hbound) abo)
        · obtain ⟨_, _, _, _, γ, _, _, hlo, hhi, acM, hγ, hγU, hmin, cl7, hbound⟩ :=
            vqS M g D T (hepsilon.trans_le vqZ) H.aan Q A η a b
              hcap hQ hab hη hηU bCD (hpb.resolve_left bqO) hηL hz hy
          refine ⟨T.carrier, hopen, an4, γ, hlo, hhi, acM,
            hγ, hγU, hmin, cl7, ?_⟩
          simpa only [hepsilon] using hbound
      · by_cases bqO : η b ∈ T.cap.carrier
        · obtain ⟨_, _, _, _, γ, _, _, hlo, hhi, acM, hγ, hγU, hmin, cl7, hbound⟩ :=
            vqU M g D T (hepsilon.trans_le lrN) H.aan Q A η a b
              hcap hQ hab hη hηU (hpa.resolve_left bCD) bqO hηL hz hy
          refine ⟨T.carrier, hopen, an4, γ, hlo, hhi, acM,
            hγ, hγU, hmin, cl7, ?_⟩
          simpa only [hepsilon] using hbound
        · obtain ⟨_, _, _, _, γ, _, _, hlo, hhi, acM, hγ, hγU, hmin, cl7, hbound⟩ :=
            vqW M g D T (hepsilon.trans_le d6D) H.aan Q A η a b
              hcap hQ hab hη hηU (hpa.resolve_left bCD) (hpb.resolve_left bqO) hηL hz hy
          refine ⟨T.carrier, hopen, an4, γ, hlo, hhi, acM,
            hγ, hγU, hmin, cl7, ?_⟩
          simpa only [hepsilon] using hbound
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
  [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem veD
    (T : auu g X) (C : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = C.tail true (1 / 2))
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ E : UniformSpace.Completion U,
      (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
        ∀ x : U, c < (C.inverse x).2 →
          dist (x : UniformSpace.Completion U) E < eta) →
      ∀ {b B : ℝ} {mu : ℝ → U}, 0 < B → B < b →
      (∀ s ∈ Ico (0 : ℝ) b, ∀ t ∈ Ico (0 : ℝ) b,
        dist (mu s) (mu t) = |s - t|) →
      (∀ s ∈ Ico (0 : ℝ) b,
        dist (mu s : UniformSpace.Completion U) E = b - s) →
      ∀ {arc : ℕ → ℝ → U} {length : ℕ → ℝ} {q : ℕ → U},
        (∀ n, 0 < length n) →
        Tendsto length atTop (𝓝 B) →
        Tendsto (fun n => dist (q n : UniformSpace.Completion U) E) atTop (𝓝 0) →
        (∀ n, arc n 0 = mu (b - B)) →
        (∀ n, arc n (length n) = q n) →
        (∀ n, ∀ s ∈ Icc (0 : ℝ) (length n),
          ∀ t ∈ Icc (0 : ℝ) (length n), dist (arc n s) (arc n t) = |s - t|) →
        (∀ n, ∀ t ∈ Icc (0 : ℝ) (length n),
          (3 / 4 : ℝ) ≤ (C.inverse (arc n t)).2) →
        ∀ t ∈ Ico (0 : ℝ) B,
          Tendsto (fun n => arc n t) (hyperfilter ℕ : Filter ℕ)
            (𝓝 (mu (b - B + t))) := by
  let := aD6 g U hfinite
  intro E htail b B mu hB hBb hmu ePB
    arc length q cgo uj aDz axB ao4 etf gyh
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  have afe : Continuous r :=
    (UniformSpace.Completion.continuous_coe U).dist continuous_const
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact C.c0Y true (by norm_num) (by norm_num)
  have vsW : r (mu (b - B)) = B := by
    dsimp [r]
    rw [ePB (b - B) ⟨by linarith, by linarith⟩]
    ring
  have adp (x y : U) : |r x - r y| ≤ dist x y := by
    simpa only [UniformSpace.Completion.dist_eq] using
      abs_dist_sub_le (x : UniformSpace.Completion U) (y : UniformSpace.Completion U) E
  have ig5 (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (length n)) :
      B - t ≤ r (arc n t) ∧ r (arc n t) ≤ length n - t + r (q n) := by
    have hstart := etf n 0 ⟨le_rfl, (cgo n).le⟩ t ht
    rw [axB n] at hstart
    have cAg : dist (mu (b - B)) (arc n t) = t := by
      simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hstart
    have j6 := etf n t ht (length n) ⟨(cgo n).le, le_rfl⟩
    rw [ao4 n] at j6
    have bvD : dist (arc n t) (q n) = length n - t := by
      simpa only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using j6
    have nW := (le_abs_self (r (mu (b - B)) - r (arc n t))).trans
      (adp (mu (b - B)) (arc n t))
    have apz := (le_abs_self (r (arc n t) - r (q n))).trans
      (adp (arc n t) (q n))
    rw [vsW, cAg] at nW
    rw [bvD] at apz
    constructor <;> linarith
  have hprefix : ∀ T0 : ℝ, 0 < T0 → T0 < B →
      ∃ K : Set U, IsCompact K ∧
        ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) T0, arc n t ∈ K := by
    intro T0 _hT0 oWv
    obtain ⟨d, _hdhalf, hd1, avF⟩ := htail ((B - T0) / 2)
      (half_pos (sub_pos.mpr oWv))
    let upper : ℝ := max d (3 / 4 : ℝ)
    have j4 : upper < 1 := max_lt hd1 (by norm_num)
    have dza : IsCompact (C.bTj (3 / 4) upper) :=
      C.etu (by norm_num) j4
    have hKU : C.bTj (3 / 4) upper ⊆ (U : Set M) := by
      intro x hx
      have eQo := (C.b1o (by norm_num) j4).mp hx
      rw [hU]
      exact (C.aIl true (by norm_num) (by norm_num)).mpr
        ⟨eQo.1, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le eQo.2.1⟩
    let K : Set U := (Subtype.val : U → M) ⁻¹' C.bTj (3 / 4) upper
    have hK : IsCompact K :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' dza
        (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
    refine ⟨K, hK, ?_⟩
    filter_upwards [uj.eventually (lt_mem_nhds oWv)] with n hn
    intro t ht
    have htime : t ∈ Icc (0 : ℝ) (length n) := ⟨ht.1, ht.2.trans hn.le⟩
    have hbound := (ig5 n t htime).1
    have lsx : (C.inverse (arc n t)).2 ≤ d := by
      apply le_of_not_gt
      intro tW
      have cQ := avF (arc n t) tW
      change r (arc n t) < (B - T0) / 2 at cQ
      linarith [ht.2]
    change (arc n t : M) ∈ C.bTj (3 / 4) upper
    exact (C.b1o (by norm_num) j4).mpr
      ⟨hUV (arc n t).property, gyh n t htime,
        lsx.trans (le_max_left _ _)⟩
  obtain ⟨sigma, bb1, _hsigmaIsometry, jEf, oWw⟩ :=
    oRw hB uj
      (Eventually.of_forall axB) hprefix etf
  have lsr : ∀ t ∈ Ico (0 : ℝ) B, r (sigma t) = B - t := by
    apply oRx (r := r) afe
      uj aDz oWw
    intro t ht
    exact (uj.eventually (lt_mem_nhds ht.2)).mono fun n hn =>
      ig5 n t ⟨ht.1, hn.le⟩
  have b0R : b - (b - B) = B := by ring
  have heq : ∀ t ∈ Ico (0 : ℝ) B, sigma t = mu (b - B + t) := by
    have h := vsy g U hfinite E
      (a := b) (t0 := b - B) (gamma := mu) (sigma := sigma)
      ⟨by linarith, by linarith⟩ bb1 hmu
      (by simpa only [b0R] using jEf) ePB
      (by simpa only [b0R] using lsr)
    simpa only [b0R] using h
  intro t ht
  simpa only [heq t ht] using oWw t ht
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
theorem vmO :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Ql M] [Qr M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon = N'.epsilon → N.epsilon ≤ l8 →
        ∀ (γ : ℝ → M) (s c : ℝ), s < c →
          Qg γ (Icc s c) → γ s = N.center → γ c = N'.center →
          MapsTo γ (Ico s c) N.carrier → N'.center ∈ frontier N.carrier →
          ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
            ∃ v ∈ Ioo s c,
              sigma * (N.dD (γ v)).2 = 509 * N.epsilon⁻¹ / 512 ∧
              (∀ t ∈ Ioo v c, 509 * N.epsilon⁻¹ / 512 <
                sigma * (N.dD (γ t)).2) ∧
              N'.center ∈ closure (b1v N sigma
                (127 * N.epsilon⁻¹ / 128) N.epsilon⁻¹) ∧
              N'.center ∈ closure (b1v N sigma
                (255 * N.epsilon⁻¹ / 256) N.epsilon⁻¹) ∧
              b1v N sigma (127 * N.epsilon⁻¹ / 128) N.epsilon⁻¹ ⊆
                N'.region (-(N'.epsilon⁻¹ / 2)) (N'.epsilon⁻¹ / 2) ∧
              ∃ phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
                (∀ p, phi p = (N'.dD
                  (N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256)))).1) ∧
                ∃ f : aZ → ℝ,
                  Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
                  (∀ p, |f p| < 7 * N'.epsilon⁻¹ / 8) ∧
                  (∀ p, N.cO (phi.symm p, sigma * (255 * N.epsilon⁻¹ / 256)) =
                    N'.cO (p, f p)) ∧
                  range (fun p : aZ =>
                    N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256))) =
                    range (fun p : aZ => N'.cO (p, f p)) ∧
                  at2 N.carrier
                    (range (fun p : aZ =>
                      N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256))))
                    N.lK ∧
                  at2 N'.carrier
                    (range (fun p : aZ =>
                      N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256))))
                    N'.lK ∧
                  Qg (a1L N' f) N'.carrier ∧
                  (∀ x ∈ N'.carrier, a1L N' f x = 0 ↔
                    x ∈ range (fun p : aZ =>
                      N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256)))) ∧
                  IsOpen (N'.carrier ∩ a1L N' f ⁻¹' Iio 0) ∧
                  IsOpen (N'.carrier ∩ a1L N' f ⁻¹' Ioi 0) ∧
                  Disjoint (N'.carrier ∩ a1L N' f ⁻¹' Iio 0)
                    (N'.carrier ∩ a1L N' f ⁻¹' Ioi 0) ∧
                  (N'.carrier ∩ a1L N' f ⁻¹' Iio 0) ∪
                      (N'.carrier ∩ a1L N' f ⁻¹' Ioi 0) =
                    N'.carrier \ range (fun p : aZ =>
                      N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256))) ∧
                  ∃ kappa : ℝ, (kappa = 1 ∨ kappa = -1) ∧
                    0 < kappa * a1L N' f N'.center ∧
                    (∀ x ∈ b1v N sigma
                      (127 * N.epsilon⁻¹ / 128) N.epsilon⁻¹,
                      (0 < kappa * a1L N' f x ↔
                        255 * N.epsilon⁻¹ / 256 < sigma * (N.dD x).2) ∧
                      (kappa * a1L N' f x < 0 ↔
                        sigma * (N.dD x).2 < 255 * N.epsilon⁻¹ / 256)) ∧
                    MapsTo γ (Icc v c) N'.carrier ∧
                    kappa * a1L N' f (γ v) < 0 ∧
                    0 < kappa * a1L N' f (γ c) ∧
                    (∃ t ∈ Ioo v c, γ t ∈ range (fun p : aZ =>
                      N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256)))) ∧
                    ∀ (η : ℝ → M) (a b : ℝ), a ≤ b →
                      Qg η (Icc a b) → MapsTo η (Icc a b) N'.carrier →
                      kappa * a1L N' f (η a) < 0 →
                      0 < kappa * a1L N' f (η b) →
                      ∃ t ∈ Ioo a b, η t ∈ range (fun p : aZ =>
                        N.cO (p, sigma * (255 * N.epsilon⁻¹ / 256))) := by
  obtain ⟨bg9, hCpos, cz5, w7⟩ :=
    vvF.{u}
  obtain ⟨baE, bbN, _, r7⟩ := jDR.{u}
  refine ⟨min bg9 baE, lt_min hCpos bbN,
    (min_le_left _ _).trans cz5, ?_⟩
  intro M _ _ _ _ _ _ _ g D N N' heq cQ γ s c hsc hγ hγs hγc lU cW
  let A := N.epsilon⁻¹
  have hA : 0 < A := inv_pos.mpr N.epsilon_pos
  have hout : N'.center ∉ N.carrier := by
    rw [frontier, N.rO.interior_eq] at cW
    exact cW.2
  have vvG : γ c ∉ N.carrier := by simpa only [hγc] using hout
  obtain ⟨sigma, oO, w, hw, jDs, ihQ⟩ :=
    vuM N hsc hγ hγs lU vvG
      (show 0 < 511 * A / 512 by positivity)
      (show 511 * A / 512 < N.epsilon⁻¹ by change 511 * A / 512 < A; linarith)
  have ltk (t : ℝ) (ht : t ∈ Ico s c) :
      sigma * (N.dD (γ t)).2 ∈ Ioo (-A) A :=
    vuQ N oO (lU ht)
  have mJ : Qg
      (fun t => sigma * (N.dD (γ t)).2) (Icc s w) :=
    continuousOn_const.mul (continuous_snd.comp_continuousOn
      (N.afX.continuousOn.comp
        (hγ.mono (Icc_subset_Icc le_rfl hw.2.le))
        (fun t ht => lU ⟨ht.1, ht.2.trans_lt hw.2⟩)))
  have hzero : sigma * (N.dD (γ s)).2 = 0 := by
    rw [hγs, (N.bqW
      (N.abQ N.aay)).mp N.aay,
      mul_zero]
  obtain ⟨v, hv, etO, vvH⟩ := gxA hw.1.le mJ
    (show sigma * (N.dD (γ s)).2 ≤ 509 * A / 512 by
      rw [hzero]; positivity)
    (show 509 * A / 512 < sigma * (N.dD (γ w)).2 by
      rw [jDs]; linarith)
  have hsv : s < v := lt_of_le_of_ne hv.1 (by
    intro he
    subst v
    rw [hzero] at etO
    linarith)
  have hvc : v < c := hv.2.trans_lt hw.2
  have aw7 (t : ℝ) (ht : t ∈ Ioo v c) :
      509 * A / 512 < sigma * (N.dD (γ t)).2 := by
    by_cases htw : t ≤ w
    · exact vvH t ⟨ht.1, htw⟩
    · have h := ihQ t ⟨lt_of_not_ge htw, ht.2⟩
      linarith
  have vvI : MapsTo γ (Ioo w c) (b1v N sigma (255 * A / 256) A) := by
    intro t ht
    have htc : t ∈ Ico s c := ⟨hw.1.le.trans ht.1.le, ht.2⟩
    refine ⟨lU htc, ?_, (ltk t htc).2⟩
    have h := ihQ t ht
    linarith
  have vvJ : c ∈ closure (Ioo w c) := by
    rw [closure_Ioo hw.2.ne]
    exact right_mem_Icc.mpr hw.2.le
  have ltl : N'.center ∈ closure (b1v N sigma (255 * A / 256) A) := by
    have h := ((hγ c (right_mem_Icc.mpr hsc.le)).mono
      (fun t (ht : t ∈ Ioo w c) => ⟨hw.1.le.trans ht.1.le, ht.2.le⟩)).mem_closure
        vvJ vvI
    simpa only [hγc] using h
  have hOT : b1v N sigma (255 * A / 256) A ⊆
      b1v N sigma (127 * A / 128) A := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  have eQs := closure_mono hOT ltl
  have hcap : b1v N sigma (127 * A / 128) A ⊆
      N'.region (-(N'.epsilon⁻¹ / 2)) (N'.epsilon⁻¹ / 2) := by
    rcases oO with hs | hs
    · rw [hs, if8] at eQs ⊢
      exact (w7 M g D N N' heq (cQ.trans (min_le_left _ _))
        (127 * A / 128) A (by change A - 127 * A / 128 ≤ A / 128; linarith)
        eQs).2
    · rw [hs, jDu] at eQs ⊢
      exact (w7 M g D N N' heq (cQ.trans (min_le_left _ _))
        (-A) (-(127 * A / 128))
        (by change -(127 * A / 128) - -A ≤ A / 128; linarith) eQs).2
  have ha : sigma * (255 * A / 256) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    change -A < sigma * (255 * A / 256) ∧ sigma * (255 * A / 256) < A
    rcases oO with rfl | rfl <;> constructor <;> nlinarith
  have hS (p : aZ) :
      N.cO (p, sigma * (255 * A / 256)) ∈
        b1v N sigma (127 * A / 128) A := by
    have hN := N.acj (z := (p, sigma * (255 * A / 256)))
      ⟨mem_univ p, ha⟩
    have hz := (ls8 N oO ha hN).mp ⟨p, rfl⟩
    exact ⟨hN, by rw [hz]; linarith, by rw [hz]; linarith⟩
  let p0 : aZ := (N.dD N.center).1
  have hp0 := hcap (hS p0)
  have jEx : N.epsilon ≤ baE := cQ.trans (min_le_right _ _)
  have vvK : N'.epsilon ≤ baE := heq ▸ jEx
  obtain ⟨phi, jw, f, hf, adr, hpoint, hrange⟩ := r7 M g D N' N
    vvK jEx (sigma * (255 * A / 256)) ha p0 hp0.1
    (by apply abs_le.mpr; constructor <;> linarith [hp0.2.1, hp0.2.2,
      inv_pos.mpr N'.epsilon_pos])
  have avs (p : aZ) : f p ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ := by
    have h := abs_lt.mp (adr p)
    constructor <;> linarith [h.1, h.2, inv_pos.mpr N'.epsilon_pos]
  have hiso : at2 N.carrier
      (range (fun p : aZ => N.cO (p, sigma * (255 * A / 256))))
      N.lK :=
    gyJ N (fun _ => sigma * (255 * A / 256))
      contMDiff_const (fun _ => ha)
  have vvL : at2 N'.carrier
      (range (fun p : aZ => N.cO (p, sigma * (255 * A / 256))))
      N'.lK := by
    rw [hrange]
    exact gyJ N' f hf avs
  have cAY (x : M) (hx : x ∈ N'.carrier) : a1L N' f x = 0 ↔
      x ∈ range (fun p : aZ => N.cO (p, sigma * (255 * A / 256))) := by
    rw [hrange]
    exact eQb N' avs hx
  obtain ⟨aec, aeB, hdisjoint, hunion⟩ := vuP N' hf avs
  rw [← hrange] at hunion
  obtain ⟨kappa, aaS, oXg, aRQ⟩ := vvi N N' oO
    (lo := 127 * A / 128) (a := 255 * A / 256) (hi := A)
    (by change -A ≤ 127 * A / 128; linarith) le_rfl (by linarith) (by linarith)
    hf avs hrange (fun x hx => (hcap hx).1) ltl hout
  have hvT : γ v ∈ b1v N sigma (127 * A / 128) A := by
    exact ⟨lU ⟨hsv.le, hvc⟩, by rw [etO]; linarith,
      (ltk v ⟨hsv.le, hvc⟩).2⟩
  have oXh : MapsTo γ (Icc v c) N'.carrier := by
    intro t ht
    by_cases htc : t = c
    · subst t
      rw [hγc]
      exact N'.abQ N'.aay
    · have bLf : t < c := lt_of_le_of_ne ht.2 htc
      by_cases htv : t = v
      · subst t
        exact (hcap hvT).1
      · have kUA : v < t := lt_of_le_of_ne ht.1 (Ne.symm htv)
        exact (hcap ⟨lU ⟨hsv.le.trans ht.1, bLf⟩,
          by linarith [aw7 t ⟨kUA, bLf⟩],
          (ltk t ⟨hsv.le.trans ht.1, bLf⟩).2⟩).1
  have ceM : kappa * a1L N' f (γ v) < 0 :=
    (aRQ (γ v) hvT).2.mpr (by rw [etO]; linarith)
  have hcpos : 0 < kappa * a1L N' f (γ c) := by
    simpa only [hγc] using oXg
  have mD : ∀ (η : ℝ → M) (a b : ℝ), a ≤ b →
      Qg η (Icc a b) → MapsTo η (Icc a b) N'.carrier →
      kappa * a1L N' f (η a) < 0 →
      0 < kappa * a1L N' f (η b) →
      ∃ t ∈ Ioo a b, η t ∈ range (fun p : aZ =>
        N.cO (p, sigma * (255 * A / 256))) := by
    intro η a b hab hη hηN hneg hpos
    rw [hrange]
    exact oW4 N' hf avs hab hη hηN aaS hneg hpos
  refine ⟨sigma, oO, v, ⟨hsv, hvc⟩, etO, aw7, eQs, ltl, hcap,
    phi, jw, f, hf, adr, hpoint, hrange, hiso, vvL,
    jEv N' hf, cAY, aec, aeB, hdisjoint, hunion,
    kappa, aaS, oXg, aRQ, oXh, ceM, hcpos, ?_, mD⟩
  exact mD γ v c hvc.le (hγ.mono (Icc_subset_Icc hsv.le le_rfl)) oXh ceM hcpos
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point}
private theorem vFA {p : zH G T a b x y}
    {R : agU G p} (V : aoo G p R)
    (hleft : V.cms) : axO V (Real.sqrt a) = 0 := by
  have hs : Real.sqrt a ∈ nU a b :=
    ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩
  have heq (u : ℝ) (hu : u ∈ V.afZ) :
      V.wJ (Real.sqrt a) u = R.curve (Real.sqrt a) := by
    rw [V.azL _ hs u hu, Real.sq_sqrt p.akW,
      V.dbI.mp hleft u hu, R.agrees _ hs, Real.sq_sqrt p.akW]
  apply fif V
  intro u hu
  exact (heq u hu).trans (V.a0M _).symm
theorem vFB
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (q : zH G T a b x y) (hmin : ajV q)
    (p : zH G T a c x (q.curve c)) (hc : c < b)
    (afT : ag5 G p =
      ag5 G (cmv q c p.ad4 hc.le))
    (Rp : agU G p) (Rq : agU G q)
    (Ep : ahK G Rp.curve (nU a c)
      Rp.zP)
    (Eq : ahK G Rq.curve (nU a b)
      Rq.zP)
    (hEp : ∀ s ∈ nU a c, ∀ W,
      aCy G Rp Ep s W = 0)
    (hEq : ∀ s ∈ nU a b, ∀ W,
      aCy G Rq Eq s W = 0)
    (Vp : aoo G p Rp) (Vq : aoo G q Rq)
    (hleft : Vp.cms) (hfix : b1C Vq)
    (hjoin : ∀ u ∈ Vp.afZ ∩ Vq.afZ, Vp.family c u = Vq.family c u) :
    G.e9.q8.inner (Rp.curve (Real.sqrt c))
        (Rp.zP (Real.sqrt c)) (axO Vp (Real.sqrt c)) =
      G.e9.q8.inner (Rq.curve (Real.sqrt c))
        (Rq.zP (Real.sqrt c)) (axO Vq (Real.sqrt c)) := by
  have hP := vFA Vp hleft
  obtain ⟨hQ₁, hQ₂⟩ := lve Vq hfix
  have hdp := fP1 v8 j5 Ep hEp Vp hP
  have hdq : Qp (a5G Vq) 0 0 := by
    simpa only [hQ₂, map_zero] using
      fP1 v8 j5 Eq hEq Vq hQ₁
  have lwp := fP1 v8 j5
    (R := fPY Rq p.ad4 hc.le)
    (bXg Eq (Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hc.le)))
    (vFC Rq p.ad4 hc.le Eq hEq)
    (iit Vq p.ad4 hc.le) hQ₁
  have a8G := (vFD j5 q hmin p hc afT
    Vp Vq hleft hfix hjoin).hasDerivAt_eq_zero ((hdp.add hdq).sub lwp)
  have fq : G.e9.q8.inner
      ((fPY Rq p.ad4 hc.le).curve (Real.sqrt c))
      ((fPY Rq p.ad4 hc.le).zP (Real.sqrt c))
      (axO (iit Vq p.ad4 hc.le) (Real.sqrt c)) =
      G.e9.q8.inner (Rq.curve (Real.sqrt c))
        (Rq.zP (Real.sqrt c)) (axO Vq (Real.sqrt c)) := rfl
  rw [fq] at a8G
  exact sub_eq_zero.mp (by simpa only [add_zero] using a8G)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ σ τ' : ℝ} {x y x' y' : G.Point} {Z : G.Horizontal x}
theorem lwG (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z)
    {q : zH G T σ τ' x' y'} (S : agU G q)
    (F : ahK G S.curve (nU σ τ')
      S.zP)
    (aCz : ∀ s ∈ nU σ τ', ∀ W,
      aCy G S F s W = 0)
    (hστ : σ < τ) (hττ' : τ < τ')
    (heq : EqOn P.adZ.curve S.curve (nU σ τ)) :
    ∃ z : G.Point, ∃ Q : aIj G T τ' x z Z,
      EqOn Q.adZ.curve P.adZ.curve (nU 0 τ) ∧
      EqOn Q.adZ.curve S.curve (nU σ τ') := by
  let α := fun s => if s ≤ Real.sqrt τ then P.adZ.curve s else S.curve s
  have hτ : 0 < τ := P.path.ad4
  have hτ' : 0 < τ' := hτ.trans hττ'
  have hlc : Real.sqrt σ < Real.sqrt τ := Real.sqrt_lt_sqrt q.akW hστ
  have hleft : EqOn α P.adZ.curve (nU 0 τ) :=
    fun s hs => if_pos hs.2
  have hright : EqOn α S.curve (nU σ τ') := by
    intro s hs
    by_cases hsc : s ≤ Real.sqrt τ
    · exact (if_pos hsc).trans (heq ⟨hs.1, hsc⟩)
    · exact if_neg hsc
  have hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α
      (nU 0 τ') :=
    vEy (gI n) hlc
      (P.adZ.smooth.mono P.adZ.adn)
      (S.smooth.mono S.adn) heq
  have lB (s : ℝ) (hs : s ∈ nU 0 τ') :
      G.e9.rW (α s) = T - s ^ 2 := by
    by_cases hsc : s ≤ Real.sqrt τ
    · rw [hleft ⟨hs.1, hsc⟩]
      exact P.adZ.ay6 s ⟨hs.1, hsc⟩
    · have hsl : Real.sqrt σ ≤ s := hlc.le.trans (le_of_not_ge hsc)
      rw [hright ⟨hsl, hs.2⟩]
      exact S.ay6 s ⟨hsl, hs.2⟩
  have hzero : (0 : ℝ) ∈ nU 0 τ := by
    exact ⟨by simp only [Real.sqrt_zero, le_refl], Real.sqrt_nonneg τ⟩
  obtain ⟨hP₀, hv₀⟩ := P.bSZ
  have hstart : α (Real.sqrt 0) = x := by
    rw [Real.sqrt_zero, hleft hzero, hP₀]
  let p₀ := fQe j5 le_rfl hτ' α hα lB
  let R₀ := jFn j5 le_rfl hτ' α hα lB
  let p : zH G T 0 τ' x (α (Real.sqrt τ')) :=
    { p₀ with
      a0H := P.path.a0H
      aTy := p₀.aTy.trans hstart }
  let R : agU G p := { R₀ with curve := R₀.curve }
  have hR (s : ℝ) (hs : s ∈ nU 0 τ') : R.curve s = α s :=
    lu1 j5 le_rfl hτ' α hα lB hs
  have cqG : nU 0 τ ⊆ nU 0 τ' :=
    Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hττ'.le)
  have bZt : nU σ τ' ⊆ nU 0 τ' :=
    Icc_subset_Icc (Real.sqrt_le_sqrt q.akW) le_rfl
  have hRL : EqOn R.curve P.adZ.curve (nU 0 τ) :=
    fun s hs => (hR s (cqG hs)).trans (hleft hs)
  have hRR : EqOn R.curve S.curve (nU σ τ') :=
    fun s hs => (hR s (bZt hs)).trans (hright hs)
  obtain ⟨E⟩ := dCl R
  have hE : ∀ s ∈ nU 0 τ', ∀ W,
      aCy G R E s W = 0 := by
    intro s hs W
    by_cases hsc : s ≤ Real.sqrt τ
    · have hsL : s ∈ nU 0 τ := ⟨hs.1, hsc⟩
      let W' : G.Horizontal (P.adZ.curve s) := hRL hsL ▸ W
      have hW : HEq W W' := (eqRec_heq _ _).symm
      rw [oYV R P.adZ E P.extension cqG
        Subset.rfl (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt le_rfl hτ)) hRL hsL hW]
      exact P.euler s hsL W'
    · have hsR : s ∈ nU σ τ' :=
        ⟨hlc.le.trans (le_of_not_ge hsc), hs.2⟩
      let W' : G.Horizontal (S.curve s) := hRR hsR ▸ W
      have hW : HEq W W' := (eqRec_heq _ _).symm
      rw [oYV R S E F bZt Subset.rfl
        (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt q.akW q.ad4)) hRR hsR hW]
      exact aCz s hsR W'
  have hR₀ : R.curve 0 = x := (hRL hzero).trans hP₀
  have hv : hR₀ ▸ R.zP 0 = (2 : ℝ) • Z := by
    have abx := jFo R P.adZ cqG
      Subset.rfl hRL hzero (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt le_rfl hτ) 0 hzero)
    have adx : HEq (hR₀ ▸ R.zP 0) (R.zP 0) :=
      eqRec_heq _ _
    have hold : HEq (P.adZ.zP 0)
        (hP₀ ▸ P.adZ.zP 0) :=
      (eqRec_heq _ _).symm
    exact eq_of_heq ((adx.trans abx).trans (hold.trans (heq_of_eq hv₀)))
  exact ⟨_, ⟨p, R, E, hE, hR₀, hv⟩, hRL, hRR⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vI5 {α : ℝ → G.Point} {C D : Set ℝ}
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α C)
    (hDC : D ⊆ C) {s : ℝ} (hs : s ∈ D) (hD : UniqueDiffWithinAt ℝ D s) :
    a4q G α D s = a4q G α C s := by
  unfold a4q bcs
  rw [mfderivWithin_subset hDC hD.uniqueMDiffWithinAt
    ((hα s (hDC hs)).mdifferentiableWithinAt (by simp))]
theorem lwD
    (j5 : aaM.{u} n) {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (α : ℝ → G.Point) {C : Set ℝ}
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α C)
    (hsub : nU a b ⊆ C)
    (lB : ∀ s ∈ nU a b,
      G.e9.rW (α s) = T - s ^ 2) :
    (∫ s in Real.sqrt a..Real.sqrt b, a4q G α C s) =
      ag5 G (fQe j5 ha hab α (hα.mono hsub) lB) := by
  rw [lxJ]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt hab.le)
  intro s hs
  rw [← vI5 hα hsub (Ioo_subset_Icc_self hs)
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt ha hab) s (Ioo_subset_Icc_self hs))]
  exact o1O ha (hα.mono hsub) hs
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vxJ
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    {N F0 : Set G.Point} {δ H D CR bjh : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D) (hCR : 0 ≤ CR) (ckB : 0 ≤ bjh)
    (lB : ∀ q ∈ N, δ ≤ Real.sqrt (T - G.e9.rW q) ∧
      Real.sqrt (T - G.e9.rW q) ≤ H)
    (hmin : ∀ q ∈ N, ∃ p : zH G T 0 (T - G.e9.rW q) x q,
      ajV p ∧ ∀ s ∈ Icc 0 (T - G.e9.rW q), p.curve s ∈ F0)
    (hL : ∀ q ∈ N, ∀ p : zH G T 0 (T - G.e9.rW q) x q,
      ajV p → ag5 G p ≤ D)
    (m5 : ∀ q ∈ F0, ∀ v w : G.Horizontal q, |arB G.wC q v w| ≤
      CR * Real.sqrt (G.e9.q8.inner q v v) *
        Real.sqrt (G.e9.q8.inner q w w))
    (oR : ∀ q ∈ F0, ∀ v : G.Horizontal q,
      |aKR G q v.val| ≤
        bjh * Real.sqrt (G.e9.q8.inner q v v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ N,
      ∃ p : zH G T 0 (T - G.e9.rW q) x q,
        ajV p ∧ ∃ R : agU G p,
          ∃ ER : ahK G R.curve
            (nU 0 (T - G.e9.rW q)) R.zP,
            (∀ s ∈ nU 0 (T - G.e9.rW q), ∀ W,
              aCy G R ER s W = 0) ∧
            ∀ s ∈ nU 0 (T - G.e9.rW q),
              G.e9.q8.inner (R.curve s)
                (R.zP s) (R.zP s) + 4 * s ^ 2 ≤ C ^ 2 := by
  let A := 2 * H ^ 2 * bjh + 4 * H * CR
  let B := Real.exp (A * H) * (2 * D + 4 * ((n : ℝ) * CR) * H ^ 3 + H)
  refine ⟨Real.sqrt (B / δ + 4 * H ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro q hq
  obtain ⟨p, hp, abP⟩ := hmin q hq
  obtain ⟨E0, hE0⟩ := iia v8 j5 T 0 _ x q p hp
  obtain ⟨R, ER, aCz⟩ := jES v8 j5
    T 0 _ x q p E0 hE0
  have fKI (s : ℝ) (hs : s ∈ nU 0
      (T - G.e9.rW q)) : R.curve s ∈ F0 := by
    rw [R.agrees s hs]
    apply abP
    have hs0 : 0 ≤ s := by simpa only [Real.sqrt_zero] using hs.1
    exact ⟨sq_nonneg s, (sq_le_sq₀ hs0 (Real.sqrt_nonneg _) |>.mpr hs.2).trans
      (Real.sq_sqrt p.ad4.le).le⟩
  refine ⟨p, hp, R, ER, aCz, ?_⟩
  intro s hs
  exact oXT j5 R ER aCz hδ (lB q hq).1
    (lB q hq).2 hCR ckB hD (hL q hq p hp)
    (fun r hr => m5 (R.curve r) (fKI r hr))
    (fun r hr => oR (R.curve r) (fKI r hr)) hs
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
include hQ in
theorem lxp (τ₁ τ₂ : ℝ) :
    MapsTo (fun s : ℝ => s / Real.sqrt Q)
      (nU (Q * τ₁) (Q * τ₂)) (nU τ₁ τ₂) := by
  intro s hs
  rw [nU, Real.sqrt_mul hQ.le, Real.sqrt_mul hQ.le] at hs
  exact ⟨(le_div_iff₀ (Real.sqrt_pos.mpr hQ)).mpr (by simpa only [mul_comm] using hs.1),
    (div_le_iff₀ (Real.sqrt_pos.mpr hQ)).mpr (by simpa only [mul_comm] using hs.2)⟩
theorem o1r
    {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
    (R : agU G p) :
    EqOn (fun s => (bTs j5 acC G Q hQ a p).curve (s ^ 2))
      (fun s => R.curve (s / Real.sqrt Q)) (nU (Q * τ₁) (Q * τ₂)) := by
  intro s hs
  change (bTs j5 acC G Q hQ a p).curve (s ^ 2) = R.curve (s / Real.sqrt Q)
  erw [R.agrees _ (lxp Q hQ τ₁ τ₂ hs)]
  change p.curve (s ^ 2 / Q) = p.curve ((s / Real.sqrt Q) ^ 2)
  rw [div_pow, Real.sq_sqrt hQ.le]
noncomputable def vHl
    {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
    (R : agU G p) :
    agU (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p) := by
  apply lxn
  have h := (R.smooth.mono R.adn).comp
    (contDiff_id.div_const (Real.sqrt Q)).contMDiff.contMDiffOn
    (lxp Q hQ τ₁ τ₂)
  exact h.congr (fun _ hs => o1r j5 acC G Q hQ a R hs)
theorem vHt
    {T τ : ℝ} {x y : G.Point} {p : zH G T 0 τ x y}
    (R : agU G p)
    (R' : agU (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p)) :
    (show ahC n from (R'.zP 0).val) =
      (Real.sqrt Q)⁻¹ • (R.zP 0).val := by
  let J := nU 0 τ
  let K := nU (Q * 0) (Q * τ)
  have h0 : 0 ∈ J := by simp [J, nU, Real.sqrt_nonneg]
  have h0' : 0 ∈ K := by simp [K, nU, Real.sqrt_nonneg]
  have hm : MapsTo (fun s => s / Real.sqrt Q) K J :=
    lxp Q hQ 0 τ
  have heq : EqOn R'.curve (fun r => R.curve (r / Real.sqrt Q)) K := by
    intro r hr
    exact (R'.agrees r hr).trans (o1r j5 acC G Q hQ a R hr)
  have hK : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K 0 :=
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt
      (mul_nonneg hQ.le p.akW)
      (mul_lt_mul_of_pos_left p.ad4 hQ)) 0 h0').uniqueMDiffWithinAt
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r / Real.sqrt Q) 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((Real.sqrt Q)⁻¹ : ℝ)) := by
    simpa only [id_eq, one_div] using
      ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt Q)).hasFDerivAt.hasMFDerivAt
  have hchain := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (I'' := gI n) (f := fun r => r / Real.sqrt Q) (g := R.curve) 0
    (((R.smooth.mono R.adn) _ (hm h0')).mdifferentiableWithinAt (by simp))
    hd.mdifferentiableAt.mdifferentiableWithinAt hm hK
  rw [mfderivWithin_eq_mfderiv hK hd.mdifferentiableAt, hd.mfderiv] at hchain
  have hcongr := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := gI n)
    (fun r hr => heq hr) h0'
  have hv := congrArg (fun L => L (1 : ℝ)) (hcongr.trans hchain)
  erw [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one, zero_div] at hv
  have hR := R.a5B 0 h0
  have hR' := R'.a5B 0 h0'
  simp only [mul_zero, neg_zero, zero_smul, zero_add] at hR hR'
  dsimp only [K] at hv
  simp only [mul_zero] at hv
  erw [hR'] at hv
  have hlin := (mfderivWithin 𝓘(ℝ, ℝ) (gI n) R.curve J 0).map_smul
    ((Real.sqrt Q)⁻¹ : ℝ) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at hlin
  erw [hlin, hR] at hv
  exact hv
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxSize 2048
open Set
open scoped Manifold ContDiff Bundle NNReal Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJA
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (E : acB G T x)
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    {U O : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (htime : ∀ q ∈ U, (lift q).1.val = G.e9.rW q)
    (hO : IsOpen O) (xQ : x ∈ O) (hOU : O ⊆ U)
    {S : Set (Qa ℝ (Fin n))} (hS : Qm S)
    (hconvex : Convex ℝ S) (hSU : S ⊆ G.jN.wA b)
    (jU : MapsTo (fun q => (lift q).2.val) O S)
    {N : Set (G.Horizontal x)} (hzero : (0 : G.Horizontal x) ∈ N)
    {η δ C M A : ℝ} (hη : 0 < η) (hηδ : η ≤ δ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (kq : ∀ q : G.Point, G.e9.rW q ∈ Icc (T - δ) T →
      bfH G.wC q ≤ C)
    (w7 : ∀ W ∈ N, ∀ σ ∈ Icc 0 η,
      (W, Real.sqrt σ) ∈ E.domain ∧ E.gamma W (Real.sqrt σ) ∈ O)
    (oM : ∀ W ∈ N, ∀ (τ : ℝ) (hτ : τ ∈ Ioc 0 η)
      (hs : (W, Real.sqrt τ) ∈ E.domain), ∀ r ∈ Icc 0 (Real.sqrt τ),
        ‖derivWithin
          (fun v => (lift ((E.path W (Real.sqrt τ) hs (Real.sqrt_pos.mpr hτ.1)).curve
            (v ^ 2))).2.val) (Icc 0 (Real.sqrt τ)) r‖ ≤ M)
    (afT : ∀ W ∈ N, ∀ (τ : ℝ) (hτ : τ ∈ Ioc 0 η)
      (hs : (W, Real.sqrt τ) ∈ E.domain),
        ag5 G (E.path W (Real.sqrt τ) hs (Real.sqrt_pos.mpr hτ.1)) ≤
          A * Real.sqrt τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧
      ∀ W ∈ N, ∀ τ ∈ Ioc 0 ε, caV G T τ x E W := by
  let d := Real.sqrt η
  have hd : 0 < d := Real.sqrt_pos.mpr hη
  let θ := fun s => (lift (E.gamma 0 s)).1
  have o1X (s : ℝ) (hs : s ∈ Icc 0 d) :
      (0, s) ∈ E.domain ∧ E.gamma 0 s ∈ O := by
    have hsη : s ^ 2 ≤ η :=
      ((sq_le_sq₀ hs.1 (Real.sqrt_nonneg η)).mpr hs.2).trans_eq (Real.sq_sqrt hη.le)
    simpa only [Real.sqrt_sq hs.1] using
      w7 0 hzero (s ^ 2) ⟨sq_nonneg s, hsη⟩
  obtain ⟨hθ, lB⟩ := vJp E 0 b lift hlift htime
    (fun s hs => (o1X s hs).1) (fun s hs => hOU (o1X s hs).2)
  obtain ⟨m, hm, K, hpos, zO⟩ := vJq
    j5 b (lift x).2 hd θ hθ lB hS hconvex hSU
  let β : ℝ := (K : ℝ) * M ^ 2 / 2 + K + ((K : ℝ) * M) ^ 2 / m
  obtain ⟨e, he, _, tO⟩ := vDL (β := β) hm hd
  obtain ⟨τC, hτC, _, abP⟩ := vJD j5 x
    (hη.trans_le hηδ) hA hC kq hO xQ
  let ε := min η (min τC (e ^ 2))
  have hε : 0 < ε := lt_min hη (lt_min hτC (sq_pos_of_pos he))
  refine ⟨ε, hε, min_le_left _ _, ?_⟩
  intro W hW τ hτ
  have hτη : τ ≤ η := hτ.2.trans (min_le_left _ _)
  have vJE : τ ≤ τC := hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτe : τ ≤ e ^ 2 := hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ.1
  have hsD : (W, Real.sqrt τ) ∈ E.domain := (w7 W hW τ ⟨hτ.1.le, hτη⟩).1
  let p := E.path W (Real.sqrt τ) hsD hs
  have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.1.le
  have hpA : ag5 G p ≤ A * Real.sqrt ((Real.sqrt τ) ^ 2) := by
    simpa only [Real.sqrt_sq (Real.sqrt_nonneg τ)] using afT W hW τ ⟨hτ.1, hτη⟩ hsD
  have eq7 (q : zH G T 0 ((Real.sqrt τ) ^ 2) x
      (E.gamma W (Real.sqrt τ))) (hq : ag5 G q ≤ ag5 G p) :
      ∀ r ∈ nU 0 ((Real.sqrt τ) ^ 2),
        q.curve (r ^ 2) ∈ U ∧ (lift (q.curve (r ^ 2))).2.val ∈ S := by
    have hc := abP ((Real.sqrt τ) ^ 2)
      (by simpa only [hsq, mem_Ioc] using And.intro hτ.1 vJE)
      _ q (hq.trans hpA)
    intro r hr
    have hqO := hc (c1y q hr)
    exact ⟨hOU hqO, jU hqO⟩
  have hsub : nU 0 ((Real.sqrt τ) ^ 2) ⊆ Icc 0 d := by
    intro r hr
    refine ⟨by simpa only [Real.sqrt_zero] using hr.1, ?_⟩
    exact hr.2.trans (Real.sqrt_le_sqrt (by simpa only [hsq] using hτη))
  have vJF : ∀ r ∈ nU 0 ((Real.sqrt τ) ^ 2),
      ‖derivWithin (fun v => (lift (p.curve (v ^ 2))).2.val)
        (nU 0 ((Real.sqrt τ) ^ 2)) r‖ ≤ M := by
    simpa only [nU, Real.sqrt_zero, hsq] using
      oM W hW τ ⟨hτ.1, hτη⟩ hsD
  have o8 : 0 < m / 4 - β *
      (Real.sqrt ((Real.sqrt τ) ^ 2) - Real.sqrt 0) ^ 2 := by
    simpa only [hsq, Real.sqrt_zero, sub_zero] using
      tO (Real.sqrt τ) ⟨hs, Real.sqrt_le_iff.mpr ⟨he.le, hτe⟩⟩
  obtain ⟨hmin, hunique⟩ := vJr p (by
    intro q hq
    have hc := vJn v8 j5 p q
      (E.jEE W (Real.sqrt τ) hsD hs) (E.ltM W (Real.sqrt τ) hsD hs)
      b lift (lift x).2 hU hlift hright (uniqueDiffOn_Icc hd) hsub θ hθ lB
      hconvex hSU hm K (eq7 p le_rfl) (eq7 q hq) vJF hpos zO o8
    exact ⟨hc.1, hc.2 hq⟩)
  simpa only [hsq] using vJs E W hsD hs hmin hunique
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem gzG
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (atM : ∀ s ∈ nU τ₁ τ₂, ∀ Z : G.Horizontal (R.curve s),
      aCy G R D.bXf s Z = 0) :
    iiq V D := by
  refine ⟨⟨_, jFC v8 j5 V D, rfl⟩, ?_⟩
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  let C := nU τ₁ τ₂
  let raw := fun s => M08.a2O C V.afZ
    (M08.a2O C V.afZ (aME V)) (s, 0)
  let B := bC0 V D
  let dB := derivWithin B C
  let Idx := dR2 V D
  have hab : a < b := Real.sqrt_lt_sqrt p.akW p.ad4
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc hab
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have z8 : Qg raw C :=
    (M08.b0C hC hP _
      (M08.b0C hC hP _
        (b6e j5 V))).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hzero⟩)
  have hB : Qt ℝ ∞ B C := gzS V D
    (j5.bjb X time I G.e9 G.slices G.oZ G.jN G.wC)
  have hdB : ContinuousOn dB C := (hB.derivWithin hC (m := ∞) (by simp)).continuousOn
  have dCu : Qq raw volume a b := z8.intervalIntegrable_of_Icc hab.le
  have b1E : Qq dB volume a b := hdB.intervalIntegrable_of_Icc hab.le
  have hid (s : ℝ) (hs : s ∈ Ioo a b) : raw s = dB s + Idx s := by
    have h := vCU jo j5 V D hs
    rw [atM s (Ioo_subset_Icc_self hs), sub_zero] at h
    exact h
  have vCY : Qq Idx volume a b := by
    apply (dCu.sub b1E).congr_uIoo
    intro s hs
    rw [uIoo_of_le hab.le] at hs
    have h := hid s hs
    linarith
  have avp : (∫ s in a..b, dB s) = B b - B a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB.continuousOn
      (fun s hs => (((hB s (Ioo_subset_Icc_self hs)).differentiableWithinAt
        (by simp)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) b1E
  have hvalue : (∫ s in a..b, raw s) =
      eQz V D + ct7 V D := by
    calc
      (∫ s in a..b, raw s) = ∫ s in a..b, dB s + Idx s :=
        intervalIntegral.integral_congr_Ioo_of_le hab.le hid
      _ = (∫ s in a..b, dB s) + ∫ s in a..b, Idx s :=
        intervalIntegral.integral_add b1E vCY
      _ = _ := by
        rw [avp, iiC V D]
        rfl
  refine ⟨_, ?_, rfl⟩
  have h := vCT j5 V hzero
  change HasDerivAt (fun u => deriv (a5G V) u) (∫ s in a..b, raw s) 0 at h
  rwa [hvalue] at h
theorem vCZ
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (E₀ : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E₀) : iiq V D :=
  gzG v8 jo j5 V D
    (fun _ hs Z => lva p v8 j5 E₀ atM R
      D.bXf hs Z)
theorem vzm
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    oYi G := by
  intro T τ₁ τ₂ x y p R V E₀ atM
  obtain ⟨D⟩ := cgG V
  exact ⟨D, vCZ v8 jo j5 V D E₀ atM⟩
theorem lvh
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (hmin : ajV p) (hfix : b1C V) :
    0 ≤ ct7 V D :=
  vBH V D hmin hfix
    (gzG v8 jo j5 V D
      (fun _ hs Z => dR0 v8 j5 hmin
        D.bXf hs Z))
theorem vzn
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    oYj G := by
  intro T τ₁ τ₂ x y p R V hmin hfix
  obtain ⟨D⟩ := cgG V
  refine ⟨D, fun _ hs Z => dR0
    v8 j5 hmin D.bXf hs Z, ?_⟩
  exact lvh v8 jo j5 V D hmin hfix
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem iiD
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) {T a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (htime : ∀ s ∈ nU a c,
      T - s ^ 2 ∈ (G.jN.interval b).domain)
    {q P : ℝ → Qa ℝ (Fin n)}
    (hq : Qt ℝ ∞ q (nU a c))
    (hmap : MapsTo q (nU a c) (extChartAt (𝓡 n) x₀).target)
    (zW : ∀ s ∈ nU a c,
      HasDerivWithinAt (fun r => (q r, P r))
        (M08.aSd W.flow T x₀ (nU a c)
          s (q s, P s)) (nU a c) s) :
    ∃ β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b,
      Qe (𝓘(ℝ, ℝ)) (gI n) ∞ β (nU a c) ∧
      (∀ s ∈ nU a c, (β s).1.val = T - s ^ 2) ∧
      (∀ s ∈ nU a c, (β s).2.val = q s) ∧
      ∃ (p : zH G T a c
          ((G.jN.cylinder b).tol9 (β (Real.sqrt a)))
          ((G.jN.cylinder b).tol9 (β (Real.sqrt c))))
        (R : agU G p)
        (E : ahK G R.curve (nU a c) R.zP),
        (∀ τ ∈ Icc a c, p.curve τ = (G.jN.cylinder b).tol9 (β (Real.sqrt τ))) ∧
        (∀ s ∈ nU a c,
          R.curve s = (G.jN.cylinder b).tol9 (β s)) ∧
        (∀ s ∈ nU a c, ∀ Z : G.Horizontal (R.curve s),
          aCy G R E s Z = 0) ∧
        ∀ s ∈ nU a c,
          HEq (R.zP s)
            ((G.jN.metric b).abS (β s).1 (β s).2
              (derivWithin q (nU a c) s)) := by
  obtain ⟨β, hβ, lB, jU⟩ :=
    vAI b t₀ x₀ T htime hq hmap
  let α := fun s => (G.jN.cylinder b).tol9 (β s)
  have hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a c) :=
    (G.jN.cylinder b).smooth.comp_contMDiffOn hβ
  have fih (s : ℝ) (hs : s ∈ nU a c) :
      G.e9.rW (α s) = T - s ^ 2 :=
    ((G.jN.cylinder b).asE (β s)).trans (lB s hs)
  let p := fQe j5 ha hac α hα fih
  let R := jFn j5 ha hac α hα fih
  obtain ⟨E⟩ := dCl R
  have hrec (s : ℝ) (hs : s ∈ nU a c) :
      (G.jN.cylinder b).tol9 (β s) = R.curve s :=
    (lu1 j5 ha hac α hα fih hs).symm
  have vAJ (s : ℝ) (hs : s ∈ nU a c) :
      HasDerivWithinAt (fun r => ((β r).2.val, P r))
        (M08.aSd W.flow T x₀ (nU a c)
          s ((β s).2.val, P s)) (nU a c) s := by
    rw [jU s hs]
    exact (zW s hs).congr_of_mem (fun r hr => Prod.ext (jU r hr) rfl) hs
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  have hC := Real.sqrt_lt_sqrt ha hac
  refine ⟨β, hβ, lB, jU, p, R, E, fun _ _ => rfl,
    fun s hs => (hrec s hs).symm,
    vAK R b v8 hscalar W jo x₀ hC Subset.rfl
      hβ hrec lB E vAJ, ?_⟩
  intro s hs
  have hv := fii b R Subset.rfl hβ hrec hs (uniqueDiffOn_Icc hC s hs)
  rw [derivWithin_congr jU (jU s hs)] at hv
  exact hv
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
theorem fkD
    {n : ℕ} {M : Type u} [Qb M] [T3Space M] [PreconnectedSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p q : M) {b r : ℝ}
    (aby : b + r ≤ (g.edist p q).toReal) :
    ∀ x ∈ g.ball q r, b < (g.edist p x).toReal := by
  let := g.toMetricSpace
  intro x hx
  have hx' : dist q x < r := by
    rw [← g.toMetricSpace_ball, Metric.mem_ball, dist_comm] at hx
    exact hx
  have adp := dist_triangle p x q
  rw [dist_comm x q] at adp
  change b + r ≤ dist p q at aby
  change b < dist p x
  linarith
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable def aCg (F : bY n M (Iic 0))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) : bY n M (Iic 0) :=
  F.cmV Q hQ t₀
    (fun s hs => (add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg hs hQ.le)).trans ht₀)
    ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩
theorem cm0 (F : bY n M (Iic 0))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (s : ℝ) :
    (F.aCg Q hQ t₀ ht₀).metric s =
      ac3 (F.metric (t₀ + s / Q)) Q hQ := rfl
theorem dTw (F : bY n M (Iic 0))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (s : ℝ) (x : M) :
    ((F.aCg Q hQ t₀ ht₀).connection s).aF x =
      Q⁻¹ * (F.connection (t₀ + s / Q)).aF x :=
  F.dDK Q hQ t₀ _ _ _ s x
theorem wp2 (F : bY n M (Iic 0))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x : M)
    (hx : (F.connection t₀).aF x = Q) :
    ((F.aCg Q hQ t₀ ht₀).connection 0).aF x = 1 := by
  rw [dTw, zero_div, add_zero, hx, inv_mul_cancel₀ hQ.ne']
theorem evB (F : bY n M (Iic 0))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p x : M) :
    (((F.aCg Q hQ t₀ ht₀).metric 0).edist p x).toReal =
      Real.sqrt Q * ((F.metric t₀).edist p x).toReal := by
  rw [cm0, zero_div, add_zero, beT,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg Q)]
theorem wp3
    (F : bY n M (Iic 0))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p x : M) :
    ((F.aCg Q hQ t₀ ht₀).connection 0).aF x *
      (((F.aCg Q hQ t₀ ht₀).metric 0).edist p x).toReal ^ 2 =
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 := by
  rw [dTw, evB,
    zero_div, add_zero, mul_pow, Real.sq_sqrt hQ.le]
  field_simp
variable [T3Space M] [SecondCountableTopology M] [Qj M] [NoncompactSpace M]
theorem piN
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    {A L b : ℝ} (hb : 0 < b)
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ A)
    (jg : Real.sqrt Q * L ≤ b) :
    ∀ s ≤ 0, ∀ x,
      b ≤ (((F.aCg Q hQ t₀ ht₀).metric 0).edist p x).toReal →
      ((F.aCg Q hQ t₀ ht₀).connection s).aF x ≤ A / b ^ 2 := by
  let G := F.aCg Q hQ t₀ ht₀
  intro s hs x hx
  have hdist := F.evB Q hQ t₀ ht₀ p x
  have hout : L ≤ ((F.metric t₀).edist p x).toReal := by
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hQ)).mp
    exact jg.trans (hx.trans_eq hdist)
  have hnonneg : 0 ≤ (G.connection 0).aF x := by
    rw [dTw, zero_div, add_zero]
    exact mul_nonneg (inv_nonneg.mpr hQ.le)
      (((F.connection t₀).eay
        (hC.acO n M (F.metric t₀) (F.connection t₀)) x (yZ t₀ ht₀ x)).1)
  have yP : (G.connection 0).aF x ≤ A / b ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
    calc
      _ ≤ (G.connection 0).aF x * ((G.metric 0).edist p x).toReal ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hx 2) hnonneg
      _ = (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 :=
        F.wp3 Q hQ t₀ ht₀ p x
      _ ≤ A := avF x hout
  have ht : t₀ + s / Q ≤ t₀ :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
  have hmono := F.ioP hC hcomplete yZ
    hK hbound x (ht.trans ht₀) ht₀ ht
  have feV : (G.connection s).aF x ≤ (G.connection 0).aF x := by
    change ((F.aCg Q hQ t₀ ht₀).connection s).aF x ≤
      ((F.aCg Q hQ t₀ ht₀).connection 0).aF x
    rw [dTw, dTw,
      zero_div, add_zero]
    exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hQ.le)
  exact feV.trans yP
theorem ioU
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    {A L b : ℝ} (hb : 0 < b)
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ A)
    (jg : Real.sqrt Q * L ≤ b) :
    ∀ s ≤ 0, ∀ x,
      b ≤ (((F.aCg Q hQ t₀ ht₀).metric 0).edist p x).toReal →
      ((F.aCg Q hQ t₀ ht₀).connection s).iQ x ≤
        (n : ℝ) ^ 2 * (A / b ^ 2) := by
  let G := F.aCg Q hQ t₀ ht₀
  intro s hs x hx
  have ht : t₀ + s / Q ≤ 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs hQ.le)).trans ht₀
  have hpos : (G.connection s).aaO x :=
    F.cJk Q hQ t₀ _ _ _ s x (yZ _ ht x)
  apply ((G.connection s).b1X
    (hC.acO n M (G.metric s) (G.connection s)) x hpos).trans
  exact mul_le_mul_of_nonneg_left
    (F.piN hC hcomplete yZ
      hK hbound Q hQ t₀ ht₀ p hb avF jg s hs x hx) (sq_nonneg _)
omit [T3Space M] [SecondCountableTopology M] [Qj M] [NoncompactSpace M] in
theorem lHA
    (F : bY n M (Iic 0)) (t₀ : ℝ) (p : M) (q : ℕ → M)
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A : ℝ} (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A)) :
    Tendsto (fun i => (F.connection t₀).aF (q i)) atTop (𝓝 0) := by
  have h := hratio.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hd)
  apply h.congr'
  filter_upwards [hd.eventually_gt_atTop 0] with i hi
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hi.ne')
omit [T3Space M] [SecondCountableTopology M] [Qj M] [NoncompactSpace M] in
theorem lHC
    (F : bY n M (Iic 0)) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    {A : ℝ} (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A)) :
    Tendsto (fun i => (((F.aCg
      ((F.connection t₀).aF (q i)) (hQ i) t₀ ht₀).metric 0).edist p (q i)).toReal)
      atTop (𝓝 (Real.sqrt A)) := by
  convert (Real.continuous_sqrt.continuousAt.tendsto.comp hratio) using 1
  funext i
  rw [Function.comp_apply, evB, Real.sqrt_mul (hQ i).le,
    Real.sqrt_sq ENNReal.toReal_nonneg]
theorem wp4
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A C L b : ℝ} (hb : 0 < b)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    ∀ᶠ i in atTop, ∀ s ≤ 0, ∀ x,
      b ≤ (((F.aCg ((F.connection t₀).aF (q i))
        (hQ i) t₀ ht₀).metric 0).edist p x).toReal →
      ((F.aCg ((F.connection t₀).aF (q i))
        (hQ i) t₀ ht₀).connection s).iQ x ≤ (n : ℝ) ^ 2 * (C / b ^ 2) := by
  have hzero := F.lHA t₀ p q hd hratio
  have cQ : Tendsto (fun i => Real.sqrt ((F.connection t₀).aF (q i)) * L)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hzero).mul_const L
  filter_upwards [cQ.eventually_lt_const hb] with i hi
  exact F.ioU hC hcomplete yZ
    hK hbound _ (hQ i) t₀ ht₀ p hb avF hi.le
theorem wp5
    [Ql M] [Qr M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ}
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p q : M)
    {A L b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ A)
    (jg : Real.sqrt Q * L ≤ b)
    (aby : b + r ≤ (((F.aCg Q hQ t₀ ht₀).metric 0).edist p q).toReal)
    (dDL : (n : ℝ) ^ 2 * (A / b ^ 2) ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (κ * r ^ n) ≤
      ((F.aCg Q hQ t₀ ht₀).metric 0).e6
        (((F.aCg Q hQ t₀ ht₀).metric 0).ball q r) := by
  let G := F.aCg Q hQ t₀ ht₀
  have hsq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hball : (G.metric 0).ball q r = (F.metric t₀).ball q (r / Real.sqrt Q) := by
    rw [cm0, zero_div, add_zero, cJj]
  have hscalar : ∀ x ∈ (F.metric t₀).ball q (r / Real.sqrt Q),
      (F.connection t₀).aF x ≤ Q * (A / b ^ 2) := by
    intro x hx
    have hx' : x ∈ (G.metric 0).ball q r := hball.symm ▸ hx
    have o9 := (G.metric 0).fkD p q aby x hx'
    have h := F.piN hC hcomplete
      yZ hK hbound Q hQ t₀ ht₀ p hb avF jg 0 le_rfl x o9.le
    rw [dTw, zero_div, add_zero] at h
    have hmul := mul_le_mul_of_nonneg_left h hQ.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul] using hmul
  have bvy : (n : ℝ) ^ 2 * (Q * (A / b ^ 2)) ≤ (r / Real.sqrt Q)⁻¹ ^ 2 := by
    calc
      _ = Q * ((n : ℝ) ^ 2 * (A / b ^ 2)) := by ring
      _ ≤ Q * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left dDL hQ.le
      _ = _ := by rw [inv_div, div_pow, Real.sq_sqrt hQ.le, div_eq_mul_inv, inv_pow]
  have z9 := F.piJ
    hC hcomplete yZ hK hbound ark ht₀ q (div_pos hr hsq) hscalar bvy
  change ENNReal.ofReal (κ * r ^ n) ≤ (ac3 (F.metric (t₀ + 0 / Q)) Q hQ).e6
    ((ac3 (F.metric (t₀ + 0 / Q)) Q hQ).ball q r)
  rw [djz, cJj, zero_div, add_zero]
  simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt Q) ^ n)) z9
  have hid : ENNReal.ofReal (Real.sqrt Q) ^ n *
      ENNReal.ofReal (κ * (r / Real.sqrt Q) ^ n) = ENNReal.ofReal (κ * r ^ n) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg Q),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) n)]
    congr 1
    calc
      Real.sqrt Q ^ n * (κ * (r / Real.sqrt Q) ^ n) =
          κ * (Real.sqrt Q * (r / Real.sqrt Q)) ^ n := by rw [mul_pow]; ring
      _ = κ * r ^ n := by rw [mul_div_cancel₀ _ hsq.ne']
  rwa [hid] at h
theorem lHD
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
    (hn : 1 ≤ n) (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p q : M)
    {A L b r : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hr : 0 < r)
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ A)
    (jg : Real.sqrt Q * L ≤ b)
    (aby : b + 2 * r ≤ (((F.aCg Q hQ t₀ ht₀).metric 0).edist p q).toReal)
    (dDL : (n : ℝ) ^ 2 * (A / b ^ 2) ≤ r⁻¹ ^ 2) :
    let g := (F.aCg Q hQ t₀ ht₀).metric 0
    let ρ := RiemannianMetric.bz2 n ((n : ℝ) ^ 2 * (A / b ^ 2)) r (κ * r ^ n)
    0 < ρ ∧ ρ < r ∧
      ∃ L₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ.target = g.ball q ρ ∧ Φ 0 = q ∧
        (∀ a b, g.c7 (extChartAt (𝓡 n) q).symm
          (extChartAt (𝓡 n) q q) (L₀ a) (L₀ b) = inner ℝ a b) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) q (Φ w)) L₀.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 r,
          g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 r}) ∧
        ∀ w ∈ Metric.ball 0 ρ, g.edist q (Φ w) = ENNReal.ofReal ‖w‖ := by
  let G := F.aCg Q hQ t₀ ht₀
  have cmX : mC (G.metric 0) := by
    rw [cm0, zero_div, add_zero]
    exact cj3 _ Q hQ (hcomplete t₀ ht₀)
  have hcompact : IsCompact (closure ((G.metric 0).ball q (2 * r))) := by
    let := (G.metric 0).toMetricSpace
    let : ProperSpace M := (G.metric 0).a0j cmX
    rw [← (G.metric 0).toMetricSpace_ball]
    exact (isCompact_closedBall q (2 * r)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have kq : ∀ x ∈ (G.metric 0).ball q (2 * r),
      (G.connection 0).iQ x ≤ (n : ℝ) ^ 2 * (A / b ^ 2) := by
    intro x hx
    exact F.ioU hC hcomplete
      yZ hK hbound Q hQ t₀ ht₀ p hb avF jg 0 le_rfl x
      ((G.metric 0).fkD p q aby x hx).le
  have fTE : b + r ≤ ((G.metric 0).edist p q).toReal := by
    change b + 2 * r ≤ ((G.metric 0).edist p q).toReal at aby
    linarith
  have z9 := F.wp5 hC hcomplete
    yZ hK hbound ark Q hQ t₀ ht₀ p q hb hr avF jg fTE dDL
  exact (G.metric 0).jnz
    (G.connection 0) q hn (mul_nonneg (sq_nonneg _) (div_nonneg hA (sq_nonneg _)))
    hr (mul_pos hκ (pow_pos hr n)) hcompact kq z9
theorem wp6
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
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A C L b r : ℝ} (bdI : 0 ≤ C) (hb : 0 < b) (hr : 0 < r)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (aby : b + 2 * r < Real.sqrt A)
    (dDL : (n : ℝ) ^ 2 * (C / b ^ 2) ≤ r⁻¹ ^ 2) :
    let ρ := RiemannianMetric.bz2 n ((n : ℝ) ^ 2 * (C / b ^ 2)) r (κ * r ^ n)
    0 < ρ ∧ ρ < r ∧ ∀ᶠ i in atTop,
      let g := (F.aCg ((F.connection t₀).aF (q i)) (hQ i) t₀ ht₀).metric 0
      ∃ L₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ.target = g.ball (q i) ρ ∧ Φ 0 = q i ∧
        (∀ a b, g.c7 (extChartAt (𝓡 n) (q i)).symm
          (extChartAt (𝓡 n) (q i) (q i)) (L₀ a) (L₀ b) = inner ℝ a b) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q i) (Φ w)) L₀.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 r,
          g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 r}) ∧
        ∀ w ∈ Metric.ball 0 ρ, g.edist (q i) (Φ w) = ENNReal.ofReal ‖w‖ := by
  refine ⟨RiemannianMetric.dyU _ _ hr _,
    RiemannianMetric.dOe _ _ hr _, ?_⟩
  have hzero := F.lHA t₀ p q hd hratio
  have cQ : Tendsto (fun i => Real.sqrt ((F.connection t₀).aF (q i)) * L)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hzero).mul_const L
  have hdist := F.lHC t₀ ht₀ p q hQ hratio
  filter_upwards [cQ.eventually_lt_const hb, hdist.eventually_const_lt aby]
    with i jg hcenter
  exact (F.lHD hC hcomplete
    yZ hK hbound hκ ark hn _ (hQ i) t₀ ht₀ p (q i)
    bdI hb hr avF jg.le hcenter.le dDL).2.2
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
theorem wxI
    {S : Type u} [Qb S] [T3Space S] [Qj S]
    [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
    (g : RiemannianMetric 2 S) (D : aO g) (hD : D.adt)
    (hcomplete : mC g) (m5 : D.bKS)
    (γ : ℝ → S)
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    (∀ x, D.aF x = 0) ∧
      (∀ x, ∀ a b c d : Qf (𝓡 2) x, D.jW x a b c d = 0) ∧
      ∀ x, D.iQ x = 0 := by
  obtain ⟨hsmooth, hunit, aum, _, _⟩ :=
    g.gnN D hcomplete m5 hγ
  let V := D.gradient (g.aiH γ)
  have hnonzero (x : S) : V x ≠ 0 := by
    intro hzero
    have hu := hunit x
    change g.inner x (V x) (V x) = 1 at hu
    rw [hzero, map_zero] at hu
    exact zero_ne_one hu
  have aag := D.lHZ hD V
    (D.bp1 hsmooth) 0 (by simpa only [zero_smul] using aum)
  have bb3 (x : S) (a b c d : Qf (𝓡 2) x) :
      D.jW x a b c d = 0 :=
    D.wxJ x (V x) (hnonzero x) (aag x) a b c d
  refine ⟨fun x => D.plA
    x (V x) (hnonzero x) (aag x), bb3, ?_⟩
  intro x
  simp only [aO.iQ, bb3, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, Real.sqrt_zero]
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
end PoincareMT.bY
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
open RiemannianMetric
variable {n : ℕ} {M : Type u}
  [Qb M] [T3Space M] [Qj M]
  [Qc (Qa ℝ (Fin (n + 1))) M]
  [Qd (𝓡 (n + 1)) ∞ M]
  (hC : ai0.{u}) (F : bY (n + 1) M (Iic 0))
  (hc : ∀ t ≤ 0, mC (F.metric t))
  (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
  {K : ℝ} (hK : 0 ≤ K)
  (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
  {f : M → ℝ} (hf : Qk (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (hunit : aJ6 (F.connection 0) f)
  (hzero : aIC (F.connection 0) f)
def ij6 :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    bY n (aty f) (Iic 0) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf (⊤ : Opens M)
    (fun x _ => awM hunit x) n 0
  let := alx hf (⊤ : Opens M)
    (fun x _ => awM hunit x) n 0
  have hp := F.ij7 hC (by omega)
    hc hop ⟨K, hK, hbound⟩ f hf hunit hzero
  exact F.dSr hf (show (0 : ℝ) ∈ Iic 0 by simp)
    (fun t ht => (hp t ht).2.1) (fun t ht => (hp t ht).2.2)
theorem wxD
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (hn : 0 < n) (p : M)
    (hscalar : 0 < (F.connection 0).aF p)
    (z9 : 0 < (F.metric 0).aEt p) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    let H := F.ij6 hC hc hop hK hbound hf hunit hzero
    let κ := (F.metric 0).aEt p / 2 ^ (n + 2)
    0 < κ ∧ Nonempty (aty f) ∧ ConnectedSpace (aty f) ∧
      NoncompactSpace (aty f) ∧
      (∀ t ≤ 0, mC (H.metric t)) ∧
      (∀ t ≤ 0, ∀ y, (H.connection t).aaO y) ∧
      (∀ t ≤ 0, ∀ y, (H.connection t).iQ y ≤ K) ∧
      (∃ y, 0 < (H.connection 0).aF y ∧
        0 < (H.metric 0).aEt y) ∧
      (∀ t ≤ 0, ∀ y, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal (κ * r ^ n) ≤ (H.metric t).e6 ((H.metric t).ball y r)) ∧
      (∀ t ≤ 0, ∀ y, ∀ r : ℝ, 0 < r →
        (∀ s ∈ Icc (t - r ^ 2) t, ∀ z ∈ (H.metric t).ball y r,
          (H.connection s).iQ z ≤ r⁻¹ ^ 2) →
        ENNReal.ofReal (κ * r ^ n) ≤ (H.metric t).e6 ((H.metric t).ball y r)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf (⊤ : Opens M)
    (fun x _ => awM hunit x) n 0
  let := alx hf (⊤ : Opens M)
    (fun x _ => awM hunit x) n 0
  have hp := F.ij7 hC (by omega)
    hc hop ⟨K, hK, hbound⟩ f hf hunit hzero
  exact F.wxK hn hC hc hop hK hbound hf
    (fun t ht => (hp t ht).2.1) (fun t ht => (hp t ht).2.2) p hscalar z9
end PoincareMT.bY
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem piw
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {J : Set ℝ} (hC : ai0.{u}) (F : bY n M J)
    {a b L S : ℝ} (hJ : Icc a b ⊆ interior J)
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (p : M)
    (hscalar : ∀ t ∈ Icc a b, ∀ x ∈ (F.metric b).ball p L,
      (F.connection t).aF x ≤ S)
    {s t ρ : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hρ : ρ ≤ L)
    (x : M) (hx : x ∈ (F.metric s).ball p ρ) :
    (F.connection t).iQ x ≤ (n : ℝ) ^ 2 * S := by
  have m5 (q : ℝ) (hq : q ∈ Icc a b) (y : M) (v : Qf (𝓡 n) y) :
      0 ≤ (F.connection q).e4 y v v :=
    ((F.connection q).aH9
      (hC.acO n M (F.metric q) (F.connection q)) y (yZ q hq y) v).1
  have lHm := F.c2c hJ p ρ hs
    ⟨hs.1.trans hs.2, le_rfl⟩ hs.2 (fun q hq y _ v => m5 q hq y v) hx
  have hxL : x ∈ (F.metric b).ball p L :=
    lHm.trans_le (ENNReal.ofReal_le_ofReal hρ)
  exact ((F.connection t).b1X
    (hC.acO n M (F.metric t) (F.connection t)) x (yZ t ht x)).trans
      (mul_le_mul_of_nonneg_left (hscalar t ht x hxL) (sq_nonneg _))
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
section Surface
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M]
  [Qd (𝓡 2) ∞ M] [Ql M] [Qr M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
theorem zc8
    (S : akq 2 M)
    (aeV : aC7 S.metric S.connection) :
    Nonempty (mml S) := by
  obtain ⟨G⟩ := gMT S
  exact ⟨⟨G, .edK ⟨S.compactSpace, G.gKY aeV⟩⟩⟩
theorem zcO
    (S : akq 2 M) :
    Nonempty (mml S) :=
  zc8 S S.round
end Surface
section iCK
end iCK
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace Poincare.air
theorem p6b
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (R : X → ℝ) (hR : ∀ y, 0 ≤ R y) (afe : Qi R)
    (p x : X) (hd : 0 < dist p x) (hx : 0 < R x) :
    ∃ q : X, ∃ r : ℝ, q ∈ Metric.ball x (dist p x / 2) ∧
      0 < r ∧ R x ≤ R q ∧ dist p x / 2 ≤ dist p q ∧
      r * Real.sqrt (R q) = dist p x * Real.sqrt (R x) / 4 ∧
      Metric.ball q r ⊆ Metric.ball x (dist p x / 2) ∧
      ∀ y ∈ Metric.ball q r, R y ≤ 4 * R q := by
  let f : X → ℝ := fun y => Real.sqrt (R y)
  let S := Metric.closedBall x (dist p x / 2)
  let L : ℝ := dist p x * f x / 4
  have hfx : 0 < f x := Real.sqrt_pos.mpr hx
  have hL : 0 < L := by dsimp [L]; positivity
  have hbound : BddAbove (f '' S) :=
    (isCompact_closedBall x (dist p x / 2)).bddAbove_image
      (Real.continuous_sqrt.comp afe).continuousOn
  obtain ⟨q, _, _, evy, aby, adh⟩ :=
    Poincare.acI.ioC S f (dist x)
      (fun _ => 0) hbound hL.le (Metric.mem_closedBall_self (by positivity)) hfx
  have hfq : 0 < f q := hfx.trans_le evy
  let r : ℝ := L / f q
  have hr : 0 < r := div_pos hL hfq
  have aed : dist x q + 2 * r ≤ dist p x / 2 := by
    have hcancel : 2 * L / f x = dist p x / 2 := by
      dsimp [L]
      field_simp
      ring
    simpa only [dist_self, zero_add, hcancel, mul_div_assoc] using aby
  have hq : q ∈ Metric.ball x (dist p x / 2) := by
    rw [Metric.mem_ball, dist_comm]
    linarith
  have hsubset : Metric.ball q r ⊆ Metric.ball x (dist p x / 2) := by
    intro y hy
    have hqy : dist q y < r := by simpa [dist_comm] using Metric.mem_ball.mp hy
    have htri := dist_triangle x q y
    rw [Metric.mem_ball, dist_comm]
    linarith
  refine ⟨q, r, hq, hr, ?_, ?_, ?_, hsubset, ?_⟩
  · exact (Real.sqrt_le_sqrt_iff (hR q)).mp evy
  · have htri := dist_triangle p q x
    have hqx := Metric.mem_ball.mp hq
    linarith
  · dsimp [r, L]
    rw [div_mul_cancel₀ _ hfq.ne']
  · intro y hy
    have hqy : dist q y < r := by simpa [dist_comm] using Metric.mem_ball.mp hy
    have hyS : y ∈ S := Metric.ball_subset_closedBall (hsubset hy)
    have hfy : f y ≤ 2 * f q := adh y hyS le_rfl (by
      have htri := dist_triangle x q y
      dsimp [r] at hqy
      linarith)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (R y)) hfy
    dsimp [f] at hsq
    nlinarith [Real.sq_sqrt (hR y), Real.sq_sqrt (hR q)]
end Poincare.air
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Ql M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} {S : afq K}
theorem zg0
    (hC : kD.{u}) (L : awI S)
    {t : ℝ} (ht : t < 0) (p x : L.convergence.limit.carrier.carrier)
    (hd : 0 < ((L.convergence.limit.flow.metric t).edist p x).toReal) :
    let g := L.convergence.limit.flow.metric t
    let R := (L.convergence.limit.flow.connection t).aF
    ∃ q : L.convergence.limit.carrier.carrier, ∃ r : ℝ,
      q ∈ g.ball x ((g.edist p x).toReal / 2) ∧
      0 < r ∧ R x ≤ R q ∧ (g.edist p x).toReal / 2 ≤ (g.edist p q).toReal ∧
      r * Real.sqrt (R q) = (g.edist p x).toReal * Real.sqrt (R x) / 4 ∧
      g.ball q r ⊆ g.ball x ((g.edist p x).toReal / 2) ∧
      (∀ y ∈ g.ball q r, R y ≤ 4 * R q) ∧
      ∀ s ≤ t, ∀ y ∈ g.ball q r,
        (L.convergence.limit.flow.connection s).iQ y ≤ 36 * R q := by
  let C := L.convergence.limit.carrier
  let g := L.convergence.limit.flow.metric t
  let R := (L.convergence.limit.flow.connection t).aF
  let : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) C.carrier
  let : MetricSpace C.carrier := EMetricSpace.toMetricSpace (g.edist_ne_top)
  let : ProperSpace C.carrier := g.a0j (L.convergence.limit.complete t ht)
  have hdist (a b : C.carrier) : dist a b = (g.edist a b).toReal := rfl
  have hball (z : C.carrier) (s : ℝ) : Metric.ball z s = g.ball z s := by
    ext y
    change dist y z < s ↔ g.edist z y < ENNReal.ofReal s
    rw [dist_comm]
    exact edist_lt_ofReal.symm
  obtain ⟨q, r, hq, hr, hR, dz3, jg, hsubset, adh⟩ :=
    Poincare.air.p6b R
      (fun y => (L.cbB hC t ht y).le)
      (L.convergence.limit.ayr hC t) p x hd
      (L.cbB hC t ht x)
  simp only [hdist, hball] at hq dz3 jg hsubset adh
  refine ⟨q, r, hq, hr, hR, dz3, jg, hsubset, adh, ?_⟩
  intro s hs y hy
  have hs0 : s < 0 := hs.trans_lt ht
  have hmono := L.convergence.limit.eXR
    L.dFX y hs0 ht hs
  have hnorm := L.convergence.limit.b1X hC s hs0 y
  have aeG := adh y hy
  dsimp [R] at aeG ⊢
  linarith
theorem zg1
    (hC : kD.{u}) (L : awI S)
    {t : ℝ} (ht : t < 0) (p : L.convergence.limit.carrier.carrier)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t).aF)) :
    let g := L.convergence.limit.flow.metric t
    let R := (L.convergence.limit.flow.connection t).aF
    ∃ (q : ℕ → L.convergence.limit.carrier.carrier) (r : ℕ → ℝ),
      (∀ i, 0 < R (q i) ∧ 0 < r i ∧
        (∀ y ∈ g.ball (q i) (r i), R y ≤ 4 * R (q i)) ∧
        ∀ s ≤ t, ∀ y ∈ g.ball (q i) (r i),
          (L.convergence.limit.flow.connection s).iQ y ≤ 36 * R (q i)) ∧
      Tendsto (fun i => (g.edist p (q i)).toReal) atTop atTop ∧
      Tendsto (fun i => R (q i)) atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => (g.edist p (q i)).toReal * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => r i / (g.edist p (q i)).toReal) atTop (𝓝 0) := by
  classical
  let C := L.convergence.limit.carrier
  let g := L.convergence.limit.flow.metric t
  let R := (L.convergence.limit.flow.connection t).aF
  let : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
  let := g.toMetricSpace
  let : ProperSpace C.carrier := g.a0j (L.convergence.limit.complete t ht)
  have hdist (a b : C.carrier) : dist a b = (g.edist a b).toReal := rfl
  have hchoose (i : ℕ) : ∃ q : C.carrier, ∃ r : ℝ,
      0 < R q ∧ 0 < r ∧
      (∀ y ∈ g.ball q r, R y ≤ 4 * R q) ∧
      (∀ s ≤ t, ∀ y ∈ g.ball q r,
        (L.convergence.limit.flow.connection s).iQ y ≤ 36 * R q) ∧
      (i : ℝ) ≤ (g.edist p q).toReal ∧ (i : ℝ) ≤ R q ∧
      (i : ℝ) ≤ r * Real.sqrt (R q) ∧
      (i : ℝ) ≤ (g.edist p q).toReal * Real.sqrt (R q) ∧
      r / (g.edist p q).toReal ≤ 1 / ((i : ℝ) + 1) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall p (2 * ((i : ℝ) + 1) ^ 2)).bddAbove_image
      (L.convergence.limit.ayr hC t).continuousOn
    obtain ⟨v, ⟨x, rfl⟩, hx⟩ := not_bddAbove_iff.mp aFo (max B (max (i : ℝ) 16))
    have hxB : B < R x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxi : (i : ℝ) < R x :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx
    have yHf : 16 < R x :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
    have iCM : x ∉ Metric.closedBall p (2 * ((i : ℝ) + 1) ^ 2) := by
      intro hxmem
      exact (not_le_of_gt hxB) (hB (mem_image_of_mem _ hxmem))
    have piG : 2 * ((i : ℝ) + 1) ^ 2 < (g.edist p x).toReal := by
      simpa only [Metric.mem_closedBall, dist_comm x p, hdist, not_le] using iCM
    have hd : 0 < (g.edist p x).toReal := by
      nlinarith [sq_nonneg ((i : ℝ) + 1)]
    obtain ⟨q, r, _, hr, eWP, dz3, jg, _, adh, aya⟩ :=
      L.zg0 hC ht p x hd
    have hqx : 0 < R q := (by linarith : 0 < R x).trans_le eWP
    have md5 : 4 < Real.sqrt (R x) := by
      have hs := Real.sq_sqrt (show 0 ≤ R x by linarith)
      nlinarith [Real.sqrt_nonneg (R x)]
    have md6 : 1 ≤ Real.sqrt (R q) := by
      have hs := Real.sqrt_le_sqrt eWP
      linarith
    have hi : 0 < (i : ℝ) + 1 := by positivity
    have hi1 : 1 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have b8Q : (i : ℝ) ≤ (g.edist p q).toReal := by nlinarith
    have ioS : 0 < (g.edist p q).toReal := by linarith
    have dBQ : r ≤ (g.edist p q).toReal := by
      have ioR := Real.sqrt_le_sqrt eWP
      have hmul := mul_le_mul_of_nonneg_left ioR hd.le
      have evz : 0 < Real.sqrt (R q) := Real.sqrt_pos.mpr hqx
      nlinarith [jg]
    let a := r / ((i : ℝ) + 1)
    have ha : 0 < a := div_pos hr hi
    have har : a ≤ r := div_le_self hr.le hi1
    refine ⟨q, a, hqx, ha, ?_, ?_, b8Q, hxi.le.trans eWP, ?_, ?_, ?_⟩
    · intro y hy
      exact adh y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal har))
    · intro s hs y hy
      exact aya s hs y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal har))
    · have hmul := mul_le_mul_of_nonneg_left md5.le hd.le
      have ioQ : ((i : ℝ) + 1) ^ 2 ≤ r * Real.sqrt (R q) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right ioQ hi.le
      have hcancel : ((i : ℝ) + 1) ^ 2 / ((i : ℝ) + 1) = (i : ℝ) + 1 := by
        field_simp
      rw [hcancel] at hdiv
      calc
        (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
        _ ≤ r * Real.sqrt (R q) / ((i : ℝ) + 1) := hdiv
        _ = a * Real.sqrt (R q) := by dsimp [a]; ring
    · exact b8Q.trans (le_mul_of_one_le_right ENNReal.toReal_nonneg md6)
    · apply (div_le_iff₀ ioS).mpr
      calc
        a ≤ (g.edist p q).toReal / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_right dBQ hi.le
        _ = (1 / ((i : ℝ) + 1)) * (g.edist p q).toReal := by ring
  choose q r hpos hr adh aya dz3 hscalar jg ioT hratio using hchoose
  refine ⟨q, r, fun i => ⟨hpos i, hr i, adh i, aya i⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono dz3 tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono hscalar tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono jg tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono ioT tendsto_natCast_atTop_atTop
  · apply squeeze_zero (fun i => div_nonneg (hr i).le ENNReal.toReal_nonneg) hratio
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i => show (i : ℝ) ≤ (i : ℝ) + 1 by linarith) tendsto_natCast_atTop_atTop)
end PoincareMT.awI
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe v u
namespace PoincareMT
private theorem zgD
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (R : (Fin 4 → ι) → ℝ) (hG : IsUnit G.det)
    (c : ℝ) (hc : 0 < c) :
    cqX (c • G) (fun i => c * R i) =
      c⁻¹ * cqX G R := by
  let : Invertible c := invertibleOfNonzero hc.ne'
  unfold cqX
  rw [Matrix.inv_smul G c hG]
  simp only [invOf_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs : (∑ i, ∑ j, c⁻¹ ^ 4 * (∏ r, G⁻¹ (i r) (j r)) *
      (c * R i * (c * R j))) =
      (c⁻¹) ^ 2 * (∑ i, ∑ j, (∏ r, G⁻¹ (i r) (j r)) * (R i * R j)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem iF2
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (x : M) :
    (asA g D c hc).iQ x =
      c⁻¹ * D.iQ x := by
  classical
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := (g.orthonormalBasis x).toBasis
  obtain ⟨A, hA⟩ := D.ene x
  obtain ⟨A', hA'⟩ := (asA g D c hc).ene x
  rw [D.eHI x b A hA,
    (asA g D c hc).eHI
      x b A' hA']
  have hG : IsUnit (Matrix.of (fun i j => g.inner x (b i) (b j))).det := by
    apply isUnit_iff_ne_zero.mpr
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have zgE : (Matrix.of (fun i j => (ac3 g c hc).inner x (b i) (b j))) =
      c • (Matrix.of (fun i j => g.inner x (b i) (b j))) := by
    ext i j
    exact a0l g c hc x (b i) (b j)
  rw [zgE]
  simpa only [c7x] using
    zgD
      (Matrix.of (fun i j => g.inner x (b i) (b j)))
      (fun i : Fin 4 → Fin (Module.finrank ℝ (Qf (𝓡 n) x)) =>
        D.jW x (b (i 0)) (b (i 1)) (b (i 2)) (b (i 3))) hG c hc
variable [Ql M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
theorem a9p.ac3
    {g : RiemannianMetric n M} {D : aO g} {κ : ℝ}
    (hκ : a9p g D κ) (c : ℝ) (hc : 0 < c) :
    a9p (ac3 g c hc)
      (asA g D c hc) κ := by
  refine ⟨hκ.1, fun p r hr hbound => ?_⟩
  have hq : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hs : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have kq : ∀ x ∈ g.ball p (r / Real.sqrt c),
      |D.iQ x| ≤ (r / Real.sqrt c)⁻¹ ^ 2 := by
    intro x hx
    have hb := hbound x ((cJj g c hc p r).symm ▸ hx)
    rw [iF2, abs_mul,
      abs_of_pos (inv_pos.mpr hc)] at hb
    have heq : (r / Real.sqrt c)⁻¹ ^ 2 = c * r⁻¹ ^ 2 := by
      rw [inv_div, div_eq_mul_inv, mul_pow, hs]
    rw [heq]
    have := mul_le_mul_of_nonneg_left hb hc.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using this
  have hv := hκ.2 p (r / Real.sqrt c) (div_pos hr hq) kq
  rw [auP] at hv ⊢
  rw [cJj, djz,
    MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have jg : ENNReal.ofReal (Real.sqrt c) ^ n *
      ENNReal.ofReal (κ * (r / Real.sqrt c) ^ n) = ENNReal.ofReal (κ * r ^ n) := by
    rw [← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_mul (pow_nonneg hq.le n)]
    congr 1
    rw [div_pow]
    field_simp [hq.ne']
  rw [← jg]
  exact mul_le_mul_right hv _
namespace bY
attribute [local instance] aMS aTa
theorem iFX {J : Set ℝ} (F : bY n M J)
    (t : ℝ) {κ : ℝ} (hκ : a9p (F.metric t) (F.connection t) κ) :
    a9p ((F.ulift : bY n (ULift.{v} M) J).metric t)
      (F.ulift.connection t) κ := by
  refine ⟨hκ.1, fun p r hr hbound => ?_⟩
  rw [auP, F.gwh,
    ← auP]
  apply hκ.2 p.down r hr
  intro q hq
  have hmem : (ULift.up q : ULift.{v} M) ∈ (F.ulift.metric t).ball p r := by
    simpa only [RiemannianMetric.ball, Set.mem_ofPred_eq, F.cHT] using hq
  simpa only [F.b0V] using hbound (ULift.up q) hmem
theorem qiW {J : Set ℝ} (F : bY n M J) (t : ℝ)
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : ULift.{v} M) (a b : Qf (𝓡 n) x) :
    (F.ulift.connection t).k8 (fun y => f y.down) x a b =
      (F.connection t).k8 f x.down
        (mfderiv (𝓡 n) (𝓡 n) ULift.down x a)
        (mfderiv (𝓡 n) (𝓡 n) ULift.down x b) := by
  let e := Poincare.Manifold.bdh (𝓡 n) M
  exact (F.ulift.connection t).cx3 (F.connection t)
    e.contMDiff.contMDiffAt
    (Filter.Eventually.of_forall fun y => ⟨e.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
    (Filter.Eventually.of_forall fun y a b => rfl) hf.contMDiffAt a b
end bY
end PoincareMT
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
local instance cbE {N : Type*} [Qb N]
    [SecondCountableTopology N] : SecondCountableTopology (ULift.{u} N) :=
  Homeomorph.ulift.secondCountableTopology
local instance ezf {N : Type*} [Qb N]
    [Qj N] : Qj (ULift.{u} N) :=
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Ql M] [Qr M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} {S : afq K}
noncomputable def mmU
    (hC : kD.{u}) (L : awI S)
    (t : ℝ) (ht : t < 0)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.convergence.limit.carrier.carrier,
      |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    akq 3 (ULift.{u} L.convergence.limit.carrier.carrier) := by
  letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  let F := L.convergence.limit.flow
  let H : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  have hc : 0 < |t|⁻¹ := inv_pos.mpr (abs_pos.mpr ht.ne)
  refine
    { metric := ac3 (H.metric t) |t|⁻¹ hc
      connection := asA (H.metric t) (H.connection t) |t|⁻¹ hc
      dimension := Or.inr rfl
      complete := cj3 _ _ _
        ((F.daL t).mpr (L.convergence.limit.complete t ht))
      a6N := ?_
      cUe := ?_
      a72 := ?_
      kappa := K.kappa / 729
      aqS := div_pos K.aqS (by norm_num)
      dFW := ?_
      potential := fun x => L.potential (x.down, t)
      b2G := ?_
      bMT := ?_ }
  · obtain ⟨x, hx⟩ := L.fS6 t ht
    refine ⟨ULift.up x, ?_⟩
    rw [iF2]
    change |t|⁻¹⁻¹ * (F.ulift.connection t).iQ (ULift.up x) ≠ 0
    rw [F.b0V]
    exact mul_ne_zero (inv_ne_zero hc.ne') hx
  · intro x
    exact jL1 _ _ _ _ x
      ((F.cAl t x).mpr
        (L.convergence.limit.au2 t ht x.down))
  · obtain ⟨B, hB, a34⟩ := hbound
    refine ⟨|t| * B, mul_nonneg (abs_nonneg _) hB, fun x => ?_⟩
    rw [iF2, inv_inv, abs_mul,
      abs_abs]
    change |t| * |(F.ulift.connection t).iQ x| ≤ |t| * B
    rw [F.b0V]
    exact mul_le_mul_of_nonneg_left (a34 x.down) (abs_nonneg _)
  · exact (F.iFX t
      (L.convergence.limit.j3F
        hC K.aqS L.dFW L.dFX ht)).ac3 _ hc
  · exact ((L.f2j t ht).comp
      (Poincare.Manifold.bdh (𝓡 3) L.convergence.limit.carrier.carrier).contMDiff).of_le
        (by norm_cast)
  · intro x a b
    rw [dj1]
    change (H.connection t).e4 x a b +
      (H.connection t).k8 (fun y => L.potential (y.down, t)) x a b = _
    rw [F.qiW t (L.f2j t ht)]
    have awc := F.lhi
      (Poincare.Manifold.bdh (𝓡 3) L.convergence.limit.carrier.carrier) t x a b
    change (H.connection t).e4 x a b = _ at awc
    rw [awc]
    rw [a0l]
    change (F.connection t).e4 x.down
        (mfderiv (𝓡 3) (𝓡 3) ULift.down x a) (mfderiv (𝓡 3) (𝓡 3) ULift.down x b) +
      (F.connection t).k8 (fun y => L.potential (y, t)) x.down
        (mfderiv (𝓡 3) (𝓡 3) ULift.down x a) (mfderiv (𝓡 3) (𝓡 3) ULift.down x b) =
      (1 / 2 : ℝ) * (|t|⁻¹ * (F.metric t).inner x.down
        (mfderiv (𝓡 3) (𝓡 3) ULift.down x a) (mfderiv (𝓡 3) (𝓡 3) ULift.down x b))
    have heq := L.bMT t ht x.down
      (mfderiv (𝓡 3) (𝓡 3) ULift.down x a) (mfderiv (𝓡 3) (𝓡 3) ULift.down x b)
    have hcoeff : (1 / 2 : ℝ) * |t|⁻¹ = -(1 / (2 * t)) := by
      rw [abs_of_neg ht]
      field_simp
    rw [← mul_assoc, hcoeff]
    change (F.connection t).e4 _ _ _ + (F.connection t).k8 _ _ _ _ +
      1 / (2 * t) * (F.metric t).inner _ _ _ = 0 at heq
    linarith only [heq]
end PoincareMT.awI
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aO
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [CompactSpace M] [Nonempty M] {g : RiemannianMetric 3 M}
theorem zgz (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qk (𝓡 3) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qf (𝓡 3) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (aeV : aC7 g D)
    (x : M) (v w : Qf (𝓡 3) x) :
    D.e4 x v w = lambda * g.inner x v w := by
  obtain ⟨c, _, hsec⟩ := aeV
  have m5 (y : M) (a b : Qf (𝓡 3) y) :
      D.e4 y a b = 2 * c * g.inner y a b := by
    have h := D.eHF y c
      (D.cOk y c (hsec y)) a b
    norm_num at h
    exact h
  have hunit (y : M) : ∃ a : Qf (𝓡 3) y, g.inner y a a = 1 := by
    let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let i : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) y)) := ⟨0, by simp [TangentSpace]⟩
    refine ⟨g.orthonormalBasis y i, ?_⟩
    change inner ℝ (g.orthonormalBasis y i) (g.orthonormalBasis y i) = 1
    simp
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  obtain ⟨a, ha⟩ := hunit p
  obtain ⟨b, hb⟩ := hunit q
  have hmax := D.kKI hf (hp.isLocalMax (by simp)) a
  have hmin := D.nSF hf (hq.isLocalMin (by simp)) b
  have hp' := adR p a a
  have hq' := adR q b b
  rw [m5, ha] at hp'
  rw [m5, hb] at hq'
  have hc : 2 * c = lambda := by linarith
  rw [m5, hc]
end PoincareMT.aO
namespace PoincareMT.bY
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem zgA (F : bY 3 M (Iio 0))
    (m5 : ∀ t : ℝ, t < 0 → ∀ x : M, ∀ u v : Qf (𝓡 3) x,
      (F.connection t).e4 x u v = -(1 / (2 * t)) * (F.metric t).inner x u v)
    (t : ℝ) (ht : t < 0) :
    Nonempty (bDC (F.metric (-1)) (F.metric t) |t|) := by
  refine ⟨{ map := Diffeomorph.refl (𝓡 3) M ∞, inner_eq := ?_ }⟩
  intro x u v
  have hg (s : ℝ) (hs : s < 0) :
      Qp (fun z => (F.metric z).inner x u v) ((F.metric s).inner x u v / s) s := by
    have h := (F.equation s hs x u v).hasDerivAt (isOpen_Iio.mem_nhds hs)
    have hc : -2 * (F.connection s).e4 x u v = (F.metric s).inner x u v / s := by
      rw [m5 s hs]
      ring
    rwa [hc] at h
  have hq (s : ℝ) (hs : s < 0) :
      Qp (fun z => (F.metric z).inner x u v / (-z)) 0 s := by
    have h := (hg s hs).div (hasDerivAt_id s).neg (neg_ne_zero.mpr (ne_of_lt hs))
    have hc : ((F.metric s).inner x u v / s * (-s) -
        (F.metric s).inner x u v * (-1)) / (-s) ^ 2 = 0 := by
      field_simp [ne_of_lt hs]
      ring
    simp only [Pi.neg_apply, id_eq] at h
    rwa [hc] at h
  have heq := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
    (fun s hs => (hq s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hq s hs).deriv) ht (show (-1 : ℝ) ∈ Iio 0 by norm_num)
  norm_num only [neg_neg, div_one] at heq
  have h := (div_eq_iff (neg_ne_zero.mpr (ne_of_lt ht))).mp heq
  simpa only [Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply,
    abs_of_neg ht, mul_comm] using h
end PoincareMT.bY
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Ql M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} {S : afq K}
theorem zgB
    (hC : kD.{u}) (L : awI S)
    [CompactSpace L.convergence.limit.carrier.carrier]
    (aeV : ∀ t : ℝ, t < 0 →
      aC7 (L.convergence.limit.flow.metric t)
        (L.convergence.limit.flow.connection t)) :
    fSi S L := by
  let : Qj L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  have hbound := L.convergence.limit.qiV hC
  let S₀ := L.qiU hC (hbound (-1) (by norm_num))
  have m5 (t : ℝ) (ht : t < 0) (x : L.convergence.limit.carrier.carrier)
      (v w : Qf (𝓡 3) x) :
      (L.convergence.limit.flow.connection t).e4 x v w =
        -(1 / (2 * t)) * (L.convergence.limit.flow.metric t).inner x v w := by
    apply (L.convergence.limit.flow.connection t).zgz
      ((L.f2j t ht).of_le (by norm_cast))
      (fun y a b => ?_) (aeV t ht)
    have h := L.bMT t ht y a b
    linarith
  let G : apL S₀ :=
    { flow := L.convergence.limit.flow
      drH := rfl
      ccu := fun t ht =>
        L.convergence.limit.flow.zgA m5 t ht }
  refine ⟨hbound, ?_⟩
  exact ⟨S₀, G, rfl, rfl, ⟨.edK ⟨inferInstance, aeV⟩⟩⟩
end PoincareMT.awI
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Ql M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} {S : afq K}
theorem qi3
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (a b : ℝ) (hb : b < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b,
      ∀ x : L.convergence.limit.carrier.carrier,
      ∀ v : Qf (𝓡 3) x,
        |(L.convergence.limit.flow.connection t).e4 x v v| ≤
          C * (L.convergence.limit.flow.metric t).inner x v v := by
  obtain ⟨B, hB, kq⟩ := L.convergence.limit.zgC
    hC L.dFX hb (hbound b hb)
  refine ⟨27 * B, by positivity, ?_⟩
  intro t ht x v
  have hv : 0 ≤ (L.convergence.limit.flow.metric t).inner x v v := by
    by_cases h : v = 0
    · simp [h]
    · exact ((L.convergence.limit.flow.metric t).pos x v h).le
  have awc := (L.convergence.limit.flow.connection t).bxt x v
  have hdim : Module.finrank ℝ (Qf (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  simp only [Fintype.card_fin, hdim] at awc
  norm_num at awc
  exact awc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (kq t ht.2 x))
      (by norm_num : (0 : ℝ) ≤ 27)) hv)
theorem zhe
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (a b : ℝ) (hb : b < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b,
      ∀ x : L.convergence.limit.carrier.carrier,
      ∀ v : Qf (𝓡 3) x,
        |(L.convergence.limit.flow.connection t).k8
          (fun y => L.potential (y, t)) x v v| ≤
            C * (L.convergence.limit.flow.metric t).inner x v v := by
  obtain ⟨C, hC0, m5⟩ := L.qi3 hC hbound a b hb
  have hbpos : 0 < -2 * b := by linarith
  refine ⟨1 / (-2 * b) + C, add_nonneg (one_div_nonneg.mpr hbpos.le) hC0, ?_⟩
  intro t ht x v
  have ht0 : t < 0 := ht.2.trans_lt hb
  have hv : 0 ≤ (L.convergence.limit.flow.metric t).inner x v v := by
    by_cases h : v = 0
    · simp [h]
    · exact ((L.convergence.limit.flow.metric t).pos x v h).le
  have jg : |1 / (2 * t)| ≤ 1 / (-2 * b) := by
    rw [abs_div, abs_one, abs_of_neg (by linarith : 2 * t < 0)]
    apply one_div_le_one_div_of_le (by linarith : 0 < -2 * b)
    linarith [ht.2]
  have aze := L.bMT t ht0 x v v
  have heq : (L.convergence.limit.flow.connection t).k8
      (fun y => L.potential (y, t)) x v v =
      -(1 / (2 * t)) * (L.convergence.limit.flow.metric t).inner x v v -
        (L.convergence.limit.flow.connection t).e4 x v v := by linarith
  rw [heq]
  calc
    _ ≤ |-(1 / (2 * t)) * (L.convergence.limit.flow.metric t).inner x v v| +
        |(L.convergence.limit.flow.connection t).e4 x v v| := abs_sub _ _
    _ ≤ (1 / (-2 * b)) * (L.convergence.limit.flow.metric t).inner x v v +
        C * (L.convergence.limit.flow.metric t).inner x v v := by
      rw [abs_mul, abs_neg, abs_of_nonneg hv]
      exact add_le_add (mul_le_mul_of_nonneg_right jg hv) (m5 t ht x v)
    _ = _ := by ring
theorem zhf
    (L : awI S)
    (x : L.convergence.limit.carrier.carrier) :
    Qg (fun t => (L.convergence.limit.flow.metric t).cV x
      ((L.convergence.limit.flow.connection t).gradient
        (fun y => L.potential (y, t)) x)) (Iio 0) := by
  intro t ht
  exact ((L.convergence.limit.flow.mmY
    (by simpa only [interior_Iio] using ht) L.dVB x).continuousAt.sqrt).continuousWithinAt
theorem zhg
    (L : awI S)
    (x : L.convergence.limit.carrier.carrier) (a b : ℝ) (hb : b < 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc a b,
      (L.convergence.limit.flow.metric t).cV x
        ((L.convergence.limit.flow.connection t).gradient
          (fun y => L.potential (y, t)) x) ≤ A := by
  have hc := (L.zhf x).mono
    (show Icc a b ⊆ Iio 0 from fun _ ht => ht.2.trans_lt hb)
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨max A 0, le_max_right _ _, fun t ht =>
    (hA (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩
theorem zhh
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (a b : ℝ) (hb : b < 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ∀ x : L.convergence.limit.carrier.carrier,
      ∀ v : Qf (𝓡 3) x,
        (L.convergence.limit.flow.metric s).cV x v ≤
          A * (L.convergence.limit.flow.metric t).cV x v := by
  obtain ⟨C, hC0, m5⟩ := L.qi3 hC hbound a b hb
  refine ⟨Real.exp (C * (b - a)), Real.exp_pos _, ?_⟩
  intro s hs t ht x v
  have hsub : Icc a b ⊆ Iio 0 := fun _ hr => hr.2.trans_lt hb
  have hd : |s - t| ≤ b - a := abs_le.mpr ⟨by linarith [hs.1, ht.2],
    by linarith [hs.2, ht.1]⟩
  exact (L.convergence.limit.flow.cHS
    (convex_Icc a b) hsub x v C (fun r hr => m5 r hr x v) ht hs).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hC0)) (Real.sqrt_nonneg _))
end PoincareMT.awI
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Ql M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} {S : afq K}
theorem zg9
    (L : awI S)
    {Φ : ℝ → L.convergence.limit.carrier.carrier → L.convergence.limit.carrier.carrier}
    (hs : Qe (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun z : ℝ × L.convergence.limit.carrier.carrier => Φ z.1 z.2) (Iio 0 ×ˢ univ))
    (hΦ : ∀ t < 0, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-((L.convergence.limit.flow.connection t).gradient
          (fun y => L.potential (y, t)) (Φ t x)))))
    (oC : ∀ x, Φ (-1) x = x) {t : ℝ} (ht : t < 0)
    (x : L.convergence.limit.carrier.carrier) (v w : Qf (𝓡 3) x) :
    (L.convergence.limit.flow.metric t).inner (Φ t x)
      (mfderiv (𝓡 3) (𝓡 3) (Φ t) x v) (mfderiv (𝓡 3) (𝓡 3) (Φ t) x w) =
        (-t) * (L.convergence.limit.flow.metric (-1)).inner x v w := by
  have hf : Qe (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × L.convergence.limit.carrier.carrier => L.potential (z.2, z.1))
      (Iio 0 ×ˢ univ) :=
    L.dVB.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn
      (fun z hz => ⟨mem_univ z.2, hz.1⟩)
  have h := L.convergence.limit.flow.v5L
    isOpen_Iio hf hs hΦ (fun s hs => ne_of_lt hs) L.bMT
    (s := -1) (by norm_num) ht x v w
  have hfun : Φ (-1) = id := funext oC
  rw [hfun, mfderiv_id] at h
  simpa only [div_neg, div_one, id_eq, ContinuousLinearMap.id_apply] using h
end PoincareMT.awI
end
section
set_option backward.isDefEq.respectTransparency true
open Set Bundle
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Ql M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qj M]
  {K : oz 3 M} {S : afq K}
theorem zhd (L : awI S) :
    Qe (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p : ℝ × L.convergence.limit.carrier.carrier =>
        TotalSpace.mk' (Qa ℝ (Fin 3)) p.2
          (-((L.convergence.limit.flow.connection p.1).gradient
            (fun y => L.potential (y, p.1)) p.2))) (Iio 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  have hf := L.dVB.contMDiffAt
    ((isOpen_univ.prod isOpen_Iio).mem_nhds (show (x, t) ∈ univ ×ˢ Iio 0 from ⟨mem_univ _, ht⟩))
  exact (L.convergence.limit.flow.v5J
    (by simpa only [interior_Iio] using ht)
    (hf.comp (t, x) (contMDiffAt_snd.prodMk contMDiffAt_fst))).contMDiffWithinAt
end PoincareMT.awI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem xK7 (C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ C ≤ B ∧
      ∀ (F : kW.{u}) (t : ℝ) (x : (F.slice t).carrier)
        (Q r0 : ℝ), 0 ≤ C → 0 < r0 →
        (F.connection t).aF x ≤ Q → Q ≤ r0⁻¹ ^ 2 →
        (C / 6) * Q ≤ r0⁻¹ ^ 2 →
        (∀ y ∈ (F.metric t).ball x (r0 / (8 * B)),
          r0⁻¹ ^ 2 ≤ (F.connection t).aF y →
          ajR F t y F.parameters.epsilon C) →
        ∀ y ∈ (F.metric t).ball x (r0 / (8 * B)),
          (F.connection t).aF y ≤ 2 * r0⁻¹ ^ 2 := by
  obtain ⟨B, hB, hCB, oq⟩ := l01.{u} C
  refine ⟨B, hB, hCB, ?_⟩
  intro F t x Q r0 hC hr0 hcenter hQ o8 ae8
  apply Proofs.wI.l1J (F.metric t) (F.connection t)
    (nD.atH (F.connection t)) (zero_lt_one.trans_le hB) hr0 x
    (hcenter.trans hQ)
  intro z hz tW v hv
  have l0h := Proofs.wI.ecu
    (F.metric t) x (r0 / (8 * B)) hz
  have ecL : x ∈ connectedComponent z := by
    rw [← connectedComponent_eq l0h]
    exact mem_connectedComponent
  have nW : (C / 6) * (F.connection t).aF x ≤
      (F.connection t).aF z :=
    (mul_le_mul_of_nonneg_left hcenter (by positivity)).trans (o8.trans tW)
  have h := oq F t x z ecL nW (ae8 z hz tW)
  exact ((F.connection t).itY z v hv).trans h.2.1
end PoincareMT.je
end
