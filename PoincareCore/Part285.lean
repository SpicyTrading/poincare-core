/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PoincareCore.Part281
import PoincareCore.Part280
local notation:max "Qa" => TangentSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ContDiffAt
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => NormedSpace
local notation:max "Qh" => HasDerivAt
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ContDiff
local notation:max "Qk" => MDifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  (R : agU G p) (j : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j) (η : ℝ → Qb ℝ (Fin n))
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : (h.symm ▸ v : G.Horizontal r).val = v.val := by
  cases h
  rfl
theorem vAb (V : aoo G p R) {s : ℝ}
    (hs : s ∈ nU a b)
    (hV : ∀ v, V.wJ s v = bI1 R j lift η (s, v))
    (hright : (G.jN.cylinder j).tol9 (lift (R.curve s)) = R.curve s) :
    (axO V s).val =
      ((G.jN.metric j).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 (η s)).val := by
  have aeF : (axO V s).val = (cmw V s 0).val :=
    cIK (V.a0M s) _
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  rw [aeF, fh5 V hs hzero]
  have heq : (fun v => V.wJ s v) =
      (fun v => c1p R j lift η (s, v)) :=
    funext (fun v => (hV v).trans (eQI R j lift η hright))
  rw [heq]
  exact luF R j lift η s
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ip" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem xcG
    (hs : ContMDiff Ip Ip ∞ a0N)
    (p : aZ × ℝ) (v : Qa Ip p) :
    (mfderiv Ip Ip a0N p v).2 = -v.2 := by
  have hc := mfderiv_comp_apply p
    (mdifferentiableAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)))
    (hs.mdifferentiable (by simp) p) v
  have he : Prod.snd ∘ a0N =
      fun p : aZ × ℝ => -p.2 := rfl
  change @Eq ℝ _ _ at hc
  rw [he] at hc
  change (mfderiv Ip 𝓘(ℝ, ℝ) (-Prod.snd) p v : ℝ) =
    mfderiv Ip 𝓘(ℝ, ℝ) Prod.snd (a0N p)
      (mfderiv Ip Ip a0N p v) at hc
  rw [mfderiv_neg, mfderiv_snd, mfderiv_snd] at hc
  exact hc.symm
variable {M : Type*} [Qc M] [Qf V M]
  [Qi (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
theorem pAQ (N : ais K) :
    N.cover ∘ a0N = N.cover := by
  funext p
  exact ((N.bTA p (a0N p)).mpr (Or.inr rfl)).symm
theorem xcH
    (N : ais K)
    (Z : (x : M) → TangentSpace (𝓡 3) x) (p : aZ × ℝ) :
    let Y := mpullback Ip (𝓡 3) N.cover Z
    mfderiv Ip Ip a0N p (Y p) =
      Y (a0N p) := by
  let Y := mpullback Ip (𝓡 3) N.cover Z
  let tau := a0N
  have hi (q : aZ × ℝ) : (mfderiv Ip (𝓡 3) N.cover q).IsInvertible :=
    ⟨N.aY4.mfderivToContinuousLinearEquiv (by simp) q, rfl⟩
  have hd := congrArg (fun f : aZ × ℝ → M =>
    (mfderiv Ip (𝓡 3) f p (Y p) : V))
    (pAQ N)
  have hcomp := mfderiv_comp_apply p
    (N.aY4.contMDiff.mdifferentiable (by simp) (tau p))
    (N.cmR.mdifferentiable (by simp) p) (Y p)
  change @Eq V _ _ at hcomp
  have hpoint := congrFun (pAQ N) p
  change N.cover (tau p) = N.cover p at hpoint
  have hz : (Z (N.cover (tau p)) : V) = Z (N.cover p) :=
    congrArg (fun x => (Z x : V)) hpoint
  apply (hi (tau p)).injective
  change @Eq V ((mfderiv Ip (𝓡 3) N.cover (tau p))
      (mfderiv Ip Ip tau p (Y p)))
    ((mfderiv Ip (𝓡 3) N.cover (tau p)) (Y (tau p)))
  exact (hcomp.symm.trans hd).trans
    (((hi p).self_apply_inverse _).trans
      (hz.symm.trans ((hi (tau p)).self_apply_inverse _).symm))
theorem xbZ
    (N : ais K)
    (Z : (x : M) → Qa (𝓡 3) x) (p : aZ × ℝ) :
    (mpullback Ip (𝓡 3) N.cover Z (a0N p)).2 =
      -(mpullback Ip (𝓡 3) N.cover Z p).2 := by
  have h := congrArg (fun v : Qa Ip (a0N p) => v.2)
    (xcH N Z p)
  rw [xcG N.cmR] at h
  exact h.symm
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped ENNReal Topology
theorem EMetricSpace.w2J
    {X : Type*} (d₀ d₁ : EMetricSpace X)
    (hcomplete : @CompleteSpace X d₀.toUniformSpace)
    (htop : d₀.toUniformSpace.toTopologicalSpace = d₁.toUniformSpace.toTopologicalSpace)
    {C : ℝ}
    (hbound : ∀ x y, d₀.edist x y ≤ ENNReal.ofReal C * d₁.edist x y) :
    @CompleteSpace X d₁.toUniformSpace := by
  let : EMetricSpace X := d₁
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  have lRa := EMetric.cauchySeq_iff.mp hu
  have abE : ∃ x, Tendsto u atTop (@nhds X d₀.toUniformSpace.toTopologicalSpace x) := by
    let : EMetricSpace X := d₀
    let : CompleteSpace X := hcomplete
    apply cauchySeq_tendsto_of_complete
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := lRa (ε / ENNReal.ofReal C)
      (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
    refine ⟨N, ?_⟩
    intro m hm k hk
    exact (hbound (u m) (u k)).trans_lt
      (ENNReal.mul_lt_of_lt_div' (hN m hm k hk))
  change ∃ x, Tendsto u atTop (@nhds X d₁.toUniformSpace.toTopologicalSpace x)
  rw [← htop]
  exact abE
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
namespace Diffeomorph
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [Qd E₁] [Qg 𝕜 E₁]
  {E₂ : Type*} [Qd E₂] [Qg 𝕜 E₂]
  {E₃ : Type*} [Qd E₃] [Qg 𝕜 E₃]
  {H₁ : Type*} [Qc H₁] {H₂ : Type*} [Qc H₂]
  {H₃ : Type*} [Qc H₃]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {I₃ : ModelWithCorners 𝕜 E₃ H₃}
  {M₁ : Type*} [Qc M₁] [Qf H₁ M₁]
  {M₂ : Type*} [Qc M₂] [Qf H₂ M₂]
  {M₃ : Type*} [Qc M₃] [Qf H₃ M₃]
  {n : ℕ∞ω}
theorem mfderiv_comp (e : Diffeomorph I₂ I₃ M₂ M₃ n) (hn : n ≠ 0)
    (f : M₁ → M₂) (x : M₁) :
    mfderiv I₁ I₃ (e ∘ f) x =
      (mfderiv I₂ I₃ e (f x)).comp (mfderiv I₁ I₂ f x) := by
  by_cases hf : Qk I₁ I₂ f x
  · exact _root_.mfderiv_comp x (e.contMDiff.mdifferentiable hn _) hf
  · have hcomp : ¬ Qk I₁ I₃ (e ∘ f) x := by
      intro h
      have wL := (e.symm.contMDiff.mdifferentiable hn _).comp x h
      have heq : e.symm ∘ (e ∘ f) = f := funext (fun y => e.symm_apply_apply (f y))
      rw [heq] at wL
      exact hf wL
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp,
      mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.comp_zero]
theorem pxB (e : Diffeomorph I₂ I₃ M₂ M₃ n) (hn : n ≠ 0)
    (f : M₁ → M₃) (x : M₁) :
    (mfderiv I₂ I₃ e (e.symm (f x))).comp (mfderiv I₁ I₂ (e.symm ∘ f) x) =
      mfderiv I₁ I₃ f x := by
  have h := e.mfderiv_comp (I₁ := I₁) hn (e.symm ∘ f) x
  have heq : e ∘ (e.symm ∘ f) = f := funext (fun y => e.apply_symm_apply (f y))
  rw [heq] at h
  exact h.symm
end Diffeomorph
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped ContDiff Topology
namespace PoincareMT.lN
theorem itu
    {E F G : Type*} [Qd E] [Qg ℝ E]
    [Qd F] [Qg ℝ F]
    [Qd G] [Qg ℝ G]
    {f : ℕ → E → F} {g : ℕ → F → G} {f₀ : E → F} {g₀ : F → G}
    {p : ℕ → E} {p₀ : E} (r : ℕ)
    (hf₀ : Qe ℝ ∞ f₀ p₀) (hg₀ : Qe ℝ ∞ g₀ (f₀ p₀))
    (hf : ∀ᶠ k in atTop, Qe ℝ ∞ (f k) (p k))
    (hg : ∀ᶠ k in atTop, Qe ℝ ∞ (g k) (f k (p k)))
    (aO6 : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ m f₀ p₀)))
    (bq4 : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (g k) (f k (p k))) atTop
      (𝓝 (iteratedFDeriv ℝ m g₀ (f₀ p₀)))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (g k ∘ f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (g₀ ∘ f₀) p₀)) := by
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  rw [iteratedFDeriv_comp hg₀ hf₀ hr]
  have d5G : Tendsto (fun k =>
      (ftaylorSeries ℝ (g k) (f k (p k))).taylorComp (ftaylorSeries ℝ (f k) (p k)) r)
      atTop (𝓝 ((ftaylorSeries ℝ g₀ (f₀ p₀)).taylorComp (ftaylorSeries ℝ f₀ p₀) r)) := by
    unfold FormalMultilinearSeries.taylorComp
    apply tendsto_finsetSum
    intro c _
    let B := c.compAlongOrderedFinpartitionL ℝ E F G
    exact (B.continuous_uncurry_of_multilinear.tendsto _).comp
      ((bq4 c.length c.length_le).prodMk_nhds
        (tendsto_pi_nhds.mpr (fun i => aO6 (c.partSize i) (c.partSize_le i))))
  apply d5G.congr'
  filter_upwards [hf, hg] with k hfk hgk
  exact (iteratedFDeriv_comp hgk hfk hr).symm
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
theorem pxK {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {L a Q T s : 𝕜} (ha : a ∈ Ico 0 L)
    (hQ : 0 < Q) (hT : T ≤ Q * a) (hs : s ∈ Icc (-T) 0) :
    a + s / Q ∈ Ico 0 L := by
  have hlo : -a ≤ s / Q := (le_div_iff₀ hQ).2 (by nlinarith [hs.1])
  have hhi : s / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le
  exact ⟨by linarith, by linarith [ha.2]⟩
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.lN
variable {ι E F G H : Type*}
  [Qd E] [Qg ℝ E]
  [Qd F] [Qg ℝ F]
  [Qd G] [Qg ℝ G]
  [Qd H] [Qg ℝ H]
def akd (n : ℕ) (f : ι → E → F) (p : ι → E) : Prop :=
  ∀ m ≤ n, ∃ C : ℝ, ∀ i, ‖iteratedFDeriv ℝ m (f i) (p i)‖ ≤ C
theorem akd.b4F {m n : ℕ} {f : ι → E → F} {p : ι → E}
    (h : akd n f p) (hmn : m ≤ n) : akd m f p :=
  fun _ hj => h _ (hj.trans hmn)
theorem akd.bp8 {n : ℕ} {f : ι → E → F} {p : ι → E}
    (h : akd n f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ i, ‖iteratedFDeriv ℝ m (f i) (p i)‖ ≤ C := by
  classical
  choose c hc using fun j : Fin (n + 1) => h j.1 (by omega)
  let C := ∑ j, max (c j) 0
  refine ⟨C, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro m hm i
  let j : Fin (n + 1) := ⟨m, by omega⟩
  exact (hc j i).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ j)))
theorem akd.congr {n : ℕ} {f g : ι → E → F} {p : ι → E}
    (h : akd n f p) (heq : ∀ i, f i =ᶠ[𝓝 (p i)] g i) :
    akd n g p := by
  intro m hm
  obtain ⟨C, hC⟩ := h m hm
  refine ⟨C, fun i => ?_⟩
  rw [← ((heq i).iteratedFDeriv ℝ m).eq_of_nhds]
  exact hC i
theorem akd.prodMk {n : ℕ} {f : ι → E → F} {g : ι → E → G}
    {p : ι → E} (hf : akd n f p) (hg : akd n g p)
    (hcf : ∀ i, Qe ℝ ∞ (f i) (p i)) (hcg : ∀ i, Qe ℝ ∞ (g i) (p i)) :
    akd n (fun i x => (f i x, g i x)) p := by
  intro m hm
  obtain ⟨Cf, hCf⟩ := hf m hm
  obtain ⟨Cg, hCg⟩ := hg m hm
  refine ⟨max Cf Cg, fun i => ?_⟩
  rw [iteratedFDeriv_prodMk (hcf i) (hcg i)
    (by exact_mod_cast le_top (a := (m : ℕ∞))), ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hCf i) (hCg i)
theorem akd.sub {n : ℕ} {f g : ι → E → F} {p : ι → E}
    (hf : akd n f p) (hg : akd n g p)
    (hcf : ∀ i, Qe ℝ ∞ (f i) (p i)) (hcg : ∀ i, Qe ℝ ∞ (g i) (p i)) :
    akd n (fun i x => f i x - g i x) p := by
  intro m hm
  obtain ⟨Cf, hCf⟩ := hf m hm
  obtain ⟨Cg, hCg⟩ := hg m hm
  refine ⟨Cf + Cg, fun i => ?_⟩
  have hr : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (m : ℕ∞))
  rw [fun_iteratedFDeriv_sub_apply ((hcf i).of_le hr) ((hcg i).of_le hr)]
  exact (norm_sub_le _ _).trans (add_le_add (hCf i) (hCg i))
theorem akd.clm {n : ℕ} {f : ι → E → F} {p : ι → E}
    (hf : akd n f p) (hcf : ∀ i, Qe ℝ ∞ (f i) (p i))
    (L : F →L[ℝ] G) : akd n (fun i x => L (f i x)) p := by
  intro m hm
  obtain ⟨C, hC⟩ := hf m hm
  refine ⟨‖L‖ * C, fun i => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (hcf i)
    (by exact_mod_cast le_top (a := (m : ℕ∞)))).trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg L))
private theorem w2G (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G} {p : E} (r : ℕ)
    (hf : Qe ℝ ∞ f p) (hg : Qe ℝ ∞ g p) :
    ‖iteratedFDeriv ℝ r (fun y => B (f y) (g y)) p‖ ≤
      ‖B‖ * ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f p‖ * ‖iteratedFDeriv ℝ (r - j) g p‖ := by
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  obtain ⟨Sf, hSf, hfs⟩ := hf.contDiffOn (m := r) hr (by simp)
  obtain ⟨Sg, hSg, hgs⟩ := hg.contDiffOn (m := r) hr (by simp)
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (inter_mem hSf hSg)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (hUsub.trans inter_subset_left))
    (hgs.mono (hUsub.trans inter_subset_right)) hU.uniqueDiffOn hpU (le_refl (r : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hpU] using h
theorem akd.bilinear {n : ℕ} {f : ι → E → F} {g : ι → E → G}
    {p : ι → E} (hf : akd n f p) (hg : akd n g p)
    (hcf : ∀ i, Qe ℝ ∞ (f i) (p i)) (hcg : ∀ i, Qe ℝ ∞ (g i) (p i))
    (B : F →L[ℝ] G →L[ℝ] H) :
    akd n (fun i x => B (f i x) (g i x)) p := by
  obtain ⟨Cf, hCf, aDS⟩ := hf.bp8
  obtain ⟨Cg, hCg, aUM⟩ := hg.bp8
  intro m hm
  refine ⟨‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * Cf * Cg, fun i => ?_⟩
  apply (w2G B m (hcf i) (hcg i)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  apply Finset.sum_le_sum
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (aDS j (hjm.trans hm) i)
    (Nat.cast_nonneg _)) (aUM (m - j) ((Nat.sub_le _ _).trans hm) i)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hCf)
theorem akd.clm_comp {n : ℕ}
    {f : ι → E → G →L[ℝ] H} {g : ι → E → F →L[ℝ] G} {p : ι → E}
    (hf : akd n f p) (hg : akd n g p)
    (hcf : ∀ i, Qe ℝ ∞ (f i) (p i)) (hcg : ∀ i, Qe ℝ ∞ (g i) (p i)) :
    akd n (fun i x => (f i x).comp (g i x)) p :=
  hf.bilinear hg hcf hcg (ContinuousLinearMap.compL ℝ F G H)
theorem akd.comp {n : ℕ} {f : ι → E → F} {g : ι → F → G}
    {p : ι → E} (hf : akd n f p)
    (hg : akd n g (fun i => f i (p i)))
    (hcf : ∀ i, Qe ℝ ∞ (f i) (p i))
    (hcg : ∀ i, Qe ℝ ∞ (g i) (f i (p i))) :
    akd n (fun i => g i ∘ f i) p := by
  obtain ⟨Cf, _, aDS⟩ := hf.bp8
  obtain ⟨Cg, _, aUM⟩ := hg.bp8
  intro m hm
  refine ⟨Nat.factorial m * Cg * (max Cf 1) ^ m, fun i => ?_⟩
  have hr : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (m : ℕ∞))
  apply aF4.cyN
    ((hcg i).of_le hr) ((hcf i).of_le hr)
    (fun j hj => aUM j (hj.trans hm) i)
  intro j hj hjm
  exact (aDS j (hjm.trans hm) i).trans ((le_max_left _ _).trans
    (le_self_pow₀ (le_max_right _ _) (Nat.ne_of_gt hj)))
theorem akd.pxz {n : ℕ} {f : ι → E → F} {p : ι → E}
    {g : F → G} {K : Set F} (hf : akd n f p)
    (hcf : ∀ i, Qe ℝ ∞ (f i) (p i)) (hK : IsCompact K)
    (hcg : ∀ y ∈ K, Qe ℝ ∞ g y) (hmap : ∀ i, f i (p i) ∈ K) :
    akd n (fun i => g ∘ f i) p := by
  have hg : akd n (fun _ : ι => g) (fun i => f i (p i)) := by
    intro m _
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (fun y hy =>
      ((hcg y hy).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top (a := (m : ℕ∞)))).continuousWithinAt)
    exact ⟨C, fun i => hC (f i (p i)) (hmap i)⟩
  exact hf.comp hg hcf (fun i => hcg _ (hmap i))
theorem akd.fderiv {n : ℕ} {f : ι → E → F} {p : ι → E}
    (h : akd (n + 1) f p) :
    akd n (fun i => fderiv ℝ (f i)) p := by
  intro m hm
  obtain ⟨C, hC⟩ := h (m + 1) (by omega)
  exact ⟨C, fun i => by rw [norm_iteratedFDeriv_fderiv]; exact hC i⟩
theorem akd.c71 {n : ℕ} {f : ι → E → F} {p : ι → E}
    (hzero : ∃ C : ℝ, ∀ i, ‖f i (p i)‖ ≤ C)
    (h : akd n (fun i => _root_.fderiv ℝ (f i)) p) :
    akd (n + 1) f p := by
  intro m hm
  cases m with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hzero
  | succ m =>
    obtain ⟨C, hC⟩ := h m (by omega)
    exact ⟨C, fun i => by rw [← norm_iteratedFDeriv_fderiv]; exact hC i⟩
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter Set
open scoped Topology
theorem pxE
    {f f' : ℝ → ℝ} {a b A : ℝ} (hA : 0 < A)
    (hpos : ∀ t ∈ Ico a b, 0 < f t)
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ico a b) t)
    (hbound : ∀ t ∈ Ico a b, f' t ≤ A * (f t) ^ 2)
    (aBT : Tendsto f (𝓝[<] b) atTop) :
    ∀ t ∈ Ico a b, (A * (b - t))⁻¹ ≤ f t := by
  have hq (t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt (fun s => (f s)⁻¹ + A * s)
        (-f' t / (f t) ^ 2 + A) (Ico a b) t := by
    convert! ((hderiv t ht).inv (hpos t ht).ne').add
      ((hasDerivWithinAt_id t (Ico a b)).const_mul A) using 1
    simp only [mul_one]
  have hmono : MonotoneOn (fun s => (f s)⁻¹ + A * s) (Ico a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico a b)
      (fun t ht => (hq t ht).continuousWithinAt)
      (fun t ht => (hq t (interior_subset ht)).mono interior_subset)
    intro t ht
    have ht' := interior_subset ht
    have hsq : 0 < (f t) ^ 2 := sq_pos_of_pos (hpos t ht')
    have hdiv : f' t / (f t) ^ 2 ≤ A := (div_le_iff₀ hsq).2 (hbound t ht')
    rw [neg_div]
    linarith
  have abE : Tendsto (fun s => (f s)⁻¹ + A * s) (𝓝[<] b) (𝓝 (A * b)) := by
    simpa only [Pi.inv_apply, id_eq, zero_add] using
      aBT.inv_tendsto_atTop.add
        (tendsto_const_nhds.mul (tendsto_id'.2 nhdsWithin_le_nhds))
  intro t ht
  have hle : (f t)⁻¹ + A * t ≤ A * b := by
    apply ge_of_tendsto abE
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds ht.2).filter_mono nhdsWithin_le_nhds] with s hs hst
    exact hmono ht ⟨ht.1.trans hst.le, hs⟩ hst.le
  have bOQ : (f t)⁻¹ ≤ A * (b - t) := by linarith
  exact (inv_le_comm₀ (mul_pos hA (sub_pos.mpr ht.2)) (hpos t ht)).2 bOQ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.lN.fmd
noncomputable def byQ (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  abq.cYH 0 (deriv f) r
theorem itw {f : ℝ → ℝ} (hf : Qj ℝ ∞ f) :
    Qj ℝ ∞ (byQ f) := by
  have hd : Qj ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  apply contDiff_iff_contDiffAt.mpr
  intro r
  have hr : r ∈ Metric.ball (0 : ℝ) (‖r‖ + 1) := by simp
  exact (abq.sYQ 0
    (r := ‖r‖ + 1) hd.contDiffOn r hr).contDiffAt (Metric.isOpen_ball.mem_nhds hr)
theorem fWc {f : ℝ → ℝ} (hf : Qj ℝ ∞ f) (r : ℝ) :
    r * byQ f r = f r - f 0 := by
  have hsub := intervalIntegral.integral_deriv_eq_sub
    (a := (0 : ℝ)) (b := r) (fun x _ => hf.differentiable (by simp) x)
    ((contDiff_infty_iff_deriv.mp hf).2.continuous.intervalIntegrable 0 r)
  have jg := intervalIntegral.mul_integral_comp_mul_left
    (f := deriv f) r (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one] at jg
  simpa only [byQ, abq.cYH,
    pow_zero, smul_eq_mul, one_mul, mul_one, mul_comm] using jg.trans hsub
theorem pxF {f : ℝ → ℝ} : byQ f 0 = deriv f 0 := by
  simp [byQ, abq.cYH]
theorem lQ9 {f : ℝ → ℝ} (hf : Differentiable ℝ f) (he : Function.Even f) :
    Function.Odd (deriv f) := by
  intro r
  have hc := (hf (-r)).hasDerivAt.comp r (hasDerivAt_id r).neg
  have hd : Qh f (-deriv f (-r)) r := by
    convert! hc using 1
    · funext a
      exact (he a).symm
    · ring
  have h := hd.unique (hf r).hasDerivAt
  linarith only [h]
theorem pxG {f : ℝ → ℝ} (hf : Differentiable ℝ f) (ho : Function.Odd f) :
    Function.Even (deriv f) := by
  intro r
  have hc := (hf (-r)).hasDerivAt.comp r (hasDerivAt_id r).neg
  have hd : Qh (fun a => -f a) (-deriv f (-r)) r := by
    convert! hc using 1
    · funext a
      exact (ho a).symm
    · ring
  have h := hd.unique (hf r).hasDerivAt.neg
  linarith only [h]
theorem pxH {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (he : Function.Even f) : deriv f 0 = 0 := by
  have h := lQ9 hf he 0
  rw [neg_zero] at h
  linarith only [h]
theorem itx {f : ℝ → ℝ} (hf : Qj ℝ ∞ f)
    (ho : Function.Odd f) : Function.Even (byQ f) := by
  intro r
  have hd := pxG (hf.differentiable (by simp)) ho
  unfold byQ abq.cYH
  apply intervalIntegral.integral_congr
  intro t _
  simp only [pow_zero, smul_eq_mul, one_mul, mul_neg]
  exact hd (t * r)
theorem w2I {f : ℝ → ℝ} (hf : Qj ℝ ∞ f)
    (he : Function.Even f) : Function.Even (byQ (deriv f)) :=
  itx (contDiff_infty_iff_deriv.mp hf).2
    (lQ9 (hf.differentiable (by simp)) he)
theorem pxI {f : ℝ → ℝ} (hf : Qj ℝ ∞ f)
    (he : Function.Even f) (r : ℝ) : r * byQ (deriv f) r = deriv f r := by
  rw [fWc (contDiff_infty_iff_deriv.mp hf).2,
    pxH (hf.differentiable (by simp)) he, sub_zero]
end PoincareMT.lN.fmd
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ContDiff Topology Pointwise
variable {E F : Type*} [Qd E] [Qg ℝ E]
  [Qd F] [Qg ℝ F]
theorem pxC
    {J : Set ℝ} {U : Set E} {f : ℝ × E → F}
    (hJ : UniqueDiffOn ℝ J) (hzero : (0 : ℝ) ∈ J) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ U)) {x : E} (hx : x ∈ U) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y => f (0, y)) x =
      (iteratedFDerivWithin ℝ r f (J ×ˢ U) (0, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hpre : L ⁻¹' (J ×ˢ U) = U := by
    ext y
    simp only [mem_preimage, mem_prod, L, ContinuousLinearMap.inr_apply, hzero, true_and]
  have w2H : UniqueDiffOn ℝ (L ⁻¹' (J ×ˢ U)) := hpre.symm ▸ hU.uniqueDiffOn
  have hcomp := L.iteratedFDerivWithin_comp_right hf (hJ.prod hU.uniqueDiffOn)
    w2H ⟨hzero, hx⟩ (i := r) (by exact_mod_cast le_top (a := (r : ℕ∞)))
  rw [hpre, iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) r hU hx] at hcomp
  exact hcomp
theorem pxD
    {J : Set ℝ} {U : Set E} {f : ℝ × E → F}
    (hJ : UniqueDiffOn ℝ J) {u : ℝ} (hu : u ∈ J) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ U)) {x : E} (hx : x ∈ U) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y => f (u, y)) x =
      (iteratedFDerivWithin ℝ r f (J ×ˢ U) (u, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let K : Set ℝ := (fun t => t - u) '' J
  have hK : UniqueDiffOn ℝ K := hJ.image
    (fun t _ => ((hasFDerivAt_id t).sub_const u).hasFDerivWithinAt)
    (fun _ _ => Function.surjective_id.denseRange)
  have hzero : (0 : ℝ) ∈ K := ⟨u, hu, sub_self u⟩
  have hmap : MapsTo (fun p : ℝ × E => (u, 0) + p) (K ×ˢ U) (J ×ˢ U) := by
    rintro p ⟨⟨t, ht, htp⟩, hp⟩
    refine ⟨?_, ?_⟩
    · change u + p.1 ∈ J
      rw [← htp]
      simpa only [add_sub_cancel] using ht
    · simpa only [Prod.snd_add, zero_add] using hp
  have hshift : (u, (0 : E)) +ᵥ (K ×ˢ U) = J ×ˢ U := by
    change (fun p : ℝ × E => (u, 0) + p) '' (K ×ˢ U) = J ×ˢ U
    apply Subset.antisymm (image_subset_iff.mpr hmap)
    intro p hp
    refine ⟨(p.1 - u, p.2), ⟨⟨p.1, hp.1, rfl⟩, hp.2⟩, ?_⟩
    ext <;> simp [add_sub_cancel]
  have hs := hf.comp (contDiff_const.add contDiff_id).contDiffOn hmap
  have sO := pxC hK hzero hU hs hx r
  dsimp only [Function.comp_def, id_eq] at sO
  rw [iteratedFDerivWithin_comp_add_left, hshift] at sO
  simpa only [Function.comp_def, Prod.mk_add_mk, add_zero, zero_add] using sO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.lN
variable {V : Type*} [Qd V] [InnerProductSpace ℝ V]
theorem e9e (v w a : V) :
    fderiv ℝ (stereoInvFunAux v) w a =
      (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • a + (2 * inner ℝ w a) • v) +
      (-((‖w‖ ^ 2 + 4) ^ 2)⁻¹ * (2 * inner ℝ w a)) •
        ((4 : ℝ) • w + (‖w‖ ^ 2 - 4) • v) := by
  have hd : ‖w‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hn := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt w (hn.add_const 4)
  have hv := ((hasFDerivAt_id w).const_smul (4 : ℝ)).add
    ((hn.sub_const 4).smul_const v)
  have h := hi.smul hv
  change HasFDerivAt (stereoInvFunAux v) _ w at h
  simpa using congrArg (fun L : V →L[ℝ] V => L a) h.fderiv
theorem g7G (v w a b : V)
    (hv : ‖v‖ = 1) (hw : inner ℝ v w = 0)
    (ha : inner ℝ v a = 0) (hb : inner ℝ v b = 0) :
    inner ℝ (fderiv ℝ (stereoInvFunAux v) w a)
      (fderiv ℝ (stereoInvFunAux v) w b) =
      16 / (‖w‖ ^ 2 + 4) ^ 2 * inner ℝ a b := by
  have hd : ‖w‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hvw : inner ℝ w v = 0 := by rwa [real_inner_comm]
  have hav : inner ℝ a v = 0 := by rwa [real_inner_comm]
  rw [e9e, e9e]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hw, hb, hvw, hav, real_inner_self_eq_norm_sq, hv]
  rw [real_inner_comm a w]
  field_simp
  ring
theorem pxJ (K : ℝ) (w : V) :
    HasFDerivAt (fun x : V => K / (‖x‖ ^ 2 + 4) ^ 2)
      ((-4 * K / (‖w‖ ^ 2 + 4) ^ 3) • innerSL ℝ w) w := by
  have hd : (‖w‖ ^ 2 + 4) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hn := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h := ((hasDerivAt_inv hd).comp_hasFDerivAt w
    ((hn.add_const 4).pow 2)).const_mul K
  convert! h using 1
  ext a
  simp
  field_simp
  ring
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.agj
theorem w2D (P : kD.{0})
    {g₀ : k5} (E : agj g₀)
    (G : ao0 g₀) {t : ℝ}
    (ht : t ∈ Set.Ico 0 E.flow.base.lifetime ∩ Set.Ico 0 G.lifetime) :
    E.flow.metric t = G.flow.metric t :=
  nD.pwF P E.bf0 E.flow.base G
    g₀.s9 ht
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
structure aov : Prop where
  curvature : kD.{0}
  w2A :
    ∀ (M : Type) [Qc M]
      [Qf (Qb ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M],
      cIT 2 M
  dEa :
    ∀ {T' T : ℝ} (H : axa 3 T' T),
      Nonempty (b17 H)
  a4h : ∀ (M : Type) [Qc M]
    [Qf (Qb ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (I : mO) (F : bY 3 M I.domain) (Q : ℝ) (hQ : 0 < Q) (a : ℝ),
    Nonempty (bIN F Q hQ a)
  bkE : ∀ (M N : Type) [Qc M]
    [Qf (Qb ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    [Qc N] [Qf (Qb ℝ (Fin 3)) N]
    [Qi (𝓡 3) ∞ N]
    [T3Space M] [MeasurableSpace M] [BorelSpace M]
    [T3Space N] [MeasurableSpace N] [BorelSpace N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : Diffeomorph (𝓡 3) (𝓡 3) M N ∞) (Q : ℝ), 0 < Q →
    ame g h f Q → aI5 g h f Q
  jQP : c1V.{0}
  iqg : ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
    eTw.{0} l8
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.lN.ebR
theorem w5j
    {w : ℝ → ℝ → ℝ} {T K V M : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hcont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Ici 0))
    (hs : ∀ t ∈ Icc 0 T, Qj ℝ ∞ (w t))
    (hbound : ∀ t ∈ Icc 0 T, ∀ r ≥ 0, w t r ≤ M)
    (oC : ∀ r ≥ 0, w 0 r ≤ 0)
    (htip : ∀ t ∈ Icc 0 T, w t 0 ≤ 0)
    (cf9 : ∀ t ∈ Ioc 0 T, ∀ r > 0, 0 < w t r →
      ∃ d : ℝ, HasDerivWithinAt (fun s => w s r) d (Icc 0 T) t ∧
        d ≤ deriv (deriv (w t)) r + V * |deriv (w t) r| + K * w t r) :
    ∀ t ∈ Icc 0 T, ∀ r ≥ 0, w t r ≤ 0 := by
  let L := K + V + 2
  have hL : 0 ≤ L := by dsimp only [L]; linarith
  have hε (epsilon : ℝ) (hepsilon : 0 < epsilon)
      (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : 0 ≤ x) :
      w t x ≤ epsilon * Real.exp (L * t) * (1 + x ^ 2) := by
    let B := x + |M| / epsilon + 2
    have hdiv : 0 ≤ |M| / epsilon := div_nonneg (abs_nonneg _) hepsilon.le
    have hB : 1 ≤ B := by dsimp only [B]; linarith only [hx, hdiv]
    have hxB : x ≤ B := by dsimp only [B]; linarith only [hdiv]
    have acH : M ≤ epsilon * (1 + B ^ 2) := by
      have hBm : |M| / epsilon ≤ B := by dsimp only [B]; linarith
      have hprod := (div_le_iff₀ hepsilon).mp hBm
      have hsq : B ≤ 1 + B ^ 2 := by nlinarith only [sq_nonneg (B - 1)]
      have hmul := mul_le_mul_of_nonneg_left hsq hepsilon.le
      nlinarith only [hprod, hmul, le_abs_self M]
    let q : ℝ → ℝ → ℝ := fun s r => epsilon * Real.exp (L * s) * (1 + r ^ 2)
    let f : ℝ → ℝ → ℝ := fun s r => q s r - w s r
    have hqpos (s r : ℝ) : 0 < q s r := by dsimp only [q]; positivity
    have bZu (s r : ℝ) : Qh (fun a => q a r) (L * q s r) s := by
      convert! (((hasDerivAt_id s).const_mul L).exp.const_mul epsilon).mul_const
        (1 + r ^ 2) using 1
      simp only [q, id_eq, mul_one]
      ring
    have hqr (s r : ℝ) : Qh (q s) (2 * epsilon * Real.exp (L * s) * r) r := by
      convert! (((hasDerivAt_id r).pow 2).const_add 1).const_mul
        (epsilon * Real.exp (L * s)) using 1
      simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have w5k (s r : ℝ) : Qh (deriv (q s))
        (2 * epsilon * Real.exp (L * s)) r := by
      have heq : deriv (q s) = fun z => 2 * epsilon * Real.exp (L * s) * z :=
        funext (fun z => (hqr s z).deriv)
      rw [heq]
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id r).const_mul (2 * epsilon * Real.exp (L * s))
    have hfcont : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 B) := by
      have hqc : Continuous (Function.uncurry q) := by dsimp only [q]; fun_prop
      exact hqc.continuousOn.sub (hcont.mono (prod_mono Subset.rfl Icc_subset_Ici_self))
    have lRS (r : ℝ) (hr : r ∈ Icc 0 B) : 0 ≤ f 0 r :=
      sub_nonneg.mpr ((oC r hr.1).trans (hqpos 0 r).le)
    have gvp (s : ℝ) (hs' : s ∈ Icc 0 T)
        (r : ℝ) (hr : r ∈ Icc 0 B \ interior (Icc 0 B)) : 0 ≤ f s r := by
      rw [interior_Icc] at hr
      have j6 : r = 0 ∨ r = B := by
        by_cases hzero : r = 0
        · exact Or.inl hzero
        · exact Or.inr (le_antisymm hr.1.2
            (le_of_not_gt (fun hlt => hr.2 ⟨lt_of_le_of_ne hr.1.1 (Ne.symm hzero), hlt⟩)))
      rcases j6 with rfl | rfl
      · exact sub_nonneg.mpr ((htip s hs').trans (hqpos s 0).le)
      · have he : 1 ≤ Real.exp (L * s) :=
          Real.one_le_exp_iff.mpr (mul_nonneg hL hs'.1)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he hepsilon.le) (show 0 ≤ 1 + B ^ 2 by positivity)
        dsimp only [f, q]
        have hw := hbound s hs' B (by linarith only [hB])
        nlinarith only [hw, acH, hmul]
    have hsupport (s : ℝ) (hs' : s ∈ Ioc 0 T) (r : ℝ)
        (hr : r ∈ interior (Icc 0 B)) (hmin : ∀ z ∈ Icc 0 B, f s r ≤ f s z)
        (hneg : f s r < 0) (delta : ℝ) (hdelta : 0 < delta) :
        ∃ ψ : ℝ → ℝ, ∃ d : ℝ, ψ s = f s r ∧
          (∀ᶠ a in 𝓝[Icc 0 s] s, f a r ≤ ψ a) ∧
          HasDerivWithinAt ψ d (Icc 0 s) s ∧ -(-K) * f s r - delta ≤ d := by
      have cHQ : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2⟩
      have hrp : 0 < r := by rw [interior_Icc] at hr; exact hr.1
      have hlocal : IsLocalMin (f s) r := by
        filter_upwards [isOpen_interior.mem_nhds hr] with z hz
        exact hmin z (interior_subset hz)
      have ar3 : 0 < w s r := by
        have hqp := hqpos s r
        dsimp only [f] at hneg
        linarith
      have hws := hs s cHQ
      have eUq (z : ℝ) : deriv (fun y => q s y - w s y) z =
          2 * epsilon * Real.exp (L * s) * z - deriv (w s) z :=
        ((hqr s z).sub ((hws.differentiable (by simp) z).hasDerivAt)).deriv
      have fO : deriv (w s) r = 2 * epsilon * Real.exp (L * s) * r := by
        have hz := hlocal.deriv_eq_zero
        change deriv (fun z => q s z - w s z) r = 0 at hz
        rw [eUq r] at hz
        linarith only [hz]
      have hfderiv : deriv (f s) = fun z => deriv (q s) z - deriv (w s) z := by
        funext z
        change deriv (fun y => q s y - w s y) z = _
        rw [eUq z, (hqr s z).deriv]
      have ipC := ((contDiff_infty_iff_deriv.mp hws).2.differentiable (by simp) r).hasDerivAt
      have w5l : deriv (fun z => deriv (q s) z - deriv (w s) z) r =
          2 * epsilon * Real.exp (L * s) - deriv (deriv (w s)) r :=
        ((w5k s r).sub ipC).deriv
      have kJ : deriv (deriv (w s)) r ≤ 2 * epsilon * Real.exp (L * s) := by
        have hz := PoincareMT.Proofs.M09.gGi (f s) r
          ((hqr s r).continuousAt.sub hws.continuous.continuousAt) hlocal
        rw [hfderiv, w5l] at hz
        linarith only [hz]
      obtain ⟨d, hd, hdb⟩ := cf9 s hs' r hrp ar3
      have habs : |deriv (w s) r| = 2 * epsilon * Real.exp (L * s) * r := by
        rw [fO, abs_of_pos (by positivity)]
      rw [habs] at hdb
      have am5 : 0 ≤ epsilon * Real.exp (L * s) *
          (2 * r ^ 2 + V * (r - 1) ^ 2) := by positivity
      refine ⟨fun a => f a r, L * q s r - d, rfl,
        Eventually.of_forall (fun _ => le_rfl),
        ((bZu s r).hasDerivWithinAt.sub hd).mono (Icc_subset_Icc le_rfl hs'.2), ?_⟩
      dsimp only [f, q, L]
      dsimp only [L] at hdb kJ am5
      nlinarith only [hdb, kJ, am5, hdelta]
    have mK := M04.fMI
      (C := Icc 0 B) isCompact_Icc hT f lRS gvp hfcont hsupport t ht x ⟨hx, hxB⟩
    exact sub_nonneg.mp mK
  intro t ht x hx
  by_contra hbad
  have hw : 0 < w t x := lt_of_not_ge hbad
  let epsilon := w t x / (2 * (Real.exp (L * t) * (1 + x ^ 2)))
  have hepsilon : 0 < epsilon := by dsimp only [epsilon]; positivity
  have hb := hε epsilon hepsilon t ht x hx
  have heq : epsilon * Real.exp (L * t) * (1 + x ^ 2) = w t x / 2 := by
    dsimp only [epsilon]
    field_simp [Real.exp_ne_zero, show 1 + x ^ 2 ≠ 0 by positivity]
  rw [heq] at hb
  linarith
end PoincareMT.lN.ebR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ContDiff
namespace PoincareMT.lN.ebR
theorem w48
    {f : ℝ → ℝ} (hf : Qj ℝ ∞ f) {x h B M : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M)
    (hvalue : |f (x + h)| + |f x| ≤ B)
    (kJ : ∀ y ∈ Icc x (x + h), |deriv (deriv f) y| ≤ M) :
    |deriv f x| ≤ B / h + M * h := by
  obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_slope f (a := x) (b := x + h)
    (by linarith only [hh])
    hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
  have hds := (contDiff_infty_iff_deriv.mp hf).2
  have apo := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := deriv f) (f' := deriv (deriv f)) (a := x) (b := x + h)
    (fun y _ => ((hds.differentiable (by simp) y).hasDerivAt).hasDerivWithinAt)
    (fun y hy => by simpa only [Real.norm_eq_abs] using kJ y ⟨hy.1, hy.2.le⟩)
    z ⟨hz.1.le, hz.2.le⟩
  rw [Real.norm_eq_abs] at apo
  have uj : M * (z - x) ≤ M * h :=
    mul_le_mul_of_nonneg_left (by linarith only [hz.2]) hM
  have aJx : |deriv f z| ≤ B / h := by
    rw [hdz, show x + h - x = h by ring, abs_div, abs_of_pos hh]
    have adp : |f (x + h) - f x| ≤ |f (x + h)| + |f x| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f (x + h)) (-f x)
    exact div_le_div_of_nonneg_right (adp.trans hvalue) hh.le
  have adp := abs_add_le (deriv f x - deriv f z) (deriv f z)
  rw [sub_add_cancel, abs_sub_comm] at adp
  linarith only [adp, apo, uj, aJx]
theorem w49
    {f : ℝ → ℝ} (hf : Qj ℝ ∞ f) (n : ℕ) {C M : ℝ}
    (hM : 0 ≤ M)
    (hvalue : ∀ r ≥ 0, (1 + r ^ 2) ^ (n + n) * |f r| ≤ C)
    (kJ : ∀ r ≥ 0, |deriv (deriv f) r| ≤ M) :
    ∀ r ≥ 0, (1 + r ^ 2) ^ n * |deriv f r| ≤ 2 * C + M := by
  intro r hr
  let a := (1 + r ^ 2) ^ n
  let h := 1 / a
  have ha : 0 < a := by dsimp only [a]; positivity
  have hh : 0 < h := one_div_pos.mpr ha
  have hrh : 0 ≤ r + h := add_nonneg hr hh.le
  have am5 : a ≤ (1 + (r + h) ^ 2) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hr, hh, sq_nonneg h]
  have w5a := pow_le_pow_left₀ ha.le am5 2
  have hleft : a ^ 2 * |f r| ≤ C := by
    simpa only [a, pow_two, pow_add] using hvalue r hr
  have hright : a ^ 2 * |f (r + h)| ≤ C := by
    apply (mul_le_mul_of_nonneg_right w5a (abs_nonneg _)).trans
    simpa only [pow_two, pow_add] using hvalue (r + h) hrh
  have bxs : |f r| ≤ C / a ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by
    simpa only [mul_comm] using hleft)
  have bN6 : |f (r + h)| ≤ C / a ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by
    simpa only [mul_comm] using hright)
  have ae5 : |f (r + h)| + |f r| ≤ 2 * C / a ^ 2 := by
    rw [mul_div_assoc]
    linarith only [bxs, bN6]
  have hd := w48 hf hh hM ae5
    (fun y hy => kJ y (hr.trans hy.1))
  have heq : (2 * C / a ^ 2) / h + M * h = (2 * C + M) / a := by
    dsimp only [h]
    field_simp [ha.ne']
  rw [heq] at hd
  have akj := (le_div_iff₀ ha).mp hd
  simpa only [a, mul_comm] using akj
end PoincareMT.lN.ebR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ao0
theorem lRB {g₀ : k5}
    (F : ao0 g₀) (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 F.lifetime)
    (hR : Tendsto (fun k => (F.flow.connection (t k)).aF (x k)) atTop atTop) :
    Tendsto t atTop (𝓝 F.lifetime) := by
  apply tendsto_order.2
  constructor
  · intro T hT
    by_cases hT0 : 0 ≤ T
    · obtain ⟨K, _, hK⟩ := F.bf1 T hT0 hT
      filter_upwards [hR.eventually_gt_atTop (9 * K)] with k hk
      by_contra hkt
      have hnorm := (le_abs_self _).trans (hK (t k) ⟨(ht k).1, le_of_not_gt hkt⟩ (x k))
      have hscalar := M10.cS3 (F.flow.metric (t k))
        (F.flow.connection (t k)) (x k)
      have hle := le_abs_self ((F.flow.connection (t k)).aF (x k))
      norm_num at hscalar
      linarith
    · exact Eventually.of_forall (fun k => lt_of_lt_of_le (lt_of_not_ge hT0) (ht k).1)
  · intro T hT
    exact Eventually.of_forall (fun k => (ht k).2.trans hT)
theorem w4t {g₀ : k5}
    (F : ao0 g₀) (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 F.lifetime)
    (hR : Tendsto (fun k => (F.flow.connection (t k)).aF (x k)) atTop atTop) :
    Tendsto (fun k => (F.flow.connection (t k)).aF (x k) * t k)
      atTop atTop :=
  hR.atTop_mul_pos F.ayl (F.lRB t x ht hR)
end PoincareMT.ao0
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
namespace PoincareMT.ao0
theorem w3U
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {T : ℝ} (hT : 0 ≤ T) (aFN : T < G.lifetime) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : cZ,
      ∀ v : Qa (𝓡 3) x,
        Real.exp (-6 * K * t) * g₀.metric.inner x v v ≤
            (G.flow.metric t).inner x v v ∧
          (G.flow.metric t).inner x v v ≤
            Real.exp (6 * K * t) * g₀.metric.inner x v v := by
  obtain ⟨K, hK, hbound⟩ := G.bf1 T hT aFN
  refine ⟨K, hK, ?_⟩
  intro t ht x v
  have acM := P.aj0 3 cZ
    (Set.Ico 0 G.lifetime) G.flow 0 t K
    ⟨le_rfl, G.ayl⟩ ⟨ht.1, ht.2.trans_lt aFN⟩ ht.1 hK
    (fun s hs y => (le_abs_self _).trans (hbound s ⟨hs.1, hs.2.trans ht.2⟩ y)) x v
  simpa only [G.aPW, Nat.cast_ofNat, sub_zero, neg_mul,
    show (2 : ℝ) * 3 = 6 by norm_num] using acM
end PoincareMT.ao0
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M] [T3Space M]
@[instance_reducible]
noncomputable def toEMetricSpace (g : RiemannianMetric n M) : EMetricSpace M :=
  letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  EMetricSpace.ofRiemannianMetric (𝓡 n) M
theorem toEMetricSpace_topology (g : RiemannianMetric n M) :
    g.toEMetricSpace.toUniformSpace.toTopologicalSpace = ‹Qc M› := rfl
theorem toEMetricSpace_edist (g : RiemannianMetric n M) (x y : M) :
    g.toEMetricSpace.edist x y = g.edist x y := rfl
theorem lRv (g : RiemannianMetric n M) :
    mC g ↔ @CompleteSpace M g.toEMetricSpace.toUniformSpace := Iff.rfl
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.lN.Uniqueness
open M04
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem px3 {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (v : Fin k → Qa (𝓡 n) x) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => T y (fun i => FiberBundle.extend (Qb ℝ (Fin n)) (v i) y)) x := by
  let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x
  exact (hT.2 e.baseSet e.open_baseSet _ (fun i => avC (v i))).contMDiffAt
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x))
theorem kPP (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (v : Fin (k + 1) → Qa (𝓡 n) x) :
    D.j7 (fun y w => f y * T y w) x v =
      mvfderiv (𝓡 n) f x (v 0) * T x (fun i => v i.succ) +
        f x * D.j7 T x v := by
  have ht := (px3 hT x (fun i => v i.succ)).mdifferentiableAt (by simp)
  unfold aO.j7
  rw [mvfderiv_fun_mul (hf.mdifferentiableAt (by simp)) ht]
  simp only [add_apply, smul_apply, smul_eq_mul, FiberBundle.extend_apply_self,
    ← Finset.mul_sum]
  ring
theorem w3I (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (aum : D.j7 T = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    D.j7 (fun y w => f y * T y w) =
      fun x v => mvfderiv (𝓡 n) f x (v 0) * T x (fun i => v i.succ) := by
  funext x v
  rw [kPP D hT (hf x), aum]
  simp only [Pi.zero_apply, mul_zero, add_zero]
theorem w3J
    (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (aum : D.j7 T = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (a b : Qa (𝓡 n) x) (v : Fin k → Qa (𝓡 n) x) :
    D.aaC (fun y w => f y * T y w) 2 x
        (Fin.cons a (Fin.cons b v)) = D.k8 f x a b * T x v := by
  let E := Qb ℝ (Fin n)
  let B := FiberBundle.extend E b
  let V (i : Fin k) := FiberBundle.extend E (v i)
  let q : M → ℝ := fun y => mvfderiv (𝓡 n) f y (B y)
  let t : M → ℝ := fun y => T y (fun i => V i y)
  have hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) q x :=
    (cON (hf x)
      (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) E b)).mdifferentiableAt (by simp)
  have ht : Qk (𝓡 n) 𝓘(ℝ, ℝ) t x :=
    (px3 hT x v).mdifferentiableAt (by simp)
  have hdt : mvfderiv (𝓡 n) t x a =
      ∑ i, T x (Function.update v i (D.connection (V i) x a)) := by
    have hz := congrFun (congrFun aum x) (Fin.cons a v)
    simp only [aO.j7, Fin.cons_zero, Fin.cons_succ,
      Pi.zero_apply] at hz
    exact sub_eq_zero.mp hz
  have hd : mvfderiv (𝓡 n) (fun y => q y * t y) x a =
      mvfderiv (𝓡 n) q x a * T x v +
        mvfderiv (𝓡 n) f x b *
          ∑ i, T x (Function.update v i (D.connection (V i) x a)) := by
    rw [mvfderiv_fun_mul hq ht]
    simp only [add_apply, smul_apply, smul_eq_mul, q, B, t, V,
      FiberBundle.extend_apply_self]
    rw [hdt]
    ring
  change D.j7
    (D.j7 (fun y w => f y * T y w)) x
      (Fin.cons a (Fin.cons b v)) = _
  rw [w3I D hT aum hf]
  simp only [aO.j7, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Fin.update_cons_zero, ← Fin.cons_update]
  change mvfderiv (𝓡 n) (fun y => q y * t y) x a -
    (mvfderiv (𝓡 n) f x (D.connection B x a) * T x v +
      ∑ i, mvfderiv (𝓡 n) f x b * T x (Function.update v i (D.connection (V i) x a))) = _
  rw [hd, ← Finset.mul_sum]
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self]
  change _ = (mvfderiv (𝓡 n) q x a - mvfderiv (𝓡 n) f x (D.connection B x a)) * T x v
  ring
theorem w3K (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (aum : D.j7 T = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (v : Fin k → Qa (𝓡 n) x) :
    D.agS (fun y w => f y * T y w) x v = D.laplacian f x * T x v := by
  simp only [aO.agS,
    w3J D hT aum hf,
    ← Finset.sum_mul, aO.laplacian]
theorem w3L (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (u v : Qa (𝓡 n) x) :
    D.agS (fun y w => f y * b5P g y w) x ![u, v, u, v] =
      D.laplacian f x * aj1 g x u v := by
  rw [w3K D (eso g)
    (ffX D) hf]
  simp only [b5P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    aj1, g.symm x v u, pow_two]
theorem w3M {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    vX (fun x v => f x * T x v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 x
    exact ⟨f x • A, fun v => by simp only [smul_apply, smul_eq_mul, hA]⟩
  · intro U hU X hX
    exact hf.contMDiffOn.mul (hT.2 U hU X hX)
theorem hOk (D : aO g) {k : ℕ}
    {S T : r6 n M k}
    (hS : vX S) (hT : vX T)
    (x : M) (v : Fin k → Qa (𝓡 n) x) :
    D.agS (fun y w => S y w + T y w) x v =
      D.agS S x v + D.agS T x v := by
  simp only [aO.agS, aO.aaC]
  rw [D.crw hS hT,
    D.crw (aBA D hS)
      (aBA D hT)]
  exact Finset.sum_add_distrib
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace PoincareMT.lN.Uniqueness
variable {E : Type*} [Qd E] [Qg ℝ E]
noncomputable def dqh (c : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : ℝ :=
  c + L (y - x) + (1 / 2 : ℝ) * B (y - x) (y - x)
theorem w4Z (c : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    Qj ℝ ∞ (dqh c L B x) := by
  unfold dqh
  exact (contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul ((B.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
      (contDiff_id.sub contDiff_const)))
@[simp] theorem pyC (c : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) : dqh c L B x x = c := by
  simp [dqh]
theorem pyD (c : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ a b, B a b = B b a) (x y : E) :
    HasFDerivAt (dqh c L B x) (L + B (y - x)) y := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have hlin := L.hasFDerivAt.comp y hsub
  have afR := ((hasFDerivAt_const B y).clm_apply hsub).clm_apply hsub
  convert! (hlin.const_add c).add (afR.const_mul (1 / 2 : ℝ)) using 1
  ext v
  simp only [ContinuousLinearMap.comp_id, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply, zero_apply, add_zero, id_eq]
  rw [hB v (y - x)]
  ring
theorem pyE (c : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ a b, B a b = B b a) (x : E) :
    fderiv ℝ (dqh c L B x) = fun y => L + B (y - x) :=
  funext (fun y => (pyD c L B hB x y).fderiv)
theorem w40 (c : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ a b, B a b = B b a) (x y : E) :
    fderiv ℝ (fderiv ℝ (dqh c L B x)) y = B := by
  rw [pyE c L B hB]
  have hd := (B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add L
  simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using hd.fderiv
theorem w41 {f : E → ℝ} {x : E}
    (hf : Qe ℝ 2 f x) :
    (fun y => f y - dqh (f x) (fderiv ℝ f x)
      (fderiv ℝ (fderiv ℝ f) x) x y) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  let L := fderiv ℝ f x
  let B := fderiv ℝ (fderiv ℝ f) x
  let q := dqh (f x) L B x
  have hB : ∀ a b, B a b = B b a := hf.isSymmSndFDerivAt (by simp)
  have hd : HasFDerivAt (fderiv ℝ f) B x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually (by norm_num))
  have awd : (fun y => fderiv ℝ f y - (L + B (y - x))) =o[𝓝 x]
      (fun y => ‖y - x‖ ^ 1) := by
    simpa only [L, sub_add_eq_sub_sub, pow_one] using hd.isLittleO.norm_right
  have h := (convex_ball x r).isLittleO_pow_succ (n := 1)
    (Metric.mem_ball_self hr) (f := fun y => f y - q y)
    (f' := fun y => fderiv ℝ f y - (L + B (y - x)))
    (fun y hy => ((hball (Metric.mem_ball.mp hy)).differentiableAt (by norm_num)).hasFDerivAt.sub
      (pyD (f x) L B hB x y) |>.hasFDerivWithinAt)
    (awd.mono nhdsWithin_le_nhds)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr)] at h
  simpa only [q, pyC, sub_self, sub_zero] using h
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
open M04
section Algebra
variable {E : Type*} [Qd E] [InnerProductSpace ℝ E]
private theorem icb
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (p q : E) (r d s : ℝ) :
    A ![r • p, d • p + s • q, r • p, d • p + s • q] =
      r ^ 2 * s ^ 2 * A ![p, q, p, q] := by
  have hs0 (a b c f : E) (z : ℝ) :
      A ![z • a, b, c, f] = z * A ![a, b, c, f] := by
    simpa only [Matrix.vecCons, smul_eq_mul] using A.cons_smul ![b, c, f] z a
  have hs1 (a b c f : E) (z : ℝ) :
      A ![a, z • b, c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (A.curryLeft a).cons_smul ![c, f] z b
  have hs2 (a b c f : E) (z : ℝ) :
      A ![a, b, z • c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      ((A.curryLeft a).curryLeft b).cons_smul ![f] z c
  have hs3 (a b c f : E) (z : ℝ) :
      A ![a, b, c, z • f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_smul ![] z f
  have ha1 (a b c f z : E) :
      A ![a, b + c, f, z] = A ![a, b, f, z] + A ![a, c, f, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (A.curryLeft a).cons_add ![f, z] b c
  have ha3 (a b c f z : E) :
      A ![a, b, c, f + z] = A ![a, b, c, f] + A ![a, b, c, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_add ![] f z
  have hf (a b c : E) : A ![a, a, b, c] = 0 := by linarith only [fO a a b c]
  have hl (a b c : E) : A ![a, b, c, c] = 0 := by linarith only [hlast a b c c]
  simp only [hs0, hs2, ha1, ha3, hs1, hs3, hf, hl]
  ring
private theorem ljI
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (hunit : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → inner ℝ p q = 0 →
      0 ≤ A ![p, q, p, q]) (u v : E) : 0 ≤ A ![u, v, u, v] := by
  by_cases hu : u = 0
  · subst u
    rw [A.map_coord_zero (0 : Fin 4) rfl]
  let r := ‖u‖
  let p := r⁻¹ • u
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hup : u = r • p := by
    simp [p, r, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let d := inner ℝ p v
  let w := v - d • p
  have hvw : v = d • p + w := by dsimp only [w]; abel
  have hpw : inner ℝ p w = 0 := by simp [w, d, inner_sub_right, inner_smul_right, hp]
  by_cases hw : w = 0
  · have hv0 : v = d • p + (0 : ℝ) • (0 : E) := by simpa [hw] using hvw
    rw [congrArg₂ (fun a b => A ![a, b, a, b]) hup hv0,
      icb A fO hlast p 0 r d 0]
    simp
  let s := ‖w‖
  let q := s⁻¹ • w
  have hq : ‖q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hpq : inner ℝ p q = 0 := by simp [q, inner_smul_right, hpw]
  have hwq : w = s • q := by
    simp [q, s, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hvq : v = d • p + s • q := by rw [← hwq]; exact hvw
  rw [congrArg₂ (fun a b => A ![a, b, a, b]) hup hvq,
    icb A fO hlast p q r d s]
  exact mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg s)) (hunit p q hp hq hpq)
end Algebra
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem w3T {p : V × V} (hp : p ∈ a7S n) :
    LinearIndependent ℝ ![p.1, p.2] := by
  apply Orthonormal.linearIndependent
  constructor
  · intro i
    fin_cases i
    · exact hp.1
    · exact hp.2.1
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hp.2.2
    · change inner ℝ p.2 p.1 = 0
      rw [real_inner_comm]
      exact hp.2.2
    · exact (hij rfl).elim
theorem jQZ (g : RiemannianMetric n V) (x : V)
    {p : V × V} (hp : p ∈ a7S n) : 0 < aj1 g x p.1 p.2 :=
  cAr g x p.1 p.2 (w3T hp)
theorem pxY {g : RiemannianMetric n V} (D : aO g)
    (x : V) (m : ℝ)
    (hmin : ∀ p ∈ a7S n, m ≤ D.oH x p.1 p.2)
    (u v : V) : m * aj1 g x u v ≤ D.jW x u v u v := by
  obtain ⟨R, hR⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
  obtain ⟨G, hG⟩ := (eso g).1 x
  let e := trivializationAt V (Qa (𝓡 n)) x
  let f := e.symmL ℝ x
  have hf (v : V) : f v = v := by
    simp only [f, e, TangentBundle.symmL_model_space]
    rfl
  let A : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ :=
    (R - m • G).compLinearMap (fun _ => f.toLinearMap)
  have hA (a b c d : V) : A ![a, b, c, d] = D.jW x a b c d -
      m * (g.inner x a c * g.inner x b d - g.inner x a d * g.inner x b c) := by
    simp only [A, MultilinearMap.compLinearMap_apply, ContinuousLinearMap.coe_coe,
      sub_apply, smul_apply, smul_eq_mul, ← hR, ← hG,
      aO.wX, b5P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hf]
  have fO (a b c d : V) : A ![a, b, c, d] = -A ![b, a, c, d] := by
    rw [hA, hA, awa D]
    ring
  have hlast (a b c d : V) : A ![a, b, c, d] = -A ![a, b, d, c] := by
    rw [hA, hA, ayW D]
    ring
  have hdiag (a b : V) : A ![a, b, a, b] =
      D.jW x a b a b - m * aj1 g x a b := by
    rw [hA, g.symm x b a]
    simp only [aj1, pow_two]
  have hunit (p q : V) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : inner ℝ p q = 0) :
      0 ≤ A ![p, q, p, q] := by
    rw [hdiag]
    have hpq' : (p, q) ∈ a7S n := ⟨hp, hq, hpq⟩
    have hpos := jQZ g x hpq'
    exact sub_nonneg.mpr ((le_div_iff₀ hpos).mp (hmin (p, q) hpq'))
  have h := ljI A fO hlast hunit u v
  rw [hdiag] at h
  exact sub_nonneg.mp h
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
namespace PoincareMT.ao0
noncomputable def w3s
    {g₀ : k5} (F G : ao0 g₀)
    (hlt : F.lifetime < G.lifetime)
    (d7 : Set.EqOn F.flow.metric G.flow.metric (Set.Ico 0 F.lifetime)) :
    iqc F G.lifetime := by
  classical
  let D (t : ℝ) : aO (G.flow.metric t) :=
    if ht : t ∈ Set.Ico 0 F.lifetime then
      cast (congrArg (fun g : RiemannianMetric 3 cZ => aO g)
        (d7 ht)) (F.flow.connection t)
    else G.flow.connection t
  have hD (t : ℝ) (ht : t ∈ Set.Ico 0 F.lifetime) :
      HEq (D t) (F.flow.connection t) := by
    dsimp only [D]
    rw [dif_pos ht]
    exact cast_heq _ _
  refine {
    iqd := hlt
    flow := { G.flow with
      connection := D
      equation := ?_ }
    aPW := G.aPW
    b6J := (hD 0 ⟨le_rfl, F.ayl⟩).trans F.b6J
    lKE := fun t ht => (d7 ht).symm
    lKF := hD
    bf1 := ?_
  }
  · intro t ht x u v
    rw [(D t).b86 (G.flow.connection t)]
    exact G.flow.equation t ht x u v
  · intro T hT aFN
    obtain ⟨K, hK, hbound⟩ := G.bf1 T hT aFN
    refine ⟨K, hK, ?_⟩
    intro t ht x
    change |(D t).iQ x| ≤ K
    rw [(D t).dyg (G.flow.connection t)]
    exact hbound t ht x
end PoincareMT.ao0
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators Matrix
namespace PoincareMT.lN
open Poincare.Geometry.avP.Operator
private theorem pxS (A B : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ i j, A i j = -A j i) (hB : ∀ i j, B i j = -B j i) :
    (∑ i, ∑ j, A i j * B i j) =
      2 * ∑ a, A (aFG a) (aFH a) * B (aFG a) (aFH a) := by
  have hdiag (i) : A i i = 0 := by linarith [hA i i]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, aFG, aFH,
    Matrix.cons_val_zero, Matrix.cons_val_succ, hdiag, zero_mul, zero_add, add_zero]
  norm_num
  rw [hA 1 0, hA 0 2, hA 2 1, hB 1 0, hB 0 2, hB 2 1]
  ring
private theorem w3o
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = -A j i) :
    (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l) =
      4 * inner ℝ (WithLp.toLp 2 (fun a => A (aFG a) (aFH a)))
        (bBQ R (WithLp.toLp 2 (fun a => A (aFG a) (aFH a)))) := by
  have hb (i j) : (∑ k, ∑ l, A k l * R i j k l) =
      -(∑ k, ∑ l, A k l * R j i k l) := by
    simp_rw [fO i j, mul_neg, Finset.sum_neg_distrib]
  calc
    _ = ∑ i, ∑ j, A i j * (∑ k, ∑ l, A k l * R i j k l) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = 2 * ∑ a, A (aFG a) (aFH a) *
        (∑ k, ∑ l, A k l * R (aFG a) (aFH a) k l) :=
      pxS A _ hA hb
    _ = _ := by
      simp_rw [pxS A _ hA (hlast _ _)]
      rw [jfr]
      simp only [dotProduct, Matrix.mulVec, bxm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
private theorem w3p
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ) (b : Fin 3 → V)
    (fO : ∀ u v w z, T ![u, v, w, z] = -T ![v, u, w, z])
    (hlast : ∀ u v w z, T ![u, v, w, z] = -T ![u, v, z, w])
    (adH : ∀ u v, 0 ≤ T ![u, v, u, v])
    (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = -A j i) :
    0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * T ![b i, b j, b k, b l] := by
  let R := fun i j k l => T ![b i, b j, b k, b l]
  have hRf (i j k l) : R i j k l = -R j i k l := fO _ _ _ _
  have hRl (i j k l) : R i j k l = -R i j l k := hlast _ _ _ _
  have hunit (w : Qb ℝ (Fin 3)) (hw : ‖w‖ = 1) :
      0 ≤ inner ℝ w (bBQ R w) := by
    obtain ⟨u, v, _hu, _hv, _huv, mD⟩ :=
      Poincare.LinearAlgebra.kHW w hw
    have h := adH (∑ i, u i • b i) (∑ i, v i • b i)
    rw [nO2 T b u v] at h
    change 0 ≤ ∑ i, ∑ j, (∑ k, ∑ l, R i j k l * u k * v l) * u i * v j at h
    rw [nO3 R hRf hRl, mD] at h
    simpa only [jfr] using h
  have hnonneg (w : Qb ℝ (Fin 3)) :
      0 ≤ inner ℝ w (bBQ R w) := by
    by_cases hw : w = 0
    · simp [hw]
    have hinv : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
    have hnorm : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have h := hunit (‖w‖⁻¹ • w) hnorm
    simp only [map_smul, real_inner_smul_left, inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hinv) hinv
  rw [w3o R hRf hRl A hA]
  exact mul_nonneg (by norm_num) (hnonneg _)
end PoincareMT.lN
namespace PoincareMT.aO
theorem jQW
    {M : Type*} [Qc M]
    [Qf (Qb ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (x : M)
    (hsec : ∀ u v : Qa (𝓡 3) x, 0 ≤ D.jW x u v u v) :
    D.aaO x := by
  classical
  obtain ⟨T, hT⟩ := hD.1.1 x
  have hdim : Module.finrank ℝ (Qa (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
  let e := (finCongr hdim).symm
  let b := fun i : Fin 3 => g.orthonormalBasis x (e i)
  have ht (u v w z : Qa (𝓡 3) x) : T ![u, v, w, z] =
      D.jW x u v w z := (hT _).symm
  have hlast (u v w z : Qa (𝓡 3) x) :
      D.jW x u v w z = -D.jW x u v z w :=
    (hD.2.2.2.1 x u v w z).1
  have hpair (u v w z : Qa (𝓡 3) x) :
      D.jW x u v w z = D.jW x w z u v :=
    (hD.2.2.2.1 x u v w z).2.1
  have fO (u v w z : Qa (𝓡 3) x) :
      D.jW x u v w z = -D.jW x v u w z := by
    rw [hpair u v w z, hlast w z u v, hpair w z v u]
  intro A hA
  have h := lN.w3p T b
    (fun u v w z => by simpa only [ht] using fO u v w z)
    (fun u v w z => by simpa only [ht] using hlast u v w z)
    (fun u v => by simpa only [ht] using hsec u v)
    (fun i j => A (e i) (e j)) (fun i j => hA (e i) (e j))
  change 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l,
    A i j * A k l * D.jW x (g.orthonormalBasis x i)
      (g.orthonormalBasis x j) (g.orthonormalBasis x k) (g.orthonormalBasis x l)
  simp only [← e.sum_comp]
  simpa only [ht] using h
theorem w3h
    {n : ℕ} {M : Type*} [Qc M]
    [Qf (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M) {K : ℝ}
    (hK : D.iQ x ≤ K) : D.bEA K x := by
  intro A _
  let I := Fin (Module.finrank ℝ (Qa (𝓡 n) x))
  let R := fun i j k l : I => D.jW x (g.orthonormalBasis x i)
    (g.orthonormalBasis x j) (g.orthonormalBasis x k) (g.orthonormalBasis x l)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : (I × I) × (I × I) => A z.1.1 z.1.2 * A z.2.1 z.2.2)
    (fun z : (I × I) × (I × I) => R z.1.1 z.1.2 z.2.1 z.2.2)
  have aek : (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l) ^ 2 ≤
      (∑ i, ∑ j, A i j ^ 2) ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) := by
    simpa only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum,
      ← Finset.sum_mul, ← pow_two] using hCS
  have hA : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hR : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
  apply le_trans (b := D.iQ x * ∑ i, ∑ j, A i j ^ 2)
  · change |∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l| ≤
      Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) * ∑ i, ∑ j, A i j ^ 2
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt hR]
    nlinarith [aek]
  · exact mul_le_mul_of_nonneg_right hK hA
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
theorem aO.w3g
    {M : Type*} [Qc M]
    [Qf (Qb ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    (hpos : ∀ u v : Qa (𝓡 3) x,
      aO.afl g x u v → 0 < D.oH x u v) :
    0 < D.aF x := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hinner (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have hoff (i j) (hij : i ≠ j) : 0 < D.jW x (b i) (b j) (b i) (b j) := by
    have hpair : aO.afl g x (b i) (b j) := by
      simp [aO.afl, hinner, hij]
    simpa [aO.oH, hinner, hij] using hpos (b i) (b j) hpair
  have hnonneg (i j) : 0 ≤ D.jW x (b i) (b j) (b i) (b j) := by
    by_cases hij : i = j
    · subst j
      simp [aO.jW, M04.fdg]
    · exact (hoff i j hij).le
  have hdim : Module.finrank ℝ (Qa (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  let i₀ : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  change 0 < ∑ i, ∑ j, D.jW x (b i) (b j) (b i) (b j)
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg i j))
  exact ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hnonneg i₀ j)
    ⟨i₁, Finset.mem_univ _, hoff i₀ i₁ hne⟩⟩
theorem agj.ahx {g₀ : k5}
    (E : agj g₀) {t : ℝ}
    (ht : t ∈ Set.Ico 0 E.flow.base.lifetime) (x : cZ) :
    0 < (E.flow.connection t).aF x := by
  by_cases ht₀ : t = 0
  · subst t
    have aeF (g h : RiemannianMetric 3 cZ)
        (D : aO g) (D' : aO h) (heq : g = h) (hD : HEq D D') :
        D.aF x = D'.aF x := by
      subst h
      cases eq_of_heq hD
      rfl
    change 0 < (E.flow.base.flow.connection 0).aF x
    rw [aeF _ _ _ _ E.flow.base.aPW E.flow.base.b6J]
    exact (inv_pos.mpr E.bf0.cJv).trans_le
      (E.bf0.fUs x).1
  · exact (E.flow.connection t).w3g x
      (E.bPk t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀), ht.2⟩ x)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
namespace PoincareMT.lN
private theorem pxQ
    {f f₁ s v : ℝ → ℝ} {a C : ℝ} (hC : C < 0)
    (hpos : ∀ r, a ≤ r → 0 ≤ f r)
    (hderiv : ∀ r, a ≤ r → Qh f (v r * f₁ r) r)
    (hs : ∀ r, a ≤ r → Qh s (v r) r)
    (hv : ∀ r, a ≤ r → 0 ≤ v r)
    (hsinf : Tendsto s atTop atTop)
    (hbound : ∀ r, a ≤ r → f₁ r ≤ C) : False := by
  let F (r : ℝ) := f r - C * s r
  have hd (r : ℝ) (hr : r ∈ Ici a) :
      Qh F (v r * (f₁ r - C)) r := by
    convert! (hderiv r hr).sub ((hs r hr).const_mul C) using 1
    ring
  have hanti : AntitoneOn F (Ici a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => mul_nonpos_of_nonneg_of_nonpos
        (hv r (interior_subset hr)) (sub_nonpos.mpr (hbound r (interior_subset hr))))
  obtain ⟨b, hb, wpz⟩ :=
    ((eventually_ge_atTop a).and
      (hsinf.eventually (eventually_gt_atTop (s a + (f a + 1) / (-C))))).exists
  have hdiff : (f a + 1) / (-C) < s b - s a := by linarith
  have hmul := (div_lt_iff₀ (neg_pos.mpr hC)).mp hdiff
  have h := hanti (by simp) hb hb
  dsimp only [F] at h
  nlinarith [hpos b hb]
theorem pxR
    {f f₁ f₂ s v : ℝ → ℝ}
    (hpos : ∀ r, 0 < r → 0 < f r)
    (hderiv : ∀ r, 0 < r → Qh f (v r * f₁ r) r)
    (itD : ∀ r, 0 < r → Qh f₁ (v r * f₂ r) r)
    (hs : ∀ r, 0 < r → Qh s (v r) r)
    (hv : ∀ r, 0 < r → 0 < v r)
    (hsinf : Tendsto s atTop atTop)
    (itA : ∀ r, 0 < r → f₂ r ≤ 0)
    {r : ℝ} (hr : 0 < r) : 0 ≤ f₁ r := by
  have hanti : AntitoneOn f₁ (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun u hu => (itD u hu).continuousAt.continuousWithinAt)
      (fun u hu => (itD u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => mul_nonpos_of_nonneg_of_nonpos
        (hv u (interior_subset hu)).le (itA u (interior_subset hu)))
  by_contra hneg
  exact pxQ (lt_of_not_ge hneg)
    (fun u hu => (hpos u (hr.trans_le hu)).le)
    (fun u hu => hderiv u (hr.trans_le hu))
    (fun u hu => hs u (hr.trans_le hu))
    (fun u hu => (hv u (hr.trans_le hu)).le) hsinf
    (fun u hu => hanti hr (hr.trans_le hu) hu)
theorem w23
    {f f₁ f₂ s v : ℝ → ℝ}
    (hpos : ∀ r, 0 < r → 0 < f r)
    (hderiv : ∀ r, 0 < r → Qh f (v r * f₁ r) r)
    (itD : ∀ r, 0 < r → Qh f₁ (v r * f₂ r) r)
    (hs : ∀ r, 0 < r → Qh s (v r) r)
    (hv : ∀ r, 0 < r → 0 < v r)
    (hsinf : Tendsto s atTop atTop)
    (itA : ∀ r, 0 < r → f₂ r ≤ 0)
    {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᶠ r in atTop,
      c ≤ 2 * (1 - (f₁ r) ^ 2) / (f r) ^ 2 - 4 * f₂ r / f r)
    {r : ℝ} (hr : 0 < r) : (f r) ^ 2 ≤ 2 / c := by
  have hnonneg (u : ℝ) (hu : 0 < u) : 0 ≤ f₁ u :=
    pxR hpos hderiv itD hs hv hsinf itA hu
  have hmono : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => mul_nonneg (hv u (interior_subset hu)).le
        (hnonneg u (interior_subset hu)))
  by_contra hbad
  have abo : 2 < c * (f r) ^ 2 := by
    have h := (div_lt_iff₀ hc).mp (lt_of_not_ge hbad)
    nlinarith
  let C := (2 / f r - c * f r) / 4
  have hC : C < 0 := by
    apply div_neg_of_neg_of_pos _ (by norm_num : (0 : ℝ) < 4)
    apply sub_neg.mpr
    apply (div_lt_iff₀ (hpos r hr)).mpr
    nlinarith
  obtain ⟨a, ha⟩ := eventually_atTop.mp hfloor
  let b := max a r
  have hrb : r ≤ b := le_max_right _ _
  have hab : a ≤ b := le_max_left _ _
  apply pxQ
    (f := f₁) (f₁ := f₂) hC
    (fun u hu => hnonneg u (hr.trans_le (hrb.trans hu)))
    (fun u hu => itD u (hr.trans_le (hrb.trans hu)))
    (fun u hu => hs u (hr.trans_le (hrb.trans hu)))
    (fun u hu => (hv u (hr.trans_le (hrb.trans hu))).le) hsinf
  intro u hu
  have hru : r ≤ u := hrb.trans hu
  have hupos : 0 < f u := hpos u (hr.trans_le hru)
  have hfu : f r ≤ f u := hmono hr (hr.trans_le hru) hru
  have abK := mul_le_mul_of_nonneg_right (ha u (hab.trans hu)) (sq_nonneg (f u))
  have heq :
      (2 * (1 - (f₁ u) ^ 2) / (f u) ^ 2 - 4 * f₂ u / f u) * (f u) ^ 2 =
        2 * (1 - (f₁ u) ^ 2) - 4 * f₂ u * f u := by
    field_simp [hupos.ne']
  rw [heq] at abK
  have kJ : 4 * f₂ u ≤ 2 / f u - c * f u := by
    apply le_of_mul_le_mul_right (a := f u) _ hupos
    have hcancel : 2 / f u * f u = 2 := div_mul_cancel₀ _ hupos.ne'
    nlinarith [sq_nonneg (f₁ u)]
  have hinv : 2 / f u ≤ 2 / f r :=
    div_le_div_of_nonneg_left (by norm_num) (hpos r hr) hfu
  have hmul : c * f r ≤ c * f u := mul_le_mul_of_nonneg_left hfu hc.le
  dsimp only [C]
  linarith
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.agj
theorem w2T {g₀ : k5}
    (E : agj g₀) (x : cZ)
    (v : Qa (𝓡 3) x) :
    AntitoneOn (fun t => (E.flow.metric t).inner x v v) (Ico 0 E.flow.base.lifetime) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 E.flow.base.lifetime)
    (fun t ht => (E.flow.base.flow.equation t ht x v v).continuousWithinAt)
    (fun t ht => (E.flow.base.flow.equation t (interior_subset ht) x v v).mono interior_subset)
  intro t ht
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (M04.c0D (E.flow.connection t) x
      (E.bk5 t (interior_subset ht) x) v)
theorem w2U {g₀ : k5}
    (E : agj g₀) {s t : ℝ}
    (hs : s ∈ Ico 0 E.flow.base.lifetime) (ht : t ∈ Ico 0 E.flow.base.lifetime)
    (hst : s ≤ t) (x : cZ) (v : Qa (𝓡 3) x) :
    (E.flow.metric t).cV x v ≤ (E.flow.metric s).cV x v :=
  Real.sqrt_le_sqrt (E.w2T x v hs ht hst)
theorem w2V {g₀ : k5}
    (E : agj g₀) {s t : ℝ}
    (hs : s ∈ Ico 0 E.flow.base.lifetime) (ht : t ∈ Ico 0 E.flow.base.lifetime)
    (hst : s ≤ t) (x : cZ) (r : ℝ) :
    (E.flow.metric s).ball x r ⊆ (E.flow.metric t).ball x r := by
  simpa only [one_mul] using
    (E.flow.metric s).dxi (E.flow.metric t) x r 1
      zero_lt_one (fun y _ v => by simpa only [one_mul] using
        E.w2U                       hs ht hst y v)
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
theorem pxM
    {n : ℕ} {M : Type*} [Qc M]
    [Qf (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    [T2Space M] {g : RiemannianMetric n M} (D : aO g) (x : M)
    (hsec : ∀ u v : Qa (𝓡 n) x, 0 ≤ D.jW x u v u v)
    (v : Qa (𝓡 n) x) :
    D.e4 x v v ≤ D.aF x * g.inner x v v := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qa (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) x
  by_cases hv : v = 0
  · subst v
    change M13.a9V D x 0 0 ≤ _
    simp
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      inv_mul_cancel₀ hnorm.ne']
  have horth : Orthonormal ℝ (fun z : ({w} : Set (Qa (𝓡 n) x)) => z.val) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.val = w := Set.mem_singleton_iff.mp a.property
    have hb : b.val = w := Set.mem_singleton_iff.mp b.property
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    simp only [hb, hab, ite_true, real_inner_self_eq_norm_sq, hw, one_pow]
  obtain ⟨s, b, hsub, hb⟩ := horth.exists_orthonormalBasis_extension
  let i : s := ⟨w, hsub (Set.mem_singleton w)⟩
  have hbi : b i = w := congrFun hb i
  have htrace : D.e4 x w w ≤ D.aF x := by
    rw [M13.fFH D x b, ← hbi]
    exact Finset.single_le_sum
      (fun j _ => M04.c0D D x hsec (b j))
      (Finset.mem_univ i)
  have abK : D.e4 x w w = ‖v‖⁻¹ ^ 2 * D.e4 x v v := by
    change M13.a9V D x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, M13.cGF]
    ring
  have h := mul_le_mul_of_nonneg_left htrace (sq_nonneg ‖v‖)
  rw [abK] at h
  have hcancel : ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hnorm.ne', one_pow]
  rw [← mul_assoc, hcancel, one_mul] at h
  have hgv : g.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rwa [mul_comm, ← hgv] at h
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
theorem lRg
    {n : ℕ} {M : Type*} [Qc M]
    [Qf (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M) {B : ℝ}
    (hunit : ∀ v : Qa (𝓡 n) x, g.inner x v v = 1 →
      |mvfderiv (𝓡 n) D.aF x v| ≤ B)
    (v : Qa (𝓡 n) x) :
    |mvfderiv (𝓡 n) D.aF x v| ≤ B * g.cV x v := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_cases hv : v = 0
  · subst v
    simp [RiemannianMetric.cV]
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : g.inner x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1 := by
    change inner ℝ (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1
    rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h := hunit (‖v‖⁻¹ • v) hw
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnorm)] at h
  have hmul := mul_le_mul_of_nonneg_left h hnorm.le
  rw [← mul_assoc, mul_inv_cancel₀ hnorm.ne', one_mul] at hmul
  have lRh : ‖v‖ = g.cV x v := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  simpa only [lRh, mul_comm] using hmul
theorem w2X
    {n : ℕ} {M : Type*} [Qc M]
    [Qf (Qb ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M) {A : ℝ}
    (hR : 0 < D.aF x)
    (hreg : Qk (𝓡 n) 𝓘(ℝ, ℝ) D.aF x)
    (hunit : ∀ v : Qa (𝓡 n) x, g.inner x v v = 1 →
      |mvfderiv (𝓡 n) D.aF x v| ≤
        A * D.aF x ^ (3 / 2 : ℝ))
    (v : Qa (𝓡 n) x) :
    |mvfderiv (𝓡 n) (fun y => D.aF y ^ (-1 / 2 : ℝ)) x v| ≤
      (A / 2) * g.cV x v := by
  have ckh := Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hR.ne')
  have hchain : mvfderiv (𝓡 n) (fun y => D.aF y ^ (-1 / 2 : ℝ)) x v =
      (-1 / 2 : ℝ) * D.aF x ^ (-3 / 2 : ℝ) *
    mvfderiv (𝓡 n) D.aF x v := by
    change mvfderiv (𝓡 n) ((fun r : ℝ => r ^ (-1 / 2 : ℝ)) ∘ D.aF) x v = _
    rw [mvfderiv_comp_apply x ckh.differentiableAt.mdifferentiableAt hreg v]
    simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun r : ℝ => r ^ (-1 / 2 : ℝ)) (D.aF x)
      (mvfderiv (𝓡 n) D.aF x v) = _
    rw [fderiv_eq_deriv_mul, ckh.deriv]
    norm_num [mvfderiv, ContinuousLinearMap.comp_apply]
  rw [hchain, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _)]
  norm_num
  have h := D.lRg x hunit v
  have hmul := mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Real.rpow_nonneg hR.le (-3 / 2 : ℝ)))
  have hcancel : D.aF x ^ (-3 / 2 : ℝ) *
      D.aF x ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hR]
    norm_num
  have heq : (1 / 2 * D.aF x ^ (-3 / 2 : ℝ)) *
      (A * D.aF x ^ (3 / 2 : ℝ) * g.cV x v) =
        A / 2 * g.cV x v := by
    calc
      _ = (A / 2 * g.cV x v) *
          (D.aF x ^ (-3 / 2 : ℝ) * D.aF x ^ (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [hcancel, mul_one]
  simpa only [neg_div] using hmul.trans_eq heq
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem cJG
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) :
    mfderiv (𝓡 3) (𝓡 3) (aav A) x =
      (Matrix.toEuclideanLin A.1).toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (Matrix.toEuclideanLin A.1) x = _
  exact (Matrix.toEuclideanLin A.1).toContinuousLinearMap.fderiv
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem gmC {O : Set Plane} {i : Fin 2}
    {u v p q : Plane → ℝ} (hw : aaK i p u O)
    (hu : v =ᵐ[volume.restrict O] u) (hp : q =ᵐ[volume.restrict O] p) :
    aaK i q v O := by
  intro φ hφ hc hs
  calc
    _ = ∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      integral_congr_ae (hu.mono fun x hx => by rw [hx])
    _ = -(∫ x in O, p x * φ x) := hw φ hφ hc hs
    _ = _ := congrArg Neg.neg (integral_congr_ae (hp.mono fun x hx => by rw [hx]))
theorem sMI {m : ℕ} {O : Set Plane}
    {p : Fin 2 → Plane → Qb ℝ (Fin m)}
    (hp : ∀ i, ContinuousOn (p i) O) :
    ContinuousOn (fun x => c7F (fun i => p i x)) O := by
  have h (i : Fin 2) :=
    (ContinuousLinearMap.smulRightL ℝ Plane (Qb ℝ (Fin m))
      (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous.comp_continuousOn (hp i)
  apply ((h 0).add (h 1)).congr
  intro x _
  ext v
  simp [c7F]
theorem sMJ :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (m : ℕ)
      {u : Plane → Qb ℝ (Fin m)}
      {p : Fin 2 → Plane → Qb ℝ (Fin m)}
      {H : Fin 2 → Fin 2 → Plane → Qb ℝ (Fin m)}
      {f : Plane → Qb ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b)
        (Metric.ball 0 2)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b)
        (Metric.ball 0 2)) →
      MemLp f 4 (volume.restrict (Metric.ball 0 2)) →
      ContinuousOn u (Metric.ball 0 2) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2),
        ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
          δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) →
      ContDiffOn ℝ 1 u (Metric.ball 0 (1 / 4)) ∧
      (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (Metric.ball 0 (1 / 4)),
        fderiv ℝ u x (EuclideanSpace.single i 1) = p i x) ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) (1 / 8),
        ∀ y ∈ Metric.closedBall (0 : Plane) (1 / 8),
        dist (fderiv ℝ u x) (fderiv ℝ u y) ≤
          C * Real.sqrt (aJ5 H (Metric.ball 0 2) +
            Real.sqrt (∫ z in Metric.ball 0 2, ‖f z‖ ^ 4)) *
              Real.sqrt (Real.sqrt (dist x y)) := by
  obtain ⟨δ, C, hδ, hC, aru⟩ := nTf
  refine ⟨δ, 2 * C, hδ, by positivity, ?_⟩
  intro m u p H f hu hp hw hH hwH hf huc hres
  obtain ⟨P, hPc, kLL, hPb⟩ := aru m hu hp hw hH hwH hf hres
  have kF : Metric.ball (0 : Plane) (1 / 2) ⊆ Metric.ball 0 2 :=
    Metric.ball_subset_ball (by norm_num)
  have aiw : Metric.ball (0 : Plane) (1 / 4) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by norm_num)
  have hLP (i : Fin 2) : MemLp (P i) 2 (volume.restrict (Metric.ball 0 (1 / 2))) :=
    (memLp_congr_ae (kLL i)).mpr ((hp i).mono_measure (Measure.restrict_mono kF le_rfl))
  have hwP (i : Fin 2) (b : Fin m) :
      aaK i (fun x => P i x b) (fun x => u x b)
        (Metric.ball 0 (1 / 2)) :=
    gmC ((hw i b).restrict Metric.isOpen_ball kF)
      Filter.EventuallyEq.rfl ((kLL i).mono fun x hx => congrArg (fun v => v b) hx)
  have hd (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) (1 / 4)) :
      HasFDerivAt u (c7F (fun i => P i x)) x :=
    sJo (by norm_num)
      (hu.mono_measure (Measure.restrict_mono kF le_rfl)) hLP hwP
      (huc.mono kF) (fun i => (hPc i).mono Metric.ball_subset_closedBall) x
      (by norm_num at hx ⊢; exact hx)
  have hdc : ContinuousOn (fderiv ℝ u) (Metric.ball (0 : Plane) (1 / 4)) :=
    (sMI (fun i =>
      (hPc i).mono (aiw.trans Metric.ball_subset_closedBall))).congr
        (fun x hx => (hd x hx).fderiv)
  have hcol (i : Fin 2) (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) (1 / 4)) :
      fderiv ℝ u x (EuclideanSpace.single i 1) = P i x := by
    rw [(hd x hx).fderiv]
    fin_cases i <;> simp [c7F]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hdc⟩
  · intro i
    filter_upwards [(kLL i).filter_mono
      (ae_mono (Measure.restrict_mono aiw le_rfl)),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx xQ
    exact (hcol i x xQ).trans hx
  · intro x hx y hy
    have hxq : x ∈ Metric.ball (0 : Plane) (1 / 4) :=
      Metric.closedBall_subset_ball (by norm_num) hx
    have hyq : y ∈ Metric.ball (0 : Plane) (1 / 4) :=
      Metric.closedBall_subset_ball (by norm_num) hy
    have hb (i : Fin 2) := hPb i x (Metric.closedBall_subset_closedBall (by norm_num) hx)
      y (Metric.closedBall_subset_closedBall (by norm_num) hy)
    have h := kLD (fderiv ℝ u x - fderiv ℝ u y)
      (C := C * Real.sqrt (aJ5 H (Metric.ball 0 2) +
        Real.sqrt (∫ z in Metric.ball 0 2, ‖f z‖ ^ 4)) * Real.sqrt (Real.sqrt (dist x y)))
      (by positivity) (fun i => by
        simpa only [sub_apply, hcol i x hxq, hcol i y hyq, dist_eq_norm] using hb i)
    simpa only [dist_eq_norm, mul_assoc] using h
end PoincareMT.q6
end
end
