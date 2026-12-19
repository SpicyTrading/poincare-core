/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors -/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Data.Real.Pointwise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Constructions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import PoincareCore.Part143
import PoincareCore.Part142
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiff
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => IsCompact
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => ContMDiffAt
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => TangentBundle
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => ContDiff
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => Continuous
local notation:max "Qr" => IsContinuousRiemannianBundle
local notation:max "Qs" => MDifferentiableAt
local notation:max "Qt" => HasCompactSupport
local notation:max "Qu" => ContDiffAt
local notation:max "Qv" => ConnectedSpace
local notation:max "Qw" => TendstoUniformlyOn
local notation:max "Qx" => LocallyCompactSpace
local notation:max "Qy" => ContinuousAt
local notation:max "Qz" => HasDerivAt
local notation:max "Ja" => ContMDiffWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Function
open scoped Manifold ContDiff Topology
noncomputable section
namespace PoincareMT.Proofs.M59
variable {E H X F K M : Type*}
  [Qj E] [Qp ℝ E] [Qc H]
  (I : ModelWithCorners ℝ E H)
  [Qc X] [Qd H X]
  [Qj F] [Qp ℝ F] [Qc K]
  (J : ModelWithCorners ℝ F K)
  [Qc M] [Qd K M]
def d2e (c : M) (b : X → ℝ) (v : X → F) (f : X → M) (x : X) : M :=
  if b x = 0 then f x else
    (extChartAt J c).symm ((1 - b x) • extChartAt J c (f x) + b x • v x)
omit [Qc X] in
theorem nI3 (c : M) (b : X → ℝ) (v : X → F) (f : X → M)
    {x : X} (hx : b x = 0) : d2e J c b v f x = f x := by
  simp only [d2e, hx, if_true]
theorem skd
    (c : M) (b : X → ℝ) (v : X → F) (f : X → M) {x : X} (hx : x ∉ tsupport b) :
    d2e J c b v f =ᶠ[𝓝 x] f := by
  filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hx] with y hy
  apply nI3
  exact notMem_support.mp (fun h => hy (subset_closure h))
theorem nI6
    (c : M) (b : X → ℝ) (v : X → F) (f : X → M) {x : X}
    (hf : Qy f x) (hx : f x ∈ (extChartAt J c).source) :
    d2e J c b v f =ᶠ[𝓝 x]
      (fun y => (extChartAt J c).symm ((1 - b y) • extChartAt J c (f y) + b y • v y)) := by
  filter_upwards [hf ((isOpen_extChartAt_source c).mem_nhds hx)] with y hy
  unfold d2e
  split_ifs with hb
  · simpa only [hb, sub_zero, one_smul, zero_smul, add_zero] using
      ((extChartAt J c).left_inv hy).symm
  · rfl
variable [J.Boundaryless] [Qe J ∞ M]
theorem aeO1 (c : M) (b : X → ℝ) (v : X → F) (f : X → M)
    (hb : Qq b) (hv : Qq v) (hf : Qq f)
    (hsource : ∀ x ∈ tsupport b, f x ∈ (extChartAt J c).source)
    (htarget : ∀ x ∈ tsupport b,
      (1 - b x) • extChartAt J c (f x) + b x • v x ∈ (extChartAt J c).target) :
    Qq (d2e J c b v f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport b
  · have hc : Qy (fun y => extChartAt J c (f y)) x :=
      ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsource x hx) :
        Qk J 𝓘(ℝ, F) ∞ (extChartAt J c) (f x)).continuousAt).comp hf.continuousAt
    have hi : Qy (fun y => (1 - b y) • extChartAt J c (f y) + b y • v y) x :=
      ((continuousAt_const.sub hb.continuousAt).smul hc).add (hb.continuousAt.smul hv.continuousAt)
    have hmain : Qy (fun y => (extChartAt J c).symm
        ((1 - b y) • extChartAt J c (f y) + b y • v y)) x :=
      (((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds (htarget x hx)) :
        Qk 𝓘(ℝ, F) J ∞ (extChartAt J c).symm _).continuousAt).comp
          (f := fun y => (1 - b y) • extChartAt J c (f y) + b y • v y) hi
    exact hmain.congr_of_eventuallyEq
      (nI6 J c b v f hf.continuousAt (hsource x hx))
  · exact hf.continuousAt.congr_of_eventuallyEq
      (skd J c b v f hx)
theorem aeO3
    (c : M) (b : X → ℝ) (v : X → F) (f : X → M)
    (hb : Qf I 𝓘(ℝ, ℝ) ∞ b) (hv : Qf I 𝓘(ℝ, F) ∞ v)
    (hsource : ∀ x ∈ tsupport b, f x ∈ (extChartAt J c).source)
    (htarget : ∀ x ∈ tsupport b,
      (1 - b x) • extChartAt J c (f x) + b x • v x ∈ (extChartAt J c).target)
    {x : X} (hf : Qk I J ∞ f x) :
    Qk I J ∞ (d2e J c b v f) x := by
  by_cases hx : x ∈ tsupport b
  · have hc : Qk I 𝓘(ℝ, F) ∞ (fun y => extChartAt J c (f y)) x :=
      (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsource x hx)).comp x hf
    have hi : Qk I 𝓘(ℝ, F) ∞
        (fun y => (1 - b y) • extChartAt J c (f y) + b y • v y) x :=
      ((contMDiffAt_const.sub hb.contMDiffAt).smul hc).add (hb.contMDiffAt.smul hv.contMDiffAt)
    apply (((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds (htarget x hx))).comp x hi).congr_of_eventuallyEq
    exact nI6 J c b v f hf.continuousAt (hsource x hx)
  · exact hf.congr_of_eventuallyEq (skd J c b v f hx)
theorem aeO4
    (c : M) (b : X → ℝ) (v : X → F) (f : X → M)
    (hv : Qf I 𝓘(ℝ, F) ∞ v) (hf : Qq f)
    (hsource : ∀ x ∈ tsupport b, f x ∈ (extChartAt J c).source)
    (htarget : ∀ x ∈ tsupport b,
      (1 - b x) • extChartAt J c (f x) + b x • v x ∈ (extChartAt J c).target)
    {x : X} (hb : b =ᶠ[𝓝 x] 1) : Qk I J ∞ (d2e J c b v f) x := by
  have hx : x ∈ tsupport b := subset_closure (by
    change b x ≠ 0
    rw [hb.eq_of_nhds]
    exact one_ne_zero)
  have htx : v x ∈ (extChartAt J c).target := by
    simpa only [hb.eq_of_nhds, Pi.one_apply, sub_self, zero_smul, one_smul, zero_add]
      using htarget x hx
  apply (((contMDiffOn_extChartAt_symm c).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds htx)).comp x hv.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [nI6 J c b v f hf.continuousAt (hsource x hx), hb]
    with y hy hby
  simpa only [hby, Pi.one_apply, sub_self, zero_smul, one_smul, zero_add,
    Function.comp_apply] using hy
omit [J.Boundaryless] [Qe J ∞ M] in
theorem aeO2
    (c : M) (b : X → ℝ) (v : X → F) (f : X → M)
    (hsource : ∀ x ∈ tsupport b, f x ∈ (extChartAt J c).source)
    (p : M) (hp : ∀ x ∈ tsupport b, f x = p → v x = extChartAt J c p)
    {x : X} (hx : f x = p) : d2e J c b v f x = p := by
  by_cases hb : b x = 0
  · exact (nI3 J c b v f hb).trans hx
  · have hxs : x ∈ tsupport b := subset_closure hb
    simp only [d2e, hb, if_false, hp x hxs hx, ← hx, ← add_smul, sub_add_cancel, one_smul]
    exact (extChartAt J c).left_inv (hsource x hxs)
end PoincareMT.Proofs.M59
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped RealInnerProductSpace
namespace PoincareMT.Proofs.M59
open lT
variable {E : Type*} [Qj E] [InnerProductSpace ℝ E]
theorem aeNr {x : E} (hx : ‖x‖ = 1) (v : E) :
    fderiv ℝ aCW x v = v - ⟪x, v⟫ • x := by
  have hnorm : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by rw [hx]; norm_num)
    simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
    convert h using 1
    ext y
    simp [hx]
  have hinv := (hasDerivAt_inv (by rw [hx]; exact one_ne_zero)).comp_hasFDerivAt x hnorm
  have hrad : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y) _ x :=
    hinv.smul (hasFDerivAt_id x)
  change fderiv ℝ (fun y : E => ‖y‖⁻¹ • y) x v = _
  rw [hrad.fderiv]
  simp [hx, sub_eq_add_neg]
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
open Bundle
open scoped Manifold ContDiff Topology
noncomputable section
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qc M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [Qc N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
theorem sjW (gamma : yW (M := M))
    (z : q9) (v : aW) :
    (⟨gamma z, mfderiv (𝓡 2) (𝓡 3) gamma.extension z.val v⟩ : Qm (𝓡 3) M) =
      tangentMap (𝓡 2) (𝓡 3) gamma.extension ⟨z.val, v⟩ := by
  apply TotalSpace.ext
  · exact (gamma.boundary z).symm
  · rfl
def eGu (f : C(M, N)) (hf : Qf (𝓡 3) (𝓡 3) ∞ f)
    (gamma : yW (M := M)) : yW (M := N) :=
  Proofs.lT.eIL (f ∘ gamma.extension)
    ((hf.of_le (by simp)).comp_contMDiffOn gamma.regularity)
theorem sjX (f : C(M, N)) (hf : Qf (𝓡 3) (𝓡 3) ∞ f)
    (gamma : yW (M := M)) (z : q9) :
    eGu f hf gamma z = f (gamma z) :=
  congrArg f (gamma.boundary z)
theorem sjY (f : C(M, N)) (hf : Qf (𝓡 3) (𝓡 3) ∞ f)
    (gamma : yW (M := M)) (z : q9) (v : aW) :
    (⟨eGu f hf gamma z,
      mfderiv (𝓡 2) (𝓡 3) (eGu f hf gamma).extension z.val v⟩ :
        Qm (𝓡 3) N) =
      tangentMap (𝓡 3) (𝓡 3) f
        (⟨gamma z, mfderiv (𝓡 2) (𝓡 3) gamma.extension z.val v⟩ :
          Qm (𝓡 3) M) := by
  rw [sjW, sjW]
  exact tangentMap_comp_at ⟨z.val, v⟩
    (hf.mdifferentiable (by simp) _)
    ((Proofs.lT.dxP gamma.regularity z).mdifferentiableAt one_ne_zero)
theorem aeNQ (f : C(M, N)) (hf : Qf (𝓡 3) (𝓡 3) ∞ f)
    (gamma : yW (M := M)) (z : q9) :
    aSw (eGu f hf gamma) z =
      tangentMap (𝓡 3) (𝓡 3) f (aSw gamma z) :=
  sjY f hf gamma z (bdp z)
theorem aeNm (f : C(M, N)) (hf : Qf (𝓡 3) (𝓡 3) ∞ f)
    (gamma : yW (M := M)) (z : q9) (i : Fin 2) :
    esF (eGu f hf gamma) z i =
      tangentMap (𝓡 3) (𝓡 3) f (esF gamma z i) :=
  sjY f hf gamma z (EuclideanSpace.basisFun (Fin 2) ℝ i)
theorem aeNR (f : C(M, N)) (hf : Qf (𝓡 3) (𝓡 3) ∞ f) :
    Qq (eGu f hf) := by
  apply (Proofs.lT.c7O _).mpr
  constructor
  · have heq : (fun gamma => Proofs.lT.ceG (eGu f hf gamma)) =
        (fun gamma => f.comp (Proofs.lT.ceG gamma)) := by
      funext gamma
      ext z
      exact sjX f hf gamma z
    rw [heq]
    exact (ContinuousMap.continuous_postcomp f).comp (Proofs.lT.ceG (M := M)).continuous
  · let T : C(Qm (𝓡 3) M, Qm (𝓡 3) N) :=
      ⟨tangentMap (𝓡 3) (𝓡 3) f, hf.continuous_tangentMap (by simp)⟩
    have heq : (fun gamma => Proofs.lT.en2 (eGu f hf gamma)) =
        (fun gamma => T.comp (Proofs.lT.en2 gamma)) := by
      funext gamma
      apply ContinuousMap.ext
      intro z
      exact aeNQ f hf gamma z
    rw [heq]
    exact (ContinuousMap.continuous_postcomp T).comp (Proofs.lT.en2 (M := M)).continuous
def aeM7 (f : C(M, N)) (hf : Qf (𝓡 3) (𝓡 3) ∞ f) :
    bto f where
  map := ⟨eGu f hf, aeNR f hf⟩
  dQ0 _ _ := rfl
  cto _ := Proofs.lT.gnd rfl rfl
theorem kEk {f : C(M, N)} (L : bto f)
    (gamma : yW (M := M)) (z : q9) :
    L.map gamma z = f (gamma z) :=
  ((L.map gamma).boundary z).symm.trans
    ((L.dQ0 gamma z.val).trans (congrArg f (gamma.boundary z)))
theorem aeNl {f : C(M, N)} (hf : Qf (𝓡 3) (𝓡 3) ∞ f)
    (L : bto f) (gamma : yW (M := M)) :
    L.map gamma = eGu f hf gamma := by
  apply Proofs.lT.gnd
  · exact funext fun z =>
      (kEk L gamma z).trans (sjX f hf gamma z).symm
  · exact funext (L.dQ0 gamma)
end PoincareMT
end
end
section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators
noncomputable section
universe u v
namespace PoincareMT.cgR
open aw8 (Coefficients)
section LinearAlgebra
variable {V iota : Type*} [Qj V] [InnerProductSpace ℝ V] [Fintype iota]
theorem r7K (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v) (v : V) :
    (∑ a, inner ℝ (F a) v ^ 2) = ‖v‖ ^ 2 := by
  calc
    (∑ a, inner ℝ (F a) v ^ 2) = inner ℝ (∑ a, inner ℝ (F a) v • F a) v := by
      simp only [sum_inner, real_inner_smul_left, pow_two]
    _ = inner ℝ v v := by rw [hF v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
theorem adYr (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v)
    (C : Coefficients iota) (v w : V) :
    |decode F C v w| ≤ ‖C‖ * ‖v‖ * ‖w‖ := by
  let Q : Coefficients iota := WithLp.toLp 2
    (fun ab : iota × iota => inner ℝ (F ab.1) v * inner ℝ (F ab.2) w)
  have cpM : ‖Q‖ ^ 2 = (‖v‖ * ‖w‖) ^ 2 := by
    calc
      ‖Q‖ ^ 2 = (∑ a, inner ℝ (F a) v ^ 2) *
          ∑ b, inner ℝ (F b) w ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        change (∑ ab : iota × iota,
          (inner ℝ (F ab.1) v * inner ℝ (F ab.2) w) ^ 2) = _
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        simp only [mul_pow]
      _ = (‖v‖ * ‖w‖) ^ 2 := by
        rw [r7K F hF v, r7K F hF w, mul_pow]
  have hQ : ‖Q‖ = ‖v‖ * ‖w‖ :=
    (sq_eq_sq₀ (norm_nonneg Q) (mul_nonneg (norm_nonneg v) (norm_nonneg w))).mp cpM
  have heq : decode F C v w = inner ℝ C Q := by
    rw [g3f, kAY]
    apply Finset.sum_congr rfl
    intro ab _
    change C ab * inner ℝ (F ab.1) v * inner ℝ (F ab.2) w =
      C ab * (inner ℝ (F ab.1) v * inner ℝ (F ab.2) w)
    ring
  rw [heq]
  calc
    |inner ℝ C Q| ≤ ‖C‖ * ‖Q‖ := abs_real_inner_le_norm C Q
    _ = ‖C‖ * ‖v‖ * ‖w‖ := by rw [hQ, mul_assoc]
end LinearAlgebra
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type v} [Fintype iota]
theorem v3p (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
    (x : M) (C : Coefficients iota) (v : Qb (𝓡 n) x) :
    |c1N g F x C v v| ≤ ‖C‖ * g.inner x v v := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  calc
    |c1N g F x C v v| ≤ ‖C‖ * ‖v‖ * ‖v‖ :=
      adYr (fun a => F a x) (hF x) C v v
    _ = ‖C‖ * g.inner x v v := by
      rw [mul_assoc, ← real_inner_self_eq_norm_mul_norm]
      rfl
end PoincareMT.cgR
end
end
section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1600000
open MeasureTheory Filter Set
open scoped Manifold ContDiff Bundle BigOperators Topology
noncomputable section
universe u v
namespace PoincareMT.cgR
open aw8 (Coefficients)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type v} [Fintype iota]
abbrev adYO (iota : Type v) := (iota × iota) → (iota × iota) → ℝ
def cus (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (x : M) (ab cd : iota × iota) : ℝ :=
  g.inner x (F cd.1 x) (F ab.1 x) * g.inner x (F cd.2 x) (F ab.2 x)
theorem adYP (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M)) :
    Qq (cus g F) := by
  apply continuous_pi
  intro ab
  apply continuous_pi
  intro cd
  exact (aw8.nzo (aw8.cIX g)
    (F cd.1) (F ab.1)).mul
      (aw8.nzo (aw8.cIX g)
        (F cd.2) (F ab.2))
theorem lBe (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (x : M) (C : Coefficients iota) (ab : iota × iota) :
    cNw g F x C ab = ∑ cd : iota × iota, C cd * cus g F x ab cd := by
  rcases ab with ⟨a, b⟩
  simp only [adYQ, fjc, cus, mul_assoc]
theorem r7Q (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
    (x : M) (C : Coefficients iota) : ‖cNw g F x C‖ ≤ ‖C‖ := by
  calc
    ‖cNw g F x C‖ ≤ ‖cNw g F x‖ * ‖C‖ :=
      (cNw g F x).le_opNorm C
    _ ≤ 1 * ‖C‖ := mul_le_mul_of_nonneg_right
      (adYR g F hF x) (norm_nonneg C)
    _ = ‖C‖ := one_mul _
theorem nzp (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (x : M) (C D : Coefficients iota) :
    inner ℝ (cNw g F x C) D = inner ℝ C (cNw g F x D) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact r7R (fun a => F a x) C D
variable [Qg M] [Ql M]
theorem adYS (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (μ : Measure M) {f : M → Coefficients iota} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => cNw g F x (f x)) μ := by
  have hcont : Qq (fun p : adYO iota × Coefficients iota =>
      WithLp.toLp 2 (fun ab : iota × iota => ∑ cd : iota × iota, p.2 cd * p.1 ab cd)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : iota × iota => ℝ)).comp
    apply continuous_pi
    intro ab
    apply continuous_finset_sum
    intro cd _
    exact ((EuclideanSpace.proj cd).continuous.comp continuous_snd).mul
      ((continuous_apply cd).comp ((continuous_apply ab).comp continuous_fst))
  have hm := hcont.comp_aestronglyMeasurable
    ((adYP g F).aestronglyMeasurable.prodMk hf)
  convert hm using 1
  funext x
  apply PiLp.ext
  intro ab
  exact lBe g F x (f x) ab
theorem r7S (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
    (μ : Measure M) {f : M → Coefficients iota} (hf : MemLp f 2 μ) :
    MemLp (fun x => cNw g F x (f x)) 2 μ :=
  hf.of_le (adYS g F μ hf.aestronglyMeasurable)
    (Eventually.of_forall (fun x => r7Q g F hF x (f x)))
variable (g : RiemannianMetric n M)
  (F : iota → aw8.akQ (n := n) (M := M))
  (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
  (μ : Measure M)
def gh5 (f : Lp (Coefficients iota) 2 μ) : Lp (Coefficients iota) 2 μ :=
  (r7S g F hF μ (Lp.memLp f)).toLp
    (fun x => cNw g F x (f x))
theorem gh6 (f : Lp (Coefficients iota) 2 μ) :
    gh5 g F hF μ f =ᵐ[μ] (fun x => cNw g F x (f x)) :=
  (r7S g F hF μ (Lp.memLp f)).coeFn_toLp
theorem adYT (f : Lp (Coefficients iota) 2 μ) :
    ‖gh5 g F hF μ f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [gh6 g F hF μ f] with x hx
  rw [hx]
  exact r7Q g F hF x (f x)
def adYU : Lp (Coefficients iota) 2 μ →ₗ[ℝ] Lp (Coefficients iota) 2 μ where
  toFun := gh5 g F hF μ
  map_add' f k := by
    apply Lp.ext
    filter_upwards [gh6 g F hF μ (f + k),
      gh6 g F hF μ f, gh6 g F hF μ k,
      Lp.coeFn_add f k, Lp.coeFn_add (gh5 g F hF μ f)
        (gh5 g F hF μ k)] with x hsum hf hk hi ho
    simp only [hsum, hi, ho, Pi.add_apply, hf, hk, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [gh6 g F hF μ (c • f),
      gh6 g F hF μ f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (gh5 g F hF μ f)] with x hc hf hi ho
    simp only [RingHom.id_apply]
    simp only [hc, hi, ho, Pi.smul_apply, hf, map_smul]
def euW : Lp (Coefficients iota) 2 μ →L[ℝ] Lp (Coefficients iota) 2 μ :=
  (adYU g F hF μ).mkContinuous 1 (fun f => by
    change ‖gh5 g F hF μ f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using adYT g F hF μ f)
theorem il2 (f : Lp (Coefficients iota) 2 μ) :
    euW g F hF μ f =ᵐ[μ] (fun x => cNw g F x (f x)) :=
  gh6 g F hF μ f
theorem v0E (f k : Lp (Coefficients iota) 2 μ) :
    inner ℝ (euW g F hF μ f) k = inner ℝ f (euW g F hF μ k) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [il2 g F hF μ f, il2 g F hF μ k] with x hf hk
  rw [hf, hk]
  exact nzp g F x (f x) (k x)
variable [CompactSpace M] [IsFiniteMeasure μ]
theorem adYV (h : aw8.alv (n := n) (M := M)) :
    euW g F hF μ (aw8.bjl F μ h) =
      aw8.bjl F μ h := by
  apply Lp.ext
  filter_upwards [il2 g F hF μ (aw8.bjl F μ h),
    aw8.dSS F μ h] with x hp ht
  rw [hp, ht]
  exact r7T g F hF h x
theorem o7Y {f : Lp (Coefficients iota) 2 μ}
    (hf : f ∈ aw8.bjm F μ) : euW g F hF μ f = f := by
  have hclosed : IsClosed {k : Lp (Coefficients iota) 2 μ | euW g F hF μ k = k} :=
    isClosed_eq (euW g F hF μ).continuous continuous_id
  have hclosure : closure (Set.range (aw8.bjl F μ)) ⊆
      {k : Lp (Coefficients iota) 2 μ | euW g F hF μ k = k} :=
    closure_minimal (by
      rintro _ ⟨h, rfl⟩
      exact adYV g F hF μ h) hclosed
  exact hclosure hf
end PoincareMT.cgR
end
end
section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1600000
open Bundle Filter Set
open scoped Manifold ContDiff Bundle BigOperators Topology
noncomputable section
universe u v
namespace PoincareMT.cgR
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "DualE" => E →L[ℝ] ℝ
local notation "BilinE" => E →L[ℝ] E →L[ℝ] ℝ
local notation "DualFib" => fun x : M => TangentSpace (𝓡 n) x →L[ℝ] ℝ
local notation "BilinFib" => fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
def kAZ (g : RiemannianMetric n M) (alpha beta : (x : M) → DualFib x)
    (x : M) : BilinFib x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  (alpha x).smulRight (beta x)
theorem adYI (g : RiemannianMetric n M)
    (alpha beta : (x : M) → DualFib x) (x : M) (v w : Qb (𝓡 n) x) :
    kAZ g alpha beta x v w = alpha x v * beta x w := rfl
private theorem adYJ (p x : M)
    (hx : x ∈ (trivializationAt E (Qb (𝓡 n)) p).baseSet)
    (alpha : DualFib x) (v : E) :
    ContinuousLinearMap.inCoordinates E (Qb (𝓡 n)) ℝ (fun _ : M => ℝ)
        p x p x alpha v =
      alpha ((trivializationAt E (Qb (𝓡 n)) p).symm x v) := by
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ x
      (alpha ((trivializationAt E (Qb (𝓡 n)) p).symmL ℝ x v)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply,
    (trivializationAt E (TangentSpace (𝓡 n)) p).symmL_apply hx]
private theorem adYK (g : RiemannianMetric n M)
    (alpha beta : (x : M) → DualFib x) (p x : M)
    (hx : x ∈ (trivializationAt E (Qb (𝓡 n)) p).baseSet) :
    (trivializationAt BilinE BilinFib p
      (TotalSpace.mk' BilinE x (kAZ g alpha beta x))).2 =
      ((trivializationAt DualE DualFib p (TotalSpace.mk' DualE x (alpha x))).2).smulRight
        ((trivializationAt DualE DualFib p (TotalSpace.mk' DualE x (beta x))).2) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hreal : x ∈ (trivializationAt ℝ (fun _ : M => ℝ) p).baseSet := mem_univ x
  simp only [hom_trivializationAt_apply]
  ext v w
  rw [inCoordinates_apply_eq₂ hx hx hreal]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, adYJ p x hx, adYI]
  change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ x _ = _
  rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
theorem adYL (g : RiemannianMetric n M)
    (alpha beta : (x : M) → DualFib x)
    (aal : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, DualE)) ∞
      (fun x => TotalSpace.mk' DualE x (alpha x)))
    (aam : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, DualE)) ∞
      (fun x => TotalSpace.mk' DualE x (beta x))) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
      (fun x => TotalSpace.mk' BilinE x (kAZ g alpha beta x)) := by
  intro x
  have ha := (Bundle.contMDiffAt_totalSpace.mp (aal x)).2
  have hb := (Bundle.contMDiffAt_totalSpace.mp (aam x)).2
  have hprod : Qk (𝓡 n) 𝓘(ℝ, BilinE) ∞
      (fun y =>
        ((trivializationAt DualE DualFib x (TotalSpace.mk' DualE y (alpha y))).2).smulRight
          ((trivializationAt DualE DualFib x (TotalSpace.mk' DualE y (beta y))).2)) x :=
    ContDiff.comp_contMDiffAt
      (g := fun p : DualE × DualE => p.1.smulRight p.2)
      (contDiff_fst.smulRight contDiff_snd) (ha.prodMk_space hb)
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply hprod.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (Qb (𝓡 n)) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (Qb (𝓡 n)) x)] with y hy
  exact adYK g alpha beta x y hy
def eFS (g : RiemannianMetric n M)
    (V W : aw8.akQ (n := n) (M := M)) :
    aw8.alv (n := n) (M := M) where
  toFun := kAZ g (fun x => g.inner x (V x)) (fun x => g.inner x (W x))
  contMDiff_toFun := adYL g _ _
    (g.contMDiff.clm_bundle_apply V.contMDiff) (g.contMDiff.clm_bundle_apply W.contMDiff)
theorem adYM (g : RiemannianMetric n M)
    (V W : aw8.akQ (n := n) (M := M)) (x : M)
    (v w : Qb (𝓡 n) x) :
    eFS g V W x v w = g.inner x (V x) v * g.inner x (W x) w := rfl
variable {iota : Type v} [Fintype iota]
theorem r7P (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (x : M) (C : aw8.Coefficients iota) :
    c1N g F x C = ∑ ab : iota × iota,
      C ab • eFS g (F ab.1) (F ab.2) x := by
  ext v w
  rw [fjc]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    adYM, smul_eq_mul, mul_assoc]
theorem adYN (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (C : M → aw8.Coefficients iota)
    (hC : ∀ ab : iota × iota, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => C x ab)) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
      (fun x => TotalSpace.mk' BilinE x (c1N g F x (C x))) := by
  have hterm (ab : iota × iota) :
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
        (fun x => TotalSpace.mk' BilinE x
          (C x ab • eFS g (F ab.1) (F ab.2) x)) :=
    (hC ab).smul_section (eFS g (F ab.1) (F ab.2)).contMDiff
  have hsum := ContMDiff.sum_section (s := Finset.univ) (fun ab _ => hterm ab)
  convert hsum using 1
  funext x
  exact congrArg (fun h : BilinFib x => (TotalSpace.mk' BilinE x h : TotalSpace BilinE BilinFib))
    (r7P g F x (C x))
def fi0 (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (C : M → aw8.Coefficients iota)
    (hC : ∀ ab : iota × iota, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => C x ab)) :
    aw8.alv (n := n) (M := M) :=
  ⟨fun x => c1N g F x (C x), adYN g F C hC⟩
@[simp] theorem afFF (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (C : M → aw8.Coefficients iota)
    (hC : ∀ ab : iota × iota, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => C x ab))
    (x : M) : fi0 g F C hC x = c1N g F x (C x) := rfl
theorem jI6 (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (C : M → aw8.Coefficients iota)
    (hC : ∀ ab : iota × iota, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => C x ab))
    (x : M) :
    aw8.probes F (fi0 g F C hC) x = cNw g F x (C x) := by
  apply PiLp.ext
  rintro ⟨a, b⟩
  rfl
theorem v1k (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (C : ℝ × M → aw8.Coefficients iota) {S : Set (ℝ × M)}
    (hC : ∀ ab : iota × iota,
      Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun p => C p ab) S) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' BilinE p.2
        (c1N g F p.2 (C p)) : TotalSpace BilinE BilinFib)) S := by
  intro p hp
  let e := trivializationAt BilinE BilinFib p.2
  have hframe (ab : iota × iota) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' BilinE q.2
          (eFS g (F ab.1) (F ab.2) q.2) : TotalSpace BilinE BilinFib)) :=
    (eFS g (F ab.1) (F ab.2)).contMDiff.comp contMDiff_snd
  have hterm (ab : iota × iota) :
      Ja (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, BilinE) ∞
        (fun q : ℝ × M => C q ab •
          (e (TotalSpace.mk' BilinE q.2
            (eFS g (F ab.1) (F ab.2) q.2) : TotalSpace BilinE BilinFib)).2)
        S p :=
    (hC ab p hp).smul
      (Bundle.contMDiffWithinAt_totalSpace.mp (hframe ab p).contMDiffWithinAt).2
  have hsum := ContMDiffWithinAt.sum (t := Finset.univ) (fun ab _ => hterm ab)
  have heq (q : ℝ × M) (hq : q.2 ∈ e.baseSet) :
      (e (TotalSpace.mk' BilinE q.2 (c1N g F q.2 (C q)) :
        TotalSpace BilinE BilinFib)).2 =
        ∑ ab : iota × iota, C q ab •
          (e (TotalSpace.mk' BilinE q.2
            (eFS g (F ab.1) (F ab.2) q.2) : TotalSpace BilinE BilinFib)).2 := by
    let A : BilinFib q.2 →L[ℝ] BilinE :=
      Bundle.Trivialization.continuousLinearMapAt (F := BilinE) («E» := BilinFib) ℝ e q.2
    have hA (y : BilinFib q.2) :
        A y = (e (TotalSpace.mk' BilinE q.2 y : TotalSpace BilinE BilinFib)).2 :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
        (R := ℝ) (F := BilinE) («E» := BilinFib) (B := M) (b := q.2) e hq y
    calc
      _ = A (c1N g F q.2 (C q)) := (hA _).symm
      _ = ∑ ab : iota × iota, C q ab • A (eFS g (F ab.1) (F ab.2) q.2) := by
        rw [r7P, map_sum]
        simp only [map_smul]
      _ = _ := by simp only [hA]
  have hbase : ∀ᶠ q : ℝ × M in 𝓝[S] p, q.2 ∈ e.baseSet :=
    continuous_snd.continuousWithinAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt BilinE BilinFib p.2))
  apply Bundle.contMDiffWithinAt_totalSpace.mpr
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply hsum.congr_of_eventuallyEq
  · filter_upwards [hbase] with q hq
    exact heq q hq
  · exact heq p (mem_baseSet_trivializationAt BilinE BilinFib p.2)
end PoincareMT.cgR
end
end
section
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Manifold ContDiff
universe u v
namespace PoincareMT.aw8
open caw aUD r71
  jvo jtN
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [CompactSpace M]
  {iota : Type v} [Fintype iota]
  (F : iota → akQ (n := n) (M := M)) (μ : Measure M) [IsFiniteMeasure μ]
theorem kAX (h : alv (n := n) (M := M)) (j k : iota) :
    MemLp (fun x => h x (F j x) (F k x)) 2 μ :=
  (cmL h (F j) (F k)).continuous.memLp_of_hasCompactSupport
    (isClosed_tsupport _).isCompact
theorem nzj (h : alv (n := n) (M := M)) (i j k : iota) :
    MemLp (ae1 (F i) (fun x => h x (F j x) (F k x))) 2 μ :=
  (bPK (cmL h (F j) (F k)) (F i)).continuous.memLp_of_hasCompactSupport
    (isClosed_tsupport _).isCompact
theorem r9i (h : alv (n := n) (M := M)) (j k : iota)
    (hf : MemLp (fun x => h x (F j x) (F k x)) 2 μ) :
    b5x μ (j, k) (bjl F μ h) = hf.toLp (fun x => h x (F j x) (F k x)) := by
  apply Lp.ext
  filter_upwards [fKj μ (j, k) (bjl F μ h),
    dSS F μ h, hf.coeFn_toLp] with x hc ht aeh
  simp only [hc, ht, aeh, ad1T]
theorem ad2D (h : alv (n := n) (M := M)) (i j k : iota)
    (hf : MemLp (ae1 (F i) (fun x => h x (F j x) (F k x))) 2 μ) :
    b5x μ (i, j, k) (b8y F μ h) =
      hf.toLp (ae1 (F i) (fun x => h x (F j x) (F k x))) := by
  apply Lp.ext
  filter_upwards [fKj μ (i, j, k) (b8y F μ h),
    fAK F μ h, hf.coeFn_toLp] with x hc ht aeh
  simp only [hc, ht, aeh, ad2o, ae1]
theorem r9h (h : alv (n := n) (M := M)) (j k : iota)
    (hf : MemLp (fun x => h x (F j x) (F k x)) 2 μ)
    (hDf : ∀ i, MemLp (ae1 (F i) (fun x => h x (F j x) (F k x))) 2 μ) :
    ‖hf.toLp (fun x => h x (F j x) (F k x))‖ ^ 2 +
      (∑ i, ‖(hDf i).toLp (ae1 (F i) (fun x => h x (F j x) (F k x)))‖ ^ 2) ≤
        ‖cqq F μ h‖ ^ 2 := by
  rw [ad2q F μ h, ← r9i F μ h j k hf]
  have hderiv :
      (∑ i, ‖(hDf i).toLp (ae1 (F i) (fun x => h x (F j x) (F k x)))‖ ^ 2) =
        ∑ i, ‖b5x μ (i, j, k) (b8y F μ h)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [ad2D F μ h i j k (hDf i)]
  rw [hderiv]
  exact add_le_add (adXE μ (j, k) (bjl F μ h))
    (adXF μ (j, k) (b8y F μ h))
variable [T2Space M] (g : RiemannianMetric n M)
  (hF : ∀ (x : M) (v : Qb (𝓡 n) x),
    (∑ i, g.inner x (F i x) v • F i x) = v)
  {d : a6P (n := n) (M := M)} (L : aXl d)
include g hF L
theorem ad2E {S : Set (Lp (Coefficients iota) 2 d.measure)}
    {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ u ∈ S, ∃ h : alv (n := n) (M := M),
      u = bjl F d.measure h ∧ ‖cqq F d.measure h‖ ≤ R) :
    TotallyBounded S := by
  classical
  apply nzs
    (fun jk : iota × iota => b5x d.measure jk) (d6x d.measure)
  · intro jk
    apply adZf g F hF L hR
    rintro u ⟨v, hv, rfl⟩
    obtain ⟨h, rfl, hhR⟩ := hS v hv
    refine ⟨(fun x => h x (F jk.1 x) (F jk.2 x)),
      cmL h (F jk.1) (F jk.2), kAX F d.measure h jk.1 jk.2,
      (fun i => nzj F d.measure h i jk.1 jk.2),
      r9i F d.measure h jk.1 jk.2 _, ?_⟩
    exact (r9h F d.measure h jk.1 jk.2 _ _).trans
      ((sq_le_sq₀ (norm_nonneg _) hR).mpr hhR)
  · intro u hu
    exact k8O d.measure u
theorem ad2F {S : Set (bjm F d.measure)}
    {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ u ∈ S, ∃ h : alv (n := n) (M := M),
      u = a9c F d.measure h ∧ ‖cqq F d.measure h‖ ≤ R) :
    TotallyBounded S := by
  apply (totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing).mp
  apply ad2E F g hF L hR
  rintro u ⟨v, hv, rfl⟩
  obtain ⟨h, rfl, hhR⟩ := hS v hv
  exact ⟨h, rfl, hhR⟩
theorem ad2G {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded
      ((WithLp.fstL 2 ℝ (bjm F d.measure) (Lp (bZk iota) 2 d.measure)) ''
        (Set.range (cqq F d.measure) ∩ Metric.ball 0 R)) := by
  apply ad2F F g hF L hR
  rintro u ⟨y, ⟨⟨h, rfl⟩, hyR⟩, rfl⟩
  refine ⟨h, rfl, ?_⟩
  exact (show ‖cqq F d.measure h‖ < R by
    simpa only [Metric.mem_ball, dist_zero_right] using hyR).le
theorem ad2H {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (b8z F d.measure '' Metric.closedBall 0 R) := by
  let P : b8A F d.measure →L[ℝ] bjm F d.measure :=
    WithLp.fstL 2 ℝ (bjm F d.measure) (Lp (bZk iota) 2 d.measure)
  have hcompact : TotallyBounded
      (P '' (closure (Set.range (cqq F d.measure)) ∩ Metric.closedBall 0 R)) :=
    orj P P.continuous
      (ad2G F g hF L (by linarith : 0 ≤ R + 1))
  apply hcompact.subset
  rintro u ⟨x, hxR, rfl⟩
  refine ⟨(x : b8A F d.measure), ⟨x.property, ?_⟩, rfl⟩
  exact hxR
theorem ad2I {R : ℝ} (hR : 0 ≤ R) :
    Qi (closure (b8z F d.measure '' Metric.closedBall 0 R)) :=
  (ad2H F g hF L hR).closure.isCompact_of_isClosed isClosed_closure
omit L in
theorem r9e (d : a6P (n := n) (M := M)) :
    IsCompactOperator (b8z F d.measure) := by
  obtain ⟨L⟩ := o8I d
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    (b8z F d.measure).toLinearMap zero_lt_one).mpr
      (ad2I F g hF L zero_le_one)
end PoincareMT.aw8
end
end
section
noncomputable section
set_option maxSynthPendingDepth 5
open PoincareMT Filter
open scoped ContDiff Topology Manifold Bundle
namespace Poincare.Geometry.avP.aIX
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
private theorem emP {n : ℕ} {M : Type*} [Qc M]
    [Qd (E n) M] [Qe (𝓡 n) ∞ M] (x : M) (v : E n) :
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
      (extChartAt (𝓡 n) x x) v = v := by
  have hi := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  exact congrArg (fun A => A v) hi
private theorem jfm {n : ℕ} {M : Type*} [Qc M]
    [Qd (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (gE : RiemannianMetric n (E n)) (x : M)
    (hm : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x), ∀ a b,
      gE.inner y a b = g.inner ((extChartAt (𝓡 n) x).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y a)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y b))
    (u v : E n) : gE.inner (extChartAt (𝓡 n) x x) u v = g.inner x u v := by
  rw [hm.self_of_nhds, emP, emP]
  rw [(extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)]
private theorem syH {n : ℕ} {M : Type*} [Qc M]
    [Qd (E n) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {gE : RiemannianMetric n (E n)}
    (D : aO g) (DE : aO gE) (x : M)
    (hm : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x), ∀ a b,
      gE.inner y a b = g.inner ((extChartAt (𝓡 n) x).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y a)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y b))
    (u v : E n) : DE.oH (extChartAt (𝓡 n) x x) u v =
      D.oH x u v := by
  have hc : Qk (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) x).symm
      (extChartAt (𝓡 n) x x) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have hi : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x),
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x)] with y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  rw [DE.kHT D hc hi hm,
    emP, emP]
  rw [(extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)]
theorem syI
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (gE : RiemannianMetric n (E n)) (DE : aO gE) (x : M)
    (hm : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x), ∀ a b,
      gE.inner y a b = g.inner ((extChartAt (𝓡 n) x).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y a)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y b))
    (K : ℝ)
    (aEL : ∀ a b, g.inner x a a = 1 → g.inner x b b = 1 →
      g.inner x a b = 0 → -K ≤ D.oH x a b)
    (a b : E n) (ha : gE.inner (extChartAt (𝓡 n) x x) a a = 1)
    (hb : gE.inner (extChartAt (𝓡 n) x x) b b = 1)
    (hab : gE.inner (extChartAt (𝓡 n) x x) a b = 0) :
    -K ≤ DE.oH (extChartAt (𝓡 n) x x) a b := by
  have d7 := jfm g gE x hm
  have ha' : g.inner x
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
        (extChartAt (𝓡 n) x x) a)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
        (extChartAt (𝓡 n) x x) a) = 1 := by
    simpa only [emP] using (d7 a a).symm.trans ha
  have hb' : g.inner x
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
        (extChartAt (𝓡 n) x x) b)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
        (extChartAt (𝓡 n) x x) b) = 1 := by
    simpa only [emP] using (d7 b b).symm.trans hb
  have hab' : g.inner x
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
        (extChartAt (𝓡 n) x x) a)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
        (extChartAt (𝓡 n) x x) b) = 0 := by
    simpa only [emP] using (d7 a b).symm.trans hab
  have hsec := aEL _ _ ha' hb' hab'
  rw [syH D DE x hm a b]
  simpa only [emP] using hsec
theorem nMD
    {m : ℕ} {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
    [ChartedSpace (E (m + 1)) L] [IsManifold (𝓡 (m + 1)) ∞ L]
    [ChartedSpace (E (m + 2)) M] [IsManifold (𝓡 (m + 2)) ∞ M]
    (g : RiemannianMetric (m + 2) M) (h : RiemannianMetric (m + 1) L)
    {f : L → M} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : TangentSpace (𝓡 (m + 2)) (f x))
    (hNT : ∀ w, g.inner (f x) N
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f x w) = 0) :
    let R := bxi g h hf x d7;
    ∀ a, R.gE.inner
        (a6i (m := m + 1) (n := m + 2) f x
          (extChartAt (𝓡 (m + 1)) x x))
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
          (extChartAt (𝓡 (m + 2)) (f x)) (f x) N)
      (fderiv ℝ (a6i (m := m + 1) (n := m + 2) f x)
          (extChartAt (𝓡 (m + 1)) x x) a) = 0 := by
  dsimp only
  intro a
  let R := bxi g h hf x d7
  let c := extChartAt (𝓡 (m + 1)) x
  let d := extChartAt (𝓡 (m + 2)) (f x)
  let F := a6i (m := m + 1) (n := m + 2) f x
  let y := c x
  have hp : c.symm y = x := c.left_inv (mem_extChartAt_source x)
  have hFy : F y = d (f x) := by
    change d (f (c.symm (c x))) = d (f x)
    rw [hp]
  have hc : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have emQ := gkA hf x
  have hFd : DifferentiableAt ℝ
      (a6i (m := m + 1) (n := m + 2) f x)
      (extChartAt (𝓡 (m + 1)) x x) :=
    emQ.self_of_nhds.differentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 2)) F y :=
    mdifferentiableAt_iff_differentiableAt.mpr
      (by simpa only [F, y, c] using hFd)
  have hfc : ∀ᶠ z in 𝓝 y, f (c.symm z) ∈ d.source := by
    apply (hf.continuous.continuousAt.comp hc.continuousAt).eventually
    simpa [hp, d] using (isOpen_extChartAt_source (I := 𝓡 (m + 2)) (f x)).mem_nhds
      (mem_extChartAt_source (f x))
  have hcomm : (d.symm ∘ F) =ᶠ[𝓝 y] (f ∘ c.symm) := by
    filter_upwards [hfc] with z hz
    exact d.left_inv hz
  have hd : MDifferentiableAt (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) := by
    have hyd : F y ∈ d.target := d.map_source (hfc.self_of_nhds)
    exact (contMDiffWithinAt_extChartAt_symm_target (n := ∞) (f x) hyd).contMDiffAt
      (extChartAt_target_mem_nhds' hyd) |>.mdifferentiableAt (by simp)
  have hc' : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) c.symm y := hc.mdifferentiableAt (by simp)
  have he := hcomm.mfderiv_eq (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 2))
  rw [mfderiv_comp y hd hF, mfderiv_comp y
    (hf.contMDiffAt.mdifferentiableAt (by simp)) hc'] at he
  have he' := congrArg (fun A => A a) he
  change mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) F y a) =
    mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f (c.symm y)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c.symm y a) at he'
  rw [mfderiv_eq_fderiv] at he'
  have he'' : mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (d (f x))
        (fderiv ℝ F y a) =
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f (c.symm y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c.symm y a) := by
    rw [← hFy]
    exact he'
  have fCZ := R.a8A.self_of_nhds
  have emR : mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (d (f x))
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d (f x) N) = N := by
    simpa only [d] using g6j (x := f x) N
  have hpD : d.symm (d (f x)) = f x :=
    d.left_inv (mem_extChartAt_source (f x))
  change R.gE.inner (F y)
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d (f x) N)
      (fderiv ℝ F y a) = 0
  rw [hFy, fCZ]
  change g.inner (d.symm (d (f x)))
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (d (f x))
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d (f x) N))
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (d (f x))
        (fderiv ℝ F y a)) = 0
  rw [he'', emR, hpD, hp]
  exact hNT _
theorem syJ
    {m : ℕ} {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
    [ChartedSpace (E (m + 1)) L] [IsManifold (𝓡 (m + 1)) ∞ L]
    [ChartedSpace (E (m + 2)) M] [IsManifold (𝓡 (m + 2)) ∞ M]
    (g : RiemannianMetric (m + 2) M)
    (h : RiemannianMetric (m + 1) L)
    (Dg : aO g) (Dh : aO h)
    {f : L → M} (hf : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : TangentSpace (𝓡 (m + 2)) (f x))
    (hN : g.inner (f x) N N = 1)
    (hNT : ∀ w, g.inner (f x) N
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f x w) = 0)
    (K β : ℝ) (hβ : 0 ≤ β)
    (aEL : ∀ a b, g.inner (f x) a a = 1 → g.inner (f x) b b = 1 →
      g.inner (f x) a b = 0 → -K ≤ Dg.oH (f x) a b)
    (j4 : ∀ κ, Module.End.HasEigenvalue
      (eHx g h hf x d7 N) κ → κ ≤ β)
    (u v : E (m + 1))
    (hu : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u u) = 1)
    (hv : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) v v) = 1)
    (huv : (let R := bxi g h hf x d7
      R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u v) = 0) :
    let R := bxi g h hf x d7;
    -K - (bRO ((eHx g h hf x d7 N).trace ℝ
      (TangentSpace (𝓡 (m + 1)) x)) + ((m + 1 : ℕ) : ℝ) * β) * β ≤
      Dh.oH
        ((extChartAt (𝓡 (m + 1)) x).symm
          ((extChartAt (𝓡 (m + 1)) x) x))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (extChartAt (𝓡 (m + 1)) x).symm
          ((extChartAt (𝓡 (m + 1)) x) x) u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
          (extChartAt (𝓡 (m + 1)) x).symm
          ((extChartAt (𝓡 (m + 1)) x) x) v) := by
  let R := bxi g h hf x d7
  let bnY := mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
    (extChartAt (𝓡 (m + 2)) (f x)) (f x) N
  have hFy : a6i (m := m + 1) (n := m + 2) f x
      (extChartAt (𝓡 (m + 1)) x x) =
      extChartAt (𝓡 (m + 2)) (f x) (f x) := by
    unfold a6i
    rw [(extChartAt (𝓡 (m + 1)) x).left_inv (mem_extChartAt_source x)]
  have fCx := nMC g h hf x d7 N hN
  have fCy := nMD g h hf x d7 N hNT
  have syK : let R := bxi g h hf x d7
      ∀ a b, R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) a a = 1 →
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) b b = 1 →
      R.gE.inner (a6i (m := m + 1) (n := m + 2) f x
        (extChartAt (𝓡 (m + 1)) x x)) a b = 0 →
      -K ≤ R.D.oH
        (a6i (m := m + 1) (n := m + 2) f x
          (extChartAt (𝓡 (m + 1)) x x)) a b := by
    dsimp only
    intro a b ha hb hab
    have ha' : R.gE.inner (extChartAt (𝓡 (m + 2)) (f x) (f x)) a a = 1 := by
      rw [← hFy]
      exact ha
    have hb' : R.gE.inner (extChartAt (𝓡 (m + 2)) (f x) (f x)) b b = 1 := by
      rw [← hFy]
      exact hb
    have hab' : R.gE.inner (extChartAt (𝓡 (m + 2)) (f x) (f x)) a b = 0 := by
      rw [← hFy]
      exact hab
    rw [hFy]
    exact syI g Dg R.gE R.D (f x)
      R.a8A K aEL a b ha' hb' hab'
  have hbound := syL
    g h Dh hf x d7 N bnY fCx fCy rfl K β hβ
      syK j4 u v hu hv huv
  simpa [R, bnY] using hbound
theorem syM
    {m : ℕ} {L M : Type*} [Qc L] [Qc M]
    [Qd (Qa ℝ (Fin (m + 1))) L]
    [Qe (𝓡 (m + 1)) ∞ L]
    [Qd (Qa ℝ (Fin (m + 2))) M]
    [Qe (𝓡 (m + 2)) ∞ M]
    (g : RiemannianMetric (m + 2) M)
    (h : RiemannianMetric (m + 1) L)
    (Dg : aO g) (Dh : aO h)
    {f : L → M} (hf : Qf (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : Qb (𝓡 (m + 2)) (f x))
    (hN : g.inner (f x) N N = 1)
    (hNT : ∀ w, g.inner (f x) N
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f x w) = 0)
    (K β : ℝ) (hβ : 0 ≤ β)
    (aEL : ∀ a b, g.inner (f x) a a = 1 → g.inner (f x) b b = 1 →
      g.inner (f x) a b = 0 → -K ≤ Dg.oH (f x) a b)
    (j4 : ∀ κ, Module.End.HasEigenvalue
      (eHx g h hf x d7 N) κ → κ ≤ β)
    (u v : Qb (𝓡 (m + 1)) x)
    (hu : h.inner x u u = 1) (hv : h.inner x v v = 1)
    (huv : h.inner x u v = 0) :
    -K - (bRO ((eHx g h hf x d7 N).trace ℝ
      (Qb (𝓡 (m + 1)) x)) + ((m + 1 : ℕ) : ℝ) * β) * β ≤
      Dh.oH x u v := by
  let R := bxi g h hf x d7
  have hcu : R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u u = 1 :=
    (jfm h R.hE x R.gkB u u).trans hu
  have hcv : R.hE.inner (extChartAt (𝓡 (m + 1)) x x) v v = 1 :=
    (jfm h R.hE x R.gkB v v).trans hv
  have hcuv : R.hE.inner (extChartAt (𝓡 (m + 1)) x x) u v = 0 :=
    (jfm h R.hE x R.gkB u v).trans huv
  have hb := syJ g h Dg Dh hf x d7
    N hN hNT K β hβ aEL j4 u v hcu hcv hcuv
  rw [emP, emP,
    (extChartAt (𝓡 (m + 1)) x).left_inv (mem_extChartAt_source x)] at hb
  exact hb
theorem su5
    {m : ℕ} {L M : Type*} [Qc L] [Qc M]
    [Qd (Qa ℝ (Fin (m + 1))) L]
    [Qe (𝓡 (m + 1)) ∞ L]
    [Qd (Qa ℝ (Fin (m + 2))) M]
    [Qe (𝓡 (m + 2)) ∞ M]
    (g : RiemannianMetric (m + 2) M)
    (h : RiemannianMetric (m + 1) L)
    (Dg : aO g) (Dh : aO h)
    {f : L → M} (hf : Qf (𝓡 (m + 1)) (𝓡 (m + 2)) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b,
      h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f p b))
    (N : Qb (𝓡 (m + 2)) (f x))
    (hN : g.inner (f x) N N = 1)
    (hNT : ∀ w, g.inner (f x) N
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f x w) = 0)
    (K β : ℝ) (hβ : 0 ≤ β)
    (aEL : ∀ a b, g.inner (f x) a a = 1 → g.inner (f x) b b = 1 →
      g.inner (f x) a b = 0 → -K ≤ Dg.oH (f x) a b)
    (j4 : ∀ κ, Module.End.HasEigenvalue
      (kGu g h hf x d7 N) κ → κ ≤ β)
    (u v : Qb (𝓡 (m + 1)) x)
    (hu : h.inner x u u = 1) (hv : h.inner x v v = 1)
    (huv : h.inner x u v = 0) :
    -K - (bRO ((kGu g h hf x d7 N).trace ℝ
      (Qb (𝓡 (m + 1)) x)) + ((m + 1 : ℕ) : ℝ) * β) * β ≤
      Dh.oH x u v := by
  have syN : g.inner (f x) (-N) (-N) = 1 := by
    simpa only [map_neg, neg_apply, neg_neg] using hN
  have syO : ∀ w, g.inner (f x) (-N)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) f x w) = 0 := by
    intro w
    simp only [map_neg, neg_apply, hNT w, neg_zero]
  exact syM g h Dg Dh hf x d7
    (-N) syN syO K β hβ aEL j4 u v hu hv huv
end Poincare.Geometry.avP.aIX
end
end
section
open Set Filter Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
private theorem svL
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {X : (x : M) → Qb (𝓡 n) x} {U : Set M} (hU : IsOpen U)
    (hX : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) U)
    {α β : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hαU : ∀ t ∈ Ioo a b, α t ∈ U)
    (hα : IsMIntegralCurveOn (I := 𝓡 n) α X (Ioo a b))
    (hβ : IsMIntegralCurveOn (I := 𝓡 n) β X (Ioo a b))
    (oC : α t₀ = β t₀) : EqOn α β (Ioo a b) := by
  let S := {t | α t = β t} ∩ Ioo a b
  suffices hsub : Ioo a b ⊆ S from fun t ht => (hsub ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := S) _
    ⟨t₀, ⟨ht₀, ⟨oC, ht₀⟩⟩⟩
  · dsimp only [S]
    rw [inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      exact (hα.continuousWithinAt ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      exact (hβ.continuousWithinAt ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hmem := Ioo_mem_nhds ht.2.1 ht.2.2
    have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hX.contMDiffAt (hU.mem_nhds (hαU t ht.2)))
      (hα.isMIntegralCurveAt hmem) (hβ.isMIntegralCurveAt hmem) ht.1
    exact (heq.and hmem).mono (fun _ hs => hs)
private theorem svM
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (D.aBx f)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x
  have hgn : D.gradient f x ≠ 0 := by
    exact fun hz => hreg x ((g.dw2 f x).mp hz)
  have hp : g.inner x (D.gradient f x) (D.gradient f x) ≠ 0 :=
    ne_of_gt (g.pos x _ hgn)
  have oR := D.aH7 (hf.contMDiffAt (x := x))
  have hpair : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x :=
    oR.inner_bundle oR
  exact ((contDiffAt_inv ℝ hp).contMDiffAt.comp x hpair).smul_section oR
private theorem svN
    {A : ℝ → ℝ} (hAi : Integrable A) (hA : ∀ s, 0 ≤ A s)
    {B C V t T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    (hbound : ∀ s ∈ Icc (t - T) t, B ≤ C * A s)
    (z9 : (∫ s, A s) ≤ V) : B ≤ C / T * V := by
  have hI : volume.real (Icc (t - T) t) = T := by
    simpa using hT.le
  have hBi : IntegrableOn (fun _ : ℝ => B) (Icc (t - T) t) :=
    integrableOn_const (hs := isCompact_Icc.measure_ne_top)
  have hCB : B * T ≤ C * ∫ s in Icc (t - T) t, A s := by
    calc
      _ = ∫ s in Icc (t - T) t, B := by simp [hI, mul_comm]
      _ ≤ ∫ s in Icc (t - T) t, C * A s :=
        integral_mono_ae hBi (hAi.integrableOn.const_mul C)
          (ae_restrict_of_forall_mem isClosed_Icc.measurableSet hbound)
      _ = _ := integral_const_mul C _
  have hsub : (∫ s in Icc (t - T) t, A s) ≤ V :=
    (setIntegral_le_integral hAi (Eventually.of_forall hA)).trans z9
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hT).mpr
  have hmul := mul_le_mul_of_nonneg_left hsub hC
  exact hCB.trans hmul
private theorem svO
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) {x y : M}
    (v : Qb (𝓡 n) x) (w : Qb (𝓡 n) y) (a : ℝ)
    (h : g.inner y w w ≤ g.inner x v v * Real.exp (2 * a)) :
    g.cV y w ≤ Real.exp a * g.cV x v := by
  change Real.sqrt (g.inner y w w) ≤ Real.exp a * Real.sqrt (g.inner x v v)
  calc
    _ ≤ Real.sqrt (g.inner x v v * Real.exp (2 * a)) := Real.sqrt_le_sqrt h
    _ = _ := by
      have hn : 0 ≤ g.inner x v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (g.pos x v hv).le
      rw [Real.sqrt_mul hn, two_mul, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos a).le, mul_comm]
private theorem svP
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qg M] [Ql M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    (g : PoincareMT.RiemannianMetric (n + 1) M)
    {f : M → ℝ} (hf : Qf (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x ∈ (⊤ : Opens M), mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {Q : M → M} {V K J : Set M} (hV : IsOpen V) (hK : Qi K)
    (hJ : Qi J) (hKV : K ⊆ V)
    (hQ : Qh (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Q V)
    {a b C : ℝ} (hC : 0 < C)
    (oW : ∀ x ∈ V, f x = a → f (Q x) = b)
    (hcover : ∀ x ∈ J, f x = b → ∃ y ∈ K, f y = a ∧ Q y = x)
    (hbound : ∀ x ∈ V, f x = a → ∀ v : Qb (𝓡 (n + 1)) x,
      mvfderiv (𝓡 (n + 1)) f x v = 0 →
        g.cV (Q x) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Q x v) ≤
          C * g.cV x v) :
    (g.awL hf ⊤ hreg b).real {z | aai f ⊤ b z ∈ J} ≤
      C ^ n * (g.awL hf ⊤ hreg a).real
        {z | aai f ⊤ a z ∈ K} := by
  classical
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf ⊤ hreg n a
  let := alx hf ⊤ hreg n a
  let := ahu hf ⊤ hreg n b
  let := alx hf ⊤ hreg n b
  let ckd := aai f ⊤ a
  let buR := aai f ⊤ b
  let s : Set (akZ f ⊤ a) := ckd ⁻¹' K
  let j : Set (akZ f ⊤ b) := buR ⁻¹' J
  have hcompact (c : ℝ) {E : Set M} (hE : Qi E) :
      Qi (aai f ⊤ c ⁻¹' E) := by
    apply (bHy f ⊤ c).isCompact_iff.mpr
    rw [image_preimage_eq_inter_range, emw]
    simpa using hE.inter_right (isClosed_singleton.preimage hf.continuous)
  have hs : Qi s := hcompact a hK
  have hj : Qi j := hcompact b hJ
  rcases j.eq_empty_or_nonempty with hj0 | cF6
  · change (g.awL hf ⊤ hreg b).real j ≤ _
    rw [hj0]
    simp only [measureReal_empty]
    exact mul_nonneg (pow_nonneg hC.le _) ENNReal.toReal_nonneg
  obtain ⟨z0, hz0⟩ := cF6
  let W : Set (akZ f ⊤ a) := ckd ⁻¹' V
  have hW : IsOpen W := hV.preimage (bHy f ⊤ a).continuous
  have hsW : s ⊆ W := fun x hx => hKV hx
  let F : akZ f ⊤ a → akZ f ⊤ b := fun x =>
    if hx : x ∈ W then ⟨⟨Q (ckd x), mem_univ _⟩, oW _ hx x.2⟩ else z0
  have heq : EqOn (buR ∘ F) (Q ∘ ckd) W := by
    intro x hx
    simp only [F, dif_pos hx, Function.comp_apply, buR, aai]
  have je0 : Qf (𝓡 n) (𝓡 (n + 1)) ∞ ckd :=
    aTb hf ⊤ hreg n a
  have hFs : Qh (𝓡 n) (𝓡 (n + 1)) ∞ (buR ∘ F) W :=
    (hQ.comp je0.contMDiffOn (fun _ hx => hx)).congr heq
  have hFb : ∀ x ∈ W, ∀ v : Qb (𝓡 n) x,
      g.cV (buR (F x)) (mfderiv (𝓡 n) (𝓡 (n + 1)) (buR ∘ F) x v) ≤
        C * g.cV (ckd x) (mfderiv (𝓡 n) (𝓡 (n + 1)) ckd x v) := by
    intro x hx v
    have ae3 : buR ∘ F =ᶠ[𝓝 x] Q ∘ ckd :=
      eventually_nhds_iff.mpr ⟨W, heq, hW, hx⟩
    have cye : buR (F x) = Q (ckd x) := heq hx
    rw [cye, ae3.mfderiv_eq, mfderiv_comp x
      ((hQ.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp))
      (je0.mdifferentiable (by simp) x)]
    apply hbound _ hx x.2
    have hrange := e8w hf ⊤ hreg n a x
    have hm : (mfderiv (𝓡 n) (𝓡 (n + 1)) ckd x) v ∈
        (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (ckd x)).ker := by
      rw [← hrange]
      exact ⟨v, rfl⟩
    exact hm
  have hle := g.svQ
    hf ⊤ hreg ⊤ hreg a b F hW hs hsW hC hFs hFb
  have hsub : j ⊆ F '' s := by
    intro z hz
    obtain ⟨y, hyK, hyf, hyQ⟩ := hcover (buR z) hz z.2
    let yL : akZ f ⊤ a := ⟨⟨y, mem_univ _⟩, hyf⟩
    have hyW : yL ∈ W := hKV hyK
    refine ⟨yL, hyK, ?_⟩
    apply (bHy f ⊤ b).injective
    exact (heq hyW).trans hyQ
  have hfinite : g.awL hf ⊤ hreg a s ≠ ⊤ :=
    by
      change (g.arI hf ⊤ hreg a).e6 s ≠ ⊤
      exact hs.measure_ne_top
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfinite)
    ((measure_mono hsub).trans hle)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC.le] at hreal
  exact hreal
theorem PoincareMT.RiemannianMetric.svR
    {d k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((d + 1) + k))) M]
    [IsManifold (𝓡 ((d + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((d + 1) + k) M)
    (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : M) {l H r R T : ℝ}
    (hl : 0 < l) (hH : 0 ≤ H) (hr : 0 ≤ r) (hT : 0 < T)
    (aMU : r + 2 * T / l ≤ R)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal R → y ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
      (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := d + 1) hf U hreg c
    letI := akU (m := d + 1) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    let DL := gL.abj
    let φL := φ ∘ incl
    let hφL := hφ.comp (aF1 (m := d + 1) hf U hreg c)
    (∀ y : afj f U c,
      l ≤ gL.cV y (DL.gradient φL y) ∧
      gL.cV y (DL.gradient φL y) ≤ 1) →
    (∀ y : afj f U c, ∀ v : TangentSpace (𝓡 (d + 1)) y,
      mvfderiv (𝓡 (d + 1)) φL y v = 0 →
        DL.k8 φL y v v ≤ H * gL.inner y v v) →
    ∃ eHl : ∀ y ∈ (⊤ : Opens (afj f U c)),
        mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ) φL y ≠ 0,
      ∀ t : ℝ,
        (gL.awL hφL ⊤ eHl t).real
          {z | g.edist p (incl (aai φL ⊤ t z)) ≤ ENNReal.ofReal r} ≤
        Real.exp ((d : ℝ) * H * T / l ^ 2) / T *
          gL.e6.real
            {y | g.edist p (incl y) ≤ ENNReal.ofReal (r + T / l)} := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
      (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := d + 1) hf U hreg c
  let := akU (m := d + 1) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  let DL := gL.abj
  let φL := φ ∘ incl
  let hφL := hφ.comp (aF1 (m := d + 1) hf U hreg c)
  dsimp only
  intro oR agQ
  have eHl : ∀ y ∈ (⊤ : Opens (afj f U c)),
      mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ) φL y ≠ 0 := by
    intro y hy hz
    have aLD := (gL.dw2 φL y).mpr hz
    have hn : gL.cV y (DL.gradient φL y) = 0 := by
      change gL.cV y (gL.gradient φL y) = 0
      simp only [aLD, PoincareMT.RiemannianMetric.cV, map_zero, Real.sqrt_zero]
    linarith [(oR y).1]
  let K : Set (afj f U c) :=
    {y | g.edist p (incl y) ≤ ENNReal.ofReal (r + T / l)}
  let J : Set (afj f U c) :=
    {y | g.edist p (incl y) ≤ ENNReal.ofReal r}
  rw [mul_div_assoc] at aMU
  have gla : 0 ≤ T / l := div_nonneg hT.le hl.le
  have hrR : r ≤ R := by linarith
  have svS : r + T / l ≤ R := by linarith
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
  have hK : IsCompact K := hcompact (r + T / l) svS
  have hJ : IsCompact J := hcompact r hrR
  obtain ⟨V, δ, Φ, hV, hKV, hδ, hΦ, oC, amZ, an1, b8U⟩ :=
    g.svT hc hf hφ U hreg c p
      hl hH (add_nonneg hr gla) hT.le
      (show r + T / l + T / l ≤ R by linarith)
      hball (fun y => (oR y).1) agQ
  refine ⟨eHl, ?_⟩
  intro t
  have hX := (svM DL hφL
    (fun y => eHl y (mem_univ _))).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hcover (s : ℝ) (hs : s ∈ Icc (t - T) t) :
      ∀ x ∈ J, φL x = t → ∃ y ∈ K, φL y = s ∧ Φ (t - s, y) = x := by
    intro x hx bEx
    have hτ : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hτT : t - s ≤ T := by linarith [hs.1]
    have svU : r + (t - s) / l ≤ R := by
      linarith [div_le_div_of_nonneg_right hτT hl.le]
    obtain ⟨ε, γ, hε, hγ, j6, svV, svW⟩ :=
      g.svX hc hf hφ U hreg c p
        hl hH hr hτ svU hball (fun y => (oR y).1) agQ x hx
    have hzero : (0 : ℝ) ∈ Icc 0 (t - s) := ⟨le_rfl, hτ⟩
    have hstart := svW 0 hzero
    have hyK : γ 0 ∈ K := by
      exact hstart.2.2.trans (ENNReal.ofReal_le_ofReal (by
        simp only [sub_zero]
        linarith [div_le_div_of_nonneg_right hτT hl.le]))
    have hys : φL (γ 0) = s := by
      have hval : φL (γ 0) = φL x - (t - s) + 0 := hstart.1
      rw [bEx] at hval
      linarith
    let η := min δ ε
    have hη : 0 < η := lt_min hδ hε
    have svY : Ioo (-η) (t - s + η) ⊆ Ioo (-δ) (T + δ) := by
      intro z hz
      constructor <;> linarith [hz.1, hz.2, min_le_left δ ε]
    have svZ : Ioo (-η) (t - s + η) ⊆ Ioo (-ε) (t - s + ε) := by
      intro z hz
      constructor <;> linarith [hz.1, hz.2, min_le_right δ ε]
    have heq := svL isOpen_univ hX.contMDiffOn
      (show (0 : ℝ) ∈ Ioo (-η) (t - s + η) by constructor <;> linarith)
      (fun _ _ => mem_univ _)
      ((amZ (γ 0) (hKV hyK)).mono svY) (svV.mono svZ)
      (oC (γ 0) (hKV hyK))
    refine ⟨γ 0, hyK, hys, ?_⟩
    exact (heq (show t - s ∈ Ioo (-η) (t - s + η) by constructor <;> linarith)).trans j6
  let A : ℝ → ℝ := fun s => (gL.awL hφL ⊤ eHl s).real
    {z | aai φL ⊤ s z ∈ K}
  let B : ℝ := (gL.awL hφL ⊤ eHl t).real
    {z | aai φL ⊤ t z ∈ J}
  obtain ⟨hAi, g6U⟩ := gL.sv0 hφL ⊤ eHl hK (subset_univ _)
  have al5 : ∀ s ∈ Icc (t - T) t,
      B ≤ Real.exp ((d : ℝ) * H * T / l ^ 2) * A s := by
    intro s hs
    have hτ : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have sv1 : t - s ∈ Ioo (-δ) (T + δ) := by
      constructor <;> linarith [hτ.1, hτ.2]
    have hQ : ContMDiffOn (𝓡 (d + 1)) (𝓡 (d + 1)) ∞
        (fun y => Φ (t - s, y)) V := by
      intro y hy
      exact ((hΦ.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨sv1, hy⟩)).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
    have hbound : ∀ y ∈ V, φL y = s → ∀ v : TangentSpace (𝓡 (d + 1)) y,
        mvfderiv (𝓡 (d + 1)) φL y v = 0 →
        gL.cV (Φ (t - s, y))
            (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (fun z => Φ (t - s, z)) y v) ≤
          Real.exp ((H / l ^ 2) * T) * gL.cV y v := by
      intro y hy _ v hv
      have hvb := svO gL v
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (fun z => Φ (t - s, z)) y v)
        ((H / l ^ 2) * (t - s)) (by
          have he := (an1 y hy (t - s) hτ).2.2 v hv
          change gL.inner (Φ (t - s, y)) _ _ ≤
            gL.inner y v v * Real.exp (2 * (H / l ^ 2) * (t - s)) at he
          convert he using 1
          congr 2
          ring)
      apply hvb.trans
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2
        (div_nonneg hH (sq_nonneg l)))
    have hb := svP gL hφL eHl hV hK hJ hKV hQ
      (Real.exp_pos ((H / l ^ 2) * T))
      (fun y hy hys => by
        have hval : φL (Φ (t - s, y)) = φL y + (t - s) := (an1 y hy _ hτ).1
        change φL y = s at hys
        change φL (Φ (t - s, y)) = t
        rw [hys] at hval
        linarith)
      (hcover s hs) hbound
    have hexp : Real.exp ((H / l ^ 2) * T) ^ d =
        Real.exp ((d : ℝ) * H * T / l ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp] at hb
    exact hb
  have z9 : (∫ s, A s) ≤ gL.e6.real K := by
    rw [← g6U]
    calc
      _ ≤ ∫ y in K, (1 : ℝ) ∂gL.e6 := by
        apply integral_mono_ae
          (ContinuousOn.integrableOn_compact hK
            (gL.cqP hφL).continuousOn)
          (integrableOn_const (hs := hK.measure_ne_top))
        exact ae_restrict_of_forall_mem hK.measurableSet (fun y _ => (oR y).2)
      _ = _ := by simp
  exact svN hAi (fun _ => ENNReal.toReal_nonneg)
    (Real.exp_pos _).le hT al5 z9
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
theorem su2 [T2Space M]
    (D : aO g) (f : M → ℝ) (x : M)
    (hx : 0 < D.aiZ f x) (K : ℝ) (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace (𝓡 (n + 1)) x,
      -K ≤ D.oH x v w) :
    let L := D.aF x -
      2 * D.e4 x (D.aGW f x) (D.aGW f x) +
      D.cFX f x
    max 0 (D.aF x) ≤ 2 * max 0 L +
      2 * ((n + 1 : ℕ) : ℝ) ^ 2 * K - 2 * D.eHi f x := by
  have m5 := D.nNP x K hK hsec
    (D.aGW f x) (D.suT f x hx)
  have hR := D.g6o x K hsec
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnK : 0 ≤ (n : ℝ) * K := mul_nonneg hn hK
  dsimp only
  simp only [Nat.cast_add, Nat.cast_one] at hR ⊢
  have hL := le_max_right 0 (D.aF x -
    2 * D.e4 x (D.aGW f x) (D.aGW f x) +
    D.cFX f x)
  unfold eHi
  apply max_le <;> nlinarith
variable [Qg M] [Ql M] [T3Space M]
theorem su3 (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (hab : a < b) (hc : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x ∈ f ⁻¹' Icc a b,
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {K : M → ℝ} (hKc : ContinuousOn K (f ⁻¹' Icc a b))
    (hK : ∀ x ∈ f ⁻¹' Icc a b, 0 ≤ K x)
    (hsec : ∀ x ∈ f ⁻¹' Icc a b, ∀ v w : TangentSpace (𝓡 (n + 1)) x,
      -K x ≤ D.oH x v w) :
    let U := g.ahS hf
    let L := fun x => D.aF x -
      2 * D.e4 x (D.aGW f x) (D.aGW f x) +
      D.cFX f x
    (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
      2 * (∫ x in f ⁻¹' Icc a b, max 0 (L x) ∂g.e6) +
      2 * ((n + 1 : ℕ) : ℝ) ^ 2 * (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
      2 * (∫ z, D.a3M f (aai f U a z)
        ∂g.awL hf U (g.atu hf) a) -
      2 * (∫ z, D.a3M f (aai f U b z)
        ∂g.awL hf U (g.atu hf) b) := by
  let L := fun x => D.aF x -
    2 * D.e4 x (D.aGW f x) (D.aGW f x) +
    D.cFX f x
  have hq : f ⁻¹' Icc a b ⊆ {x | 0 < D.aiZ f x} := by
    intro x hx
    have hr := (g.cx4 hf x).mpr (hreg x hx)
    change 0 < Real.sqrt (D.aiZ f x) at hr
    exact Real.sqrt_pos.mp hr
  have hLc : ContinuousOn L (f ⁻¹' Icc a b) :=
    (D.ayr.continuousOn.sub
      ((D.g6I hf).mono hq |>.const_mul 2)).add
      ((D.jeQ hf).mono hq)
  have hLi : IntegrableOn (fun x => max 0 (L x)) (f ⁻¹' Icc a b) g.e6 :=
    (show ContinuousOn (fun x => max 0 (L x)) (f ⁻¹' Icc a b) from
      fun x hx => continuousWithinAt_const.max (hLc x hx)).integrableOn_compact hc
  have hRi : IntegrableOn (fun x => max 0 (D.aF x))
      (f ⁻¹' Icc a b) g.e6 :=
    (continuous_const.max D.ayr).continuousOn.integrableOn_compact hc
  have hBi : IntegrableOn (D.eHi f) (f ⁻¹' Icc a b) g.e6 :=
    ((D.kG8 hf).mono hq).integrableOn_compact hc
  have hKi := hKc.integrableOn_compact (μ := g.e6) hc
  have hle := setIntegral_mono_on hRi
    (((hLi.const_mul 2).add (hKi.const_mul (2 * ((n + 1 : ℕ) : ℝ) ^ 2))).sub
      (hBi.const_mul 2)) (isClosed_Icc.preimage hf.continuous).measurableSet
    (fun x hx => D.su2 f x (hq hx) (K x)
      (hK x hx) (hsec x hx))
  change (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
    ∫ x in f ⁻¹' Icc a b, (2 * max 0 (L x) +
      2 * ((n + 1 : ℕ) : ℝ) ^ 2 * K x) - 2 * D.eHi f x
      ∂g.e6 at hle
  rw [integral_sub (f := fun x => 2 * max 0 (L x) +
      2 * ((n + 1 : ℕ) : ℝ) ^ 2 * K x) ((hLi.const_mul 2).add
      (hKi.const_mul (2 * ((n + 1 : ℕ) : ℝ) ^ 2))) (hBi.const_mul 2),
    integral_add (hLi.const_mul 2) (hKi.const_mul (2 * ((n + 1 : ℕ) : ℝ) ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    D.su4 hf hab hc hreg] at hle
  dsimp only at hle ⊢
  dsimp only [L] at hle
  linarith only [hle]
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
  {circumference : ℝ} (P : oY.ac5 F circumference)
theorem otM (t : ℝ) (x y : P.charts.Point) :
    (F.metric t).edist x.1 y.1 ≤
      ENNReal.ofReal 1 * (P.flow.metric t).edist x y := by
  let := P.charts.chartedSpace
  let hfst : Qf (𝓡 (n + 1)) (𝓡 n) 1
      (Prod.fst : P.charts.Point → M) :=
    (contMDiff_fst.comp P.charts.aI7).of_le (by simp)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨(P.flow.metric t).toRiemannianMetric⟩
  apply RiemannianMetric.d36
    (P.flow.metric t) (F.metric t) hfst (by norm_num)
  intro q v
  rw [← P.charts.bmo]
  unfold RiemannianMetric.cV
  rw [P.ahN]
  simp only [one_mul]
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right
    ((P.circle.abN.toRiemannianMetric.toCore q.2).re_inner_nonneg _)
theorem uc4
    (t : ℝ) (c0 c1 : ℝ → P.charts.Point)
    (A : agw (P.flow.metric t) c0 c1)
    (aeW : IntegrableOn
      (abV (F.metric t) (fun z => (A.map z).1))
      pJ volume) :
    0 ≤ A.area ∧
      ∃ B : agw (F.metric t) (fun x => (c0 x).1) (fun x => (c1 x).1),
        B.map = (fun z => (A.map z).1) ∧
        B.area = fec P t A ∧
        0 ≤ B.area ∧ B.area ≤ A.area := by
  let := P.charts.chartedSpace
  let hfst : Qf (𝓡 (n + 1)) (𝓡 n) 1
      (Prod.fst : P.charts.Point → M) :=
    (contMDiff_fst.comp P.charts.aI7).of_le (by simp)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨(P.flow.metric t).toRiemannianMetric⟩
  have hdom : MeasurableSet pJ := by
    change MeasurableSet {p : aW |
      0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}
    measurability
  have zO : ∀ x y : pJ,
      (F.metric t).edist ((A.map x).1) ((A.map y).1) ≤
        ENNReal.ofReal A.axD *
          ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    calc
      (F.metric t).edist ((A.map x).1) ((A.map y).1) ≤
          ENNReal.ofReal 1 * (P.flow.metric t).edist (A.map x) (A.map y) :=
        otM P t (A.map x) (A.map y)
      _ ≤ ENNReal.ofReal 1 *
          (ENNReal.ofReal A.axD *
            ENNReal.ofReal ‖(x : aW) - y‖) :=
        by simpa using A.dme x y
      _ = ENNReal.ofReal A.axD *
          ENNReal.ofReal ‖(x : aW) - y‖ := by simp
  have car : ∀ᵐ z ∂volume,
      z ∈ pJ →
        Qs (𝓡 2) (𝓡 n) (fun w => (A.map w).1) z := by
    filter_upwards [A.beY] with z hz
    intro aVF
    exact (hfst.mdifferentiableAt (by simp)).comp z (hz aVF)
  have hA_nonneg : 0 ≤ A.area := by
    unfold agw.area cfH
    exact integral_nonneg (fun _ => ckn (P.flow.metric t) A.map _)
  let B : agw (F.metric t) (fun x => (c0 x).1) (fun x => (c1 x).1) :=
    { map := fun z => (A.map z).1
      d54 :=
        continuous_fst.continuousOn.comp A.d54
          (fun _ _ => mem_univ _)
      periodic := by
        intro x s
        exact congrArg Prod.fst (A.periodic x s)
      bFl := by
        intro x
        exact congrArg Prod.fst (A.bFl x)
      bLx := by
        intro x
        exact congrArg Prod.fst (A.bLx x)
      axD := A.axD
      aLK := A.aLK
      dme := zO
      beY := car
      a2y := aeW }
  have hpoint : ∀ᵐ z ∂volume.restrict pJ,
      abV (F.metric t) (fun w => (A.map w).1) z ≤
        abV (P.flow.metric t) A.map z := by
    filter_upwards [ae_restrict_mem hdom, ae_restrict_of_ae A.beY]
      with z aVF hz
    exact otL P t A.map z (hz aVF)
  have k6K : B.area ≤ A.area := by
    change (∫ z in pJ,
      abV (F.metric t) (fun w => (A.map w).1) z) ≤
      ∫ z in pJ, abV (P.flow.metric t) A.map z
    exact integral_mono_ae aeW A.a2y hpoint
  refine ⟨hA_nonneg, ⟨B, rfl, ?_, ?_, k6K⟩⟩
  · rfl
  · exact integral_nonneg (fun _ => ckn (F.metric t)
      (fun z => (A.map z).1) _)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qg M] [Ql M] [T3Space M]
private noncomputable abbrev bck (g : RiemannianMetric n M) : EMetricSpace M := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  exact EMetricSpace.ofRiemannianMetric (𝓡 n) M
private theorem yAm (H : b6A.{u})
    (g h : RiemannianMetric n M) (hgh : ∀ x y, g.edist x y ≤ h.edist x y) :
    m7 g ≤ m7 h := by
  let mg := bck g
  let mh := bck h
  have l5g : ∀ x y, @edist M mg.toEDist x y = g.edist x y :=
    H.fkA n M g
  have yAn : ∀ x y, @edist M mh.toEDist x y = h.edist x y :=
    H.fkA n M h
  have zO : @LipschitzWith M M mh.toPseudoEMetricSpace mg.toPseudoEMetricSpace 1 id := by
    intro x y
    simpa only [id_eq, l5g, yAn, ENNReal.coe_one, one_mul] using hgh x y
  intro A
  have aE4 := @LipschitzWith.hausdorffMeasure_image_le M M mh mg
    inferInstance inferInstance inferInstance inferInstance 1 id zO (n : ℝ)
    (Nat.cast_nonneg n) A
  simp only [image_id, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at aE4
  exact mul_le_mul' le_rfl aE4
instance afnG [SecondCountableTopology M]
    (g : RiemannianMetric n M) : SigmaFinite (m7 g) := by
  rw [auP]
  infer_instance
instance afnH (g : RiemannianMetric n M) :
    (m7 g).IsOpenPosMeasure := by
  rw [auP]
  infer_instance
variable [T2Space M] [SecondCountableTopology M] [Qv M]
namespace agf
theorem yAo {K : oz n M}
    (P : agf K) (τ : ℝ) (hτ : 0 ≤ τ) :
    m7 (K.flow.metric 0) ≤
      m7 (K.flow.metric (0 - τ)) := by
  obtain ⟨C⟩ := P.structural
  apply yAm P.cY1
  exact (C.structural M K).fph (0 - τ) 0 (by linarith) le_rfl
theorem mcJ {K : oz n M}
    (P : agf K) {R : ℝ} {p : M}
    (D : fpl K.flow 0 R p) :
    ∀ᵐ q ∂m7 (K.flow.metric 0),
      ∀ᵐ τ ∂volume.restrict (Ioo 0 R), (q, τ) ∈ D.ahS := by
  have c9q : ∀ᵐ τ ∂volume.restrict (Ioo 0 R),
      ∀ᵐ q ∂m7 (K.flow.metric 0), (q, τ) ∈ D.ahS := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [ae_iff]
    exact le_antisymm
      (((P.yAo τ hτ.1.le) {q | (q, τ) ∉ D.ahS}).trans_eq
        (D.iCj τ hτ.1 hτ.2)) bot_le
  exact (Measure.ae_ae_comm (p := fun q τ => (q, τ) ∈ D.ahS)
    D.ahS_open.measurableSet).mpr c9q
end agf
end PoincareMT
end
section
noncomputable section
open Set Filter PoincareMT
open Poincare.Geometry.Riemannian.e9P.Gradient.Flow
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem yHM
    (D : aO g) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {U : Set M} (hU : IsOpen U) {l H a b : ℝ}
    (hl : 0 < l) (hH : 0 ≤ H) (hab : a ≤ b)
    (oR : ∀ x ∈ U, l ≤ g.cV x (D.gradient f x))
    (agQ : ∀ x ∈ U, ∀ v : Qb (𝓡 n) x,
      -H * g.inner x v v ≤ D.k8 f x v v)
    (sW : Qi {x | x ∈ U ∧ f x ∈ Icc a b}) :
    ∃ (V : Set M) (Q : M → M),
      IsOpen V ∧ {x | x ∈ U ∧ f x = b} ⊆ V ∧ V ⊆ U ∧
      Qh (𝓡 n) (𝓡 n) ∞ Q V ∧
      MapsTo Q {x | x ∈ U ∧ f x = b} {x | x ∈ U ∧ f x = a} ∧
      SurjOn Q {x | x ∈ U ∧ f x = b} {x | x ∈ U ∧ f x = a} ∧
      InjOn Q {x | x ∈ U ∧ f x = b} ∧
      ∀ x ∈ U, f x = b → ∀ v : Qb (𝓡 n) x,
        mvfderiv (𝓡 n) f x v = 0 →
        g.cV (Q x) (mfderiv (𝓡 n) (𝓡 n) Q x v) ≤
          Real.exp ((H / l ^ 2) * (b - a)) * g.cV x v := by
  have yHN (x : M) : D.gradient (fun y => -f y) x = -D.gradient f x := by
    simp only [gradient, mvfderiv_fun_neg, map_neg]
  have yHO (x : M) :
      g.cV x (D.gradient (fun y => -f y) x) =
        g.cV x (D.gradient f x) := by
    simp only [RiemannianMetric.cV, yHN, map_neg, neg_apply, neg_neg]
  have yHP (x : M) (v : Qb (𝓡 n) x) :
      D.k8 (fun y => -f y) x v v = -D.k8 f x v v := by
    simpa only [neg_one_mul] using D.ceg (-1) f x v v
  have hreg (x : M) (hx : x ∈ U) : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro hz
    have hg := (jgW D f x).mpr hz
    have hh := oR x hx
    simp only [hg, RiemannianMetric.cV, map_zero, zero_apply,
      Real.sqrt_zero] at hh
    exact (not_le_of_gt hl) hh
  have hcompact (c : ℝ) (hc : c ∈ Icc a b) :
      Qi {x | x ∈ U ∧ f x = c} := by
    have h := sW.inter_right (isClosed_eq hf.continuous continuous_const
      (f := f) (g := fun _ => c))
    convert h using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun hx => ⟨⟨hx.1, hx.2 ▸ hc⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  have kKE : Qi {x | x ∈ U ∧ -f x ∈ Icc (-b) (-a)} := by
    convert sW using 1
    ext x
    simp only [mem_ofPred_eq, mem_Icc, neg_le_neg_iff]
    tauto
  obtain ⟨V, δ, Φ, hV, hKV, hVU, hδ, hΦ, hzero, amZ, hbound⟩ :=
    D.nSp hU hf.neg.contMDiffOn
      hl hH (fun x hx => (yHO x).symm ▸ oR x hx)
      (fun x hx v _ => by rw [yHP]; linarith [agQ x hx v]) kKE
      (hcompact b ⟨hab, le_rfl⟩) (fun _ hx => hx.1) (sub_nonneg.mpr hab)
      (fun x hx => by rw [hx.2]) (fun x hx => by rw [hx.2]; linarith)
  let Q : M → M := fun x => Φ (b - a, x)
  have htime : b - a ∈ Ioo (-δ) (b - a + δ) := ⟨by linarith, by linarith⟩
  have hQs : Qh (𝓡 n) (𝓡 n) ∞ Q V :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun x hx => ⟨htime, hx⟩)
  have hmaps : MapsTo Q {x | x ∈ U ∧ f x = b} {x | x ∈ U ∧ f x = a} := by
    intro x hx
    refine ⟨(amZ x (hKV hx)).1 (b - a) htime, ?_⟩
    have he := (hbound x (hKV hx) (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩).1
    change -f (Q x) = -f x + (b - a) at he
    rw [hx.2] at he
    linarith
  refine ⟨V, Q, hV, hKV, hVU, hQs, hmaps, ?_, ?_, ?_⟩
  · obtain ⟨W, ε, Ψ, hW, hKW, hWU, hε, hΨ, jgZ, md8, kKF⟩ :=
      D.jgY hf hU hreg sW
        (hcompact a ⟨le_rfl, hab⟩) (fun _ hx => hx.1) (sub_nonneg.mpr hab)
        (fun _ hx => hx.2.ge) (fun x hx => by rw [hx.2]; linarith)
    intro y hy
    have hyW := hKW hy
    have yHQ : b - a ∈ Ioo (-ε) (b - a + ε) := ⟨by linarith, by linarith⟩
    have hx : Ψ (b - a, y) ∈ {x | x ∈ U ∧ f x = b} := by
      refine ⟨(md8 y hyW).1 (b - a) yHQ, ?_⟩
      rw [kKF y hyW (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩, hy.2]
      ring
    refine ⟨Ψ (b - a, y), hx, ?_⟩
    have hX := (D.jgX hU hf.contMDiffOn hreg).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hneg : D.aBx (fun x => -f x) =
        fun x => -D.aBx f x :=
      funext (fun x => D.nSs ((hf x).mdifferentiableAt (by simp)))
    have ano := Poincare.Manifold.kFt hU hX
      (sub_nonneg.mpr hab) hε hδ (md8 y hyW).1 (md8 y hyW).2
      (by simpa only [hneg] using (amZ _ (hKV hx)).2)
      (hzero _ (hKV hx)).symm
    exact ano.trans (jgZ y hyW)
  · intro x hx y hy hxy
    have kKD (z : M) (hz : z ∈ U) :
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun w => -f w) z ≠ 0 := by
      change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (-f) z ≠ 0
      simpa only [mfderiv_neg, neg_ne_zero] using hreg z hz
    have hX := (D.jgX hU
      hf.neg.contMDiffOn kKD).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have heq := Poincare.Manifold.kFu hU hX
      isOpen_Ioo isPreconnected_Ioo htime (amZ x (hKV hx)).1
      (amZ x (hKV hx)).2 (amZ y (hKV hy)).2 hxy
    have h0 : (0 : ℝ) ∈ Ioo (-δ) (b - a + δ) := ⟨by linarith, by linarith⟩
    exact (hzero x (hKV hx)).symm.trans ((heq h0).trans (hzero y (hKV hy)))
  · intro x hx hxb v hv
    have afR := (hbound x (hKV ⟨hx, hxb⟩) (b - a)
      ⟨sub_nonneg.mpr hab, le_rfl⟩).2 v (by
        simpa only [mvfderiv_fun_neg, neg_apply, neg_eq_zero] using hv)
    change g.inner (Q x) (mfderiv (𝓡 n) (𝓡 n) Q x v)
      (mfderiv (𝓡 n) (𝓡 n) Q x v) ≤
        g.inner x v v * Real.exp (2 * (H / l ^ 2) * (b - a)) at afR
    have hi (z : M) (w : Qb (𝓡 n) z) : 0 ≤ g.inner z w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (g.pos z w hw).le
    have hsource := Real.sq_sqrt (hi x v)
    have htarget := Real.sq_sqrt (hi (Q x) (mfderiv (𝓡 n) (𝓡 n) Q x v))
    have hexp : (Real.exp ((H / l ^ 2) * (b - a))) ^ 2 =
        Real.exp (2 * (H / l ^ 2) * (b - a)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hn : 0 ≤ Real.exp ((H / l ^ 2) * (b - a)) * g.cV x v :=
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    change Real.sqrt _ ≤ _
    dsimp only [RiemannianMetric.cV] at hn ⊢
    nlinarith [Real.sqrt_nonneg (g.inner (Q x) (mfderiv (𝓡 n) (𝓡 n) Q x v)
      (mfderiv (𝓡 n) (𝓡 n) Q x v))]
end PoincareMT.aO
end
end
section
noncomputable section
open Set Metric Topology Filter
open Poincare.Geometry.Riemannian.e9P.Gradient.Flow
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem p6w
    {X : (x : M) → Qb (𝓡 n) x} {O V : Set M} (hO : IsOpen O)
    (hX : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) O)
    {δ : ℝ} (hδ : 0 < δ) {Φ : ℝ × M → M}
    (oC : ∀ y ∈ V, Φ (0, y) = y)
    (amZ : ∀ y ∈ V, (∀ t ∈ Ioo (-δ) δ, Φ (t, y) ∈ O) ∧
      IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y)) X (Ioo (-δ) δ))
    {x : M} (hx : x ∈ V) {t : ℝ} (ht : t ∈ Ioo (-δ) δ)
    (htx : Φ (t, x) ∈ V) : Φ (-t, Φ (t, x)) = x := by
  let J := Ioo (-δ) δ ∩ (fun s : ℝ => s + t) ⁻¹' Ioo (-δ) δ
  have hJ : IsOpen J := isOpen_Ioo.inter
    (isOpen_Ioo.preimage (continuous_id.add continuous_const))
  have hpre : (fun s : ℝ => s + t) ⁻¹' Ioo (-δ) δ = Ioo (-δ-t) (δ-t) := by
    ext s
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hJc : IsPreconnected J := by
    dsimp only [J]
    rw [hpre]
    exact ((convex_Ioo (-δ) δ).inter (convex_Ioo (-δ-t) (δ-t))).isPreconnected
  have hz : (0 : ℝ) ∈ J := ⟨⟨by linarith, hδ⟩, by simpa using ht⟩
  have hneg : -t ∈ J := ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by change -t+t ∈ Ioo (-δ) δ; rw [neg_add_cancel]; exact ⟨by linarith, hδ⟩⟩
  have heq := Poincare.Manifold.kFu hO hX hJ hJc hz
    (fun s hs => (amZ x hx).1 (s + t) hs.2)
    (((amZ x hx).2.comp_add t).mono inter_subset_right)
    ((amZ _ htx).2.mono inter_subset_left)
    (by simpa only [zero_add] using (oC _ htx).symm)
  simpa only [neg_add_cancel, oC x hx] using (heq hneg).symm
theorem yH5
    (D : aO g) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {O : Set M} (hO : IsOpen O)
    (hreg : ∀ x ∈ O, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0)
    (a : ℝ) (hK : Qi {x | x ∈ O ∧ f x = a}) :
    ∃ (s : ℝ) (hs : 0 < s) (U : Set M), IsOpen U ∧ U ⊆ O ∧
      ∃ e : ({x | x ∈ O ∧ f x = a} × Ioo (-s) s) ≃ₜ U,
        ∀ x, (e (x, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) = x := by
  let K := {x | x ∈ O ∧ f x = a}
  have sW : Qi {x | x ∈ O ∧ f x ∈ Icc a a} := by
    simpa only [Icc_self, mem_singleton_iff] using hK
  obtain ⟨V, δ, Φ, hV, hKV, hVO, hδ, hΦ, oC, amZ, _⟩ :=
    D.jgY hf hO hreg sW hK
      (fun _ hx => hx.1) (T := 0) le_rfl (fun _ hx => hx.2.ge)
      (fun _ hx => by rw [hx.2]; simp)
  simp only [zero_add] at hΦ amZ
  have hz : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hX := (D.jgX hO hf.contMDiffOn hreg).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hscalar (x : M) (hx : x ∈ V) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      f (Φ (t, x)) = f x + t := by
    have hh := D.jgT isOpen_Ioo isPreconnected_Ioo
      (fun t _ => (hf _).mdifferentiableAt (by simp))
      (fun t ht => fun he => hreg _ ((amZ x hx).1 t ht)
        ((nSr D f _).mp he))
      (amZ x hx).2 hz ht
    simpa only [oC x hx, sub_zero] using hh
  let A := (Ioo (-δ) δ ×ˢ V) ∩ Φ ⁻¹' V
  have hA : IsOpen A := hΦ.continuousOn.isOpen_inter_preimage
    (isOpen_Ioo.prod hV) hV
  have hzero : ({0} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨hz, hKV hx⟩, by
      change Φ (0, x) ∈ V
      rw [oC x (hKV hx)]
      exact hKV hx⟩
  obtain ⟨B, W, hB, _, h0B, hKW, hBW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hA hzero
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB 0 (h0B (mem_singleton 0))
  let s := min r δ / 2
  have hs : 0 < s := half_pos (lt_min hr hδ)
  have hsr : s < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
  have hsδ : s < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
  have hsub : Ioo (-s) s ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (by linarith) hsδ.le
  have b8U (x : K) (t : ℝ) (ht : t ∈ Ioo (-s) s) : Φ (t, x) ∈ V := by
    apply (hBW ⟨hrB ?_, hKW x.property⟩).2
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let U := V ∩ f ⁻¹' Ioo (a-s) (a+s)
  have hU : IsOpen U := hV.inter (isOpen_Ioo.preimage hf.continuous)
  have htU (y : U) : f y - a ∈ Ioo (-s) s :=
    ⟨by linarith [y.property.2.1], by linarith [y.property.2.2]⟩
  have hbU (y : U) : a - f y ∈ Ioo (-δ) δ := by
    apply hsub
    exact ⟨by linarith [(htU y).2], by linarith [(htU y).1]⟩
  have wL (y : U) : Φ (a-f y, y) ∈ K := by
    refine ⟨(amZ y y.property.1).1 _ (hbU y), ?_⟩
    rw [hscalar y y.property.1 _ (hbU y)]
    ring
  let F : (K × Ioo (-s) s) → U := fun z =>
    ⟨Φ (z.2, z.1), b8U z.1 z.2 z.2.property, by
      change f (Φ (z.2, z.1)) ∈ Ioo (a-s) (a+s)
      rw [hscalar z.1 (hKV z.1.property) z.2 (hsub z.2.property), z.1.property.2]
      exact ⟨by linarith [z.2.property.1], by linarith [z.2.property.2]⟩⟩
  let G : U → (K × Ioo (-s) s) := fun y =>
    (⟨Φ (a-f y, y), wL y⟩, ⟨f y-a, htU y⟩)
  have hGF : Function.LeftInverse G F := by
    rintro ⟨x, t⟩
    have hval := hscalar x (hKV x.property) t (hsub t.property)
    rw [x.property.2] at hval
    apply Prod.ext
    · apply Subtype.ext
      change Φ (a-f (Φ (t, x)), Φ (t, x)) = x
      rw [hval, show a - (a + (t : ℝ)) = -t by ring]
      exact p6w hO hX hδ oC amZ (hKV x.property)
        (hsub t.property) (b8U x t t.property)
    · apply Subtype.ext
      change f (Φ (t, x)) - a = t
      rw [hval]
      ring
  have hFG : Function.RightInverse G F := by
    intro y
    apply Subtype.ext
    change Φ (f y-a, Φ (a-f y, y)) = y
    have hh := p6w hO hX hδ oC amZ y.property.1 (hbU y)
      (hKV (wL y))
    simpa only [neg_sub] using hh
  have hFc : Qq F := by
    apply Continuous.subtype_mk
    apply hΦ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
    exact fun z => ⟨hsub z.2.property, hKV z.1.property⟩
  have hGc : Qq G := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply hΦ.continuousOn.comp_continuous
        ((continuous_const.sub (hf.continuous.comp continuous_subtype_val)).prodMk
          continuous_subtype_val)
      exact fun y => ⟨hbU y, y.property.1⟩
    · exact ((hf.continuous.comp continuous_subtype_val).sub continuous_const).subtype_mk _
  refine ⟨s, hs, U, hU, inter_subset_left.trans hVO,
    ⟨⟨F, G, hGF, hFG⟩, hFc, hGc⟩, ?_⟩
  intro x
  exact oC x (hKV x.property)
end PoincareMT.aO
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem yxh (D : aO g)
    (hD : D.adt) {C : ℝ} (hC : 0 ≤ C)
    (hnorm : ∀ x : M, D.z6 x ≤ C ^ 2)
    (f : aZ → M) (z : aW) :
    |bKW D f z| ≤ 4 * C * a3S g f z := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let x := (f ∘ aeJ) z
  let v := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 n) (f ∘ aeJ) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have aeW : 0 ≤ a3S g f z :=
    ckn g (f ∘ aeJ) z
  by_cases hdeg : Matrix.det (xZ g (f ∘ aeJ) z) = 0
  · rw [p2N D f z hdeg, abs_zero]
    positivity
  have hpos : 0 < Matrix.det (Matrix.gram ℝ v) :=
    lt_of_le_of_ne (dj4 g (f ∘ aeJ) z) (Ne.symm hdeg)
  obtain ⟨B, hB⟩ := jZw D hD x
  have hbound (w : Qb (𝓡 n) x) : |B w w| ≤ C * inner ℝ w w := by
    rw [hB]
    exact olQ D hD x hC (hnorm x) w
  have htrace : |∑ i : Fin 2, ∑ j : Fin 2,
      ((xZ g (f ∘ aeJ) z)⁻¹) i j * D.e4 x (v j) (v i)| ≤ 2 * C := by
    have h := q6.sPg v B hbound hpos
    change |∑ i : Fin 2, ∑ j : Fin 2,
      ((xZ g (f ∘ aeJ) z)⁻¹) i j * B (v j) (v i)| ≤ 2 * C at h
    simp_rw [hB] at h
    exact h
  change 0 ≤ abV g (f ∘ aeJ) z at aeW
  unfold bKW
  rw [if_neg hdeg, abs_mul, abs_of_nonneg aeW]
  exact (mul_le_mul_of_nonneg_right htrace aeW).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 * C ≤ 4 * C) aeW)
end PoincareMT
end
section
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jZx (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qf (𝓡 2) (𝓡 n) 1 f)
    (hc : bEF g f) (z : aW) :
    xZ g (f ∘ aeJ) z =
      Matrix.diagonal (fun _ : Fin 2 => a3S g f z) := by
  obtain ⟨s, -, hs⟩ := nSW g f hf hc z
  have aeW : a3S g f z = s * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
    rw [nSX g f hf hc]
    unfold bBX agl
    rw [Matrix.trace_fin_two, hs, hs]
    simp only [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow, mul_one]
    ring
  ext i j
  rw [hs, Matrix.diagonal_apply, aeW]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
theorem p2S
    {g : RiemannianMetric n M} (D : aO g)
    (hD : D.adt) (f : aZ → M)
    (hf : Qf (𝓡 2) (𝓡 n) 1 f) (hc : bEF g f)
    (z : aW) :
    bKW D f z =
      ∑ i : Fin 2, D.e4 ((f ∘ aeJ) z)
        (mfderiv (𝓡 2) (𝓡 n) (f ∘ aeJ) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 n) (f ∘ aeJ) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let a := a3S g f z
  let v := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 n) (f ∘ aeJ) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hg := jZx g f hf hc z
  by_cases ha : a = 0
  · have hv (i : Fin 2) : v i = 0 := by
      have h := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G i i) hg
      simp only [Matrix.diagonal_apply_eq] at h
      change g.inner _ (v i) (v i) = a at h
      by_contra hi
      have hp := g.pos _ (v i) hi
      rw [h, ha] at hp
      exact lt_irrefl 0 hp
    obtain ⟨B, hB⟩ := jZw D hD ((f ∘ aeJ) z)
    change bKW D f z = ∑ i : Fin 2, D.e4 _ (v i) (v i)
    simp only [← hB, hv, map_zero, Finset.sum_const_zero]
    have hz : Matrix.det (xZ g (f ∘ aeJ) z) = 0 := by
      rw [hg, Matrix.det_diagonal]
      change (∏ _ : Fin 2, a) = 0
      simp [ha]
    simp only [bKW, hz, if_true]
  · have hdet : Matrix.det (xZ g (f ∘ aeJ) z) ≠ 0 := by
      rw [hg, Matrix.det_diagonal]
      change (∏ _ : Fin 2, a) ≠ 0
      simpa only [Fin.prod_univ_two] using mul_ne_zero ha ha
    have hunit : IsUnit (fun _ : Fin 2 => a) :=
      ⟨⟨fun _ => a, fun _ => a⁻¹, by ext; simp [ha], by ext; simp [ha]⟩, rfl⟩
    have hcancel (i : Fin 2) : Ring.inverse (fun _ : Fin 2 => a) i * a = 1 :=
      congrFun (Ring.inverse_mul_cancel _ hunit) i
    unfold bKW
    rw [if_neg hdet, hg, Matrix.inv_diagonal]
    change (∑ i : Fin 2, ∑ j : Fin 2,
      (Matrix.diagonal (Ring.inverse (fun _ : Fin 2 => a))) i j *
        D.e4 _ (v j) (v i)) * a = ∑ i : Fin 2, D.e4 _ (v i) (v i)
    simp only [Matrix.diagonal_apply]
    simp only [Fin.sum_univ_two]
    norm_num
    calc
      _ = (Ring.inverse (fun _ : Fin 2 => a) 0 * a) * D.e4 _ (v 0) (v 0) +
          (Ring.inverse (fun _ : Fin 2 => a) 1 * a) * D.e4 _ (v 1) (v 1) := by ring
      _ = _ := by rw [hcancel, hcancel]; simp
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
theorem yxp
    (D : aO auC) {q k : aZ → ℝ}
    (hq : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hk : Qq k)
    (hreg : ∀ p, p ≠ aF6 → 0 < q p →
      M04.aOX auC q p / q p + 2 * q p -
        2 * q p * k p ≤ D.laplacian q p) :
    ∀ p, 0 < q p →
      M04.aOX auC q p / q p + 2 * q p -
        2 * q p * k p ≤ D.laplacian q p := by
  intro p hp
  by_cases heq : p = aF6
  · subst p
    have hd : Dense ({aF6}ᶜ : Set aZ) :=
      q6.kMd (H := aW) aF6
    let : NeBot (𝓝[≠] aF6) :=
      mem_closure_iff_nhdsWithin_neBot.mp (hd aF6)
    have hleft : Qy (fun p =>
        M04.aOX auC q p / q p + 2 * q p -
          2 * q p * k p) aF6 :=
      (((q6.sOz D hq).continuous.continuousAt.div
        hq.continuous.continuousAt hp.ne').add
        (continuousAt_const.mul hq.continuous.continuousAt)).sub
        ((continuousAt_const.mul hq.continuous.continuousAt).mul hk.continuousAt)
    have hpos : ∀ᶠ y in 𝓝 aF6, 0 < q y :=
      hq.continuous.continuousAt.eventually (lt_mem_nhds hp)
    apply le_of_tendsto_of_tendsto (b := 𝓝[≠] aF6)
      (hleft.tendsto.mono_left nhdsWithin_le_nhds)
      ((D.bir hq).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, hpos.filter_mono nhdsWithin_le_nhds] with y hy hqy
    exact hreg y hy hqy
  · exact hreg p heq hp
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem yxC (D : aO g) (x : M)
    (c d : ℝ) (u v : Qb (𝓡 3) x) :
    D.jW x (c • u) (d • v) (c • u) (d • v) =
      c ^ 2 * d ^ 2 * D.jW x u v u v := by
  have fO (a b : ℝ) (w y z t : Qb (𝓡 3) x) :
      D.jW x (a • w) y (b • z) t =
        a * b * D.jW x w y z t := by
    change D.a3N x y t (a • w) (b • z) =
      a * b * D.a3N x y t w z
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hswap (w z : Qb (𝓡 3) x) :
      D.jW x w z w z = D.jW x z w z w := by
    rw [M04.awa, M04.ayW, neg_neg]
  rw [fO, hswap u (d • v), fO, hswap v u]
  ring
theorem omc (D : aO g)
    (hD : D.adt) (x : M) (u v : Qb (𝓡 3) x)
    {a : ℝ} (ha : 0 < a) (hu : g.inner x u u = a)
    (hv : g.inner x v v = a) (huv : g.inner x u v = 0) :
    D.e4 x u u + D.e4 x v v =
      (D.aF x / 2) * a + D.jW x u v u v / a := by
  let c : ℝ := (Real.sqrt a)⁻¹
  have hc : c * c = a⁻¹ := by
    dsimp [c]
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt ha.le]
  have hunit (w : Qb (𝓡 3) x) (hw : g.inner x w w = a) :
      g.inner x (c • w) (c • w) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, hw]
    rw [← mul_assoc, hc, inv_mul_cancel₀ ha.ne']
  have horth : g.inner x (c • u) (c • v) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul, huv, mul_zero]
  have htrace := yxD D hD x (c • u) (c • v)
    (hunit u hu) (hunit v hv) horth
  obtain ⟨B, hB⟩ := jZw D hD x
  have awc (w : Qb (𝓡 3) x) :
      D.e4 x (c • w) (c • w) = a⁻¹ * D.e4 x w w := by
    rw [← hB, ← hB]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hc]
  rw [awc, awc, yxC, pow_two, hc] at htrace
  field_simp at htrace ⊢
  nlinarith
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem yxZ :
    (∫ r in Ioi (0 : ℝ), r * (16 / (r ^ 2 + 4) ^ 2)) = 2 := by
  have hd (r : ℝ) : Qz (fun s : ℝ => -8 / (s ^ 2 + 4))
      (r * (16 / (r ^ 2 + 4) ^ 2)) r := by
    have h := (hasDerivAt_const r (-8 : ℝ)).div
      (((hasDerivAt_id r).pow 2).add_const 4)
      (show r ^ 2 + 4 ≠ 0 by positivity)
    convert! h using 1
    simp only [Pi.pow_apply, id_eq]
    ring
  have hlim : Tendsto (fun r : ℝ => -8 / (r ^ 2 + 4)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ => r ^ 2 + 4) atTop atTop :=
      tendsto_atTop_add_const_right atTop 4 (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hsq).const_mul (-8 : ℝ)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ)) (fun r _ => hd r)
    (fun r hr => mul_nonneg hr.le (by positivity)) hlim
  norm_num at h
  exact h
theorem yxX :
    (∫ z : aW, 16 / (‖z‖ ^ 2 + 4) ^ 2) = 4 * Real.pi := by
  rw [← Proofs.lT.gmc, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 * (16 / (p.1 ^ 2 + 4) ^ 2)) * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1,
        Proofs.lT.amC, mul_one, mul_one]
    _ = (∫ r in Ioi (0 : ℝ), r * (16 / (r ^ 2 + 4) ^ 2)) *
        (∫ t in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 * (16 / (p.1 ^ 2 + 4) ^ 2)) * (1 : ℝ) ∂volume.prod volume) = _
      exact setIntegral_prod_mul (fun r : ℝ => r * (16 / (r ^ 2 + 4) ^ 2))
        (fun _ : ℝ => 1) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
    _ = 4 * Real.pi := by
      rw [yxZ]
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
        smul_eq_mul, mul_one]
      ring
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT
open abq ah8
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yxF (g : RiemannianMetric n M)
    (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (a8G : gmw g f) (b : M)
    (V : aW → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ ∞ V)
    (hcompact : HasCompactSupport V)
    (hsupport : tsupport V ⊆ (f ∘ aeJ) ⁻¹' (extChartAt (𝓡 n) b).source) :
    let u := (extChartAt (𝓡 n) b) ∘ (f ∘ aeJ)
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    (∫ z : aW, ∑ i : Fin 2, B (u z)
      (aco (aaZ B) u V (EuclideanSpace.basisFun (Fin 2) ℝ i) z)
      (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))) = 0 := by
  let u := (extChartAt (𝓡 n) b) ∘ (f ∘ aeJ)
  let B := g.c7 (extChartAt (𝓡 n) b).symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let J := fun z => ∑ i : Fin 2,
    B (u z) (aco (aaZ B) u V (e i) z) (fderiv ℝ u z (e i))
  let v := fpg b f V
  obtain ⟨ε, hε, hv, lC⟩ := yxT b f hf V hV
    hcompact (fun z hz => by
      simpa only [extChartAt_source, mem_preimage, Function.comp_apply] using hsupport hz)
  have hv0 : ∀ p, v (0, p) = f p := yxR b f V
  have hfix (s : ℝ) (_hs : s ∈ Ioo (-ε) ε) (z : aW) (hz : z ∉ tsupport V) :
      v (s, aeJ z) = v (0, aeJ z) := by
    rw [hv0]
    exact p2U b f V s hz
  let E := fun q : ℝ × aW => bBX g (fun p => v (q.1, p)) q.2
  have hE : ContDiffOn ℝ ∞ E (Ioo (-ε) ε ×ˢ (univ : Set aW)) :=
    p2V g hv
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have jU : ∀ s ∈ Ioo (-ε) ε, ∀ z : aW,
      f (aeJ z) ∈ (extChartAt (𝓡 n) b).source →
        v (s, aeJ z) ∈ (extChartAt (𝓡 n) b).source ∧
          extChartAt (𝓡 n) b (v (s, aeJ z)) =
            extChartAt (𝓡 n) b (f (aeJ z)) + s • V z := by
    simpa only [v, extChartAt_source, extChartAt_coe, modelWithCornersSelf_coe,
      Function.id_comp] using lC
  have hpoint (z : aW) :
      HasDerivAt (fun s => bBX g (fun p => v (s, p)) z) (J z) 0 := by
    by_cases hz : f (aeJ z) ∈ (extChartAt (𝓡 n) b).source
    · exact yxz g b f hf V hV hε hv jU z hz
    · have hout : z ∉ tsupport V := fun hzV => hz (hsupport hzV)
      have hJ : J z = 0 := by
        simp only [J, aco, image_eq_zero_of_notMem_tsupport hout,
          fderiv_of_notMem_tsupport (𝕜 := ℝ) hout, zero_apply,
          map_zero, add_zero, Finset.sum_const_zero]
      rw [hJ]
      apply (hasDerivAt_const (0 : ℝ) (bBX g f z)).congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro s
      apply fEp g
      filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hout] with y hy
      exact p2U b f V s hy
  have hderiv (z : aW) : fderiv ℝ E (0, z) (1, 0) = J z := by
    have hEp : ContDiffAt ℝ ∞ E (0, z) := hE.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hzero, mem_univ z⟩)
    have ht : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
    exact ((hEp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (l := E) (f := fun s : ℝ => (s, z)) 0 ht).unique (hpoint z)
  have ajC := yxU g (v := v) hε hv
    hcompact hfix
  have yxV := ajC.2.unique (a8G ε hε v hv hv0)
  change (∫ z : aW, J z) = 0
  calc
    (∫ z : aW, J z) = ∫ z : aW, fderiv ℝ E (0, z) (1, 0) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => (hderiv z).symm)
    _ = 0 := yxV
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yLB
    (C : l5.{u}) (p : C.carrier)
    (g : RiemannianMetric 3 C.carrier) (U : TopologicalSpace.Opens C.carrier)
    {J : Set ℝ} (F : bY 3 U J)
    (yP : ∀ (x : U) (v w : TangentSpace (𝓡 3) x),
      (F.metric 0).inner x v w = g.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    {Y : Type v} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (f : Y → (dF6 C p).carrier)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (himage : ∀ x, (f x).val ∈ U) :
    let e : Y → U := fun x => ⟨(f x).val, himage x⟩
    ∃ G : bY 3 Y J,
      (∀ (t : ℝ) (x : Y) (v w : TangentSpace (𝓡 3) x),
        (G.metric t).inner x v w = (F.metric t).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w)) ∧
      (∀ (x : Y) (v w : TangentSpace (𝓡 3) x),
        (G.metric 0).inner x v w = (dF7 C p g).inner (f x)
          (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)) ∧
      ∀ (m : ℕ) (t : ℝ) (x : Y),
        (G.connection t).aah m x =
          (F.connection t).aah m (e x) := by
  intro e
  let i : (dF6 C p).carrier → C.carrier := Subtype.val
  have hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i :=
    Poincare.auM (𝓡 3) _
  have eWX : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (i ∘ f) :=
    fun x => (hf x).comp (𝓡 3) C.carrier (hi (f x))
  have hU : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → C.carrier) :=
    Poincare.auM (𝓡 3) U
  have he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := by
    intro x
    have hix := hU (e x)
    apply ((eWX x).comp (𝓡 3) U
      hix.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
    filter_upwards [(eWX x).contMDiffAt.continuousAt.preimage_mem_nhds
      (hix.localInverse.open_source.mem_nhds hix.localInverse_mem_source)] with y hy
    exact Subtype.ext (hix.localInverse_right_inv hy).symm
  let G := F.caM e he
    (fun t => ((F.metric t).atF e he).abj)
  have d7 (t : ℝ) (x : Y) (v w : TangentSpace (𝓡 3) x) :
      (G.metric t).inner x v w = (F.metric t).inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := rfl
  refine ⟨G, d7, ?_, ?_⟩
  · intro x v w
    rw [d7, yP, gLt]
    have hderiv :
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (e x)).comp
            (mfderiv (𝓡 3) (𝓡 3) e x) =
          (mfderiv (𝓡 3) (𝓡 3) i (f x)).comp (mfderiv (𝓡 3) (𝓡 3) f x) :=
      (mfderiv_comp x ((hU (e x)).mdifferentiableAt (by simp))
        ((he x).mdifferentiableAt (by simp))).symm.trans
          (mfderiv_comp x ((hi (f x)).mdifferentiableAt (by simp))
            ((hf x).mdifferentiableAt (by simp)))
    exact congrArg₂ (fun a b => g.inner (f x).val a b)
      (congrArg (fun L => L v) hderiv) (congrArg (fun L => L w) hderiv)
  · intro m t x
    exact (G.connection t).ckG (F.connection t)
      isOpen_univ he.contMDiff.contMDiffOn
      (fun y _ => ⟨he.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
      (fun y _ v w => d7 t y v w) m (mem_univ x)
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem p7K
    {n : ℕ} {T : ℝ}
    (S : auw n (-T / 2) (T / 2))
    {N : ℕ → Type u} [∀ k, Qc (N k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (N k)]
    [∀ k, Qe (𝓡 n) ∞ (N k)]
    (F : ∀ k, bY n (N k) (Icc (-T) 0))
    (e : ∀ k, (S.carrier k).carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ N k)
    (d7 : ∀ (k : ℕ) (t : ℝ) (x : (S.carrier k).carrier)
      (v w : Qb (𝓡 n) x),
      ((S.flow k).flow.metric t).inner x v w =
        ((F k).metric (t - T / 2)).inner (e k x)
          (mfderiv (𝓡 n) (𝓡 n) (e k) x v)
          (mfderiv (𝓡 n) (𝓡 n) (e k) x w)) :
    ∀ (k : ℕ) (t : ℝ),
      ((F k).a5z (e k)).metric t =
        (S.flow k).flow.metric (t + T / 2) := by
  intro k t
  have hext (g₁ g₂ : RiemannianMetric n (S.carrier k).carrier)
      (hinner : g₁.inner = g₂.inner) : g₁ = g₂ := by
    cases g₁
    cases g₂
    cases hinner
    rfl
  apply hext
  funext x
  ext v w
  rw [bY.eOe]
  simpa only [add_sub_cancel_right] using (d7 k (t + T / 2) x v w).symm
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.oz
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
theorem wbC
    (K : oz 3 M)
    (hscalar : ∀ t < 0, ∀ x, (K.flow.connection t).aF x ≤ (-t)⁻¹)
    (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (z9 : ∀ t ≤ 0, m7 (K.flow.metric t) univ ≤
      ENNReal.ofReal (C * (1 - a * t))) : False := by
  let r : ℝ := max 1 (C * (1 + a) / K.kappa + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have etV : C * (1 + a) < K.kappa * r := by
    have h : C * (1 + a) / K.kappa < r := by
      exact (lt_add_one _).trans_le (le_max_right _ _)
    simpa only [mul_comm K.kappa r] using (div_lt_iff₀ K.aqS).mp h
  let p : M := Classical.choice inferInstance
  have hbound : ∀ s ∈ Ioc (-r ^ 2 - r ^ 2) (-r ^ 2),
      ∀ q ∈ (K.flow.metric (-r ^ 2)).ball p r,
        |(K.flow.connection s).iQ q| ≤ r⁻¹ ^ 2 := by
    intro s hs q _
    have hs0 : s < 0 := hs.2.trans_lt (neg_neg_of_pos hsq)
    rw [abs_of_nonneg
      (show 0 ≤ (K.flow.connection s).iQ q from Real.sqrt_nonneg _)]
    apply ((K.flow.connection s).cq0
      (K.flow.connection s).bRZ q
      (K.au2 s hs0.le q)).trans
    apply (hscalar s hs0 q).trans
    rw [inv_pow]
    exact (inv_le_inv₀ (neg_pos.mpr hs0) hsq).mpr (by linarith [hs.2])
  have hn := K.asd r hr (-r ^ 2) (neg_nonpos.mpr hsq.le) p r hr le_rfl hbound
  have hv := z9 (-r ^ 2) (neg_nonpos.mpr hsq.le)
  have hle : ENNReal.ofReal (K.kappa * r ^ 3) ≤
      ENNReal.ofReal (C * (1 + a * r ^ 2)) := by
    have hm := hn.trans ((measure_mono (subset_univ _)).trans hv)
    simpa only [mul_neg, sub_neg_eq_add] using hm
  have hle' : K.kappa * r ^ 3 ≤ C * (1 + a * r ^ 2) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hvol : C * (1 + a * r ^ 2) ≤ C * (1 + a) * r ^ 2 := by
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hr2)]
  have hcancel : K.kappa * r ≤ C * (1 + a) := by
    apply (mul_le_mul_iff_right₀ hsq).mp
    nlinarith [hle'.trans hvol]
  exact (not_le_of_gt etV) hcancel
end PoincareMT.oz
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology Pointwise
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
omit [Qg M] [Ql M] [T2Space M] [T3Space M] in
theorem wcZ (g : RiemannianMetric 3 M)
    (c : ℝ) (hc : 0 < c) (X : Set M) (x y : M) :
    adk (ac3 g c hc) X x y =
      ENNReal.ofReal (Real.sqrt c) * adk g X x y := by
  have hne : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  unfold adk
  have heq : {L | ∃ γ : ℝ → M,
      Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc (0 : ℝ) 1) ∧
        γ 0 = x ∧ γ 1 = y ∧ γ '' Set.Icc (0 : ℝ) 1 ⊆ X ∧
          L = (ac3 g c hc).pathELength γ 0 1} =
      (fun L => ENNReal.ofReal (Real.sqrt c) * L) ''
        {L | ∃ γ : ℝ → M,
          Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc (0 : ℝ) 1) ∧
            γ 0 = x ∧ γ 1 = y ∧ γ '' Set.Icc (0 : ℝ) 1 ⊆ X ∧
              L = g.pathELength γ 0 1} := by
    ext L
    constructor
    · rintro ⟨γ, hγ, hx, hy, hX, rfl⟩
      exact ⟨g.pathELength γ 0 1, ⟨γ, hγ, hx, hy, hX, rfl⟩,
        (gl1 g c hc γ 0 1).symm⟩
    · rintro ⟨L, ⟨γ, hγ, hx, hy, hX, rfl⟩, rfl⟩
      exact ⟨γ, hγ, hx, hy, hX, (gl1 g c hc γ 0 1).symm⟩
  rw [heq, sInf_image, sInf_eq_iInf,
    ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
  congr 1
  funext L
  rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
omit [Qg M] [Ql M] [T2Space M] [T3Space M] in
theorem wcI (g : RiemannianMetric 3 M)
    (c : ℝ) (hc : 0 < c) (X : Set M) :
    aog (ac3 g c hc) X =
      ENNReal.ofReal (Real.sqrt c) * aog g X := by
  simp only [aog, wcZ, sSup_range,
    ENNReal.mul_iSup]
omit [Qg M] [Ql M] [T2Space M] [T3Space M] in
theorem lEO (g : RiemannianMetric 3 M)
    (D : aO g) (c : ℝ) (hc : 0 < c) (X : Set M) :
    aem (ac3 g c hc)
      (asA g D c hc) X = c⁻¹ * aem g D X := by
  simp only [aem, bnW]
  simpa only [Set.smul_set_range, smul_eq_mul] using
    Real.sSup_smul_of_nonneg (inv_nonneg.mpr hc.le)
      (Set.range (fun z : X => D.aF z))
omit [T2Space M] in
theorem pdI (g : RiemannianMetric 3 M)
    (c : ℝ) (hc : 0 < c) (X : Set M) :
    m7 (ac3 g c hc) X =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * m7 g X := by
  change aO1 3 * (ac3 g c hc).cOu X =
    ENNReal.ofReal (Real.sqrt c) ^ 3 * (aO1 3 * g.cOu X)
  rw [nRa]
  ac_rfl
omit [Qg M] [Ql M] [T2Space M] [T3Space M] in
theorem lEP (g : RiemannianMetric 3 M)
    (D : aO g) (c : ℝ) (hc : 0 < c) (f : M → ℝ) (x : M)
    (hf : Qk (𝓡 3) 𝓘(ℝ) ∞ f x) :
    (asA g D c hc).laplacian f x = c⁻¹ * D.laplacian f x := by
  let B := gDb.jK0 D f x hf
  have hB (v w : Qb (𝓡 3) x) : B v w = D.k8 f x v w :=
    gDb.lEQ D f x hf v w
  change (∑ i, D.k8 f x _ _) = c⁻¹ * ∑ i, D.k8 f x _ _
  simp_rw [← hB]
  exact gl0 g c hc x (ContinuousLinearMap.toLinearMap₁₂ B)
omit [Qg M] [Ql M] [T2Space M] [T3Space M] in
theorem wcK (g : RiemannianMetric 3 M)
    (D : aO g) (c : ℝ) (hc : 0 < c) (x : M) :
    (asA g D c hc).laplacian
        (asA g D c hc).aF x +
        2 * (asA g D c hc).z6 x =
      c⁻¹ ^ 2 * (D.laplacian D.aF x + 2 * D.z6 x) := by
  have hR : (asA g D c hc).aF =
      fun y => c⁻¹ * D.aF y := funext (bnW g D c hc)
  rw [hR, aO.beZ,
    lEP g D c hc _ x (M48.jK1 D).contMDiffAt,
    pdM g D D.bRZ c hc]
  ring
omit [Qg M] [Ql M] [T2Space M] [T3Space M] in
theorem wcJ (g : RiemannianMetric 3 M)
    (D : aO g) (c : ℝ) (hc : 0 < c) (x : M) :
    aje (ac3 g c hc) (asA g D c hc) x =
      (c⁻¹ * (Real.sqrt c)⁻¹) * aje g D x := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  have hR : (asA g D c hc).aF =
      fun y => c⁻¹ * D.aF y := funext (bnW g D c hc)
  unfold aje
  rw [hR]
  have heq : Set.range (fun v :
      {v : Qb (𝓡 3) x // (ac3 g c hc).inner x v v = 1} =>
        |mvfderiv (𝓡 3) (fun y => c⁻¹ * D.aF y) x v.1|) =
      (c⁻¹ * (Real.sqrt c)⁻¹) • Set.range (fun v :
        {v : Qb (𝓡 3) x // g.inner x v v = 1} =>
          |mvfderiv (𝓡 3) D.aF x v.1|) := by
    rw [Set.smul_set_range]
    ext a
    constructor
    · rintro ⟨v, rfl⟩
      have hv : g.inner x (Real.sqrt c • v.1) (Real.sqrt c • v.1) = 1 := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        rw [← mul_assoc, hsq]
        exact v.2
      refine ⟨⟨Real.sqrt c • v.1, hv⟩, ?_⟩
      change (c⁻¹ * (Real.sqrt c)⁻¹) *
        |mvfderiv (𝓡 3) D.aF x (Real.sqrt c • v.1)| =
        |mvfderiv (𝓡 3) (fun y => c⁻¹ * D.aF y) x v.1|
      rw [bsq]
      simp only [smul_eq_mul, mvfderiv, map_smul, abs_mul,
        abs_of_pos hs, abs_of_pos (inv_pos.mpr hc)]
      field_simp
    · rintro ⟨v, rfl⟩
      have hv : (ac3 g c hc).inner x
          ((Real.sqrt c)⁻¹ • v.1) ((Real.sqrt c)⁻¹ • v.1) = 1 := by
        rw [kJN, v.2]
      refine ⟨⟨(Real.sqrt c)⁻¹ • v.1, hv⟩, ?_⟩
      change |mvfderiv (𝓡 3) (fun y => c⁻¹ * D.aF y) x
        ((Real.sqrt c)⁻¹ • v.1)| =
        (c⁻¹ * (Real.sqrt c)⁻¹) * |mvfderiv (𝓡 3) D.aF x v.1|
      rw [bsq]
      simp only [mvfderiv, map_smul, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hs), abs_of_pos (inv_pos.mpr hc)]
      ring
  rw [heq, Real.sSup_smul_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le)
    (inv_nonneg.mpr hs.le)), smul_eq_mul]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
namespace dph
variable {X : Type*} [MetricSpace X] [ProperSpace X]
theorem pey
    {f : X → ℝ} (hf : Qq f) (hpos : ∀ x, 0 < f x)
    (p : X) {r : ℝ} (hr : 0 < r)
    (heq : sSup (f '' ball p r) = r⁻¹ ^ 2) (x : X) :
    r ≤ max (dist p x) (Real.sqrt (f x))⁻¹ := by
  by_cases hd : r ≤ dist p x
  · exact hd.trans (le_max_left _ _)
  have hx : x ∈ ball p r := by
    simpa only [mem_ball, dist_comm] using lt_of_not_ge hd
  have hscalar := le_csSup (lFd hf p r) (mem_image_of_mem f hx)
  rw [heq] at hscalar
  have yT : Real.sqrt (f x) ≤ r⁻¹ :=
    Real.sqrt_le_iff.mpr ⟨inv_nonneg.mpr hr.le, hscalar⟩
  have jg : r ≤ (Real.sqrt (f x))⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ (Real.sqrt_pos.mpr (hpos x)) yT
  exact jg.trans (le_max_right _ _)
theorem weO
    (hclosure : ∀ p : X, ∀ r : ℝ, 0 < r → closure (ball p r) = closedBall p r)
    {f : X → ℝ} (hf : Qq f) (hpos : ∀ x, 0 < f x)
    (R : X → ℝ) (hR : ∀ p, 0 < R p ∧ sSup (f '' ball p (R p)) = (R p)⁻¹ ^ 2) :
    LipschitzWith 1 R := by
  apply LipschitzWith.of_le_add_mul 1
  intro p q
  obtain ⟨s, hs, hseq, x, hx, jg⟩ := lFe hclosure f hf hpos q
  have hsR : s = R q := (pex hclosure f hf hpos q).unique
    ⟨hs, hseq⟩ (hR q)
  rw [hsR] at hx jg
  have hxq : dist q x ≤ R q := by simpa only [mem_closedBall, dist_comm] using hx
  have hb := pey hf hpos p (hR p).1 (hR p).2 x
  simp only [NNReal.coe_one, one_mul]
  apply hb.trans
  apply max_le
  · linarith [dist_triangle p q x]
  · rw [jg]
    exact le_add_of_nonneg_right dist_nonneg
end dph
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qv M]
noncomputable def bF4 (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hscalar : ∀ x : M, 0 < D.aF x) (p : M) : ℝ :=
  Classical.choose (lFf g D hcomplete hscalar p).exists
theorem c10 (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hscalar : ∀ x : M, 0 < D.aF x) (p : M) :
    0 < bF4 g D hcomplete hscalar p ∧
      aem g D (g.ball p (bF4 g D hcomplete hscalar p)) =
        (bF4 g D hcomplete hscalar p)⁻¹ ^ 2 :=
  Classical.choose_spec (lFf g D hcomplete hscalar p).exists
theorem lFb (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hscalar : ∀ x : M, 0 < D.aF x) (p : M) {r : ℝ}
    (hr : 0 < r) (heq : aem g D (g.ball p r) = r⁻¹ ^ 2) :
    r = bF4 g D hcomplete hscalar p :=
  (lFf g D hcomplete hscalar p).unique ⟨hr, heq⟩
    (c10 g D hcomplete hscalar p)
private theorem weP (g : RiemannianMetric 3 M)
    (D : aO g) (p : M) (r : ℝ) :
    letI := g.toMetricSpace
    aem g D (g.ball p r) = sSup (D.aF '' Metric.ball p r) := by
  let := g.toMetricSpace
  rw [g.toMetricSpace_ball]
  unfold aem
  congr 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
theorem weQ (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hscalar : ∀ x : M, 0 < D.aF x) :
    letI := g.toMetricSpace
    LipschitzWith 1 (bF4 g D hcomplete hscalar) := by
  let : MetricSpace M := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  apply dph.weO
    (fun x _ hr ↦ dph.jK6
      (fun x y _ _ hr hε ↦ g.hN5 x y hr hε) x hr)
    D.ayr hscalar
  intro p
  have hs := c10 g D hcomplete hscalar p
  exact ⟨hs.1, (weP g D p _).symm.trans hs.2⟩
theorem lFc (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hscalar : ∀ x : M, 0 < D.aF x) :
    Qq (bF4 g D hcomplete hscalar) := by
  let : MetricSpace M := g.toMetricSpace
  exact (weQ g D hcomplete hscalar).continuous
end PoincareMT
end
section
open Set
open scoped ContDiff Topology BigOperators
namespace PoincareMT
namespace bmS
private theorem lDh
    {E F : Type*} [Qj E] [Qp ℝ E]
    [Qj F] [Qp ℝ F]
    {f : ℝ × E → F} (hf : Qo ℝ ∞ f) (m : ℕ) :
    Qo ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ m (fun x => f (p.1, x)) p.2) := by
  induction m with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp hf
  | succ m ih =>
    have hg : Qo ℝ ∞ (fun p : (ℝ × E) × E =>
        iteratedFDeriv ℝ m (fun x => f (p.1.1, x)) p.2) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have hd := hg.fderiv
      (f := fun (p : ℝ × E) y => iteratedFDeriv ℝ m (fun x => f (p.1, x)) y)
      (contDiff_snd : Qo ℝ ∞ (Prod.snd : ℝ × E → E))
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm.contDiff.comp hd
private theorem pbE
    {E : Type*} [Qj E] [Qp ℝ E]
    {ι : Type*} [Fintype ι] {f : ι → ℝ × E → ℝ}
    (hf : ∀ i, Qo ℝ ∞ (f i))
    {K : Set E} (hK : Qi K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, j ≤ m → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y => f i (s, y)) x‖ ≤ C := by
  classical
  choose A hA using fun i : ι × Fin (m + 1) =>
    (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      (lDh (hf i.1) (i.2 : ℕ)).continuous.continuousOn
  let C : ℝ := ∑ i : ι × Fin (m + 1), max (A i) 0
  refine ⟨C, Finset.sum_nonneg fun i _ => le_max_right _ _, ?_⟩
  intro i j hj s hs x hx
  let k : ι × Fin (m + 1) := (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact (hA k (s, x) ⟨hs, hx⟩).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun i _ => le_max_right (A i) 0) (Finset.mem_univ k)))
private theorem ina
    {E : Type*} [Qj E] [Qp ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℝ}
    (hA : ∀ a b, Qo ℝ ∞ (fun x => A x a b)) :
    Qo ℝ ∞ (fun x => (A x).det) := by
  have heq : (fun x => (A x).det) = fun x =>
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def]
  rw [heq]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA (σ i) i)
private theorem lDi
    {E : Type*} [Qj E] [Qp ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℝ}
    (hA : ∀ a b, Qo ℝ ∞ (fun x => A x a b))
    (hdet : ∀ x, (A x).det ≠ 0) (a b : ι) :
    Qo ℝ ∞ (fun x => (A x)⁻¹ a b) := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  apply ((ina hA).inv hdet).mul
  apply ina
  intro i j
  by_cases hi : i = b
  · subst i
    simpa only [Matrix.updateRow_self] using
      (contDiff_const (c := (Pi.single a (1 : ℝ) : ι → ℝ) j) :
        Qo ℝ ∞ (fun _ : E => (Pi.single a (1 : ℝ) : ι → ℝ) j))
  · simpa only [Matrix.updateRow_ne hi] using hA i j
private theorem pbF (q : aZ) (a b : Fin 3) :
    Qo ℝ ∞ (fun p : ℝ × n6 =>
      ab6 (-p.1 ^ 2) (chartAt (Qa ℝ (Fin 2)) q) p.2 a b) := by
  simp_rw [bS4]
  have hs : Qo ℝ ∞ (fun p : ℝ × n6 =>
      16 / (‖p.2.1‖ ^ 2 + 4) ^ 2) :=
    contDiff_const.div
      ((((contDiff_norm_sq ℝ).comp contDiff_snd.fst).add contDiff_const).pow 2)
      (fun p => by positivity)
  exact ((contDiff_const.mul (contDiff_const.sub (contDiff_fst.pow 2).neg)).mul hs
    |>.mul contDiff_const).add contDiff_const
private theorem pbG (q : aZ) (a b : Fin 3) :
    Qo ℝ ∞ (fun p : ℝ × n6 =>
      (ab6 (-p.1 ^ 2) (chartAt (Qa ℝ (Fin 2)) q) p.2)⁻¹ a b) :=
  lDi (pbF q)
    (fun p => fSJ (by nlinarith [sq_nonneg p.1]) q p.2) a b
private theorem v8X (q : aZ) (a b d : Fin 3) :
    Qo ℝ ∞ (fun p : ℝ × n6 =>
      akc (-p.1 ^ 2) (chartAt (Qa ℝ (Fin 2)) q) p.2 a b d) := by
  have hd (i j k : Fin 3) : Qo ℝ ∞ (fun p : ℝ × n6 =>
      fderiv ℝ (fun x => ab6 (-p.1 ^ 2)
        (chartAt (Qa ℝ (Fin 2)) q) x i j) p.2 (oK k)) := by
    have hg := (pbF q i j).comp
      ((contDiff_fst.fst : Qo ℝ ∞ (fun p : (ℝ × n6) ×
        n6 => p.1.1)).prodMk contDiff_snd)
    exact (hg.fderiv contDiff_snd (by simp)).clm_apply contDiff_const
  unfold akc
  exact contDiff_const.mul (ContDiff.sum fun j _ =>
    (pbG q a j).mul ((hd d j b).add (hd b j d) |>.sub (hd b d j)))
theorem v8R
    (q : aZ) {K : Set n6} (hK : Qi K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-1 : ℝ) 0, ∀ j, j ≤ m →
      ∀ a b d : Fin 3, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y =>
          akc u (chartAt (Qa ℝ (Fin 2)) q) y a b d) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := pbE
    (f := fun a : Fin 3 × Fin 3 × Fin 3 => fun p : ℝ × n6 =>
      akc (-p.1 ^ 2) (chartAt (Qa ℝ (Fin 2)) q)
        p.2 a.1 a.2.1 a.2.2)
    (fun a => v8X q a.1 a.2.1 a.2.2) hK m
  refine ⟨C, hC, ?_⟩
  intro u hu j hj a b d x hx
  have hs : Real.sqrt (-u) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).2 (by linarith [hu.1])⟩
  have heq : -(Real.sqrt (-u)) ^ 2 = u := by rw [Real.sq_sqrt (by linarith [hu.2])]; ring
  simpa only [heq] using hbound (a, b, d) j hj (Real.sqrt (-u)) hs x hx
theorem v8T
    (q : aZ) {K : Set n6} (hK : Qi K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-1 : ℝ) 0, ∀ a b : Fin 3, ∀ x ∈ K,
      ‖(ab6 u (chartAt (Qa ℝ (Fin 2)) q) x)⁻¹ a b‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := pbE
    (f := fun a : Fin 3 × Fin 3 => fun p : ℝ × n6 =>
      (ab6 (-p.1 ^ 2) (chartAt (Qa ℝ (Fin 2)) q) p.2)⁻¹ a.1 a.2)
    (fun a => pbG q a.1 a.2) hK 0
  refine ⟨C, hC, ?_⟩
  intro u hu a b x hx
  have hs : Real.sqrt (-u) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one).2 (by linarith [hu.1])⟩
  have heq : -(Real.sqrt (-u)) ^ 2 = u := by rw [Real.sq_sqrt (by linarith [hu.2])]; ring
  simpa only [heq, norm_iteratedFDeriv_zero] using
    hbound (a, b) 0 (le_refl _) (Real.sqrt (-u)) hs x hx
end bmS
end PoincareMT
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
namespace PoincareMT
private theorem pgk
    {E : Type*} [Qj E] [Qp ℝ E]
    {ι : Type*} [Fintype ι] {f : ι → E → ℝ}
    (hf : ∀ i, Qo ℝ ∞ (f i))
    {K : Set E} (hK : Qi K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, j ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C := by
  classical
  choose A hA using fun i : ι × Fin (m + 1) =>
    hK.exists_bound_of_continuousOn
      ((hf i.1).continuous_iteratedFDeriv (m := (i.2 : ℕ))
        (by exact_mod_cast le_top)).continuousOn
  let C : ℝ := ∑ i : ι × Fin (m + 1), max (A i) 0
  refine ⟨C, Finset.sum_nonneg fun i _ => le_max_right _ _, ?_⟩
  intro i j hj x hx
  let k : ι × Fin (m + 1) := (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact (hA k x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun i _ => le_max_right (A i) 0) (Finset.mem_univ k)))
private theorem lDb
    {E : Type*} [Qj E] [Qp ℝ E]
    {f : E → ℝ} {x : E} (hf : Qu ℝ ∞ f x) (v : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) x‖ ≤
      ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ (m + 1) f x‖ := by
  simpa only [norm_iteratedFDeriv_fderiv, Function.comp_def, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ v).norm_iteratedFDeriv_comp_left
      (hf.fderiv_right (m := ∞) (by simp)) (by exact_mod_cast le_top)
private theorem im9
    {E : Type*} [Qj E] [Qp ℝ E]
    {f g : E → ℝ} {x : E} (hf : Qu ℝ ∞ f x) (hg : Qu ℝ ∞ g x)
    (m : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (aO6 : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (bq4 : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ m * A * B := by
  have h := dDl hf hg m
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  calc
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖ ≤
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (aO6 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (by positivity))
        (bq4 (m - j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ m * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose m
private theorem lDc
    {E : Type*} [Qj E] [Qp ℝ E]
    {f g : E → ℝ} {x : E} (hf : Qu ℝ ∞ f x) (hg : Qu ℝ ∞ g x)
    (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => f y - g y) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  change ‖iteratedFDeriv ℝ m (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))]
  exact norm_sub_le _ _
private theorem fjY
    {E : Type*} [Qj E] [Qp ℝ E]
    {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, Qu ℝ ∞ (f i) x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => ∑ i, f i y) x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ m (f i) x‖ := by
  have heq := iteratedFDeriv_sum_apply
    (u := Finset.univ) (n := m)
    (fun i _ => (hf i).of_le (by exact_mod_cast le_top))
  have hfun : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    simp only [Finset.sum_apply]
  rw [hfun, heq]
  exact norm_sum_le _ _
private theorem wjS
    (q : aZ) {B : abl} {x : n6}
    (hB : ∀ a b : Fin 3, Qu ℝ ∞ (fun y =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) x)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Qu ℝ ∞ (fun y => abt 0
      (chartAt (Qa ℝ (Fin 2)) q) B k y a) x := by
  induction k with
  | zero => exact hB (a 0) (a 1)
  | succ k ih =>
    exact (((ih (fun i => a i.succ)).fderiv_right (by simp)).clm_apply contDiffAt_const).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (bqS (by norm_num) q j (a 0) (a i.succ)).contDiffAt.mul
          (ih (Function.update (fun l => a l.succ) i j)))
private theorem lDe
    (q₀ : aZ) {K : Set n6} (hK : Qi K)
    (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (B : abl)
      (x : n6), x ∈ K → ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qu ℝ ∞ (fun y =>
        vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
          ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) x) →
      (∀ j, j ≤ k + m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
            ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) x‖ ≤ A) →
      ∀ j, j ≤ m → ∀ a : Fin (2 + k) → Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => abt 0
          (chartAt (Qa ℝ (Fin 2)) q) B k y a) x‖ ≤ C * A := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro q B x hx A hA hs hb j hj a
    simpa only [abt, one_mul] using hb j (by simpa using hj) (a 0) (a 1)
  | succ k ih =>
    obtain ⟨C, hC, hCb⟩ := ih (m + 1)
    obtain ⟨D, hD, hDb⟩ := pgk
      (f := fun a : Fin 3 × Fin 3 × Fin 3 => fun y =>
        akc 0 (chartAt (Qa ℝ (Fin 2)) q₀) y a.1 a.2.1 a.2.2)
      (fun a => bqS (by norm_num) q₀ a.1 a.2.1 a.2.2) hK m
    let V : ℝ := ∑ i : Fin 3,
      ‖ContinuousLinearMap.apply ℝ ℝ (oK i)‖
    have hV : 0 ≤ V := Finset.sum_nonneg fun i _ =>
      norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (oK i))
    refine ⟨(V + (2 + k : ℕ) * 3 * (2 : ℝ) ^ m * D) * C, by positivity, ?_⟩
    intro q B x hx A hA hs hb j hj a
    let T := fun (b : Fin (2 + k) → Fin 3) y =>
      abt 0 (chartAt (Qa ℝ (Fin 2)) q) B k y b
    have hTs (b : Fin (2 + k) → Fin 3) : Qu ℝ ∞ (T b) x :=
      wjS q hs k b
    have hTb (l : ℕ) (hl : l ≤ m + 1) (b : Fin (2 + k) → Fin 3) :
        ‖iteratedFDeriv ℝ l (T b) x‖ ≤ C * A :=
      hCb q B x hx A hA hs (fun r hr => hb r (by omega)) l hl b
    let F := fun (i : Fin (2 + k)) (d : Fin 3) y =>
      akc 0 (chartAt (Qa ℝ (Fin 2)) q) y d (a 0) (a i.succ) *
        T (Function.update (fun l => a l.succ) i d) y
    have hFs (i : Fin (2 + k)) (d : Fin 3) : Qu ℝ ∞ (F i d) x :=
      (bqS (by norm_num) q d (a 0) (a i.succ)).contDiffAt.mul (hTs _)
    have hFb (i : Fin (2 + k)) (d : Fin 3) :
        ‖iteratedFDeriv ℝ j (F i d) x‖ ≤ ((2 : ℝ) ^ m * D * C) * A := by
      have hg (l : ℕ) (hl : l ≤ j) :
          ‖iteratedFDeriv ℝ l (fun y =>
            akc 0 (chartAt (Qa ℝ (Fin 2)) q)
              y d (a 0) (a i.succ)) x‖ ≤ D := by
        rw [fgO 0 q₀ q]
        exact hDb (d, a 0, a i.succ) l (hl.trans hj) x hx
      have hmul := im9
        (bqS (by norm_num) q d (a 0) (a i.succ)).contDiffAt
        (hTs (Function.update (fun l => a l.succ) i d)) j hD hg
        (fun l hl => hTb l (by omega) _)
      calc
        ‖iteratedFDeriv ℝ j (F i d) x‖ ≤ (2 : ℝ) ^ j * D * (C * A) := hmul
        _ ≤ (2 : ℝ) ^ m * D * (C * A) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hj) hD)
            (mul_nonneg hC hA)
        _ = ((2 : ℝ) ^ m * D * C) * A := by ring
    have hsum :
        ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ d, F i d y) x‖ ≤
          (2 + k : ℕ) * 3 * (((2 : ℝ) ^ m * D * C) * A) := by
      calc
        _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (fun y => ∑ d, F i d y) x‖ :=
          fjY (fun i => ContDiffAt.sum fun d _ => hFs i d) j
        _ ≤ ∑ i, ∑ d, ‖iteratedFDeriv ℝ j (F i d) x‖ :=
          Finset.sum_le_sum fun i _ => fjY (hFs i) j
        _ ≤ ∑ _i : Fin (2 + k), ∑ _d : Fin 3, (((2 : ℝ) ^ m * D * C) * A) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hFb i d
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hd :
        ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (T (fun i => a i.succ)) y
          (oK (a 0))) x‖ ≤ V * (C * A) := by
      apply (lDb (hTs _) _ j).trans
      apply mul_le_mul
      · exact Finset.single_le_sum (fun i _ =>
          norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (oK i)))
          (Finset.mem_univ (a 0))
      · exact hTb (j + 1) (by omega) _
      · exact norm_nonneg _
      · exact hV
    have hsub := lDc
      (f := fun y => fderiv ℝ (T (fun i => a i.succ)) y (oK (a 0)))
      (g := fun y => ∑ i, ∑ d, F i d y)
      (((hTs (fun i => a i.succ)).fderiv_right (by simp)).clm_apply contDiffAt_const)
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun d _ => hFs i d) j
    exact hsub.trans ((add_le_add hd hsum).trans_eq (by ring))
private theorem lDf
    {r : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ) (T : (Fin r → Fin 3) → ℝ)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hH : ∀ a b, ‖H a b‖ ≤ D) (hT : ∀ a, ‖T a‖ ≤ E) :
    (∑ a, ∑ b, (∏ i : Fin r, H (a i) (b i)) * T a * T b) ≤
      (∑ _a : Fin r → Fin 3, ∑ _b : Fin r → Fin 3, D ^ r) * E ^ 2 := by
  classical
  calc
    _ ≤ ∑ _a : Fin r → Fin 3, ∑ _b : Fin r → Fin 3, D ^ r * E ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have hp : ‖∏ i : Fin r, H (a i) (b i)‖ ≤ D ^ r := by
        rw [norm_prod]
        calc
          _ ≤ ∏ _i : Fin r, D :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hH _ _)
          _ = _ := by simp
      calc
        _ ≤ ‖(∏ i : Fin r, H (a i) (b i)) * T a * T b‖ := le_abs_self _
        _ = ‖∏ i : Fin r, H (a i) (b i)‖ * ‖T a‖ * ‖T b‖ := by rw [norm_mul, norm_mul]
        _ ≤ D ^ r * E * E := mul_le_mul
          (mul_le_mul hp (hT a) (norm_nonneg _) (pow_nonneg hD _))
          (hT b) (norm_nonneg _) (mul_nonneg (pow_nonneg hD _) hE)
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_mul]
theorem wjT
    {K : Set n6} (hK : Qi K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (B : abl)
      (x : n6), x ∈ K → ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qu ℝ ∞ (fun y =>
        vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
          ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) x) →
      (∀ j, j ≤ m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
            ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) x‖ ≤ A) →
      (∑ k ∈ Finset.range (m + 1),
        akP 0 (chartAt (Qa ℝ (Fin 2)) q) x
          (abt 0 (chartAt (Qa ℝ (Fin 2)) q) B k x))
        ≤ C * A ^ 2 := by
  classical
  rcases isEmpty_or_nonempty aZ with he | hn
  · let := he
    exact ⟨0, le_refl _, fun q => isEmptyElim q⟩
  let q₀ : aZ := hn.some
  obtain ⟨D, hD, hDb⟩ := pgk
    (f := fun a : Fin 3 × Fin 3 => fun x =>
      (ab6 0 (chartAt (Qa ℝ (Fin 2)) q₀) x)⁻¹ a.1 a.2)
    (fun a => lFx (by norm_num) q₀ a.1 a.2) hK 0
  choose C hC hCb using fun k : ℕ => lDe q₀ hK k 0
  let W : ℕ → ℝ := fun r => ∑ _a : Fin r → Fin 3, ∑ _b : Fin r → Fin 3, D ^ r
  have hW (r : ℕ) : 0 ≤ W r :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hD _
  refine ⟨∑ k ∈ Finset.range (m + 1), W (2 + k) * (C k) ^ 2,
    Finset.sum_nonneg (fun k _ => mul_nonneg (hW _) (sq_nonneg _)), ?_⟩
  intro q B x hx A hA hs hb
  have hG (a b : Fin 3) :
      ‖(ab6 0 (chartAt (Qa ℝ (Fin 2)) q) x)⁻¹ a b‖ ≤ D := by
    rw [lDg 0 q₀ q]
    simpa only [norm_iteratedFDeriv_zero] using hDb (a, b) 0 (le_refl _) x hx
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), W (2 + k) * (C k * A) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply lDf _ _ hD (mul_nonneg (hC _) hA) hG
      intro a
      have ht := hCb k q B x hx A hA hs
        (fun j hj => hb j (by have := Finset.mem_range.mp hk; omega)) 0 (le_refl _) a
      simpa only [norm_iteratedFDeriv_zero] using ht
    _ = (∑ k ∈ Finset.range (m + 1), W (2 + k) * (C k) ^ 2) * A ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
theorem pgl
    {J : Set ℝ} (hJ : Qi J) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : abl) (z : e8),
      z.2 ∈ J → ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qu ℝ ∞ (fun y =>
        vh B (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
          ab6 0 (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)) →
      (∀ j, j ≤ m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
            ab6 0 (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ A) →
      ah1 0 B m z ≤ C * A ^ 2 := by
  obtain ⟨C, hC, hb⟩ := wjT
    ((isCompact_singleton (x := (0 : Qa ℝ (Fin 2)))).prod hJ) m
  refine ⟨C, hC, ?_⟩
  intro B z hz A hA hs nQ
  have h := hb z.1 B (0, z.2) ⟨rfl, hz⟩ A hA hs nQ
  simpa only [ah1,
    Poincare.Geometry.Riemannian.akh.aLa] using h
end PoincareMT
end
section
set_option maxHeartbeats 500000
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.Calculus
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem wjz
    {a b : ℝ} {S : auw 3 a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {Φ : e8 → G.f9.carrier}
    (hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    (p : aZ) (q : ℕ → aZ)
    (hpq : ∀ i, ‖(q i : EuclideanSpace ℝ (Fin 3)) - p‖ < 1 / 2)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let U : Set n6 :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ univ
    let F : ℕ → n6 → G.f9.carrier :=
      fun i x => Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2)
    let A := fun i x =>
      ((S.flow (G.subsequence i)).w9 t).aiY
        (fun y => ((G.embedding i).toFun (0, F i y)).2) x -
      (G.m4.w9 t).aiY (F i) x
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (A i) W) ∧
    ∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ m (A i)) (fun _ => 0) atTop K := by
  let U : Set n6 :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3 ×ˢ univ
  let V : Set n6 :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ univ
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  have hV : IsOpen V := Metric.isOpen_ball.prod isOpen_univ
  let f := fun x : n6 =>
    Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm x.1, x.2)
  let F := fun i (x : n6) =>
    Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2)
  let c := fun i => eu7 p (q i)
  let A := fun i x =>
    ((S.flow (G.subsequence i)).w9 t).aiY
      (fun y => ((G.embedding i).toFun (0, F i y)).2) x -
    (G.m4.w9 t).aiY (F i) x
  let D := fun i x =>
    ((S.flow (G.subsequence i)).w9 t).aiY
      (fun y => ((G.embedding i).toFun (0, f (c i y))).2) x -
    (G.m4.w9 t).aiY (f ∘ c i) x
  let e : n6 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨bJd, dDp⟩ := G.wjA
    hzero e hU hV (hΦ.comp (byl p)).contMDiffOn
    (fun x hx => ⟨V, hV, hx, Eventually.of_forall fun i =>
      pbL p (q i) (hpq i)⟩)
    (fun K hK hKV m => by
      obtain ⟨C, _, hC⟩ := pbM
        p q hpq hK hKV m
      exact ⟨C, Eventually.of_forall hC⟩)
    (fun K hK hKV => by
      obtain ⟨T, hT, hTU, hmap⟩ := wjB
        p q hpq hK hKV
      exact ⟨T, hT, hTU, Eventually.of_forall hmap⟩) ht
  have heq (i : ℕ) : EqOn (D i) (A i) V := by
    intro x hx
    have hpair := pbO p (q i) (hpq i) hx
    have hf : (f ∘ c i) =ᶠ[𝓝 x] F i := hpair.fun_comp Φ
    have hsource : (fun y => ((G.embedding i).toFun (0, f (c i y))).2) =ᶠ[𝓝 x]
        (fun y => ((G.embedding i).toFun (0, F i y)).2) :=
      hf.fun_comp (fun z => ((G.embedding i).toFun (0, z)).2)
    exact congrArg₂ (fun v w => v - w)
      (((S.flow (G.subsequence i)).w9 t).jjq hsource)
      ((G.m4.w9 t).jjq hf)
  change (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (A i) W) ∧ _
  constructor
  · intro x hx
    obtain ⟨W, hW, hxW, hs⟩ := bJd x hx
    refine ⟨V ∩ W, hV.inter hW, ⟨hx, hxW⟩, ?_⟩
    exact hs.mono fun i hi => (hi.mono inter_subset_right).congr
      (fun y hy => (heq i hy.1).symm)
  · intro m K hK hKV
    exact (dDp m K hK hKV).congr (Eventually.of_forall fun i x hx =>
      (baA hV (heq i) m) (hKV hx))
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qg M] [Ql M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem lFZ
    {A B : Set M} (hdisj : Disjoint A B)
    (hcover : A ∪ B = N.lKᶜ) (φ : ℝ → ℝ) :
    N.aLr A (fun s => 1 - φ s) =
      fun x => 1 - N.aLr B φ x := by
  funext x
  by_cases hx : x ∈ N.carrier
  · simp only [N.gDw A _ hx,
      N.gDw B _ hx]
  · have byb : x ∈ A ∪ B := by
      rw [hcover]
      exact fun h => hx (N.lFt h)
    rcases byb with hxA | hxB
    · have hxB : x ∉ B := fun h => Set.disjoint_left.mp hdisj hxA h
      simp [aLr, hx, hxA, hxB]
    · have hxA : x ∉ A := fun h => Set.disjoint_left.mp hdisj h hxB
      simp [aLr, hx, hxA, hxB]
theorem wji
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (hneg : N.region (-N.epsilon⁻¹) 0 ⊆ B)
    (hpos : N.region 0 N.epsilon⁻¹ ⊆ A)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hφ : Qo ℝ ∞ φ) (hzero : ∀ s ≤ -L, φ s = 0)
    (hone : ∀ s, L ≤ s → φ s = 1) :
    Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ (N.aLr A (fun s => 1 - φ s)) := by
  rw [N.lFZ hdisj hcover]
  exact contMDiff_const.sub (N.pf0 hB hA hdisj.symm
    ((union_comm B A).trans hcover) hneg hpos hL hLe hφ hzero hone)
theorem wjj
    {A B : Set M} (hAc : Qi (closure A))
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (hpos : N.region 0 N.epsilon⁻¹ ⊆ A)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hzero : ∀ s ≤ -L, φ s = 0) :
    Qt (fun x => 1 - N.aLr A (fun s => 1 - φ s) x) := by
  rw [N.lFZ hdisj hcover]
  simp only [sub_sub_cancel]
  exact N.wjb hAc hdisj.symm
    ((union_comm B A).trans hcover) hpos hL hLe hzero
theorem wjk
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (hneg : N.region (-N.epsilon⁻¹) 0 ⊆ B)
    (hpos : N.region 0 N.epsilon⁻¹ ⊆ A)
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hzero : ∀ s ≤ -L, φ s = 0) (hone : ∀ s, L ≤ s → φ s = 1)
    {x : M} (hx : x ∉ N.carrier) :
    ∃ c : ℝ, N.aLr A (fun s => 1 - φ s) =ᶠ[𝓝 x] fun _ => c := by
  obtain ⟨c, he⟩ := N.pf5 hB hA
    hdisj.symm ((union_comm B A).trans hcover) hneg hpos hL hLe hzero hone hx
  refine ⟨1 - c, ?_⟩
  rw [N.lFZ hdisj hcover]
  filter_upwards [he] with y hy
  rw [hy]
theorem wjl
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    (hdisj : Disjoint A B) (hcover : A ∪ B = N.lKᶜ)
    (kF :
      (N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B) ∨
      (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A))
    (hAc : Qi (closure A))
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hφ : Qo ℝ ∞ φ) (hrange : ∀ s, φ s ∈ Icc 0 1)
    (hzero : ∀ s ≤ -L, φ s = 0) (hone : ∀ s, L ≤ s → φ s = 1) :
    ∃ ψ : ℝ → ℝ,
      ((N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B ∧ ψ = φ) ∨
        (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A ∧
          ψ = fun s => 1 - φ s)) ∧
      Qo ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc 0 1) ∧
      Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ (N.aLr A ψ) ∧
      Qt (fun x => 1 - N.aLr A ψ x) ∧
      ∀ x ∉ N.carrier, ∃ c : ℝ, N.aLr A ψ =ᶠ[𝓝 x] fun _ => c := by
  rcases kF with ⟨hneg, hpos⟩ | ⟨hneg, hpos⟩
  · exact ⟨φ, Or.inl ⟨hneg, hpos, rfl⟩, hφ, hrange,
      N.pf0 hA hB hdisj hcover hneg hpos hL hLe hφ hzero hone,
      N.wja hAc hdisj hcover hneg hL hLe hone,
      fun _ hx => N.pf5 hA hB hdisj hcover
        hneg hpos hL hLe hzero hone hx⟩
  · refine ⟨(fun s => 1 - φ s), Or.inr ⟨hneg, hpos, rfl⟩,
      contDiff_const.sub hφ, ?_,
      N.wji hA hB hdisj hcover hneg hpos
        hL hLe hφ hzero hone,
      N.wjj hAc hdisj hcover hpos
        hL hLe hzero,
      fun _ hx => N.wjk
        hA hB hdisj hcover hneg hpos hL hLe hzero hone hx⟩
    intro s
    exact ⟨sub_nonneg.mpr (hrange s).2, by linarith [(hrange s).1]⟩
end PoincareMT.d9
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.d9
local instance : Bundle.RiemannianBundle
    (aiK : e8 → Type _) :=
  ⟨a6J.toRiemannianMetric⟩
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem jBN
    (N : d9 g) {z : e8}
    (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {k : ℕ} (hk : k ≤ ⌊N.epsilon⁻¹⌋₊) :
    akP 0
        (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0
          (chartAt (Qa ℝ (Fin 2)) z.1)
          N.azh k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) < N.epsilon ^ 2 := by
  rcases N.esV with ⟨_, ⟨bound, hbound, nQ⟩⟩
  have hterm :
      akP 0
          (chartAt (Qa ℝ (Fin 2)) z.1)
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
          (abt 0
            (chartAt (Qa ℝ (Fin 2)) z.1)
            N.azh k
            (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) ≤
        ah1 0 N.azh
          ⌊N.epsilon⁻¹⌋₊ z := by
    dsimp only [ah1]
    apply Finset.single_le_sum (f := fun j =>
      akP 0
        (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0
          (chartAt (Qa ℝ (Fin 2)) z.1)
          N.azh j
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)))
    · intro j hj
      exact cl6 z.1
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0
          (chartAt (Qa ℝ (Fin 2)) z.1)
          N.azh j
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2))
    · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)
  exact lt_of_le_of_lt hterm (lt_of_le_of_lt (nQ z hz) hbound)
theorem wko
    (N : d9 g) {z : e8}
    (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    akP 0
        (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0
          (chartAt (Qa ℝ (Fin 2)) z.1)
          N.azh 1
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) < N.epsilon ^ 2 := by
  apply N.jBN hz
  apply (Nat.one_le_floor_iff _).mpr
  exact (one_le_inv₀ N.epsilon_pos).mpr
    (le_trans (le_of_lt N.aiJ) (by norm_num))
theorem wkp
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : Fin 3 → aiK
      ((chartAt (Qa ℝ (Fin 2)) q).symm
        (chartAt (Qa ℝ (Fin 2)) q q), s)) :
    |c00
      (abt 0
        (chartAt (Qa ℝ (Fin 2)) q)
        N.azh 1
          (chartAt (Qa ℝ (Fin 2)) q q, s))
      (ctJ q (chartAt (Qa ℝ (Fin 2)) q q, s)) v| ≤
      N.epsilon * ∏ r, ‖v r‖ := by
  let b := ctJ q
    (chartAt (Qa ℝ (Fin 2)) q q, s)
  let : FiniteDimensional ℝ
      (aiK ((chartAt (Qa ℝ (Fin 2)) q).symm
        (chartAt (Qa ℝ (Fin 2)) q q), s)) :=
    Module.Finite.of_basis b
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) := by
    ext i j
    simp only [Matrix.of_apply, b]
    rw [cgj, cgj]
    change a6J.inner _ _ _ = _
    exact dRn q
      (chartAt (Qa ℝ (Fin 2)) q q, s) i j
  apply fgM
    (c00
      (abt 0
        (chartAt (Qa ℝ (Fin 2)) q)
        N.azh 1
          (chartAt (Qa ℝ (Fin 2)) q q, s)) b) b N.epsilon_pos.le
  have hnorm := N.wko
    (z := ((chartAt (Qa ℝ (Fin 2)) q).symm
      (chartAt (Qa ℝ (Fin 2)) q q), s)) hs
  have hq : (chartAt (Qa ℝ (Fin 2)) q).symm
      (chartAt (Qa ℝ (Fin 2)) q q) = q :=
    (chartAt (Qa ℝ (Fin 2)) q).left_inv
      (mem_chart_source _ q)
  rw [hq] at hnorm
  rw [a99]
  simpa only [dRo, akP,
    Matrix.of_apply, b, cgj] using hnorm.le
end PoincareMT.d9
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem jB3
    {z : e8} (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : aiK z) :
    |N.azh z v v - ada 0 z v v| ≤
      N.epsilon * ada 0 z v v := by
  let : Bundle.RiemannianBundle (aiK : e8 → Type _) :=
    ⟨a6J.toRiemannianMetric⟩
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  let x : e8 := (c.symm p.1, p.2)
  let b := ctJ z.1 p
  let : FiniteDimensional ℝ (aiK x) := Module.Finite.of_basis b
  let D := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO x
  let A : aiK x →ₗ[ℝ] aiK x →ₗ[ℝ] ℝ :=
    (N.scale⁻¹ ^ 2) • (g.inner (N.cO x)).toBilinForm.comp
      D.toLinearMap D.toLinearMap - (a6J.inner x).toBilinForm
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) = ab6 0 c p := by
    ext i j
    simp only [Matrix.of_apply, b, cgj]
    exact dRn z.1 p i j
  have hcoef (i j : Fin 3) : A (b i) (b j) =
      vh N.azh c p i j -
        ab6 0 c p i j := by
    change N.scale⁻¹ ^ 2 * oP g N.cO x
      (b i) (b j) - a6J.inner x (b i) (b j) = _
    rw [b6z]
    simp only [b, cgj]
    rfl
  have hA : (∑ i : Fin 2 → Fin 3, ∑ j : Fin 2 → Fin 3,
      (∏ r, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ (i r) (j r)) *
        A (b (i 0)) (b (i 1)) * A (b (j 0)) (b (j 1))) ≤ N.epsilon ^ 2 := by
    simp only [a99, hcoef]
    exact (N.pfM hz).le
  have hx : x = z := by
    apply Prod.ext
    · exact c.left_inv (mem_chart_source _ z.1)
    · rfl
  have hbound : ∀ w : aiK x,
      |N.azh x w w - ada 0 x w w| ≤
        N.epsilon * ada 0 x w w := by
    intro w
    have h := pfN A b
      N.epsilon_pos.le hA w
    change |N.azh x w w - a6J.inner x w w| ≤
      N.epsilon * a6J.inner x w w at h
    simpa only [b6z] using h
  have aWT : ∀ w : aiK z,
      |N.azh z w w - ada 0 z w w| ≤
        N.epsilon * ada 0 z w w := by
    exact Eq.mp (congrArg (fun y : e8 =>
      ∀ w : aiK y,
        |N.azh y w w - ada 0 y w w| ≤
          N.epsilon * ada 0 y w w) hx) hbound
  exact aWT v
theorem bAA
    {z : e8} (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : aiK z) :
    (1 - N.epsilon) * N.scale ^ 2 * ada 0 z v v ≤
        oP g N.cO z v v ∧
      oP g N.cO z v v ≤
        (1 + N.epsilon) * N.scale ^ 2 * ada 0 z v v := by
  have h := abs_le.mp (N.jB3 hz v)
  dsimp only [azh] at h
  have hs : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
  have hcancel : N.scale ^ 2 * (N.scale⁻¹ ^ 2 *
      oP g N.cO z v v) =
      oP g N.cO z v v := by
    field_simp [N.iO.ne']
  have hlo := mul_le_mul_of_nonneg_left h.1 hs.le
  have hhi := mul_le_mul_of_nonneg_left h.2 hs.le
  constructor <;> nlinarith [hcancel]
end PoincareMT.d9
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
def cBw : Measure e8 := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  exact aHr.e6
namespace d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def fTk (z w : e8) : ℝ≥0∞ := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  exact adk aHr N.acG z w
theorem wii
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ z ∈ N.acG, ∀ v : aiK z,
      a ^ 2 * ada 0 z v v ≤
          oP g N.cO z v v ∧
        oP g N.cO z v v ≤
          b ^ 2 * ada 0 z v v)
    {z w : e8} (hz : z ∈ N.acG) (hw : w ∈ N.acG) :
    ENNReal.ofReal a * N.fTk z w ≤
        adk g N.carrier (N.cO z) (N.cO w) ∧
      adk g N.carrier (N.cO z) (N.cO w) ≤
        ENNReal.ofReal b * N.fTk z w := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  have azZ := N.lC5 ha.le hb.le hbound
  have yQ := N.pfO ha (fun x hx v ↦ (azZ x hx v).1)
  constructor
  · have hh := g.imN aHr
      N.rO (N.iom.of_le (by simp))
      N.aa3 (inv_pos.mpr ha) yQ (N.cO z) (N.cO w)
    rw [N.aib hz, N.aib hw] at hh
    change N.fTk z w ≤ _ at hh
    calc
      ENNReal.ofReal a * N.fTk z w ≤
          ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ *
            adk g N.carrier (N.cO z) (N.cO w)) :=
        mul_le_mul_right hh _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le,
          mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
  · exact aHr.imN g
      N.aJf (N.fSE.of_le (by simp))
      (fun _ hx ↦ N.acj hx) hb (fun x hx v ↦ (azZ x hx v).2) z w
variable [T3Space M] [Qg M] [Ql M]
theorem wij
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbound : ∀ z ∈ N.acG, ∀ v : aiK z,
      a ^ 2 * ada 0 z v v ≤
          oP g N.cO z v v ∧
        oP g N.cO z v v ≤
          b ^ 2 * ada 0 z v v)
    {A : Set e8} (hA : MeasurableSet A) (hAN : A ⊆ N.acG) :
    ENNReal.ofReal a ^ 3 * cBw A ≤
        g.e6 (N.cO '' A) ∧
      g.e6 (N.cO '' A) ≤
        ENNReal.ofReal b ^ 3 * cBw A := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  have azZ := N.lC5 ha.le hb.le hbound
  have yQ := N.pfO ha (fun x hx v ↦ (azZ x hx v).1)
  constructor
  · have hh := aHr.joa g
      N.aMz (N.iom.of_le (by simp))
      (inv_pos.mpr ha) yQ hA hAN
    change cBw A ≤
      ENNReal.ofReal a⁻¹ ^ 3 * g.e6 (N.cO '' A) at hh
    calc
      ENNReal.ofReal a ^ 3 * cBw A ≤
          ENNReal.ofReal a ^ 3 * (ENNReal.ofReal a⁻¹ ^ 3 *
            g.e6 (N.cO '' A)) := mul_le_mul_right hh _
      _ = _ := by rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul ha.le,
          mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_pow, one_mul]
  · exact aHr.ckW g
      N.aMz N.aJf subset_rfl
      (N.fSE.of_le (by simp)) hb (fun x hx v ↦ (azZ x hx v).2) hA hAN
end d9
end PoincareMT
end
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaI.Bootstrap
variable {E V : Type*} [Qj E] [Qp ℝ E]
  [Qj V] [Qp ℝ V]
noncomputable def ebx : V →L[ℝ] (ℝ × E →L[ℝ] V) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × E) V (ContinuousLinearMap.fst ℝ ℝ E)
noncomputable def eby : (E →L[ℝ] V) →L[ℝ] (ℝ × E →L[ℝ] V) :=
  (ContinuousLinearMap.compL ℝ (ℝ × E) E V).flip (ContinuousLinearMap.snd ℝ ℝ E)
theorem lN2 {f : ℝ × E → V} {z : ℝ × E}
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z = ebx (E := E) (deriv (fun t => f (t, z.2)) z.1) +
      eby (fderiv ℝ (fun x => f (z.1, x)) z.2) := by
  have ht := (hf.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have hx := (hf.hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
  dsimp only [Function.comp_def, id_eq] at ht hx
  apply ContinuousLinearMap.ext
  intro v
  rw [ht, hx]
  change fderiv ℝ f z v = v.1 • fderiv ℝ f z (1, 0) + fderiv ℝ f z (0, v.2)
  rw [← map_smul, ← map_add]
  congr 1
  ext <;> simp
theorem zmN {f : ℝ × E → V}
    {J : Set ℝ} {U : Set E} (hf : ContDiffOn ℝ ∞ f (J ×ˢ U))
    (hJ : IsOpen J) (hU : IsOpen U) {z : ℝ × E} (hz : z ∈ J ×ˢ U) (m : ℕ) :
    ‖iteratedFDeriv ℝ (m + 1) f z‖ ≤
      ‖ebx (E := E) (V := V)‖ *
        ‖iteratedFDeriv ℝ m (fun w : ℝ × E => deriv (fun t => f (t, w.2)) w.1) z‖ +
      ‖eby (E := E) (V := V)‖ *
        ‖iteratedFDeriv ℝ m (fun w : ℝ × E => fderiv ℝ (fun x => f (w.1, x)) w.2) z‖ := by
  have ht := (aaI.qke hf hJ hU).contDiffAt
    ((hJ.prod hU).mem_nhds hz)
  have hx := (aaI.qkf hf hJ hU).contDiffAt
    ((hJ.prod hU).mem_nhds hz)
  have heq : fderiv ℝ f =ᶠ[𝓝 z] (fun w : ℝ × E =>
      ebx (E := E) (deriv (fun t => f (t, w.2)) w.1) +
      eby (fderiv ℝ (fun x => f (w.1, x)) w.2)) := by
    filter_upwards [(hJ.prod hU).mem_nhds hz] with w hw
    exact lN2 ((hf.contDiffAt ((hJ.prod hU).mem_nhds hw)).differentiableAt
      (by simp))
  rw [← norm_iteratedFDeriv_fderiv, (heq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  have hadd := fun_iteratedFDeriv_add_apply
    (((ebx (E := E) (V := V)).contDiff.contDiffAt.comp z ht).of_le
      (show (m : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))
    (((eby (E := E) (V := V)).contDiff.contDiffAt.comp z hx).of_le
      (show (m : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))
  dsimp only [Function.comp_def] at hadd
  rw [hadd]
  apply (norm_add_le _ _).trans
  exact add_le_add
    ((ebx (E := E) (V := V)).norm_iteratedFDeriv_comp_left ht (by exact_mod_cast le_top))
    ((eby (E := E) (V := V)).norm_iteratedFDeriv_comp_left hx (by exact_mod_cast le_top))
theorem clv.zmO {α : Type*} {l : Filter α}
    {f : α → ℝ × E → V} {J : α → Set ℝ} {U : α → Set E} {S : α → Set (ℝ × E)}
    (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (J a ×ˢ U a))
    (hJ : ∀ a, IsOpen (J a)) (hU : ∀ a, IsOpen (U a))
    (hS : ∀ a, S a ⊆ J a ×ˢ U a) {m : ℕ}
    (ht : clv l S
      (fun a z => deriv (fun t => f a (t, z.2)) z.1) m)
    (hx : clv l S
      (fun a z => fderiv ℝ (fun x => f a (z.1, x)) z.2) m) :
    clv l S f (m + 1) := by
  obtain ⟨Bt, hBt, ht⟩ := ht
  obtain ⟨Bx, hBx, hx⟩ := hx
  refine ⟨‖ebx (E := E) (V := V)‖ * Bt +
    ‖eby (E := E) (V := V)‖ * Bx, by positivity, ?_⟩
  filter_upwards [ht, hx] with a hat hax z hz
  exact (zmN (hf a) (hJ a) (hU a) (hS a hz) m).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hat z hz) (norm_nonneg (ebx (E := E) (V := V))))
      (mul_le_mul_of_nonneg_left (hax z hz) (norm_nonneg (eby (E := E) (V := V)))))
end PoincareMT.aaI.Bootstrap
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : OpenPartialHomeomorph (Qa ℝ (Fin n)) M)
  (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem wlM {x : Qa ℝ (Fin n)} {τ : ℝ}
    (hx : x ∈ e.source) (hτ : -τ ∈ interior J) :
    Qz (fun σ => density F e (x, σ))
      ((F.connection (-τ)).aF (e x) * density F e (x, τ)) τ := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have h := F.pg0 hτ
    (F.connection (-τ)).bRZ e x
    (hD.mfderiv_injective hx)
  have hn := h.comp τ (hasDerivAt_id τ).neg
  simpa only [Function.comp_def, density, id_eq, neg_mul, mul_neg, neg_neg,
    mul_one] using hn
theorem lGE {z : l9 n} (hz : z ∈ domain J e) :
    Canonical.ait (density F e) z =
      (F.connection (-z.2)).aF (e z.1) * density F e z := by
  have h := ((dlh F e he hei).contDiffAt
    ((cyL e).mem_nhds hz)).differentiableAt (by simp)
  have hd := h.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  exact hd.unique (wlM F e he hei hz.1 hz.2)
end PoincareMT.bY.aAD
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem oJB {g : RiemannianMetric n M}
    (D : aO g) (m : ℕ) :
    vX
      (D.aaC D.wX m) := by
  induction m with
  | zero => exact isSmoothCovariantTensor_riemannEvaluation D
  | succ m ih =>
    exact aBA D ih
private theorem uS5
    (F : bY n M J) (m : ℕ) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    let D := F.connection t
    HasDerivAt
      (fun s ↦ ((F.connection s).aah m x) ^ 2)
      (2 * (∑ a : Fin (4 + m) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
        (F.connection t).aaC
          (F.connection t).wX m x
            (fun i ↦ (F.metric t).orthonormalBasis x (a i)) *
        ((F.connection t).agS
          ((F.connection t).aaC
            (F.connection t).wX m) x
            (fun i ↦ (F.metric t).orthonormalBasis x (a i)) +
          cQ7 (F.connection t) m x
            (fun i ↦ (F.metric t).orthonormalBasis x (a i)))) +
        2 * (∑ j : Fin (4 + m),
          ∑ a : Fin (4 + m) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
          ∑ l : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
            (F.connection t).e4 x
              ((F.metric t).orthonormalBasis x (a j))
              ((F.metric t).orthonormalBasis x l) *
            (F.connection t).aaC
              (F.connection t).wX m x
              (fun i ↦ (F.metric t).orthonormalBasis x (a i)) *
            (F.connection t).aaC
              (F.connection t).wX m x
              (fun i ↦ (F.metric t).orthonormalBasis x
                (Function.update a j l i)))) t := by
  classical
  let D := F.connection t
  let T : ℝ → r6 n M (4 + m) :=
    fun s ↦ (F.connection s).aaC
      (F.connection s).wX m
  let P : (Fin (4 + m) → TangentSpace (𝓡 n) x) → ℝ := fun v ↦
    D.agS (D.aaC D.wX m) x v +
      cQ7 D m x v
  have bnV (s : ℝ) : vX (T s) := by
    exact oJB (F.connection s) m
  have aLS (v : Fin (4 + m) → TangentSpace (𝓡 n) x) :
      HasDerivAt (fun s ↦ T s x v) (P v) t := by
    simpa only [T, P] using uSt F m ht x v
  have h := lho F T bnV ht x P aLS
  change HasDerivAt (fun s ↦ ((F.connection s).aah m x) ^ 2) _ t at h
  simpa only [T, D, P, aO.agS,
    aO.aah, Fin.cons_zero, Fin.cons_succ] using h
theorem uS6
    {g : RiemannianMetric n M} (D : aO g) (m : ℕ) (x : M) :
    c0w g
        (D.aaC D.wX m)
        (cQ7 D m) x ≤
      D.aah m x *
        ((Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
          (cHU m : ℝ) *
          (∑ i ∈ Finset.range (m + 1),
            D.aah i x *
              D.aah (m - i) x)) := by
  classical
  let Nm := D.aah m x
  have hNm : 0 ≤ Nm := by
    dsimp [Nm, aO.aah, RiemannianMetric.acp]
    exact Real.sqrt_nonneg _
  have ckz := uS7 (g := g)
    (D.aaC D.wX m)
    (cQ7 D m) x
  have cO6 : g.acp
      (D.aaC D.wX m) x = Nm := by
    change D.aah m x = Nm
    rfl
  rw [cO6] at ckz
  have uS8 := uSM D m x
  calc
    c0w g
        (D.aaC D.wX m)
        (cQ7 D m) x ≤
      |c0w g
        (D.aaC D.wX m)
        (cQ7 D m) x| := le_abs_self _
    _ ≤ Nm * g.acp (cQ7 D m) x := by
      simpa only [aO.aah] using ckz
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left uS8 hNm
theorem uS4
    (F : bY n M J) (m : ℕ) {t : ℝ} (ht : t ∈ interior J) (x : M)
    {C : ℝ}
    (ibu :
      2 * (∑ j : Fin (4 + m),
        ∑ a : Fin (4 + m) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        ∑ l : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
          (F.connection t).e4 x
            ((F.metric t).orthonormalBasis x (a j))
            ((F.metric t).orthonormalBasis x l) *
          (F.connection t).aaC
            (F.connection t).wX m x
            (fun i ↦ (F.metric t).orthonormalBasis x (a i)) *
          (F.connection t).aaC
            (F.connection t).wX m x
            (fun i ↦ (F.metric t).orthonormalBasis x
              (Function.update a j l i))) ≤
      C * (F.connection t).aah 0 x *
        ((F.connection t).aah m x) ^ 2) :
    derivWithin
      (fun s ↦ ((F.connection s).aah m x) ^ 2) J t ≤
      (F.connection t).laplacian
        (fun y ↦ ((F.connection t).aah m y) ^ 2) x -
      2 * ((F.connection t).aah (m + 1) x) ^ 2 +
      2 * (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        (cHU m : ℝ) *
        (F.connection t).aah m x *
          (∑ i ∈ Finset.range (m + 1),
            (F.connection t).aah i x *
            (F.connection t).aah (m - i) x) +
      C * (F.connection t).aah 0 x *
        ((F.connection t).aah m x) ^ 2 := by
  classical
  let D := F.connection t
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty :=
    hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hderiv :=
    (uS5 F m ht x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_convex hconv hne t (interior_subset ht))
  have bqm : vX
      (D.aaC D.wX m) :=
    oJB D m
  have cGC := lhp D bqm x
  change D.laplacian (fun y ↦ (D.aah m y) ^ 2) x = _ at cGC
  change D.laplacian (fun y ↦ (D.aah m y) ^ 2) x =
    2 * c0w (F.metric t)
        (D.aaC D.wX m)
        (D.agS (D.aaC
          D.wX m)) x +
      2 * (D.aah (m + 1) x) ^ 2 at cGC
  simp only [c0w] at cGC
  simp only [mul_add, Finset.sum_add_distrib] at hderiv
  have hpair := uS6 D m x
  simp only [c0w] at hpair
  dsimp only [D] at hderiv cGC hpair ibu ⊢
  linarith
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem uW4
    (g : RiemannianMetric n M) (x : M) : g.edist x x = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) x x = 0
  exact Manifold.riemannianEDist_self
private theorem ibY
    (g : RiemannianMetric n M) (x y z : M) :
    g.edist x z ≤ g.edist x y + g.edist y z := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) x z ≤
    Manifold.riemannianEDist (𝓡 n) x y +
      Manifold.riemannianEDist (𝓡 n) y z
  exact Manifold.riemannianEDist_triangle
theorem uVb [T2Space M]
    {T K alpha r q delta : ℝ} (F : bY n M (Icc 0 T))
    (hK : 0 < K) (hr : 0 < r) (hdelta : 0 < delta)
    (hT0 : 0 ≤ T) (hT : T ≤ alpha / K) (p x : M)
    (hcompact : Qi (closure ((F.metric 0).ball p r)))
    (hRm : ∀ t ∈ Icc 0 T, ∀ y ∈ (F.metric 0).ball p r,
      (F.connection t).iQ y ≤ K)
    (hx : x ∈ (F.metric 0).ball p q)
    (aby : q + delta ≤ r) :
    ∃ R : ℝ, 0 < R ∧ R < 3 * delta / 4 ∧
      Qi {y | (F.metric 0).edist x y ≤ ENNReal.ofReal R} ∧
      {y | (F.metric 0).edist x y ≤ ENNReal.ofReal R} ⊆
        (F.metric 0).ball p (q + 3 * delta / 4) ∧
      ∀ t ∈ Icc 0 T,
        closure ((F.metric t).ball x
          (Real.exp (-(n : ℝ) * alpha) * delta / 4)) ⊆
          {y | (F.metric 0).edist x y ≤ ENNReal.ofReal R} := by
  have hx' : (F.metric 0).edist p x < ENNReal.ofReal q := hx
  have hq : 0 < q := by
    by_contra hq
    have hq0 : q ≤ 0 := le_of_not_gt hq
    have hzero : ENNReal.ofReal q = 0 := ENNReal.ofReal_eq_zero.mpr hq0
    rw [hzero] at hx'
    exact (not_lt_of_ge bot_le) hx'
  have hball : (F.metric 0).ball x delta ⊆
      (F.metric 0).ball p r := by
    intro y hy
    change (F.metric 0).edist x y < ENNReal.ofReal delta at hy
    have htri := ibY (F.metric 0) p x y
    have hsum : (F.metric 0).edist p x +
        (F.metric 0).edist x y <
        ENNReal.ofReal q + ENNReal.ofReal delta := by
      exact (ENNReal.add_lt_add_right (a := (F.metric 0).edist x y)
        (b := (F.metric 0).edist p x) (c := ENNReal.ofReal q)
        (ne_top_of_lt hy) hx').trans
        (ENNReal.add_lt_add_left (a := ENNReal.ofReal q)
          (b := (F.metric 0).edist x y) (c := ENNReal.ofReal delta)
          ENNReal.ofReal_ne_top hy)
    have hsum' : (F.metric 0).edist p x +
        (F.metric 0).edist x y < ENNReal.ofReal (q + delta) := by
      rw [← ENNReal.ofReal_add hq.le hdelta.le] at hsum
      exact hsum
    have hqr : ENNReal.ofReal (q + delta) ≤ ENNReal.ofReal r :=
      ENNReal.ofReal_le_ofReal aby
    change (F.metric 0).edist p y < ENNReal.ofReal r
    exact htri.trans_lt (hsum'.trans_le hqr)
  have uW5 :
      IsCompact (closure ((F.metric 0).ball x delta)) := by
    apply hcompact.of_isClosed_subset isClosed_closure
    exact (closure_mono hball)
  have uW6 : ∀ t ∈ Icc 0 T, ∀ y ∈ (F.metric 0).ball x delta,
      (F.connection t).iQ y ≤ K := by
    intro t ht y hy
    exact hRm t ht y (hball hy)
  have uW7 : x ∈ (F.metric 0).ball x (delta / 2) := by
    change (F.metric 0).edist x x < ENNReal.ofReal (delta / 2)
    rw [uW4]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨R, aja, dl9, uW8, o7, an1⟩ :=
    liU F hK hdelta hT0 hT x
      uW5 uW6 x uW7
  refine ⟨R, aja, dl9, uW8, ?_, an1⟩
  intro y hy
  have hy' : (F.metric 0).edist x y ≤ ENNReal.ofReal R := hy
  have ae1J : R < delta := by linarith
  have hxy : (F.metric 0).edist x y < ENNReal.ofReal (3 * delta / 4) :=
    hy'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 dl9)
  have htri := ibY (F.metric 0) p x y
  have hsum : (F.metric 0).edist p x +
      (F.metric 0).edist x y <
      ENNReal.ofReal q + ENNReal.ofReal (3 * delta / 4) := by
    exact (ENNReal.add_lt_add_right (a := (F.metric 0).edist x y)
      (b := (F.metric 0).edist p x) (c := ENNReal.ofReal q)
      (ne_top_of_lt hxy) hx').trans
      (ENNReal.add_lt_add_left (a := ENNReal.ofReal q)
        (b := (F.metric 0).edist x y)
        (c := ENNReal.ofReal (3 * delta / 4)) ENNReal.ofReal_ne_top hxy)
  have hsum' : (F.metric 0).edist p x +
      (F.metric 0).edist x y < ENNReal.ofReal (q + 3 * delta / 4) := by
    rw [← ENNReal.ofReal_add hq.le (by positivity : 0 ≤ 3 * delta / 4)] at hsum
    exact hsum
  change (F.metric 0).edist p y < ENNReal.ofReal (q + 3 * delta / 4)
  exact htri.trans_lt hsum'
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 800000 in
theorem uWJ [T2Space M]
    (D : aO g) (p q : M) {R K b C₁ C₂ G ε : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hb : 0 < b) (hcap : 1 ≤ b * R)
    (hcompact : Qi (closure (g.ball p R)))
    (hRm : ∀ y ∈ g.ball p R, D.iQ y ≤ K)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hG : 0 ≤ G)
    (aDT : ∀ s : ℝ, -C₁ ≤ deriv aXe s ∧
      deriv aXe s ≤ 0 ∧
      |deriv (deriv aXe) s| ≤ C₂ ∧
      (deriv aXe s) ^ 2 ≤ G * aXe s)
    (hpos : 0 < aXe (b * bmF g p R q))
    (hε : 0 < ε) :
    ∃ (V : Set M) (v : M → ℝ), IsOpen V ∧ q ∈ V ∧
      Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ v V ∧
      v q = aXe (b * bmF g p R q) ∧
      (∀ᶠ y in 𝓝 q, v y ≤ aXe (b * bmF g p R y)) ∧
      aOX g v q ≤
        G * b ^ 2 * aXe (b * bmF g p R q) ∧
      -D.laplacian v q ≤
        (2 * (n : ℝ) * C₁ + C₂) * b ^ 2 + C₁ * (n : ℝ) * K + ε := by
  have hlt : b * bmF g p R q < 1 := by
    by_contra hn
    have hz := liN (le_of_not_gt hn)
    exact (ne_of_gt hpos) hz
  have aV6 : q ∈ g.ball p R := by
    by_contra hq
    have he := ibX hR.le (le_of_not_gt hq)
    rw [he] at hlt
    exact (not_lt_of_ge hcap) hlt
  have hdist := gwD aV6
  by_cases kF : b * bmF g p R q < 1 / 2
  · have heq : aXe (b * bmF g p R q) = 1 :=
      jze kF.le
    have hcont : Qq (fun y => b * bmF g p R y) :=
      continuous_const.mul (liL g p R)
    have acP : ∀ᶠ y in 𝓝 q, b * bmF g p R y < 1 / 2 :=
      hcont.continuousAt.eventually (gt_mem_nhds kF)
    refine ⟨univ, fun _ => 1, isOpen_univ, mem_univ q, contMDiffOn_const,
      heq.symm, ?_, ?_, ?_⟩
    · filter_upwards [acP] with y hy
      rw [jze hy.le]
    · have hz : aOX g (fun _ : M => (1 : ℝ)) q = 0 := by
        simp [aOX, mvfderiv_const]
      rw [hz]
      exact mul_nonneg (mul_nonneg hG (sq_nonneg b)) hpos.le
    · have hz : D.laplacian (fun _ : M => (1 : ℝ)) q = 0 := by
        simp [aO.laplacian, aO.k8,
          aO.axg, mvfderiv_const]
      rw [hz, neg_zero]
      positivity
  · have gwE : 1 / 2 ≤ b * (g.edist p q).toReal := by
      simpa only [hdist] using le_of_not_gt kF
    have hd : 0 < (g.edist p q).toReal := by
      apply (mul_pos_iff_of_pos_left hb).mp
      linarith only [gwE]
    have hδ : 0 < ε / (C₁ * b) := div_pos hε (mul_pos hC₁ hb)
    obtain ⟨U, u, hU, hqU, hu, huq, j4, oR, ab7⟩ :=
      liC D p q R K hcompact aV6 hd hK
        hRm (ε / (C₁ * b)) hδ
    have oKW : 0 < u q := huq.symm ▸ hd
    have c9V : Qy u q := hu.continuousOn.continuousAt (hU.mem_nhds hqU)
    have jhE : ∀ᶠ y in 𝓝 q, 0 < u y := c9V.eventually (lt_mem_nhds oKW)
    have hφ : Qo ℝ ∞ (fun s : ℝ => aXe (b * s)) :=
      ffR.comp (contDiff_const.mul contDiff_id)
    have huv : u q = bmF g p R q := huq.trans hdist.symm
    have hκ : 0 ≤ (n : ℝ) * K := mul_nonneg (Nat.cast_nonneg n) hK
    have hcomp := uWK D hU hu hqU hb hκ hδ.le
      hC₁.le hC₂ hG (aDT (b * u q)) oKW
      (by simpa only [huq] using gwE)
      (by simpa only [huv] using hlt.le) oR
      (by simpa only [huq] using ab7)
    refine ⟨U, fun y => aXe (b * u y), hU, hqU,
      hφ.contMDiff.comp_contMDiffOn hu, ?_, ?_, ?_, ?_⟩
    · exact congrArg (fun s : ℝ => aXe (b * s)) huv
    · filter_upwards [hU.mem_nhds hqU, jhE] with y hyU hypos
      have hle : bmF g p R y ≤ u y :=
        ENNReal.toReal_le_of_le_ofReal hypos.le
          ((min_le_left _ _).trans (j4 y hyU))
      exact liO (mul_le_mul_of_nonneg_left hle hb.le)
    · simpa only [huv] using hcomp.1
    · have zL : C₁ * b * (ε / (C₁ * b)) = ε := by
        field_simp [ne_of_gt hC₁, ne_of_gt hb]
      simpa only [zL, mul_assoc] using hcomp.2
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def bLT (D : aO g) :
    r6 n M 3 := fun x v =>
  -D.j7 D.v9 x ![v 0, v 1, v 2] -
    D.j7 D.v9 x ![v 1, v 0, v 2] +
    D.j7 D.v9 x ![v 2, v 0, v 1]
theorem oJG (D : aO g) (x : M)
    (a b c : Qb (𝓡 n) x) :
    D.bLT x ![a, b, c] =
      -D.j7 D.v9 x ![a, b, c] -
        D.j7 D.v9 x ![b, a, c] +
        D.j7 D.v9 x ![c, a, b] := rfl
theorem ibv (D : aO g) :
    vX D.bLT := by
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  have h := D.a3P D.c7i
  convert ((h.const_mul (-1)).sub (h.perm (Equiv.swap 0 1))).add (h.perm σ) using 1
  funext x v
  have h0 : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
  have h1 : ![v 1, v 0, v 2] = v ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have h2 : ![v 2, v 0, v 1] = v ∘ σ := by
    ext i; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
  simp only [bLT, h0, h1, h2, neg_one_mul]
private theorem uTp {S T : r6 n M 1}
    (hS : vX S) (hT : vX T)
    (x : M) (heq : ∀ i, S x ![g.orthonormalBasis x i] =
      T x ![g.orthonormalBasis x i]) (v : Fin 1 → Qb (𝓡 n) x) :
    S x v = T x v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hS.1 x
  obtain ⟨B, hB⟩ := hT.1 x
  let a := A.toLinearMap v 0
  let b := B.toLinearMap v 0
  have ha (w : Qb (𝓡 n) x) : a w = S x ![w] := by
    change A (Function.update v 0 w) = _
    rw [hA]
    congr 1
    ext i; fin_cases i; simp
  have hb (w : Qb (𝓡 n) x) : b w = T x ![w] := by
    change B (Function.update v 0 w) = _
    rw [hB]
    congr 1
    ext i; fin_cases i; simp
  have he : a = b := (g.orthonormalBasis x).toBasis.ext (fun i => by
    simpa only [ha, hb, OrthonormalBasis.coe_toBasis] using heq i)
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, ← ha, ← hb, he]
theorem uTq (D : aO g) :
    g.ak7 D.bLT = fun _ _ => 0 := by
  funext x v
  have hz : vX (n := n) (k := 1) (fun (_ : M) _ => (0 : ℝ)) := by
    simpa only [zero_mul] using
      ((fFx D.atH).const_mul 0)
  apply uTp (g := g)
    (D.ibv.ak7 (g := g)) hz x ?_ v
  intro j
  change (∑ i, D.bLT x
    ![g.orthonormalBasis x i, g.orthonormalBasis x i, g.orthonormalBasis x j]) = 0
  simp only [D.oJG, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [D.cPG
    D.bRZ x (g.orthonormalBasis x _) (g.orthonormalBasis x _)
      (g.orthonormalBasis x j)]
  change -(∑ i, D.dxk x i j i) -
    (∑ i, D.dxk x i j i) + (∑ i, D.dxk x j i i) = 0
  rw [D.g7P D.bRZ,
    D.jf3 D.bRZ]
  ring
theorem uTr (D : aO g)
    (x : M) (u : Qb (𝓡 n) x) :
    (∑ i, D.bLT x
      ![g.orthonormalBasis x i, u, g.orthonormalBasis x i]) =
      -mvfderiv (𝓡 n) D.aF x u := by
  simp only [D.oJG, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [D.e9n
    D.bRZ]
  simp_rw [D.cPG
    D.bRZ x (g.orthonormalBasis x _) (g.orthonormalBasis x _) u]
  ring
theorem uRz
    (D : aO g) (x : M) (u v : Qb (𝓡 n) x) :
    (∑ i, D.j7 D.bLT x
      ![u, g.orthonormalBasis x i, g.orthonormalBasis x i, v]) = 0 := by
  have h := D.cq1 D.ibv x u ![v]
  rw [D.uTq] at h
  change D.j7 (fun _ _ => 0) x ![u, v] =
    (∑ i, D.j7 D.bLT x
      ![u, g.orthonormalBasis x i, g.orthonormalBasis x i, v]) at h
  rw [← h]
  simp [j7, mvfderiv_const]
theorem uRA
    (D : aO g) (x : M) (u v : Qb (𝓡 n) x) :
    (∑ i, D.j7 D.bLT x
      ![u, g.orthonormalBasis x i, v, g.orthonormalBasis x i]) =
      -D.k8 D.aF x u v := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let T : r6 n M 3 := fun y w => D.bLT y (w ∘ σ)
  have hp (y : M) (a b c : Qb (𝓡 n) y) :
      ![a, b, c] ∘ σ = ![a, c, b] := by
    ext i; fin_cases i <;> simp [σ, Equiv.swap_apply_def]
  have htrace : g.ak7 T = fun y w => -mvfderiv (𝓡 n) D.aF y (w 0) := by
    funext y w
    change (∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i, w 0]) = _
    simp only [T, hp]
    exact D.uTr y (w 0)
  have h := D.cq1
    (D.ibv.perm σ) x u ![v]
  change D.j7 (g.ak7 T) x ![u, v] = _ at h
  rw [htrace] at h
  have hd (a b c : Qb (𝓡 n) x) :
      D.j7 T x ![u, a, b, c] =
        D.j7 D.bLT x ![u, a, c, b] := by
    rw [show T = (fun y w => D.bLT y (w ∘ σ)) from rfl,
      D.bpY]
    change D.j7 D.bLT x
      (Fin.cons u (![a, b, c] ∘ σ)) = _
    rw [hp]
    rfl
  change _ = ∑ i, D.j7 T x
    ![u, g.orthonormalBasis x i, g.orthonormalBasis x i, v] at h
  simp only [hd] at h
  rw [← h]
  have hn := congrArg (fun S => S x ![u, v])
    (D.d41
      (fFx D.atH) (-1))
  simpa only [neg_one_mul, ← D.kP9,
    eJK] using hn
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow}
  {aNP : cRb D.flow W}
theorem uZ3
    (Q : dBl D W aNP)
    (bhg : ffZ.{u})
    {hT : esv Q ∈ D.flow.vO}
    (J : fMX D W aNP Q.ff0
      (esv Q) hT) :
    bLW (cRd.profile (fMY Q J bhg)
      (ff1 Q J bhg) (d7G Q J bhg).2.estimate)
      (esv Q) < 0 := by
  change (d7G Q J bhg).1.width (a7T J.P) *
      Real.rpow ((1 + 4 * esv Q) / (1 + 4 * (0 : ℝ))) ((3 : ℝ) / 4) +
        2 * Real.pi * Real.rpow (1 + 4 * (0 : ℝ)) ((1 : ℝ) / 4) *
          Real.rpow (1 + 4 * esv Q) ((3 : ℝ) / 4) -
        2 * Real.pi * (1 + 4 * esv Q) < 0
  rw [uZ1]
  exact (oL0 (jzy Q) (oLZ Q)).2
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem u0x
    (ag7 : aVC.{u})
    (aPI : bR3.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN) :
    daU ag7 aPI ari := by
  intro M _ _ _ a b P C
  refine ⟨{
    gwX := ?_
    oMe := u0y ag7 aPI ari P C
    jzK := u0z ag7 P }⟩
  intro t
  exact (ljX ag7 aPI ari P C).width t |>.nonnegative
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private noncomputable def cgd {g : RiemannianMetric n M}
    (D : aO g) (x : M) (v : Fin 4 → Qb (𝓡 n) x) : ℝ :=
  D.aua x (v 0) (v 1) (v 2) (v 3) -
    D.aua x (v 0) (v 1) (v 3) (v 2) -
    D.aua x (v 0) (v 3) (v 1) (v 2) +
    D.aua x (v 0) (v 2) (v 1) (v 3)
private theorem lk2
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (v : Fin 4 → TangentSpace (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
    D.aMV x (v 0) (v 1) (v 2) (v 3) =
      2 * cgd D x v -
        ∑ j : Fin 4, ∑ l : Fin d,
          D.e4 x (v j) (b l) *
            D.wX x (Function.update v j (b l)) := by
  classical
  simp [aO.aMV, cgd,
    Fin.sum_univ_four, aO.wX,
    Finset.sum_add_distrib, Function.update]
set_option maxHeartbeats 1200000 in
private theorem gxu
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (i j k l : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
    let b := g.orthonormalBasis x
    |D.jW x (b i) (b j) (b k) (b l)| ≤ D.iQ x := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  let R (i j k l : Fin d) := D.jW x (b i) (b j) (b k) (b l)
  have hN : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  have oOD (p q r : Fin d) : 0 ≤ ∑ s : Fin d, (R p q r s) ^ 2 :=
    Finset.sum_nonneg fun s _ => sq_nonneg (R p q r s)
  have oOE (p q : Fin d) :
      0 ≤ ∑ r : Fin d, ∑ s : Fin d, (R p q r s) ^ 2 :=
    Finset.sum_nonneg fun r _ => oOD p q r
  have oOF (p : Fin d) :
      0 ≤ ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d, (R p q r s) ^ 2 :=
    Finset.sum_nonneg fun q _ => oOE p q
  have b94 : (D.iQ x) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (R i j k l) ^ 2 := by
    change (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      ∑ l : Fin d, (R i j k l) ^ 2)) ^ 2 = _
    exact Real.sq_sqrt (Finset.sum_nonneg fun p _ => oOF p)
  have d7w : (R i j k l) ^ 2 ≤
      ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d, (R p q r s) ^ 2 := by
    calc
      _ ≤ ∑ s : Fin d, (R i j k s) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun s : Fin d => (R i j k s) ^ 2)
          (fun s _ => sq_nonneg (R i j k s)) (Finset.mem_univ l)
      _ ≤ ∑ r : Fin d, ∑ s : Fin d, (R i j r s) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun r : Fin d => ∑ s : Fin d, (R i j r s) ^ 2)
          (fun r _ => oOD i j r) (Finset.mem_univ k)
      _ ≤ ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d, (R i q r s) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun q : Fin d => ∑ r : Fin d, ∑ s : Fin d, (R i q r s) ^ 2)
          (fun q _ => oOE i q) (Finset.mem_univ j)
      _ ≤ ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d, (R p q r s) ^ 2 :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun p : Fin d => ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
            (R p q r s) ^ 2)
          (fun p _ => oOF p)
          (Finset.mem_univ i)
  have hAbs : |R i j k l| ^ 2 ≤ (D.iQ x) ^ 2 := by
    rw [sq_abs]
    exact d7w.trans_eq b94.symm
  change |R i j k l| ≤ D.iQ x
  nlinarith only [hAbs, abs_nonneg (R i j k l), hN]
private theorem jAR
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (i j k l : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
    let b := g.orthonormalBasis x
    |D.aua x (b i) (b j) (b k) (b l)| ≤
      (n : ℝ) ^ 2 * (D.iQ x) ^ 2 := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  let N := D.iQ x
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hdim : d = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have d7w (p q : Fin d) :
      |D.jW x (b i) (b p) (b j) (b q) *
        D.jW x (b k) (b p) (b l) (b q)| ≤ N ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (gxu D x i p j q)
      (gxu D x k p l q) (abs_nonneg _) hN
  change |D.aua x (b i) (b j) (b k) (b l)| ≤ (n : ℝ) ^ 2 * N ^ 2
  calc
    _ = |∑ p : Fin d, ∑ q : Fin d,
        D.jW x (b i) (b p) (b j) (b q) *
          D.jW x (b k) (b p) (b l) (b q)| := rfl
    _ ≤ ∑ p : Fin d, |∑ q : Fin d,
        D.jW x (b i) (b p) (b j) (b q) *
          D.jW x (b k) (b p) (b l) (b q)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin d, ∑ q : Fin d,
        |D.jW x (b i) (b p) (b j) (b q) *
          D.jW x (b k) (b p) (b l) (b q)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin d, ∑ _q : Fin d, N ^ 2 :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => d7w p q
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hdim]
      ring
private theorem u6c
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (a : Fin 4 → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
    let b := g.orthonormalBasis x
    |cgd D x (fun i => b (a i))| ≤
      4 * (n : ℝ) ^ 2 * (D.iQ x) ^ 2 := by
  let b := g.orthonormalBasis x
  obtain ⟨h1l, h1u⟩ := abs_le.mp (jAR D x (a 0) (a 1) (a 2) (a 3))
  obtain ⟨h2l, h2u⟩ := abs_le.mp (jAR D x (a 0) (a 1) (a 3) (a 2))
  obtain ⟨h3l, h3u⟩ := abs_le.mp (jAR D x (a 0) (a 3) (a 1) (a 2))
  obtain ⟨h4l, h4u⟩ := abs_le.mp (jAR D x (a 0) (a 2) (a 1) (a 3))
  change |D.aua x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) -
      D.aua x (b (a 0)) (b (a 1)) (b (a 3)) (b (a 2)) -
      D.aua x (b (a 0)) (b (a 3)) (b (a 1)) (b (a 2)) +
      D.aua x (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3))| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith only [h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u]
private theorem lk3
    {g : RiemannianMetric n M} (D : aO g) (x : M) :
    let b := g.orthonormalBasis x
    let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
    4 * (∑ a : Fin 4 → Fin d,
      D.wX x (fun i => b (a i)) *
        cgd D x (fun i => b (a i))) ≤
      16 * (n : ℝ) ^ 6 * (D.iQ x) ^ 3 := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  let N := D.iQ x
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hdim : d = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have d7w (a : Fin 4 → Fin d) :
      D.wX x (fun i => b (a i)) *
        cgd D x (fun i => b (a i)) ≤
          N * (4 * (n : ℝ) ^ 2 * N ^ 2) := by
    calc
      _ ≤ |D.wX x (fun i => b (a i)) *
          cgd D x (fun i => b (a i))| := le_abs_self _
      _ = |D.wX x (fun i => b (a i))| *
          |cgd D x (fun i => b (a i))| := abs_mul _ _
      _ ≤ _ := mul_le_mul
        (gxu D x (a 0) (a 1) (a 2) (a 3))
        (u6c D x a) (abs_nonneg _) hN
  change 4 * (∑ a : Fin 4 → Fin d,
      D.wX x (fun i => b (a i)) *
        cgd D x (fun i => b (a i))) ≤ 16 * (n : ℝ) ^ 6 * N ^ 3
  calc
    _ ≤ 4 * (∑ _a : Fin 4 → Fin d, N * (4 * (n : ℝ) ^ 2 * N ^ 2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => d7w a) (by norm_num)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hdim, nsmul_eq_mul, Nat.cast_pow]
      ring
private theorem lk4
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
    HasDerivAt (fun s => ((F.connection s).iQ x) ^ 2)
      (2 * c0w (F.metric t) D.wX
          (D.agS D.wX) x +
        4 * (∑ a : Fin 4 -> Fin d,
          D.wX x (fun i => b (a i)) *
            cgd D x (fun i => b (a i)))) t := by
  classical
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  let P : (Fin 4 -> TangentSpace (𝓡 n) x) -> ℝ := fun v =>
    D.agS D.wX x v +
      D.aMV x (v 0) (v 1) (v 2) (v 3)
  have htime (v : Fin 4 -> TangentSpace (𝓡 n) x) :
      HasDerivAt (fun s => (F.connection s).wX x v) (P v) t := by
    have lk5 : ![v 0, v 1, v 2, v 3] = v := by
      funext i
      fin_cases i <;> rfl
    have hv := (F.ffD t (interior_subset ht) x
      (v 0) (v 1) (v 2) (v 3)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    simpa only [aO.wX, P, D, lk5] using hv
  have hnorm := lho F
    (fun s => (F.connection s).wX)
    (fun s => isSmoothCovariantTensor_riemannEvaluation (F.connection s)) ht x P htime
  change HasDerivAt (fun s => ((F.connection s).aah 0 x) ^ 2)
    _ t at hnorm
  have hfun : (fun s => ((F.connection s).aah 0 x) ^ 2) =
      (fun s => ((F.connection s).iQ x) ^ 2) := by
    funext s
    rw [(F.connection s).aXU x]
  rw [hfun] at hnorm
  apply hnorm.congr_deriv
  change
    2 * (∑ a : Fin 4 → Fin d,
      D.wX x (fun i => b (a i)) *
        (D.agS D.wX x (fun i => b (a i)) +
          D.aMV x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)))) +
      2 * (∑ j : Fin 4, ∑ a : Fin 4 → Fin d, ∑ l : Fin d,
        D.e4 x (b (a j)) (b l) *
          D.wX x (fun i => b (a i)) *
          D.wX x (fun i => b (Function.update a j l i))) = _
  have bCc (a : Fin 4 → Fin d) (j : Fin 4) (l : Fin d) :
      Function.update (fun i => b (a i)) j (b l) =
        (fun i => b (Function.update a j l i)) := by
    exact (Function.comp_update b a j l).symm
  have u6g (a : Fin 4 → Fin d) :
      D.aMV x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) =
        2 * cgd D x (fun i => b (a i)) -
          ∑ j : Fin 4, ∑ l : Fin d,
            D.e4 x (b (a j)) (b l) *
              D.wX x (Function.update (fun i => b (a i)) j (b l)) := by
    simpa only [b] using
      (lk2 D x (fun i => b (a i)))
  have a2z (a : Fin 4 → Fin d) :
      D.aMV x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) =
        2 * cgd D x (fun i => b (a i)) -
          ∑ j : Fin 4, ∑ l : Fin d,
            D.e4 x (b (a j)) (b l) *
              D.wX x (fun i => b (Function.update a j l i)) := by
    rw [u6g]
    simp only [bCc]
  simp_rw [a2z]
  have hsum :
      (∑ a : Fin 4 → Fin d,
        D.wX x (fun i => b (a i)) *
          (∑ j : Fin 4, ∑ l : Fin d,
            D.e4 x (b (a j)) (b l) *
              D.wX x (fun i => b (Function.update a j l i)))) =
      ∑ j : Fin 4, ∑ a : Fin 4 → Fin d, ∑ l : Fin d,
        D.e4 x (b (a j)) (b l) *
          D.wX x (fun i => b (a i)) *
          D.wX x (fun i => b (Function.update a j l i)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro l hl
    ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hsum]
  have hB :
      (∑ a : Fin 4 → Fin d,
        D.wX x (fun i => b (a i)) *
          (2 * cgd D x (fun i => b (a i)))) =
      2 * (∑ a : Fin 4 → Fin d,
        D.wX x (fun i => b (a i)) *
          cgd D x (fun i => b (a i))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  simp only [c0w]
  rw [hB]
  ring
private theorem lk6
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    derivWithin
      (fun s => ((F.connection s).iQ x) ^ 2) J t <=
      (F.connection t).laplacian
        (fun y => ((F.connection t).iQ y) ^ 2) x -
      2 * ((F.connection t).aah 1 x) ^ 2 +
      16 * (n : ℝ) ^ 6 * ((F.connection t).iQ x) ^ 3 := by
  classical
  let hconv : Convex ℝ J := F.interval.convex
  let hne : (interior J).Nonempty :=
    hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  let hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex hconv hne
  have hderiv := (lk4 F ht x).hasDerivWithinAt.derivWithin
    (hJ t (interior_subset ht))
  have cGC := lhp
    (D := F.connection t)
    (isSmoothCovariantTensor_riemannEvaluation (F.connection t)) x
  change (F.connection t).laplacian
      (fun y => ((F.connection t).aah 0 y) ^ 2) x = _ at cGC
  simp only [aO.aXU] at cGC
  change (F.connection t).laplacian
      (fun y => ((F.connection t).iQ y) ^ 2) x =
      2 * c0w (F.metric t) (F.connection t).wX
          ((F.connection t).agS (F.connection t).wX) x +
        2 * ((F.connection t).aah 1 x) ^ 2 at cGC
  have aQ9 := lk3 (F.connection t) x
  dsimp only at hderiv aQ9
  linarith
private theorem jAS
    (F : bY n M J) (x : M) :
    ContDiffOn ℝ ∞
      (fun s => ((F.connection s).iQ x) ^ 2) J := by
  have sO : Qf 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun s : ℝ => (s, x)) := contMDiff_id.prodMk contMDiff_const
  have h := (contMDiffOn_flow_curvatureDerivativeEnergy F 0).comp sO.contMDiffOn
    (show Set.MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ Set.univ) from
      fun _ hs => ⟨hs, Set.mem_univ x⟩)
  simpa only [Function.comp_def, aO.aXU] using h.contDiffOn
private theorem u6h
    (F : bY n M J) (x : M) :
    Qn
      (fun t => derivWithin
        (fun s => ((F.connection s).iQ x) ^ 2) J t) J := by
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty :=
    hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  exact (jAS F x).continuousOn_derivWithin
    (uniqueDiffOn_convex hconv hne) (by simp)
set_option maxHeartbeats 800000 in
private theorem lk7
    (F : bY n M J) (x : M) :
    Qn
      (fun t => (F.connection t).laplacian
          (fun y => ((F.connection t).iQ y) ^ 2) x -
        2 * ((F.connection t).aah 1 x) ^ 2 +
        16 * (n : ℝ) ^ 6 * ((F.connection t).iQ x) ^ 3) J := by
  have hE0 := contMDiffOn_flow_curvatureDerivativeEnergy F 0
  have hE1 := contMDiffOn_flow_curvatureDerivativeEnergy F 1
  have oOG : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ((F.connection p.1).iQ p.2) ^ 2)
      (J ×ˢ Set.univ) := by
    simpa only [aO.aXU] using hE0
  have bgJ := eOj F (q :=
      fun p : ℝ × M => ((F.connection p.1).iQ p.2) ^ 2) oOG
  have lk8 : Qf 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ => (t, x)) := contMDiff_id.prodMk contMDiff_const
  have sO : Qn (fun t : ℝ => (t, x)) J :=
    lk8.continuous.continuousOn
  have jyP := bgJ.comp sO (fun _ ht => ⟨ht, Set.mem_univ x⟩)
  have u6i : Qn
      (fun t : ℝ => ((F.connection t).aah 1 x) ^ 2) J :=
    (hE1.comp lk8.contMDiffOn (fun _ ht => ⟨ht, Set.mem_univ x⟩)).continuousOn
  have oOH : Qn
      (fun t : ℝ => ((F.connection t).iQ x) ^ 2) J :=
    (oOG.comp lk8.contMDiffOn (fun _ ht => ⟨ht, Set.mem_univ x⟩)).continuousOn
  have hNx : Qn
      (fun t : ℝ => (F.connection t).iQ x) J := by
    have yT := oOH.sqrt
    apply yT.congr
    intro t ht
    change (F.connection t).iQ x =
      Real.sqrt (((F.connection t).iQ x) ^ 2)
    rw [Real.sqrt_sq_eq_abs]
    exact (abs_of_nonneg (show 0 ≤ (F.connection t).iQ x
      from Real.sqrt_nonneg _)).symm
  have u6j : Qn
      (fun t : ℝ => ((F.connection t).iQ x) ^ 3) J := by
    have hprod := hNx.mul oOH
    apply hprod.congr
    intro t ht
    change (F.connection t).iQ x ^ 3 =
      (F.connection t).iQ x *
        (F.connection t).iQ x ^ 2
    ring
  have htwo : Qn (fun _ : ℝ => (2 : ℝ)) J := continuousOn_const
  have hcoef : Qn (fun _ : ℝ => 16 * (n : ℝ) ^ 6) J := continuousOn_const
  exact (jyP.sub (htwo.mul u6i)).add (hcoef.mul u6j)
theorem idq
    (F : bY n M J) {t : ℝ} (ht : t ∈ J) (x : M) :
    derivWithin
      (fun s => ((F.connection s).iQ x) ^ 2) J t <=
      (F.connection t).laplacian
        (fun y => ((F.connection t).iQ y) ^ 2) x -
      2 * ((F.connection t).aah 1 x) ^ 2 +
      16 * (n : ℝ) ^ 6 * ((F.connection t).iQ x) ^ 3 := by
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty :=
    hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hdense : J ⊆ closure (interior J) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have lhH : ContinuousWithinAt
      (fun t => derivWithin
        (fun s => ((F.connection s).iQ x) ^ 2) J t)
      (interior J) t :=
    ((u6h F x) t ht).mono
      (interior_subset : interior J ⊆ J)
  have lhI : ContinuousWithinAt
      (fun t => (F.connection t).laplacian
          (fun y => ((F.connection t).iQ y) ^ 2) x -
        2 * ((F.connection t).aah 1 x) ^ 2 +
        16 * (n : ℝ) ^ 6 * ((F.connection t).iQ x) ^ 3)
      (interior J) t :=
    ((lk7 F x) t ht).mono
      (interior_subset : interior J ⊆ J)
  exact ContinuousWithinAt.closure_le (hdense ht) lhH lhI
    (fun s hs => lk6 F hs x)
end PoincareMT.aaH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qg M] [Ql M] {I : mO}
theorem lk0
    (acC : avd.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I) (t : I.domain) :
    aI5 (F.metric t.val)
      ((a4j F P).slices t.val).abN
      (P.product.ag2 t) 1 := by
  apply acC.bkE M ((a4j F P).slices t.val).Point
    (F.metric t.val) ((a4j F P).slices t.val).abN
    (P.product.ag2 t) 1 zero_lt_one
  intro x v w
  simpa only [one_mul] using! P.product.dBx t x v w
variable [SecondCountableTopology M]
theorem oOz
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    (T : I.domain) (p : M) {r : ℝ} (hr : 0 < r)
    (K : mO)
    (hK : K.domain = Icc (T.val - r ^ 2) T.val)
    (hKI : K.domain ⊆ I.domain)
    (kq : ∀ s ∈ K.domain, ∀ q ∈ (F.metric T.val).ball p r,
      (F.connection s).iQ q ≤ r⁻¹ ^ 2) :
    ∃ U : TopologicalSpace.Opens M,
      Nonempty (byh (a4j F P) T.val
        (P.product.ag2 T p) r K U) := by
  let G := a4j F P
  let U : TopologicalSpace.Opens M :=
    ⟨(F.metric T.val).ball p r, aaH.bcl (F.metric T.val) p r⟩
  obtain ⟨e1, he1⟩ := P.product.compatible.fgq M I K hKI
    P.product.amx
  obtain ⟨e2, he2⟩ := P.product.compatible.fgr M K e1 U
  obtain ⟨g⟩ := P.product.compatible.d7P U K e2
  have he (s : (G.oZ.interval K).Point) (q : U) :
      e2.tol9 (s, q) = P.product.amx.tol9
        (⟨s.val, hKI s.property⟩, q.val) := by
    rw [he2, he1]
    rfl
  let f : U → (G.slices T.val).Point := P.product.ag2 T ∘ Subtype.val
  have hf : Qf (𝓡 n) (𝓡 n) ∞ f :=
    (P.product.ag2 T).contMDiff.comp contMDiff_subtype_val
  have hbase : T.val ∈ K.domain := by
    rw [hK]
    exact ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩
  refine ⟨U, ⟨{
    radius_pos := hr
    dQ7 := hK
    aKG := hbase
    embedding := e2
    metric := g
    aSP := f
    d7Q :=
      (P.product.ag2 T).toHomeomorph.isEmbedding.comp .subtypeVal
    da4 := ?_
    based := ?_
    ic9 := hf.contMDiffOn
    jAF := ?_
    apC := ?_
  }⟩⟩
  · have hrange : range f = P.product.ag2 T '' (F.metric T.val).ball p r := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q.val, q.property, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩
    rw [hrange]
    simpa using! (lk0 acC F P T).ceW p r
  · intro q
    change e2.tol9 (⟨T.val, hbase⟩, q) =
      (P.product.ag2 T q.val).val
    rw [he, P.product.bIM, P.product.b1d]
  · intro q
    have hd := mfderiv_comp q
      ((P.product.ag2 T).contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    change mfderiv (𝓡 n) (𝓡 n) f q = _ at hd
    rw [hd]
    exact ((P.product.ag2 T).mfderivToContinuousLinearEquiv
      (by simp) q.val).injective.comp (Poincare.l9.Realization.gxt U q)
  · intro s q
    rw [he]
    have hc := (lkW j5 F P).bEU
      ⟨s.val, hKI s.property⟩ q.val
    exact hc.symm.le.trans (kq s.val s.property q.val q.property)
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T r : ℝ} {x : (G.slices T).Point} {K : mO}
  {C : Type u} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  [T2Space C] [SecondCountableTopology C]
theorem oOi
    (B : byh G T x r K C) (hQ : 0 < r⁻¹ ^ 2) :
    (alD (r⁻¹ ^ 2) hQ (T - r ^ 2) K).domain = Set.Icc 0 1 := by
  rw [u5s, B.dQ7]
  change (bLZ (r⁻¹ ^ 2) hQ (T - r ^ 2)) ''
    Set.Icc (T - r ^ 2) T = _
  rw [OrderIso.image_Icc]
  simp only [oOk, afw, sub_self, mul_zero]
  congr 1
  field_simp [B.radius_pos.ne']
  ring
theorem u5p
    (B : byh G T x r K C)
    (F : bY n C K.domain)
    (hRm : ∀ (t : (G.oZ.interval K).Point) (c : C),
      (F.connection t.val).iQ c =
        bfH G.wC (B.embedding.tol9 (t, c)))
    (hQ : 0 < r⁻¹ ^ 2)
    (R : bIN F (r⁻¹ ^ 2) hQ (T - r ^ 2))
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (c : C) :
    (R.flow.connection s).iQ c ≤ 1 := by
  let : Qx C :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) C
  let : Qg C := borel C
  let : Ql C := ⟨rfl⟩
  have hsR : s ∈ (alD (r⁻¹ ^ 2) hQ (T - r ^ 2) K).domain := by
    rwa [oOi B hQ]
  have ht := (a4i (r⁻¹ ^ 2) hQ (T - r ^ 2) K s).mp hsR
  have hbound : (F.connection (am6 (r⁻¹ ^ 2) (T - r ^ 2) s)).iQ c
      ≤ r⁻¹ ^ 2 := by
    rw [hRm ⟨_, ht⟩ c]
    exact B.apC ⟨_, ht⟩ c
  have jg := (R.ctA s).bEU
    (F.connection (am6 (r⁻¹ ^ 2) (T - r ^ 2) s))
    (R.flow.connection s) c
  change (R.flow.connection s).iQ c = _ at jg
  rw [jg, div_le_iff₀ hQ, one_mul]
  exact hbound
theorem u5t
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (F : bY n C K.domain) (d7 : F.metric = B.metric.metric)
    (hRm : ∀ (t : (G.oZ.interval K).Point) (c : C),
      (F.connection t.val).iQ c =
        bfH G.wC (B.embedding.tol9 (t, c)))
    (hQ : 0 < r⁻¹ ^ 2)
    (R : bIN F (r⁻¹ ^ 2) hQ (T - r ^ 2)) (c d : C) :
    (G.slices T).abN.edist (B.aSP c) (B.aSP d) ≤
      ENNReal.ofReal (r * Real.exp (n : ℝ)) * (R.flow.metric 0).edist c d := by
  let : Qx C :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) C
  let : Qg C := borel C
  let : Ql C := ⟨rfl⟩
  have ha : T - r ^ 2 ∈ K.domain := by
    rw [B.dQ7]
    exact ⟨le_rfl, sub_le_self _ (sq_nonneg _)⟩
  have hdist := oOh j5 B F d7 hRm ha c d
  have hexp : (n : ℝ) * (r⁻¹) ^ 2 * (T - (T - r ^ 2)) = n := by
    field_simp [B.radius_pos.ne']
    ring
  rw [hexp] at hdist
  have jg := (R.ctA 0).edist_eq c d
  change (R.flow.metric 0).edist c d =
    ENNReal.ofReal (Real.sqrt (r⁻¹ ^ 2)) *
      (F.metric (am6 (r⁻¹ ^ 2) (T - r ^ 2) 0)).edist c d at jg
  simp only [Real.sqrt_sq (inv_nonneg.mpr B.radius_pos.le),
    am6, zero_div, add_zero] at jg
  have fNz : (F.metric (T - r ^ 2)).edist c d =
      ENNReal.ofReal r * (R.flow.metric 0).edist c d := by
    rw [jg, ← mul_assoc, ← ENNReal.ofReal_mul B.radius_pos.le,
      mul_inv_cancel₀ B.radius_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [fNz] at hdist
  simpa only [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_comm (Real.exp (n : ℝ)) r] using hdist
theorem u5o
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (F : bY n C K.domain) (d7 : F.metric = B.metric.metric)
    (hRm : ∀ (t : (G.oZ.interval K).Point) (c : C),
      (F.connection t.val).iQ c =
        bfH G.wC (B.embedding.tol9 (t, c)))
    (hQ : 0 < r⁻¹ ^ 2)
    (R : bIN F (r⁻¹ ^ 2) hQ (T - r ^ 2))
    (hcompact : Qi (closure ((G.slices T).abN.ball x r)))
    {c : C} (hc : B.aSP c ∈ (G.slices T).abN.ball x (r / 2)) :
    Qi (closure ((R.flow.metric 0).ball c (Real.exp (-(n : ℝ)) / 8))) := by
  have hr : 0 < r := B.radius_pos
  let : Qx C :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) C
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : C → Type _) :=
    ⟨(R.flow.metric 0).toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : C → Type _) :=
    ⟨⟨(R.flow.metric 0).inner, (R.flow.metric 0).contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace C := .ofRiemannianMetric (𝓡 n) C
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : (G.slices T).Point → Type _) :=
    ⟨(G.slices T).abN.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : (G.slices T).Point → Type _) :=
    ⟨⟨(G.slices T).abN.inner,
      (G.slices T).abN.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace (G.slices T).Point :=
    .ofRiemannianMetric (𝓡 n) (G.slices T).Point
  have lkO : (R.flow.metric 0).ball c (Real.exp (-(n : ℝ)) / 8) =
      Metric.eball c (ENNReal.ofReal (Real.exp (-(n : ℝ)) / 8)) := by
    ext z
    change edist c z < _ ↔ edist z c < _
    rw [edist_comm c z]
  have oOl (q : ℝ) : (G.slices T).abN.ball x q =
      Metric.eball x (ENNReal.ofReal q) := by
    ext z
    change edist x z < _ ↔ edist z x < _
    rw [edist_comm x z]
  rw [lkO]
  let L : ℝ≥0 := ⟨r * Real.exp (n : ℝ), mul_nonneg B.radius_pos.le (Real.exp_pos _).le⟩
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal (r * Real.exp (n : ℝ)) :=
    ENNReal.ofReal_coe_nnreal.symm
  apply Metric.u5u B.d7Q
    (x := x) (R := ENNReal.ofReal r)
    (r₀ := ENNReal.ofReal (r / 2)) (r₁ := ENNReal.ofReal (3 * r / 4))
    (L := L)
  · simpa only [oOl] using B.da4
  · simpa only [oOl] using hcompact
  · exact (show edist x (B.aSP c) < ENNReal.ofReal (r / 2) from hc).le
  · intro z
    rw [hL]
    exact u5t j5 B F d7 hRm hQ R c z
  · rw [hL, ← ENNReal.ofReal_mul (mul_nonneg B.radius_pos.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      _ = r / 2 + r * (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) / 8 := by ring
      _ = 5 * r / 8 := by rw [he]; ring
      _ ≤ 3 * r / 4 := by linarith [B.radius_pos]
  · exact ENNReal.ofReal_lt_ofReal_iff B.radius_pos |>.mpr (by linarith [B.radius_pos])
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T r : ℝ} {x : (G.slices T).Point} {K : mO}
  {C : Type u} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  [T2Space C] [SecondCountableTopology C]
theorem u6U
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (t : (G.oZ.interval K).Point)
    {V : Set C} (hV : Qi V) :
    m7 (G.slices t.val).abN
      (aFR B.embedding.toaFv G.slices t '' V) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (r⁻¹) ^ 2 * (T - t.val))) ^ n *
        m7 (G.slices T).abN (B.aSP '' V) := by
  obtain ⟨f, hf, aMW, hbound⟩ := u6V j5 B t
  have hlocal : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ B.aSP := by
    rw [← lkN B]
    exact dnm B.embedding.toaFv
      G.slices B.metric.toaX3 ⟨T, B.aKG⟩
  have hU : IsOpen ((G.slices T).abN.ball x r) := by
    rw [← B.da4]
    exact hlocal.isOpen_range
  have hsub : B.aSP '' V ⊆ (G.slices T).abN.ball x r := by
    rw [← B.da4]
    exact image_subset_range _ _
  have himage : f '' (B.aSP '' V) =
      aFR B.embedding.toaFv G.slices t '' V := by
    rw [image_image]
    exact congrArg (fun m : C → (G.slices t.val).Point => m '' V) (funext aMW)
  rw [← himage]
  exact u6T
    (G.slices T).abN (G.slices t.val).abN hU
    (hV.image B.d7Q.continuous) hsub (hf.of_le (by simp))
    (Real.exp_pos _) hbound
theorem u5N
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (hcompact : IsCompact (closure ((G.slices T).abN.ball x r)))
    (t : (G.oZ.interval K).Point) :
    let A : Set C := {c | (G.slices T).abN.edist x (B.aSP c) ≤
      ENNReal.ofReal (5 * r / 12)}
    IsCompact (aFR B.embedding.toaFv G.slices t '' A) ∧
      m7 (G.slices t.val).abN
        (aFR B.embedding.toaFv G.slices t '' A) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (r⁻¹) ^ 2 * (T - t.val))) ^ n *
        m7 (G.slices T).abN
          ((G.slices T).abN.ball x r) := by
  intro A
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 n) : (G.slices T).Point → Type _) :=
    ⟨(G.slices T).abN.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : (G.slices T).Point → Type _) :=
    ⟨⟨(G.slices T).abN.inner,
      (G.slices T).abN.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace (G.slices T).Point :=
    .ofRiemannianMetric (𝓡 n) (G.slices T).Point
  have kL : Metric.closedEBall x (ENNReal.ofReal (5 * r / 12)) ⊆
      (G.slices T).abN.ball x r := by
    intro z hz
    change edist x z < ENNReal.ofReal r
    rw [edist_comm]
    exact (Metric.mem_closedEBall.mp hz).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff B.radius_pos).mpr (by linarith [B.radius_pos]))
  have hA : A = B.aSP ⁻¹' Metric.closedEBall x (ENNReal.ofReal (5 * r / 12)) := by
    ext c
    change edist x (B.aSP c) ≤ _ ↔ edist (B.aSP c) x ≤ _
    rw [edist_comm]
  have hAcompact : IsCompact A := by
    rw [hA]
    exact B.d7Q.isInducing.isCompact_preimage'
      (hcompact.of_isClosed_subset Metric.isClosed_closedEBall (kL.trans subset_closure))
      (by rw [B.da4]; exact kL)
  have hm := (dnm B.embedding.toaFv
    G.slices B.metric.toaX3 t).contMDiff.continuous
  refine ⟨hAcompact.image hm, (u6U
    j5 B t hAcompact).trans ?_⟩
  have hsub : B.aSP '' A ⊆ (G.slices T).abN.ball x r := by
    rw [← B.da4]
    exact image_subset_range _ _
  exact mul_le_mul' le_rfl (measure_mono hsub)
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem aO.dBG
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) :
    D.adt := D.bRZ
end PoincareMT
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wuE
    (g : RiemannianMetric n M) {γ : ℝ → M} {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c)
    (d7 : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
      g.edist (γ s) (γ t) = ENNReal.ofReal (c * |s - t|)) :
    g.og γ {0} ∧ Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ 0 := by
  let E := Qa ℝ (Fin n)
  let p := γ 0
  let : Qx M := ChartedSpace.locallyCompactSpace E M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr E (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have d25 : Qy γ 0 := by
    let C : ℝ≥0 := ⟨c, hc.le⟩
    have zO : LipschitzOnWith C γ (Ioo (-ε) ε) := by
      intro s hs t ht
      change g.edist (γ s) (γ t) ≤ _
      rw [d7 s hs t ht, edist_dist, Real.dist_eq,
        ENNReal.ofReal_mul hc.le]
      exact le_of_eq (congrArg (fun a : ℝ≥0∞ => a * ENNReal.ofReal |s - t|)
        (show ENNReal.ofReal (C : ℝ) = (C : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal))
    exact zO.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hzero)
  obtain ⟨e, h0, he0, he, he', afr, _, Γ, _, hΓ⟩ := g.eHQ p
  obtain ⟨r, hr, hsource, hdist⟩ :=
    g.fDr p e h0 he0 he he' afr
  let T : Set E := {v | g.cV p v < r}
  have hT : IsOpen T := by
    apply isOpen_lt _ continuous_const
    unfold cV
    exact Real.continuous_sqrt.comp
      ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
  have h0T : (0 : E) ∈ T := by change g.cV p 0 < r; simpa [cV] using hr
  have ipl : e '' T ∈ 𝓝 p := by
    rw [← he0]
    exact e.image_mem_nhds h0 (hT.mem_nhds h0T)
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds hzero) (d25.preimage_mem_nhds ipl))
  have cQ (t : ℝ) (ht : |t| < δ) : t ∈ Ioo (-ε) ε ∧ γ t ∈ e '' T :=
    bxD (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)
  let v : ℝ → E := fun t => e.symm (γ t)
  have hvT (t : ℝ) (ht : |t| < δ) : v t ∈ T := by
    obtain ⟨w, hw, hew⟩ := (cQ t ht).2
    change e.symm (γ t) ∈ T
    rw [← hew, e.left_inv (hsource hw)]
    exact hw
  have hev (t : ℝ) (ht : |t| < δ) : e (v t) = γ t := by
    apply e.right_inv
    obtain ⟨w, hw, hew⟩ := (cQ t ht).2
    exact hew ▸ e.map_source (hsource hw)
  have aB7 (t : ℝ) (ht : |t| < δ) : g.cV p (v t) = c * |t| := by
    have h := hdist (v t) (hvT t ht)
    rw [hev t ht] at h
    have hm : g.edist p (γ t) = ENNReal.ofReal (c * |t|) := by
      simpa only [p, zero_sub, abs_neg] using d7 0 hzero t (cQ t ht).1
    exact (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _)
      (mul_nonneg hc.le (abs_nonneg t))).mp (h.symm.trans hm)
  have hleg (w : E) (hw : w ∈ T) :
      ∃ α : ℝ → M, g.og α (Icc (0 : ℝ) 1) ∧
        α 0 = p ∧ α 1 = e w ∧
        Qz (fun t => extChartAt (𝓡 n) p (α t)) w 0 ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          g.edist (α s) (α t) ≤ ENNReal.ofReal (|s - t| * g.cV p w) := by
    obtain ⟨oC, j6, z4⟩ := hΓ w (hsource hw)
    obtain ⟨hα, hα0, hd⟩ := g.gqb p
      (fun t => Γ (w, t)) w oC z4
    obtain ⟨C, hC⟩ := hα.bxo (by norm_num : (-2 : ℝ) < 2)
    have hC0 := hC 0 (by norm_num)
    rw [hα.bVJ (by norm_num) hα0 hd, bHH] at hC0
    refine ⟨_, (fun t ht => hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩),
      hα0, j6, hd, ?_⟩
    intro s hs t ht
    have hh := hα.glJ hC
      (show s ∈ Ioo (-2 : ℝ) 2 by constructor <;> linarith [hs.1, hs.2])
      (show t ∈ Ioo (-2 : ℝ) 2 by constructor <;> linarith [ht.1, ht.2])
    rw [← ENNReal.ofReal_coe_nnreal, ← hC0] at hh
    simpa only [ENNReal.ofReal_coe_nnreal, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm, cV] using hh
  let A : ℝ → E := fun t => (c * |t|)⁻¹ • v t
  have atY (s t : ℝ) (hs : |s| < δ) (ht : |t| < δ)
      (bLj : s < 0) (htpos : 0 < t) : A t = -(A s) := by
    obtain ⟨α, hα, hα0, hα1, hαd, dlj⟩ := hleg (v s) (hvT s hs)
    obtain ⟨β, hβ, hβ0, hβ1, hβd, c8I⟩ := hleg (v t) (hvT t ht)
    have hh := g.fb2 p
      hα hβ hα0 hβ0 hαd hβd
      (by rw [aB7 s hs, abs_of_neg bLj]; exact mul_pos hc (neg_pos.mpr bLj))
      (by rw [aB7 t ht, abs_of_pos htpos]; exact mul_pos hc htpos)
      dlj c8I (by
        rw [hα1, hβ1, hev s hs, hev t ht, d7 s (cQ s hs).1 t (cQ t ht).1,
          aB7 s hs, aB7 t ht]
        congr 1
        rw [abs_of_neg bLj, abs_of_pos htpos, abs_of_neg (by linarith : s - t < 0)]
        ring)
    simpa only [aB7 s hs, aB7 t ht, A] using hh
  let d : ℝ := δ / 2
  have hd : 0 < d := half_pos hδ
  have aZL : |d| < δ := by rw [abs_of_pos hd]; dsimp [d]; linarith
  have pkE : |-d| < δ := by simpa only [abs_neg] using aZL
  let w : E := c • A d
  have pkF (t : ℝ) (ht : |t| < δ) : v t = t • w := by
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · have hA : A t = -(A d) := by
        have hh := atY t d ht aZL hneg hd
        exact neg_eq_iff_eq_neg.mp hh.symm
      have hn : c * |t| ≠ 0 := mul_ne_zero hc.ne' (abs_ne_zero.mpr hneg.ne)
      calc
        v t = (c * |t|) • A t := by simp only [A, smul_smul, mul_inv_cancel₀ hn, one_smul]
        _ = t • w := by rw [hA, abs_of_neg hneg]; simp only [w, smul_neg, smul_smul]; module
    · have hv0 : v 0 = 0 := by
        change e.symm p = 0
        rw [← he0, e.left_inv h0]
      simpa only [zero_smul] using hv0
    · have hA : A t = A d :=
        (atY (-d) t pkE ht (by linarith) hpos).trans
          (atY (-d) d pkE aZL (by linarith) hd).symm
      have hn : c * |t| ≠ 0 := mul_ne_zero hc.ne' (abs_ne_zero.mpr hpos.ne')
      calc
        v t = (c * |t|) • A t := by simp only [A, smul_smul, mul_inv_cancel₀ hn, one_smul]
        _ = t • w := by rw [hA, abs_of_pos hpos]; simp only [w, smul_smul]; congr 1; ring
  have aap : γ =ᶠ[𝓝 0] fun t => e (t • w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    rw [← pkF t ht']
    exact (hev t ht').symm
  obtain ⟨a, ha, fGS⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds h0)
  have hexp (z : E) (hz : z ∈ Metric.ball 0 a) :
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ → M,
        g.og η (Ioo (-ε) (1 + ε)) ∧ η 0 = p ∧
        Qz (fun t => extChartAt (𝓡 n) p (η t)) z 0 ∧ η 1 = e z := by
    obtain ⟨oC, j6, z4⟩ := hΓ z (fGS hz)
    obtain ⟨hη, hη0, hd⟩ := g.gqb p
      (fun t => Γ (z, t)) z oC z4
    exact ⟨1, zero_lt_one, _, (fun t ht => hη t ⟨by linarith [ht.1], by linarith [ht.2]⟩),
      hη0, hd, j6⟩
  obtain ⟨oC, _, z4⟩ := hΓ (v d) (hsource (hvT d aZL))
  obtain ⟨hα, hα0, hαd⟩ := g.gqb p
    (fun t => Γ (v d, t)) (v d) oC z4
  let α : ℝ → M := fun t => (extChartAt (𝓡 n) p).symm (Γ (v d, t)).1
  have pkG : g.og α (Ioo (-1 : ℝ) (1 + 1)) :=
    fun t ht => hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have abK (t : ℝ) : (d⁻¹ * t) • v d = t • w := by
    rw [pkF d aZL, smul_smul]
    congr 1
    field_simp
  have htime : ∀ᶠ t : ℝ in 𝓝 0, d⁻¹ * t ∈ Ioo (-1 : ℝ) (1 + 1) :=
    (by fun_prop : ContinuousAt (fun t : ℝ => d⁻¹ * t) 0).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by norm_num))
  have wuF : ∀ᶠ t : ℝ in 𝓝 0, t • w ∈ Metric.ball (0 : E) a :=
    (by fun_prop : ContinuousAt (fun t : ℝ => t • w) 0).preimage_mem_nhds
      (by simpa only [zero_smul] using Metric.ball_mem_nhds (0 : E) ha)
  have hagree : γ =ᶠ[𝓝 0] fun t => α (d⁻¹ * t) := by
    filter_upwards [aap, htime, wuF] with t ht htI htv
    rw [ht]
    have hh := g.jjx p
      (ContinuousLinearEquiv.refl ℝ E) e hexp (v := v d) zero_lt_one pkG hα0 hαd htI
      (by rw [abK]; exact htv)
    change e ((d⁻¹ * t) • v d) = α (d⁻¹ * t) at hh
    rwa [abK] at hh
  have eNJ : g.og (fun t => α (d⁻¹ * t)) {0} := by
    intro t ht
    have ht0 : t = 0 := ht
    subst t
    exact pkG.comp_mul d⁻¹ 0 (by norm_num)
  constructor
  · intro t ht
    have ht0 : t = 0 := ht
    subst t
    obtain ⟨q, z, u, hlocal⟩ := eNJ 0 rfl
    refine ⟨q, z, u, ?_⟩
    filter_upwards [hlocal, hagree] with t ht heq
    exact ⟨heq.trans ht.1, ht.2⟩
  · have hlin : Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun t : ℝ => t • w) 0 := by
      apply contMDiffAt_iff_contDiffAt.mpr
      fun_prop
    have hex : Qk (𝓡 n) (𝓡 n) ∞ e ((0 : ℝ) • w) := by
      simpa only [zero_smul] using he.contMDiffAt (e.open_source.mem_nhds h0)
    exact (hex.comp 0 hlin).congr_of_eventuallyEq aap
theorem erI
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b c : ℝ} (hc : 0 ≤ c)
    (d7 : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      g.edist (γ s) (γ t) = ENNReal.ofReal (c * |s - t|)) :
    g.og γ (Ioo a b) ∧ Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo a b) := by
  rcases eq_or_lt_of_le hc with cSI | hc
  · subst c
    let : Qx M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qr (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    have heq (t : ℝ) (ht : t ∈ Ioo a b) : γ =ᶠ[𝓝 t] fun _ => γ t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      apply edist_eq_zero.mp
      change g.edist (γ s) (γ t) = 0
      simp only [d7 s hs t ht, zero_mul, ENNReal.ofReal_zero]
    constructor
    · intro t ht
      obtain ⟨p, q, w, h⟩ := g.e9r (γ t) {t} t rfl
      refine ⟨p, q, w, ?_⟩
      filter_upwards [h, heq t ht] with s hs he
      exact ⟨he.trans hs.1, hs.2⟩
    · intro t ht
      exact (contMDiffAt_const.congr_of_eventuallyEq (heq t ht)).contMDiffWithinAt
  have hpoint (t : ℝ) (ht : t ∈ Ioo a b) :
      g.og γ {t} ∧ Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ t := by
    let ε := min (t - a) (b - t)
    have hε : 0 < ε := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    have hshift (u : ℝ) (hu : u ∈ Ioo (-ε) ε) : u + t ∈ Ioo a b := by
      have hleft := min_le_left (t - a) (b - t)
      have hright := min_le_right (t - a) (b - t)
      change -min (t - a) (b - t) < u ∧ u < min (t - a) (b - t) at hu
      constructor <;> linarith [hu.1, hu.2]
    obtain ⟨ow, hsmooth⟩ := g.wuE
      (γ := fun u => γ (u + t)) hε hc (fun u hu v hv => by
        simpa only [add_sub_add_right_eq_sub] using d7 (u + t) (hshift u hu)
          (v + t) (hshift v hv))
    constructor
    · intro s hs
      have hs' : s = t := hs
      subst s
      have hh := ow.bip 1 (-t) t (by simp)
      simpa only [one_mul, add_assoc, neg_add_cancel, add_zero] using hh
    · have hsm : Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun u => γ (u + t)) (t - t) := by
        simpa only [sub_self] using hsmooth
      have hsub : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun u : ℝ => u - t) t := by
        apply contMDiffAt_iff_contDiffAt.mpr
        fun_prop
      have hcomp : Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞
          ((fun u => γ (u + t)) ∘ (fun u : ℝ => u - t)) t :=
        ContMDiffAt.comp t hsm hsub
      simpa only [Function.comp_def, sub_add_cancel] using hcomp
  exact ⟨fun t ht => (hpoint t ht).1 t rfl,
    fun t ht => (hpoint t ht).2.contMDiffWithinAt⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology NNReal ENNReal
private theorem wwt
    {T X Y : Type*} [PseudoMetricSpace Y]
    {S : Set T} {K : Set X} {f : ℕ → T × X → Y} {g : X → Y}
    (h : ∀ τ : ℕ → S, Qw
      (fun k x => f k (τ k, x)) g atTop K) :
    Qw f (fun z => g z.2) atTop (S ×ˢ K) := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨t₀, ht₀⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall (by simp [hS])
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let bad (k : ℕ) (t : S) := ∃ x ∈ K, ¬ dist (g x) (f k (t, x)) < ε
  let τ : ℕ → S := fun k =>
    if hb : ∃ t : S, bad k t then hb.choose else ⟨t₀, ht₀⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h τ) ε hε] with k hk
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  by_contra hbad
  have hex : ∃ t : S, bad k t := ⟨⟨t, ht⟩, x, hx, hbad⟩
  have hbτ : bad k (τ k) := by
    dsimp only [τ]
    rw [dif_pos hex]
    exact hex.choose_spec
  obtain ⟨y, hy, aKA⟩ := hbτ
  exact aKA (hk y hy)
namespace PoincareMT.RiemannianMetric
theorem wwv
    {n : ℕ} {T : Type*} {M : ℕ → Type*} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    (g : ∀ k, T → RiemannianMetric n (M k))
    (φ ψ : ∀ k, Qa ℝ (Fin n) → M k)
    {S : Set T} {U Ω : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hΩU : Ω ⊆ U)
    (hφ : ∀ k, Qh (𝓡 n) (𝓡 n) ∞ (φ k) U)
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B U)
    (bfW : ∀ m K, Qi K → K ⊆ U → Qw
      (fun k (z : T × Qa ℝ (Fin n)) =>
        iteratedFDeriv ℝ m ((g k z.1).c7 (φ k)) z.2)
      (fun z => iteratedFDeriv ℝ m B z.2) atTop (S ×ˢ K))
    (a : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (ha : ∀ᶠ k in atTop, Qo ℝ ∞ (a k))
    (bDe : ∀ m K, Qi K → Qw
      (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop K)
    (heq : ∀ᶠ k in atTop, EqOn (ψ k) (φ k ∘ a k) Ω) :
    ∀ m K, Qi K → K ⊆ Ω → Qw
      (fun k (z : T × Qa ℝ (Fin n)) =>
        iteratedFDeriv ℝ m ((g k z.1).c7 (ψ k)) z.2)
      (fun z => iteratedFDeriv ℝ m B z.2) atTop (S ×ˢ K) := by
  intro m K hK hKΩ
  apply wwt
  intro τ
  apply pk7
    (fun k => g k (τ k)) φ ψ hU hΩ hΩU hφ B hB ?_ a ha bDe heq m K hK hKΩ
  intro l C hC hCU
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (bfW l C hC hCU) ε hε]
    with k hk x hx
  exact hk (τ k, x) ⟨(τ k).property, hx⟩
end PoincareMT.RiemannianMetric
namespace PoincareMT.adN
theorem bv5.wwx
    {ι : Type*} {n : ℕ} {T : Type*}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i))
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (e : ∀ k i, Piece U i → M k)
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, ContMDiff (𝓡 n) (𝓡 n) ∞ (e k i))
    (g : ∀ k, T → RiemannianMetric n (M k)) (S : Set T)
    (B : ι → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (U i))
    (bfW : ∀ i m K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
      (fun k (z : T × EuclideanSpace ℝ (Fin n)) => iteratedFDeriv ℝ m
        ((g k z.1).c7 (aeT U hU (e k i))) z.2)
      (fun z => iteratedFDeriv ℝ m (B i) z.2) atTop (S ×ˢ K))
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (ayf : bv5 U hU O e F V) :
    ∀ q ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
      q ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
      ∀ m K, IsCompact K → K ⊆ Subtype.val '' W → TendstoUniformlyOn
        (fun k (z : T × EuclideanSpace ℝ (Fin n)) => iteratedFDeriv ℝ m
          ((g k z.1).c7
            (aeT U hU (F k ∘ O.include i))) z.2)
        (fun z => iteratedFDeriv ℝ m (B i) z.2) atTop (S ×ˢ K) := by
  intro q hq
  obtain ⟨i, W, hW, hqW, hWV, a, ha, bDe, oA⟩ := ayf q hq
  refine ⟨i, W, hW, hqW, hWV, ?_⟩
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  apply RiemannianMetric.wwv g
    (fun k => aeT U hU (e k i))
    (fun k => aeT U hU (F k ∘ O.include i))
    (hU i) ((hU i).isOpenEmbedding_subtypeVal.isOpenMap _ hW)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    (fun k => caY U hU (hsmooth k i))
    (B i) (hB i) (bfW i) a ha bDe
  filter_upwards [oA] with k hk
  rintro _ ⟨y, hy, rfl⟩
  simpa only [a6H, Function.comp_apply] using hk y hy
end PoincareMT.adN
namespace PoincareMT.RiemannianMetric
theorem wwy
    {ι : Type*} {n : ℕ} {T : Type*}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i))
    {M : ℕ → Type*} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    (g : ∀ k, T → RiemannianMetric n (M k)) (S : Set T)
    (Φ : ∀ k, ι → PartialDiffeomorph (𝓡 n) (𝓡 n)
      (Qa ℝ (Fin n)) (M k) ∞)
    (hsource : ∀ k i, U i ⊆ (Φ k i).source)
    (h : ι → RiemannianMetric n (Qa ℝ (Fin n)))
    (qO : ∀ i m K, Qi K → K ⊆ U i → Qw
      (fun k (z : T × Qa ℝ (Fin n)) => iteratedFDeriv ℝ m
        ((g k z.1).c7 (Φ k i)) z.2)
      (fun z => iteratedFDeriv ℝ m (h i).jd z.2) atTop (S ×ˢ K))
    {F : ∀ k, Quotient O.setoid → M k} {V : Set (Quotient O.setoid)}
    (ayf : adN.bv5 U hU O (fun k i x => Φ k i x) F V) :
    ∀ q ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
      q ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
      ∀ m K, Qi K → K ⊆ Subtype.val '' W → Qw
        (fun k (z : T × Qa ℝ (Fin n)) => iteratedFDeriv ℝ m
          ((g k z.1).c7
            (adN.aeT U hU (F k ∘ O.include i))) z.2)
        (fun z => iteratedFDeriv ℝ m (h i).jd z.2) atTop (S ×ˢ K) := by
  apply adN.bv5.wwx
    U hU O (fun k i x => Φ k i x) ?_ g S (fun i => (h i).jd)
    (fun i x _ => ((h i).afL x).contDiffWithinAt) ?_ ayf
  · let : ∀ i, Qd (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    intro k i
    exact (jMG (Φ k i) (U i) (hU i)
      (hsource k i)).contMDiff
  · intro i m K hK hKU
    apply (qO i m K hK hKU).congr
    apply Eventually.of_forall
    rintro k ⟨t, x⟩ ⟨_, hx⟩
    exact ((baA (hU i)
      (fun y hy => (g k t).lIW U hU i
        (Φ k i) hy) m).symm.mono hKU) hx
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem wok
    (F : bY n M J) (bqm : ∀ t, (F.connection t).adt)
    (q : ℝ × Qm (𝓡 n) M) (hq : q.1 ∈ interior J) :
    Qy (fun z : ℝ × Qm (𝓡 n) M =>
      (F.connection z.1).e4 z.2.1 z.2.2 z.2.2) q := by
  apply Poincare.bY.ad8.lG1
    (q := q) (t := Prod.fst) (x := fun z => z.2.1)
    (T := fun t => (F.connection t).v9)
    (fun t => (bqm t).2.1)
    (X := fun z (_ : Fin 2) => z.2.2)
  · intro O hO hx X hX
    exact (F.er5 hq
      ((hX 0).contMDiffAt (hO.mem_nhds hx))
      ((hX 1).contMDiffAt (hO.mem_nhds hx))).continuousAt
  · exact continuousAt_fst
  · exact (FiberBundle.continuous_proj (Qa ℝ (Fin n))
      (Qb (𝓡 n))).continuousAt.comp continuousAt_snd
  · intro i
    exact continuousAt_snd
private theorem wol
    [T3Space M] (F : bY n M J)
    (bqm : ∀ t, (F.connection t).adt)
    (g : RiemannianMetric n M) {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    {K : Set M} (hK : Qi K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x ∈ K,
      ∀ v : Qb (𝓡 n) x,
        |(F.connection t).e4 x v v| ≤ C * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qx M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let S : Set (Qm (𝓡 n) M) := {q | q.1 ∈ K ∧ ‖q.2‖ = 1}
  have hS : Qi S := Poincare.VectorBundle.kME hK 1
  have hcont : Qn (fun z : ℝ × Qm (𝓡 n) M =>
      (F.connection z.1).e4 z.2.1 z.2.2 z.2.2) (Icc a b ×ˢ S) :=
    fun q hq => (wok F bqm q (hJ hq.1)).continuousWithinAt
  obtain ⟨C, bpU⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x hx v
  obtain ⟨R, hR⟩ := (bqm t).2.1.1 x
  have jg (c : ℝ) (w : Qb (𝓡 n) x) :
      (F.connection t).e4 x (c • w) (c • w) =
        c ^ 2 * (F.connection t).e4 x w w := by
    have h := R.map_smul_univ (fun _ : Fin 2 => c) (fun _ => w)
    simp_rw [← hR] at h
    simpa [aO.v9, Fin.prod_univ_two, pow_two] using h
  by_cases hv : v = 0
  · subst v
    have hz := jg 0 (0 : Qb (𝓡 n) x)
    simpa using hz
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, norm_inv, inv_mul_cancel₀ hn]
  have hbound := bpU (t, ⟨x, w⟩) ⟨ht, hx, hw⟩
  have aWT : |(F.connection t).e4 x w w| ≤ C := by
    simpa only [Real.norm_eq_abs] using hbound
  have hvw : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hn]
  have hnorm : ‖v‖ ^ 2 = g.inner x v v := (real_inner_self_eq_norm_sq v).symm
  calc
    |(F.connection t).e4 x v v| =
        ‖v‖ ^ 2 * |(F.connection t).e4 x w w| := by
      conv_lhs => rw [hvw, jg]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖v‖ ^ 2 * max C 0 := mul_le_mul_of_nonneg_left
      (aWT.trans (le_max_left C 0))
      (sq_nonneg _)
    _ = max C 0 * g.inner x v v := by rw [hnorm]; ring
private theorem wom
    [T3Space M] [PreconnectedSpace M]
    (F : bY n M J) (bqm : ∀ t, (F.connection t).adt)
    {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ∀ y ∈ (F.metric a).ball O r,
        ((F.metric t).edist O y).toReal ≤ Real.exp (C * |t - s|) *
          ((F.metric s).edist O y).toReal := by
  obtain ⟨C, bdI, hbound⟩ := wol F bqm
    (F.metric b) hJ
    ((F.metric b).aEl hcomplete O (3 * r))
  refine ⟨C, bdI, ?_⟩
  intro s hs t ht y hy
  have hab : a ≤ b := hs.1.trans hs.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hy' : y ∈ (F.metric s).ball O r :=
    F.c2c hJ O r ha hs hs.1
      (fun τ hτ z _ v => m5 τ hτ z v) hy
  have hO : O ∈ (F.metric s).ball O r := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hr
  have hdist := F.er3 (convex_Icc a b)
    (hJ.trans interior_subset) O r C hr hs ht (fun τ hτ z hz v => by
      have hz' : (F.metric b).edist O z ≤ ENNReal.ofReal (3 * r) :=
        (F.c2c hJ O (3 * r) hs hb hs.2
          (fun q hq w _ u => m5 q hq w u) hz).le
      exact (hbound τ hτ z hz' v).trans (mul_le_mul_of_nonneg_left
        (F.jLQ hJ z v
          (fun q hq => m5 q hq z v) hτ hb hτ.2) bdI)) hO hy'
  have hfinite : ENNReal.ofReal (Real.exp (C * |t - s|)) *
      (F.metric s).edist O y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((F.metric s).edist_ne_top O y)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    ENNReal.toReal_mono hfinite hdist
private theorem woo
    [T3Space M] [PreconnectedSpace M]
    (F : bY n M J) (bqm : ∀ t, (F.connection t).adt)
    {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) :
    Qn (fun p : ℝ × M => ((F.metric p.1).edist O p.2).toReal)
      (Icc a b ×ˢ univ) := by
  intro p hp
  let r := ((F.metric a).edist O p.2).toReal + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have a5s : ((F.metric a).edist O p.2).toReal < r := lt_add_one _
  obtain ⟨C, _, acM⟩ := wom F bqm hJ hcomplete m5 O hr
  have iJ : ∀ᶠ q : ℝ × M in 𝓝 p, q.2 ∈ (F.metric a).ball O r := by
    have hh := (((F.metric a).aSv O).comp continuous_snd).continuousAt
      |>.eventually_lt_const a5s
    filter_upwards [hh] with q hq
    change (F.metric a).edist O q.2 < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal ((F.metric a).edist_ne_top O q.2)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hq
  let D : ℝ × M → ℝ := fun q => ((F.metric p.1).edist O q.2).toReal
  let E : ℝ × M → ℝ := fun q => Real.exp (C * |q.1 - p.1|)
  have hD : Qq D := ((F.metric p.1).aSv O).comp continuous_snd
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have j4 : Tendsto (fun q => E q * D q) (𝓝[Icc a b ×ˢ univ] p)
      (𝓝 (((F.metric p.1).edist O p.2).toReal)) := by
    convert ((hE.mul hD).continuousAt (x := p)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Icc a b ×ˢ univ] p ≤ 𝓝 p) using 1 <;>
      first | rfl | simp [E, D]
  have jG : Tendsto (fun q => (E q)⁻¹ * D q) (𝓝[Icc a b ×ˢ univ] p)
      (𝓝 (((F.metric p.1).edist O p.2).toReal)) := by
    convert ((hE.continuousAt.inv₀ (Real.exp_ne_zero _)).mul hD.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Icc a b ×ˢ univ] p ≤ 𝓝 p) using 1 <;>
      first | rfl | simp [E, D]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' jG j4
  · filter_upwards [self_mem_nhdsWithin, iJ.filter_mono nhdsWithin_le_nhds] with q hq hqy
    apply (inv_mul_le_iff₀ (Real.exp_pos _)).mpr
    simpa only [E, D, abs_sub_comm p.1 q.1] using
      acM q.1 hq.1 p.1 hp.1 q.2 hqy
  · filter_upwards [self_mem_nhdsWithin, iJ.filter_mono nhdsWithin_le_nhds] with q hq hqy
    exact acM p.1 hp.1 q.1 hq.1 q.2 hqy
theorem pic
    [T3Space M] [PreconnectedSpace M]
    (F : bY n M J)
    {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (O : M) :
    Qn (fun p : ℝ × M => ((F.metric p.1).edist O p.2).toReal)
      (Icc a b ×ˢ univ) :=
  woo F
    (fun t => (F.connection t).bRZ) hJ hcomplete m5 O
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle
universe v u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] {J : Set ℝ}
local instance aMS :
    Qd (Qa ℝ (Fin n)) (ULift.{v} M) :=
  Poincare.Manifold.aMS _ M
local instance aTa : Qe (𝓡 n) ∞ (ULift.{v} M) :=
  Poincare.Manifold.aTa (𝓡 n) M
noncomputable def ulift (F : bY n M J) : bY n (ULift.{v} M) J :=
  F.a5z (Poincare.Manifold.bdh (𝓡 n) M)
@[simp] theorem bWR (F : bY n M J)
    (t : ℝ) (x : ULift.{v} M) :
    (F.ulift.connection t).aF x = (F.connection t).aF x.down :=
  F.fMk _ t x
@[simp] theorem b0V (F : bY n M J)
    (t : ℝ) (x : ULift.{v} M) :
    (F.ulift.connection t).iQ x =
      (F.connection t).iQ x.down :=
  F.ibj _ t x
@[simp] theorem lhl (F : bY n M J)
    (t : ℝ) (k : ℕ) (x : ULift.{v} M) :
    (F.ulift.connection t).aah k x =
      (F.connection t).aah k x.down :=
  F.oI3 _ t k x
@[simp] theorem cAl (F : bY n M J)
    (t : ℝ) (x : ULift.{v} M) :
    (F.ulift.connection t).aaO x ↔
      (F.connection t).aaO x.down :=
  F.lhj _ t x
@[simp] theorem cHT (F : bY n M J)
    (t : ℝ) (x y : ULift.{v} M) :
    (F.ulift.metric t).edist x y = (F.metric t).edist x.down y.down :=
  F.jyB _ t x y
@[simp] theorem daL [T3Space M]
    (F : bY n M J) (t : ℝ) :
    mC ((F.ulift : bY n (ULift.{v} M) J).metric t) ↔
      mC (F.metric t) :=
  F.lhk _ t
@[simp] theorem gwh [T3Space M] [MeasurableSpace M] [BorelSpace M]
    (F : bY n M J) (t : ℝ) (x : ULift.{v} M) (r : ℝ) :
    (F.ulift.metric t).e6 ((F.ulift.metric t).ball x r) =
      (F.metric t).e6 ((F.metric t).ball x.down r) :=
  F.oI4 _ t x r
end PoincareMT.bY
end
section
set_option maxHeartbeats 2400000
open scoped Manifold ContDiff Bundle BigOperators Topology
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "BilinE" => E →L[ℝ] E →L[ℝ] ℝ
local notation "BilinFib" =>
  fun x : M => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ
private theorem o8v {g : RiemannianMetric n M}
    (D : aO g) (x : M) (v w : Qb (𝓡 n) x) :
    ∃ L : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x,
      ∀ u, L u = D.curvature x u v w := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨U, hU, hw⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) E w
  obtain ⟨S, hSU, hS, hxS⟩ := mem_nhds_iff.mp hU
  have hT := bY.Local.dNC D hS
    (FiberBundle.extend E v) (FiberBundle.extend E w) (hw.mono hSU) hxS
  refine ⟨TensorialAt.mkHom
    (fun X : (y : M) → Qb (𝓡 n) y =>
      D.abO X (FiberBundle.extend E v) (FiberBundle.extend E w) x)
    x hT, ?_⟩
  intro u
  rfl
private def o8w {g : RiemannianMetric n M}
    (D : aO g) (x : M) (v w : Qb (𝓡 n) x) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
  Classical.choose (o8v D x v w)
private theorem v19 {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v w : Qb (𝓡 n) x) :
    o8w D x v w u = D.curvature x u v w :=
  Classical.choose_spec (o8v D x v w) u
def jJn {g : RiemannianMetric n M} (D : aO g)
    (x : M) : BilinFib x := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact ∑ i, (g.inner x).comp
    (o8w D x (g.orthonormalBasis x i) (g.orthonormalBasis x i))
@[simp] theorem o8x {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v : Qb (𝓡 n) x) :
    jJn D x u v = D.e4 x u v := by
  simp only [jJn, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, v19,
    aO.e4, aO.jW]
theorem v2a {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v : Qb (𝓡 n) x) :
    D.e4 x u v = D.e4 x v u := by
  unfold aO.e4
  apply Finset.sum_congr rfl
  intro i _
  exact bY.Local.cf3 D x u (g.orthonormalBasis x i)
    v (g.orthonormalBasis x i)
private theorem o8y
    {F G : Type*} [Qj F] [Qp ℝ F]
    [Qj G] [Qp ℝ G] [FiniteDimensional ℝ F]
    {f : M → F →L[ℝ] G} {x : M} :
    Qk (𝓡 n) 𝓘(ℝ, F →L[ℝ] G) ∞ f x ↔
      ∀ v : F, Qk (𝓡 n) 𝓘(ℝ, G) ∞ (fun y => f y v) x := by
  constructor
  · intro h v
    exact h.clm_apply contMDiffAt_const
  · intro h
    let d := Module.finrank ℝ F
    let e₁ := ContinuousLinearEquiv.ofFinrankEq
      (show d = Module.finrank ℝ (Fin d → ℝ) from (Module.finrank_fin_fun ℝ).symm)
    let e₂ := (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ G)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qk (𝓡 n) 𝓘(ℝ, Fin d → G) ∞ (fun y => e₂ (f y)) x := by
      apply contMDiffAt_pi_space.mpr
      intro i
      exact h (e₁.symm (Pi.single i 1))
    have hb := (contMDiffAt_const (c := e₂.symm.toContinuousLinearMap)).clm_apply hc
    simpa only [ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hb
private theorem o8z
    (A : (x : M) → BilinFib x)
    (hA : ∀ (U : Set M), IsOpen U →
      ∀ (X Y : (x : M) → Qb (𝓡 n) x),
      Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% X) U →
      Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) U →
      Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => A x (X x) (Y x)) U) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
      (fun x => Bundle.TotalSpace.mk' BilinE x (A x)) := by
  intro x
  let e := trivializationAt E (Qb (𝓡 n)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let F (a : E) (y : M) : Qb (𝓡 n) y := e.symmL ℝ y a
  have hF (a : E) : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (F a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro y hy
    simpa [F, Bundle.Trivialization.symmL_apply _ hy] using
      congrArg Prod.snd (e.apply_mk_symm hy a)
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply o8y.mpr
  intro a
  apply o8y.mpr
  intro b
  have hp := (hA e.baseSet e.open_baseSet (F a) (F b) (hF a) (hF b)).contMDiffAt
    (e.open_baseSet.mem_nhds hx)
  apply hp.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [inCoordinates_apply_eq₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
    (E₃ := fun _ : M => ℝ) hy hy (by simp)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  simp only [F, Bundle.Trivialization.symmL_apply _ hy, e]
theorem v2b {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y : (x : M) → Qb (𝓡 n) x)
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% X) U)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) U) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => D.e4 x (X x) (Y x)) U := by
  intro x hx
  let e := trivializationAt E (Qb (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let F (a : E) (y : M) : Qb (𝓡 n) y := e.symmL ℝ y a
  have hF (a : E) : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (F a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro y hy
    simpa [F, Bundle.Trivialization.symmL_apply _ hy] using
      congrArg Prod.snd (e.apply_mk_symm hy a)
  have hg : RiemannianMetric.ahF (fun _ : ℝ => g) Set.univ :=
    (g.contMDiff.comp contMDiff_snd).contMDiffOn
  have kq (i : Fin n) :
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun y => Bundle.TotalSpace.mk' E y
          (D.curvature y (F ((PiLp.basisFun 2 ℝ (Fin n)) i) y) (X y) (Y y))) x := by
    have hs := bY.Local.o4j hg (fun _ => D)
      (hU.inter e.open_baseSet) (F ((PiLp.basisFun 2 ℝ (Fin n)) i)) X Y
      ((hF _).mono Set.inter_subset_right) (hX.mono Set.inter_subset_left)
      (hY.mono Set.inter_subset_left)
    have hc := hs.comp
      (contMDiffOn_const (c := (0 : ℝ)).prodMk contMDiffOn_id)
      (fun y (hy : y ∈ U ∩ e.baseSet) => ⟨Set.mem_univ _, hy⟩)
    exact hc.contMDiffAt ((hU.inter e.open_baseSet).mem_nhds ⟨hx, he⟩)
  have xO (i : Fin n) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (e (Bundle.TotalSpace.mk' E y
        (D.curvature y (F ((PiLp.basisFun 2 ℝ (Fin n)) i) y) (X y) (Y y)))).2 i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.contMDiffAt.comp x
      (Bundle.contMDiffAt_totalSpace.mp (kq i)).2
  have hsum := contMDiffAt_finsetSum (t := Finset.univ) (fun i _ => xO i)
  apply (hsum.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_baseSet.mem_nhds he] with y hy
  let b := (PiLp.basisFun 2 ℝ (Fin n)).map
    (e.continuousLinearEquivAt ℝ y hy).symm.toLinearEquiv
  rw [bY.Local.cPb D y (X y) (Y y) b]
  apply Finset.sum_congr rfl
  intro i _
  change b.repr (D.curvature y (b i) (X y) (Y y)) i = _
  have hb : b i = F ((PiLp.basisFun 2 ℝ (Fin n)) i) y := by
    exact congrFun (e.symm_continuousLinearEquivAt_eq hy) _
  have azW (v : Qb (𝓡 n) y) :
      b.repr v i = (e (Bundle.TotalSpace.mk' E y v)).2 i := by
    rfl
  rw [azW, hb]
theorem v2c {g : RiemannianMetric n M}
    (D : aO g) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
      (fun x => Bundle.TotalSpace.mk' BilinE x (jJn D x)) := by
  apply o8z
  intro U hU X Y hX hY
  simpa only [o8x] using v2b D hU X Y hX hY
def lBC {g : RiemannianMetric n M} (D : aO g) :
    aw8.alv (n := n) (M := M) :=
  ⟨jJn D, v2c D⟩
@[simp] theorem v2d {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v : Qb (𝓡 n) x) :
    lBC D x u v = D.e4 x u v := o8x D x u v
def cun {g : RiemannianMetric n M} (D : aO g)
    (W : (y : M) → Qb (𝓡 n) y) (x : M) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (g.inner x).comp (D.connection W x) + ((g.inner x).comp (D.connection W x)).flip
theorem ilh {g : RiemannianMetric n M} (D : aO g)
    (W : (y : M) → Qb (𝓡 n) y) (x : M)
    (u v : Qb (𝓡 n) x) :
    cun D W x u v =
      g.inner x (D.connection W x u) v + g.inner x u (D.connection W x v) := by
  change g.inner x (D.connection W x u) v + g.inner x (D.connection W x v) u = _
  rw [g.symm x (D.connection W x v) u]
theorem v2e {g : RiemannianMetric n M} (D : aO g)
    (W : (y : M) → Qb (𝓡 n) y) (x : M)
    (u v : Qb (𝓡 n) x) :
    cun D W x u v = cun D W x v u := by
  change g.inner x (D.connection W x u) v + g.inner x (D.connection W x v) u =
    g.inner x (D.connection W x v) u + g.inner x (D.connection W x u) v
  exact add_comm _ _
theorem v2f {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (W X Y : (x : M) → Qb (𝓡 n) x)
    (hW : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% W) U)
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% X) U)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) U) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => cun D W x (X x) (Y x)) U := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hWX := D.baN hU X W hX hW
  have hWY := D.baN hU Y W hY hW
  have hleft : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.connection W x (X x)) (Y x)) U :=
    hWX.inner_bundle hY
  have hright : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (X x) (D.connection W x (Y x))) U :=
    hX.inner_bundle hWY
  exact (hleft.add hright).congr
    (fun x _ => ilh D W x (X x) (Y x))
theorem v2g {g : RiemannianMetric n M}
    (D : aO g) (W : (x : M) → Qb (𝓡 n) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% W)) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, BilinE)) ∞
      (fun x => Bundle.TotalSpace.mk' BilinE x (cun D W x)) := by
  apply o8z
  intro U hU X Y hX hY
  exact v2f D hU W X Y hW.contMDiffOn hX hY
def v2h {g : RiemannianMetric n M}
    (D : aO g) (W : (x : M) → Qb (𝓡 n) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% W)) :
    aw8.alv (n := n) (M := M) :=
  ⟨cun D W, v2g D W hW⟩
def baQ {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) :
    aw8.alv (n := n) (M := M) :=
  (-2 : ℝ) • lBC D +
    v2h D (btI D B)
      (jJo D B)
@[simp] theorem fRu
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) (x : M)
    (u v : Qb (𝓡 n) x) :
    baQ D B x u v = -2 * D.e4 x u v +
      cun D (btI D B) x u v := by
  change (-2 : ℝ) * lBC D x u v +
    cun D (btI D B) x u v = _
  rw [v2d]
theorem dC1 {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) (x : M)
    (u v : Qb (𝓡 n) x) :
    baQ D B x u v = baQ D B x v u := by
  rw [fRu, fRu,
    v2a D x u v,
    v2e D (btI D B) x u v]
theorem vSf {g : RiemannianMetric n M} (D : aO g)
    (W X Y : (y : M) → Qb (𝓡 n) y) {x : M}
    (hW : Qs (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% W) x)
    (hX : Qs (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% X) x)
    (hY : Qs (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% Y) x) :
    cun D W x (X x) (Y x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (X y) (Y y)) x (W x) -
        g.inner x (VectorField.mlieBracket (𝓡 n) W X x) (Y x) -
        g.inner x (X x) (VectorField.mlieBracket (𝓡 n) W Y x) := by
  have hWX := (D.connection.torsion_eq_zero_iff.mp D.aTg) hW hX
  have hWY := (D.connection.torsion_eq_zero_iff.mp D.aTg) hW hY
  rw [ilh, D.cbs W X Y hX hY, ← hWX, ← hWY]
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  ring
theorem v2i {g : RiemannianMetric n M} (D : aO g)
    (F : Fin n → (y : M) → Qb (𝓡 n) y)
    (C : Fin n → M → ℝ) (W : (y : M) → Qb (𝓡 n) y) {x : M}
    (hF : ∀ a, Qs (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% (F a)) x)
    (hC : ∀ a, Qs (𝓡 n) 𝓘(ℝ, ℝ) (C a) x)
    (hW : Qs (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% W) x)
    (hrep : ∀ᶠ y in 𝓝 x, W y = ∑ k, C k y • F k y)
    (a3X : ∀ a b, VectorField.mlieBracket (𝓡 n) (F a) (F b) x = 0)
    (i j : Fin n) :
    cun D W x (F i x) (F j x) =
      ∑ k, (C k x * (aq6 g F x).first k i j +
        (aq6 g F x).value k j * mvfderiv (𝓡 n) (C k) x (F i x) +
        (aq6 g F x).value i k * mvfderiv (𝓡 n) (C k) x (F j x)) := by
  have hswap (a b : Fin n) :
      D.connection (F b) x (F a x) = D.connection (F a) x (F b x) := by
    have h := (D.connection.torsion_eq_zero_iff.mp D.aTg) (hF a) (hF b)
    rw [a3X a b] at h
    exact sub_eq_zero.mp h
  have fO (k : Fin n) : (aq6 g F x).first k i j =
      g.inner x (D.connection (F i) x (F k x)) (F j x) +
        g.inner x (F i x) (D.connection (F j) x (F k x)) :=
    D.cbs (F k) (F i) (F j) (hF i) (hF j)
  rw [ilh,
    lBD D F C W hF hC hW hrep (F i x),
    lBD D F C W hF hC hW hrep (F j x)]
  simp only [map_sum, map_add, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hswap i k, hswap j k, fO k]
  dsimp only [aq6]
  ring
theorem v2j
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) (p : M)
    {x : M} (hx : x ∈ (chartAt E p).source) (i j : Fin n) :
    cun D (btI D B) x (oX p i x) (oX p j x) =
      gB3 (aq6 background (oX p) x)
        (aq6 g (oX p) x) i j := by
  let C : Fin n → M → ℝ := fun k y =>
    cSg (aq6 background (oX p) y)
      (aq6 g (oX p) y) k
  have hF (a : Fin n) := (aXO p a).contMDiffAt
    ((chartAt E p).open_source.mem_nhds hx)
  have hdet : (aq6 g (oX p) x).value.det ≠ 0 :=
    ne_of_gt (euQ g (oX p) x
      (boQ p x hx) (bMh p x hx)).det_pos
  have dcg : (aq6 background (oX p) x).value.det ≠ 0 :=
    ne_of_gt (euQ background (oX p) x
      (boQ p x hx) (bMh p x hx)).det_pos
  have hC (k : Fin n) : Qs (𝓡 n) 𝓘(ℝ, ℝ) (C k) x :=
    (o8A g background (oX p) hF hdet dcg k).mdifferentiableAt
      (by simp)
  have hW := (jJo D B x).mdifferentiableAt (by simp)
  have hrep : ∀ᶠ y in 𝓝 x, btI D B y = ∑ k, C k y • oX p k y := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy
    exact o8m D B p hy
  rw [v2i D (oX p) C (btI D B)
    (fun a => (hF a).mdifferentiableAt (by simp)) hC hW hrep
    (jIC p x hx) i j]
  unfold gB3
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [C]
  rw [o8B g background (oX p) hF hdet dcg i k,
    o8B g background (oX p) hF hdet dcg j k]
theorem lAR
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) (p : M)
    {x : M} (hx : x ∈ (chartAt E p).source) (i j : Fin n) :
    bXp (aq6 background (oX p) x)
        (aq6 g (oX p) x) i j =
      -2 * D.e4 x (oX p i x) (oX p j x) +
        cun D (btI D B) x (oX p i x) (oX p j x) := by
  rw [v2k D p hx,
    v2j D B p hx]
  rfl
end PoincareMT.anS
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.dCZ
open aw8 lz5
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type*} [Fintype iota]
private theorem vUM {aXm : Type*} (s : Finset aXm) (f : aXm → M → ℝ)
    (hf : ∀ j ∈ s, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiff_const (c := (0 : ℝ)))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih (fun a ha => hf a (Finset.mem_insert_of_mem ha)))
private theorem vUN {aXm : Type*} (s : Finset aXm)
    (V : akQ (n := n) (M := M)) (f : aXm → M → ℝ)
    (hf : ∀ j ∈ s, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) (x : M) :
    ae1 V (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, ae1 V (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x (V x) = 0
    rw [mfderiv_const, ContinuousLinearMap.zero_apply]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have ht := vUM s f (fun a ha => hf a (Finset.mem_insert_of_mem ha))
    have hd := congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ => L (V x))
      (mfderiv_add ((hf j (Finset.mem_insert_self j s)).mdifferentiable (by simp) x)
        (ht.mdifferentiable (by simp) x))
    change ae1 V (fun y => f j y + ∑ a ∈ s, f a y) x =
      ae1 V (f j) x + ae1 V (fun y => ∑ a ∈ s, f a y) x at hd
    rw [hd, ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))]
theorem fi3 {aXm : Type*} (s : Finset aXm)
    (F : iota → akQ (n := n) (M := M)) (w : List iota)
    (f : aXm → M → ℝ)
    (hf : ∀ j ∈ s, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) (x : M) :
    aiC F w (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, aiC F w (f j) x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have heq : aiC F w (fun y => ∑ j ∈ s, f j y) =
        fun y => ∑ j ∈ s, aiC F w (f j) y := funext ih
    rw [doR, heq, vUN]
    · rfl
    · exact fun j hj => cbt F w (hf j hj)
theorem lz6 (G : M → Matrix (Fin n) (Fin n) ℝ)
    (hG : Qf (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (fun x a b => G x a b))
    (hdet : ∀ x, (G x).det ≠ 0) (i j : Fin n) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (G x)⁻¹ i j) := by
  intro x
  have hinv : Qk 𝓘(ℝ, Fin n → Fin n → ℝ)
      𝓘(ℝ, Fin n → Fin n → ℝ) ∞ anS.c1J
      (fun a b => G x a b) :=
    (anS.fRs _ (hdet x)).contMDiffAt
  have hc := hinv.comp (f := fun y a b => G y a b) x (hG x)
  exact contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hc i) j
section vUO
end vUO
section vUP
def d9H (oF : M → ℝ) (G : M → Matrix (Fin n) (Fin n) ℝ)
    (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  oF x • G x + (1 - oF x) • 1
theorem vUQ (oF : M → ℝ)
    (G : M → Matrix (Fin n) (Fin n) ℝ)
    (hzero : ∀ x, 0 ≤ oF x) (hone : ∀ x, oF x ≤ 1)
    (hG : ∀ x, oF x ≠ 0 → (G x).PosDef) (x : M) :
    (d9H oF G x).PosDef := by
  by_cases hx : oF x = 0
  · simpa only [d9H, hx, zero_smul, sub_zero, one_smul, zero_add]
      using (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef)
  · exact ((hG x hx).smul (lt_of_le_of_ne (hzero x) (Ne.symm hx))).add_posSemidef
      ((Matrix.PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef).smul
        (sub_nonneg.mpr (hone x)))
theorem vUR (oF : M → ℝ)
    (G : M → Matrix (Fin n) (Fin n) ℝ) {U : Set M} (hU : IsOpen U)
    (alb : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ oF) (hsupp : tsupport oF ⊆ U)
    (hG : ∀ i j : Fin n,
      Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => G x i j) U) :
    Qf (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => d9H oF G x i j) := by
  have hprod (i j : Fin n) : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => oF x * G x i j) := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxU := hsupp (tsupport_mul_subset_left hx)
    exact (alb x).mul ((hG i j).contMDiffAt (hU.mem_nhds hxU))
  intro x
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
    (fun y => oF y * G y i j + (1 - oF y) * (1 : Matrix (Fin n) (Fin n) ℝ) i j) x
  exact (hprod i j x).add ((contMDiffAt_const.sub (alb x)).mul contMDiffAt_const)
theorem vUS (oF : M → ℝ)
    (G H : M → Matrix (Fin n) (Fin n) ℝ) (x : M) :
    d9H oF G x - d9H oF H x =
      oF x • (G x - H x) := by
  simp only [d9H, smul_sub]
  abel
theorem vUT (oF : M → ℝ)
    (G : M → Matrix (Fin n) (Fin n) ℝ) {x : M} (hx : oF x = 1) :
    d9H oF G x = G x := by
  simp only [d9H, hx, one_smul, sub_self, zero_smul, add_zero]
theorem vUU (oF : M → ℝ)
    (G : M → Matrix (Fin n) (Fin n) ℝ) {x : M}
    (alb : oF =ᶠ[𝓝 x] 1) : d9H oF G =ᶠ[𝓝 x] G := by
  filter_upwards [alb] with y hy
  exact vUT oF G hy
theorem lz7 (F : iota → akQ (n := n) (M := M))
    (w : List iota) {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    aiC F w f =ᶠ[𝓝 x] aiC F w g := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aiC F w f) y (F a y) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aiC F w g) y (F a y)
    exact congrArg (fun L => L (F a y))
      (hy.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))
section vUV
end vUV
section lz8
open scoped Matrix.Norms.Elementwise
end lz8
end vUP
end PoincareMT.dCZ
end
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped Topology SchwartzMap ContDiff LineDeriv
noncomputable section
namespace PoincareMT.fJD
open bOV bIl bFo
  fJC
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def a2R (u d : ahl n) (v : E) : Prop :=
  ∀ φ : 𝓢(E, ℝ), inner ℝ d (φ.toLp 2 volume) =
    -inner ℝ u ((∂_{v} φ).toLp 2 volume)
theorem k5o (u d : ahl n) (v : E)
    (hd : ∀ φ : 𝓢(E, ℝ), inner ℝ d (φ.toLp 2 volume) =
      -(∫ x, u x * fderiv ℝ φ x v)) : a2R u d v := by
  intro φ
  rw [bLz u (∂_{v} φ)]
  exact hd φ
def dz6 (a φ : 𝓢(E, ℝ)) : 𝓢(E, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) a φ
@[simp] theorem k5v (a φ : 𝓢(E, ℝ)) (x : E) :
    dz6 a φ x = a x * φ x := rfl
theorem o6V (a φ : 𝓢(E, ℝ)) :
    (dz6 a φ).toLp 2 volume = axn a (φ.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(dz6 a φ).coeFn_toLp 2 volume,
    bqu a (φ.toLp 2 volume), φ.coeFn_toLp 2 volume]
    with x hleft hright hφ
  rw [hleft, hright, hφ, k5v]
theorem oq1 (a φ : 𝓢(E, ℝ)) (v : E) :
    ∂_{v} (dz6 a φ) =
      dz6 a (∂_{v} φ) + dz6 (∂_{v} a) φ := by
  ext x
  change fderiv ℝ (fun y => a y * φ y) x v =
    a x * fderiv ℝ φ x v + fderiv ℝ a x v * φ x
  rw [fderiv_fun_mul a.differentiableAt φ.differentiableAt]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring
theorem vXZ (a φ : 𝓢(E, ℝ)) (v : E) :
    (∂_{v} (dz6 a φ)).toLp 2 volume =
      axn a ((∂_{v} φ).toLp 2 volume) +
        axn (∂_{v} a) (φ.toLp 2 volume) := by
  rw [oq1]
  change SchwartzMap.toLpCLM ℝ ℝ 2 volume (_ + _) = _
  rw [map_add]
  simp only [SchwartzMap.toLpCLM_apply, o6V]
theorem a2R.mul (u d : ahl n) (v : E)
    (hd : a2R u d v) (a : 𝓢(E, ℝ)) :
    a2R (axn a u)
      (axn a d + axn (∂_{v} a) u) v := by
  intro φ
  have h := hd (dz6 a φ)
  rw [o6V, vXZ, inner_add_right] at h
  rw [inner_add_left, gtA,
    gtA, gtA]
  linarith only [h]
theorem a2R.unique {u d e : ahl n} {v : E}
    (hd : a2R u d v) (he : a2R u e v) :
    d = e := by
  apply (SchwartzMap.denseRange_toLpCLM (F := ℝ)
    (μ := (volume : Measure E)) (by norm_num : (2 : ENNReal) ≠ ⊤)).eq_of_inner_left ℝ
  intro φ
  exact (hd φ).trans (he φ).symm
theorem a2R.o6W {u d : ahl n} {v : E}
    (hd : a2R u d v) {K U : Set E} (hU : IsOpen U) (hKU : K ⊆ U)
    (huK : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (η : 𝓢(E, ℝ)) (hη : ∀ x ∈ U, η x = 1) : axn η d = d := by
  have hηD (x : E) (hx : x ∈ K) : (∂_{v} η) x = 0 := by
    have heq : (η : E → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hU.mem_nhds (hKU hx)] with y hy
      exact hη y hy
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, heq.fderiv_eq,
      fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply]
  have hfix : axn η u = u := by
    apply Lp.ext
    filter_upwards [bqu η u, huK] with x hmul hz
    rw [hmul]
    by_cases hx : x ∈ K
    · rw [hη x (hKU hx), one_mul]
    · rw [hz hx, mul_zero]
  have hzero : axn (∂_{v} η) u = 0 := by
    apply Lp.ext
    filter_upwards [bqu (∂_{v} η) u, huK,
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hmul hz h0
    rw [hmul, h0, Pi.zero_apply]
    by_cases hx : x ∈ K
    · rw [hηD x hx, zero_mul]
    · rw [hz hx, mul_zero]
  have hprod := a2R.mul u d v hd η
  rw [hfix, hzero, add_zero] at hprod
  exact hprod.unique hd
theorem vX0 (u : ahl n) (η : 𝓢(E, ℝ))
    (hfix : axn η u = u) : Integrable (u : E → ℝ) volume := by
  have hprod : Integrable (fun x => η x * u x) volume :=
    (η.memLp 2 volume).integrable_mul (Lp.memLp u)
  have heq := bqu η u
  rw [hfix] at heq
  exact hprod.congr heq.symm
theorem a2R.jIf
    {u d : ahl n} {v : E} (hd : a2R u d v)
    {K : Set E} (hK : Qi K) (huK : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    Integrable (d : E → ℝ) volume := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let η : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hKU : K ⊆ ball (0 : E) (R + 1) := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    exact (hbound x hx).trans_lt (by linarith)
  have hone : ∀ x ∈ ball (0 : E) (R + 1), η x = 1 := by
    intro x hx
    exact b.one_of_mem_closedBall (ball_subset_closedBall hx)
  exact vX0 d η
    (hd.o6W isOpen_ball hKU huK η hone)
theorem vX1 (u : ahl n) (η : 𝓢(E, ℝ))
    (hfix : axn η u = u) :
    ∀ᵐ x ∂volume, x ∉ tsupport η → u x = 0 := by
  have heq := bqu η u
  rw [hfix] at heq
  filter_upwards [heq] with x hx
  intro hη
  rw [hx, image_eq_zero_of_notMem_tsupport hη, zero_mul]
theorem a2R.lAP
    {u d : ahl n} {v : E} (hd : a2R u d v)
    {K : Set E} (hK : Qi K) (huK : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    ∃ K' : Set E, Qi K' ∧ ∀ᵐ x ∂volume, x ∉ K' → d x = 0 := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let η : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hKU : K ⊆ ball (0 : E) (R + 1) := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    exact (hbound x hx).trans_lt (by linarith)
  have hone : ∀ x ∈ ball (0 : E) (R + 1), η x = 1 := by
    intro x hx
    exact b.one_of_mem_closedBall (ball_subset_closedBall hx)
  exact ⟨tsupport η, b.hasCompactSupport,
    vX1 d η (hd.o6W isOpen_ball hKU huK η hone)⟩
theorem o6X (φ : 𝓢(E, ℝ)) (v w : E) :
    ∂_{v} (∂_{w} φ) = ∂_{w} (∂_{v} φ) := by
  ext x
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((φ.smooth 2).contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  change fderiv ℝ (fun y => fderiv ℝ φ y w) x v =
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w
  rw [fderiv_clm_apply hD (differentiableAt_const w),
    fderiv_clm_apply hD (differentiableAt_const v)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.zero_apply,
    map_zero, zero_add]
  exact ((φ.smooth 2).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
theorem vX2 (u : ahl n) (D : Fin n → ahl n)
    (W : Fin n → Fin n → ahl n)
    (hD : ∀ i, a2R u (D i) (EuclideanSpace.single i (1 : ℝ)))
    (hW : ∀ i j, a2R (D i) (W i j)
      (EuclideanSpace.single j (1 : ℝ))) (i j : Fin n) : W i j = W j i := by
  apply (SchwartzMap.denseRange_toLpCLM (F := ℝ)
    (μ := (volume : Measure E)) (by norm_num : (2 : ENNReal) ≠ ⊤)).eq_of_inner_left ℝ
  intro φ
  change inner ℝ (W i j) (φ.toLp 2 volume) = inner ℝ (W j i) (φ.toLp 2 volume)
  rw [hW i j φ, hW j i φ, hD i, hD j, neg_neg, neg_neg,
    o6X φ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))]
def euN (A : Fin n → Fin n → 𝓢(E, ℝ))
    (D : Fin n → ahl n) (W : Fin n → Fin n → ahl n)
    (Gk : ahl n) (k : Fin n) : ahl n :=
  Gk + ∑ i, ∑ j,
    (axn
      (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single k (1 : ℝ)} (A i j)))
      (D i) + axn (∂_{EuclideanSpace.single k (1 : ℝ)} (A i j)) (W i j))
theorem vX3
    (A : Fin n → Fin n → 𝓢(E, ℝ)) (D : Fin n → ahl n)
    (W : Fin n → Fin n → ahl n) (G Gk : ahl n) (k : Fin n)
    (hW : ∀ i j, a2R (D i) (W i j)
      (EuclideanSpace.single j (1 : ℝ)))
    (hG : a2R G Gk (EuclideanSpace.single k (1 : ℝ)))
    {U : Set E}
    (heq : ∀ (φ : 𝓢(E, ℝ)), Qt φ → tsupport φ ⊆ U →
      (∑ i, ∑ j, inner ℝ (axn (A i j) (D i))
        ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume)) =
          inner ℝ G (φ.toLp 2 volume))
    (φ : 𝓢(E, ℝ)) (hφ : Qt φ) (hφU : tsupport φ ⊆ U) :
    (∑ i, ∑ j, inner ℝ (axn (A i j) (W i k))
      ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume)) =
        inner ℝ (euN A D W Gk k) (φ.toLp 2 volume) := by
  let v : E := EuclideanSpace.single k (1 : ℝ)
  have hφD : Qt ((∂_{v} φ : 𝓢(E, ℝ)) : E → ℝ) :=
    hφ.of_isClosed_subset (isClosed_tsupport _) (SchwartzMap.tsupport_lineDerivOp_subset v φ)
  have af3 := heq (∂_{v} φ) hφD
    ((SchwartzMap.tsupport_lineDerivOp_subset _ _).trans hφU)
  have ad7 (i j : Fin n) :
      inner ℝ (axn (A i j) (W i k))
        ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume) +
      inner ℝ (axn (∂_{v} (A i j)) (D i))
        ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume) =
        -inner ℝ (axn (A i j) (D i))
          ((∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{v} φ)).toLp 2 volume) := by
    have h := a2R.mul (D i) (W i k) v (hW i k) (A i j)
      (∂_{EuclideanSpace.single j (1 : ℝ)} φ)
    simpa only [inner_add_left, o6X φ v
      (EuclideanSpace.single j (1 : ℝ))] using h
  have bHJ (i j : Fin n) :
      inner ℝ
        (axn (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{v} (A i j))) (D i) +
          axn (∂_{v} (A i j)) (W i j)) (φ.toLp 2 volume) =
        -inner ℝ (axn (∂_{v} (A i j)) (D i))
          ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume) := by
    have h := a2R.mul (D i) (W i j)
      (EuclideanSpace.single j (1 : ℝ)) (hW i j) (∂_{v} (A i j)) φ
    simpa only [add_comm] using h
  have ajC := congrArg (fun f : Fin n → Fin n → ℝ => ∑ i, ∑ j, f i j)
    (funext (fun i => funext (fun j => ad7 i j)))
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at ajC
  rw [af3, ← hG φ] at ajC
  have lAQ := congrArg (fun f : Fin n → Fin n → ℝ => ∑ i, ∑ j, f i j)
    (funext (fun i => funext (fun j => bHJ i j)))
  simp only [inner_add_left, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    at lAQ
  dsimp only [v] at ajC lAQ
  simp only [euN, inner_add_left, sum_inner, Finset.sum_add_distrib]
  linarith only [ajC, lAQ]
theorem o6Y
    (S : ℕ → 𝓢(E, ℝ)) (u : ahl n) (D : Fin n → ahl n)
    (hS : Tendsto (fun m => (S m).toLp 2 volume) atTop (𝓝 u))
    (hD : ∀ i, Tendsto (fun m =>
      (∂_{EuclideanSpace.single i (1 : ℝ)} (S m)).toLp 2 volume) atTop (𝓝 (D i)))
    (A : Fin n → Fin n → 𝓢(E, ℝ)) {K : Set E}
    (hcompact : ∀ m, Qt (S m)) (hSK : ∀ m, tsupport (S m) ⊆ K)
    {r ell B : ℝ} (hr : 0 < r) (aZT : 0 < ell) (hB : 0 ≤ B)
    (hell : ∀ x ∈ cthickening (r + r) K, ∀ ξ : Fin n → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (hAB : ∀ i j x, ‖fderiv ℝ (A i j) x‖ ≤ B)
    (G : ahl n) (hL1 : ∀ i, Integrable (D i : E → ℝ) volume)
    (heq : ∀ (φ : 𝓢(E, ℝ)), Qt φ →
      tsupport φ ⊆ cthickening (r + r) K →
      (∑ i, ∑ j, inner ℝ (axn (A i j) (D i))
        ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume)) =
          inner ℝ G (φ.toLp 2 volume)) :
    ∃ W : Fin n → Fin n → ahl n, ∀ i k,
      ‖W i k‖ ≤ (‖G‖ + (n : ℝ) * B * (∑ j, ‖D j‖)) / ell ∧
        a2R (D i) (W i k) (EuclideanSpace.single k (1 : ℝ)) := by
  let J : ℕ → ahl n × (Fin n → ahl n) := fun m =>
    ((S m).toLp 2 volume, fun i =>
      (∂_{EuclideanSpace.single i (1 : ℝ)} (S m)).toLp 2 volume)
  let β := closure (range J)
  let e : ℕ → β := Set.inclusion subset_closure ∘ Set.rangeFactorization J
  have he : DenseRange e :=
    ((denseRange_inclusion_iff subset_closure).2 Subset.rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  have hJ : Tendsto J atTop (𝓝 (u, D)) :=
    hS.prodMk_nhds (tendsto_pi_nhds.mpr hD)
  have hz : (u, D) ∈ closure (range J) :=
    mem_closure_of_tendsto hJ (Eventually.of_forall (fun m => mem_range_self m))
  let z : β := ⟨(u, D), hz⟩
  obtain ⟨W, hW⟩ := vX4
    e he S (fun y : β => y.val.1) (fun i y => y.val.2 i)
    (continuous_fst.comp continuous_subtype_val)
    (fun i => (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
    (fun _ => rfl) (fun _ _ => rfl) A hSK hr aZT hB hell hAB G z hL1
    (fun k h hh m => heq (dC4 (S m) (EuclideanSpace.single k (1 : ℝ)) h)
      (vX5 _ (hcompact m) _ _)
      (vX6 _ _ _ (hSK m) hr.le hh))
  refine ⟨W, ?_⟩
  intro i k
  exact ⟨(hW i k).1, k5o _ _ _ (hW i k).2⟩
theorem vX7
    (u : ahl n) (D : Fin n → ahl n)
    (hD : ∀ i, a2R u (D i) (EuclideanSpace.single i (1 : ℝ)))
    {K : Set E} (hK : Qi K) (huK : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) {r ell B : ℝ}
    (hr : 0 < r) (aZT : 0 < ell) (hB : 0 ≤ B)
    (hell : ∀ x ∈ cthickening (3 * r) K, ∀ ξ : Fin n → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (hAB : ∀ i j x, ‖fderiv ℝ (A i j) x‖ ≤ B) (G : ahl n)
    (heq : ∀ (φ : 𝓢(E, ℝ)), Qt φ →
      tsupport φ ⊆ cthickening (3 * r) K →
      (∑ i, ∑ j, inner ℝ (axn (A i j) (D i))
        ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume)) =
          inner ℝ G (φ.toLp 2 volume)) :
    ∃ W : Fin n → Fin n → ahl n, ∀ i k,
      ‖W i k‖ ≤ (‖G‖ + (n : ℝ) * B * (∑ j, ‖D j‖)) / ell ∧
        a2R (D i) (W i k) (EuclideanSpace.single k (1 : ℝ)) := by
  let q : List (Fin n) → ahl n
    | [] => u
    | i :: _ => D i
  have ilG : ∀ w : List (Fin n), w.length < 1 → ∀ i (φ : 𝓢(E, ℝ)),
      inner ℝ (q (i :: w)) (φ.toLp 2 volume) =
        -(∫ x, q w x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) := by
    intro w hw i φ
    have ara : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    simpa only [q, bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hD i φ
  obtain ⟨S, eRI, ilH⟩ := ilq
    q 1 hK huK ilG hr
  have hSu : Tendsto (fun m => (S m).toLp 2 volume) atTop (𝓝 u) := by
    simpa only [a3b, q] using ilH [] (by simp)
  have hSD (i : Fin n) : Tendsto (fun m =>
      (∂_{EuclideanSpace.single i (1 : ℝ)} (S m)).toLp 2 volume) atTop (𝓝 (D i)) := by
    simpa only [a3b, q] using ilH [i] (by simp)
  have hthick : cthickening (r + r) (cthickening r K) ⊆ cthickening (3 * r) K := by
    simpa only [show r + r + r = 3 * r by ring] using
      cthickening_cthickening_subset       (add_nonneg hr.le hr.le) hr.le K
  exact o6Y S u D hSu hSD A
    (fun m => (eRI m).1) (fun m => (eRI m).2) hr aZT hB
    (fun x hx => hell x (hthick hx)) hAB G
    (fun i => (hD i).jIf hK huK)
    (fun φ hφ hφK => heq φ hφ (hφK.trans hthick))
def btJ (q : List (Fin n) → ahl n) (m : ℕ) : Prop :=
  ∀ w, w.length < m → ∀ i,
    a2R (q w) (q (i :: w)) (EuclideanSpace.single i (1 : ℝ))
theorem btJ.lAP
    {q : List (Fin n) → ahl n} {m : ℕ} (hq : btJ q m)
    {K : Set E} (hK : Qi K) (hqK : ∀ᵐ x ∂volume, x ∉ K → q [] x = 0)
    (w : List (Fin n)) (hw : w.length ≤ m) :
    ∃ K' : Set E, Qi K' ∧ ∀ᵐ x ∂volume, x ∉ K' → q w x = 0 := by
  revert hw
  induction w with
  | nil => intro _; exact ⟨K, hK, hqK⟩
  | cons i w ih =>
    intro hw
    have hwm : w.length < m := by simp only [List.length_cons] at hw; omega
    obtain ⟨K', hK', fPC⟩ := ih hwm.le
    exact (hq w hwm i).lAP hK' fPC
theorem lAA (w : List (Fin n)) (φ : 𝓢(E, ℝ)) :
    tsupport (a3b w φ) ⊆ tsupport φ := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih =>
    exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans ih
theorem a2R.zero (v : E) :
    a2R (0 : ahl n) 0 v := by
  intro φ
  simp
theorem a2R.add {u d f e : ahl n} {v : E}
    (hu : a2R u d v) (hf : a2R f e v) :
    a2R (u + f) (d + e) v := by
  intro φ
  simp only [inner_add_left, hu φ, hf φ, neg_add_rev]
  ring
theorem a2R.sum (u d : Fin n → ahl n) (v : E)
    (h : ∀ i, a2R (u i) (d i) v) :
    a2R (∑ i, u i) (∑ i, d i) v := by
  intro φ
  simp only [sum_inner]
  calc
    _ = ∑ i, -inner ℝ (u i) ((∂_{v} φ).toLp 2 volume) :=
      Finset.sum_congr rfl (fun i _ => h i φ)
    _ = _ := by rw [Finset.sum_neg_distrib]
inductive bjk (n : ℕ) where
  | zero : bjk n
  | term : 𝓢(Qa ℝ (Fin n), ℝ) → List (Fin n) → bjk n
  | add : bjk n → bjk n → bjk n
  | sum : (Fin n → bjk n) → bjk n
def bjk.eval : bjk n → (List (Fin n) → ahl n) → ahl n
  | .zero, _ => 0
  | .term a w, q => axn a (q w)
  | .add e f, q => e.eval q + f.eval q
  | .sum f, q => ∑ i, (f i).eval q
def bjk.c1O : bjk n → ℕ → Prop
  | .zero, _ => True
  | .term _ w, m => w.length ≤ m
  | .add e f, m => e.c1O m ∧ f.c1O m
  | .sum f, m => ∀ i, (f i).c1O m
def bjk.derivative (i : Fin n) : bjk n → bjk n
  | .zero => .zero
  | .term a w => .add (.term a (i :: w))
      (.term (∂_{EuclideanSpace.single i (1 : ℝ)} a) w)
  | .add e f => .add (e.derivative i) (f.derivative i)
  | .sum f => .sum (fun j => (f j).derivative i)
theorem bjk.o6Z (e : bjk n) {m : ℕ}
    (h : e.c1O m) (i : Fin n) : (e.derivative i).c1O (m + 1) := by
  induction e with
  | zero => trivial
  | term a w =>
    exact ⟨by simpa only [bjk.c1O, List.length_cons] using
        Nat.add_le_add_right h 1,
      h.trans (Nat.le_succ m)⟩
  | add e f ihe ihf => exact ⟨ihe h.1, ihf h.2⟩
  | sum f ih => exact fun j => ih j (h j)
theorem bjk.eval_congr (e : bjk n) {m : ℕ}
    (h : e.c1O m) (q q' : List (Fin n) → ahl n)
    (hqq : ∀ w, w.length ≤ m → q w = q' w) : e.eval q = e.eval q' := by
  induction e with
  | zero => rfl
  | term a w => exact congrArg (axn a) (hqq w h)
  | add e f ihe ihf => exact congrArg₂ (· + ·) (ihe h.1) (ihf h.2)
  | sum f ih => exact Finset.sum_congr rfl (fun i _ => ih i (h i))
theorem bjk.o60 (e : bjk n) {m : ℕ}
    (h : e.c1O m) (q : List (Fin n) → ahl n) (i : Fin n)
    (hq : ∀ w, w.length ≤ m →
      a2R (q w) (q (i :: w)) (EuclideanSpace.single i (1 : ℝ))) :
    a2R (e.eval q) ((e.derivative i).eval q)
      (EuclideanSpace.single i (1 : ℝ)) := by
  induction e with
  | zero => exact a2R.zero _
  | term a w => exact a2R.mul _ _ _ (hq w h) a
  | add e f ihe ihf => exact (ihe h.1).add (ihf h.2)
  | sum f ih => exact a2R.sum _ _ _ (fun j => ih j (h j))
def euO (A : Fin n → Fin n → 𝓢(E, ℝ)) :
    List (Fin n) → bjk n
  | [] => .zero
  | k :: w => .add ((euO A w).derivative k)
      (.sum (fun i => .sum (fun j => .add
        (.term (∂_{EuclideanSpace.single j (1 : ℝ)}
          (∂_{EuclideanSpace.single k (1 : ℝ)} (A i j))) (i :: w))
        (.term (∂_{EuclideanSpace.single k (1 : ℝ)} (A i j)) (j :: i :: w)))))
theorem o61 (A : Fin n → Fin n → 𝓢(E, ℝ))
    (w : List (Fin n)) : (euO A w).c1O (w.length + 1) := by
  induction w with
  | nil => trivial
  | cons k w ih =>
    refine ⟨?_, fun i j => ⟨?_, ?_⟩⟩
    · simpa only [List.length_cons] using
        bjk.o6Z (euO A w) ih k
    · simp only [bjk.c1O, List.length_cons]; omega
    · exact le_rfl
def dSM (A : Fin n → Fin n → 𝓢(E, ℝ))
    (g q : List (Fin n) → ahl n) (w : List (Fin n)) : ahl n :=
  g w + (euO A w).eval q
def gBP (A : Fin n → Fin n → 𝓢(E, ℝ))
    (D : Fin n → ahl n) (G : ahl n) (U : Set E) : Prop :=
  ∀ φ : 𝓢(E, ℝ), Qt φ → tsupport φ ⊆ U →
    (∑ i, ∑ j, inner ℝ (axn (A i j) (D i))
      ((∂_{EuclideanSpace.single j (1 : ℝ)} φ).toLp 2 volume)) =
        inner ℝ G (φ.toLp 2 volume)
theorem vX8 (A : Fin n → Fin n → 𝓢(E, ℝ))
    (g q : List (Fin n) → ahl n) {m : ℕ}
    (hq : btJ q (m + 2)) (hg : btJ g (m + 1))
    (w : List (Fin n)) (hw : w.length ≤ m) (k : Fin n) {U : Set E}
    (heq : gBP A (fun i => q (i :: w)) (dSM A g q w) U) :
    gBP A (fun i => q (i :: k :: w))
      (dSM A g q (k :: w)) U := by
  have hW (i j : Fin n) : a2R (q (i :: w))
      (q (j :: i :: w)) (EuclideanSpace.single j (1 : ℝ)) :=
    hq (i :: w) (by simp only [List.length_cons]; omega) j
  have hswap (i : Fin n) : q (k :: i :: w) = q (i :: k :: w) :=
    vX2 (q w) (fun a => q (a :: w)) (fun a b => q (b :: a :: w))
      (fun a => hq w (by omega) a) hW i k
  have hsource : a2R (dSM A g q w)
      (g (k :: w) + ((euO A w).derivative k).eval q)
        (EuclideanSpace.single k (1 : ℝ)) :=
    (hg w (by omega) k).add ((euO A w).o60
      (o61 A w) q k (fun v hv => hq v (by omega) k))
  intro φ hφ hφU
  have h := vX3 A (fun i => q (i :: w))
    (fun i j => q (j :: i :: w)) (dSM A g q w)
    (g (k :: w) + ((euO A w).derivative k).eval q) k
    hW hsource heq φ hφ hφU
  simpa only [hswap, euN, dSM, euO,
    bjk.eval, add_assoc] using h
theorem vXE
    (u : ahl n) (D : Fin n → ahl n)
    (hD : ∀ i, a2R u (D i) (EuclideanSpace.single i (1 : ℝ)))
    {K : Set E} (hK : Qi K) (huK : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (A : Fin n → Fin n → 𝓢(E, ℝ)) {r ell B : ℝ}
    (hr : 0 < r) (aZT : 0 < ell) (hB : 0 ≤ B)
    (hell : ∀ x ∈ cthickening (3 * r) K, ∀ ξ : Fin n → ℝ,
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (hAB : ∀ i j x, ‖fderiv ℝ (A i j) x‖ ≤ B)
    (g : List (Fin n) → ahl n)
    (heq : gBP A D (g []) (cthickening (3 * r) K)) (s : ℕ) :
    btJ g s → ∃ q : List (Fin n) → ahl n,
      q [] = u ∧ (∀ i, q [i] = D i) ∧ btJ q (s + 2) ∧
        ∀ w, w.length ≤ s → gBP A (fun i => q (i :: w))
          (dSM A g q w) (cthickening (3 * r) K) := by
  classical
  induction s with
  | zero =>
    intro _
    obtain ⟨W, hW⟩ := vX7 u D hD hK huK A
      hr aZT hB hell hAB (g []) heq
    let q : List (Fin n) → ahl n
      | [] => u
      | [i] => D i
      | i :: j :: _ => W j i
    refine ⟨q, rfl, fun _ => rfl, ?_, ?_⟩
    · intro w hw i
      cases w with
      | nil => exact hD i
      | cons j w =>
        have ara : w = [] := List.eq_nil_of_length_eq_zero
          (by simp only [List.length_cons] at hw; omega)
        subst w
        exact (hW j i).2
    · intro w hw
      have ara : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      simpa only [dSM, euO, bjk.eval, add_zero, q]
        using heq
  | succ s ih =>
    intro hg
    obtain ⟨q, hq0, hq1, hq, hqe⟩ := ih (fun w hw i => hg w (by omega) i)
    have hqK : ∀ᵐ x ∂volume, x ∉ K → q [] x = 0 := by
      simpa only [hq0] using huK
    have o62 (w : List (Fin n)) (hw : w.length ≤ s + 1) :
        gBP A (fun i => q (i :: w)) (dSM A g q w)
          (cthickening (3 * r) K) := by
      cases w with
      | nil => exact hqe [] (by simp)
      | cons k w =>
        have hws : w.length ≤ s := by simp only [List.length_cons] at hw; omega
        exact vX8 A g q hq hg w hws k (hqe w hws)
    have aEo : ∀ w : List (Fin n), w.length < s + 2 → ∀ i (φ : 𝓢(E, ℝ)),
        inner ℝ (q (i :: w)) (φ.toLp 2 volume) =
          -(∫ x, q w x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) := by
      intro w hw i φ
      simpa only [bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hq w hw i φ
    obtain ⟨S, eRI, ilH⟩ := ilq
      q (s + 2) hK hqK aEo hr
    have hthick : cthickening (r + r) (cthickening r K) ⊆ cthickening (3 * r) K := by
      simpa only [show r + r + r = 3 * r by ring] using
        cthickening_cthickening_subset       (add_nonneg hr.le hr.le) hr.le K
    have hnext (w : {w : List (Fin n) // w.length = s + 1}) :
        ∃ V : Fin n → Fin n → ahl n, ∀ i j,
          a2R (q (i :: w.val)) (V i j)
            (EuclideanSpace.single j (1 : ℝ)) := by
      obtain ⟨K', hK', fPC⟩ := hq.lAP hK hqK w.val
        (by rw [w.property]; omega)
      have fO (i : Fin n) : Tendsto (fun a =>
          (∂_{EuclideanSpace.single i (1 : ℝ)} (a3b w.val (S a))).toLp
            2 volume) atTop (𝓝 (q (i :: w.val))) := by
        simpa only [a3b] using
          ilH (i :: w.val) (by simp only [List.length_cons, w.property]; omega)
      obtain ⟨V, hV⟩ := o6Y
        (fun a => a3b w.val (S a)) (q w.val)
        (fun i => q (i :: w.val)) (ilH w.val (by rw [w.property]; omega)) fO A
        (fun a => (eRI a).1.of_isClosed_subset (isClosed_tsupport _)
          (lAA w.val (S a)))
        (fun a => (lAA w.val (S a)).trans
          (eRI a).2)
        hr aZT hB (fun x hx => hell x (hthick hx)) hAB (dSM A g q w.val)
        (fun i => (hq w.val (by rw [w.property]; omega) i).jIf
          hK' fPC)
        (fun φ hφ hφK => o62 w.val (by rw [w.property]) φ hφ (hφK.trans hthick))
      exact ⟨V, fun i j => (hV i j).2⟩
    choose V hV using hnext
    let q' : List (Fin n) → ahl n
      | j :: i :: w => if hw : w.length = s + 1 then V ⟨w, hw⟩ i j else q (j :: i :: w)
      | w => q w
    have aas (w : List (Fin n)) (hw : w.length ≤ s + 2) : q' w = q w := by
      cases w with
      | nil => rfl
      | cons i w =>
        cases w with
        | nil => rfl
        | cons j w =>
          have hne : w.length ≠ s + 1 := by simp only [List.length_cons] at hw; omega
          simp only [q', dif_neg hne]
    have hq' : btJ q' (s + 1 + 2) := by
      intro w hw i
      rw [aas w (by omega)]
      by_cases nW : w.length < s + 2
      · rw [aas (i :: w) (by simp only [List.length_cons]; omega)]
        exact hq w nW i
      · cases w with
        | nil => simp only [List.length_nil] at nW; omega
        | cons j w =>
          have htop : w.length = s + 1 := by
            simp only [List.length_cons] at hw nW
            omega
          change a2R (q (j :: w))
            (if h : w.length = s + 1 then V ⟨w, h⟩ j i else q (i :: j :: w))
              (EuclideanSpace.single i (1 : ℝ))
          rw [dif_pos htop]
          exact hV ⟨w, htop⟩ j i
    refine ⟨q', (aas [] (by simp)).trans hq0,
      fun i => (aas [i] (by simp)).trans (hq1 i), hq', ?_⟩
    intro w hw
    have fO : (fun i => q' (i :: w)) = fun i => q (i :: w) := by
      funext i
      exact aas (i :: w) (by simp only [List.length_cons]; omega)
    have hsource : dSM A g q' w = dSM A g q w := by
      unfold dSM
      congr 1
      exact (euO A w).eval_congr (o61 A w) q' q
        (fun v hv => aas v (by omega))
    rw [fO, hsource]
    exact o62 w hw
theorem btJ.mono {q : List (Fin n) → ahl n} {s t : ℕ}
    (hq : btJ q t) (hst : s ≤ t) : btJ q s :=
  fun w hw i => hq w (hw.trans_le hst) i
theorem btJ.sub {q r : List (Fin n) → ahl n} {s : ℕ}
    (hq : btJ q s) (hr : btJ r s) :
    btJ (fun w => q w - r w) s := by
  intro w hw i φ
  simp only [inner_sub_left, hq w hw i φ, hr w hw i φ]
  ring
theorem a2R.finset_sum {ι : Type*} (s : Finset ι)
    (u d : ι → ahl n) (v : E)
    (h : ∀ i ∈ s, a2R (u i) (d i) v) :
    a2R (∑ i ∈ s, u i) (∑ i ∈ s, d i) v := by
  intro φ
  simp only [sum_inner]
  calc
    _ = ∑ i ∈ s, -inner ℝ (u i) ((∂_{v} φ).toLp 2 volume) :=
      Finset.sum_congr rfl (fun i hi => h i hi φ)
    _ = _ := by rw [Finset.sum_neg_distrib]
def bjk.euP (e : bjk n) : List (Fin n) → bjk n
  | [] => e
  | i :: w => (e.euP w).derivative i
theorem bjk.vX9 (e : bjk n) {p : ℕ}
    (he : e.c1O p) (w : List (Fin n)) :
    (e.euP w).c1O (p + w.length) := by
  induction w with
  | nil => simpa only [bjk.euP, List.length_nil, Nat.add_zero] using he
  | cons i w ih =>
    simpa only [bjk.euP, List.length_cons, Nat.add_assoc] using
      (e.euP w).o6Z ih i
theorem bjk.vYa (e : bjk n) {p s : ℕ}
    (he : e.c1O p) (q : List (Fin n) → ahl n)
    (hq : btJ q (s + p)) :
    btJ (fun w => (e.euP w).eval q) s := by
  intro w hw i
  exact (e.euP w).o60 (e.vX9 he w) q i
    (fun v hv => hq v (by omega) i)
def lAL {ι : Type*} [Fintype ι]
    (B : List (Fin n) → ahl n) (Q : ι → List (Fin n) → ahl n)
    (e : ι → bjk n) (w : List (Fin n)) : ahl n :=
  B w + ∑ c, ((e c).euP w).eval (Q c)
theorem vXx {ι : Type*} [Fintype ι]
    (B : List (Fin n) → ahl n) (Q : ι → List (Fin n) → ahl n)
    (e : ι → bjk n) :
    lAL B Q e [] = B [] + ∑ c, (e c).eval (Q c) := rfl
theorem vXv {ι : Type*} [Fintype ι]
    (B : List (Fin n) → ahl n) (Q : ι → List (Fin n) → ahl n)
    (e : ι → bjk n) {s : ℕ}
    (hB : btJ B s) (hQ : ∀ c, btJ (Q c) (s + 1))
    (he : ∀ c, (e c).c1O 1) : btJ (lAL B Q e) s := by
  intro w hw i
  exact (hB w hw i).add (a2R.finset_sum Finset.univ
    (fun c => ((e c).euP w).eval (Q c))
    (fun c => ((e c).euP (i :: w)).eval (Q c))
    (EuclideanSpace.single i (1 : ℝ))
    (fun c _ => (e c).vYa (he c) (Q c) (hQ c) w hw i))
end PoincareMT.fJD
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u
namespace PoincareMT.lzl
variable {n : ℕ} {M : Type u}
  [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "I" => 𝓡 n
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem vQ7
    {X : ℝ → ∀ x : M, Qb I x}
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hX : Ja (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : Qm I M)) u q₀) :
    Ja (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (Bundle.TotalSpace.mk' E q.2 (-(X q.1 q.2)) : Qm I M)) u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hX ⊢
  obtain ⟨vQ8, vQ9⟩ := hX
  refine ⟨vQ8, ?_⟩
  let e := trivializationAt E (Qb I) q₀.2
  have abD := vQ9.neg
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 (q₀.2) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine abD.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with q hq
    simpa using (e.linear ℝ hq).map_neg (X q.1 q.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).map_neg
        (X q₀.1 q₀.2)
theorem vRa
    {g : ℝ → RiemannianMetric n M} {background : RiemannianMetric n M}
    (D : ∀ t : ℝ, aO (g t))
    (B : aO background)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hW : Ja (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (Bundle.TotalSpace.mk' E q.2
          (anS.btI (D q.1) B q.2) :
            Qm (𝓡 n) M)) u q₀) :
    Ja (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (Bundle.TotalSpace.mk' E q.2
          (-(anS.btI (D q.1) B q.2)) :
            Qm (𝓡 n) M)) u q₀ :=
  vQ7
    (n := n)
    (X := fun t x => anS.btI (D t) B x) hW
namespace jHC
structure jHD where
  toFun : (q : M × ℝ) → Qb I q.1
  smooth : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
    (fun q : M × ℝ =>
      (Bundle.TotalSpace.mk' E q.1 (toFun q) : Qm I M))
  bTt : (q : M × ℝ) →
    Qb ((𝓡 n).prod 𝓘(ℝ, ℝ)) q
  bTt_eq : ∀ q,
    bTt q =
      ((equivTangentBundleProd I M 𝓘(ℝ, ℝ) ℝ).symm
        ((Bundle.TotalSpace.mk' E q.1 (toFun q) : Qm I M),
          (Bundle.TotalSpace.mk' ℝ q.2 (1 : ℝ) :
            Qm 𝓘(ℝ, ℝ) ℝ))).2
  bTt_smooth : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ))
    (((𝓡 n).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ)) ∞
    (fun q : M × ℝ =>
      (Bundle.TotalSpace.mk' (E × ℝ) q (bTt q) :
        Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ)))
instance : CoeFun (jHD (n := n) (M := M))
    (fun _ => (q : M × ℝ) → Qb I q.1) :=
  ⟨jHD.toFun⟩
end jHC
namespace jHC
variable [T2Space M]
structure cgP
    (V : jHD (n := n) (M := M)) where
  Φ : (M × ℝ) → ℝ → (M × ℝ)
  apply_zero : ∀ z : M × ℝ, Φ z 0 = z
  o4t : ∀ z : M × ℝ,
    IsMIntegralCurve (Φ z) V.bTt
  vRc : ∀ (z : M × ℝ) (s : ℝ),
    (Φ z s).2 = z.2 + s
  aoa : Qf
      (((𝓡 n).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : (M × ℝ) × ℝ => Φ z.1 z.2)
namespace cgP
variable {V : jHD (n := n) (M := M)}
def b6j (G : cgP V) (t₀ : ℝ) : M → ℝ → M :=
  fun p s => (G.Φ (p, t₀) s).1
theorem vRd (G : cgP V) (z : M × ℝ)
    (s u : ℝ) :
    G.Φ (G.Φ z s) u = G.Φ z (s + u) := by
  have hV : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (((𝓡 n).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ)) 1
      (fun q : M × ℝ =>
        (Bundle.TotalSpace.mk' (E × ℝ) q (V.bTt q) :
          Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    V.bTt_smooth.of_le (by norm_num)
  have aak : IsMIntegralCurve (G.Φ z) V.bTt :=
    G.o4t z
  have eHN : IsMIntegralCurve (G.Φ (G.Φ z s)) V.bTt :=
    G.o4t (G.Φ z s)
  have hshift : IsMIntegralCurve ((G.Φ z) ∘ (· + s)) V.bTt :=
    aak.comp_add s
  have hzero : ((G.Φ z) ∘ (· + s)) 0 = (G.Φ (G.Φ z s)) 0 := by
    simp [Function.comp_apply, G.apply_zero]
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (t₀ := (0 : ℝ)) hV hshift eHN hzero
  simpa [Function.comp_apply, add_comm] using (congrFun heq u).symm
theorem vRe
    (G : cgP V) (t₀ : ℝ) (p : M) (s : ℝ) :
    G.Φ (p, t₀) s = (G.b6j t₀ p s, t₀ + s) := by
  apply Prod.ext
  · rfl
  · exact G.vRc (p, t₀) s
theorem vRf
    (G : cgP V) (t₀ : ℝ) (p : M) (s u : ℝ) :
    G.b6j (t₀ + s) (G.b6j t₀ p s) u =
      G.b6j t₀ p (s + u) := by
  have h := G.vRd (p, t₀) s u
  rw [G.vRe t₀ p s] at h
  simpa [b6j] using congrArg Prod.fst h
@[simp] theorem ae32
    (G : cgP V) (t₀ : ℝ) (p : M) :
    G.b6j t₀ p 0 = p := by
  change (G.Φ (p, t₀) 0).1 = p
  rw [G.apply_zero]
theorem lzm
    (G : cgP V) (t₀ : ℝ) (p : M) (s : ℝ) :
    G.b6j (t₀ + s) (G.b6j t₀ p s) (-s) = p := by
  rw [G.vRf t₀ p s (-s)]
  simp
theorem o4u
    (G : cgP V) (t₀ : ℝ) (p : M) (s : ℝ) :
    G.b6j t₀ (G.b6j (t₀ + s) p (-s)) s = p := by
  have h := G.lzm (t₀ + s) p (-s)
  simpa [add_assoc, add_comm, add_left_comm] using h
theorem o4v
    (G : cgP V) (t₀ s : ℝ) :
    Qf (𝓡 n) (𝓡 n) ∞ (fun p : M => G.b6j t₀ p s) := by
  let A : M → (M × ℝ) × ℝ := fun p => ((p, t₀), s)
  have hA : Qf (𝓡 n)
      (((𝓡 n).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ A := by
    exact (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
  have hcomp := G.aoa.comp hA
  simpa [A, b6j] using hcomp.fst
def ikP (G : cgP V) : ℝ → M → M :=
  fun t x => G.b6j 0 x t
def ikQ (G : cgP V) : ℝ → M → M :=
  fun t x => G.b6j t x (-t)
theorem vRg (G : cgP V) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => G.ikP p.1 p.2) := by
  let A : ℝ × M → (M × ℝ) × ℝ := fun p => ((p.2, 0), p.1)
  have hA : Qf (𝓘(ℝ, ℝ).prod (𝓡 n))
      (((𝓡 n).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ A := by
    exact (contMDiff_snd.prodMk contMDiff_const).prodMk contMDiff_fst
  have hcomp := G.aoa.comp hA
  simpa [A, ikP, b6j] using hcomp.fst
theorem vRh (G : cgP V) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => G.ikQ p.1 p.2) := by
  let hneg : Qf (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun t : ℝ => -t) := contDiff_neg.contMDiff
  let A : ℝ × M → (M × ℝ) × ℝ := fun p => ((p.2, p.1), -p.1)
  have hA : Qf (𝓘(ℝ, ℝ).prod (𝓡 n))
      (((𝓡 n).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ A := by
    exact (contMDiff_snd.prodMk contMDiff_fst).prodMk
      (hneg.comp contMDiff_fst)
  have hcomp := G.aoa.comp hA
  simpa [A, ikQ, b6j] using hcomp.fst
theorem vRi (G : cgP V) (t : ℝ) (x : M) :
    G.ikQ t (G.ikP t x) = x := by
  change G.b6j t (G.b6j 0 x t) (-t) = x
  simpa using G.lzm 0 x t
theorem vRj (G : cgP V) (t : ℝ) (x : M) :
    G.ikP t (G.ikQ t x) = x := by
  change G.b6j 0 (G.b6j t x (-t)) t = x
  simpa using G.o4u 0 x t
noncomputable def fRe
    (G : cgP V) : ℝ → Diffeomorph (𝓡 n) (𝓡 n) M M ∞ :=
  PoincareMT.lzn.fRe
    G.vRg G.vRh
    (fun t x => G.vRi t x)
    (fun t x => G.vRj t x)
@[simp] theorem vRk
    (G : cgP V) (t : ℝ) (x : M) :
    G.fRe t x = G.ikP t x := rfl
@[simp] theorem vRl
    (G : cgP V) (t : ℝ) (x : M) :
    (G.fRe t).symm x = G.ikQ t x := rfl
noncomputable def o4w
    (G : cgP V) (t₀ s : ℝ) :
    Diffeomorph (𝓡 n) (𝓡 n) M M ∞ :=
  { toEquiv :=
      { toFun := fun p : M => G.b6j t₀ p s
        invFun := fun p : M => G.b6j (t₀ + s) p (-s)
        left_inv := fun p => G.lzm t₀ p s
        right_inv := fun p => G.o4u t₀ p s }
    contMDiff_toFun := G.o4v t₀ s
    contMDiff_invFun := by
      simpa using G.o4v (t₀ + s) (-s) }
@[simp] theorem ae33
    (G : cgP V) (t₀ s : ℝ) (p : M) :
    G.o4w t₀ s p = G.b6j t₀ p s := rfl
@[simp] theorem ae34
    (G : cgP V) (t₀ s : ℝ) (p : M) :
    (G.o4w t₀ s).symm p =
      G.b6j (t₀ + s) p (-s) := rfl
end cgP
end jHC
variable {Φ Ψ : ℝ → M → M}
noncomputable def family
    (hΦ : Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2))
    (hΨ : Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2))
    (hΨΦ : ∀ (t : ℝ) (x : M), Ψ t (Φ t x) = x)
    (hΦΨ : ∀ (t : ℝ) (x : M), Φ t (Ψ t x) = x) :
    ℝ → Diffeomorph I I M M ∞ :=
  PoincareMT.lzn.fRe hΦ hΨ hΨΦ hΦΨ
@[simp] theorem ae35
    (hΦ : Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2))
    (hΨ : Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2))
    (hΨΦ : ∀ (t : ℝ) (x : M), Ψ t (Φ t x) = x)
    (hΦΨ : ∀ (t : ℝ) (x : M), Φ t (Ψ t x) = x)
    (t : ℝ) (x : M) :
    family hΦ hΨ hΨΦ hΦΨ t x = Φ t x := rfl
@[simp] theorem ae36
    (hΦ : Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2))
    (hΨ : Qf (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2))
    (hΨΦ : ∀ (t : ℝ) (x : M), Ψ t (Φ t x) = x)
    (hΦΨ : ∀ (t : ℝ) (x : M), Φ t (Ψ t x) = x)
    (t : ℝ) (x : M) :
    (family hΦ hΨ hΨΦ hΦΨ t).symm x = Ψ t x := rfl
end PoincareMT.lzl
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem yx4
    (F : bY n M J) (h : RiemannianMetric n M)
    {t : ℝ} (ht : t ∈ interior J) (p : M) :
    Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (F.metric z.1).cGX h z.2) (t, p) := by
  let e := (chartAt (Qa ℝ (Fin n)) p).symm
  have he : Qh (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  have hp : p ∈ e.target := mem_chart_source _ p
  have hx : e.symm p ∈ e.source := e.map_target hp
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hf := F.jLK ht
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)
  have hh := h.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)
  have hden : Qu ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) =>
      h.zR e z.2) (t, e.symm p) :=
    ContDiffAt.comp (g := h.zR e)
      (f := fun z : ℝ × Qa ℝ (Fin n) => z.2)
      (t, e.symm p) hh.1 contDiffAt_snd
  have hquot : Qu ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) =>
      (F.metric z.1).zR e z.2 / h.zR e z.2)
      (t, e.symm p) := hf.div hden hh.2.ne'
  have jU : Qk (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, ℝ × Qa ℝ (Fin n)) ∞
      (fun z : ℝ × M => (z.1, e.symm z.2)) (t, p) :=
    contMDiffAt_fst.prodMk_space
      ((hei.contMDiffAt (e.open_target.mem_nhds hp)).comp (t, p) contMDiffAt_snd)
  apply (hquot.contMDiffAt.comp (t, p) jU).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto (t, p)) (e.open_target.mem_nhds hp)] with z hz
  symm
  change (F.metric z.1).zR e (e.symm z.2) /
      h.zR e (e.symm z.2) =
    (F.metric z.1).cGX h z.2
  rw [← (F.metric z.1).kVp h e (e.symm z.2)
    (hD.mfderiv_injective (e.map_target hz)), e.right_inv hz]
theorem yx3
    (F : bY n M J) (h : RiemannianMetric n M) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (F.metric z.1).cGX h z.2)
      (interior J ×ˢ univ) :=
  fun z hz => (F.yx4 h hz.1 z.2).contMDiffWithinAt
theorem yx1
    [T3Space M] [Qg M] [Ql M] [SecondCountableTopology M]
    (F : bY n M J) (h : RiemannianMetric n M) (t : ℝ) :
    (F.metric t).e6 = h.e6.withDensity
      (fun x => ENNReal.ofReal ((F.metric t).cGX h x)) :=
  (F.metric t).tyj h
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local instance afqT : Qj (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqU : Qp ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance jacobiLocalBilinGroup :
    Qj (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqV :
    Qp ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 2000000 in
theorem yY7 {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {A B a b t₀ : ℝ}
    (hAB : A < B) (hab : a < b) (hCS : Icc a b ⊆ Icc A B)
    (htime : ∀ s ∈ Icc A B, T - s ^ 2 ∈ J)
    (x : M) (α : ℝ → M) (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (ht₀ : t₀ ∈ Icc a b) (z₀ : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    ∃ z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n),
      bQn F T α (Icc A B) a b z ∧ z t₀ = z₀ := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let B₀ := gMp F T x α
  let C₀ := eXs F T x (Icc A B) α
  let V₀ := dVU F T x (Icc A B) α
  let H₀ := eeg F T x (Icc A B) α
  obtain ⟨hB, hC, hV, hH⟩ := mjz F jo T x α
    (uniqueDiffOn_Icc hAB) htime hCS hU hCU hα hsrc
  obtain ⟨v, hv₀, hv, hvd⟩ := yZo B₀ C₀ V₀ H₀ hB hC hV hH ht₀
    (e.continuousLinearMapAt ℝ (α t₀) z₀.1, e.continuousLinearMapAt ℝ (α t₀) z₀.2)
  let z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
    fun s ↦ (oX x (v s).1 (α s), oX x (v s).2 (α s))
  have yZu := iEp x α (fun s ↦ (v s).1)
    (hα.mono hCU) hv.fst hsrc
  have yZv := iEp x α (fun s ↦ (v s).2)
    (hα.mono hCU) hv.snd hsrc
  obtain ⟨EY⟩ := qcG hab x α (fun s ↦ (v s).1) hv.fst hsrc
    (fun s ↦ (z s).1) (fun _ _ ↦ rfl)
  obtain ⟨EP⟩ := qcG hab x α (fun s ↦ (v s).2) hv.snd hsrc
    (fun s ↦ (z s).2) (fun _ _ ↦ rfl)
  have hαs (s : ℝ) (hs : s ∈ Icc a b) : Qs (𝓘(ℝ, ℝ)) (𝓡 n) α s :=
    ((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp)
  have hpair (s : ℝ) (hs : s ∈ Icc a b) := yY8 F T hab hCS htime x α
    hsrc B₀ C₀ V₀ H₀ v hv EY EP hs (fun _ ↦ rfl) (hvd s hs) (hαs s hs)
  refine ⟨z, ⟨hab, hCS, yZu, yZv, EY, EP, ?_, ?_⟩, ?_⟩
  · intro s hs
    exact (hpair s hs).1
  · intro s hs W
    let w := e.continuousLinearMapAt ℝ (α s) W
    have hw : oX x w (α s) = W := e.symmL_continuousLinearMapAt (hsrc hs) W
    have hq : extChartAt (𝓡 n) x (α s) ∈ (extChartAt (𝓡 n) x).target :=
      (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hsrc hs)
    change cvF F T α (Icc A B) s (oX x (v s).1 (α s))
      (oX x (v s).2 (α s)) _ W = 0
    rw [(hpair s hs).2, ← hw,
      gMq F jo T hAB htime x α (hCS hs) (hsrc hs) (hαs s hs)]
    change ac9 F T x (s, extChartAt (𝓡 n) x (α s))
        (dow F T x (s, extChartAt (𝓡 n) x (α s))
          (V₀ s (v s).1 - H₀ s (v s).2)) w - V₀ s (v s).1 w + H₀ s (v s).2 w = 0
    rw [jFe F T x hq]
    simp only [sub_apply]
    ring
  · change (oX x (v t₀).1 (α t₀), oX x (v t₀).2 (α t₀)) = z₀
    rw [hv₀]
    exact Prod.ext (e.symmL_continuousLinearMapAt (hsrc ht₀) z₀.1)
      (e.symmL_continuousLinearMapAt (hsrc ht₀) z₀.2)
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qg M] [Ql M]
theorem pvK
    {J : Set ℝ} [Qv M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (T iE : ℝ) (hT : T ∈ J) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE)
    (akk : aKl F T iE) :
    Nonempty (dRc F T iE) := by
  let G (p : M) := Classical.choice (akk.euq p)
  exact ⟨{
    dVC := abG.qcY hL akk ko
    mcK := abG.yZX hL akk ko
    idu := fun p _ hτ hmax ↦
      abG.yZY hL akk hT ko acn p hτ hmax
    fgn := fun p _ hτ hmax ↦
      abG.j2t hL akk (G p) aaJ hT ko
        acn hτ hmax
    inm := fun p _ hτ hmax ↦
      ⟨abG.yZZ hL akk (G p) aaJ hT ko acn hτ hmax,
        abG.qcZ hL akk (G p) aaJ hT ko
          acn hτ hmax⟩
    monotone := fun p ↦
      abG.qc0 hL akk (G p) aaJ hT ko acn
    lxV := fun p ↦
      abG.yZ0 hL akk (G p) aaJ hT ko acn
    yZW := fun p _ hA ↦
      abG.yZ1 hL akk (G p) aaJ hT ko acn hA
    qcX := fun p _ hτ hmax heq ↦
      abG.yZ2 hL akk (G p) aaJ hT
        ko acn hτ hmax heq }⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [SecondCountableTopology M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] {J : Set ℝ}
local instance aK7 : Small.{0} M :=
  Poincare.Topology.SecondCountable.small M
noncomputable local instance aK8 :
    Qd (Qa ℝ (Fin n)) (Shrink.{0} M) :=
  Poincare.Manifold.emu _ M
local instance aK9 : Qe (𝓡 n) ∞ (Shrink.{0} M) :=
  Poincare.Manifold.gkr (𝓡 n) M
local instance bsl : T3Space (Shrink.{0} M) :=
  (Poincare.Topology.SecondCountable.bBI M).t3Space
noncomputable def shrink (F : bY n M J) : bY n (Shrink.{0} M) J :=
  F.a5z (Poincare.Manifold.buK (𝓡 n) M).symm
@[simp] theorem dw6 (F : bY n M J)
    (t : ℝ) (x : Shrink.{0} M) :
    (F.shrink.connection t).aF x =
      (F.connection t).aF ((equivShrink M).symm x) :=
  F.fMk _ t x
@[simp] theorem cQ5 (F : bY n M J)
    (t : ℝ) (x : Shrink.{0} M) :
    (F.shrink.connection t).iQ x =
      (F.connection t).iQ ((equivShrink M).symm x) :=
  F.ibj _ t x
@[simp] theorem fMl (F : bY n M J)
    (t : ℝ) (x : Shrink.{0} M) :
    (F.shrink.connection t).aaO x ↔
      (F.connection t).aaO ((equivShrink M).symm x) :=
  F.lhj _ t x
@[simp] theorem cj6 (F : bY n M J)
    (t : ℝ) (x y : Shrink.{0} M) :
    (F.shrink.metric t).edist x y =
      (F.metric t).edist ((equivShrink M).symm x) ((equivShrink M).symm y) :=
  F.jyB _ t x y
@[simp] theorem e8C (F : bY n M J) (t : ℝ) :
    mC (F.shrink.metric t) ↔ mC (F.metric t) :=
  F.lhk _ t
section Volume
variable [Qg M] [Ql M]
noncomputable local instance bZx : Qg (Shrink.{0} M) :=
  borel (Shrink.{0} M)
local instance bZy : Ql (Shrink.{0} M) := ⟨rfl⟩
@[simp] theorem eOf (F : bY n M J)
    (t : ℝ) (x : Shrink.{0} M) (r : ℝ) :
    (F.shrink.metric t).e6 ((F.shrink.metric t).ball x r) =
      (F.metric t).e6 ((F.metric t).ball ((equivShrink M).symm x) r) :=
  F.oI4 _ t x r
end Volume
end PoincareMT.bY
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle Topology
open Set Filter
universe u
namespace PoincareMT.akq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
theorem a65 (S : akq n M) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ S.potential := by
  intro p
  let c := extChartAt (𝓡 n) p
  have hc : IsOpen c.target := isOpen_extChartAt_target p
  have hpc : c p ∈ c.target := mem_extChartAt_target p
  have hcs : Qh (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p
  have a6y (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := p) hy)
  have hpos : ∀ y ∈ c.target, ∀ v : Qa ℝ (Fin n), v ≠ 0 →
      0 < S.metric.c7 c.symm y v v := by
    intro y hy v hv
    change 0 < S.metric.inner (c.symm y)
      (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y v)
    apply S.metric.pos
    intro hz
    exact hv ((a6y y hy).injective (by simpa using hz))
  obtain ⟨gE, DE, V, hV, hpV, hVc, d7⟩ := RiemannianMetric.aIZ
    hc hpc (S.metric.c7 c.symm) (S.metric.apf p)
    (fun y _ v w => S.metric.symm (c.symm y) _ _) hpos
  have hfcomp : ContDiffOn ℝ 2 (S.potential ∘ c.symm) V := by
    intro y hy
    exact ((S.b2G (c.symm y)).comp y
      ((hcs.contMDiffAt (hc.mem_nhds (hVc hy))).of_le
        (by norm_cast : (2 : ℕ∞ω) ≤ ∞))).contDiffAt.contDiffWithinAt
  have heq (y : Qa ℝ (Fin n)) (hy : y ∈ V)
      (v w : Qb (𝓡 n) y) :
      gE.inner y v w = S.metric.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y w) := by
    change gE.jd y v w = _
    rw [d7 y hy]
    rfl
  have mmj (y : Qa ℝ (Fin n)) (hy : y ∈ V)
      (v w : Qa ℝ (Fin n)) :
      DE.k8 (S.potential ∘ c.symm) y v w =
        (1 / 2 : ℝ) * gE.inner y v w - DE.e4 y v w := by
    have hnat := DE.gMU S.connection
      (hcs.contMDiffAt (hc.mem_nhds (hVc hy)))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => a6y z (hVc hz))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => heq z hz)
      (S.b2G (c.symm y)) v w
    have awc := DE.ewE S.connection
      (hcs.contMDiffAt (hc.mem_nhds (hVc hy)))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => a6y z (hVc hz))
      (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz => heq z hz) v w
    rw [hnat, awc, heq y hy v w]
    linarith [S.bMT (c.symm y)
      (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y w)]
  have hh : ∀ v w : Qa ℝ (Fin n),
      ContDiffOn ℝ ∞ (fun y => DE.k8 (S.potential ∘ c.symm) y v w) V := by
    intro v w
    have hg : Qo ℝ ∞ (fun y => gE.jd y v w) :=
      ((contDiff_iff_contDiffAt.mpr gE.afL).clm_apply
        contDiff_const).clm_apply contDiff_const
    have h : Qo ℝ ∞
        (fun y => (1 / 2 : ℝ) * gE.jd y v w - DE.e4 y v w) :=
      (contDiff_const.mul hg).sub (DE.zcY v w)
    exact h.contDiffOn.congr (fun y hy => mmj y hy v w)
  have hs := DE.zcX hV hfcomp hh
  rw [contMDiffAt_iff_source]
  simpa only [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] using
    (hs.contDiffAt (hV.mem_nhds hpV)).contMDiffAt
end PoincareMT.akq
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a3l
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
  {S : akq 3 M} {G : apL S}
theorem p29 (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    (∀ p : q.product.surface × ℝ,
      q.involution p = (q.product.aEC.symm (-(q.product.aEC p.1)), p.2)) ∨
      ∃ c : ℝ, ∀ p : q.product.surface × ℝ,
        q.involution p =
          (q.product.aEC.symm (-(q.product.aEC p.1)), 2 * c - p.2) := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.a0Z
  let := q.product.a4F
  obtain ⟨f, g, hf, hg, hfi, hgi, xg⟩ := q.zdF
  let a := q.product.aEC
  let F : aZ → aZ := fun x ↦ a (f (a.symm x))
  have hF : Isometry F := q.zdJ f g hf hfi xg
  have hFi : Function.Involutive F := by
    intro x
    simp only [F, a.symm_apply_apply]
    rw [hfi (a.symm x), a.apply_symm_apply]
  have hfree : ∀ x z, (F x, g z) ≠ (x, z) := by
    intro x z heq
    apply q.fSp (a.symm x, z)
    rw [xg]
    apply Prod.ext
    · apply a.injective
      exact (congrArg Prod.fst heq).trans (a.apply_symm_apply x).symm
    · exact congrArg (fun p : aZ × ℝ ↦ p.2) heq
  let s₀ : q.product.surface :=
    a.symm ⟨EuclideanSpace.single 0 1, by simp⟩
  have hgd : Differentiable ℝ g := hg.contDiff.differentiable (by simp)
  have hG : Isometry g := zdI hgd hgi
    (q.zdH f g xg s₀)
  rcases Poincare.Geometry.zdD
      hF hG hFi hgi hfree with hid | ⟨c, href⟩
  · left
    rintro ⟨s, z⟩
    rw [xg]
    have h := hid (a s) z
    apply Prod.ext
    · apply a.injective
      change a (f s) = a (a.symm (-a s))
      rw [a.apply_symm_apply]
      simpa only [F, a.symm_apply_apply] using congrArg Prod.fst h
    · exact congrArg (fun p : aZ × ℝ ↦ p.2) h
  · right
    refine ⟨c, ?_⟩
    rintro ⟨s, z⟩
    rw [xg]
    have h := href (a s) z
    apply Prod.ext
    · apply a.injective
      change a (f s) = a (a.symm (-a s))
      rw [a.apply_symm_apply]
      simpa only [F, a.symm_apply_apply] using congrArg Prod.fst h
    · exact congrArg (fun p : aZ × ℝ ↦ p.2) h
end PoincareMT.a3l
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
private theorem qhH {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c) (x : M)
    (u v : Qb (𝓡 n) x)
    (acN : (ac3 g c hc).inner x u u * (ac3 g c hc).inner x v v -
      ((ac3 g c hc).inner x u v) ^ 2 ≠ 0) :
    g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 := by
  intro h
  apply acN
  simp only [a0l]
  calc
    _ = c ^ 2 * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by ring
    _ = 0 := by rw [h, mul_zero]
namespace cig
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
  {S : akq 3 M} {G : apL S}
def eXQ (_C : cig G) : RiemannianMetric 3 M :=
  ac3 S.metric (1 / 4) (by norm_num)
theorem zds (C : cig G)
    (x : M) (u v : Qb (𝓡 3) x)
    (acN : C.eXQ.inner x u u * C.eXQ.inner x v v -
      (C.eXQ.inner x u v) ^ 2 ≠ 0) :
    C.eXQ.abj.oH x u v = 1 := by
  let D := asA S.metric S.connection (1 / 4) (by norm_num)
  have heq : C.eXQ.abj.oH x u v =
      D.oH x u v := by
    simp only [aO.oH,
      C.eXQ.abj.bHY D]
    rfl
  rw [heq, cN6, C.qhG x u v
    (qhH S.metric (1 / 4) (by norm_num) x u v acN)]
  norm_num
theorem zdu (C : cig G)
    (q : ajl 3 → M)
    (hq : ∀ x : ajl 3, ∀ u v : Qb (𝓡 3) x,
      C.eXQ.inner (q x) (mfderiv (𝓡 3) (𝓡 3) q x u)
        (mfderiv (𝓡 3) (𝓡 3) q x v) = (ady 3).inner x u v)
    (t : ℝ) (ht : t < 0) (x : ajl 3) (u v : Qb (𝓡 3) x) :
    (G.flow.metric t).inner (q x) (mfderiv (𝓡 3) (𝓡 3) q x u)
      (mfderiv (𝓡 3) (𝓡 3) q x v) = (-4 * t) * (ady 3).inner x u v := by
  rw [C.j3D t ht]
  have h := hq x u v
  change (1 / 4 : ℝ) * S.metric.inner (q x) (mfderiv (𝓡 3) (𝓡 3) q x u)
    (mfderiv (𝓡 3) (𝓡 3) q x v) = (ady 3).inner x u v at h
  rw [← h]
  ring
end cig
namespace gMX
def scale (t : ℝ) : ℝ := if t < 0 then -4 * t else 1
theorem iO (t : ℝ) : 0 < scale t := by
  unfold scale
  split_ifs with ht
  · nlinarith
  · norm_num
def metric (t : ℝ) : RiemannianMetric 3 (ajl 3) :=
  ac3 (ady 3) (scale t) (iO t)
def connection (t : ℝ) : aO (metric t) :=
  asA (ady 3) (ady 3).abj
    (scale t) (iO t)
theorem inner (t : ℝ) (ht : t < 0) (x : ajl 3)
    (u v : Qb (𝓡 3) x) :
    (metric t).inner x u v = (-4 * t) * (ady 3).inner x u v := by
  simp only [metric, a0l, scale, if_pos ht]
theorem round (t : ℝ) : aC7 (metric t) (connection t) := by
  refine ⟨(scale t)⁻¹, inv_pos.mpr (iO t), fun x u v hu hv huv => ?_⟩
  have acN : (metric t).inner x u u * (metric t).inner x v v -
      ((metric t).inner x u v) ^ 2 ≠ 0 := by rw [hu, hv, huv]; norm_num
  have hbase := qhH (ady 3) (scale t)
    (iO t) x u v acN
  rw [connection, cN6,
    emZ x u v hbase, mul_one]
end gMX
end PoincareMT
end
end
section
noncomputable section
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY.Splitting.brv
def scale (t : ℝ) : ℝ := if t < 0 then -2 * t else 1
theorem iO (t : ℝ) : 0 < scale t := by
  unfold scale
  split_ifs with ht
  · linarith
  · norm_num
def jZI (t : ℝ) : RiemannianMetric 2 (ajl 2) :=
  ac3 (ady 2) (scale t) (iO t)
def gKT (t : ℝ) : aO (jZI t) :=
  asA (ady 2) (ady 2).abj
    (scale t) (iO t)
theorem zi3 (t : ℝ) :
    aC7 (jZI t) (gKT t) := by
  refine ⟨(scale t)⁻¹, inv_pos.mpr (iO t), fun x u v hu hv huv => ?_⟩
  have acN : (ady 2).inner x u u * (ady 2).inner x v v -
      ((ady 2).inner x u v) ^ 2 ≠ 0 := by
    intro hzero
    change scale t * (ady 2).inner x u u = 1 at hu
    change scale t * (ady 2).inner x v v = 1 at hv
    change scale t * (ady 2).inner x u v = 0 at huv
    have hh : (scale t * (ady 2).inner x u u) *
        (scale t * (ady 2).inner x v v) -
        (scale t * (ady 2).inner x u v) ^ 2 = 0 := by
      calc
        _ = scale t ^ 2 * ((ady 2).inner x u u *
            (ady 2).inner x v v -
            ((ady 2).inner x u v) ^ 2) := by ring
        _ = 0 := by rw [hzero, mul_zero]
    rw [hu, hv, huv] at hh
    norm_num at hh
  rw [gKT, cN6,
    emZ x u v acN, mul_one]
variable {N : Type u} [Qc N]
  [Qd (Qa ℝ (Fin 2)) N] [Qe (𝓡 2) ∞ N]
  (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
def metric (t : ℝ) : RiemannianMetric 2 N :=
  (jZI t).atF s s.isLocalDiffeomorph
def connection (t : ℝ) : aO (metric s t) := (metric s t).abj
theorem inner (t : ℝ) (ht : t < 0) (x : N) (u v : Qb (𝓡 2) x) :
    (metric s t).inner x u v = (-2 * t) * inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun y : N => (s y).1) x u)
      (mfderiv (𝓡 2) (𝓡 3) (fun y : N => (s y).1) x v) := by
  change scale t * (ady 2).inner (s x)
    (mfderiv (𝓡 2) (𝓡 2) s x u) (mfderiv (𝓡 2) (𝓡 2) s x v) = _
  rw [scale, if_pos ht, buU]
  have hi : Qf (𝓡 2) (𝓡 3) ∞
      (Subtype.val : aZ → Qa ℝ (Fin 3)) := contMDiff_coe_sphere
  have hd := mfderiv_comp x
    (hi.mdifferentiable (by simp) (s x))
    (s.contMDiff.mdifferentiable (by simp) x)
  change mfderiv (𝓡 2) (𝓡 3) (fun y : N => (s y).1) x = _ at hd
  rw [hd]
  rfl
theorem round (t : ℝ) : aC7 (metric s t) (connection s t) := by
  obtain ⟨c, hc, hsec⟩ := zi3 t
  refine ⟨c, hc, fun x u v hu hv huv => ?_⟩
  rw [(connection s t).cyk (gKT t)
    isOpen_univ s.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)]
  exact hsec (s x) _ _ hu hv huv
end PoincareMT.bY.Splitting.brv
end
end
section
open MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.a9f
variable {M : Type*} [Qc M] [Qg M] [Ql M]
  [T3Space M] [CompactSpace M] [Nonempty M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zkK (D : aO g)
    (hpos : ∀ x, 0 < D.aF x) :
    bJM D =
      (∫ x, D.aF x * Real.log (D.aF x) ∂g.e6) -
      (∫ x, D.aF x ∂g.e6) * Real.log (bMV D) := by
  have hR := D.ayr
  have hi := hR.integrable_of_hasCompactSupport (μ := g.e6)
    (HasCompactSupport.of_compactSpace _)
  have hiL : Integrable (fun x => D.aF x * Real.log (D.aF x))
      g.e6 := (hR.mul (hR.log (fun x => (hpos x).ne'))).integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  rw [zkn D hpos]
  simp_rw [Real.log_div (hpos _).ne' (gM6 D hpos).ne', mul_sub]
  rw [integral_sub hiL (hi.mul_const _), integral_mul_const]
theorem zkL (D : aO g) :
    (∫ x, (D.aF x - bMV D) ^ 2 ∂g.e6) =
      (∫ x, (D.aF x) ^ 2 ∂g.e6) -
      (∫ x, D.aF x ∂g.e6) * bMV D := by
  have hi := D.ayr.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => D.aF x ^ 2) g.e6 :=
    (D.ayr.pow 2).integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have f2m : Integrable (fun x => D.aF x ^ 2 -
      2 * D.aF x * bMV D) g.e6 :=
    hi2.sub ((hi.const_mul _).mul_const _)
  simp_rw [sub_sq]
  rw [integral_add f2m (integrable_const _),
    integral_sub hi2 ((hi.const_mul _).mul_const _), integral_mul_const,
    integral_const_mul, integral_const, smul_eq_mul,
    j4e D]
  ring
end PoincareMT.a9f
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
open Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [Qg M] [Ql M]
  [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zkO (D : aO g)
    {f : M → ℝ} (hf : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hΔ : ∀ x, D.laplacian f x = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  have hn : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient f x) (D.gradient f x)) := by
    intro x
    have oR := D.aH7 (hf x)
    simpa using (contMDiffAt_totalSpace.mp
      (((g.contMDiff x).clm_bundle_apply oR).clm_bundle_apply oR)).2
  have hi := hn.continuous.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hnonneg (x : M) : 0 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
    by_cases h : D.gradient f x = 0
    · simp [h]
    · exact (g.pos _ _ h).le
  have hz : (∫ x, g.inner x (D.gradient f x) (D.gradient f x)
      ∂g.e6) = 0 := by
    have hg := D.dkE hf hf (HasCompactSupport.of_compactSpace _)
    simp only [hΔ, mul_zero, integral_zero] at hg
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hi).mp hz
  let : g.e6.IsOpenPosMeasure := Dirichlet.b9a
  have heq : (fun x => g.inner x (D.gradient f x) (D.gradient f x)) = fun _ => 0 :=
    g.e6.eq_of_ae_eq hae hn.continuous continuous_const
  have oR (x : M) : D.gradient f x = 0 := by
    by_contra h
    have hp := g.pos x (D.gradient f x) h
    have hzero := congrFun heq x
    linarith
  exact Poincare.Manifold.gky
    (hf.mdifferentiable (by norm_num)) fun x v => by
      rw [← D.aha, oR]
      simp
end PoincareMT.aO
end
section
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {M : Type*} [Qc M] [Qg M] [Ql M]
  [T3Space M] [Qd (Qa ℝ (Fin 2)) M]
  [Qe (𝓡 2) ∞ M]
theorem a9f.zkr
    {g h : RiemannianMetric 2 M} (D : aO g) (D' : aO h)
    (heq : g = h) : bJM D = bJM D' := by
  subst h
  have hR : D.aF = D'.aF := by
    funext x
    simp only [aO.aF, aO.e4,
      D.bHY D']
  simp only [bJM, bMV, hR]
variable [T2Space M] [SecondCountableTopology M] [Qv M]
  {K : oz 2 M} {tau : ℝ}
theorem aUH.zks (A : aUH K tau)
    (t : ℝ) (ht : t < 0) :
    a9f.bJM (A.flow.connection t) =
      a9f.bJM (K.flow.connection (tau * t)) := by
  calc
    _ = a9f.bJM
        (asA (K.flow.metric (tau * t))
          (K.flow.connection (tau * t)) (1 / tau) (one_div_pos.mpr A.ai5)) :=
      a9f.zkr _ _ (A.jZR t ht)
    _ = _ := a9f.zki _ _ _
theorem aUH.zkt (A : aUH K tau) :
    a9f.bJM (A.flow.connection (-1)) =
      a9f.bJM (K.flow.connection (-tau)) := by
  exact (A.zks (-1) (by norm_num)).trans
    (congrArg (fun t => a9f.bJM (K.flow.connection t)) (mul_neg_one tau))
theorem afq.zku
    (S : afq K) (σ : ℕ → ℕ) (k : ℕ) :
    a9f.bJM ((S.rescaling (σ k)).flow.connection (-1)) =
      a9f.bJM (K.flow.connection (-S.scale (σ k))) :=
  (S.rescaling (σ k)).zkt
theorem afq.zjX
    (S : afq K) (σ : ℕ → ℕ)
    (h : Tendsto (fun k => a9f.bJM
      ((S.rescaling (σ k)).flow.connection (-1))) atTop (𝓝 0)) :
    Tendsto (fun k => a9f.bJM
      (K.flow.connection (-S.scale (σ k)))) atTop (𝓝 0) := by
  simpa only [S.zku] using h
end PoincareMT
end
section
open MeasureTheory Filter Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.a9f
variable {M : Type*} [Qc M] [Qg M] [Ql M]
  [T3Space M] [CompactSpace M] [Nonempty M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem zkE {g : RiemannianMetric 2 M} (D : aO g)
    {c e : ℝ} (h : ∀ x, |D.aF x - c| ≤ e) :
    |bMV D - c| ≤ e := by
  have hi := D.ayr.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hv := j4d (g := g)
  have hb := norm_integral_le_of_norm_le_const
    (μ := g.e6) (f := fun x => D.aF x - c)
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using h x))
  rw [integral_sub hi (integrable_const c), integral_const, smul_eq_mul,
    j4e D] at hb
  rw [mul_comm (g.e6.real univ) c, ← sub_mul, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hv] at hb
  exact (mul_le_mul_iff_left₀ hv).mp (by simpa only [mul_comm] using hb)
theorem zkF
    {g : ℕ → RiemannianMetric 2 M} (D : ∀ k, aO (g k)) {c : ℝ}
    (hR : TendstoUniformly (fun k x => (D k).aF x) (fun _ => c) atTop) :
    Tendsto (fun k => bMV (D k)) atTop (𝓝 c) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  have h := Metric.tendstoUniformly_iff.mp hR (e / 2) (by positivity)
  rw [eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  exact (zkE (D k) (fun x =>
    le_of_lt (by simpa only [Real.dist_eq, abs_sub_comm] using hN k hk x))).trans_lt
    (by linarith)
theorem zkG
    {g : ℕ → RiemannianMetric 2 M} (D : ∀ k, aO (g k)) {c : ℝ}
    (hc : 0 < c)
    (hR : TendstoUniformly (fun k x => (D k).aF x) (fun _ => c) atTop) :
    TendstoUniformly (fun k x => cvI (bMV (D k))
      ((D k).aF x)) (fun _ => 0) atTop := by
  have hcont : Qy (fun p : ℝ × ℝ => cvI p.1 p.2) (c, c) := by
    unfold cvI
    exact ((continuous_snd.continuousAt.mul
      ((continuous_snd.continuousAt.div continuous_fst.continuousAt hc.ne').log
        (div_ne_zero hc.ne' hc.ne'))).sub continuous_snd.continuousAt).add
      continuous_fst.continuousAt
  have hm := zkF D hR
  apply Metric.tendstoUniformly_iff.mpr
  intro e he
  obtain ⟨d, hd, hde⟩ := Metric.continuousAt_iff.mp hcont e he
  filter_upwards [Metric.tendstoUniformly_iff.mp hR d hd,
    (Metric.tendsto_nhds.mp hm) d hd] with k hk hmk x
  have hdist : dist (bMV (D k), (D k).aF x) (c, c) < d := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hmk, by simpa only [dist_comm] using hk x⟩
  simpa [cvI, hc.ne', dist_comm] using hde hdist
theorem zkp
    {g : ℕ → RiemannianMetric 2 M} (D : ∀ k, aO (g k)) {c V : ℝ}
    (hc : 0 < c)
    (hR : TendstoUniformly (fun k x => (D k).aF x) (fun _ => c) atTop)
    (hV : ∀ᶠ k in atTop, (g k).e6.real univ ≤ V) :
    Tendsto (fun k => bJM (D k)) atTop (𝓝 0) := by
  have hden := zkG D hc hR
  let B := max V 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  apply Metric.tendsto_nhds.mpr
  intro e he
  have heB : 0 < e / (2 * B) := div_pos he (mul_pos (by norm_num) hB)
  filter_upwards [Metric.tendstoUniformly_iff.mp hden (e / (2 * B)) heB, hV]
    with k hk hkV
  have hb := norm_integral_le_of_norm_le_const (μ := (g k).e6)
    (f := fun x => cvI (bMV (D k)) ((D k).aF x))
    (Filter.Eventually.of_forall (fun x =>
      le_of_lt (by simpa only [dist_zero_right, dist_zero_left] using hk x)))
  rw [dist_zero_right]
  refine hb.trans_lt ?_
  calc
    e / (2 * B) * (g k).e6.real univ ≤ e / (2 * B) * B :=
      mul_le_mul_of_nonneg_left (hkV.trans (le_max_left _ _)) heB.le
    _ = e / 2 := by field_simp
    _ < e := by linarith
end PoincareMT.a9f
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.bY
variable {M : Type*} [Qc M] [Qg M] [Ql M]
  [T3Space M] [CompactSpace M] [Qd (Qa ℝ (Fin 2)) M]
  [Qe (𝓡 2) ∞ M] {J : Set ℝ}
theorem zkH
    (F : bY 2 M J) {t : ℝ} (ht : t ∈ interior J)
    {u : ℝ → M → ℝ}
    (hu : ∀ s ∈ interior J, ∀ y : M,
      Qk (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) (s, y)) :
    Qz (fun s => ∫ x, u s x ∂(F.metric s).e6)
      (∫ x, deriv (fun s => u s x) t -
        (F.connection t).aF x * u t x ∂(F.metric t).e6) t := by
  classical
  have hus (r : ℝ) (hr : r ∈ interior J) : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ (u r) :=
    fun x => (hu r hr x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hud (x : M) : DifferentiableAt ℝ (fun r => u r x) t := by
    have h := (hu t ht x).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    exact h.contDiffAt.differentiableAt (by simp)
  have hdt : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => deriv (fun r => u r x) t) :=
    fun x => (Poincare.Manifold.cNZ (hu t ht x)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  let V : M → ℝ := fun x => deriv (fun r => u r x) t -
    (F.connection t).aF x * u t x
  have hV : Qq V := hdt.continuous.sub
    ((F.connection t).ayr.mul (hus t ht).continuous)
  obtain ⟨s, w, hw, hwc, hws, hsum⟩ :=
    PoincareMT.ocy (n := 2)
      (contMDiff_const : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 : ℝ)))
      (HasCompactSupport.of_compactSpace _)
  let φ : M → ℝ → M → ℝ := fun i r x => w i x * u r x
  have hφ (i : M) (r : ℝ) (hr : r ∈ interior J) (x : M) :
      Qk (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => φ i p.1 p.2) (r, x) :=
    ((hw i x).comp (r, x) contMDiffAt_snd).mul (hu r hr x)
  have hφd (i x : M) : deriv (fun r => φ i r x) t -
      (F.connection t).aF x * φ i t x = w i x * V x := by
    dsimp only [φ]
    rw [deriv_const_mul _ (hud x)]
    dsimp [V]
    ring
  have hlocal (i : M) :
      Qz (fun r => ∫ x, φ i r x ∂(F.metric r).e6)
        (∫ x, w i x * V x ∂(F.metric t).e6) t := by
    let e := (chartAt (Qa ℝ (Fin 2)) i).symm
    let K := e.symm '' tsupport (w i)
    have hK : Qi K := (hwc i).isCompact.image_of_continuousOn
      (e.symm.continuousOn.mono (hws i))
    have hKe : K ⊆ e.source := by
      rintro x ⟨y, hy, rfl⟩
      exact e.map_target (hws i hy)
    have heK : e '' K = tsupport (w i) :=
      e.image_symm_image_of_subset_target (hws i)
    have hd := F.zkR ht (hφ i)
      e contMDiffOn_chart_symm contMDiffOn_chart hK.measurableSet hK Subset.rfl hKe
    rw [heK] at hd
    have hfun : (fun r => ∫ x, φ i r x ∂(F.metric r).e6) =ᶠ[𝓝 t]
        (fun r => ∫ x in tsupport (w i), φ i r x ∂(F.metric r).e6) := by
      filter_upwards [] with r
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp only [φ, image_eq_zero_of_notMem_tsupport hx, zero_mul])).symm
    apply (hd.congr_of_eventuallyEq hfun).congr_deriv
    simp_rw [hφd]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have hi (i : M) (r : ℝ) (hr : r ∈ interior J) :
      Integrable (φ i r) (F.metric r).e6 :=
    ((hw i).continuous.mul (hus r hr).continuous).integrable_of_hasCompactSupport
      (hwc i).mul_right
  have hiV (i : M) : Integrable (fun x => w i x * V x) (F.metric t).e6 :=
    ((hw i).continuous.mul hV).integrable_of_hasCompactSupport (hwc i).mul_right
  have k24 (r : ℝ) (hr : r ∈ interior J) :
      (∫ x, u r x ∂(F.metric r).e6) =
        ∑ i ∈ s, ∫ x, φ i r x ∂(F.metric r).e6 := by
    rw [← integral_finsetSum s (fun i _ => hi i r hr)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [φ, ← Finset.sum_mul, hsum x, one_mul]
  have hder : Qz (fun r => ∑ i ∈ s, ∫ x, φ i r x ∂(F.metric r).e6)
      (∑ i ∈ s, ∫ x, w i x * V x ∂(F.metric t).e6) t :=
    HasDerivAt.fun_sum (fun i _ => hlocal i)
  have ae3 : (fun r => ∫ x, u r x ∂(F.metric r).e6) =ᶠ[𝓝 t]
      (fun r => ∑ i ∈ s, ∫ x, φ i r x ∂(F.metric r).e6) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with r hr
    exact k24 r hr
  apply (hder.congr_of_eventuallyEq ae3).congr_deriv
  rw [← integral_finsetSum s (fun i _ => hiV i)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← Finset.sum_mul, hsum x, one_mul]
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oz
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
noncomputable def zjS (K : oz 2 M)
    (tau : ℝ) (kB : 0 < tau) : aUH K tau := by
  have hmap : MapsTo (fun s : ℝ => 0 + s / tau⁻¹) (Iio 0) (Iic 0) := by
    intro s hs
    simp only [zero_add, div_inv_eq_mul, mem_Iic]
    exact le_of_lt (mul_neg_of_neg_of_pos hs kB)
  have hne : (Iio (0 : ℝ)).Nontrivial :=
    ⟨-1, by norm_num, -2, by norm_num, by norm_num⟩
  let F := K.flow.cmV tau⁻¹ (inv_pos.mpr kB) 0 hmap
    (inferInstance : (Iio (0 : ℝ)).OrdConnected) hne
  have htime (t : ℝ) : 0 + t / tau⁻¹ = tau * t := by simp [mul_comm]
  refine {
    ai5 := kB
    flow := F
    dVx := ?_
    e4_scale := ?_
    dDt := ?_
    jZA := ?_ }
  · intro t _ x v w
    simp only [F, bY.cmV, a0l, htime, one_div]
  · intro t _ x v w
    have h :=
      K.flow.yK5 tau⁻¹ (inv_pos.mpr kB) 0 hmap
        (inferInstance : (Iio (0 : ℝ)).OrdConnected) hne t x v w
    change (F.connection t).e4 x v w = _ at h
    rw [htime] at h
    exact h
  · intro t _ x
    have h :=
      K.flow.dDK tau⁻¹ (inv_pos.mpr kB) 0 hmap
        (inferInstance : (Iio (0 : ℝ)).OrdConnected) hne t x
    change (F.connection t).aF x = _ at h
    rw [htime, inv_inv] at h
    exact h
  · intro t _ x
    rw [(F.connection t).hn5,
      (K.flow.connection (tau * t)).hn5]
    have hscalar := K.flow.dDK tau⁻¹ (inv_pos.mpr kB)
      0 hmap (inferInstance : (Iio (0 : ℝ)).OrdConnected) hne t x
    change (F.connection t).aF x = _ at hscalar
    rw [hscalar, htime, inv_inv, abs_mul, abs_of_pos kB]
theorem zjT (K : oz 2 M) :
    ∃ tau : ℕ → ℝ, (∀ k, 0 < tau k) ∧ Tendsto tau atTop atTop ∧
      ∀ k, Nonempty (aUH K (tau k)) := by
  refine ⟨fun k => (k : ℝ) + 1, fun k => by positivity, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  · intro k
    exact ⟨K.zjS ((k : ℝ) + 1) (by positivity)⟩
end PoincareMT.oz
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem j1F (D : aO g)
    {a : M → ℝ} (ha : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ a)
    (x : M) (v b c : Qb (𝓡 n) x) :
    D.j7 (fun y w => a y * g.inner y (w 0) (w 1)) x ![v, b, c] =
      mvfderiv (𝓡 n) a x v * g.inner x b c := by
  have hb := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) b
  have hc := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) c
  have hinner := ((g.contMDiff x).clm_bundle_apply hb).clm_bundle_apply hc
  have c8L : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (FiberBundle.extend (Qa ℝ (Fin n)) b y)
        (FiberBundle.extend (Qa ℝ (Fin n)) c y)) x := by
    simpa using (contMDiffAt_totalSpace.mp hinner).2
  have hprod := mvfderiv_fun_mul ((ha x).mdifferentiableAt (by simp))
    (c8L.mdifferentiableAt (by simp))
  have hg := D.g7O x v b c
  simp only [j7, Fin.sum_univ_two]
  simp
  rw [hprod]
  simp only [add_apply, smul_apply,
    smul_eq_mul, FiberBundle.extend_apply_self]
  rw [hg]
  ring
end PoincareMT.aO
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem gM7 (D : aO g)
    {f : M → ℝ} {lambda : ℝ}
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (x : M) (v w : Qb (𝓡 2) x) :
    D.k8 f x v w = (lambda - (1 / 2 : ℝ) * D.aF x) * g.inner x v w := by
  have h := adR x v w
  rw [D.dcv] at h
  linarith
theorem dGu (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qf (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w) :
    Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
  apply D.zk6 hf
    (a := fun x => lambda - (1 / 2 : ℝ) * D.aF x)
  · exact contMDiff_const.sub (contMDiff_const.mul D.atH)
  · exact D.gM7 adR
theorem qj1 (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qf (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (x : M) (v : Qb (𝓡 2) x) :
    mvfderiv (𝓡 2) D.aF x v =
      D.aF x * mvfderiv (𝓡 2) f x v := by
  have hfs := D.dGu hf adR
  let a := fun y => lambda - (1 / 2 : ℝ) * D.aF y
  have ha : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ a :=
    contMDiff_const.sub (contMDiff_const.mul D.atH)
  have heq : (fun y (w : Fin 2 → Qb (𝓡 2) y) => D.k8 f y (w 0) (w 1)) =
      (fun y w => a y * g.inner y (w 0) (w 1)) := by
    funext y w
    exact D.gM7 adR y (w 0) (w 1)
  have hda (w : Qb (𝓡 2) x) :
      mvfderiv (𝓡 2) a x w = -(1 / 2 : ℝ) * mvfderiv (𝓡 2) D.aF x w := by
    dsimp only [a]
    rw [mvfderiv_fun_sub (g := fun _ : M => lambda)
      (g' := fun y => (1 / 2 : ℝ) * D.aF y) mdifferentiableAt_const
      ((contMDiff_const.mul D.atH x).mdifferentiableAt (by simp))]
    simp [PoincareMT.bsq, mvfderiv_const]
  have hcomm (u w z : Qb (𝓡 2) x) :=
    D.gmd hfs x u w z
  simp_rw [heq, D.j1F ha, hda] at hcomm
  have kq (u w z : Qb (𝓡 2) x) :
      mvfderiv (𝓡 2) f x (D.curvature x u w z) =
        D.aF x / 2 *
          (mvfderiv (𝓡 2) f x u * g.inner x w z -
            g.inner x u z * mvfderiv (𝓡 2) f x w) := by
    rw [← D.aha, g.symm]
    change D.jW x u w (D.gradient f x) z = _
    rw [D.cYp]
    rw [g.symm x u (D.gradient f x), g.symm x w (D.gradient f x),
      D.aha, D.aha]
  simp_rw [kq] at hcomm
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  let b : OrthonormalBasis (Fin 2) ℝ (Qb (𝓡 2) x) :=
    (g.orthonormalBasis x).reindex (finCongr hd)
  have hb (i j : Fin 2) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have hframe (i : Fin 2) : mvfderiv (𝓡 2) D.aF x (b i) =
      D.aF x * mvfderiv (𝓡 2) f x (b i) := by
    fin_cases i
    · have h := hcomm (b 0) (b 1) (b 1)
      norm_num [hb] at h
      change mvfderiv (𝓡 2) D.aF x (b 0) =
        D.aF x * mvfderiv (𝓡 2) f x (b 0)
      linear_combination 2 * h
    · have h := hcomm (b 1) (b 0) (b 0)
      norm_num [hb] at h
      change mvfderiv (𝓡 2) D.aF x (b 1) =
        D.aF x * mvfderiv (𝓡 2) f x (b 1)
      linear_combination 2 * h
  have aj7 : (mvfderiv (𝓡 2) D.aF x).toLinearMap =
      (D.aF x • mvfderiv (𝓡 2) f x).toLinearMap := by
    apply b.toBasis.ext
    exact hframe
  exact congrArg (fun L => L v) aj7
theorem zk7 (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qf (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (x : M) (v : Qb (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y => D.aF y +
      g.inner y (D.gradient f y) (D.gradient f y) - 2 * lambda * f y) x v = 0 := by
  have hfs := D.dGu hf adR
  have oR := D.aH7 (hfs x)
  have hnorm : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x := by
    simpa using (contMDiffAt_totalSpace.mp
      (((g.contMDiff x).clm_bundle_apply oR).clm_bundle_apply oR)).2
  rw [mvfderiv_fun_sub
    (g := fun y => D.aF y + g.inner y (D.gradient f y) (D.gradient f y))
    (g' := fun y => 2 * lambda * f y)
    (((D.atH x).add hnorm).mdifferentiableAt (by simp))
    (((contMDiffAt_const (c := 2 * lambda)).mul (hfs x)).mdifferentiableAt (by simp)),
    mvfderiv_fun_add ((D.atH x).mdifferentiableAt (by simp))
      (hnorm.mdifferentiableAt (by simp))]
  simp only [sub_apply, add_apply, PoincareMT.bsq]
  rw [D.qj1 hf adR,
    D.qh6 (hf x), D.gM7 adR,
    g.symm x v, D.aha]
  ring
theorem zk8 (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qf (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (x : M) (v : Qb (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y => D.aF y * Real.exp (-f y)) x v = 0 := by
  have hfs := D.dGu hf adR
  have hexp : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => Real.exp (-f y)) :=
    Real.contDiff_exp.contMDiff.comp hfs.neg
  have eHS : mvfderiv (𝓡 2) (fun y => Real.exp (-f y)) x v =
      -Real.exp (-f x) * mvfderiv (𝓡 2) f x v := by
    change mvfderiv (𝓡 2) (Real.exp ∘ fun y => -f y) x v = _
    rw [mvfderiv_comp x Real.differentiableAt_exp.mdifferentiableAt
      ((hfs.neg x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv]
    rw [(Real.hasDerivAt_exp (-f x)).hasFDerivAt.fderiv]
    change mvfderiv (𝓡 2) (-f) x v * Real.exp (-f x) =
      -Real.exp (-f x) * mvfderiv (𝓡 2) f x v
    rw [mvfderiv_neg (g := f)]
    simp only [neg_apply]
    ring
  rw [mvfderiv_fun_mul ((D.atH x).mdifferentiableAt (by simp))
    ((hexp x).mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [eHS, D.qj1 hf adR]
  ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace PoincareMT.bY.Splitting.MaximumPrinciple
open Barrier
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vL9
    {D : Set M} (hD : Qi D) (α : M)
    (lC : D ⊆ (chartAt (Qa ℝ (Fin n)) α).source)
    {g : ℝ → RiemannianMetric n M}
    (conn : ∀ t, aO (g t)) {a b : ℝ} (hab : a < b)
    {rho lam Lam H₀ ε : ℝ}
    (jD : 0 < rho) (aq3 : 0 < lam) (cPU : lam ≤ Lam)
    (hH₀ : 0 ≤ H₀) (hε : 0 < ε)
    {gamma : ℝ → Qa ℝ (Fin n)} (hg : Qo ℝ ∞ gamma)
    {v : M → ℝ → ℝ}
    (hv : Qn (fun z : M × ℝ => v z.1 z.2) (D ×ˢ Icc a b))
    (hvs : dCJ conn (interior D) (Ioo a b) v)
    (hbounds : ∀ x ∈ interior D, ∀ t ∈ Ioo a b,
      0 < bAH rho (gamma t) (extChartAt (𝓡 n) α x) →
        lam * ‖extChartAt (𝓡 n) α x - gamma t‖ ^ 2 ≤
            cuk (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t) ∧
          cuk (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t) ≤
            Lam * ‖extChartAt (𝓡 n) α x - gamma t‖ ^ 2 ∧
          eRc (g t) α (extChartAt (𝓡 n) α x) +
            fiL (g t) α (extChartAt (𝓡 n) α x) (extChartAt (𝓡 n) α x - gamma t) +
            ⟪extChartAt (𝓡 n) α x - gamma t, deriv gamma t⟫_ℝ ≤ H₀)
    (oC : ∀ x ∈ D, 0 ≤ v x a)
    (aqD : ∀ x ∈ D, ‖extChartAt (𝓡 n) α x - gamma a‖ < rho → ε ≤ v x a)
    (ahi : ∀ x ∈ D, x ∉ interior D → ∀ t ∈ Icc a b, 0 ≤ v x t)
    (hsupport : ∀ x ∈ D, x ∉ interior D → ∀ t ∈ Icc a b,
      rho ≤ ‖extChartAt (𝓡 n) α x - gamma t‖)
    {q : M} (hq : q ∈ D) (j6 : extChartAt (𝓡 n) α q = gamma b) :
    0 < v q b := by
  let C := dCM rho lam Lam H₀
  let w := eut α rho C a gamma
  have hgd : ∀ t, Qz gamma (deriv gamma t) t := fun t =>
    ((hg.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
  have jU : Qn (fun z : M × ℝ => (z.2, extChartAt (𝓡 n) α z.1))
      (D ×ˢ Icc a b) := by
    apply ContinuousOn.prodMk continuous_snd.continuousOn
    exact (continuousOn_extChartAt α).comp continuous_fst.continuousOn
      (fun z hz => by simpa only [extChartAt_source] using lC hz.1)
  have hw : Qn (fun z : M × ℝ => w z.1 z.2) (D ×ˢ Icc a b) :=
    (vMa rho C a hg).continuous.comp_continuousOn jU
  have hws : ∀ t, Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => w x t) (interior D) :=
    fun t => (o21 α rho C a gamma t).mono
      (interior_subset.trans lC)
  have hwd : ∀ x t, Qz (w x)
      (gAM rho C a gamma t (extChartAt (𝓡 n) α x) (deriv gamma t)) t :=
    fun x t => o22 α rho C a (hgd t) x
  have acM := vMb hD conn hab
    (u := fun x t => ε * w x t)
    (ut := fun x t => ε * gAM rho C a gamma t (extChartAt (𝓡 n) α x) (deriv gamma t))
    (continuousOn_const.mul hw) hv
    (fun t _ => contMDiffOn_const.mul (hws t))
    (fun x _ t _ => (hwd x t).const_mul ε)
    (fun x hx t ht => by
      rw [(conn t).beZ]
      have h := vMc conn α a jD aq3 cPU hH₀
        (hgd t) (lC (interior_subset hx)) (hbounds x hx t ht)
      rw [(hwd x t).deriv] at h
      exact mul_le_mul_of_nonneg_left h hε.le)
    hvs
    (fun x hx => by
      by_cases hdist : ‖extChartAt (𝓡 n) α x - gamma a‖ < rho
      · have hwle : w x a ≤ 1 := by
          simpa [w, eut, cgO] using
            vMd (bAH rho (gamma a) (extChartAt (𝓡 n) α x))
        exact (mul_le_of_le_one_right hε.le hwle).trans (aqD x hx hdist)
      · have hz : w x a = 0 := o23 C a gamma a jD.le (le_of_not_gt hdist)
        simpa only [hz, mul_zero] using oC x hx)
    (fun x hx hn t ht => by
      have hz : w x t = 0 := o23 C a gamma t jD.le (hsupport x hx hn t ht)
      simpa only [hz, mul_zero] using ahi x hx hn t ht)
  have hpos : 0 < ε * w q b := by
    apply mul_pos hε
    change 0 < cgO rho C a gamma b (extChartAt (𝓡 n) α q)
    rw [j6]
    exact vMe C a gamma b jD
  exact hpos.trans_le (acM q hq b ⟨hab.le, le_rfl⟩)
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem pUI (F : kW.{u})
    (hzero : cvj (F.slice 0))
    (ae3 : ∀ (s : ℝ) (hs : s ∈ F.lG)
      (hpost : Nonempty (F.slice s).carrier), letI := hpost
      cvj (F.slice (F.event s hs).kQ) → cvj (F.slice s))
    (T : ℝ) (hT : T ∈ F.vO) : cvj (F.slice T) := by
  have hJ : Icc 0 T ⊆ F.vO := F.aJc.out F.zero_mem hT
  have hfinite : (F.lG ∩ Ioc 0 T).Finite :=
    (F.chl isCompact_Icc hJ).subset
      (inter_subset_inter_right _ Ioc_subset_Icc_self)
  apply Proofs.wI.gJy (F.ao7 hT)
    hfinite (fun t => cvj (F.slice t)) hzero
  · intro a ha b hb hab hfree hA
    rcases hab.eq_or_lt with rfl | hab
    · exact hA
    · let B := F.am3 a b hab
        (fun t ht => hJ ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩) hfree
      exact x8m (B.identify ⟨b, hab.le, le_rfl⟩) hA
  · intro s hs ih x
    let hpost : Nonempty (F.slice s).carrier := ⟨x⟩
    let := hpost
    exact ae3 s hs.1 hpost
      (ih (F.event s hs.1).kQ
        ⟨(F.event s hs.1).ayz, (F.event s hs.1).ag9⟩) x
theorem x8x (F : kW.{u})
    (W : aFb F) (hzero : cvj (F.slice 0))
    (T : ℝ) (hT : T ∈ F.vO) : cvj (F.slice T) := by
  apply pUI F hzero _ T hT
  intro s hs hpost _
  exact pUA (W.topology s hs hpost)
    (W.children s hs hpost).pUi
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT
noncomputable def x8q {A B : l5.{u}}
    (C : a8b A B) (x : B.carrier) :
    {i : Fin C.a4D // C.kind i = .awG ∧
      C.bA8 i = connectedComponent x} := by
  classical
  have hex : ∃ i : Fin C.a4D, C.kind i = .awG ∧
      C.bA8 i = connectedComponent x := by
    have hx : x ∈ ⋃ i : {i // C.kind i = .awG}, C.bA8 i.1 := by
      rw [C.ede]
      exact mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨z, hz⟩ := C.c3e i.1 i.2
    refine ⟨i.1, i.2, ?_⟩
    rw [hz] at hi ⊢
    exact connectedComponent_eq hi
  exact ⟨hex.choose, hex.choose_spec⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [CompactSpace M]
theorem xuh (g : RiemannianMetric 3 M)
    {f : M → ℝ} (hf : Qq f) (x : M) (hfx : 0 < f x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (Real.sqrt (f x))⁻¹ ∧
      sSup (f '' g.ball x r) = r⁻¹ ^ 2 ∧ Qi (closure (g.ball x r)) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : EMetricSpace M := g.fVz
  let V := Metric.eball x (⊤ : ℝ≥0∞)
  have hVclosed : IsClosed V := Metric.isClosed_eball_top
  have xui : IsClopen V := ⟨hVclosed, Metric.isOpen_eball⟩
  let : CompactSpace V := isCompact_iff_compactSpace.mp hVclosed.isCompact
  have hfinite (y z : V) : edist y z ≠ ⊤ := by
    have hy : edist y.val x < ⊤ := y.property
    have hz : edist x z.val < ⊤ := by
      have h : edist z.val x < ⊤ := z.property
      simpa only [edist_comm] using h
    exact ne_of_lt ((edist_triangle y.val x z.val).trans_lt (ENNReal.add_lt_top.mpr ⟨hy, hz⟩))
  let : MetricSpace V := EMetricSpace.toMetricSpace hfinite
  let xV : V := ⟨x, Metric.mem_eball_self (by simp)⟩
  have hed (y z : V) : g.edist y.val z.val = ENNReal.ofReal (dist y z) :=
    edist_dist y z
  have aAt : ∀ R r eta : ℝ, 0 ≤ r → r ≤ R → 0 < eta →
      closedBall xV R ⊆ thickening (R - r + eta) (closedBall xV r) := by
    intro R r eta hr hrR jh y hy
    have hdelta : 0 < R - r + eta := by linarith
    by_cases cQ : dist xV y ≤ r
    · apply Metric.mem_thickening_iff.mpr
      refine ⟨y, ?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_comm] using cQ
      · simpa only [dist_self] using hdelta
    have dAz : r < dist xV y := lt_of_not_ge cQ
    have tO : Manifold.riemannianEDist (𝓡 3) x y.val <
        ENNReal.ofReal (dist xV y + eta) := by
      change g.edist xV.val y.val < _
      rw [hed]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := xV) (y := y)])).mpr
        (by linarith)
    obtain ⟨gamma, axj, aTx, kN, uj⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt tO
    have xuj : gamma '' Icc (0 : ℝ) 1 ⊆ connectedComponent x :=
      (isPreconnected_Icc.image gamma kN.continuousOn).subset_connectedComponent
        ⟨0, by norm_num, axj⟩
    have d8U (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : gamma s ∈ V :=
      xui.connectedComponent_subset xV.property (xuj ⟨s, hs, rfl⟩)
    have hcont : Qn (fun s => (g.edist x (gamma s)).toReal) (Icc (0 : ℝ) 1) := by
      intro s hs
      have hfin : edist x (gamma s) ≠ ⊤ := by
        have h := d8U s hs
        change edist (gamma s) x < ⊤ at h
        exact ne_of_lt (by simpa only [edist_comm] using h)
      have hd : Qn (fun v : ℝ => edist x (gamma v)) (Icc (0 : ℝ) 1) :=
        continuous_edist.comp_continuousOn (continuousOn_const.prodMk kN.continuousOn)
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun v : ℝ => edist x (gamma v))
        (ENNReal.continuousAt_toReal hfin) (hd s hs)
    have hstart : (g.edist x (gamma 0)).toReal = 0 := by
      rw [axj]
      change (edist x x).toReal = 0
      simp only [edist_self, ENNReal.toReal_zero]
    have j6 : (g.edist x (gamma 1)).toReal = dist xV y := by
      rw [aTx, show x = xV.val from rfl, hed, ENNReal.toReal_ofReal dist_nonneg]
    have hrange : r ∈ Icc (g.edist x (gamma 0)).toReal (g.edist x (gamma 1)).toReal := by
      rw [hstart, j6]
      exact ⟨hr, dAz.le⟩
    obtain ⟨s, hs, hdist⟩ := intermediate_value_Icc zero_le_one hcont hrange
    let z : V := ⟨gamma s, d8U s hs⟩
    have be0 : dist xV z = r := hdist
    have hp := Manifold.riemannianEDist_le_pathELength
      (kN.mono (Icc_subset_Icc le_rfl hs.2)) axj rfl hs.1
    have htail := Manifold.riemannianEDist_le_pathELength
      (kN.mono (Icc_subset_Icc hs.1 le_rfl)) rfl aTx hs.2
    change g.edist xV.val z.val ≤ _ at hp
    change g.edist z.val y.val ≤ _ at htail
    rw [hed, be0] at hp
    rw [hed] at htail
    have hsum : ENNReal.ofReal (r + dist z y) < ENNReal.ofReal (dist xV y + eta) := by
      rw [ENNReal.ofReal_add hr dist_nonneg]
      exact (add_le_add hp htail).trans_lt
        ((Manifold.pathELength_add hs.1 hs.2).trans_lt uj)
    have hsum' : r + dist z y < dist xV y + eta :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := xV) (y := y)])).mp hsum
    apply Metric.mem_thickening_iff.mpr
    refine ⟨z, ?_, ?_⟩
    · change dist z xV ≤ r
      rw [dist_comm, be0]
    · have hy' : dist xV y ≤ R := by simpa only [Metric.mem_closedBall, dist_comm] using hy
      rw [dist_comm]
      linarith
  obtain ⟨r, hr, hrR, hnorm⟩ :=
    Metric.psS xV
      aAt (hf.comp continuous_subtype_val) hfx
  have hball : Subtype.val '' Metric.ball xV r = g.ball x r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change g.edist xV.val z.val < ENNReal.ofReal r
      rw [hed]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by
        simpa only [Metric.mem_ball, dist_comm] using hz)
    · intro hy
      have hyV : y ∈ V := by
        change edist y x < ⊤
        rw [edist_comm]
        exact (show g.edist x y < ENNReal.ofReal r from hy).trans (ENNReal.ofReal_lt_top)
      refine ⟨⟨y, hyV⟩, ?_, rfl⟩
      have hy' : ENNReal.ofReal (dist xV ⟨y, hyV⟩) < ENNReal.ofReal r := by
        rw [← hed]
        exact hy
      simpa only [Metric.mem_ball, dist_comm] using (ENNReal.ofReal_lt_ofReal_iff hr).mp hy'
  have a6E : (fun y : V => f y.val) '' Metric.ball xV r = f '' g.ball x r := by
    rw [← hball, image_image]
  exact ⟨r, hr, hrR, by rwa [← a6E], isClosed_closure.isCompact⟩
theorem pG2 (g : RiemannianMetric 3 M)
    (D : aO g) (x : M) (hR : 0 < D.aF x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (Real.sqrt (D.aF x))⁻¹ ∧
      aem g D (g.ball x r) = r⁻¹ ^ 2 ∧
      Qi (closure (g.ball x r)) := by
  obtain ⟨r, hr, hrR, hnorm, hcompact⟩ := xuh g
    (nD.atH D).continuous x hR
  exact ⟨r, hr, hrR, by simpa only [aem, image_eq_range] using hnorm, hcompact⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xQO
    {g : RiemannianMetric 3 M} (D : aO g)
    {B : r6 3 M 2} (hB : vX B) :
    D.j7 (fun y v => B y v - g.inner y (v 0) (v 1)) =
      D.j7 B := by
  have hsub := D.cYN hB
    (rH.ev7 g)
  funext x v
  rw [hsub]
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change D.j7 B x ![v 0, v 1, v 2] -
      D.j7 (fun y w => g.inner y (w 0) (w 1)) x
        ![v 0, v 1, v 2] = _
  rw [D.hk9]
  simp
theorem xQP
    {g : RiemannianMetric 3 M} (D : aO g)
    {B : r6 3 M 2} (hB : vX B)
    (j : ℕ) (hj : 0 < j) :
    D.aaC
        (fun y v => B y v - g.inner y (v 0) (v 1)) j =
      D.aaC B j := by
  cases j with
  | zero => omega
  | succ j =>
    induction j with
    | zero =>
        change D.j7
            (fun y v => B y v - g.inner y (v 0) (v 1)) =
          D.j7 B
        exact xQO D hB
    | succ j ih =>
        change D.j7
            (D.aaC
              (fun y v => B y v - g.inner y (v 0) (v 1)) (j + 1)) =
          D.j7
            (D.aaC B (j + 1))
        rw [ih (by omega)]
theorem xQg
    {g : RiemannianMetric 3 M} (D : aO g)
    {B : r6 3 M 2} (hB : vX B)
    (m : ℕ) (x : M) :
    aYV g D B m x =
      g.acp (fun y v => B y v - g.inner y (v 0) (v 1)) x ^ 2 +
        ∑ j ∈ Finset.range m,
          g.acp (D.aaC B (j + 1)) x ^ 2 := by
  unfold aYV
  rw [Finset.sum_range_succ']
  have hshift :
      (∑ k ∈ Finset.range m,
        g.acp (D.aaC
          (fun y v => B y v - g.inner y (v 0) (v 1)) (k + 1)) x ^ 2) =
      ∑ k ∈ Finset.range m,
        g.acp (D.aaC B (k + 1)) x ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [xQP D hB (k + 1) (by omega)]
  rw [hshift]
  have hzero : D.aaC
      (fun y v => B y v - g.inner y (v 0) (v 1)) 0 =
      (fun y v => B y v - g.inner y (v 0) (v 1)) := rfl
  rw [hzero, add_comm]
section Round
end Round
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xpA
    {M : Type*} [Qc M] [Qd E M]
    [Qe (𝓡 3) ∞ M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {U : Set E} (hU : IsOpen U) (e : E → M)
    (he : Qh (𝓡 3) (𝓡 3) ∞ e U)
    {K : Set E} (hK : Qi K) (hKU : K ⊆ U)
    (m : ℕ) {rho : ℝ} (jD : 0 < rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |s - t| < delta → ∀ x ∈ K, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun y =>
          (F.metric s).c7 e y -
          (F.metric t).c7 e y) x‖ < rho := by
  exact Proofs.je.pFE
    hab F hU he hK hKU m jD
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable def eci (H τ : ℝ) : ℝ := Real.exp (-54 * H * τ) / 4
noncomputable def ivn (H τ : ℝ) : ℝ := 9 * Real.exp (54 * H * τ) / 4
theorem gHv (H τ : ℝ) : 0 < eci H τ := by
  unfold eci
  positivity
theorem xsr (H τ : ℝ) : 0 < ivn H τ := by
  unfold ivn
  positivity
variable {M : Type u} [Qc M] [Qd E M]
  [Qe (𝓡 3) ∞ M] [T2Space M]
theorem bm7.gHB {τ R H ρ : ℝ} (hτ : 0 < τ) (hH : 0 ≤ H)
    (F : bY 3 M (Icc (-τ) 0)) (C : bm7 (F.metric 0) R)
    (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (H * s ^ 2) * Real.exp (max 1 (H * s ^ 2)) ≤ 3)
    (kq : ∀ t ∈ Icc (-τ) 0, ∀ y ∈ C.chart '' Metric.ball 0 R,
      (F.connection t).iQ y ≤ H)
    {t : ℝ} (ht : t ∈ Icc (-τ) 0) {x : E}
    (hx : x ∈ Metric.closedBall 0 (2 * ρ)) (v : E) :
    eci H τ * ‖v‖ ^ 2 ≤ (F.metric t).c7 C.chart x v v ∧
      (F.metric t).c7 C.chart x v v ≤ ivn H τ * ‖v‖ ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
  have hb := C.pGq (F.connection 0) hρR cQ (kq 0 h0) hx v
  let w := mfderiv (𝓡 3) (𝓡 3) C.chart x v
  have hnonneg (s : ℝ) : 0 ≤ (F.metric s).inner (C.chart x) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric s).pos _ _ hw).le
  have m5 : ∀ s ∈ Icc (-τ) 0,
      |(F.connection s).e4 (C.chart x) w w| ≤ (27 * H) * (F.metric s).inner (C.chart x) w w := by
    intro s hs
    have h := (F.connection s).bxt (C.chart x) w
    have hdim : Module.finrank ℝ (Qb (𝓡 3) (C.chart x)) = 3 :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kq s hs _
        ⟨x, Metric.closedBall_subset_ball hρR hx, rfl⟩) (by norm_num)) (hnonneg s))
  have htime := F.cHo (convex_Icc (-τ) 0) (Subset.refl _)
    (C.chart x) w (27 * H) m5 h0 ht
  have kB : |t - 0| ≤ τ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hlo : Real.exp (-54 * H * τ) * (F.metric 0).c7 C.chart x v v ≤
      (F.metric t).c7 C.chart x v v := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg 0)) htime.1
    nlinarith [mul_le_mul_of_nonneg_left kB (by positivity : 0 ≤ 54 * H)]
  have hhi : (F.metric t).c7 C.chart x v v ≤
      Real.exp (54 * H * τ) * (F.metric 0).c7 C.chart x v v := by
    apply htime.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg 0))
    nlinarith [mul_le_mul_of_nonneg_left kB (by positivity : 0 ≤ 54 * H)]
  constructor
  · calc
      _ = Real.exp (-54 * H * τ) * ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by
        unfold eci
        ring
      _ ≤ Real.exp (-54 * H * τ) * (F.metric 0).c7 C.chart x v v :=
        mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos _).le
      _ ≤ _ := hlo
  · apply hhi.trans
    calc
      _ ≤ Real.exp (54 * H * τ) * ((9 / 4 : ℝ) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos _).le
      _ = _ := by unfold ivn; ring
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.alE.dd1
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g₀ : RiemannianMetric n M}
theorem iAf {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    ENNReal.ofReal (t - a) < lifetime g₀ ↔
      ENNReal.ofReal t < ENNReal.ofReal a + lifetime g₀ := by
  have heq : ENNReal.ofReal t = ENNReal.ofReal a + ENNReal.ofReal (t - a) := by
    rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr ht)]
    congr 1
    ring
  rw [heq, ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top]
noncomputable def fZD (hunique : cIT n M)
    (A : Solution g₀) (a : ℝ) (ha : 0 ≤ a) :
    bY n M
      {t : ℝ | a ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal a + lifetime g₀} :=
  (eyd hunique A).translate (-a)
    (by
      rintro s ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.1], by
        simpa only [sub_eq_add_neg] using (iAf ha ht.1).mpr ht.2⟩)
    ⟨by
      intro s hs t ht r hr
      exact ⟨hs.1.trans hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt ht.2⟩⟩
    (by
      have hstart : ENNReal.ofReal a < ENNReal.ofReal a + lifetime g₀ := by
        simpa only [sub_self, ENNReal.ofReal_zero] using
          (iAf ha (le_refl a)).mp (by
            simpa only [sub_self, ENNReal.ofReal_zero] using ayl A)
      refine ⟨a, ⟨le_rfl, hstart⟩, a + A.time / 2,
        ⟨by linarith [A.af7], ?_⟩, ?_⟩
      · apply (iAf ha (by linarith [A.af7])).mp
        rw [add_sub_cancel_left]
        exact iAg A (by linarith [A.af7])
      · linarith [A.af7])
theorem pVg (hunique : cIT n M)
    (A : Solution g₀) (a : ℝ) (ha : 0 ≤ a) :
    (fZD hunique A a ha).metric a = g₀ := by
  change (eyd hunique A).metric (a + -a) = g₀
  rw [add_neg_cancel]
  exact pVh hunique A
theorem x9X (A : Solution g₀) (a : ℝ) :
    ENNReal.ofReal a < ENNReal.ofReal a + lifetime g₀ := by
  simpa only [add_zero] using
    (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mpr (ayl A)
theorem x9Y {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (F : bY n M (Ico a b)) (z5 : F.metric a = g₀) :
    ENNReal.ofReal b ≤ ENNReal.ofReal a + lifetime g₀ := by
  let B : Solution g₀ := {
    time := b - a
    af7 := sub_pos.mpr hab
    flow := F.translate a
      (K := Ico 0 (b - a))
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ordConnected_Ico
      ⟨0, ⟨le_rfl, by linarith⟩, (b - a) / 2,
        ⟨by linarith, by linarith⟩, by linarith⟩
    initial := by
      change F.metric (0 + a) = g₀
      simpa only [zero_add] using z5 }
  have heq : ENNReal.ofReal b = ENNReal.ofReal a + ENNReal.ofReal (b - a) := by
    rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr hab.le)]
    congr 1
    ring
  rw [heq]
  exact add_le_add le_rfl (pVi B)
theorem x9Z [CompactSpace M]
    (hlocal : a6O n M) (A : Solution g₀) (a : ℝ) (ha : 0 ≤ a)
    (hfinite : ENNReal.ofReal a + lifetime g₀ ≠ ⊤)
    (C s : ℝ) (hs : s < (ENNReal.ofReal a + lifetime g₀).toReal) :
    ∃ t ∈ Ioo (max a s) (ENNReal.ofReal a + lifetime g₀).toReal, ∃ x : M,
      C < ((fZD hlocal.2.1 A a ha).connection t).iQ x := by
  have hL : lifetime g₀ ≠ ⊤ := by
    intro h
    exact hfinite (by rw [h, add_top])
  have j6 : (ENNReal.ofReal a + lifetime g₀).toReal = a + (lifetime g₀).toReal := by
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hL, ENNReal.toReal_ofReal ha]
  obtain ⟨t, ht, x, hx⟩ := x90 hlocal A hL C (s - a)
    (by rw [j6] at hs; linarith)
  refine ⟨a + t, ⟨?_, ?_⟩, x, ?_⟩
  · have ht0 := (le_max_left 0 (s - a)).trans_lt ht.1
    have hts := (le_max_right 0 (s - a)).trans_lt ht.1
    exact max_lt (by linarith) (by linarith)
  · rw [j6]
    linarith [ht.2]
  · change C < ((eyd hlocal.2.1 A).connection ((a + t) + -a)).iQ x
    rw [show (a + t) + -a = t by ring]
    exact hx
end PoincareMT.alE.dd1
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.kW
theorem yaB (F : kW.{u}) {b : ℝ}
    (hb : b ∈ F.lG) :
    ∃ a : ℝ, a ∈ F.vO ∧ (a = 0 ∨ a ∈ F.lG) ∧ a < b ∧
      Ico a b ⊆ F.vO ∧ Disjoint F.lG (Ioo a b) := by
  have hbF := F.aiI hb
  have hbpos : 0 < b := lt_of_le_of_ne (F.ao7 hbF)
    (fun h => F.cAv (h ▸ hb))
  have htime : Icc 0 b ⊆ F.vO :=
    F.aJc.out F.zero_mem hbF
  let A : Set ℝ := insert 0 (F.lG ∩ Ico 0 b)
  have hfin : A.Finite :=
    ((F.chl isCompact_Icc htime).subset
      (inter_subset_inter_right _ Ico_subset_Icc_self)).insert 0
  have hne : A.Nonempty := ⟨0, mem_insert _ _⟩
  have ha := hne.csSup_mem hfin
  have hab : sSup A < b := (hfin.csSup_lt_iff hne).mpr (by
    intro x hx
    rcases hx with hx | hx
    · simpa only [hx] using hbpos
    · exact hx.2.2)
  have ha0 : 0 ≤ sSup A := le_csSup hfin.bddAbove (mem_insert _ _)
  refine ⟨sSup A, htime ⟨ha0, hab.le⟩, ?_, hab, ?_, ?_⟩
  · rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr ha.1
  · exact fun x hx => htime ⟨ha0.trans hx.1, hx.2.le⟩
  · apply disjoint_left.mpr
    intro s hs hsI
    have hsA : s ∈ A := Or.inr ⟨hs, ha0.trans hsI.1.le, hsI.2⟩
    exact (not_lt_of_ge (le_csSup hfin.bddAbove hsA)) hsI.1
theorem icX (F : kW.{u}) {b : ℝ}
    (hb : b ∈ F.lG) [Nonempty (F.slice b).carrier]
    (C s : ℝ) (hs : s < b) :
    ∃ t ∈ Ioo s b, ∃ x : (F.slice t).carrier,
      C < (F.connection t).iQ x := by
  obtain ⟨a, ha, hstart, hab, htime, hfree⟩ := F.yaB hb
  have : Nonempty (F.slice a).carrier := by
    by_contra hn
    let : IsEmpty (F.slice a).carrier := ⟨fun x => hn ⟨x⟩⟩
    exact (F.bMs a b ha (F.aiI hb) hab.le inferInstance).false
      (Classical.choice (inferInstance : Nonempty (F.slice b).carrier))
  obtain ⟨t, ht, x, hx⟩ := F.cSO a b ha hstart hab htime hfree
    (Or.inl hb) C s hs
  exact ⟨t, ⟨(le_max_right a s).trans_lt ht.1, ht.2⟩, x, hx⟩
end PoincareMT.kW
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} (W : al9 F)
  {T : ℝ} (hT : T ∈ F.lG) (hTW : T ∈ W.interval)
theorem yaC :
    Disjoint F.lG
      (Ioo (@kW.event F T hT (W.cm9 T hTW)).kQ T) := by
  let E := @kW.event F T hT (W.cm9 T hTW)
  have hstart : E.kQ ∈ W.interval :=
    W.aJd.out W.zero_mem hTW ⟨E.ayz, E.ag9.le⟩
  let : CompactSpace (F.slice E.kQ).carrier :=
    isCompact_univ_iff.mp (F.aLV E.kQ (W.afN hstart))
  apply disjoint_left.mpr
  intro b hb hbI
  have hbW : b ∈ W.interval :=
    W.aJd.out hstart hTW ⟨hbI.1.le, hbI.2.le⟩
  let : Nonempty (F.slice b).carrier := W.cm9 b hbW
  obtain ⟨C, hC⟩ := dd1.pVo E.aiO
    (K := Icc E.kQ b) isCompact_Icc (fun _ ht => ⟨ht.1, ht.2.trans_lt hbI.2⟩)
  obtain ⟨t, ht, x, hx⟩ := F.icX hb C E.kQ hbI.1
  have htE : t ∈ Ico E.kQ T := ⟨ht.1.le, ht.2.trans hbI.2⟩
  let y := (E.abr ⟨t, htE⟩).symm x
  have hnorm := (E.aiO.connection t).bj7
    (F.connection t) isOpen_univ (E.abr ⟨t, htE⟩).contMDiff.contMDiffOn
    (fun z _ v w => (E.bhk ⟨t, htE⟩ z v w).symm) (mem_univ y)
  rw [(E.abr ⟨t, htE⟩).apply_symm_apply x] at hnorm
  exact (not_lt_of_ge (hnorm ▸ hC t ⟨ht.1.le, ht.2.le⟩ y)) hx
end PoincareMT.alE.bnc
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.l5
variable (S : l5.{u}) (U : Opens S.carrier)
theorem ya0 (q : U) :
    (extChartAt (𝓡 3) q).target ⊆ (extChartAt (𝓡 3) (q : S.carrier)).target := by
  intro z hz
  exact ⟨hz.1, (chartAt (Qa ℝ (Fin 3)) (q : S.carrier)).subtypeRestr_target_subset
    ⟨q⟩ hz.2⟩
theorem iAn (q : U) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    (extChartAt (𝓡 3) (q : S.carrier)).symm z =
      ((extChartAt (𝓡 3) q).symm z : S.carrier) :=
  (chartAt (Qa ℝ (Fin 3)) (q : S.carrier)).subtypeRestr_symm_eqOn ⟨q⟩ hz.2
theorem ya1 (q : U) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : S.carrier)).symm z =
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z := by
  have iJ : (fun y => (extChartAt (𝓡 3) (q : S.carrier)).symm y) =ᶠ[𝓝 z]
      (fun y => ((extChartAt (𝓡 3) q).symm y : S.carrier)) :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target q).mem_nhds hz)
      (fun _ hy => S.iAn U q hy)
  have hdiff := mfderiv_comp z
    (Poincare.Geometry.Manifold.ahV.gks
      (I := 𝓡 3) U ((extChartAt (𝓡 3) q).symm z)).mdifferentiableAt
    (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp))
  rw [Poincare.Geometry.Manifold.ahV.a6g] at hdiff
  rw [iJ.mfderiv_eq]
  ext v
  exact congrArg (fun A => A v) hdiff
theorem ya2 (g : RiemannianMetric 3 S.carrier)
    (q : U) (a b : Fin 3) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    bmZ (S.cKh U g) q a b z =
      bmZ g (q : S.carrier) a b z := by
  dsimp only [bmZ, ea7]
  rw [pVr,
    Poincare.Geometry.Manifold.ahV.a6g]
  change g.inner ((extChartAt (𝓡 3) q).symm z : S.carrier)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z _)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z _) =
    g.inner ((extChartAt (𝓡 3) (q : S.carrier)).symm z)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : S.carrier)).symm z _)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : S.carrier)).symm z _)
  rw [S.iAn U q hz, S.ya1 U q hz]
  rfl
theorem ya3 (g : RiemannianMetric 3 S.carrier)
    (q : U) (k : ℕ) (a b : Fin 3) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    iteratedFDeriv ℝ k (bmZ (S.cKh U g) q a b) z =
      iteratedFDeriv ℝ k (bmZ g (q : S.carrier) a b) z := by
  have iJ := Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target q).mem_nhds hz)
    (fun w hw => S.ya2 U g q a b hw)
  exact (iJ.iteratedFDeriv ℝ k).self_of_nhds
theorem ya4 {B : l5.{u}}
    (g : RiemannianMetric 3 B.carrier) (f : S.carrier → B.carrier)
    (q : U) (a b : Fin 3) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    bd6 g (fun w => f ((extChartAt (𝓡 3) q).symm w)) a b z =
      bd6 g (fun w => f ((extChartAt (𝓡 3) (q : S.carrier)).symm w))
        a b z := by
  have iJ : (fun w => f ((extChartAt (𝓡 3) q).symm w)) =ᶠ[𝓝 z]
      (fun w => f ((extChartAt (𝓡 3) (q : S.carrier)).symm w)) := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz] with w hw
    rw [S.iAn U q hw]
  simp only [bd6, iJ.mfderiv_eq]
  rw [S.iAn U q hz]
theorem ya5 {B : l5.{u}}
    (g : RiemannianMetric 3 B.carrier) (f : S.carrier → B.carrier)
    (q : U) (k : ℕ) (a b : Fin 3) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    iteratedFDeriv ℝ k
      (bd6 g (fun w => f ((extChartAt (𝓡 3) q).symm w)) a b) z =
    iteratedFDeriv ℝ k
      (bd6 g
        (fun w => f ((extChartAt (𝓡 3) (q : S.carrier)).symm w)) a b) z := by
  have iJ := Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target q).mem_nhds hz)
    (fun w hw => S.ya4 U g f q a b hw)
  exact (iJ.iteratedFDeriv ℝ k).self_of_nhds
end PoincareMT.l5
namespace PoincareMT
theorem a6T.bUd
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier} {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (h : a6T A B g gT f U T)
    (V : Opens A.carrier) (hVU : (V : Set A.carrier) ⊆ U) :
    a6T (A.bUd V) B (fun t => A.cKh V (g t)) gT
      (fun x => f x.val) univ T := by
  intro q _ C hC hCt _ k a b ε hε
  have hsub : (extChartAt (𝓡 3) q.val).symm '' C ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    rw [A.iAn V q (hCt hz)]
    exact hVU ((extChartAt (𝓡 3) q).symm z).property
  obtain ⟨d, hd, hbound⟩ := h q.val (hVU q.property) C hC
    (hCt.trans (A.ya0 V q)) hsub k a b ε hε
  refine ⟨d, hd, ?_⟩
  intro t htd htT z hz
  rw [A.ya3 V (g t) q k a b (hCt hz),
    A.ya5 V gT f q k a b (hCt hz)]
  exact hbound t htd htT z hz
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
namespace l5
variable (S : l5.{u}) (U : Opens S.carrier)
    {J : Set ℝ} (F : bY 3 S.carrier J)
def fZF : bY 3 (S.bUd U).carrier J := F.cAk U
@[simp] theorem aflb (t : ℝ) :
    (S.fZF U F).metric t = S.cKh U (F.metric t) := rfl
@[simp] theorem aflc (t : ℝ) :
    (S.fZF U F).connection t = S.eV7 U (F.metric t) := rfl
@[simp] theorem afld (t : ℝ) (x : (S.bUd U).carrier) :
    ((S.fZF U F).connection t).aF x =
      (F.connection t).aF x.val :=
  S.l68 U (F.metric t) (F.connection t) x
@[simp] theorem afle (t : ℝ) (x : (S.bUd U).carrier) :
    ((S.fZF U F).connection t).iQ x =
      (F.connection t).iQ x.val :=
  S.pVs U (F.metric t) (F.connection t) x
@[simp] theorem aflf (t : ℝ) (x : (S.bUd U).carrier) :
    ((S.fZF U F).connection t).agn x =
      (F.connection t).agn x.val :=
  S.l69 U (F.metric t) (F.connection t) x
end l5
namespace ak4
variable {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
    (e : ak4 A B U V)
def dd2 : c3f (U := U) → B.carrier := fun x => e.map x
theorem fov :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e.dd2 := by
  intro x
  exact (e.fZE.isLocalDiffeomorph x).comp (𝓡 3) B.carrier
    (Poincare.auM (𝓡 3)
      (jXg (V := V)) (e.fZE x))
def fZG {J : Set ℝ} (F : bY 3 B.carrier J) :
    bY 3 (A.bUd (c3f (U := U))).carrier J :=
  F.caM e.dd2 e.fov
    (fun t => ((F.metric t).atF
      e.dd2 e.fov).abj)
@[simp] theorem aflg {J : Set ℝ} (F : bY 3 B.carrier J)
    (t : ℝ) (x : c3f (U := U)) (v w : Qb (𝓡 3) x) :
    ((e.fZG F).metric t).inner x v w =
      (F.metric t).inner (e.map x)
        (mfderiv (𝓡 3) (𝓡 3) e.dd2 x v)
        (mfderiv (𝓡 3) (𝓡 3) e.dd2 x w) := rfl
@[simp] theorem aflh {J : Set ℝ} (F : bY 3 B.carrier J)
    (t : ℝ) (x : c3f (U := U)) :
    ((e.fZG F).connection t).aF x =
      (F.connection t).aF (e.map x) :=
  ((e.fZG F).connection t).av9
    (F.connection t) isOpen_univ e.fov.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
@[simp] theorem afli {J : Set ℝ} (F : bY 3 B.carrier J)
    (t : ℝ) (x : c3f (U := U)) :
    ((e.fZG F).connection t).iQ x =
      (F.connection t).iQ (e.map x) :=
  ((e.fZG F).connection t).bj7
    (F.connection t) isOpen_univ e.fov.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
end ak4
namespace amG
variable {g₀ : k5} {K : agd} {P : aEX}
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T)
def gJI :
    bY 3 ((slice E.kQ).bUd
      (ak4.c3f (U := E.acu))).carrier
      (Ico E.kQ T) :=
  (slice E.kQ).fZF
    (ak4.c3f (U := E.acu)) E.aiO
def iAi {J : Set ℝ} (F : bY 3 (slice T).carrier J) :
    bY 3 ((slice E.kQ).bUd
      (ak4.c3f (U := E.acu))).carrier J :=
  E.abT.fZG F
end amG
end PoincareMT
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
namespace amG
variable {g₀ : k5} {K : agd} {P : aEX}
  {S : ℝ → l5.{u}}
  {g : ∀ t, RiemannianMetric 3 (S t).carrier} {T : ℝ}
  (E : amG g₀ K P S g T)
theorem pVu [Nonempty (S T).carrier] :
    (interior E.at5).Nonempty := by
  classical
  by_cases hzero : E.w6 = 0
  · have adJ : (⋃ i, (E.caps i).carrier) = ∅ := by
      ext x
      simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
      intro i
      exact (Nat.not_lt_zero i.val (hzero ▸ i.isLt)).elim
    have hpost : E.at5 = univ := by
      simpa only [adJ, union_empty] using E.b13
    rw [hpost, interior_univ]
    exact univ_nonempty
  · let i : Fin E.w6 := ⟨0, Nat.pos_of_ne_zero hzero⟩
    let N := (E.vP i).b9
    let V := N.region (-N.epsilon⁻¹) 0
    have hV : IsOpen V := adY.bXK N _ _
    have hVne : V.Nonempty := by
      obtain ⟨z, _, _⟩ := N.amF ▸ N.aay
      have oQ : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
      let s : Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨-N.epsilon⁻¹ / 2, by
        constructor <;> linarith⟩
      refine ⟨(N.coordinate (z.1, s)).val, (N.coordinate (z.1, s)).property, ?_⟩
      rw [N.dD_left]
      dsimp [s]
      constructor <;> linarith
    have hpre : E.aaA.inverse '' V ⊆ E.acu := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := E.cSM i hy
      rw [← hxy, E.aaA.tA (E.bjp hx)]
      exact hx
    have hopen : IsOpen (E.aaA.inverse '' V) :=
      E.aaA.symm.l7a hV (by simp)
    have hne : (interior E.acu).Nonempty :=
      (hVne.image E.aaA.inverse).mono (interior_maximal hpre hopen)
    rw [← E.abT.image_interior]
    exact hne.image E.abT.map
end amG
theorem yas (F : kW.{u}) (t : ℝ) :
    IsOpen (aUP F t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hT : t ∈ F.lG
  · let : Nonempty (F.slice t).carrier := ⟨x⟩
    rw [gJH F t hT]
    exact isOpen_interior.mem_nhds (hx hT)
  · rw [eb9 F t hT]
    exact Filter.univ_mem
theorem yat (F : kW.{u}) (t : ℝ)
    [Nonempty (F.slice t).carrier] : (aUP F t).Nonempty := by
  by_cases hT : t ∈ F.lG
  · rw [gJH F t hT]
    exact (F.event t hT).pVu
  · rw [eb9 F t hT]
    exact univ_nonempty
namespace alE.bnc
variable {F : kW.{u}} (W : al9 F)
def region (t : ℝ) : Set (F.slice t).carrier :=
  {x | t ∈ W.interval ∧ x ∈ aUP F t}
theorem cuS (t : ℝ) : IsOpen (region W t) := by
  by_cases ht : t ∈ W.interval
  · have heq : region W t = aUP F t := Set.ext fun _ => and_iff_right ht
    rw [heq]
    exact yas F t
  · simp only [region, ht, false_and, ofPred_false, isOpen_empty]
def cTJ (t : ℝ) : Opens (F.slice t).carrier := ⟨region W t, cuS W t⟩
def slice (t : ℝ) : l5.{u} := (F.slice t).bUd (cTJ W t)
def metric (t : ℝ) : RiemannianMetric 3 (slice W t).carrier :=
  (F.slice t).cKh (cTJ W t) (F.metric t)
def connection (t : ℝ) : aO (metric W t) :=
  (F.slice t).eV7 (cTJ W t) (F.metric t)
def forward (t : ℝ) : (slice W t).carrier → (F.slice t).carrier := Subtype.val
theorem aXf (t : ℝ) : Nonempty (slice W t).carrier ↔ t ∈ W.interval := by
  constructor
  · rintro ⟨x⟩
    exact x.property.1
  · intro ht
    let : Nonempty (F.slice t).carrier := W.cm9 t ht
    obtain ⟨x, hx⟩ := yat F t
    exact ⟨⟨x, ht, hx⟩⟩
theorem az5 (t : ℝ) : Topology.IsOpenEmbedding (forward W t) :=
  (F.slice t).yam (cTJ W t)
theorem aa6 (t : ℝ) : Qf (𝓡 3) (𝓡 3) ∞ (forward W t) :=
  (F.slice t).iAh (cTJ W t)
theorem b2n (t : ℝ) (ht : t ∈ W.interval) :
    range (forward W t) = aUP F t := by
  change range (Subtype.val : (slice W t).carrier → (F.slice t).carrier) = _
  rw [(F.slice t).yan (cTJ W t)]
  ext x
  exact and_iff_right ht
theorem amg (t : ℝ) (x : (slice W t).carrier)
    (v w : Qb (𝓡 3) x) :
    (F.metric t).inner (forward W t x)
      (mfderiv (𝓡 3) (𝓡 3) (forward W t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (forward W t) x w) = (metric W t).inner x v w := rfl
theorem aBH (t : ℝ) (x : (slice W t).carrier) :
    (F.connection t).aF (forward W t x) =
      (connection W t).aF x :=
  ((F.slice t).l68 (cTJ W t) (F.metric t) (F.connection t) x).symm
theorem dqx (t : ℝ) (x : (slice W t).carrier) :
    (F.connection t).iQ (forward W t x) =
      (connection W t).iQ x :=
  ((F.slice t).pVs (cTJ W t)
    (F.metric t) (F.connection t) x).symm
theorem ewU (t : ℝ) (x : (slice W t).carrier) :
    (F.connection t).agn (forward W t x) =
      (connection W t).agn x :=
  ((F.slice t).l69 (cTJ W t)
    (F.metric t) (F.connection t) x).symm
theorem b4V (t : ℝ) (U : Set (slice W t).carrier) :
    m7 (F.metric t) (forward W t '' U) =
      m7 (metric W t) U :=
  (F.slice t).yao (cTJ W t) (F.metric t) U
theorem l6M (t : ℝ) (ht : t ∈ W.interval) (hT : t ∉ F.lG)
    (x y : (slice W t).carrier) :
    (F.metric t).edist (forward W t x) (forward W t y) = (metric W t).edist x y := by
  have wD : (cTJ W t : Set (F.slice t).carrier) = univ := by
    ext z
    simp only [cTJ, Opens.coe_mk, region, mem_ofPred_eq, ht, true_and,
      eb9 F t hT, mem_univ]
  exact ((F.slice t).yap (cTJ W t)
    (wD ▸ isClosed_univ) (F.metric t) x y).symm
def inverse (t : ℝ) (ht : t ∈ W.interval) : (F.slice t).carrier → (slice W t).carrier := by
  let : Nonempty (slice W t).carrier := (aXf W t).mpr ht
  exact Function.invFun (forward W t)
theorem tA (t : ℝ) (ht : t ∈ W.interval) :
    Function.LeftInverse (inverse W t ht) (forward W t) := by
  let : Nonempty (slice W t).carrier := (aXf W t).mpr ht
  exact Function.leftInverse_invFun (az5 W t).injective
theorem z7 (t : ℝ) (ht : t ∈ W.interval) :
    LeftInvOn (forward W t) (inverse W t ht) (range (forward W t)) := by
  rintro _ ⟨x, rfl⟩
  rw [tA W t ht x]
theorem yF (t : ℝ) (ht : t ∈ W.interval) :
    Qh (𝓡 3) (𝓡 3) ∞ (inverse W t ht) (range (forward W t)) := by
  let : Nonempty (slice W t).carrier := (aXf W t).mpr ht
  exact (metric W t).fE3
    (F.metric t) (aa6 W t) (az5 W t).injective
    (amg W t)
end alE.bnc
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.Terminal
theorem ybD {X : Type u} [Qc X]
    [LocallyConnectedSpace X] (K : Set X) (hK : Qi K) :
    ∃ R : Finset X, (R : Set X) ⊆ K ∧
      ∀ x ∈ K, ∃ y ∈ R, connectedComponent x = connectedComponent y := by
  classical
  obtain ⟨R, hR⟩ := hK.elim_finite_subcover
    (fun y : K => connectedComponent y.val) (fun _ => isOpen_connectedComponent)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponent⟩)
  refine ⟨R.image Subtype.val, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hR hx)
    exact ⟨y.val, Finset.mem_image.mpr ⟨y, hy, rfl⟩, (connectedComponent_eq hxy).symm⟩
end PoincareMT.alE.Terminal
namespace PoincareMT.arM
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.cKj
def ba5 (S : l5.{u}) : l5.{u} :=
  S.bUd ⊥
instance yey (S : l5.{u}) :
    IsEmpty (ba5 S).carrier :=
  ⟨fun x => x.property⟩
def pXi {S : l5.{u}} (g : RiemannianMetric 3 S.carrier) :
    RiemannianMetric 3 (ba5 S).carrier := S.cKh ⊥ g
def bcB {S : l5.{u}} (g : RiemannianMetric 3 S.carrier) (T : ℝ) :
    bY 3 (ba5 S).carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < ⊤} where
  metric _ := pXi g
  connection _ := (pXi g).abj
  interval := by
    constructor
    intro a ha b _ x hx
    exact ⟨ha.1.trans hx.1, ENNReal.ofReal_lt_top⟩
  nontrivial := ⟨T, ⟨le_rfl, ENNReal.ofReal_lt_top⟩,
    T + 1, ⟨by linarith, ENNReal.ofReal_lt_top⟩, by linarith⟩
  smooth := by intro p _; exact isEmptyElim p.2
  equation _ _ x := isEmptyElim x
variable (F : kW.{u}) (T : ℝ)
def slice (t : ℝ) : l5.{u} :=
  ajG.slice F T (ba5 (F.slice 0)) (bcB (F.metric 0) T) t
def metric (t : ℝ) : RiemannianMetric 3 (slice F T t).carrier :=
  ajG.metric F T (ba5 (F.slice 0)) (bcB (F.metric 0) T) t
theorem fZ0 {t : ℝ} (ht : T ≤ t) : IsEmpty (slice F T t).carrier := by
  change IsEmpty
    (ajG.family F T (ba5 (F.slice 0)) (bcB (F.metric 0) T) t).1.carrier
  rw [ajG.cnY F T _ _ ht]
  exact yey _
theorem bMs (I : aGo F T)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (he : IsEmpty (slice F T s).carrier) :
    IsEmpty (slice F T t).carrier := by
  have hTs : T ≤ s := by
    by_contra hn
    have hsT : s < T := lt_of_not_ge hn
    have hsF : s ∈ F.vO := I.azJ ▸ (show s ∈ Ico 0 T from ⟨hs, hsT⟩)
    obtain ⟨x⟩ := I.b2v s hsF
    exact he.false
      (ajG.bel F T (ba5 (F.slice 0)) (bcB (F.metric 0) T) s hsT x)
  exact fZ0 F T (hTs.trans hst)
end PoincareMT.alE.cKj
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
structure dFO {F : kW.{u}} {T : ℝ}
    (L : aRq F T) where
  history : apc L.cvl
  geometry : aDq.l9.boH history.generalized
theorem btn.jUF (P : btn.{u})
    {F : kW.{u}} {T : ℝ} (L : aRq F T) :
    Nonempty (dFO L) := by
  obtain ⟨H⟩ := P.yss L
  obtain ⟨G⟩ := aDq.l9.eO2 H.generalized P.m11 P.m12
  exact ⟨⟨H, G⟩⟩
end PoincareMT
end
