/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import PoincareCore.Part233
import PoincareCore.Part234
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => MDifferentiableAt
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => HasCompactSupport
local notation:max "Qo" => IsCompact
local notation:max "Qp" => ConnectedSpace
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => ContMDiff
local notation:max "Qs" => DifferentiableAt
local notation:max "Qt" => UniqueDiffWithinAt
local notation:max "Qu" => ContinuousOn
local notation:max "Qv" => ContDiff
local notation:max "Qw" => ContMDiffAt
local notation:max "Qx" => ContDiffAt
local notation:max "Qy" => Continuous
local notation:max "Qz" => TangentBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem owN (a b : ℝ) :
    Real.exp a * (b - a) ≤ Real.exp b - Real.exp a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, add_sub_cancel] at h
  nlinarith
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem k7V
    {H : Plane → ℝ} (hHc : Qy H)
    (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 ≤ a2T x →
      c * (‖x‖ - 1) ≤ H x ∧ c * (2 - ‖x‖) ≤ 1 - H x := by
  obtain ⟨alpha, aal, avZ⟩ := ov6 D
  have hs (t : ℝ) : Qr (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Plane => Real.exp (t * ‖y‖ ^ 2)) := by
    apply contMDiff_iff_contDiff.mpr
    exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hclosed (x : Plane) (hx : x ∈ aaP) : 0 ≤ a2T x :=
    ((csL x).mpr hx).le
  have hu := juT D hHc hHs ab7 (hs alpha)
    (fun x hx => (avZ x (hclosed x hx)).1.le)
    (Real.exp (alpha * 4) - Real.exp alpha) (Real.exp alpha) (fun x hx => by
      rcases (fKk x).mp hx with h | h
      · simp [h, hinner x h]
      · norm_num [h, o9 x h])
  have hl := juT D hHc hHs ab7 (hs (-alpha))
    (fun x hx => (avZ x (hclosed x hx)).2.le)
    (-(Real.exp (-alpha) - Real.exp (-alpha * 4))) (Real.exp (-alpha)) (fun x hx => by
      rcases (fKk x).mp hx with h | h
      · simp [h, hinner x h]
      · norm_num [h, o9 x h])
  let A := Real.exp (alpha * 4) - Real.exp alpha
  let B := Real.exp (-alpha) - Real.exp (-alpha * 4)
  have hA : 0 < A := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hB : 0 < B := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  let c0 := alpha * Real.exp alpha / A
  let c1 := alpha * Real.exp (-alpha * 4) / B
  have hc0 : 0 < c0 := div_pos (mul_pos aal (Real.exp_pos _)) hA
  have hc1 : 0 < c1 := div_pos (mul_pos aal (Real.exp_pos _)) hB
  refine ⟨min c0 c1, lt_min hc0 hc1, ?_⟩
  intro x hx
  have hxnorm := (dPU x).mp hx
  have csM : ‖x‖ - 1 ≤ ‖x‖ ^ 2 - 1 := by
    nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hxnorm.1)]
  have cZW : 2 - ‖x‖ ≤ 4 - ‖x‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxnorm.2)
      (show 0 ≤ ‖x‖ + 1 by positivity)]
  have hup := hu x hx
  have hlo := hl x hx
  have k8h := owN alpha (alpha * ‖x‖ ^ 2)
  have n9t := owN (-alpha * 4) (-alpha * ‖x‖ ^ 2)
  have ju2 : A * c0 = alpha * Real.exp alpha := by
    dsimp only [c0]
    field_simp
  have uj1 : B * c1 = alpha * Real.exp (-alpha * 4) := by
    dsimp only [c1]
    field_simp
  have h0 : c0 * (‖x‖ - 1) ≤ H x := by
    apply (mul_le_mul_iff_right₀ hA).mp
    rw [← mul_assoc, ju2]
    have aj7 := mul_le_mul_of_nonneg_left csM
      (mul_pos aal (Real.exp_pos alpha)).le
    dsimp only [A] at *
    nlinarith
  have h1 : c1 * (2 - ‖x‖) ≤ 1 - H x := by
    apply (mul_le_mul_iff_right₀ hB).mp
    rw [← mul_assoc, uj1]
    have aj7 := mul_le_mul_of_nonneg_left cZW
      (mul_pos aal (Real.exp_pos (-alpha * 4))).le
    dsimp only [B] at *
    nlinarith
  constructor
  · exact (mul_le_mul_of_nonneg_right (min_le_left c0 c1)
      (sub_nonneg.mpr hxnorm.1)).trans h0
  · exact (mul_le_mul_of_nonneg_right (min_le_right c0 c1)
      (sub_nonneg.mpr hxnorm.2)).trans h1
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
theorem ulX (w : aeI D aaP)
    {H : Plane → ℝ} (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (i : Fin 2) :
    MemLp (fun x => fderiv ℝ H x (EuclideanSpace.single i 1)) 2
      (volume.restrict aaP) := by
  let q := bcb
  let hq := bqx
  let hqc := bs5
  let U : Plane → ℝ := fun x => H x - q x
  have hUs : Qj ℝ ∞ U aaP :=
    (contMDiffOn_iff_contDiffOn.mp hHs).sub (contMDiff_iff_contDiff.mp hq).contDiffOn
  have bKY : U =ᵐ[g.e6.restrict aaP]
      (toL2 D aaP w : Plane → ℝ) := by
    filter_upwards [aXS, ae_restrict_of_ae (Lp.coeFn_add
      ((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q)
      (toL2 D aaP w)),
      ae_restrict_of_ae ((hq.continuous.memLp_of_hasCompactSupport hqc).coeFn_toLp)]
      with x hx h7m hxq
    change H x = ((((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q) +
      toL2 D aaP w : Lp ℝ 2 g.e6) : Plane → ℝ) x at hx
    rw [h7m, Pi.add_apply, hxq] at hx
    change H x - q x = _
    linarith
  have hOK : aaP ⊆ {x : Plane | 0 ≤ a2T x} :=
    fun x hx => ((csL x).mpr hx).le
  let P : Lp ℝ 2 (volume.restrict aaP) :=
    bR4 (OpenPartialHomeomorph.refl Plane)
      contMDiffOn_id contMDiffOn_id dAq (by simp) hOK
      (EuclideanSpace.single i 1) w
  have hP : (P : Plane → ℝ) =ᵐ[volume.restrict aaP]
      fun x => fderiv ℝ U x (EuclideanSpace.single i 1) :=
    atf.n0o
      dAq hOK a5t subset_rfl w hUs bKY i
  have hUp : MemLp (fun x => fderiv ℝ U x (EuclideanSpace.single i 1)) 2
      (volume.restrict aaP) := MemLp.ae_eq hP (Lp.memLp P)
  have hqs := contMDiff_iff_contDiff.mp hq
  have hqp : MemLp (fun x => fderiv ℝ q x (EuclideanSpace.single i 1)) 2
      (volume.restrict aaP) :=
    (((hqs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hqc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))).restrict aaP
  apply MemLp.ae_eq ?_ (hUp.add hqp)
  filter_upwards [ae_restrict_mem a5t.measurableSet] with x hx
  have hdx := (contMDiffAt_iff_contDiffAt.mp
    (hHs.contMDiffAt (a5t.mem_nhds hx))).differentiableAt (by simp)
  have hd : fderiv ℝ U x = fderiv ℝ H x - fderiv ℝ q x :=
    fderiv_sub hdx (hqs.differentiable (by simp) x)
  change fderiv ℝ U x (EuclideanSpace.single i 1) +
    fderiv ℝ q x (EuclideanSpace.single i 1) = _
  rw [hd]
  simp
theorem ju3 (w : aeI D aaP)
    {H : Plane → ℝ} (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ)) :
    IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP := by
  have hi (i : Fin 2) : IntegrableOn
      (fun x => (fderiv ℝ H x (EuclideanSpace.single i 1)) ^ 2) aaP :=
    (ulX D w hHs aXS i).integrable_sq
  have heq (x : Plane) : ‖fderiv ℝ H x‖ ^ 2 =
      ∑ i : Fin 2, (fderiv ℝ H x (EuclideanSpace.single i 1)) ^ 2 := by
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual (fderiv ℝ H x)
  simp_rw [heq]
  exact integrable_finsetSum _ (fun i _ => hi i)
theorem uj7 :
    ∃ (H : Plane → ℝ) (u : aeI D aaP),
      Qy H ∧ Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      H =ᵐ[g.e6.restrict aaP]
        (cfP D aaP bcb
          bqx bs5 u : Plane → ℝ) ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      (∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP ∧
      ∀ v : aeI D aaP,
        aIA D aaP u v = cQv D aaP
          bcb bqx
          bs5 v := by
  obtain ⟨H, u, hHc, hHs, aXS, ab7, hinner, o9, hrange, ayH⟩ :=
    uiB D
  exact ⟨H, u, hHc, hHs, aXS, ab7, hinner, o9, hrange,
    ju3 D u hHs aXS, ayH⟩
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.RiemannianMetric
theorem fVP {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g h : RiemannianMetric n M} (heq : ∀ x v w, g.inner x v w = h.inner x v w) : g = h := by
  have hi : g.inner = h.inner := by funext x; ext v w; exact heq x v w
  cases g
  cases h
  cases hi
  rfl
end PoincareMT.RiemannianMetric
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qp M] {K : oz n M}
noncomputable def f0L (S : afq K)
    (P : agf K) (j : ℕ) (Q : S.iCB P j) :
    S.p44 P j Q := Classical.choice (S.yDt P j Q)
noncomputable def ar9 (S : afq K)
    (P : agf K) : ∀ j, S.iCB P j
  | 0 => Classical.choice (S.yzY P 0)
  | j + 1 => (S.f0L P j (S.ar9 P j)).next
noncomputable def gK7 (S : afq K)
    (P : agf K) (j : ℕ) :
    Diffeomorph (𝓡 n) (𝓡 n) (S.ar9 P j).apv.f9.carrier
      (S.ar9 P (j + 1)).apv.f9.carrier ∞ :=
  (S.f0L P j (S.ar9 P j)).equiv
noncomputable def blv (S : afq K)
    (P : agf K) : ∀ j,
    Diffeomorph (𝓡 n) (𝓡 n) (S.ar9 P 0).apv.f9.carrier
      (S.ar9 P j).apv.f9.carrier ∞
  | 0 => Diffeomorph.refl _ _ ∞
  | j + 1 => (S.blv P j).trans (S.gK7 P j)
theorem yDu (S : afq K)
    (P : agf K) (j : ℕ) :
    S.blv P j (S.ar9 P 0).apv.m4.base =
      (S.ar9 P j).apv.m4.base := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change S.gK7 P j (S.blv P j
      (S.ar9 P 0).apv.m4.base) = _
    rw [ih]
    exact (S.f0L P j (S.ar9 P j)).p45
noncomputable def cCQ (S : afq K)
    (P : agf K) (j : ℕ) :
    bY n (S.ar9 P 0).apv.f9.carrier
      (Ioo (ccg j + 1) (bUl j + 1)) :=
  (S.ar9 P j).apv.m4.flow.a5z
    (S.blv P j)
theorem yDv (S : afq K)
    (P : agf K) (j : ℕ) (t : ℝ)
    (ht : t ∈ Ioo (ccg j + 1) (bUl j + 1))
    (ht' : t ∈ Ioo (ccg (j + 1) + 1) (bUl (j + 1) + 1)) :
    (S.cCQ P (j + 1)).metric t = (S.cCQ P j).metric t := by
  apply RiemannianMetric.fVP
  intro x v w
  simp only [cCQ, bY.eOe]
  have hd := mfderiv_comp x
    ((S.gK7 P j).contMDiff.mdifferentiable (by simp)
      (S.blv P j x))
    ((S.blv P j).contMDiff.mdifferentiable (by simp) x)
  have hm := (S.f0L P j (S.ar9 P j)).do4_eq t ht ht'
    (S.blv P j x)
    (mfderiv (𝓡 n) (𝓡 n) (S.blv P j) x v)
    (mfderiv (𝓡 n) (𝓡 n) (S.blv P j) x w)
  change ((S.ar9 P (j + 1)).apv.m4.w9 t).inner
      ((S.gK7 P j ∘ S.blv P j) x)
      (mfderiv (𝓡 n) (𝓡 n) (S.gK7 P j ∘ S.blv P j) x v)
      (mfderiv (𝓡 n) (𝓡 n) (S.gK7 P j ∘ S.blv P j) x w) = _
  rw [hd]
  exact hm
theorem p47 (S : afq K)
    (P : agf K) {i j : ℕ} (hij : i ≤ j)
    {t : ℝ} (ht : t ∈ cia i) :
    (S.cCQ P j).metric t = (S.cCQ P i).metric t := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have htj := jZ6 hij ht
    exact (S.yDv P j t htj
      (jZ6 (Nat.le_succ j) htj)).trans ih
theorem yDw (S : afq K)
    (P : agf K) (i j : ℕ)
    {t : ℝ} (hti : t ∈ cia i) (htj : t ∈ cia j) :
    (S.cCQ P i).metric t = (S.cCQ P j).metric t :=
  (S.p47 P (le_max_left i j) hti).symm.trans
    (S.p47 P (le_max_right i j) htj)
theorem yDx (S : afq K)
    (P : agf K) (j : ℕ)
    {t : ℝ} (ht : t ∈ cia j) :
    mC ((S.cCQ P j).metric t) := by
  exact ((S.ar9 P j).apv.m4.flow.lhk
    (S.blv P j) t).2 ((S.ar9 P j).drp t ht)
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
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qp M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
private theorem yBL {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt y * Real.exp (-y) ≤ Real.exp (-y / 2) := by
  have hs : Real.sqrt y ≤ Real.exp (y / 2) := by
    have h := Real.add_one_le_exp (y / 2)
    nlinarith [Real.sq_sqrt hy, sq_nonneg (Real.sqrt y - 1)]
  calc
    Real.sqrt y * Real.exp (-y) ≤ Real.exp (y / 2) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
    _ = Real.exp (-y / 2) := by rw [← Real.exp_add]; congr 1; ring
theorem yBM
    (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ τ ∈ Icc α β, ∀ R : ℝ, 0 ≤ R →
      (∫⁻ x in ((G.limit.flow.metric (-τ)).ball G.limit.base R)ᶜ,
        ENNReal.ofReal (Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)))
          ∂m7 (G.limit.flow.metric (-τ))) ≤
        ENNReal.ofReal (C * Real.exp (-a * R ^ 2)) := by
  obtain ⟨a, C, ha, hC, hbound⟩ :=
    G.yBN P hlim hα hαβ
  refine ⟨a, C, ha, hC, fun τ hτ R hR => ?_⟩
  apply le_trans _ (hbound τ hτ R hR)
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (yBL (hl0 (x, τ) ⟨mem_univ x, hα.trans_le hτ.1⟩))
theorem yBO
    (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qu l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc α β,
      Integrable (fun x => Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)))
        (m7 (G.limit.flow.metric (-τ))) ∧
      (∫ x, Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ))
        ∂m7 (G.limit.flow.metric (-τ))) ≤ C := by
  obtain ⟨a, C, -, hC, hbound⟩ :=
    G.yBM P hl0 hlim hα hαβ
  refine ⟨C, hC, fun τ hτ => ?_⟩
  have bOD : 0 < τ := hα.trans_le hτ.1
  let g := G.limit.flow.metric (-τ)
  have sO : Qy (fun x => l (x, τ)) :=
    hl.comp_continuous (continuous_id.prodMk continuous_const)
      (fun x => ⟨mem_univ x, bOD⟩)
  have hc : Qy (fun x => Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ))) :=
    sO.sqrt.mul sO.neg.rexp
  have hnonneg (x : G.limit.carrier.carrier) :
      0 ≤ Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hempty : g.ball G.limit.base 0 = ∅ := by
    ext x
    simp [RiemannianMetric.ball]
  have hb := hbound τ hτ 0 le_rfl
  change (∫⁻ x in (g.ball G.limit.base 0)ᶜ,
    ENNReal.ofReal (Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)))
      ∂m7 g) ≤ _ at hb
  rw [hempty, compl_empty, setLIntegral_univ] at hb
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
    Real.exp_zero, mul_one] at hb
  have hi : Integrable (fun x => Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)))
      (m7 g) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg), ENNReal.toReal_ofReal hC] at h
  exact h
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.afq
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qp M] {K : oz n M}
private theorem yBJ {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.sqrt (1 / s) ^ n = s ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 / s), one_div,
    Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
  congr 1
  ring
theorem yBK
    (S : afq K) (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (∫ q, τ ^ (-(n : ℝ) / 2) *
      Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ))
        ∂m7 ((S.rescaling k).flow.metric (-τ))) =
      bjB K.flow 0 S.reference (S.scale k * τ) := by
  have hvol : m7 ((S.rescaling k).flow.metric (-τ)) =
      ENNReal.ofReal (Real.sqrt (1 / S.scale k)) ^ n •
        m7 (K.flow.metric (-(S.scale k * τ))) := by
    ext A hA
    rw [Measure.smul_apply, smul_eq_mul]
    simpa only [mul_neg] using (S.rescaling k).p3M (-τ) (neg_neg_of_pos hτ) A
  rw [hvol, integral_smul_measure]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]
  unfold bjB
  simp only [zero_sub, cbp, if_pos (mul_pos (S.iO k) hτ)]
  rw [integral_const_mul, integral_const_mul, ← mul_assoc,
    yBJ (S.iO k),
    ← Real.mul_rpow (S.iO k).le hτ.le]
  rfl
theorem p4y
    (S : afq K) (P : agf K)
    (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (∫⁻ q, ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) *
      Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)))
        ∂m7 ((S.rescaling k).flow.metric (-τ))) =
      ENNReal.ofReal (bjB K.flow 0 S.reference (S.scale k * τ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (S.yBG P k hτ)
    (ae_of_all _ (fun q => mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _))),
    S.yBK k hτ]
end PoincareMT.afq
end
section
noncomputable section
open Set
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.cvx
theorem mea
    {l G W : ℝ} (hl : 0 < l) (hG : 0 < G) (hW : 0 ≤ W) :
    ∃ ε₀ > 0, ε₀ ≤ 1 / 4 ∧
      ∀ {M : Type u} [Qb M] [T2Space M] [T3Space M]
        [Qp M] [Qk M] [Qq M]
        [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) (D : aO g) (_hc : mC g)
        (Φ : e8 → M) {ε r : ℝ}, 0 < ε → 0 < r → ε ≤ ε₀ →
        IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
          (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) →
        (∀ z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹, ∀ w ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹,
          Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) →
        acF ε 0
          (fun z v w => r⁻¹ ^ 2 * oP g Φ z v w) →
        ∀ {u : M → ℝ}, Qr (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        ∀ {C : Set M} {p : M} {H : ℝ}, p ∈ C →
        (∀ (γ : ℝ → M) (L : ℝ), g.og γ (Icc 0 L) →
          γ 0 ∈ C → γ L ∈ C → MapsTo γ (Icc 0 L) C) →
        (∀ x ∈ C, ∀ v : Qe (𝓡 3) x,
          -H * g.inner x v v ≤ D.k8 u x v v) →
        p ∉ Φ '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2)) →
        ∀ {z : e8}, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ → |z.2| ≤ W → Φ z ∈ C →
          H * (g.edist (Φ z) p).toReal ≤ 2 * l →
          2 * l * (g.edist (Φ z) p).toReal ≤ u (Φ z) - u p →
          g.cV (Φ z) (D.gradient u (Φ z)) ≤ G →
          l / 2 ≤ |mvfderiv (𝓡 3) u (Φ z)
            (r⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z (0, 1))| := by
  let α := l / (2 * G)
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨ε₀, hε₀, cQ, ahG⟩ :=
    yJc.{u} hα hW
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D hc Φ ε r hε hr au7 hΦ aiS lZ
    u hu C p H hp hconvex agQ aKQ z hz mJ hzC yJ o8 oR
  obtain ⟨a, ha, hvalue, _, _⟩ := yIJ Φ hΦ
    (fun z hz w hw => aiS z ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
      w ⟨hw.1, hw.2.1.le, hw.2.2.le⟩)
  obtain ⟨L, γ, hL, hzero, j6, hγ, oM, hmin, σ, hσ, aRQ⟩ :=
    ahG g D hc Φ hε hr au7 hΦ lZ ha hvalue hz mJ aKQ
  have uj : (g.edist (Φ z) p).toReal = L := by
    have hd := hmin 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩
    rw [hzero, j6, zero_sub, abs_neg, abs_of_pos hL] at hd
    rw [hd, ENNReal.toReal_ofReal hL.le]
  rw [uj] at yJ o8
  have hγC : MapsTo γ (Icc 0 L) C :=
    hconvex γ L hγ (hzero ▸ hzC) (j6 ▸ hp)
  have fO := D.p6A hu hL.le hγ oM
    (fun t ht v => agQ (γ t) (hγC ht) v)
  rw [hzero, j6] at fO
  have aRe : mvfderiv (𝓡 3) u (Φ z)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) ≤ -l := by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc
      mvfderiv (𝓡 3) u (Φ z) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) * L ≤
          u p - u (Φ z) + H * L ^ 2 / 2 := fO
      _ ≤ -l * L := by nlinarith [mul_le_mul_of_nonneg_right yJ hL.le]
  have hbound := D.p6B u (Φ z)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) _ hσ hα.le hG.le aRQ.le oR aRe
  have mef : l - G * α = l / 2 := by
    dsimp [α]
    field_simp
    ring
  rwa [mef] at hbound
end PoincareMT.cvx
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wbR
    (P : aXn.{u})
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
        (K : oz 3 M) (p : M),
        ¬ aWx K → Qo (univ : Set M) →
        Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ ≤ D →
        ∀ x : M, (K.flow.connection 0).aF x ≤
          C * (K.flow.connection 0).aF p := by
  obtain ⟨kappa, aaS, aUG⟩ := P.boU
  obtain ⟨C, hC, hbound⟩ := lDX P aaS hD
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq hcompact hdiam x
  let L : oz 3 M := {
    K with
    kappa := kappa
    aqS := aaS
    asd := aUG K aLq }
  obtain ⟨N⟩ := P.normalization M L p 0 le_rfl
  have jg : N.scale = (K.flow.connection 0).aF p := N.baS
  have htarget : aBl N.target.flow kappa := by
    have hk : N.target.kappa = kappa := N.dTi
    rw [← hk]
    exact N.target.asd
  have wbS : au4 (N.target.flow.metric 0) univ ≤ D := by
    rw [N.jKU, jg]
    exact hdiam
  have hscalar := hbound N.target p htarget N.bk0 hcompact
    wbS x
  rw [N.scalar_eq 0 le_rfl x, zero_div, zero_add] at hscalar
  have akj := (div_le_iff₀ N.iO).mp hscalar
  simpa only [L, jg] using akj
theorem wbQ
    (P : aXn.{u})
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
        (K : oz 3 M) (p : M),
        ¬ aWx K → Qo (univ : Set M) →
        Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ ≤ D →
        ∀ x : M, au4 (K.flow.metric 0) univ <
          C * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := wbR P hD
  refine ⟨D * Real.sqrt C + 1, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq hcompact hdiam x
  obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
  have hxpos : 0 < (K.flow.connection 0).aF x := N.baS ▸ N.iO
  have mK := Real.sqrt_le_sqrt (hbound K p aLq hcompact hdiam x)
  rw [Real.sqrt_mul hC.le] at mK
  have lEg : 0 ≤ au4 (K.flow.metric 0) univ :=
    ENNReal.toReal_nonneg.trans
      (gC6 (K.flow.metric 0) hcompact p p)
  have abK : Real.sqrt ((K.flow.connection 0).aF x) *
      au4 (K.flow.metric 0) univ ≤ Real.sqrt C * D := by
    calc
      _ ≤ (Real.sqrt C * Real.sqrt ((K.flow.connection 0).aF p)) *
          au4 (K.flow.metric 0) univ :=
        mul_le_mul_of_nonneg_right mK lEg
      _ = Real.sqrt C * (Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ) := by ring
      _ ≤ Real.sqrt C * D := mul_le_mul_of_nonneg_left hdiam (Real.sqrt_nonneg C)
  have aoK : (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ) =
      (Real.sqrt ((K.flow.connection 0).aF x))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hxpos.le,
      ← Real.sqrt_eq_rpow]
  rw [aoK, ← div_eq_mul_inv]
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr hxpos)).mpr
  nlinarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.cbG
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qp M] {K : oz 3 M}
noncomputable def lEh
    (P : cbG.{u}) (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (q : aZ) (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (ha : ∀ (x : aZ) (v w : Qe (𝓡 2) x),
      (K.flow.connection t).aF (C.cover (q, 0)) *
        (C.sphere.metric t).inner (a x)
          (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
            2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w) :
    nJ (K.flow.metric t) := by
  let L := C.aEA (t := t) (epsilon := epsilon) q
  let D := P.bXt (epsilon / 2)
  have hL : 0 < L := C.b6t ht hε q
  have h2L : 0 < 2 * L := mul_pos (by norm_num) hL
  have h4L : 0 < 4 * L := mul_pos (by norm_num) hL
  have kF : epsilon < 1 / 2 := by linarith
  have hD := P.fSv (half_pos hε)
  have aNG : 0 < D := P.fSs (half_pos hε)
  let E := C.cmS ht hε kF q a ha (3 * L) (by change L ≤ 3 * L; linarith)
  let B := C.cmS ht hε kF q a ha (2 * L) (by change L ≤ 2 * L; linarith)
  have hE : E.adU.carrier = C.cover '' (univ ×ˢ Ioo (2 * L) (4 * L)) := by
    dsimp only [E]
    rw [C.d99]
    congr 3 <;> dsimp [L, ais.aEA] <;> ring
  have hB : B.adU.carrier = C.cover '' (univ ×ˢ Ioo L (3 * L)) := by
    dsimp only [B]
    rw [C.d99]
    congr 3 <;> dsimp [L, ais.aEA] <;> ring
  have wD : E.adU.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) =
      C.cover '' (univ ×ˢ Ioo (2 * L) (5 * L / 2)) := by
    dsimp only [E]
    rw [C.imO _ _ _ _ _ _ _ _ le_rfl (by
      have hi := inv_pos.mpr hε
      linarith)]
    congr 3 <;> dsimp [L, ais.aEA] <;> ring
  have fq : frontier (C.au5 (2 * L)) ⊆ interior (C.au5 (4 * L)) :=
    (frontier_subset_iff_isClosed.mpr (C.do9 (2 * L)).isClosed).trans
      (C.lCK (by linarith))
  refine {
    epsilon := epsilon
    epsilon_pos := hε
    aBZ := cQ
    aan := D
    axN := aNG
    carrier := interior (C.au5 (4 * L))
    rO := isOpen_interior
    vQ := C.au5 (2 * L)
    aCB := C.do9 (2 * L)
    core := interior (C.au5 (2 * L))
    aA1 := C.eu5 h2L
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
    aa4 := frontier (C.au5 (2 * L))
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
      C.jJV h2L isOpen_interior hx (fq hx)
    ahx := fun x _ => C.cbB ht x
    aPT := C.pcZ ht hε q hD.2.1
    aKj := ?_
    aUB := P.lEj C ht hε q hD.2.2.1
    ajj := fun y => (K.flow.connection t).aF y ^ (-1 / 2 : ℝ)
    aOC := fun y _ => C.cSq ht y
    a28 := fun y _ => C.jJY ht y
    aZP := fun _ hy =>
      C.pc0 ht hε cQ q hy
    boL := fun y _ => C.jJZ ht y
    bkV := ?_
    aND := ?_
    aUC := ?_ }
  · simpa only [C.imD] using C.jJX h4L
  · rw [hE]
    exact C.pc3 hL
  · rw [hE]
    exact C.pc4 hL
  · rw [hB]
    exact C.pc5 hL
  · rw [C.fSt h2L.le]
    exact (C.imP ht hε kF q a ha (2 * L)
      (by change L ≤ 2 * L; linarith)).symm
  · rw [hE]
    exact (C.pc6 hL).symm
  · rw [wD]
    exact C.pc7 hL
  · refine ⟨1, by linarith [hD.1], fun x _ y _ => ?_⟩
    rw [one_mul, C.aMm ht y x]
  · have aaS := P.boU.choose_spec.1
    have hnc := P.boU.choose_spec.2 K
      (K.dDh C.fjR)
    exact ⟨P.boU.choose,
      (inv_lt_comm₀ aNG aaS).mpr hD.2.2.2,
      fun y _ => P.imG C hnc ht y⟩
  · refine ⟨0, aNG, fun x _ => ?_⟩
    rw [C.jJ2 ht x, zero_mul]
  · exact ⟨2, by linarith [hD.1], fun x _ => P.eR9 C ht x⟩
theorem lEk
    (P : cbG.{u}) (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    ∃ A : nJ (K.flow.metric t),
      A.epsilon = epsilon ∧ A.aan = P.bXt (epsilon / 2) ∧
      A.connection = K.flow.connection t ∧ Qo (closure A.carrier) ∧
      Qo (closure A.carrier \ A.core) ∧
      ∀ x : M, x ∉ A.core →
        ∃ N : amh K t (epsilon / 2), N.center = x := by
  classical
  let q : aZ := Classical.arbitrary _
  obtain ⟨_, a, ha⟩ := C.eR8 ht (q, 0)
  let A := P.lEh C ht hε cQ q a ha
  have hcompact : Qo (closure A.carrier) :=
    C.pc8 _
  refine ⟨A, rfl, rfl, rfl, hcompact, hcompact.diff isOpen_interior, ?_⟩
  intro x hx
  apply C.jKV ht (half_pos hε) (by linarith)
    (C.cover (q, 0)) x
  change x ∉ interior (C.au5 (C.aEA (t := t) (epsilon := epsilon / 2) q))
  rw [C.pc9]
  exact hx
end PoincareMT.cbG
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
  {K : oz 3 M}
theorem cbG.wb3
    (P : cbG.{u}) (model : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 200) :
    ∃ iG : do6 K t epsilon (P.bXt epsilon),
      ∀ x : M, x ∈ iG.cap.cap.core ∨
        ∃ N : amh K t epsilon, N.center = x := by
  classical
  let q : aZ := Classical.arbitrary _
  obtain ⟨_, a, ha⟩ := model.eR8 ht (q, 0)
  let cap := P.c1W model ht hε cQ q a ha
  let iG := model.fSr ht hε cQ q a ha cap
    (P.lCz model ht hε cQ q a ha)
    (P.lCA model ht hε cQ q a ha)
  have awx : ∀ x ∈ iG.iG.carrier,
      ∃ N : amh K t epsilon, N.center = x := by
    intro x hx
    exact model.o96 ht hε (by linarith)
      (model.cover (q, 0)) x hx
  refine ⟨aFB.jJT K ht iG
    rfl rfl le_rfl awx rfl, ?_⟩
  intro x
  by_cases hx : x ∈ cap.core
  · exact Or.inl hx
  · exact Or.inr (model.jKV ht hε
      (by linarith) (model.cover (q, 0)) x hx)
theorem waL (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
            (K : oz 3 M) (_model : ais K),
            cbz K epsilon C := by
  refine ⟨1 / 200, by norm_num, le_rfl, ?_⟩
  intro epsilon hε cQ
  refine ⟨P.fSR.bXt epsilon,
    P.fSR.fSs hε, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K model
  obtain ⟨iG, aR7⟩ :=
    P.fSR.wb3 model le_rfl hε cQ
  exact .gCv model iG aR7
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qp M] {K : oz 3 M}
noncomputable def lEh
    (C : ais K) (P : aJL.{u})
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (q : aZ) (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (ha : ∀ (x : aZ) (v w : Qe (𝓡 2) x),
      (K.flow.connection t).aF (C.cover (q, 0)) *
        (C.sphere.metric t).inner (a x)
          (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
            2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w) :
    nJ (K.flow.metric t) := by
  let L := C.aEA (t := t) (epsilon := epsilon) q
  let D := bXt P (epsilon / 2)
  have hL : 0 < L := C.b6t ht hε q
  have h2L : 0 < 2 * L := mul_pos (by norm_num) hL
  have h4L : 0 < 4 * L := mul_pos (by norm_num) hL
  have kF : epsilon < 1 / 2 := by linarith
  have hD := fSv P (half_pos hε)
  have aNG : 0 < D := fSs P (half_pos hε)
  let E := C.cmS ht hε kF q a ha (3 * L) (by change L ≤ 3 * L; linarith)
  let B := C.cmS ht hε kF q a ha (2 * L) (by change L ≤ 2 * L; linarith)
  have hE : E.adU.carrier = C.cover '' (univ ×ˢ Ioo (2 * L) (4 * L)) := by
    dsimp only [E]
    rw [C.d99]
    congr 3 <;> dsimp [L, aEA] <;> ring
  have hB : B.adU.carrier = C.cover '' (univ ×ˢ Ioo L (3 * L)) := by
    dsimp only [B]
    rw [C.d99]
    congr 3 <;> dsimp [L, aEA] <;> ring
  have wD : E.adU.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) =
      C.cover '' (univ ×ˢ Ioo (2 * L) (5 * L / 2)) := by
    dsimp only [E]
    rw [C.imO _ _ _ _ _ _ _ _ le_rfl (by
      have hi := inv_pos.mpr hε
      linarith)]
    congr 3 <;> dsimp [L, aEA] <;> ring
  have fq : frontier (C.au5 (2 * L)) ⊆ interior (C.au5 (4 * L)) :=
    (frontier_subset_iff_isClosed.mpr (C.do9 (2 * L)).isClosed).trans
      (C.lCK (by linarith))
  refine {
    epsilon := epsilon
    epsilon_pos := hε
    aBZ := cQ
    aan := D
    axN := aNG
    carrier := interior (C.au5 (4 * L))
    rO := isOpen_interior
    vQ := C.au5 (2 * L)
    aCB := C.do9 (2 * L)
    core := interior (C.au5 (2 * L))
    aA1 := C.eu5 h2L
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
    aa4 := frontier (C.au5 (2 * L))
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
      C.jJV h2L isOpen_interior hx (fq hx)
    ahx := fun x _ => C.cbB ht x
    aPT := C.pcZ ht hε q hD.2.1
    aKj := ?_
    aUB := C.lEj P ht hε q hD.2.2.1
    ajj := fun y => (K.flow.connection t).aF y ^ (-1 / 2 : ℝ)
    aOC := fun y _ => C.cSq ht y
    a28 := fun y _ => C.jJY ht y
    aZP := fun _ hy =>
      C.pc0 ht hε cQ q hy
    boL := fun y _ => C.jJZ ht y
    bkV := ?_
    aND := ?_
    aUC := ?_ }
  · simpa only [C.imD] using C.jJX h4L
  · rw [hE]
    exact C.pc3 hL
  · rw [hE]
    exact C.pc4 hL
  · rw [hB]
    exact C.pc5 hL
  · rw [C.fSt h2L.le]
    exact (C.imP ht hε kF q a ha (2 * L)
      (by change L ≤ 2 * L; linarith)).symm
  · rw [hE]
    exact (C.pc6 hL).symm
  · rw [wD]
    exact C.pc7 hL
  · refine ⟨1, by linarith [hD.1], fun x _ y _ => ?_⟩
    rw [one_mul, C.aMm ht y x]
  · have aaS := P.boU.choose_spec.1
    have hnc := P.boU.choose_spec.2 K
      (K.dDh C.fjR)
    exact ⟨P.boU.choose,
      (inv_lt_comm₀ aNG aaS).mpr hD.2.2.2,
      fun y _ => C.imG P hnc ht y⟩
  · refine ⟨0, aNG, fun x _ => ?_⟩
    rw [C.jJ2 ht x, zero_mul]
  · exact ⟨2, by linarith [hD.1], fun x _ => C.eR9 P ht x⟩
theorem lEk
    (C : ais K) (P : aJL.{u})
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    ∃ A : nJ (K.flow.metric t),
      A.epsilon = epsilon ∧ A.aan = bXt P (epsilon / 2) ∧
      A.connection = K.flow.connection t ∧ Qo (closure A.carrier) ∧
      Qo (closure A.carrier \ A.core) ∧
      ∀ x : M, x ∉ A.core →
        ∃ N : amh K t (epsilon / 2), N.center = x := by
  classical
  let q : aZ := Classical.arbitrary _
  obtain ⟨_, a, ha⟩ := C.eR8 ht (q, 0)
  let A := C.lEh P ht hε cQ q a ha
  have hcompact : Qo (closure A.carrier) :=
    C.pc8 _
  refine ⟨A, rfl, rfl, rfl, hcompact, hcompact.diff isOpen_interior, ?_⟩
  intro x hx
  apply C.jKV ht (half_pos hε) (by linarith)
    (C.cover (q, 0)) x
  change x ∉ interior (C.au5 (C.aEA (t := t) (epsilon := epsilon / 2) q))
  rw [C.pc9]
  exact hx
end PoincareMT.ais
namespace PoincareMT.a0P
theorem wgd
    (P : aJL.{u})
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    ∃ delta C : ℝ, 0 < delta ∧ delta < epsilon ∧ 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qk M] [Qq M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qp M]
        (K : oz 3 M) (_model : ais K)
        (t : ℝ), t ≤ 0 →
          ∃ cap : nJ (K.flow.metric t),
            cap.epsilon = epsilon ∧ cap.aan = C ∧
            cap.connection = K.flow.connection t ∧ Qo (closure cap.carrier) ∧
            Qo (closure cap.carrier \ cap.core) ∧
            ∀ x : M, x ∉ cap.core →
              ∃ N : amh K t delta, N.center = x := by
  refine ⟨epsilon / 2, bXt P (epsilon / 2), half_pos hepsilon,
    by linarith, fSs P (half_pos hepsilon), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K model t ht
  exact model.lEk P ht hepsilon cQ
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
section Normalization
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
  {K : oz 3 M} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem aFS.pb2
    (N : aFS K p 0) (D : ℝ) :
    m7 (N.target.flow.metric 0)
        ((N.target.flow.metric 0).ball p D) =
      ENNReal.ofReal (N.scale ^ (3 / 2 : ℝ)) *
        m7 (K.flow.metric 0)
          ((K.flow.metric 0).ball p (D * N.scale ^ (-1 / 2 : ℝ))) := by
  have d7 : ame (K.flow.metric 0) (N.target.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) N.scale := by
    intro x v w
    simpa [Diffeomorph.coe_refl, mfderiv_id] using N.ahN 0 x v w
  have aao : Real.sqrt N.scale * (D * N.scale ^ (-1 / 2 : ℝ)) = D := by
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg N.iO.le, mul_left_comm,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos N.iO (1 / 2 : ℝ)).ne', mul_one]
  have hball : (K.flow.metric 0).ball p (D * N.scale ^ (-1 / 2 : ℝ)) =
      (N.target.flow.metric 0).ball p D := by
    simpa only [Diffeomorph.coe_refl, Set.image_id, id_eq, Set.image_id', aao] using
      Homothety.homothety_ball_image (K.flow.metric 0) (N.target.flow.metric 0)
        (Diffeomorph.refl (𝓡 3) M ∞) N.scale N.iO d7 p
        (D * N.scale ^ (-1 / 2 : ℝ))
  have z9 := Homothety.homothety_volume_image
    (K.flow.metric 0) (N.target.flow.metric 0)
    (Diffeomorph.refl (𝓡 3) M ∞) N.scale N.iO d7
    ((K.flow.metric 0).ball p (D * N.scale ^ (-1 / 2 : ℝ)))
  simpa only [Diffeomorph.coe_refl, Set.image_id, hball, Nat.cast_ofNat,
    Real.rpow_eq_pow] using z9
theorem aFS.v9O
    (N : aFS K p 0) {D v V : ℝ}
    (z9 :
      ENNReal.ofReal v < m7 (N.target.flow.metric 0)
        ((N.target.flow.metric 0).ball p D) ∧
      m7 (N.target.flow.metric 0)
        ((N.target.flow.metric 0).ball p D) < ENNReal.ofReal V) :
    ENNReal.ofReal (v * N.scale ^ (-3 / 2 : ℝ)) <
        m7 (K.flow.metric 0)
          ((K.flow.metric 0).ball p (D * N.scale ^ (-1 / 2 : ℝ))) ∧
      m7 (K.flow.metric 0)
          ((K.flow.metric 0).ball p (D * N.scale ^ (-1 / 2 : ℝ))) <
        ENNReal.ofReal (V * N.scale ^ (-3 / 2 : ℝ)) := by
  have xg : ENNReal.ofReal (N.scale ^ (3 / 2 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos N.iO _)).ne'
  have hcancel (a : ℝ) :
      ENNReal.ofReal (N.scale ^ (3 / 2 : ℝ)) *
        ENNReal.ofReal (a * N.scale ^ (-3 / 2 : ℝ)) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg N.iO.le _)]
    congr 1
    rw [mul_left_comm, ← Real.rpow_add N.iO]
    norm_num
  constructor
  · apply (ENNReal.mul_lt_mul_iff_right xg ENNReal.ofReal_ne_top).mp
    rw [hcancel, ← N.pb2 D]
    exact z9.1
  · apply (ENNReal.mul_lt_mul_iff_right xg ENNReal.ofReal_ne_top).mp
    rw [hcancel, ← N.pb2 D]
    exact z9.2
end Normalization
theorem pa5
    (P : a6Q.{u})
    {D : ℝ} (hD : 1 < D) :
    ∃ v V : ℝ, 0 < v ∧ 0 < V ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
        (K : oz 3 M) (p : M),
        ¬ aWx K →
        ENNReal.ofReal (v * (K.flow.connection 0).aF p ^ (-3 / 2 : ℝ)) <
          m7 (K.flow.metric 0)
            ((K.flow.metric 0).ball p
              (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ))) ∧
        m7 (K.flow.metric 0)
            ((K.flow.metric 0).ball p
              (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ))) <
          ENNReal.ofReal (V * (K.flow.connection 0).aF p ^ (-3 / 2 : ℝ)) := by
  obtain ⟨kappa, aaS, aUG⟩ := P.boU
  obtain ⟨v, V, hv, hV, hbound⟩ :=
    v9L P aaS hD
  refine ⟨v, V, hv, hV, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq
  let L : oz 3 M := {
    K with
    kappa := kappa
    aqS := aaS
    asd := aUG K aLq
  }
  obtain ⟨N⟩ := P.normalization M L p 0 le_rfl
  have htarget : aBl N.target.flow kappa := by
    have hk : N.target.kappa = kappa := N.dTi
    rw [← hk]
    exact N.target.asd
  have aiA := hbound N.target p htarget N.bk0
  have abK := N.v9O aiA
  simpa only [N.baS, L] using abK
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem v9r
    (P : a6Q.{u}) {A : ℝ} (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
        (K : oz 3 M) (p q : M),
        ¬ aWx K →
        (K.flow.connection 0).aF p = 1 →
        L < ((K.flow.metric 0).edist q p).toReal →
        A < Real.sqrt ((K.flow.connection 0).aF q) *
          ((K.flow.metric 0).edist q p).toReal := by
  have agt : 0 < A + 1 := by linarith
  obtain ⟨C, hC, hbound⟩ := im4 P agt
  have hCpos : 0 < C := zero_lt_one.trans hC
  refine ⟨(A + 1) * Real.sqrt C, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p q aLq aiA hd
  obtain ⟨N⟩ := P.normalization M K q 0 le_rfl
  have hR : 0 < (K.flow.connection 0).aF q := N.baS ▸ N.iO
  have yT : 0 < Real.sqrt ((K.flow.connection 0).aF q) :=
    Real.sqrt_pos.mpr hR
  by_contra hn
  push_neg at hn
  have hp : p ∈ (K.flow.metric 0).ball q
      ((A + 1) * (K.flow.connection 0).aF q ^ (-1 / 2 : ℝ)) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top q p)).mpr
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    apply (lt_div_iff₀ yT).mpr
    nlinarith
  have hscalar := hbound K q aLq p hp
  rw [aiA] at hscalar
  have hroot := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) hscalar
  rw [Real.sqrt_one, Real.sqrt_mul hCpos.le] at hroot
  have eMB : A < A := by
    calc
      A < A + 1 := by linarith
      _ < (A + 1) * (Real.sqrt C *
          Real.sqrt ((K.flow.connection 0).aF q)) := by nlinarith
      _ = ((A + 1) * Real.sqrt C) *
          Real.sqrt ((K.flow.connection 0).aF q) := by ring
      _ < ((K.flow.metric 0).edist q p).toReal *
          Real.sqrt ((K.flow.connection 0).aF q) :=
        mul_lt_mul_of_pos_right hd yT
      _ ≤ A := by nlinarith
  exact (lt_irrefl A) eMB
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
theorem jKh
    (P : a6Q.{u}) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qk M] [Qq M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qp M]
        (K : oz 3 M) (p : M),
        ¬ Qo (Set.univ : Set M) →
        ∀ x ∈ (K.flow.metric 0).ball p
          (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ)),
          C⁻¹ * (K.flow.connection 0).aF p <
              (K.flow.connection 0).aF x ∧
            (K.flow.connection 0).aF x <
              C * (K.flow.connection 0).aF p := by
  obtain ⟨C, hC, j4⟩ := im4 P hD
  have hCpos : 0 < C := zero_lt_one.trans hC
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p amp x hx
  have aLq := K.dDh amp
  have hpos (q : M) : 0 < (K.flow.connection 0).aF q := by
    obtain ⟨N⟩ := P.normalization M K q 0 le_rfl
    exact N.baS ▸ N.iO
  refine ⟨?_, j4 K p aLq x hx⟩
  have ano : (K.flow.connection 0).aF p <
      C * (K.flow.connection 0).aF x := by
    by_cases hxp : (K.flow.connection 0).aF p ≤
        (K.flow.connection 0).aF x
    · nlinarith [hpos x]
    · have v7Z := (lt_of_not_ge hxp).le
      have jg := Real.rpow_le_rpow_of_nonpos (hpos x) v7Z
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      have hp : p ∈ (K.flow.metric 0).ball x
          (D * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) := by
        have hdist : (K.flow.metric 0).edist x p = (K.flow.metric 0).edist p x := by
          let := RiemannianMetric.toMetricSpace (K.flow.metric 0)
          exact edist_comm x p
        change (K.flow.metric 0).edist x p < _
        rw [hdist]
        exact hx.trans_le (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left jg hD.le))
      exact j4 K x aLq p hp
  have cZc := (div_lt_iff₀ hCpos).mpr (by simpa only [mul_comm] using ano)
  simpa only [div_eq_mul_inv, mul_comm] using cZc
end PoincareMT.aFB.Positive
end
section
noncomputable section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology Manifold ContDiff
namespace PoincareMT.axo
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
local instance aftM (k : ℕ) : Qb (S.carrier k).carrier :=
  (S.carrier k).topologicalSpace
local instance aftN (k : ℕ) :
    Qc (Qa ℝ (Fin n)) (S.carrier k).carrier :=
  (S.carrier k).chartedSpace
local instance aftO (k : ℕ) : Qf (𝓡 n) ∞ (S.carrier k).carrier :=
  (S.carrier k).isManifold
local instance aftP :
    Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
variable {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo ((S.flow k).flow.metric)
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j))
theorem p7R
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (i : ℕ)
    {W : Set ℝ} (hW : IsOpen W)
    (hsmooth : a2s
      (W ×ˢ ball (0 : Qa ℝ (Fin n)) (ρ (Nat.unpair i).1))
      (fun k (z : ℝ × Qa ℝ (Fin n)) =>
        ((S.flow k).flow.metric z.1).c7
          ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
            ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
              Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2))
    (z8 : ∀ K : Set (ℝ × Qa ℝ (Fin n)), Qo K →
      K ⊆ W ×ˢ ball 0 (ρ (Nat.unpair i).1) → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.flow k).flow.metric z.1).c7
            ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
              ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
                Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2) z‖ ≤ B) :
    ∀ K : Set (ℝ × Qa ℝ (Fin n)), Qo K →
      K ⊆ W ×ˢ ball 0 1 → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.flow k).flow.metric z.1).c7
            (adN.aeT (fun _ : ℕ => ball 0 1)
              (fun _ => isOpen_ball) (i := i) (blw cover k i)) z.2) z‖ ≤ B := by
  let j := (Nat.unpair i).1
  let L : (ℝ × Qa ℝ (Fin n)) →L[ℝ] (ℝ × Qa ℝ (Fin n)) :=
    (ContinuousLinearMap.fst ℝ ℝ (Qa ℝ (Fin n))).prod
      ((ρ j / 2) • ContinuousLinearMap.snd ℝ ℝ (Qa ℝ (Fin n)))
  let b5Y := fun k j (hjk : j ≤ k) (z : ℝ × Qa ℝ (Fin n)) =>
    ((S.flow k).flow.metric z.1).c7
      ((cover k j hjk).chart
        ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
  let raw := fun k => b5Y k (min j k) (min_le_right _ _)
  have agz (k : ℕ) (hk : j ≤ k) : raw k = b5Y k j hk := by
    funext z
    simp only [raw, min_eq_left hk]
  have hmap : MapsTo L (W ×ˢ ball 0 1) (W ×ˢ ball 0 (ρ j)) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    exact (ball_subset_ball (half_le_self (hρ j).le))
      (b1f (hρ j) ⟨z.2, hz.2⟩)
  have heq (k : ℕ) (hk : j ≤ k) : EqOn
      (fun z : ℝ × Qa ℝ (Fin n) =>
        ((S.flow k).flow.metric z.1).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (blw cover k i)) z.2)
      (fun z => (ρ j / 2) ^ 2 • raw k (L z)) (W ×ˢ ball 0 1) := by
    intro z hz
    rw [j4l cover k i hk, agz k hk]
    ext v w
    exact fgA (cover k j hk) (hρ j) (hρR j) _ z.1 hz.2 v w
  intro K hK hKU m
  have hLK : Qo (L '' K) := hK.image L.continuous
  have qj8 : L '' K ⊆ W ×ˢ ball 0 (ρ j) :=
    image_subset_iff.mpr fun z hz => hmap (hKU hz)
  obtain ⟨B, hB⟩ := z8 (L '' K) hLK qj8 m
  refine ⟨‖(ρ j / 2) ^ 2‖ * (B * ∏ _ : Fin m, ‖L‖), ?_⟩
  filter_upwards [hB, eventually_ge_atTop j, hsmooth (L '' K) hLK qj8]
    with k hkB hk ⟨V, hV, zlZ, hfd⟩ z hz
  have qj9 : Qx ℝ ∞ (raw k) (L z) :=
    hfd.contDiffAt (hV.mem_nhds (zlZ (mem_image_of_mem L hz)))
  rw [baA (hW.prod isOpen_ball) (heq k hk) m (hKU hz)]
  have hcomp : Qx ℝ ∞ (raw k ∘ L) z :=
    qj9.comp z L.contDiff.contDiffAt
  change ‖iteratedFDeriv ℝ m (fun z => (ρ j / 2) ^ 2 • (raw k ∘ L) z) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (i := m) (a := (ρ j / 2) ^ 2)
      (hcomp.of_le (by exact_mod_cast le_top))]
  let : IsBoundedSMul ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
  apply (ContinuousMultilinearMap.opNorm_smul_le _ _).trans
  rw [dyJ L qj9 m]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((iteratedFDeriv ℝ m (raw k) (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin m => L)).trans
      (mul_le_mul_of_nonneg_right (hkB (L z) (mem_image_of_mem L hz))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
theorem p7Q
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (i : ℕ) (t : ℝ)
    (z8 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ x ∈ ball (0 : Qa ℝ (Fin n)) (ρ (Nat.unpair i).1), ∀ v,
        c * ‖v‖ ^ 2 ≤ ((S.flow k).flow.metric t).c7
          ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
            ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
              Nat.mod_lt _ (Nat.succ_pos _)⟩) x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ x ∈ ball (0 : Qa ℝ (Fin n)) 1, ∀ v,
        c * ‖v‖ ^ 2 ≤ ((S.flow k).flow.metric t).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (blw cover k i)) x v v := by
  let j := (Nat.unpair i).1
  let b5Y := fun k l (hlk : l ≤ k) (x : Qa ℝ (Fin n)) =>
    ((S.flow k).flow.metric t).c7
      ((cover k l hlk).chart
        ⟨(Nat.unpair i).2 % (N l + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) x
  obtain ⟨c, hc, hbound⟩ := z8
  refine ⟨c * (ρ j / 2) ^ 2, mul_pos hc (sq_pos_of_pos (half_pos (hρ j))), ?_⟩
  filter_upwards [hbound, eventually_ge_atTop j] with k hk ePd x hx v
  have ezh : (ρ j / 2) • x ∈ ball (0 : Qa ℝ (Fin n)) (ρ j) :=
    (ball_subset_ball (half_le_self (hρ j).le)) (b1f (hρ j) ⟨x, hx⟩)
  have jG := hk ((ρ j / 2) • x) ezh v
  rw [j4l cover k i ePd]
  change c * ‖v‖ ^ 2 ≤ b5Y k (min j k) (min_le_right _ _) ((ρ j / 2) • x) v v
    at jG
  simp only [min_eq_left ePd] at jG
  have hmul := mul_le_mul_of_nonneg_left jG (sq_nonneg (ρ j / 2))
  have hcoeff := fgA (cover k j ePd) (hρ j) (hρR j)
    ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ t hx v v
  convert hmul.trans_eq hcoeff.symm using 1 <;> first | rfl | ring
end PoincareMT.axo
end
end
section
noncomputable section
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.axo
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
local instance (k : ℕ) : Qb (S.carrier k).carrier :=
  (S.carrier k).topologicalSpace
local instance (k : ℕ) : Qc (Qa ℝ (Fin n)) (S.carrier k).carrier :=
  (S.carrier k).chartedSpace
local instance (k : ℕ) : Qf (𝓡 n) ∞ (S.carrier k).carrier :=
  (S.carrier k).isManifold
local instance (k : ℕ) : MetricSpace (S.carrier k).carrier :=
  (S.carrier k).aTE ((S.flow k).w9 0)
theorem zm9
    (hT : T' < 0 ∧ 0 < T) {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo ((S.flow k).flow.metric)
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (ha : ∀ j, 0 < a j)
    (qO : ∀ i (K : Set (ℝ × Qa ℝ (Fin n))), Qo K →
      K ⊆ Ioo T' T ×ˢ ball 0 (ρ (Nat.unpair i).1) → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.flow k).flow.metric z.1).c7
            ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
              ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
                Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2) z‖ ≤ B) :
    ∃ G : adL S,
      G.f9.aio (G.m4.w9 0) := by
  classical
  let U := fun _ : ℕ => ball (0 : Qa ℝ (Fin n)) 1
  have hU : ∀ i, IsOpen (U i) := fun _ => isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, by simp [U]⟩⟩
  let e := blw cover
  choose L c hc hL jG using mfD cover hρ ha
  have mo := zna cover hρ hρR ha
  apply adN.zm4
    S hT U hU e L (fun k i => hL i k) c hc (fun k i => jG i k)
    (mfE cover hρ hρR)
    (mfF cover hρ hρR)
    (mfG cover L (fun k i => hL i k))
    (i₀ := 0) ⟨0, by simp [U]⟩ (gLw cover)
  · simpa only [e, gLw] using mfH cover hρ
  · intro i K _ hKU
    obtain ⟨d, hd, hbound⟩ := mo i
    exact ⟨d, hd, hbound.mono fun k hk x hx v => hk 0 hT x (hKU hx) v⟩
  · exact fun i => znb
      cover hρ hρR i (qO i)
  · intro t ht i x hx
    obtain ⟨d, hd, hbound⟩ := mo i
    exact ⟨d, hd, hbound.mono fun k hk v => hk t ht x hx v⟩
end PoincareMT.axo
namespace PoincareMT.axa
theorem zmo
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (qO : ∀ (A R ρ a b : ℝ) (N : ℕ), 0 < A → 0 < ρ → 2 * ρ < R →
      0 < a → 0 < b → ∀ I : Set ℝ, IsCompact I → I ⊆ Ioo T' T → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop,
        let C := H.sequence.carrier k
        let F := H.sequence.flow k
        letI : TopologicalSpace C.carrier := C.topologicalSpace
        letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
        letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
        ∀ cover : axo F.w9 F.base T' T A R ρ a b N,
          ∀ l t, t ∈ I → ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
            ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
              (F.w9 z.1).c7 (cover.chart l) z.2) (t, x)‖ ≤ B) :
    Nonempty (b17 H) := by
  classical
  by_cases hn : n = 0
  · subst n
    exact zmY H
  have hn' : 1 ≤ n := by omega
  obtain ⟨σ, hσ, R, ρ, a, b, N, bsQ, hcovers⟩ :=
    H.fTA hn'
  let S := H.sequence.subsequence σ
  let : ∀ k, TopologicalSpace (S.carrier k).carrier := fun k => (S.carrier k).topologicalSpace
  let : ∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (S.carrier k).carrier :=
    fun k => (S.carrier k).chartedSpace
  let : ∀ k, IsManifold (𝓡 n) ∞ (S.carrier k).carrier := fun k => (S.carrier k).isManifold
  let cover : ∀ k j, j ≤ k → axo ((S.flow k).flow.metric)
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
    fun k j hjk => (hcovers k j hjk).choose
  have hρ : ∀ j, 0 < ρ j := fun j => (bsQ j).1
  have hρR : ∀ j, ρ j / 2 ≤ R j := by
    intro j
    have := (bsQ j).2.1
    have := hρ j
    linarith
  have ha : ∀ j, 0 < a j := fun j => (bsQ j).2.2.1
  obtain ⟨G, hcomplete⟩ := axo.zm9
    H.aTF cover hρ hρR ha (by
      intro i K hK hKU m
      let j := (Nat.unpair i).1
      have hI : IsCompact (Prod.fst '' K) := hK.image continuous_fst
      have hIT : Prod.fst '' K ⊆ Ioo T' T := by
        rintro t ⟨z, hz, rfl⟩
        exact (hKU hz).1
      obtain ⟨B, hB⟩ := qO ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j)
        (by positivity) (hρ j) (bsQ j).2.1 (ha j) (bsQ j).2.2.2
        (Prod.fst '' K) hI hIT m
      refine ⟨B, ?_⟩
      filter_upwards [hσ.tendsto_atTop.eventually hB, eventually_ge_atTop j] with k hk hjk z hz
      have hbound := hk (cover k j hjk)
        ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ z.1
        (mem_image_of_mem Prod.fst hz) z.2
        (ball_subset_closedBall (hKU hz).2)
      let field := fun q (hq : q ≤ k) (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
        ((S.flow k).flow.metric z.1).c7
          ((cover k q hq).chart
            ⟨(Nat.unpair i).2 % (N q + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
      change ‖iteratedFDeriv ℝ m
        (field (min (Nat.unpair i).1 k) (min_le_right _ _)) z‖ ≤ B
      have hmin : min (Nat.unpair i).1 k = j := min_eq_left hjk
      have heq : field (min (Nat.unpair i).1 k) (min_le_right _ _) = field j hjk := by
        congr 1
        exact min_le_right _ _
      rw [heq]
      exact hbound)
  exact zlL (G.c2f hσ) hcomplete
end PoincareMT.axa
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def cuE
    (e : Qi (Qa ℝ (Fin n)) M)
    (φ : M × ℝ → ℝ) : l9 n → ℝ :=
  (e.source ×ˢ univ).indicator (fun z => φ (e z.1, z.2))
theorem iov
    (e : Qi (Qa ℝ (Fin n)) M)
    (φ : M × ℝ → ℝ) {z : l9 n} (hz : z.1 ∈ e.source) :
    cuE e φ z = φ (e z.1, z.2) :=
  indicator_of_mem (show z ∈ e.source ×ˢ univ from ⟨hz, mem_univ _⟩) _
theorem wlN
    (e : Qi (Qa ℝ (Fin n)) M)
    {φ : M × ℝ → ℝ} (hφ : ∀ z, 0 ≤ φ z) (z : l9 n) :
    0 ≤ cuE e φ z :=
  indicator_nonneg (fun y _ => hφ (e y.1, y.2)) z
private theorem pg1
    (e : Qi (Qa ℝ (Fin n)) M)
    {φ : M × ℝ → ℝ} (hc : Qn φ)
    (hs : tsupport φ ⊆ e.target ×ˢ univ) :
    Qo ((fun z : M × ℝ => (e.symm z.1, z.2)) '' tsupport φ) := by
  apply hc.isCompact.image_of_continuousOn
  have wL : Qu (fun z : M × ℝ => (e.symm z.1, z.2))
      (e.target ×ˢ univ) :=
    (e.symm.continuousOn.comp continuous_fst.continuousOn
      (fun z hz => hz.1)).prodMk continuous_snd.continuousOn
  exact wL.mono hs
theorem pg2
    (e : Qi (Qa ℝ (Fin n)) M)
    {φ : M × ℝ → ℝ} (hc : Qn φ)
    (hs : tsupport φ ⊆ e.target ×ˢ univ) :
    tsupport (cuE e φ) ⊆
      (fun z : M × ℝ => (e.symm z.1, z.2)) '' tsupport φ := by
  apply closure_minimal _ (pg1 e hc hs).isClosed
  intro z hz
  have hsource : z.1 ∈ e.source := by
    by_contra h
    exact hz (indicator_of_notMem (fun hz' => h hz'.1) _)
  refine ⟨(e z.1, z.2), subset_tsupport φ ?_, ?_⟩
  · simpa only [Function.mem_support, iov e φ hsource] using hz
  · simp only [e.left_inv hsource, Prod.eta]
theorem pg3
    (e : Qi (Qa ℝ (Fin n)) M)
    {φ : M × ℝ → ℝ} {T : Set ℝ} (hc : Qn φ)
    (hs : tsupport φ ⊆ e.target ×ˢ T) :
    tsupport (cuE e φ) ⊆ e.source ×ˢ T := by
  have hs' := hs.trans (prod_mono Subset.rfl (subset_univ T))
  intro z hz
  obtain ⟨y, hy, rfl⟩ := pg2 e hc hs' hz
  exact ⟨e.map_target (hs hy).1, (hs hy).2⟩
theorem wlO
    (e : Qi (Qa ℝ (Fin n)) M)
    {φ : M × ℝ → ℝ} (hc : Qn φ)
    (hs : tsupport φ ⊆ e.target ×ˢ univ) :
    Qn (cuE e φ) :=
  (pg1 e hc hs).of_isClosed_subset
    (isClosed_tsupport _) (pg2 e hc hs)
theorem pg4
    (e : Qi (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    {φ : M × ℝ → ℝ}
    (hφ : Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qn φ) (hs : tsupport φ ⊆ e.target ×ˢ univ) :
    Qv ℝ ∞ (cuE e φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z.1 ∈ e.source
  · have hmap : Qw ((𝓡 n).prod 𝓘(ℝ, ℝ))
        ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : l9 n => (e y.1, y.2)) z :=
      ((he.contMDiffAt (e.open_source.mem_nhds hz)).comp z
        contMDiffAt_fst).prodMk contMDiffAt_snd
    have h := (hφ (e z.1, z.2)).comp z hmap
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    apply h.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto z) (e.open_source.mem_nhds hz)] with y hy
    exact iov e φ hy
  · apply contDiffAt_const.congr_of_eventuallyEq
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hz'
    exact hz (pg3 e hc hs hz').1
theorem wlP
    (F : bY n M (Iio (0 : ℝ)))
    (e : Qi (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    {φ : M × ℝ → ℝ}
    (hφ : Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qn φ) (hs : tsupport φ ⊆ e.target ×ˢ univ)
    {z : l9 n} (hz : z.1 ∈ e.source) :
    -Canonical.ait (cuE e φ) z -
      (F.connection (-z.2)).laplacian
        (fun y => cuE e φ (e.symm y, z.2)) (e z.1) =
      -bmW F φ (e z.1, z.2) := by
  let ψ := cuE e φ
  have hψ : Qv ℝ ∞ ψ := pg4 e he hφ hc hs
  have ht : Canonical.ait ψ z = deriv (fun τ => φ (e z.1, τ)) z.2 := by
    have hd := ((hψ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv.symm
    have heq : (fun τ => ψ (z.1, τ)) = (fun τ => φ (e z.1, τ)) :=
      funext fun τ => iov e φ hz
    exact hd.trans (congrArg (fun f : ℝ → ℝ => deriv f z.2) heq)
  have oD : (fun y => ψ (e.symm y, z.2)) =ᶠ[𝓝 (e z.1)]
      (fun y => φ (y, z.2)) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with y hy
    change cuE e φ (e.symm y, z.2) = φ (y, z.2)
    rw [iov e φ (e.map_target hy), e.right_inv hy]
  change -Canonical.ait ψ z - _ = _
  rw [ht, (F.connection (-z.2)).aUf oD]
  simp only [bmW, neg_add_rev]
  ring
section Measure
variable [Qk M] [Qq M] [T3Space M]
theorem pg5
    (F : bY n M (Iio (0 : ℝ)))
    (e : Qi (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u φ : M × ℝ → ℝ} (hu : Qu u (univ ×ˢ Ioi (0 : ℝ)))
    (hφ : Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qn φ) (hs : tsupport φ ⊆ e.target ×ˢ Ioi (0 : ℝ))
    (hB : IntegrableOn (fun z : l9 n =>
      (F.metric (-z.2)).zR e z.1 * u (e z.1, z.2) *
        (-Canonical.ait (cuE e φ) z -
          (F.connection (-z.2)).laplacian
            (fun y => cuE e φ (e.symm y, z.2)) (e z.1)))
      (e.source ×ˢ Ioi (0 : ℝ))) :
    cSB F u φ = -(∫ z in e.source ×ˢ Ioi (0 : ℝ),
      (F.metric (-z.2)).zR e z.1 * u (e z.1, z.2) *
        (-Canonical.ait (cuE e φ) z -
          (F.connection (-z.2)).laplacian
            (fun y => cuE e φ (e.symm y, z.2)) (e z.1))) := by
  let B := fun z : l9 n =>
    (F.metric (-z.2)).zR e z.1 * u (e z.1, z.2) *
      (-Canonical.ait (cuE e φ) z -
        (F.connection (-z.2)).laplacian
          (fun y => cuE e φ (e.symm y, z.2)) (e z.1))
  have hs' := hs.trans (prod_mono Subset.rfl (subset_univ (Ioi (0 : ℝ))))
  have hOp : Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (bmW F φ) := by
    apply wlK F hφ
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change -z.2 ∈ interior (Iio (0 : ℝ))
    rw [interior_Iio]
    change -z.2 < 0
    have ht : 0 < z.2 := (hs hz).2
    linarith
  have sO (τ : ℝ) (hτ : 0 < τ) :
      (∫ x, u (x, τ) * bmW F φ (x, τ) ∂(F.metric (-τ)).e6) =
        -(∫ x in e.source, B (x, τ)) := by
    have huτ : Qy (fun x => u (x, τ)) := by
      rw [← continuousOn_univ]
      exact hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨mem_univ _, hτ⟩)
    have wlR : Qy (fun x => bmW F φ (x, τ)) :=
      hOp.continuous.comp (continuous_id.prodMk continuous_const)
    have hout : ∀ x ∉ e.target, u (x, τ) * bmW F φ (x, τ) = 0 := by
      intro x hx
      rw [gDC F (fun h => hx (hs h).1), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
      (F.metric (-τ)).dki e he hei
        (f := fun x => u (x, τ) * bmW F φ (x, τ))
        ((huτ.mul wlR).continuousOn), ← integral_neg]
    apply setIntegral_congr_fun e.open_source.measurableSet
    intro x hx
    dsimp only [B]
    rw [wlP F e he hφ hc hs' hx]
    ring
  have wlS : ∀ τ ∉ Ioi (0 : ℝ),
      (∫ x, u (x, τ) * bmW F φ (x, τ) ∂(F.metric (-τ)).e6) = 0 := by
    intro τ hτ
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun x => by
      change u (x, τ) * bmW F φ (x, τ) = 0
      rw [gDC F (fun h => hτ (hs h).2), mul_zero]
  have eJa : Integrable B ((volume.restrict e.source).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hB
  have lGF : (∫ z in e.source ×ˢ Ioi (0 : ℝ), B z) =
      ∫ τ in Ioi (0 : ℝ), ∫ x in e.source, B (x, τ) := by
    change (∫ z, B z ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
      (volume : Measure ℝ)).restrict (e.source ×ˢ Ioi (0 : ℝ))) = _
    rw [← Measure.prod_restrict, integral_prod_symm B eJa]
  change cSB F u φ = -(∫ z in e.source ×ˢ Ioi (0 : ℝ), B z)
  rw [cSB, ← setIntegral_eq_integral_of_forall_compl_eq_zero wlS, lGF,
    ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => sO τ hτ)
end Measure
end PoincareMT.bY.cbL
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qi (Qa ℝ (Fin n)) M)
  (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem wl5
    {U : Set (l9 n)} (hU : IsOpen U) (hUD : U ⊆ domain J e)
    {w : l9 n → ℝ} (hw : Qu w U)
    (aaj : ∀ φ : l9 n → ℝ, Qv ℝ ∞ φ → Qn φ →
      tsupport φ ⊆ U → (∫ z in U, w z * (-Canonical.ait φ z -
        (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1))) = 0) :
    Qj ℝ ∞ w U := by
  apply Canonical.wl6 hU
    (fun i j => (fkz F e he hei i j).mono hUD)
    (fun i => (fTs F e he hei i).mono hUD)
    (fun z hz v hv => wlX F e he hei (hUD hz).1 v hv) hw
  intro φ hφ hφc hφU
  convert aaj φ hφ hφc hφU using 1
  apply setIntegral_congr_fun hU.measurableSet
  intro z hz
  dsimp only
  rw [lGH F e he hei hφ (hUD hz)]
  ring
theorem wl7
    {U : Set (l9 n)} (hU : IsOpen U) (hUD : U ⊆ domain J e)
    (hUt : ∀ z ∈ U, 0 < z.2)
    {l : l9 n → ℝ} (hl : Qu l U)
    (aaj : ∀ φ : l9 n → ℝ, Qv ℝ ∞ φ → Qn φ →
      tsupport φ ⊆ U →
      (∫ z in U, (density F e z * z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) *
        (-Canonical.ait φ z -
          (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1))) = 0) :
    Qj ℝ ∞ l U := by
  let v : l9 n → ℝ := fun z => density F e z * z.2 ^ (-(n : ℝ) / 2)
  let w : l9 n → ℝ := fun z => v z * Real.exp (-l z)
  have hv : Qj ℝ ∞ v U :=
    ((dlh F e he hei).mono hUD).mul
      (contDiffOn_snd.rpow_const_of_ne (fun z hz => (hUt z hz).ne'))
  have alA (z) (hz : z ∈ U) : 0 < v z :=
    mul_pos (dpl F e he hei (hUD hz).1) (Real.rpow_pos_of_pos (hUt z hz) _)
  have hw : Qj ℝ ∞ w U :=
    wl5 F e he hei hU hUD
      (hv.continuousOn.mul (Real.continuous_exp.comp_continuousOn hl.neg)) aaj
  have hquot : ∀ z ∈ U, w z / v z = Real.exp (-l z) := by
    intro z hz
    dsimp only [w]
    exact mul_div_cancel_left₀ _ (alA z hz).ne'
  have hlog := ((hw.div hv (fun z hz => (alA z hz).ne')).log
    (fun z hz => by
      change w z / v z ≠ 0
      rw [hquot z hz]
      exact (Real.exp_pos _).ne')).neg
  apply hlog.congr
  intro z hz
  change l z = -Real.log (w z / v z)
  rw [hquot z hz, Real.log_exp, neg_neg]
end PoincareMT.bY.aAD
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qi (Qa ℝ (Fin n)) M)
  (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem pg6
    {φ : l9 n → ℝ} (hφ : Qv ℝ ∞ φ)
    {z : l9 n} (hz : z ∈ domain J e) :
    (∑ i, Canonical.wW i
      (fun y => ∑ j, bMp F e i j y * Canonical.wW j φ y) z) =
    density F e z *
      (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1) := by
  have hA (i j) : Qs ℝ (bMp F e i j) z :=
    ((evr F e he hei i j).contDiffAt
      ((cyL e).mem_nhds hz)).differentiableAt (by simp)
  have hDs (j) : Qv ℝ ∞ (Canonical.wW j φ) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hD (j) : Qs ℝ (Canonical.wW j φ) z :=
    (hDs j).differentiable (by simp) z
  have hder (i) : Canonical.wW i
      (fun y => ∑ j, bMp F e i j y * Canonical.wW j φ y) z =
      ∑ j, (Canonical.wW i (bMp F e i j) z *
        Canonical.wW j φ z + bMp F e i j z *
          Canonical.wW i (Canonical.wW j φ) z) := by
    change fderiv ℝ (fun y => ∑ j, bMp F e i j y *
      Canonical.wW j φ y) z (Canonical.ajA i) = _
    rw [fderiv_fun_sum (fun j _ => (hA i j).fun_mul (hD j))]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (hA i j) (hD j)]
    simp only [Canonical.wW, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [pg7 F e he hei hφ hz]
  simp only [hder, Finset.sum_add_distrib]
  have hb : (∑ i, ∑ j, Canonical.wW i (bMp F e i j) z *
      Canonical.wW j φ z) =
      density F e z * ∑ j, drift F e j z * Canonical.wW j φ z := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    dsimp only [drift]
    field_simp [(dpl F e he hei hz.1).ne']
  rw [hb]
  simp only [lGG, mul_add, Finset.mul_sum, mul_assoc]
  ring
private theorem wlT (φ : l9 n → ℝ) (i : Fin n) :
    tsupport (fun z => ∑ j, bMp F e i j z * Canonical.wW j φ z) ⊆
      tsupport φ := by
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hzφ
  have hd (j) : Canonical.wW j φ z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hzφ (tsupport_fderiv_apply_subset ℝ (Canonical.ajA j) h))
  exact hz (by simp only [hd, mul_zero, Finset.sum_const_zero])
theorem wlU
    {U : Set (l9 n)} (hU : IsOpen U) (hUD : U ⊆ domain J e)
    {u : l9 n → ℝ} {Cu Cw : ℝ≥0}
    (hu : LipschitzOnWith Cu u U)
    (hw : LipschitzOnWith Cw (fun z => density F e z * u z) U)
    {φ : l9 n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    let w := fun z => density F e z * u z
    let Q := fun i z => ∑ j, bMp F e i j z * Canonical.wW j φ z
    Integrable (fun z => Canonical.ait w z * φ z +
      ∑ i, Canonical.wW i u z * Q i z) ∧
    IntegrableOn (fun z => w z * (-Canonical.ait φ z -
      (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1))) U ∧
    (∫ z, Canonical.ait w z * φ z + ∑ i, Canonical.wW i u z * Q i z) =
      ∫ z in U, w z * (-Canonical.ait φ z -
        (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1)) := by
  let w := fun z => density F e z * u z
  let Q := fun i z => ∑ j, bMp F e i j z * Canonical.wW j φ z
  obtain ⟨hleft, hright, heq⟩ := Canonical.wlV hU hu hw
    (fun i j => (evr F e he hei i j).mono hUD) hφ hφc hφU
  let B := fun z => w z * Canonical.ait φ z +
    u z * ∑ i, Canonical.wW i (Q i) z
  have hzero : ∀ z ∉ U, B z = 0 := by
    intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have ht : Canonical.ait φ z = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hzφ (tsupport_fderiv_apply_subset ℝ (0, 1) h))
    have hs (i) : Canonical.wW i (Q i) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hzφ
        (wlT F e he hei φ i
          (tsupport_fderiv_apply_subset ℝ (Canonical.ajA i) h)))
    simp only [B, ht, hs, Finset.sum_const_zero, mul_zero, add_zero]
  have hpoint : ∀ z ∈ U, -B z = w z * (-Canonical.ait φ z -
      (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1)) := by
    intro z hz
    dsimp only [B, Q]
    rw [pg6 F e he hei hφ (hUD hz)]
    dsimp only [w]
    ring
  have hpair := (hright.neg.integrableOn).congr_fun hpoint hU.measurableSet
  refine ⟨hleft, hpair, ?_⟩
  rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_neg]
  exact setIntegral_congr_fun hU.measurableSet hpoint
end PoincareMT.bY.aAD
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qk M] [Qq M] [SecondCountableTopology M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem lGB
    (F : bY n M J) {α β : ℝ}
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J)
    {u : M × ℝ → ℝ} (hu : Qu u (univ ×ˢ Icc α β))
    (φ : bSk (n := n) (univ ×ˢ Ioo α β)) :
    (∀ τ, Integrable (fun x => u (x, τ) * bmW F φ (x, τ))
      (F.metric (-τ)).e6) ∧
    Integrable (fun τ => ∫ x, u (x, τ) * bmW F φ (x, τ)
      ∂(F.metric (-τ)).e6) := by
  let A := Prod.fst '' tsupport (φ : M × ℝ → ℝ)
  have hA : Qo A := φ.property.2.1.isCompact.image continuous_fst
  let f := fun z : M × ℝ => u z * bmW F φ z
  have hf : Qu f (univ ×ˢ Icc α β) := hu.mul
    ((pgV F φ.property.1).continuousOn.mono
      (fun z hz => ⟨mem_univ _, ht z.2 hz.2⟩))
  have hzA (τ : ℝ) (x : M) (hx : x ∉ A) : f (x, τ) = 0 := by
    have hs : (x, τ) ∉ tsupport (φ : M × ℝ → ℝ) :=
      fun h => hx (mem_image_of_mem Prod.fst h)
    dsimp only [f]
    rw [gDC F hs, mul_zero]
  have hzt (τ : ℝ) (hτ : τ ∉ Icc α β) (x : M) : f (x, τ) = 0 := by
    have hs : (x, τ) ∉ tsupport (φ : M × ℝ → ℝ) :=
      fun h => hτ ⟨(φ.property.2.2 h).2.1.le, (φ.property.2.2 h).2.2.le⟩
    dsimp only [f]
    rw [gDC F hs, mul_zero]
  constructor
  · intro τ
    by_cases hτ : τ ∈ Icc α β
    · have hc : Qy (fun x => f (x, τ)) :=
        hf.comp_continuous (continuous_id.prodMk continuous_const)
          (fun x => ⟨mem_univ x, hτ⟩)
      have hs : Function.support (fun x => f (x, τ)) ⊆ A := by
        intro x hx
        by_contra hxA
        exact hx (hzA τ x hxA)
      exact (integrableOn_iff_integrable_of_support_subset hs).mp
        (hc.continuousOn.integrableOn_compact hA)
    · change Integrable (fun x => f (x, τ)) (F.metric (-τ)).e6
      rw [show (fun x => f (x, τ)) = (fun _ => (0 : ℝ)) from funext (hzt τ hτ)]
      exact integrable_zero _ _ _
  · have hi := F.wlA
      ht hA hf (fun τ _ x hx => hzA τ x hx)
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc α β) ?_).mp hi
    intro τ hτ
    by_contra ht'
    exact hτ (by simp only [hzt τ ht', integral_zero])
def pgW
    (F : bY n M J) {α β : ℝ}
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J)
    {u : M × ℝ → ℝ} (hu : Qu u (univ ×ˢ Icc α β)) :
    bSk (n := n) ((univ : Set M) ×ˢ Ioo α β) →ₗ[ℝ] ℝ :=
  wlx F u (univ ×ˢ Ioo α β)
    (fun φ => (lGB F ht hu φ).1)
    (fun φ => (lGB F ht hu φ).2)
end PoincareMT.bY.cbL
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem uZ4
    (A25 : aKf.{u})
    (G38 : ljP.{u})
    (G39 : gwU.{u})
    (G40 : d7E.{u})
    (P02 : bLV.{u})
    (G52 : ljR.{u})
    (B28 : esw.{u})
    (E34 : esx)
    (U35 : eOw)
    (S36 : eOx.{u})
    (P44 : fM1.{u})
    (L15 : fM2.{u} 3)
    (U43 : gwV.{u})
    (S45 : fM3.{u})
    (N46 : ff2.{u})
    (C47 : dQU.{u})
    (E48 : ff3.{u})
    (P48 : btn.{u})
    (V49 : fM6.{u})
    (F50 : d7H.{u})
    (G51 : jzD.{u})
    (G53 : esr.{u})
    (G54 : dBp.{u})
    (G55 : eOt.{u})
    (G56 : jzz.{u})
    (c0F : eOr.{u})
    (bWT : eOq.{u})
    (ag7 : b5R.{u} (Classical.choose bWT).quotient)
    (aoN : aLi.{u})
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (bhg : ffZ.{u})
    (d7F : gwS.{u})
    (fMW : icn.{u})
    {M : Type u} [Qb M] [Qk M] [Qq M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M] [SimplyConnectedSpace M]
    (N : aPs (M := M))
    (bLX : dnf (M := M)) :
    ∃ G : b5S N,
      ∃ _L : bIG G.certificate.flow,
        Nonempty (fM7 G.certificate.flow) := by
  obtain ⟨_K0, _S, start⟩ :=
    uZ5 A25 G38 G39 G40 P02 G52 B28 E34 U35 S36 P44
      L15 U43 S45 N46 C47 E48 P48 V49 F50 G51
  obtain ⟨G, L, _K, C, _hK0, _hS, _hdelta, _hK, hC, mK, _hbounds⟩ :=
    start N bLX
  obtain ⟨input⟩ :=
    uZP P02 G53 G54 G55 G56 bWT ag7 aoN ari
      aPI bAs c0F G40 G L C hC mK
  exact ⟨G, L, uZ6 N G input bhg d7F fMW⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.bqh
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {circumference : ℝ} {C : a37 circumference}
set_option maxHeartbeats 800000 in
theorem eyO (P : bqh C n M)
    (p : M) (v w : Qa ℝ (Fin n)) (r s : ℝ) (q : P.Point)
    (hq : q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    VectorField.mlieBracket (𝓡 (n + 1))
      (P.aHO p v r) (P.aHO p w s) q = 0 := by
  let := P.chartedSpace
  let : Qc (Qa ℝ (Fin 1)) (AddCircle circumference) := C.chartedSpace
  let : Qf (𝓡 1) ∞ (AddCircle circumference) := C.isManifold
  let E := Qa ℝ (Fin n)
  have hfst : Qr (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hsnd : Qr (𝓡 (n + 1)) (𝓡 1) ∞ (Prod.snd : P.Point → C.Point) :=
    contMDiff_snd.comp P.aI7
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective q.2
  let hlocal := C.eLM s₀
  let σ := hlocal.localInverse
  have hqσ : q.2 ∈ σ.source := by
    rw [← hs₀]
    exact hlocal.localInverse_mem_source
  have hσ (y : C.Point) (hy : y ∈ σ.source) :
      Qw (𝓡 1) 𝓘(ℝ, ℝ) ∞ σ y :=
    (hlocal.contmdiffOn_localInverse y hy).contMDiffAt (σ.open_source.mem_nhds hy)
  have yLc (y : C.Point) (hy : y ∈ σ.source) :
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) σ y (C.frame y) = 1 := by
    have heq : (fun u : ℝ => σ (u : AddCircle circumference)) =ᶠ[𝓝 (σ y)] id := by
      filter_upwards [σ.open_target.mem_nhds (σ.map_source hy)] with u hu
      exact hlocal.localInverse_left_inv hu
    have hσ' : Qg (𝓡 1) 𝓘(ℝ, ℝ) σ
        ((σ y : ℝ) : AddCircle circumference) := by
      rw [hlocal.localInverse_right_inv hy]
      exact (hσ y hy).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply
      (f := fun u : ℝ => (u : AddCircle circumference)) (g := σ) (σ y) hσ'
      (C.cr3.mdifferentiableAt (by simp)) 1
    have hv : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) σ ((σ y : ℝ) : AddCircle circumference)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => (u : AddCircle circumference))
          (σ y) 1) = 1 := by
      rw [← hcomp]
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun u : ℝ => σ (u : AddCircle circumference)) (σ y)) 1 = 1
      rw [heq.mfderiv_eq, mfderiv_id]
      rfl
    rw [← C.fcD, hlocal.localInverse_right_inv hy] at hv
    exact hv
  let ψ : P.Point → E × ℝ := fun z => ((chartAt E p) z.1, σ z.2)
  have hψ (z : P.Point) (hz : z.1 ∈ (chartAt E p).source) (hσz : z.2 ∈ σ.source) :
      Qw (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ∞ ψ z :=
    ((contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hz)).comp
      z (hfst z)).prodMk_space ((hσ z.2 hσz).comp z (hsnd z))
  have heq (u : E) (a : ℝ) (z : P.Point)
      (hz : z.1 ∈ (chartAt E p).source) (hσz : z.2 ∈ σ.source) :
      P.aHO p u a z =
        VectorField.mpullback (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ψ (fun _ => (u, a)) z := by
    let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hz
    let K := (σ.isLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ hσz).mfderivToContinuousLinearEquiv
      (by simp)
    let D := (P.split z).trans (L.prodCongr K)
    have hD : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ψ z = D.toContinuousLinearMap := by
      ext V
      apply Prod.ext
      · have hc : Qg (𝓡 n) (𝓡 n) (chartAt E p) z.1 :=
          ((contMDiffOn_chart (I := 𝓡 n) (n := ∞)).contMDiffAt
            ((chartAt E p).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
        have h := mfderiv_comp_apply (f := ψ) (g := (Prod.fst : E × ℝ → E)) z
          differentiableAt_fst.mdifferentiableAt ((hψ z hz hσz).mdifferentiableAt
            (by simp)) V
        have hp := mfderiv_comp_apply (f := (Prod.fst : P.Point → M))
          (g := chartAt E p) z hc (hfst.mdifferentiableAt (by simp)) V
        have fO : (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ψ z V).1 =
            mfderiv (𝓡 (n + 1)) (𝓡 n) (fun z : P.Point => (chartAt E p) z.1) z V := by
          simpa +instances only [mfderiv_eq_fderiv, fderiv_fst,
            ContinuousLinearMap.coe_fst', Function.comp_def, ψ] using! h.symm
        rw [fO]
        change _ = mfderiv (𝓡 n) (𝓡 n) (chartAt E p) z.1 (P.split z V).1
        rw [P.bmo]
        exact hp
      · have h := mfderiv_comp_apply (f := ψ) (g := (Prod.snd : E × ℝ → ℝ)) z
          differentiableAt_snd.mdifferentiableAt ((hψ z hz hσz).mdifferentiableAt
            (by simp)) V
        have hp := mfderiv_comp_apply (f := (Prod.snd : P.Point → C.Point))
          (g := σ) z ((hσ z.2 hσz).mdifferentiableAt (by simp))
          (hsnd.mdifferentiableAt (by simp)) V
        have kJ : (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ψ z V).2 =
            mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun z : P.Point => σ z.2) z V := by
          simpa +instances only [mfderiv_eq_fderiv, fderiv_snd,
            ContinuousLinearMap.coe_snd', Function.comp_def, ψ] using! h.symm
        rw [kJ]
        change _ = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) σ z.2 (P.split z V).2
        rw [P.cG2]
        exact hp
    change P.aHO p u a z = (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ψ z).inverse _
    rw [hD, ContinuousLinearMap.inverse_equiv]
    apply D.injective
    erw [D.apply_symm_apply]
    change (L (P.split z (P.aHO p u a z)).1,
      K (P.split z (P.aHO p u a z)).2) = (u, a)
    rw [P.bor]
    apply Prod.ext
    · have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) z.1).IsInvertible := ⟨L, rfl⟩
      exact hi.self_apply_inverse u
    · change mfderiv (𝓡 1) 𝓘(ℝ, ℝ) σ z.2 (a • C.frame z.2) = a
      rw [map_smul, yLc z.2 hσz]
      exact mul_one a
  have horder : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  let : Qf (𝓡 (n + 1)) (minSmoothness ℝ 2) P.Point :=
    IsManifold.of_le (n := ∞) horder
  have hconst (u : E × ℝ) : Qr 𝓘(ℝ, E × ℝ) (𝓘(ℝ, E × ℝ)).tangent ∞
      (fun z : E × ℝ => (⟨z, u⟩ : Qz 𝓘(ℝ, E × ℝ) (E × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hb := VectorField.mpullback_mlieBracket
    ((hconst (v, r) (ψ q)).mdifferentiableAt (by simp))
    ((hconst (w, s) (ψ q)).mdifferentiableAt (by simp)) (hψ q hq hqσ) horder
  have hzero : VectorField.mlieBracket 𝓘(ℝ, E × ℝ)
      (fun _ : E × ℝ => (v, r)) (fun _ : E × ℝ => (w, s)) = 0 := by
    change VectorField.mlieBracketWithin 𝓘(ℝ, E × ℝ)
      (fun _ : E × ℝ => (v, r)) (fun _ : E × ℝ => (w, s)) univ = 0
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    ext z <;> simp [VectorField.lieBracketWithin]
  have hbase : ∀ᶠ z : P.Point in 𝓝 q, z.1 ∈ (chartAt E p).source :=
    hfst.continuous.continuousAt ((chartAt E p).open_source.mem_nhds hq)
  have agL : ∀ᶠ z : P.Point in 𝓝 q, z.2 ∈ σ.source :=
    hsnd.continuous.continuousAt (σ.open_source.mem_nhds hqσ)
  have iJ (u : E) (a : ℝ) : P.aHO p u a =ᶠ[𝓝 q]
      VectorField.mpullback (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ψ (fun _ => (u, a)) := by
    filter_upwards [hbase, agL] with z hz hσz
    exact heq u a z hz hσz
  rw [(iJ v r).mlieBracket_vectorField_eq (iJ w s), ← hb, hzero,
    VectorField.mpullback_zero]
  rfl
end PoincareMT.oY.bqh
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
section Coordinate
variable {E : Type*} [Qd E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem y9f
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ × E → ℝ)
    (a v : ℝ → E) (s : ℝ) (hG : Qs ℝ G (s, a s))
    (hsymm : ∀ u w : E, G (s, a s) u w = G (s, a s) w u)
    (hpos : ∀ u : E, u ≠ 0 → 0 < G (s, a s) u u)
    (ha : Qm a (v s) s)
    (hv : Qm v (aWu G R (s, (a s, v s))).2 s) :
    Qm (fun r ↦ G (r, a r) (v r) (v r))
      (4 * s ^ 2 * fderiv ℝ R (s, a s) (0, v s) -
        fderiv ℝ G (s, a s) (1, 0) (v s) (v s)) s := by
  have hGt := hG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk ha)
  have zQ := (hGt.clm_apply hv).clm_apply hv
  have cOK : Qm (fun r ↦ G (r, a r) (v r) (v r))
      (fderiv ℝ G (s, a s) (1, v s) (v s) (v s) +
        G (s, a s) (aWu G R (s, (a s, v s))).2 (v s) +
        G (s, a s) (v s) (aWu G R (s, (a s, v s))).2) s := by
    simpa only [Function.comp_apply, Function.id_def, add_apply] using zQ
  have zW := mkr G R (s, a s) hpos (v s) (v s)
  have hsplit : fderiv ℝ G (s, a s) (1, v s) (v s) (v s) =
      fderiv ℝ G (s, a s) (1, 0) (v s) (v s) +
        fderiv ℝ G (s, a s) (0, v s) (v s) (v s) := by
    rw [show (1, v s) = ((1 : ℝ), (0 : E)) + (0, v s) by simp,
      map_add, add_apply, add_apply]
  apply cOK.congr_deriv
  rw [hsplit, hsymm (v s) (aWu G R (s, (a s, v s))).2]
  dsimp only at zW
  linarith
end Coordinate
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem y9a {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (a v : ℝ → E) (s : ℝ)
    (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hy : a s ∈ (chartAt E p).target) (ha : Qm a (v s) s)
    (hv : Qm v
      (aWu (aqy F T p) (a3n F T p)
        (s, (a s, v s))).2 s) :
    Qm (fun r ↦ aqy F T p (r, a r) (v r) (v r))
      (4 * s ^ 2 *
          mvfderiv (𝓡 n) (fun x ↦ (F.connection (T - s ^ 2)).aF x)
            ((chartAt E p).symm (a s))
            (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm (a s) (v s)) -
        4 * s * (F.connection (T - s ^ 2)).e4 ((chartAt E p).symm (a s))
          (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm (a s) (v s))
          (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm (a s) (v s))) s := by
  have hG : Qs ℝ (aqy F T p) (s, a s) :=
    ((bGy F T b hb ko p).contDiffAt
      ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds ⟨hs, hy⟩)).differentiableAt
      (by simp)
  have h := y9f (aqy F T p) (a3n F T p)
    a v s hG (f1Z F T p (s, a s))
    (bUs F T p (s, a s) hy) ha hv
  rw [qfs F jo T b hb ko p s hs (a s) (v s) hy,
    gMC F T b hb ko p s hs (a s) (v s) (v s) hy] at h
  exact h
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem j3a (p : M) (c : M → E)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    (fun q ↦ aaf p (c q) q) =
      (fun q ↦ ∑ i, b.repr (c q) i • aaf p (b i) q) := by
  funext q
  let L : E →L[ℝ] Qe (𝓡 n) q :=
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q).inverse
  change L (c q) = ∑ i, b.repr (c q) i • L (b i)
  calc
    _ = L (∑ i, b.repr (c q) i • b i) := congrArg L (b.sum_repr (c q)).symm
    _ = _ := by simp only [map_sum, map_smul]
theorem mlb (p : M) (c : M → E)
    (hc : Qg (𝓡 n) (𝓡 n) c p) :
    Qg (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (fun q ↦ aaf p (c q) q)) p := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  have hsum : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (fun q ↦ ∑ i, b.repr (c q) i • aaf p (b i) q)) p := by
    apply MDifferentiableAt.sum_section
    intro i _
    have ha : Qg (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ b.repr (c q) i) p :=
      (b.coord i).toContinuousLinearMap.mdifferentiableAt.comp p hc
    have hv := ((biP p (b i)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))).mdifferentiableAt (by simp)
    exact ha.smul_section hv
  apply hsum.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q ↦ congrArg (Bundle.TotalSpace.mk q)
    (congrFun (j3a p c b) q)
set_option backward.isDefEq.respectTransparency false in
theorem qfr {g : RiemannianMetric n M}
    (D : aO g) (p : M) (c : M → E)
    (hc : MDifferentiableAt (𝓡 n) (𝓡 n) c p) (X : TangentSpace (𝓡 n) p) :
    let A : E := bsW D p X (c p)
    (D.connection (fun q ↦ aaf p (c q) q) p X : E) =
      A + mvfderiv (𝓡 n) c p X := by
  dsimp only
  let b := (stdOrthonormalBasis ℝ E).toBasis
  let a := fun i q ↦ b.repr (c q) i
  let B := bsW D p X
  have ha (i : Fin (Module.finrank ℝ E)) :
      MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) (a i) p :=
    (b.coord i).toContinuousLinearMap.mdifferentiableAt.comp p hc
  have hframe (i : Fin (Module.finrank ℝ E)) :
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (aaf p (b i))) p :=
    ((biP p (b i)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))).mdifferentiableAt (by simp)
  have h := mlc D (fun q ↦ aaf p (c q) q)
    (fun i ↦ aaf p (b i)) a p X
    (mlb p c hc) hframe ha
    (Filter.Eventually.of_forall (congrFun (j3a p c b)))
  have hconn (i : Fin (Module.finrank ℝ E)) :
      D.connection (aaf p (b i)) p X = B (b i) :=
    (iFu D p X (b i)).symm
  have hder (i : Fin (Module.finrank ℝ E)) :
      mvfderiv (𝓡 n) (a i) p X = b.repr (mvfderiv (𝓡 n) c p X) i :=
    gMO (b.coord i).toContinuousLinearMap c p hc X
  rw [h]
  simp only [hconn, hder, ccs, Finset.sum_add_distrib]
  have fO : (∑ i, a i p • B (b i)) = B (c p) := by
    simp only [← map_smul, ← map_sum]
    change B (∑ i, b.repr (c p) i • b i) = B (c p)
    rw [b.sum_repr]
  rw [fO, b.sum_repr]
theorem y6X {g : RiemannianMetric n M}
    (D : aO g) (p : M) (c : M → E)
    (hc : MDifferentiableAt (𝓡 n) (𝓡 n) c p)
    (σ : (q : M) → TangentSpace (𝓡 n) q)
    (heq : σ =ᶠ[𝓝 p] (fun q ↦ aaf p (c q) q))
    (X : TangentSpace (𝓡 n) p) :
    let A : E := bsW D p X (c p)
    (D.connection σ p X : E) = A + mvfderiv (𝓡 n) c p X := by
  dsimp only
  have hv := mlb p c hc
  have hσ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% σ) p := by
    apply hv.congr_of_eventuallyEq
    filter_upwards [heq] with q hq
    exact congrArg (Bundle.TotalSpace.mk q) hq
  rw [D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hv (by simp) heq]
  exact qfr D p c hc X
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem mlm (p : M) :
    mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p = ContinuousLinearMap.id ℝ E := by
  convert! mfderiv_extChartAt_self (I := 𝓡 n) (x := p) using 1
set_option backward.isDefEq.respectTransparency false in
theorem fis (p : M) (f : M → ℝ) (φ : E → ℝ)
    (hφ : Qs ℝ φ ((chartAt E p) p))
    (heq : f =ᶠ[𝓝 p] (fun q ↦ φ ((chartAt E p) q))) (U : Qe (𝓡 n) p) :
    mvfderiv (𝓡 n) f p U = fderiv ℝ φ ((chartAt E p) p) U := by
  have hc := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt (mem_chart_source E p)
  have h := (hφ.mdifferentiableAt.hasMFDerivAt.comp p hc.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h
  change mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ φ ((chartAt E p) q)) p =
    (fderiv ℝ φ ((chartAt E p) p)).comp (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p) at h
  rw [mvfderiv, heq.mfderiv_eq, h, mlm]
  rfl
theorem y7g {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} (T : r6 n M k)
    (hT : vX T) (p : M) (X : Qe (𝓡 n) p)
    (v : Fin k → Qe (𝓡 n) p) :
    D.j7 T p (Fin.cons X v) =
      fderiv ℝ (fun y : E ↦ T ((chartAt E p).symm y)
        (fun i ↦ aaf p (v i) ((chartAt E p).symm y))) ((chartAt E p) p) X -
        ∑ i, T p (Function.update v i (D.connection (aaf p (v i)) p X)) := by
  let f : M → ℝ := fun q ↦ T q (fun i ↦ aaf p (v i) q)
  let φ : E → ℝ := fun y ↦ f ((chartAt E p).symm y)
  have hf : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (chartAt E p).source :=
    hT.2 _ (chartAt E p).open_source (fun i ↦ aaf p (v i))
      (fun i ↦ biP p (v i))
  have hφ : Qj ℝ ∞ φ (chartAt E p).target :=
    (hf.comp contMDiffOn_chart_symm (fun y hy ↦ (chartAt E p).map_target hy)).contDiffOn
  have heq : f =ᶠ[𝓝 p] (fun q ↦ φ ((chartAt E p) q)) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    exact congrArg f ((chartAt E p).left_inv hq).symm
  rw [qfD]
  exact congrArg (· - ∑ i, T p (Function.update v i
    (D.connection (aaf p (v i)) p X)))
      (fis p f φ
        ((hφ.contDiffAt ((chartAt E p).open_target.mem_nhds
          ((chartAt E p).map_source (mem_chart_source E p)))).differentiableAt (by simp)) heq X)
theorem j23 (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (p : M)
    (U V W : Qe (𝓡 n) p) :
    aOD D p U V W =
      fderiv ℝ (fun y : E ↦ D.e4 ((chartAt E p).symm y)
        (aaf p V ((chartAt E p).symm y))
        (aaf p W ((chartAt E p).symm y))) ((chartAt E p) p) U -
        D.e4 p (D.connection (aaf p V) p U) W -
        D.e4 p V (D.connection (aaf p W) p U) := by
  have h := y7g D D.v9
    (jo.acO n M g D).2.1 p U ![V, W]
  have hzero (a : Qe (𝓡 n) p) :
      Function.update ![V, W] (0 : Fin 2) a = ![a, W] := by
    funext i
    fin_cases i <;> simp
  have hone (a : Qe (𝓡 n) p) :
      Function.update ![V, W] (1 : Fin 2) a = ![V, a] := by
    funext i
    fin_cases i <;> simp
  simpa [aOD, Fin.sum_univ_two, hzero, hone,
    aO.v9, sub_add_eq_sub_sub] using h
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qfA {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (a v : ℝ → E) (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U)
    (hI : UniqueDiffOn ℝ I) (hv : Qj ℝ ∞ v U)
    (ha : ∀ s ∈ I, Qm a (v s) s)
    (hy : ∀ s ∈ I, a s ∈ (chartAt E p).target)
    (htime : I ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hdv : ∀ s ∈ I, Qm v
      (aWu (aqy F T p) (a3n F T p)
        (s, (a s, v s))).2 s) :
    ∀ s ∈ I, aTN F T (fun r ↦ (chartAt E p).symm (a r)) I
      (iFz p a v U I hU hIU hI hv ha hy) s := by
  intro s hs W
  obtain ⟨w, rfl⟩ := (epy p (a s) (hy s hs)).2 W
  unfold aUN
  rw [qfB F (fun r ↦ T - r ^ 2) p a v U I
    hU hIU hI hv ha hy s hs _ (hdv s hs),
    ep9 p a I s (v s) (hI s hs) (ha s hs) (hy s hs)]
  exact qft F jo T b hb ko p s
    (htime hs) (a s) (v s) w (hy s hs)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem bWa (p : M) (γ : ℝ → M) (s : ℝ)
    (hq : γ s ∈ (chartAt V p).source)
    (hγ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    Qm (fun t ↦ (chartAt V p) (γ t))
      (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s) (jV γ s)) s := by
  have he := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hq
  convert! (he.hasMFDerivAt.comp s hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt using 1
set_option backward.isDefEq.respectTransparency false in
theorem bOK (p : M) (γ : ℝ → M) (s : ℝ) (v : V)
    (hq : γ s ∈ (chartAt V p).source)
    (hγ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (ha : Qm (fun t ↦ (chartAt V p) (γ t)) v s) :
    aaf p v (γ s) = jV γ s := by
  have hv := ha.unique (bWa p γ s hq hγ)
  have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s)).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hq, rfl⟩
  change (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s)).inverse v = _
  rw [hv]
  exact hi.inverse_apply_self _
noncomputable def mle (p : M) (γ : ℝ → M) (v : ℝ → V)
    (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U) (hI : UniqueDiffOn ℝ I)
    (hv : Qj ℝ ∞ v U)
    (hγ : ∀ s ∈ I, Qg (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (ha : ∀ s ∈ I, Qm (fun t ↦ (chartAt V p) (γ t)) (v s) s)
    (hq : ∀ s ∈ I, γ s ∈ (chartAt V p).source) :
    agB I γ (acy (n := n) γ I) where
  extension := fun s ↦ aaf p (v s)
  domain := U ×ˢ (chartAt V p).source
  acq := hU.prod (chartAt V p).open_source
  arY := fun s hs ↦ ⟨hIU hs, hq s hs⟩
  smooth := dy6 p v U hv
  agrees := by
    intro s hs
    rw [bOK p γ s (v s) (hq s hs) (hγ s hs) (ha s hs)]
    exact (congrArg (fun L : ℝ →L[ℝ] Qe (𝓡 n) (γ s) ↦ L 1)
      (mfderivWithin_eq_mfderiv (hI s hs).uniqueMDiffWithinAt (hγ s hs))).symm
set_option backward.isDefEq.respectTransparency false in
theorem y6Z {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (p : M) (γ : ℝ → M) (v : ℝ → V)
    (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U) (hI : UniqueDiffOn ℝ I)
    (hv : Qj ℝ ∞ v U)
    (hγ : ∀ s ∈ I, Qg (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (ha : ∀ s ∈ I, Qm (fun t ↦ (chartAt V p) (γ t)) (v s) s)
    (hq : ∀ s ∈ I, γ s ∈ (chartAt V p).source)
    (s : ℝ) (hs : s ∈ I) (w : V) (hdv : Qm v w s) :
    ajM F time γ (acy (n := n) γ I) I
      (mle p γ v U I hU hIU hI hv hγ ha hq) s =
      aaf p w (γ s) +
        (F.connection (time s)).connection (aaf p (v s)) (γ s)
          (acy (n := n) γ I s) := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨(F.metric (time s)).toRiemannianMetric⟩
  let L : V →L[ℝ] Qe (𝓡 n) (γ s) :=
    (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s)).inverse
  have hd : Qm (fun r ↦ L (v r)) (L w) s := by
    simpa only [zero_apply, zero_add] using (hasDerivAt_const s L).clm_apply hdv
  exact congrArg (· + (F.connection (time s)).connection
    (aaf p (v s)) (γ s) (acy (n := n) γ I s)) hd.deriv
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem kWT {g : RiemannianMetric n M} (D : aO g)
    (p : M) (v w u : V) (x : M) (hx : x ∈ (chartAt V p).source) :
    2 * g.inner x (D.connection (aaf p w) x (aaf p v x))
        (aaf p u x) =
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (aaf p w y) (aaf p u y))
          x (aaf p v x) +
        mvfderiv (𝓡 n) (fun y ↦ g.inner y (aaf p v y) (aaf p u y))
          x (aaf p w x) -
        mvfderiv (𝓡 n) (fun y ↦ g.inner y (aaf p v y) (aaf p w y))
          x (aaf p u x) := by
  have hV (a : V) := ((biP p a).contMDiffAt
    ((chartAt V p).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := qex D x (aaf p v) (aaf p w)
    (aaf p u) (hV v) (hV w) (hV u)
  rw [cZw p v w x hx, cZw p w u x hx,
    cZw p v u x hx] at h
  simpa only [map_zero, zero_apply, add_zero, sub_zero] using h
set_option backward.isDefEq.respectTransparency false in
theorem een {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : V) (hy : y ∈ (chartAt V p).target) (v w : V) :
    aaf p (a9u (aqy F T p) (s, y) v w)
        ((chartAt V p).symm y) =
      (F.connection (T - s ^ 2)).connection (aaf p w) ((chartAt V p).symm y)
        (aaf p v ((chartAt V p).symm y)) := by
  let x := (chartAt V p).symm y
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let C := a9u (aqy F T p) (s, y) v w
  have hpair (u : V) :
      g.inner x (aaf p C x) (aaf p u x) =
        g.inner x (D.connection (aaf p w) x (aaf p v x))
          (aaf p u x) := by
    have hΓ := fQg (aqy F T p) (s, y)
      (fun a ha ↦ bUs F T p (s, y) hy a ha) v w u
    have hk := kWT D p v w u x ((chartAt V p).map_target hy)
    rw [aUn p v y hy, aUn p w y hy,
      aUn p u y hy] at hk
    rw [← iFs F T b hb ko p s hs y w u v hy,
      ← iFs F T b hb ko p s hs y v u w hy,
      ← iFs F T b hb ko p s hs y v w u hy] at hk
    change g.inner x ((mfderiv (𝓡 n) (𝓡 n) (chartAt V p).symm y) C)
      ((mfderiv (𝓡 n) (𝓡 n) (chartAt V p).symm y) u) = _ at hΓ
    dsimp only [x] at hk ⊢
    rw [aUn p C y hy, aUn p u y hy,
      aUn p v y hy]
    linarith
  let δ : Qe (𝓡 n) x := aaf p C x -
    D.connection (aaf p w) x (aaf p v x)
  obtain ⟨u, hu⟩ := (epy p y hy).2 δ
  have hzero : g.inner x δ δ = 0 := by
    have h := hpair u
    have hu' : aaf p u x = δ :=
      (aUn p u y hy).trans hu
    rw [hu'] at h
    change g.inner x (aaf p C x -
      D.connection (aaf p w) x (aaf p v x)) δ = 0
    rw [map_sub (g.inner x), sub_apply, h, sub_self]
  have hδ : δ = 0 := by
    by_contra hne
    exact (ne_of_gt (g.pos x δ hne)) hzero
  exact sub_eq_zero.mp hδ
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "Q" => EuclideanSpace ℝ (Fin n)
noncomputable def dO8 (p : M) (z : Q × Q) : Qz (𝓡 n) M :=
  ⟨(chartAt Q p).symm z.1, (mfderiv (𝓡 n) (𝓡 n) (chartAt Q p).symm z.1) z.2⟩
set_option backward.isDefEq.respectTransparency false in
theorem gsq (p : M) :
    Qh (𝓘(ℝ, Q × Q)) ((𝓡 n).prod (𝓡 n)) ∞
      (dO8 (n := n) p) ((chartAt Q p).target ×ˢ Set.univ) := by
  have hc : Qh (𝓡 n) (𝓡 n) ∞ (chartAt Q p).symm (chartAt Q p).target :=
    contMDiffOn_chart_symm
  have ht := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt Q p).open_target.uniqueMDiffOn
  have oq : Qr (𝓘(ℝ, Q × Q)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : Q × Q ↦ (⟨z.1, z.2⟩ : Qz (𝓡 n) Q)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 n) (n := ∞)) using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have h := ht.comp oq.contMDiffOn
    (fun z (hz : z ∈ (chartAt Q p).target ×ˢ Set.univ) ↦ hz.1)
  apply h.congr
  intro z hz
  change (⟨(chartAt Q p).symm z.1,
      (mfderiv (𝓡 n) (𝓡 n) (chartAt Q p).symm z.1) z.2⟩ : Qz (𝓡 n) M) =
    ⟨(chartAt Q p).symm z.1,
      (mfderivWithin (𝓡 n) (𝓡 n) (chartAt Q p).symm (chartAt Q p).target z.1) z.2⟩
  rw [mfderivWithin_of_isOpen (chartAt Q p).open_target hz.1]
set_option backward.isDefEq.respectTransparency false in
theorem y5G (p q : M)
    (k : ℝ → Qz (𝓡 n) M) (r : ℝ) (hk : ContinuousAt k r)
    (hp : (k r).proj ∈ (chartAt Q p).source) (hq : (k r).proj ∈ (chartAt Q q).source)
    (hzero : Qm (fun u ↦ bGz p (k u)) 0 r) :
    Qm (fun u ↦ bGz q (k u)) 0 r := by
  let z := bGz p (k r)
  have hz : z ∈ (chartAt Q p).target ×ˢ Set.univ :=
    ⟨(chartAt Q p).map_source hp, Set.mem_univ _⟩
  have hinv : dO8 p z = k r := eLQ p (k r) hp
  have hi := (gsq p).contMDiffAt
    (((chartAt Q p).open_target.prod isOpen_univ).mem_nhds hz)
  have hsource : IsOpen {x : Qz (𝓡 n) M | x.proj ∈ (chartAt Q q).source} :=
    (chartAt Q q).open_source.preimage (FiberBundle.continuous_proj Q (Qe (𝓡 n)))
  have hq' : (dO8 p z).proj ∈ (chartAt Q q).source := hinv ▸ hq
  have ho := (cP9 q).contMDiffAt (hsource.mem_nhds hq')
  have hd : Qs ℝ (fun x ↦ bGz q (dO8 p x)) z :=
    (ho.comp z hi).contDiffAt.differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt r hzero
  simp only [map_zero] at hcomp
  have iJ : ∀ᶠ u in 𝓝 r, (k u).proj ∈ (chartAt Q p).source :=
    (((FiberBundle.continuous_proj Q (Qe (𝓡 n))).continuousAt.comp hk)).preimage_mem_nhds
      ((chartAt Q p).open_source.mem_nhds hp)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [iJ] with u hu
  change bGz q (k u) = bGz q
    (dO8 p (bGz p (k u)))
  rw [show dO8 p (bGz p (k u)) = k u from
    eLQ p (k u) hu]
end PoincareMT.xT
end
section
open Set
open scoped ContDiff Manifold Bundle
noncomputable section
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE.aun
variable {E : Type*} [Qd E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
local instance afs9 : Qd (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afta : Ql ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aftb : Qd (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aftc : Ql ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aftd : Qd (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afte : Ql ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance aftf : Qd (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aftg : Ql ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
theorem qgO (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set (ℝ × E)) (hU : IsOpen U) (hG : Qj ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v) :
    Qj ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦
      bly G q.1 q.2.1 q.2.2) {q | q.1 ∈ U} := by
  let S : Set ((ℝ × E) × (E × E)) := {q | q.1 ∈ U}
  have hDG : Qj ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ fderiv ℝ G q.1) S :=
    (hG.fderiv_of_isOpen hU (m := ∞) (by simp)).comp contDiffOn_fst (fun _ hq ↦ hq)
  have hv : Qj ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ q.2.1) S :=
    contDiffOn_fst.comp contDiffOn_snd (fun _ _ ↦ mem_univ _)
  have hw : Qj ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ q.2.2) S :=
    contDiffOn_snd.comp contDiffOn_snd (fun _ _ ↦ mem_univ _)
  have fO := (hDG.clm_apply ((contDiffOn_const (c := (0 : ℝ))).prodMk hv)).clm_apply hw
  have kJ := (hDG.clm_apply ((contDiffOn_const (c := (0 : ℝ))).prodMk hw)).clm_apply hv
  let qg2 : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let eval₂ : E →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)
  have mjT : Qj ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ qg2 q.2.2) S :=
    qg2.contDiff.comp_contDiffOn hw
  have mjU : Qj ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ eval₂ q.2.1) S :=
    eval₂.contDiff.comp_contDiffOn hv
  have heval : Qj ℝ ∞
      (fun q : (ℝ × E) × (E × E) ↦ (ContinuousLinearMap.apply ℝ ℝ q.2.2).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) q.2.1)) S :=
    mjT.clm_comp mjU
  have hlast := heval.clm_comp (hDG.clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E)))
  have hC : Qj ℝ ∞
      (fun q : (ℝ × E) × (E × E) ↦ c3D G q.1 q.2.1 q.2.2) S :=
    (contDiffOn_const (c := (1 / 2 : ℝ))).smul ((fO.add kJ).sub hlast)
  have hA : Qj ℝ ∞ (aGl G) U := by
    unfold aGl InnerProductSpace.continuousLinearMapOfBilin
    exact contDiffOn_const.clm_comp hG
  have hInv : Qj ℝ ∞ (fun z ↦ Ring.inverse (aGl G z)) U :=
    d3Z _ hA
      (fun z hz ↦ dkt (G z) (hpos z hz))
  exact (hInv.comp contDiffOn_fst (fun _ h ↦ h)).clm_apply
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hC)
theorem j3v (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set (ℝ × E)) (hU : IsOpen U) (hG : Qj ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v) :
    Qj ℝ ∞ (cif G) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  change ContDiffOn ℝ ∞ (fun z ↦ bly G z v w) U
  exact (qgO G U hU hG hpos).comp
    (contDiffOn_id.prodMk (contDiffOn_const (c := (v, w)))) (fun _ hz ↦ hz)
theorem qg1
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set (ℝ × E)) (hU : IsOpen U) (hG : Qj ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v) :
    Qj ℝ ∞ (fun q : (ℝ × E) × E ↦ dVZ G q.1 q.2)
      (U ×ˢ univ) := by
  have hC : Qj ℝ ∞
      (fun q : (ℝ × E) × E ↦ cif G q.1) (U ×ˢ univ) :=
    (j3v G U hU hG hpos).comp
      contDiffOn_fst (fun _ hq ↦ hq.1)
  have hA : Qj ℝ ∞ (aGl G) U := by
    unfold aGl InnerProductSpace.continuousLinearMapOfBilin
    exact contDiffOn_const.clm_comp hG
  have hInv : Qj ℝ ∞ (fun z ↦ Ring.inverse (aGl G z)) U :=
    d3Z _ hA
      (fun z hz ↦ dkt (G z) (hpos z hz))
  have aLS : Qj ℝ ∞ (fun z ↦ fderiv ℝ G z (1, 0)) U :=
    (hG.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : E))))
  have zbh : Qj ℝ ∞ (fun z ↦
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ G z (1, 0))) U :=
    contDiffOn_const.clm_comp aLS
  have f15 := (hInv.clm_comp zbh).comp
    (contDiffOn_fst (s := U ×ˢ (univ : Set E))) (fun _ hq ↦ hq.1)
  exact (hC.clm_apply contDiffOn_snd).neg.sub
    ((contDiffOn_const (c := (1 / 2 : ℝ))).smul f15)
end PoincareMT.aaE.Variation.Frame
end
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem za9
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : T - s ^ 2 ∈ interior J)
    (v w u : Qa ℝ (Fin n)) :
    (F.metric (T - s ^ 2)).inner y
        ((F.connection (T - s ^ 2)).connection (oX x w) y
          (oX x v y)) (oX x u y) =
      ac9 F T x (s, extChartAt (𝓡 n) x y)
        (bly (ac9 F T x)
          (s, extChartAt (𝓡 n) x y) v w) u := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by
    simpa only [e, extChartAt_source] using hy
  have hz : (s, e y) ∈ aVU F T x := by
    refine ⟨cUd ht, e.map_source hy'⟩
  have hpos : ∀ z : Qa ℝ (Fin n), z ≠ 0 →
      0 < ac9 F T x (s, e y) z z := by
    intro z hz'
    exact drD F T x hz z hz'
  have hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (oX x v)) y :=
    ((aXO x v y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (oX x w)) y :=
    ((aXO x w y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (oX x u)) y :=
    ((aXO x u y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hK := D.djU hX hY hZ
  have ly5 := dbP hy v w
  have ly6 := dbP hy w u
  have zba := dbP hy u v
  rw [ly5, ly6, zba] at hK
  have h₁ := fpQ F T hy ht v w u
  have h₂ := fpQ F T hy ht w u v
  have h₃ := fpQ F T hy ht u v w
  have h₁' : fderiv ℝ (ac9 F T x) (s, e y) (0, v) w u =
      mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x w p) (oX x u p)) y
        (oX x v y) := by
    simpa only [aAB, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, e, g] using h₁
  have h₂' : fderiv ℝ (ac9 F T x) (s, e y) (0, w) u v =
      mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x v p)) y
        (oX x w y) := by
    simpa only [aAB, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, e, g] using h₂
  have h₃' : fderiv ℝ (ac9 F T x) (s, e y) (0, u) v w =
      mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
        (oX x u y) := by
    simpa only [aAB, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, e, g] using h₃
  have hK' : 2 * g.inner y (D.connection (oX x w) y (oX x v y))
      (oX x u y) =
      fderiv ℝ (ac9 F T x) (s, e y) (0, v) w u +
        fderiv ℝ (ac9 F T x) (s, e y) (0, w) u v -
        fderiv ℝ (ac9 F T x) (s, e y) (0, u) v w := by
    have hK0 : 2 * g.inner y (D.connection (oX x w) y (oX x v y))
        (oX x u y) =
        mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x w p) (oX x u p)) y
            (oX x v y) +
          mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x v p)) y
            (oX x w y) -
          mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
            (oX x u y) := by
      simpa [aO.aiR] using hK
    calc
      _ = mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x w p) (oX x u p)) y
            (oX x v y) +
          mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x v p)) y
            (oX x w y) -
          mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
            (oX x u y) := hK0
      _ = _ := by rw [← h₁', ← h₂', ← h₃']
  have hc := f2c (ac9 F T x)
    (s, e y) hpos v w u
  have hG : Qs ℝ (ac9 F T x) (s, e y) :=
    (((bhO F T x) _ hz).contDiffAt
      ((aTO F T x).mem_nhds hz)).differentiableAt (by simp)
  have hsym : ∀ᶠ q in 𝓝 (s, e y), ∀ v w,
      ac9 F T x q v w = ac9 F T x q w v := by
    filter_upwards [(aTO F T x).mem_nhds hz] with q hq
    exact eXr F T x hq
  have hsw := c1v (ac9 F T x) (s, e y) hG hsym (0, w) u v
  rw [hsw] at hK'
  rw [hc]
  dsimp only [g, D] at hK'
  linarith only [hK']
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u v
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {P : Type v} [Qd P] [Ql ℝ P]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qfG
    (p : M) (W : Set ℝ) (ρ : ℝ → ℝ) (B : ℝ → P →L[ℝ] E)
    (f : ℝ × P → M) (s : ℝ) (z : P)
    (hf : Qg (𝓘(ℝ, ℝ × P)) (𝓡 n) f (s, 0))
    (lC : ρ s ≠ 0 → s ∈ W ∧ f (s, 0) ∈ (chartAt E p).source) :
    (jV (n := n)
        (fun u : ℝ ↦ eeq p W ρ B f (s, u • z)) 0 : E) =
      @HAdd.hAdd E E E _
        (jV (n := n) (fun u : ℝ ↦ f (s, u • z)) 0)
        (aaf p (ρ s • B s z) (f (s, 0))) := by
  classical
  by_cases hzero : ρ s = 0
  · have heq : (fun u : ℝ ↦ eeq p W ρ B f (s, u • z)) =
        (fun u : ℝ ↦ f (s, u • z)) := by
      funext u
      exact iFy p W ρ B f (s, u • z) (Or.inl hzero)
    rw [heq, hzero]
    simp only [aaf, VectorField.mpullback, zero_smul, map_zero, add_zero]
  · let e := chartAt E p
    let β : ℝ → M := fun u ↦ f (s, u • z)
    have hβ0 : β 0 = f (s, 0) := by simp only [β, zero_smul]
    have u7 : Qv ℝ ∞ (fun u : ℝ ↦ (s, u • z)) :=
      contDiff_const.prodMk (contDiff_id.smul contDiff_const)
    have hf' : Qg (𝓘(ℝ, ℝ × P)) (𝓡 n) f (s, (0 : ℝ) • z) := by
      simpa only [zero_smul] using hf
    have hβ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) β 0 :=
      hf'.comp 0 (u7.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    have hsrc : β 0 ∈ e.source := hβ0.symm ▸ (lC hzero).2
    let a : E := ρ s • B s z
    let v : E := mfderiv (𝓡 n) (𝓡 n) e (β 0) (jV β 0)
    let k : ℝ → E := fun u ↦ e (β u) + u • a
    have hk0 : k 0 = e (β 0) := by simp only [k, zero_smul, add_zero]
    have hk : Qm k (v + a) 0 := by
      exact (bWa p β 0 hsrc hβ).add
        (by simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const a)
    have iJ : ∀ᶠ u in 𝓝 (0 : ℝ), β u ∈ e.source :=
      hβ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
    have heq : (fun u : ℝ ↦ eeq p W ρ B f (s, u • z)) =ᶠ[𝓝 0]
        (fun u ↦ e.symm (k u)) := by
      filter_upwards [iJ] with u hu
      change (if s ∈ W ∧ β u ∈ e.source then
        e.symm (e (β u) + ρ s • B s (u • z)) else β u) = e.symm (k u)
      rw [if_pos ⟨(lC hzero).1, hu⟩, map_smul, smul_comm (ρ s) u]
    have htarget : k 0 ∈ e.target := hk0.symm ▸ e.map_source hsrc
    have abx : (jV (n := n) (fun u ↦ e.symm (k u)) 0 : E) =
        mfderiv (𝓡 n) (𝓡 n) e.symm (k 0) (v + a) := by
      simpa only [acy, jV, mfderivWithin_univ] using
        ep9 p k Set.univ 0 _ uniqueDiffWithinAt_univ hk htarget
    rw [iDM heq, abx, hk0]
    have yQ := aUn p (v + a)
      (e (β 0)) (e.map_source hsrc)
    rw [e.left_inv hsrc] at yQ
    calc
      _ = aaf p (v + a) (β 0) := yQ.symm
      _ = _ := by
        have aMW := bms p (β 0) (jV β 0) hsrc
        have hadd := (mfderiv (𝓡 n) (𝓡 n) e (β 0)).inverse.map_add v a
        change aaf p (v + a) (β 0) =
          aaf p v (β 0) + aaf p a (β 0) at hadd
        change aaf p v (β 0) = jV β 0 at aMW
        rw [aMW] at hadd
        have hpoint : (aaf p a (β 0) : E) =
            aaf p a (f (s, 0)) :=
          congrArg (fun x ↦ (aaf p a x : E)) hβ0
        exact hadd.trans (congrArg (fun w : E ↦ @HAdd.hAdd E E E _
          (jV β 0) w) hpoint)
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
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [Qf (𝓡 n) ∞ M] in
theorem eXh {I C : Set ℝ} (hI : IsOpen I)
    (hIC : I ⊆ C) (α : ℝ → M) {s : ℝ} (hs : s ∈ I) :
    acy (n := n) α I s = acy (n := n) α C s := by
  unfold acy
  rw [mfderivWithin_of_mem_nhds (hI.mem_nhds hs),
    mfderivWithin_of_mem_nhds (mem_of_superset (hI.mem_nhds hs) hIC)]
def eXi {I C : Set ℝ} (hI : IsOpen I)
    (hIC : I ⊆ C) (α : ℝ → M)
    (E : agB C α (acy (n := n) α C)) :
    agB I α (acy (n := n) α I) where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY s hs := E.arY s (hIC hs)
  smooth := E.smooth
  agrees s hs := (E.agrees s (hIC hs)).trans
    (eXh hI hIC α hs).symm
theorem fQn {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) (s : ℝ) :
    ay9 F T x (s, extChartAt (𝓡 n) x y) =
      2 * s ^ 2 * (F.connection (T - s ^ 2)).aF y := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  simp only [ay9, (extChartAt (𝓡 n) x).left_inv hy']
theorem mih {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {α : ℝ → M} {x : M} {s : ℝ}
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    axb F T α s =
      ac9 F T x (s, extChartAt (𝓡 n) x (α s))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s) / 2 +
      ay9 F T x (s, extChartAt (𝓡 n) x (α s)) := by
  rw [a5H F T hx, fQn F T hx,
    deD hx hα]
  unfold axb
  ring
set_option maxHeartbeats 2000000 in
theorem gz0 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (aoS : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    (ko : Icc (T - iE) T ⊆ J) (hτ₂ : τ₂ ≤ iE)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    a2O (abF τ₁ τ₂) V.afZ
        (aME V) (s, 0) =
      derivWithin (cA7 V) (abF τ₁ τ₂) s -
        aUN F T V.ac1 (abF τ₁ τ₂)
          D.aNZ s (atq V s) := by
  let C := abF τ₁ τ₂
  let I := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)
  let α := V.ac1
  let H := fun z : ℝ × ℝ ↦ V.wJ z.1 z.2
  let x := α s
  let e := extChartAt (𝓡 n) x
  let z := fun a : ℝ × ℝ ↦ e (H a)
  let Ω := V.awH ∩ H ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  let q := fun r ↦ deriv (fun t ↦ z (t, 0)) r
  let w := fun r ↦ deriv (fun u ↦ z (r, u)) 0
  let qv := fun u ↦ deriv (fun r ↦ z (r, u)) s
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hΩ : IsOpen Ω := V.azM.continuousOn.isOpen_inter_preimage
    V.aKW (chartAt (Qa ℝ (Fin n)) x).open_source
  have hsΩ : (s, (0 : ℝ)) ∈ Ω :=
    ⟨V.aA2 ⟨hsC, hzero⟩, mem_chart_source _ _⟩
  have hH (a : ℝ × ℝ) (ha : a ∈ Ω) :
      Qg ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H a :=
    ((V.azM a ha.1).contMDiffAt (V.aKW.mem_nhds ha.1)).mdifferentiableAt
      (by simp)
  have hz : Qj ℝ ∞ z Ω := by
    have h := (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp
      (V.azM.mono inter_subset_left) (fun a ha ↦ by
        simpa only [extChartAt_source] using ha.2)
    apply ContMDiffOn.contDiffOn
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  obtain ⟨k, hqv, hw⟩ := gqW hΩ z hz hsΩ
  have hzd : Qs ℝ z (s, 0) :=
    ((hz (s, 0) hsΩ).contDiffAt (hΩ.mem_nhds hsΩ)).differentiableAt (by simp)
  have hzv : Qm (fun u ↦ z (s, u)) (w s) 0 :=
    ((bCn z hzd).differentiableAt).hasDerivAt
  have hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) α s :=
    (hH (s, 0) hsΩ).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
  have ht := eyZ ko p.nonnegative p.ordered hτ₂ hs
  have hdom : (s, e (α s)) ∈ aVU F T x := by
    refine ⟨cUd ht, e.map_source ?_⟩
    simpa only [e, extChartAt_source] using hx
  have hG := bPA (aTO F T x) _
    (bhO F T x) hdom
  have hV := bPA (aTO F T x) _
    (cKA F T aoS x) hdom
  have hsym (v v' : Qa ℝ (Fin n)) :
    ac9 F T x (s, z (s, 0)) v v' =
        ac9 F T x (s, z (s, 0)) v' v := by
    change ac9 F T x (s, extChartAt (𝓡 n) x (α s)) v v' =
      ac9 F T x (s, extChartAt (𝓡 n) x (α s)) v' v
    rw [a5H F T hx, a5H F T hx]
    exact (F.metric (T - s ^ 2)).symm _ _ _
  have z8 := j1T (fun y ↦ ac9 F T x (s, y))
    (fun y ↦ ay9 F T x (s, y)) _ _ hG hV hzv hqv hsym
  have b0m : ∀ᶠ u in 𝓝 (0 : ℝ), (s, u) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have dbQ := z8.congr_of_eventuallyEq (show
      (fun u ↦ aME V (s, u)) =ᶠ[𝓝 (0 : ℝ)] _ from by
    filter_upwards [b0m] with u hu
    exact mih F T hu.2
      ((hH (s, u) hu).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)))
  have mij := czC isOpen_Ioo (aME V)
    (b6e aoS V) hsC hzero
  have iEm := mij.unique dbQ
  change a2O C V.afZ (aME V) (s, 0) = _
    at iEm
  let E := eXi isOpen_Ioo Ioo_subset_Icc_self α D.aNZ
  have hB := mh7 F T isOpen_Ioo E hs hx hα ht hw
  have iEn (r : ℝ) (hr : (r, (0 : ℝ)) ∈ Ω) :
      oX x (w r) (α r) = atq V r :=
    deD hr.2
      ((hH (r, 0) hr).comp 0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  have dCw : ∀ᶠ r in 𝓝 s, (r, (0 : ℝ)) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have hB' := hB.congr_of_eventuallyEq (show cA7 V =ᶠ[𝓝 s] _ from by
    filter_upwards [dCw, isOpen_Ioo.mem_nhds hs] with r hr hrI
    rw [E.agrees r hrI, iEn r hr,
      eXh isOpen_Ioo Ioo_subset_Icc_self α hrI]
    rfl)
  have iEo := hB'.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hsC)
  have hR (W : Qe (𝓡 n) (α s)) :
      aUN F T α I E s W =
        aUN F T α C D.aNZ s W := by
    unfold aUN ajM E eXi
    rw [eXh isOpen_Ioo Ioo_subset_Icc_self α hs]
    rfl
  have aQh := f1l F T aoS hx ht (w s)
  change a2O C V.afZ (aME V) (s, 0) =
    derivWithin (cA7 V) C s -
      aUN F T α C D.aNZ s (atq V s)
  change derivWithin (cA7 V) C s = _ at iEo
  rw [iEm, iEo, ← hR]
  unfold aUN cJL
  rw [← iEn s hsΩ, ← aQh]
  dsimp only [q, w, qv, α, z, H, e, I, aqx.ac1, Function.comp_def]
  ring
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem drx {γ δ : ℝ → M} {I : Set ℝ}
    (h : Set.EqOn γ δ I) {s : ℝ} (hs : s ∈ I) :
    acy (n := n) γ I s = acy (n := n) δ I s := by
  unfold acy
  rw [mfderivWithin_congr_of_mem h hs]
  rfl
def dGh {C : Set ℝ} {α β : ℝ → M}
    {Y : ∀ s, Qe (𝓡 n) (α s)} {Z : ∀ s, Qe (𝓡 n) (β s)}
    (aak : EqOn α β C) (aaL : ∀ s ∈ C, Y s = Z s)
    (E : agB C α Y) :
    agB C β Z where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY s hs := by
    rw [← aak hs]
    exact E.arY s hs
  smooth := E.smooth
  agrees s hs := by
    rw [← aak hs, E.agrees s hs]
    exact aaL s hs
theorem gMl {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α β : ℝ → M}
    {Y : ∀ s, Qe (𝓡 n) (α s)} {Z : ∀ s, Qe (𝓡 n) (β s)}
    (aak : EqOn α β C) (aaL : ∀ s ∈ C, Y s = Z s)
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C) :
    ajM F time α Y C E s =
      ajM F time β Z C (dGh aak aaL E) s := by
  simp only [ajM, dGh]
  rw [aak hs, drx aak hs]
theorem f1u {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α β : ℝ → M}
    {Y : ∀ s, Qe (𝓡 n) (α s)} {Z : ∀ s, Qe (𝓡 n) (β s)}
    (aak : EqOn α β C) (aaL : ∀ s ∈ C, Y s = Z s)
    (E₁ : agB C α Y)
    (E₂ : agB C β Z) {s : ℝ} (hs : s ∈ C)
    (hC : Qt ℝ C s)
    (hβ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) β s) :
    ajM F time α Y C E₁ s =
      ajM F time β Z C E₂ s := by
  rw [gMl F time aak aaL E₁ hs]
  exact dp5 F time
    (dGh aak aaL E₁) E₂ hs hC hβ
theorem iEq {J C : Set ℝ}
    (F : bY n M J) (T : ℝ) {α β : ℝ → M}
    (aak : EqOn α β C)
    (E₁ : agB C α (acy (n := n) α C))
    (E₂ : agB C β (acy (n := n) β C))
    {s : ℝ} (hs : s ∈ C) (hC : Qt ℝ C s)
    (hβ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) β s)
    (W : Qe (𝓡 n) (α s)) :
    aUN F T α C E₁ s W = aUN F T β C E₂ s W := by
  have hpb := f1u F (fun r ↦ T - r ^ 2) aak
    (fun r hr ↦ drx aak hr) E₁ E₂ hs hC hβ
  unfold aUN cJL
  rw [hpb, aak hs, drx aak hs]
theorem mjC {C D : Set ℝ} (α : ℝ → M) {s : ℝ}
    (hC : Qt ℝ C s) (hD : Qt ℝ D s)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    acy (n := n) α C s = acy (n := n) α D s := by
  unfold acy
  rw [mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα,
    mfderivWithin_eq_mfderiv hD.uniqueMDiffWithinAt hα]
theorem f1s {J C D : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α : ℝ → M}
    {Y : ∀ s, Qe (𝓡 n) (α s)} (hDC : D ⊆ C)
    (E : agB C α Y) {s : ℝ}
    (hC : Qt ℝ C s) (hD : Qt ℝ D s)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E s =
      ajM F time α Y D (deE hDC E) s := by
  unfold ajM deE
  rw [mjC α hC hD hα]
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local instance afsA : Qd
    (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance afsB : Ql ℝ
    (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance afsC : Qd
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsD : Ql ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem zaT {J C : Set ℝ}
    (F : bY n M J) (T : ℝ) {α : ℝ → M}
    {Y : ∀ s, Qe (𝓡 n) (α s)}
    (E : agB C α Y) {y : M} {s : ℝ}
    (hE : (s, y) ∈ E.domain) (ht : T - s ^ 2 ∈ interior J) :
    Qw ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M => (F.metric (T - z.1 ^ 2)).inner z.2
        (E.extension z.1 z.2) (E.extension z.1 z.2)) (s, y) := by
  have hmap : Qw ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : ℝ × M => (T - z.1 ^ 2, z.2)) (s, y) :=
    (contMDiffAt_const.sub (contMDiffAt_fst.pow 2)).prodMk contMDiffAt_snd
  have d7 := ((F.smooth (T - s ^ 2, y) ⟨interior_subset ht, mem_univ y⟩).contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem)).comp (s, y) hmap
  have aaL := (E.smooth (s, y) hE).contMDiffAt (E.acq.mem_nhds hE)
  have h : Qw ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × M => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.2
        ((F.metric (T - z.1 ^ 2)).inner z.2
          (E.extension z.1 z.2) (E.extension z.1 z.2))) (s, y) := by
    exact ContMDiffAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
      d7 aaL aaL
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
private theorem zaU {J C : Set ℝ}
    (F : bY n M J) (T : ℝ) {α : ℝ → M}
    {Y : ∀ s, Qe (𝓡 n) (α s)}
    (E : agB C α Y) {y : M} {s : ℝ}
    (hE : (s, y) ∈ E.domain) (ht : T - s ^ 2 ∈ interior J) :
    Qm (fun r => (F.metric (T - r ^ 2)).inner y
        (E.extension r y) (E.extension r y))
      (4 * s * (F.connection (T - s ^ 2)).e4 y (E.extension s y) (E.extension s y) +
        2 * (F.metric (T - s ^ 2)).inner y
          (deriv (fun r => E.extension r y) s) (E.extension s y)) s := by
  let : Qd (Qe (𝓡 n) y) :=
    inferInstanceAs (Qd (Qa ℝ (Fin n)))
  let : Ql ℝ (Qe (𝓡 n) y) :=
    inferInstanceAs (Ql ℝ (Qa ℝ (Fin n)))
  let e := trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) y
  let v := fun r => e.continuousLinearMapAt ℝ y (E.extension r y)
  let a := e.continuousLinearMapAt ℝ y (deriv (fun r => E.extension r y) s)
  let G := fun r => ac9 F T y (r, extChartAt (𝓡 n) y y)
  have hy : y ∈ (chartAt (Qa ℝ (Fin n)) y).source := mem_chart_source _ y
  have hv : Qm v a s := (e.continuousLinearMapAt ℝ y).hasFDerivAt.comp_hasDerivAt s
    (dVR E hE).hasDerivAt
  have hdom : (s, extChartAt (𝓡 n) y y) ∈ aVU F T y :=
    ⟨cUd ht, mem_extChartAt_target y⟩
  have cth := (((bhO F T y) _ hdom).contDiffAt
    ((aTO F T y).mem_nhds hdom)).differentiableAt (by simp)
  have hG : Qs ℝ G s := cth.comp
    (f := fun r : ℝ => (r, extChartAt (𝓡 n) y y)) s
    (differentiableAt_id.prodMk (differentiableAt_const _))
  have heq (r : ℝ) : oX y (v r) y = E.extension r y :=
    e.symmL_continuousLinearMapAt hy _
  have hea : oX y a y = deriv (fun r => E.extension r y) s :=
    e.symmL_continuousLinearMapAt hy _
  have nT := (hG.hasDerivAt.clm_apply (hasDerivAt_const s (v s))).clm_apply
    (hasDerivAt_const s (v s))
  have d7 := gMc F T hy ht (v s) (v s)
  have hdG : deriv G s (v s) (v s) =
      4 * s * (F.connection (T - s ^ 2)).e4 y (E.extension s y) (E.extension s y) := by
    simpa only [map_zero, add_zero, heq] using nT.unique d7
  have h := (hG.hasDerivAt.clm_apply hv).clm_apply hv
  have h' : Qm (fun r => (F.metric (T - r ^ 2)).inner y
      (E.extension r y) (E.extension r y))
      ((F.metric (T - s ^ 2)).inner y (E.extension s y)
          (deriv (fun r => E.extension r y) s) +
        (F.metric (T - s ^ 2)).inner y (deriv (fun r => E.extension r y) s)
          (E.extension s y) +
        4 * s * (F.connection (T - s ^ 2)).e4 y (E.extension s y) (E.extension s y)) s := by
    simpa only [add_apply, hdG, G, a5H F T hy, heq, hea,
      add_assoc, add_comm, add_left_comm]
      using h
  apply h'.congr_deriv
  rw [(F.metric (T - s ^ 2)).symm y (E.extension s y)
    (deriv (fun r => E.extension r y) s)]
  ring
theorem zaV {J C : Set ℝ} (F : bY n M J) (T : ℝ)
    {α : ℝ → M}
    (E : agB C α (acy (n := n) α C))
    {s : ℝ} (hs : s ∈ interior C)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (ht : T - s ^ 2 ∈ interior J) :
    Qm (fun r => (F.metric (T - r ^ 2)).inner (α r)
        (acy (n := n) α C r) (acy (n := n) α C r))
      (2 * (F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r => T - r ^ 2) α
            (acy (n := n) α C) C E s) (acy (n := n) α C s) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α C s) (acy (n := n) α C s)) s := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let A := acy (n := n) α C s
  have hsC : s ∈ C := interior_subset hs
  have hC : C ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
  have abx : jV (n := n) α s = A := by
    simp only [A, acy, jV, mfderivWithin_of_mem_nhds hC]
  have oD : mvfderiv (𝓡 n)
      (fun y => g.inner y (E.extension s y) (E.extension s y)) (α s) A =
      2 * g.inner (α s) (D.connection (E.extension s) (α s) A) (E.extension s (α s)) := by
    let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hEs := (deA E (E.arY s hsC)).mdifferentiableAt
      (by simp)
    have h := D.a7t.mvfderiv_inner_eq
      (FiberBundle.extend (Qa ℝ (Fin n)) A) hEs hEs
    change mvfderiv (𝓡 n)
        (fun y => g.inner y (E.extension s y) (E.extension s y)) (α s)
          (FiberBundle.extend (Qa ℝ (Fin n)) A (α s)) =
      g.inner (α s) (D.connection (E.extension s) (α s)
          (FiberBundle.extend (Qa ℝ (Fin n)) A (α s))) (E.extension s (α s)) +
        g.inner (α s) (E.extension s (α s))
          (D.connection (E.extension s) (α s)
            (FiberBundle.extend (Qa ℝ (Fin n)) A (α s))) at h
    simp only [FiberBundle.extend_apply_self] at h
    rw [g.symm (α s) (E.extension s (α s)) (D.connection (E.extension s) (α s) A)] at h
    linarith only [h]
  have htime := zaU F T E (E.arY s hsC) ht
  have h := f1p _
    ((zaT F T E (E.arY s hsC) ht).mdifferentiableAt
      (by simp)) hα
  rw [htime.deriv, abx, oD, E.agrees s hsC] at h
  have h' := h.congr_of_eventuallyEq (show (fun r => (F.metric (T - r ^ 2)).inner (α r)
      (acy (n := n) α C r) (acy (n := n) α C r)) =ᶠ[𝓝 s]
        (fun r => (F.metric (T - r ^ 2)).inner (α r)
          (E.extension r (α r)) (E.extension r (α r))) from by
    filter_upwards [hC] with r hr
    rw [E.agrees r hr])
  apply h'.congr_deriv
  simp only [ajM, map_add, add_apply, g, D, A]
  ring
theorem zaW {J C : Set ℝ}
    (F : bY n M J) (T : ℝ) {α : ℝ → M}
    (E : agB C α (acy (n := n) α C))
    {s : ℝ} (hs : s ∈ interior C)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (ht : T - s ^ 2 ∈ interior J)
    (atM : aTN F T α C E s) :
    Qm (fun r => (F.metric (T - r ^ 2)).inner (α r)
        (acy (n := n) α C r) (acy (n := n) α C r))
      (-4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α C s) (acy (n := n) α C s) +
        4 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF (α s)
          (acy (n := n) α C s)) s := by
  have h := zaV F T E hs hα ht
  have hE := atM (acy (n := n) α C s)
  unfold aUN cJL at hE
  exact h.congr_deriv (by linarith only [hE])
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.aaE.Variation.Geometry
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zaM (D : aO g) (x : M)
    (A : TangentSpace (𝓡 2) x) (s : ℝ) {c : ℝ} (hc : c ≠ 0)
    (e : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    c ^ 2 * (∑ i, (g.inner x ((1 / c - s * (s / c) * D.aF x) • e i)
        ((1 / c - s * (s / c) * D.aF x) • e i) +
      D.jW x ((s / c) • e i) A A ((s / c) • e i) +
      2 * s ^ 2 * D.k8 D.aF x ((s / c) • e i) ((s / c) • e i) -
      4 * s * aOD D x ((s / c) • e i) A ((s / c) • e i) +
      2 * s * aOD D x A ((s / c) • e i) ((s / c) • e i))) =
      2 - 4 * s ^ 2 * D.aF x +
        2 * s ^ 4 * (D.laplacian D.aF x + D.aF x ^ 2) -
        s ^ 2 * D.e4 x A A := by
  rw [D.yVy x A s (s / c) (1 / c) e]
  field_simp [hc] <;> ring
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.oz
open aaE.Variation.Geometry
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  [Qk M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qp M]
theorem zaP (K : oz 2 M)
    {C : Set ℝ} {α : ℝ → M} {s : ℝ} (hs : s ∈ interior C) (hs0 : s ≠ 0)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 2) α s) :
    Qm (fun r => (K.flow.connection (-(r ^ 2))).aF (α r))
      (-2 * s * ((K.flow.connection (-(s ^ 2))).laplacian
        (K.flow.connection (-(s ^ 2))).aF (α s) +
          (K.flow.connection (-(s ^ 2))).aF (α s) ^ 2) +
        mvfderiv (𝓡 2) (K.flow.connection (-(s ^ 2))).aF (α s)
          (acy (n := 2) α C s)) s := by
  simpa only [acy, jV,
    mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)] using
    K.zaX hs0 hα
theorem zaQ (K : oz 2 M)
    {C : Set ℝ} {α : ℝ → M}
    (E : agB C α (acy (n := 2) α C))
    {s : ℝ} (hs : s ∈ interior C) (hs0 : s ≠ 0)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 2) α s)
    (atM : aTN K.flow 0 α C E s) :
    Qm (fun r => (K.flow.metric (-(r ^ 2))).inner (α r)
        (acy (n := 2) α C r) (acy (n := 2) α C r))
      (-4 * s * (K.flow.connection (-(s ^ 2))).e4 (α s)
          (acy (n := 2) α C s) (acy (n := 2) α C s) +
        4 * s ^ 2 * mvfderiv (𝓡 2) (K.flow.connection (-(s ^ 2))).aF (α s)
          (acy (n := 2) α C s)) s := by
  have ht : (0 : ℝ) - s ^ 2 ∈ interior (Iic (0 : ℝ)) := by
    rw [interior_Iic]
    change (0 : ℝ) - s ^ 2 < 0
    rw [zero_sub]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hs0)
  have h := zaW K.flow 0 E hs hα ht atM
  simp_rw [zero_sub] at h
  apply h.congr_deriv
  have m5 := congrArg (fun t : ℝ => (K.flow.connection t).e4 (α s)
    (acy (n := 2) α C s) (acy (n := 2) α C s))
      (zero_sub (s ^ 2))
  have hR := congrArg (fun t : ℝ =>
    mvfderiv (𝓡 2) (K.flow.connection t).aF (α s)
      (acy (n := 2) α C s)) (zero_sub (s ^ 2))
  rw [m5, hR]
end PoincareMT.oz
end
end
section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.aaE.Variation.Geometry
variable {E : Type*} [Qd E] [Ql ℝ E]
local instance afrY : Qd (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrZ : Ql ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afr0 : Qd (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afr1 : Ql ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afr2 : Qd (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afr3 : Ql ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance afr4 : Qd (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afr5 : Ql ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
theorem miq (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (q : ℝ → E) {W Z : ℝ → E} {u : ℝ} (h : W =ᶠ[𝓝 u] Z) :
    cKB Γ q W u =
      cKB Γ q Z u := by
  simp only [cKB, h.deriv_eq, h.eq_of_nhds]
theorem iEr
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q W : ℝ × ℝ → E)
    {p : ℝ × ℝ} (hq : Qs ℝ q p) (hW : Qs ℝ W p) :
    cKB (fun x ↦ Γ (p.1, x))
        (fun u ↦ q (p.1, u)) (fun u ↦ W (p.1, u)) p.2 =
      a71 Γ q W p := by
  simp only [cKB,
    (bCn q hq).deriv,
    (bCn W hW).deriv, Prod.mk.eta,
    a71, apJ]
theorem qbW
    {Ω : Set (ℝ × ℝ)} {O : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q W : ℝ × ℝ → E)
    (hΓ : Qj ℝ ∞ Γ O) (hq : Qj ℝ ∞ q Ω)
    (hW : Qj ℝ ∞ W Ω) (hmap : MapsTo (fun p ↦ (p.1, q p)) Ω O)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    cKB (fun x ↦ Γ (p.1, x)) (fun u ↦ q (p.1, u))
        (cKB (fun x ↦ Γ (p.1, x))
          (fun u ↦ q (p.1, u)) (fun u ↦ W (p.1, u))) p.2 =
      a71 Γ q (a71 Γ q W) p := by
  have heq : cKB (fun x ↦ Γ (p.1, x))
      (fun u ↦ q (p.1, u)) (fun u ↦ W (p.1, u)) =ᶠ[𝓝 p.2]
        (fun u ↦ a71 Γ q W (p.1, u)) := by
    have iJ := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hp)
    filter_upwards [iJ] with u hu
    exact iEr Γ q W
      (((hq (p.1, u) hu).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp))
      (((hW (p.1, u) hu).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp))
  rw [miq _ _ heq]
  exact iEr Γ q _
    (((hq p hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp))
    ((((j1j hΩ Γ q W hΓ hq hW hmap) p hp).contDiffAt
      (hΩ.mem_nhds hp)).differentiableAt (by simp))
def be2 (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (z : ℝ × E) (u v w : E) : E :=
  fderiv ℝ Γ z (0, u) v w - fderiv ℝ Γ z (0, v) u w +
    Γ z u (Γ z v w) - Γ z v (Γ z u w)
def dCt (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (P : ℝ × E → ℝ) (q : ℝ × ℝ → E) (p : ℝ × ℝ) : ℝ :=
  G (p.1, q p) (aue q p) (aue q p) / 2 + P (p.1, q p)
set_option maxHeartbeats 2200000 in
theorem qbX
    {Ω : Set (ℝ × ℝ)} {O : Set (ℝ × E)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (P : ℝ × E → ℝ)
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q : ℝ × ℝ → E)
    (hG : ContDiffOn ℝ ∞ G O) (hP : ContDiffOn ℝ ∞ P O)
    (hΓ : ContDiffOn ℝ ∞ Γ O) (hq : ContDiffOn ℝ ∞ q Ω)
    (hmap : MapsTo (fun p ↦ (p.1, q p)) Ω O)
    (hsym : ∀ z ∈ O, ∀ v w : E, G z v w = G z w v)
    (lV : ∀ z ∈ O, ∀ y v w : E,
      fderiv ℝ (fun x ↦ G (z.1, x)) z.2 y v w =
        G z (Γ z y v) w + G z v (Γ z y w))
    (bl7 : ∀ z ∈ O, ∀ v w : E, Γ z v w = Γ z w v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let z := (p.1, q p)
    let A := aue q p
    let Y := apJ q p
    let Z := a71 Γ q (apJ q) p
    let DY := bcu Γ q (apJ q) p
    let DZ := bcu Γ q (a71 Γ q (apJ q)) p
    let P₀ := fun x ↦ P (p.1, x)
    HasDerivAt (fun u ↦ deriv (fun v ↦ dCt G P q (p.1, v)) u)
      (G z DZ A + G z (be2 Γ z Y A Y) A -
        G z (fderiv ℝ Γ z (1, 0) Y Y) A + G z DY DY +
        (fderiv ℝ (fderiv ℝ P₀) (q p) Y Y - fderiv ℝ P₀ (q p) (Γ z Y Y)) +
        fderiv ℝ P₀ (q p) Z) p.2 := by
  let I := (fun u : ℝ ↦ (p.1, u)) ⁻¹' Ω
  let U := (fun x : E ↦ (p.1, x)) ⁻¹' O
  let A := aue q
  let Y := apJ q
  have hI : IsOpen I := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hU : IsOpen U := hO.preimage (continuous_const.prodMk continuous_id)
  have hpI : p.2 ∈ I := by simpa only [I, mem_preimage, Prod.mk.eta] using hp
  have hA : ContDiffOn ℝ ∞ A Ω := b48 hΩ q hq
  have hY : ContDiffOn ℝ ∞ Y Ω := b5a hΩ q hq
  have sO : MapsTo (fun u : ℝ ↦ (p.1, u)) I Ω := fun _ h ↦ h
  have htarget : MapsTo (fun x : E ↦ (p.1, x)) U O := fun _ h ↦ h
  have hqs : ContDiffOn ℝ ∞ (fun u ↦ q (p.1, u)) I :=
    hq.comp (contDiffOn_const.prodMk contDiffOn_id) sO
  have hAs : ContDiffOn ℝ ∞ (fun u ↦ A (p.1, u)) I :=
    hA.comp (contDiffOn_const.prodMk contDiffOn_id) sO
  have zay : MapsTo (fun u ↦ q (p.1, u)) I U := fun u hu ↦ hmap hu
  have nT := qbR hI hU
    (fun x ↦ G (p.1, x)) (fun x ↦ P (p.1, x)) (fun x ↦ Γ (p.1, x))
    (fun u ↦ q (p.1, u)) (fun u ↦ A (p.1, u))
    (hG.comp (contDiffOn_const.prodMk contDiffOn_id) htarget)
    (hP.comp (contDiffOn_const.prodMk contDiffOn_id) htarget)
    (hΓ.comp (contDiffOn_const.prodMk contDiffOn_id) htarget) hqs hAs zay
    (fun x hx ↦ hsym (p.1, x) hx) (fun x hx ↦ lV (p.1, x) hx) hpI
  have hqp := ((hq p hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hAp := ((hA p hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hYp := ((hY p hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have fO := iEr Γ q A hqp hAp
  have kJ := qbW hΩ Γ q A hΓ hq hA hmap hp
  have hy : deriv (fun u ↦ q (p.1, u)) =ᶠ[𝓝 p.2] (fun u ↦ Y (p.1, u)) := by
    have iJ := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hp)
    filter_upwards [iJ] with u hu
    exact (bCn q
      (((hq (p.1, u) hu).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp))).deriv
  have hZ := (miq (fun x ↦ Γ (p.1, x))
    (fun u ↦ q (p.1, u)) hy).trans (iEr Γ q Y hqp hYp)
  rw [fO, kJ, hZ, hy.eq_of_nhds] at nT
  have zaz := miv Γ q ((hq p hp).contDiffAt (hΩ.mem_nhds hp))
    (bl7 _ (hmap hp))
  have hcomm := qbO hΩ Γ q hq
    (fun r hr ↦ bl7 _ (hmap hr)) hp
    (((hΓ _ (hmap hp)).contDiffAt (hO.mem_nhds (hmap hp))).differentiableAt (by simp))
  dsimp only [A] at nT
  rw [zaz, hcomm] at nT
  convert nT using 1 <;> try rfl
  simp only [map_add, map_sub, add_apply, sub_apply, be2, Prod.mk.eta]
  ring
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
noncomputable def mj6 (p : M) (γ : ℝ → M)
    (Y : ∀ s, Qe (𝓡 n) (γ s)) (v : ℝ → V)
    (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U)
    (hv : Qj ℝ ∞ v U)
    (hq : ∀ s ∈ K, γ s ∈ (chartAt V p).source)
    (heq : ∀ s ∈ K, aaf p (v s) (γ s) = Y s) :
    agB K γ Y where
  extension := fun s ↦ aaf p (v s)
  domain := U ×ˢ (chartAt V p).source
  acq := hU.prod (chartAt V p).open_source
  arY := fun s hs ↦ ⟨hKU hs, hq s hs⟩
  smooth := dy6 p v U hv
  agrees := heq
set_option backward.isDefEq.respectTransparency false in
theorem qev {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (p : M) (γ : ℝ → M)
    (Y : ∀ s, Qe (𝓡 n) (γ s)) (v : ℝ → V)
    (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U)
    (hv : Qj ℝ ∞ v U)
    (hq : ∀ s ∈ K, γ s ∈ (chartAt V p).source)
    (heq : ∀ s ∈ K, aaf p (v s) (γ s) = Y s)
    (s : ℝ) (w : V) (hdv : Qm v w s) :
    ajM F time γ Y K
      (mj6 p γ Y v U K hU hKU hv hq heq) s =
      aaf p w (γ s) +
        (F.connection (time s)).connection (aaf p (v s)) (γ s)
          (acy (n := n) γ K s) := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨(F.metric (time s)).toRiemannianMetric⟩
  let L : V →L[ℝ] Qe (𝓡 n) (γ s) :=
    (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s)).inverse
  have hd : Qm (fun r ↦ L (v r)) (L w) s := by
    simpa only [zero_apply, zero_add] using (hasDerivAt_const s L).clm_apply hdv
  exact congrArg (· + (F.connection (time s)).connection
    (aaf p (v s)) (γ s) (acy (n := n) γ K s)) hd.deriv
theorem mj7 {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (p : M) (γ : ℝ → M)
    (Y : ∀ s, Qe (𝓡 n) (γ s)) (I U : Set ℝ)
    (E : agB I γ Y)
    (s : ℝ) (hs : s ∈ I) (hU : IsOpen U) (hsU : s ∈ U)
    (hI : Qt ℝ I s)
    (hγ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (v : ℝ → V) (hv : Qj ℝ ∞ v U)
    (hq : ∀ r ∈ I ∩ U, γ r ∈ (chartAt V p).source)
    (heq : ∀ r ∈ I ∩ U, aaf p (v r) (γ r) = Y r)
    (w : V) (hdv : Qm v w s) :
    ajM F time γ Y I E s =
      aaf p w (γ s) +
        (F.connection (time s)).connection (aaf p (v s)) (γ s)
          (acy (n := n) γ I s) := by
  let K := I ∩ U
  let E' : agB K γ Y := {
    extension := E.extension
    domain := E.domain
    acq := E.acq
    arY := fun r hr ↦ E.arY r hr.1
    smooth := E.smooth
    agrees := fun r hr ↦ E.agrees r hr.1
  }
  have hK : Qt ℝ K s := hI.inter (hU.mem_nhds hsU)
  have abx : acy (n := n) γ I s = acy (n := n) γ K s := by
    unfold acy
    rw [mfderivWithin_eq_mfderiv hI.uniqueMDiffWithinAt hγ,
      mfderivWithin_eq_mfderiv hK.uniqueMDiffWithinAt hγ]
  have arT : ajM F time γ Y I E s =
      ajM F time γ Y K E' s := by
    unfold ajM
    rw [abx]
  rw [arT, dp5 F time γ Y K E'
    (mj6 p γ Y v U K hU Set.inter_subset_right hv hq heq)
      s ⟨hs, hsU⟩ hK hγ,
    qev F time p γ Y v U K hU Set.inter_subset_right
      hv hq heq s w hdv, ← abx]
theorem qew {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (p : M) (γ : ℝ → M)
    (Y : ∀ s, Qe (𝓡 n) (γ s)) (I U : Set ℝ)
    (E : agB I γ Y)
    (s : ℝ) (hs : s ∈ I) (hU : IsOpen U) (hsU : s ∈ U)
    (hI : Qt ℝ I s)
    (hγ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (v : ℝ → V) (hv : Qj ℝ ∞ v U)
    (hq : ∀ r ∈ I ∩ U, γ r ∈ (chartAt V p).source)
    (heq : ∀ r ∈ I ∩ U, aaf p (v r) (γ r) = Y r)
    (w : V) (hdv : Qm v w s) (hzero : v s = 0) :
    ajM F time γ Y I E s = aaf p w (γ s) := by
  rw [mj7 F time p γ Y I U E s hs hU hsU
    hI hγ v hv hq heq w hdv, hzero]
  have aaL : aaf (n := n) p 0 = 0 := by
    funext x
    exact (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) x).inverse.map_zero
  rw [aaL, (F.connection (time s)).connection.zero]
  exact add_zero _
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem fIP {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point)
    (V W : Qe (𝓡 n) q.1) :
    G.metric.inner q
      (G.connection.connection G.charts.ajt q (G.charts.horizontal q V))
      (G.charts.horizontal q W) = -(F.connection q.2).e4 q.1 V W := by
  let := G.charts.chartedSpace
  let C := G.charts
  let E := Qa ℝ (Fin n)
  let p := q.1
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hp
  have hvalue (Z : Qe (𝓡 n) p) :
      PoincareMT.aaE.Variation.Geometry.aaf p (L Z) p = Z := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p).IsInvertible := ⟨L, rfl⟩
    exact hi.inverse_apply_self Z
  let X := PoincareMT.aaE.Variation.Geometry.aaf p (L V)
  let Y := PoincareMT.aaE.Variation.Geometry.aaf p (L W)
  let A := C.aHO p (L V) 0
  let B := C.aHO p (L W) 0
  let T := C.ajt
  have hAq : A q = C.horizontal q V := by
    dsimp only [A, aJa.aHO]
    rw [zero_smul, add_zero]
    exact congrArg (C.horizontal q) (hvalue V)
  have hBq : B q = C.horizontal q W := by
    dsimp only [B, aJa.aHO]
    rw [zero_smul, add_zero]
    exact congrArg (C.horizontal q) (hvalue W)
  have j4u : C.aHO p 0 1 = T := by
    funext z
    simp [aJa.aHO, PoincareMT.aaE.Variation.Geometry.aaf,
      VectorField.mpullback, aJa.horizontal, T]
  have hU : IsOpen {z : C.Point | z.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage C.bT9.continuous
  have hA := (C.c9p p (L V) 0).contMDiffAt (hU.mem_nhds hp)
  have hB := (C.c9p p (L W) 0).contMDiffAt (hU.mem_nhds hp)
  have hT := C.b1a q
  have zoQ : VectorField.mlieBracket (𝓡 (n + 1)) A T q = 0 := by
    rw [← j4u]
    exact C.eyO p (L V) 0 0 1 q hp
  have zoR : VectorField.mlieBracket (𝓡 (n + 1)) T B q = 0 := by
    rw [← j4u]
    exact C.eyO p 0 (L W) 1 0 q hp
  have zoS : VectorField.mlieBracket (𝓡 (n + 1)) B A q = 0 :=
    C.eyO p (L W) (L V) 0 0 q hp
  have hAT (z : C.Point) : G.metric.inner z (A z) (T z) = 0 := by
    rw [G.dGd]
    change (C.split z (C.aHO p (L V) 0 z)).2 = 0
    rw [C.bor]
  have hTB (z : C.Point) : G.metric.inner z (T z) (B z) = 0 := by
    rw [G.metric.symm, G.dGd]
    change (C.split z (C.aHO p (L W) 0 z)).2 = 0
    rw [C.bor]
  let f : M × ℝ → ℝ := fun z => (F.metric z.2).inner z.1 (Y z.1) (X z.1)
  have hpair (z : C.Point) : G.metric.inner z (B z) (A z) = f (z.1, (z.2 : ℝ)) := by
    simp [A, B, aJa.aHO, G.iDU, f, X, Y, C]
  have hX : Qw (𝓡 n) (𝓡 n).tangent ∞ (T% X) p :=
    (PoincareMT.aaE.Variation.Geometry.biP p (L V)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hp)
  have hY : Qw (𝓡 n) (𝓡 n).tangent ∞ (T% Y) p :=
    (PoincareMT.aaE.Variation.Geometry.biP p (L W)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hp)
  have ht := q.2.property
  have hm := F.smooth.contMDiffAt
    (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (univ_mem : univ ∈ 𝓝 p))
  have hswap : Qw ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun z : M × ℝ => (z.2, z.1)) (p, (q.2 : ℝ)) :=
    contMDiffAt_snd.prodMk contMDiffAt_fst
  have hf : Qg ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      f (p, (q.2 : ℝ)) := by
    have zoT : Qw ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : M × ℝ => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.1 (f z))
        (p, (q.2 : ℝ)) :=
      (hm.comp (p, (q.2 : ℝ)) hswap).clm_bundle_apply₂
        (hY.comp (p, (q.2 : ℝ)) contMDiffAt_fst)
        (hX.comp (p, (q.2 : ℝ)) contMDiffAt_fst)
    have hscalar := (Bundle.contMDiffAt_totalSpace.mp zoT).2
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hscalar.mdifferentiableAt (by simp)
  have an1 := (F.equation q.2 (Ioo_subset_Icc_self ht) p (Y p) (X p)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have hderiv : mvfderiv (𝓡 (n + 1)) (fun z => G.metric.inner z (B z) (A z))
      q (T q) = -2 * (F.connection q.2).e4 q.1 V W := by
    simp_rw [hpair]
    rw [C.zoU f q hf]
    change deriv (fun t => (F.metric t).inner p (Y p) (X p)) q.2 = _
    rw [an1.deriv]
    change -2 * (F.connection q.2).e4 p
      (PoincareMT.aaE.Variation.Geometry.aaf p (L W) p)
      (PoincareMT.aaE.Variation.Geometry.aaf p (L V) p) = _
    rw [hvalue, hvalue, aaH.ricci_symm (F.connection q.2) p W V]
  have hk := aaH.ffI G.connection (X := A) (Y := T) (Z := B) (x := q)
    (hA.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
    (hB.mdifferentiableAt (by simp))
  simp only [hTB, hAT, mvfderiv_const, zero_apply, zoQ, zoR, zoS,
    map_zero, sub_zero, add_zero, zero_add, hderiv] at hk
  rw [hAq, hBq] at hk
  linarith
end PoincareMT.oY.aRX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
theorem ykM
    {G : uO.{u}} {F : kW.{u}}
    (H : aG8 G F) (q : G.alS)
    (x : (G.box q).carrier.carrier)
    {a b : ℝ} (ha : a ∈ (G.box q).interval) (hb : b ∈ (G.box q).interval)
    (hab : a ≤ b)
    (hpos : auT F a
      (H.forward a (ba0 G q ha) ((G.box q).forward a ha x))) :
    auT F b
      (H.forward b (ba0 G q hb) ((G.box q).forward b hb x)) := by
  let Q : ℝ → Prop := fun t => ∀ ht : t ∈ (G.box q).interval,
    auT F t
      (H.forward t (ba0 G q ht) ((G.box q).forward t ht x))
  have agg : Icc a b ⊆ (G.box q).interval := (G.box q).flow.interval.out ha hb
  have htime : Icc a b ⊆ F.vO := fun t ht =>
    H.afN (ba0 G q (agg ht))
  have hfinite : (F.lG ∩ Ioc a b).Finite :=
    (F.chl isCompact_Icc htime).subset
      (fun _ ht => ⟨ht.1, ht.2.1.le, ht.2.2⟩)
  have hQa : Q a := fun _ => hpos
  have hQb : Q b := by
    apply gJy hab hfinite Q hQa
    · intro s hs t ht hst hfree hQs cTK
      rcases lt_or_eq_of_le hst with hlt | rfl
      · have cQ : Icc s t ⊆ F.vO := fun u hu =>
          htime ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
        have dqL := agg hs
        have hp := pZq F hlt cQ hfree
          ⟨s, ⟨le_rfl, hst⟩⟩ ⟨t, ⟨hst, le_rfl⟩⟩ hst
          (H.forward s (ba0 G q dqL) ((G.box q).forward s dqL x))
          (hQs dqL)
        have heq := H.aNd q s t hlt cQ hfree s t
          ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ dqL cTK x
        exact heq ▸ hp
      · exact hQs cTK
    · intro t ht aeP cTK
      let y := H.forward t (ba0 G q cTK) ((G.box q).forward t cTK x)
      let : Nonempty (F.slice t).carrier := ⟨y⟩
      let event := F.event t ht.1
      obtain ⟨v, hv, hvt⟩ := exists_between
        (max_lt ht.2.1 event.ag9)
      have hav : a < v := (le_max_left _ _).trans_lt hv
      have hvm : event.kQ < v := (le_max_right _ _).trans_lt hv
      have cgu : v ∈ (G.box q).interval := agg ⟨hav.le, hvt.le.trans ht.2.2⟩
      let z := (event.abr ⟨v, ⟨hvm.le, hvt⟩⟩).symm
        (H.forward v (ba0 G q cgu) ((G.box q).forward v cgu x))
      have hpv : auT F v
          (event.abr ⟨v, ⟨hvm.le, hvt⟩⟩ z) := by
        simpa only [z, Diffeomorph.apply_symm_apply] using aeP v ⟨hav.le, hvt⟩ cgu
      have hz : z ∈ interior event.acu :=
        H.aVR q t cTK ht.1 v cgu ⟨hvm.le, hvt⟩ x
      have hp := pZr F ht.1
        ⟨v, ⟨hvm.le, hvt⟩⟩ z hpv z ⟨interior_subset hz, mem_connectedComponent⟩
      have heq := H.aY5 q t cTK ht.1 v cgu ⟨hvm.le, hvt⟩ x
      exact heq ▸ hp
  exact hQb hb
theorem pL7
    {G : uO.{u}} {F : kW.{u}}
    (H : aG8 G F) (q : G.alS)
    {x y : (G.box q).carrier.carrier} (hxy : y ∈ connectedComponent x)
    {a b : ℝ} (ha : a ∈ (G.box q).interval) (hb : b ∈ (G.box q).interval)
    (hab : a ≤ b)
    (hpos : auT F a
      (H.forward a (ba0 G q ha) ((G.box q).forward a ha x))) :
    auT F b
      (H.forward b (ba0 G q hb) ((G.box q).forward b hb y)) := by
  have hx := ykM H q x ha hb hab hpos
  have hc := ((H.aa6 b (ba0 G q hb)).continuous.comp
    ((G.box q).aa6 b hb).continuous).image_connectedComponent_subset x
    (mem_image_of_mem
      (H.forward b (ba0 G q hb) ∘ (G.box q).forward b hb) hxy)
  change H.forward b (ba0 G q hb) ((G.box q).forward b hb y) ∈
    connectedComponent (H.forward b (ba0 G q hb)
      ((G.box q).forward b hb x)) at hc
  intro z hz
  exact hx z (by simpa only [connectedComponent_eq hc] using hz)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
theorem iuZ
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U) {x : C.carrier} (hx : x ∈ U)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hpos : auT F (origin + a / scale) (e.forward a ha x)) :
    auT F (origin + b / scale) (e.forward b hb x) := by
  have lB : origin + a / scale ≤ origin + b / scale :=
    add_le_add le_rfl ((div_le_div_iff_of_pos_right e.iO).mpr hab)
  have u7 : ∀ t ∈ Icc (origin + a / scale) (origin + b / scale),
      ∃ s ∈ I, origin + s / scale = t := by
    intro t ht
    let s := scale * (t - origin)
    have heq : origin + s / scale = t := by
      dsimp [s]
      field_simp [e.iO.ne']
      ring
    refine ⟨s, e.aJd.out ha hb ⟨?_, ?_⟩, heq⟩
    · apply (div_le_div_iff_of_pos_right e.iO).mp
      linarith only [ht.1, heq]
    · apply (div_le_div_iff_of_pos_right e.iO).mp
      linarith only [ht.2, heq]
  have htime : Icc (origin + a / scale) (origin + b / scale) ⊆ F.vO := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := u7 t ht
    exact e.afN (mem_image_of_mem _ hs)
  let Q : ℝ → Prop := fun t => ∀ s (hs : s ∈ I), origin + s / scale = t →
    auT F (origin + s / scale) (e.forward s hs x)
  have hQa : Q (origin + a / scale) := by
    intro s hs heq
    have : s = a := (div_left_inj' e.iO.ne').mp (by linarith)
    subst s
    exact hpos
  have hfinite : (F.lG ∩
      Ioc (origin + a / scale) (origin + b / scale)).Finite :=
    (F.chl isCompact_Icc htime).subset
      (fun _ ht => ⟨ht.1, ht.2.1.le, ht.2.2⟩)
  have hQb : Q (origin + b / scale) := by
    apply gJy lB hfinite Q hQa
    · intro s hs t ht hst hfree hQs v hv heq
      obtain ⟨w, hw, rfl⟩ := u7 s hs
      subst t
      rcases lt_or_eq_of_le hst with hlt | heq
      · have cQ : Icc (origin + w / scale) (origin + v / scale) ⊆
            F.vO := fun u hu => htime ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
        have hp := pZq F hlt cQ hfree
          ⟨origin + w / scale, ⟨le_rfl, hst⟩⟩
          ⟨origin + v / scale, ⟨hst, le_rfl⟩⟩ hst (e.forward w hw x) (hQs w hw rfl)
        have hmap := e.aNd _ _ hlt cQ hfree w hw v hv
          ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ x hx
        exact hmap ▸ hp
      · exact hQs v hv heq.symm
    · intro t ht aeP s hs heq
      subst t
      let : Nonempty (F.slice (origin + s / scale)).carrier := ⟨e.forward s hs x⟩
      let event := F.event (origin + s / scale) ht.1
      obtain ⟨v, hv, hvt⟩ := exists_between
        (max_lt ht.2.1 event.ag9)
      have hav : origin + a / scale < v := (le_max_left _ _).trans_lt hv
      have hvm : event.kQ < v := (le_max_right _ _).trans_lt hv
      obtain ⟨w, hw, rfl⟩ := u7 v ⟨hav.le, hvt.le.trans ht.2.2⟩
      let z := (event.abr ⟨origin + w / scale, ⟨hvm.le, hvt⟩⟩).symm
        (e.forward w hw x)
      have hpv : auT F (origin + w / scale)
          (event.abr ⟨origin + w / scale, ⟨hvm.le, hvt⟩⟩ z) := by
        simpa only [z, Diffeomorph.apply_symm_apply] using
          aeP (origin + w / scale) ⟨hav.le, hvt⟩ w hw rfl
      have hz : z ∈ interior event.acu :=
        e.aVR s hs ht.1 w hw ⟨hvm.le, hvt⟩ x hx
      have hp := pZr F ht.1
        ⟨origin + w / scale, ⟨hvm.le, hvt⟩⟩ z hpv z
        ⟨interior_subset hz, mem_connectedComponent⟩
      have hmap := e.aY5 s hs ht.1 w hw ⟨hvm.le, hvt⟩ x hx
      exact hmap ▸ hp
  exact hQb b hb rfl
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.wI
theorem yl6
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {origin c : ℝ} {U V : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hU : IsOpen U) (hbase : ∀ h y, y ∈ U → HEq (e.forward 0 h y) y)
    {K s volume : ℝ} (hs : s ∈ Ioc c 0) (tO : 6 * K * (-s) ≤ 1 / 2)
    (hRm : ∀ t ht y, y ∈ U →
      (F.connection (origin + t / 1)).iQ (e.forward t ht y) ≤ K)
    (hV : IsOpen V) (hcompact : IsCompact (closure V)) (adr : closure V ⊆ U)
    (z9 : ENNReal.ofReal volume ≤ m7 (F.metric origin) V) :
    let A := e.forward s (Ioc_subset_Icc_self hs) '' V
    IsOpen A ∧ IsCompact (closure A) ∧
      closure A ⊆ aUP F (origin + s / 1) ∧
      ENNReal.ofReal (volume / 8) ≤ m7 (F.metric (origin + s / 1)) A := by
  dsimp only
  have apj := ylQ e hU s
    (Ioc_subset_Icc_self hs) ⟨c, ⟨le_rfl, hs.1.le.trans hs.2⟩, hs.1⟩
    hV hcompact adr
  refine ⟨apj.1, apj.2.1, apj.2.2, ?_⟩
  have d7 := fun y hy v => (gHY P ab5 e hU hbase
    hy v (Ioc_subset_Icc_self hs) tO (fun t ht => hRm t ht y hy)).1
  have hbound := z9.trans (ylP e hU (F.metric origin)
    s (Ioc_subset_Icc_self hs) d7 hV (subset_closure.trans adr))
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_ofNat]
  exact (ENNReal.div_le_iff' (by norm_num) (by norm_num)).mpr hbound
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.M45
structure b2x (epsilon : ℝ) where
  beta : ℕ → ℝ
  beta_pos : ∀ n, 0 < beta n
  iBz : ∀ n, beta n ≤ 1 / 4
  gKu : Tendsto beta atTop (𝓝 0)
  input : ∀ n, a1Y.{u} epsilon (beta n)
  eWn : ∀ n, beta n * epsilon < 1 / 2
  fo2 : ∀ n, (input n).aBI < 1
  gKv : ∀ n, 1 < (input n).aNh.b9.scale ^ 2
  maD : ∀ n, (input n).aNh.b9.scale ^ 2 < 4
  fnh : ∀ n, 1 < (input n).cJZ
  time : ℕ → ℝ
  agF : ∀ n, time n ∈ Ioc (-1 : ℝ) 0
  iBx : ∀ n, time n < -(input n).aBI
  point : ℕ → e8
  bTh : ∀ n, (point n).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹
  bad : ∀ n, epsilon ^ 2 / 2 < ah1 (time n)
    ((input n).chO (input n).aG7.coordinate (time n))
    ⌊epsilon⁻¹⌋₊ (point n)
def b2x.subseq {epsilon : ℝ} (S : b2x.{u} epsilon)
    (f : ℕ → ℕ) (hf : StrictMono f) : b2x.{u} epsilon where
  beta := S.beta ∘ f
  beta_pos n := S.beta_pos (f n)
  iBz n := S.iBz (f n)
  gKu := S.gKu.comp hf.tendsto_atTop
  input n := S.input (f n)
  eWn n := S.eWn (f n)
  fo2 n := S.fo2 (f n)
  gKv n := S.gKv (f n)
  maD n := S.maD (f n)
  fnh n := S.fnh (f n)
  time := S.time ∘ f
  agF n := S.agF (f n)
  iBx n := S.iBx (f n)
  point := S.point ∘ f
  bTh n := S.bTh (f n)
  bad n := S.bad (f n)
theorem yqx {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hnot : ¬ ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 2 ∧
      fXQ.{u} epsilon beta) : Nonempty (b2x.{u} epsilon) := by
  classical
  obtain ⟨adu, aqQ, aiw, jg⟩ := yqy.{u}
  let b := min (1 / 4) (adu / epsilon)
  have hb : 0 < b := lt_min (by norm_num) (div_pos aqQ hepsilon)
  let beta (n : ℕ) : ℝ := b / ((n : ℝ) + 1)
  have aam (n : ℕ) : 0 < beta n := by dsimp [beta]; positivity
  have p00 (n : ℕ) : beta n ≤ b := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have jYZ (n : ℕ) : beta n ≤ 1 / 4 := (p00 n).trans (min_le_left _ _)
  have p01 (n : ℕ) : beta n * epsilon ≤ adu := by
    exact (mul_le_mul_of_nonneg_right (p00 n) hepsilon.le).trans
      ((le_div_iff₀ hepsilon).mp (min_le_right _ _))
  have kF (n : ℕ) : beta n * epsilon < 1 / 2 :=
    lt_of_le_of_lt ((p01 n).trans aiw) (by norm_num)
  have yqz : Tendsto beta atTop (𝓝 0) := by
    simpa only [beta, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
  have hexists (n : ℕ) : ∃ I : a1Y.{u} epsilon (beta n),
      ¬ Nonempty (gJC I) := by
    apply not_forall.mp
    intro h
    exact hnot ⟨beta n, aam n, lt_of_le_of_lt (jYZ n) (by norm_num), h⟩
  choose I aKA using hexists
  have tO (n : ℕ) : (I n).aBI < 1 := by
    by_contra hn
    exact aKA n (yqA hepsilon (aam n)
      (by linarith [jYZ n]) (kF n) (I n) (le_of_not_gt hn))
  have hs (n : ℕ) := jg (I n) (mul_pos (aam n) hepsilon) (p01 n) (tO n)
  have bE4 (n : ℕ) := yqv hepsilon (aam n)
    (by linarith [jYZ n]) (kF n) (I n) (hs n).2.2.2.2.le (aKA n)
  choose t ht aR4 z hz hbad using bE4
  exact ⟨{
    beta := beta
    beta_pos := aam
    iBz := jYZ
    gKu := yqz
    input := I
    eWn := kF
    fo2 := tO
    gKv := fun n => (hs n).2.2.1
    maD := fun n => (hs n).2.2.2.1
    fnh := fun n => (hs n).2.2.2.2
    time := t
    agF := ht
    iBx := aR4
    point := z
    bTh := hz
    bad := hbad
  }⟩
theorem yqB {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (hnot : ¬ ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 2 ∧
      fXQ.{u} epsilon beta) :
    ∃ S : b2x.{u} epsilon, ∃ d ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => (S.input n).aBI) atTop (𝓝 d) := by
  obtain ⟨S⟩ := yqx hepsilon hnot
  obtain ⟨d, hd, f, hf, hlim⟩ := (isCompact_Icc : Qo (Icc (0 : ℝ) 1)).tendsto_subseq
    (fun n => ⟨(S.input n).dqI.le, (S.fo2 n).le⟩)
  exact ⟨S.subseq f hf, d, hd, hlim⟩
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.a1Y
open M36 M45 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
structure p0C (hpos : 0 < beta * epsilon)
    (cQ : beta * epsilon < 1 / 2) (z : e8) where
  phi : E → E
  source : Set E
  target : Set E
  c3k : IsOpen source
  dFM : IsOpen target
  f0k : (0 : E) ∈ source
  gKq : (0 : E) ∈ target
  ayI : source ⊆ aL0 (I.c2T hpos cQ) z.2
  cKm : target ⊆
    aL0 I.aNh.b9 (I.c3o z).2
  smooth : Qj ℝ ∞ phi source
  mapsTo : MapsTo phi source target
  center : phi 0 = 0
  yp7 : ∀ x ∈ source, (fderiv ℝ phi x).IsInvertible
  iBt : ∀ t, edx (I.dVt z t) source
  gKr : ∀ tau, edx (I.dd9 z tau) target
  exb : ∀ x ∈ source, I.dVt z (-I.aBI) x =
    I.aNh.b9.scale ^ 2 • c3p phi (I.dd9 z 0) x
  p0D : ∀ tau,
    I.gKs z (-I.aBI + tau * I.aNh.b9.scale ^ 2) =ᶠ[𝓝 0]
      fun x => I.aNh.b9.scale ^ 2 • c3p phi
        (I.dd9 z tau) x
  p0E : (fun x => bGa
      (aax (I.dVt z (-I.aBI)) x)) =ᶠ[𝓝 0]
    c3p phi
      (fun x => bGa (aax (I.dd9 z 0) x))
theorem yp8 (hpos : 0 < beta * epsilon)
    (cQ : beta * epsilon < 1 / 2) (z : e8)
    (hz : z.2 ∈ Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹) :
    Nonempty (I.p0C hpos cQ z) := by
  obtain ⟨phi, U, hU, h0, hsub, jw, hmap, aW0, _hi0, jU⟩ :=
    I.yp9 hpos cQ z hz
  let V := aL0 I.aNh.b9 (I.c3o z).2
  have hV : IsOpen V := bjo _ _
  have h0V : (0 : E) ∈ V := by simpa only [aW0] using hmap h0
  have hA (t : ℝ) : edx (I.dVt z t) U := by
    have kL := I.yqa hpos cQ z t
    exact ⟨kL.smooth.mono hsub, fun p hp => kL.symmetric p (hsub hp),
      fun p hp => kL.positive p (hsub hp), fun p hp => kL.invertible p (hsub hp)⟩
  have hC (tau : ℝ) : edx (I.dd9 z tau) V :=
    I.p0F z tau
  have jg : I.aNh.b9.scale ^ 2 * I.aNh.b9.scale⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ I.aNh.b9.iO.ne', one_pow]
  have p0G (tau : ℝ) (p : E) (hp : p ∈ U) :
      I.gKs z
          (-I.aBI + tau * I.aNh.b9.scale ^ 2) p =
        I.aNh.b9.scale ^ 2 • c3p phi
          (I.dd9 z tau) p := by
    let g := I.cu9.metric (-I.aBI + tau * I.aNh.b9.scale ^ 2)
    have hmaps : I.gKt z ∘ phi =ᶠ[𝓝 p] I.identify ∘ I.dFN z :=
      eventually_of_mem (hU.mem_nhds hp) jU
    have hCs : Qw (𝓡 3) (𝓡 3) ∞ (I.gKt z) (phi p) :=
      a9g I.aNh.b9 _ _ (hmap hp)
    have hcoeff : I.dd9 z tau (phi p) =
        I.aNh.b9.scale⁻¹ ^ 2 • g.c7 (I.gKt z) (phi p) :=
      I.p0H z tau (hmap hp)
    rw [I.p0I hpos cQ z _ (hsub hp),
      ← fUP g hmaps,
      yqb g hCs (jw.contDiffAt (hU.mem_nhds hp))]
    dsimp only [c3p]
    rw [hcoeff]
    ext v w
    simp only [ContinuousLinearMap.bilinearComp_apply, smul_apply, smul_eq_mul]
    rw [← mul_assoc, jg, one_mul]
  have d7 (p : E) (hp : p ∈ U) :
      I.dVt z (-I.aBI) p =
        I.aNh.b9.scale ^ 2 • c3p phi (I.dd9 z 0) p := by
    have he : I.gKs z (-I.aBI) p =
        I.dVt z (-I.aBI) p := by
      rw [I.p0I hpos cQ z _ (hsub hp),
        I.yqc hpos cQ z (hsub hp)]
      exact I.iBu hpos cQ z _ (hsub hp)
    simpa only [zero_mul, add_zero, he] using p0G 0 p hp
  have hinv (p : E) (hp : p ∈ U) : (fderiv ℝ phi p).IsInvertible := by
    have he (v w : E) : I.dVt z (-I.aBI) p v w =
        (I.aNh.b9.scale ^ 2 • I.dd9 z 0 (phi p))
          (fderiv ℝ phi p v) (fderiv ℝ phi p w) :=
      congrArg (fun B : aaT 3 => B v w) (d7 p hp)
    have hsur := aF4.faU
      ((hA (-I.aBI)).invertible p hp) he
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ E = Module.finrank ℝ E from rfl)).mpr hsur
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ phi p)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsur), rfl⟩
  refine ⟨{
    phi := phi
    source := U
    target := V
    c3k := hU
    dFM := hV
    f0k := h0
    gKq := h0V
    ayI := hsub
    cKm := subset_rfl
    smooth := jw
    mapsTo := hmap
    center := aW0
    yp7 := hinv
    iBt := hA
    gKr := hC
    exb := d7
    p0D := fun tau => eventually_of_mem (hU.mem_nhds h0) (p0G tau)
    p0E := ?_ }⟩
  filter_upwards [hU.mem_nhds h0] with p hp
  exact yqd hU hV hp (hmap hp)
    (hA (-I.aBI)).smooth (hC 0).smooth
    (hA (-I.aBI)).symmetric (hA (-I.aBI)).positive
    (hC 0).symmetric (hC 0).positive (jw.contDiffAt (hU.mem_nhds hp))
    (eventually_of_mem (hU.mem_nhds hp) hinv) (sq_pos_of_pos I.aNh.b9.iO)
    (eventually_of_mem (hU.mem_nhds hp) d7)
end PoincareMT.a1Y
end
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
open aaI aaI.Bootstrap
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qc cZ (aCD k)]
  [∀ k, Qf (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A) (aVS : aO aEB)
set_option synthInstance.maxHeartbeats 400000 in
theorem lQn (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x u v : cZ) :
    HasDerivWithinAt (fun s => (G.adP aVS P s).inner x u v)
      (-2 * (G.dED aVS P t).e4 x u v) (Ico 0 A.time) t := by
  have h := ((G.lP5 P ht x).clm_apply
    (hasDerivWithinAt_const t (Ico 0 A.time) u)).clm_apply
      (hasDerivWithinAt_const t (Ico 0 A.time) v)
  have hop : a0J 3 (ah6 2 G.aHv (t, x)) u v =
      -2 * (G.dED aVS P t).e4 x u v := by
    rw [a0J, Function.comp_apply, aRi,
      ← G.ebN aVS P t]
    exact jPw (G.dED aVS P t) x u v
  have d6f : (fun s => (G.adP aVS P s).inner x u v) =
      (fun s => G.aHv (s, x) u v) :=
    funext (fun s => congrArg (fun B => B x u v) (G.ebN aVS P s))
  rw [d6f]
  simpa only [map_zero, add_zero, zero_add, hop] using h
noncomputable def cB0 (P : kD.{0}) :
    bY 3 cZ (Ico 0 A.time) where
  metric := G.adP aVS P
  connection := G.dED aVS P
  interval := ordConnected_Ico
  nontrivial := ⟨0, ⟨le_rfl, A.af7⟩, A.time / 2,
    ⟨(half_pos A.af7).le, half_lt_self A.af7⟩, (half_pos A.af7).ne⟩
  smooth := G.lQo aVS P
  equation t ht x u v := G.lQn aVS P (t := t) ht x u v
theorem lQi (P : kD.{0}) :
    (G.cB0 aVS P).metric 0 = aEB := G.isW aVS P
theorem lQj (P : kD.{0}) :
    HEq ((G.cB0 aVS P).connection 0) aVS := G.lQp aVS P
end PoincareMT.nD.bGf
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
theorem lQH (t : ℝ) (x u v : cZ) :
    G.aHv (t, x) u v = G.aHv (t, x) v u := by
  by_cases ht : t ∈ Ioo 0 A.time
  · simpa only [G.ebL ht] using G.itk ht x u v
  · simp only [aHv, ht, if_false]
    convert! g0.metric.symm x u v
theorem lQI (P : kD.{0})
    (t : ℝ) (x v : cZ) (hv : v ≠ 0) :
    0 < G.aHv (t, x) v v := by
  by_cases ht : t ∈ Ioo 0 A.time
  · simpa only [G.ebL ht] using G.itl P ht x v hv
  · simp only [aHv, ht, if_false]
    convert! g0.metric.pos x v hv
noncomputable def cTc (P : kD.{0}) (t : ℝ) :
    Σ g : RiemannianMetric 3 cZ, aO g :=
  if t ∈ Ioo 0 A.time then
    let g := RiemannianMetric.cyF
      (fun x => G.aHv (t, x)) (G.lP4 t)
      (G.lQH t) (G.lQI P t)
    ⟨g, g.a6k⟩
  else ⟨g0.metric, g0.connection⟩
noncomputable def adP (P : kD.{0}) (t : ℝ) :
    RiemannianMetric 3 cZ := (G.cTc P t).1
noncomputable def dED (P : kD.{0}) (t : ℝ) :
    aO (G.adP P t) := (G.cTc P t).2
theorem ebN (P : kD.{0}) (t : ℝ) :
    (G.adP P t).jd = fun x => G.aHv (t, x) := by
  by_cases ht : t ∈ Ioo 0 A.time
  · simp only [adP, cTc, ht, if_true]
    rfl
  · simp only [adP, cTc, ht, if_false, aHv]
theorem isW (P : kD.{0}) :
    G.adP P 0 = g0.metric := by
  simp [adP, cTc]
theorem lQp (P : kD.{0}) :
    HEq (G.dED P 0) g0.connection := by
  have hpair : G.cTc P 0 = ⟨g0.metric, g0.connection⟩ := by
    simp [cTc]
  exact (Sigma.mk.inj_iff.mp hpair).2
theorem lQo (P : kD.{0}) :
    RiemannianMetric.ahF (G.adP P) (Ico 0 A.time) := by
  apply RiemannianMetric.evC (fun _ _ => rfl)
    (G.adP P) G.aHv
  · have hmap : Qr (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × cZ) ∞
        (fun p : ℝ × cZ => (p.1, p.2)) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact (G.isU P).contMDiffOn.comp hmap.contMDiffOn
      (fun _ hp => hp)
  · intro t _ht x u v
    exact congrArg (fun B => B x u v) (G.ebN P t)
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.byP
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S) (P : kD.{0})
  (E0 : aHV g0) {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
theorem w0N
    {K : Set cZ} (hK : Qo K) (m : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ j ≤ m, ∀ {U : Set cZ}, IsOpen U →
      ∀ {e : cZ → cZ}, Qh (𝓡 3) (𝓡 3) ∞ e U →
      (∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) →
      (∀ x ∈ U, ∀ u v : Qe (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v)) →
      ∀ t ∈ Icc 0 S, ∀ x ∈ K, x ∈ U →
        ‖iteratedFDeriv ℝ j
          (((L.fl9 P E0 hS hSF hB kL).metric t).c7 e) x‖ ≤ G := by
  obtain ⟨G, hG, hbound⟩ := jQr
    P E0 F hS hSF hB kL hK m
  refine ⟨G, hG, ?_⟩
  intro j hj U hU e he hinv d7 t ht x hx hxU
  let H := L.fl9 P E0 hS hSF hB kL
  have hold (s : ℝ) (hs : s ∈ Ico 0 S) :
      ‖iteratedFDeriv ℝ j ((H.metric s).c7 e) x‖ ≤ G := by
    have heq : H.metric s = F.flow.metric s :=
      L.isY P E0 hS hSF hB kL hs.2
    rw [heq]
    exact hbound j hj hU he hinv d7 s hs x hx hxU
  rcases ht.2.eq_or_lt with heq | hlt
  · subst t
    have hcoeff := H.smooth.eTW hU he
    have aox := hcoeff.c2C hU j
    have hc : Qu
        (fun s => ‖iteratedFDeriv ℝ j ((H.metric s).c7 e) x‖)
        (Icc 0 S) := by
      apply aox.continuousOn.norm.comp (continuous_id.prodMk continuous_const).continuousOn
      exact fun _ hs => ⟨hs, hxU⟩
    have hleft : Tendsto (fun s : ℝ => s) (𝓝[<] S) (𝓝[Icc 0 S] S) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ico_mem_nhdsLT hS] with s hs
      exact ⟨hs.1, hs.2.le⟩
    apply le_of_tendsto ((hc S ⟨hS.le, le_rfl⟩).tendsto.comp hleft)
    filter_upwards [Ico_mem_nhdsLT hS] with s hs
    exact hold s hs
  · exact hold t ⟨ht.1, hlt⟩
theorem w0L
    {K : Set cZ} (hK : Qo K) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ x ∈ K,
      ∀ e : cZ → cZ,
      (∀ u v : Qe (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v)) →
      ∀ v : cZ,
        a * ‖v‖ ^ 2 ≤ (L.metric P E0 hS hSF hB kL).c7 e x v v ∧
          (L.metric P E0 hS hSF hB kL).c7 e x v v ≤ b * ‖v‖ ^ 2 := by
  obtain ⟨a, b, ha, hb, hbound⟩ := fVW P F hSF hB.le kL hK
  refine ⟨a, b, ha, hb, ?_⟩
  intro x hx e he v
  have hlim := L.dc7 (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v)
  have hineq : ∀ᶠ t in 𝓝[<] S,
      a * ‖v‖ ^ 2 ≤ (F.flow.metric t).c7 e x v v ∧
        (F.flow.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2 := by
    filter_upwards [Ico_mem_nhdsLT hS] with t ht
    exact hbound t ht x hx e he v
  exact ⟨ge_of_tendsto hlim (hineq.mono fun _ h => h.1),
    le_of_tendsto hlim (hineq.mono fun _ h => h.2)⟩
end PoincareMT.nD.byP
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
variable {n dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
theorem wTL
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') {t : ℝ},
      t ∈ interior J → t ∈ interior J' → ∀ (p x : U) (R0 R1 : V n → FS n),
        (∀ y ∈ U, raw (R0 y) =
          bMz U hU (F.metric t) (F.connection t) p y) →
        (∀ y ∈ U, raw (R1 y) =
          bMz U hU (F'.metric t) (F'.connection t) p y) →
        DifferentiableAt ℝ R0 (x : V n) → DifferentiableAt ℝ R1 (x : V n) →
        HasDerivAt (F := FA n)
          (fun s => CovariantDerivative.difference
            (F.connection s).connection (F'.connection s).connection x)
          (gFP U hU qS
            (F.metric t) (F.connection t) (F'.metric t) (F'.connection t) p (x : V n)
            (fun beta => fderiv ℝ (fun y => qS (R0 y - R1 y) beta.1) (x : V n)
              (EuclideanSpace.single beta.2 1))
            ((F.metric t).c7 (extChartAt (𝓡 n) p).symm (x : V n) -
              (F'.metric t).c7 (extChartAt (𝓡 n) p).symm (x : V n))
            (CovariantDerivative.difference
              (F.connection t).connection (F'.connection t).connection x)
            (R0 (x : V n) - R1 (x : V n))) t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' t ht ht' p x R0 R1 hR0 hR1 hd0 hd1
  have hf := wSP U hU qS
    (F.metric t) (F.connection t) (F'.metric t) (F'.connection t)
    p (x : V n) x.property R0 R1 hR0 hR1 hd0 hd1
  have hpoint : (extChartAt (𝓡 n) p).symm (x : V n) = x :=
    flO hU p x
  rw [hpoint] at hf
  rw [← hf]
  exact wRy U hU F F' ht ht' p x
theorem wQW
    {dA : ℕ} (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') {t : ℝ},
      t ∈ interior J → t ∈ interior J' → ∀ (p x : U) (R0 R1 : V n → FS n),
        (∀ y ∈ U, raw (R0 y) =
          bMz U hU (F.metric t) (F.connection t) p y) →
        (∀ y ∈ U, raw (R1 y) =
          bMz U hU (F'.metric t) (F'.connection t) p y) →
        DifferentiableAt ℝ R0 (x : V n) → DifferentiableAt ℝ R1 (x : V n) →
        ∀ alpha : Fin dA,
          deriv (fun s => qA (CovariantDerivative.difference
            (F.connection s).connection (F'.connection s).connection x) alpha) t =
          qA (gFP U hU qS
            (F.metric t) (F.connection t) (F'.metric t) (F'.connection t) p (x : V n)
            (fun beta => fderiv ℝ (fun y => qS (R0 y - R1 y) beta.1) (x : V n)
              (EuclideanSpace.single beta.2 1))
            ((F.metric t).c7 (extChartAt (𝓡 n) p).symm (x : V n) -
              (F'.metric t).c7 (extChartAt (𝓡 n) p).symm (x : V n))
            (CovariantDerivative.difference
              (F.connection t).connection (F'.connection t).connection x)
            (R0 (x : V n) - R1 (x : V n))) alpha := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' t ht ht' p x R0 R1 hR0 hR1 hd0 hd1 alpha
  let L : FA n →L[ℝ] ℝ := (EuclideanSpace.proj alpha).comp qA.toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt t
    (wTL U hU qS
      F F' ht ht' p x R0 R1 hR0 hR1 hd0 hd1)).deriv
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wQX
    {n dH dA dS : ℕ} (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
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
        b6O qH qA qS D D'
          ((extChartAt (𝓡 n) p).symm x) ≤ C := by
  obtain ⟨CB, hCB, wL⟩ := lNU n ha M
  obtain ⟨CR, _hCR, kq⟩ := wRv n ha M
  let cH := ‖qH.toContinuousLinearMap‖ * (2 * M)
  let cA := ‖qA.toContinuousLinearMap‖ * ((n : ℝ) ^ 3 * (2 * CB))
  let cS := ‖qS.toContinuousLinearMap‖ * (2 * CR)
  refine ⟨cH ^ 2 + cA ^ 2 + cS ^ 2, by positivity, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x hx B0 B1 hj0 hj1 he0 he1
  let r := (extChartAt (𝓡 n) p).symm
  let H : FH n := g.inner (r x) - g'.inner (r x)
  let A : FA n := CovariantDerivative.difference D.connection D'.connection (r x)
  let R : FS n := bcE D (r x)
  let R' : FS n := bcE D' (r x)
  let S : FS n := R - R'
  have hH : ‖H‖ ≤ 2 * M := by
    have hm0 : ‖B0 x‖ ≤ M := by simpa only [norm_iteratedFDeriv_zero] using hj0 0 (by omega)
    have hm1 : ‖B1 x‖ ≤ M := by simpa only [norm_iteratedFDeriv_zero] using hj1 0 (by omega)
    have hh : H = B0 x - B1 x := by
      dsimp only [H, r]
      rw [gFz U hU g p x hx,
        gFz U hU g' p x hx]
    rw [hh]
    exact (norm_sub_le _ _).trans (by linarith)
  have hb0 := wL U hU hNE g D p x hx hj0 he0
  have hb1 := wL U hU hNE g' D' p x hx hj1 he1
  have hA : ‖A‖ ≤ (n : ℝ) ^ 3 * (2 * CB) :=
    wTi U hU g D g' D' p x
      (zero_le_one.trans hCB) hb0 hb1
  have hR : ‖R‖ ≤ CR := kq U hU hNE g D p x hx hj0 he0
  have hR' : ‖R'‖ ≤ CR := kq U hU hNE g' D' p x hx hj1 he1
  have hS : ‖S‖ ≤ 2 * CR := (norm_sub_le R R').trans (by linarith)
  change (∑ i, qH H i ^ 2) + (∑ i, qA A i ^ 2) + (∑ i, qS S i ^ 2) ≤ _
  have hsH : (∑ i, qH H i ^ 2) ≤ cH ^ 2 :=
    qH.toContinuousLinearMap.lOz hH
  have hsA : (∑ i, qA A i ^ 2) ≤ cA ^ 2 :=
    qA.toContinuousLinearMap.lOz hA
  have hsS : (∑ i, qS S i ^ 2) ≤ cS ^ 2 :=
    qS.toContinuousLinearMap.lOz hS
  exact add_le_add (add_le_add hsH hsA) hsS
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem wUM {n : ℕ} {J : Set ℝ}
    (F : bY n (V n) J) :
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 n) (n := ∞)
    ∀ (t : ℝ) (p : (univ : Set (V n))),
      ((b6Q F).metric t).c7 (extChartAt (𝓡 n) p).symm =
        (F.metric t).c7 id := by
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 n) (n := ∞)
  intro t p
  funext x
  let xU : (univ : Set (V n)) := ⟨x, mem_univ _⟩
  calc
    _ = ((b6Q F).metric t).inner xU :=
      RiemannianMetric.dx3 univ isOpen_univ
        ((b6Q F).metric t) p xU
    _ = (F.metric t).inner x := gFT F t xU
    _ = (F.metric t).c7 id x := by
      ext u v
      change (F.metric t).inner x u v = (F.metric t).inner (id x)
        (mfderiv (𝓡 n) (𝓡 n) id x u) (mfderiv (𝓡 n) (𝓡 n) id x v)
      rw [mfderiv_id]
      rfl
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
variable {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
  (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
noncomputable def cJE (φ : V n → ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ}, bY n U J → bY n U J' → U → ℝ → ℝ :=
  letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  letI : MeasurableSpace (V n) := borel _
  letI : BorelSpace (V n) := ⟨rfl⟩
  fun F F' p t => ∫ x, φ x ^ 2 * bP1 U hU qH qA qS F F' p t x
theorem pth (φ : V n → ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U) (t : ℝ),
      0 ≤ cJE U hU qH qA qS φ F F' p t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p t
  exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _)
    (flS U hU qH qA qS F F' p t x))
variable {φ : V n → ℝ} (hφ : Qy φ) (hφc : Qn φ)
  (hφU : tsupport φ ⊆ U)
include hφ hφc hφU
theorem lNS :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U)
      {K : Set ℝ}, IsCompact K → K ⊆ J ∩ J' →
      ContinuousOn (cJE U hU qH qA qS φ F F' p) K := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p K hK hKJ
  have hc := wQo U hU qH qA qS hφ hφc hφU
    F F' (fun t x => bcE (F.connection t) x)
    (fun t x => bcE (F'.connection t) x)
    (fun t x u v w => cuT (F.connection t) x u v w)
    (fun t x u v w => cuT (F'.connection t) x u v w) p K hK hKJ
  apply hc.congr
  intro t ht
  exact irO U hU qH qA qS hφ hφc hφU F F' p (hKJ ht)
theorem lNT :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U)
      {t : ℝ}, t ∈ interior (J ∩ J') →
      DifferentiableAt ℝ (cJE U hU qH qA qS φ F F' p) t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p t ht
  have hd := ps7 U hU qH qA qS hφ hφc hφU
    F F' (fun s x => bcE (F.connection s) x)
    (fun s x => bcE (F'.connection s) x)
    (fun s x u v w => cuT (F.connection s) x u v w)
    (fun s x u v w => cuT (F'.connection s) x u v w) p t ht
  apply hd.differentiableAt.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
  exact irO U hU qH qA qS hφ hφc hφU F F' p hs
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qc (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qf (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [T3Space M] [Qk M] [Qq M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
variable (p : ℕ → (aza (I := I) (F := F) R).point)
  (hp : ∀ k, 0 < (aza (I := I) (F := F) R).scalar (p k))
  (hd : Tendsto (fun k => (aza (I := I) (F := F) R).scalar (p k)) atTop atTop)
  {J : Set ℝ} (C : ab9
    (bo4 (aza (I := I) (F := F) R) p hp hd) J)
private theorem wPM (k : ℕ) :
    (0 : ℝ) ∈ Icc (-C.exhaustion.time k) 0 := by
  constructor
  · exact neg_nonpos.mpr (C.exhaustion.af7 k).le
  · exact le_rfl
local notation "hz" => wPM R p hp hd C
noncomputable def dpY (k : ℕ) :
    Qi C.limit.rS.carrier M :=
  iru R (C.embedding k)
    (C.exhaustion.ak0 k) 0 (hz k)
    (bPX R ((C.embedding k).aaF 0 (hz k) C.limit.base))
theorem psK (k : ℕ) (x : C.limit.rS.carrier) :
    dpY R p hp hd C k x =
      bwa R ((C.embedding k).aaF 0 (hz k) x) :=
  wOZ R (C.embedding k)
    (C.exhaustion.ak0 k) 0 (hz k) _ x
theorem psr (k : ℕ) :
    let e := dpY R p hp hd C k
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
  psn R (C.embedding k)
    (C.exhaustion.ak0 k) 0 (hz k) _
theorem wPo (k : ℕ) :
    dpY R p hp hd C k C.limit.base =
      bwa R (p (C.subsequence k)) := by
  rw [psK, C.ay7 k (hz k)]
  rfl
theorem pss (k : ℕ) {x : C.limit.rS.carrier}
    (hx : x ∈ C.exhaustion.space k) (v w : TangentSpace (𝓡 3) x) :
    let e := dpY R p hp hd C k
    (C.embedding k).abL 0 (hz k) x v w =
      (M13.ado (F.metric (p (C.subsequence k)).1)
        ((G).scalar (p (C.subsequence k))) (hp (C.subsequence k))).inner
          (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := by
  have h := wO1 R (C.embedding k)
    (C.exhaustion.ak0 k) 0 (hz k)
    (bPX R ((C.embedding k).aaF 0 (hz k) C.limit.base)) hx v w
  simpa only [dpY, aew.scale,
    bo4, zero_div, add_zero] using h
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem lPZ
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {K Q : Set cZ} (hK : IsCompact K) (hKU : K ⊆ aoG e)
    (hQ : IsCompact Q) (hQK : Q ⊆ K) {r : ℝ} (hr : r = -1 ∨ r = 0 ∨ r = 1)
    (himage : amH e (-r) '' Q ⊆ K)
    (bu5 : ∀ x ∈ Q, aSU e x = 1) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    letI : MeasurableSpace cZ := borel _
    letI : BorelSpace cZ := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J0 J0' J1 J1' : Set ℝ}
      (F0 : bY 3 (aoG e) J0)
      (F0' : bY 3 (aoG e) J0')
      (F1 : bY 3 (aoG e) J1)
      (F1' : bY 3 (aoG e) J1')
      (p : aoG e) {t : ℝ}, t ∈ J0 ∩ J0' → t ∈ J1 ∩ J1' →
      (∀ y ∈ dp8 e r, ∀ u v : TangentSpace (𝓡 3) y,
        (F0.metric t).inner y u v = (F1.metric t).inner (bd9 e p r y)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y u)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y v)) →
      (∀ y ∈ dp8 e r, ∀ u v : TangentSpace (𝓡 3) y,
        (F0'.metric t).inner y u v = (F1'.metric t).inner (bd9 e p r y)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y u)
          (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y v)) →
      (∫ x in amH e (-r) '' Q,
        bP1 (aoG e) (aj6 e)
          qH qA qS F0 F0' p t x) ≤
        C * ∫ x, aSU e x ^ 2 *
          bP1 (aoG e) (aj6 e)
            qH qA qS F1 F1' p t x := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  have hneg : -3 < -r := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hT := (dcW e hneg).contDiffOn
  obtain ⟨D, hD, hpoint⟩ := wZn e qH qA qS hK hKU
  obtain ⟨B, hB, apo⟩ := Proofs.M03.jGN
    (aj6 e) (hT.of_le (by decide))
    (pwr e (-r) hneg) hQ (hQK.trans hKU)
  refine ⟨B * D, mul_nonneg hB hD, ?_⟩
  intro J0 J0' J1 J1' F0 F0' F1 F1' p t ht0 ht1 hm0 hm1
  let dj := bP1 (aoG e) (aj6 e)
    qH qA qS F0 F0' p t
  let dk := bP1 (aoG e) (aj6 e)
    qH qA qS F1 F1' p t
  have hjc : ContinuousOn dj (aoG e) :=
    fVp _ _ qH qA qS F0 F0' p ht0
  have hkc : ContinuousOn dk (aoG e) :=
    fVp _ _ qH qA qS F1 F1' p ht1
  have hj0 (x) : 0 ≤ dj x := flS _ _ qH qA qS F0 F0' p t x
  have hk0 (x) : 0 ≤ dk x := flS _ _ qH qA qS F1 F1' p t x
  have hjQ : IntegrableOn (fun x => dj (amH e (-r) x)) Q :=
    ContinuousOn.integrableOn_compact hQ (hjc.comp (hT.continuousOn.mono (hQK.trans hKU))
      (fun x hx => hKU (himage (mem_image_of_mem _ hx))))
  have hkQ : IntegrableOn dk Q := ContinuousOn.integrableOn_compact hQ (hkc.mono (hQK.trans hKU))
  have acM (y : cZ) (hy : y ∈ Q) :
      dj (amH e (-r) y) ≤ D * dk y := by
    have hxK := himage (mem_image_of_mem (amH e (-r)) hy)
    let x : aoG e := ⟨amH e (-r) y, hKU hxK⟩
    have hinv : amH e r x = y := by
      rw [show (x : cZ) = amH e (-r) y from rfl,
        jQn e (-r) hneg r (hKU (hQK hy)), neg_add_cancel,
        jQo e (hKU (hQK hy))]
    have hshift : amH e r x ∈ K := by rw [hinv]; exact hQK hy
    have hh := hpoint _ _ _ _ (F0.connection t) (F0'.connection t)
      (F1.connection t) (F1'.connection t) p r hr hm0 hm1 x hxK hshift
    have heq : bd9 e p r x = (extChartAt (𝓡 3) p).symm y := by
      change (extChartAt (𝓡 3) p).symm (amH e r x) = _
      rw [hinv]
    rw [heq] at hh
    change bP1 _ _ qH qA qS F0 F0' p t (x : cZ) ≤ D * dk y
    rw [lOA]
    exact hh
  have hki : Integrable (fun x => aSU e x ^ 2 * dk x) :=
    lNL _ _ qH qA qS
      (c2D e).1.continuous (bXN e).1
      (cBY e) F1 F1' p ht1
  have wZo := lPJ hQ.measurableSet hki hk0 bu5
  change (∫ x in amH e (-r) '' Q, dj x) ≤
    (B * D) * ∫ x, aSU e x ^ 2 * dk x
  calc
    _ ≤ B * ∫ y in Q, dj (amH e (-r) y) :=
      apo dj (hjc.mono (himage.trans hKU)) (fun y _ => hj0 y)
    _ ≤ B * ∫ y in Q, D * dk y := mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hjQ (hkQ.const_mul D) hQ.measurableSet acM) hB
    _ = (B * D) * ∫ y in Q, dk y := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left wZo (mul_nonneg hB hD)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem pwE
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    (s : ℝ) (hs : -3 < s) {Q : Set cZ} (hQ : IsCompact Q)
    (hQU : Q ⊆ aoG e) (bu5 : ∀ x ∈ Q, aSU e x = 1) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    letI : MeasurableSpace cZ := borel _
    letI : BorelSpace cZ := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : bY 3 cZ J) (F' : bY 3 cZ J')
      (p : aoG e) {t : ℝ}, t ∈ J ∩ J' →
      (∫ x in amH e s '' Q,
        b6O qH qA qS (F.connection t) (F'.connection t) x) ≤
        C * ∫ x, aSU e x ^ 2 *
          bP1 (aoG e) (aj6 e)
            qH qA qS (bhG e F s hs) (bhG e F' s hs) p t x := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  obtain ⟨D, hD, acM⟩ := pwC e qH qA qS s hs hQ hQU
  have hT := (dcW e hs).contDiffOn
  obtain ⟨B, hB, apo⟩ := Proofs.M03.jGN
    (aj6 e) (hT.of_le (by decide))
    (pwr e s hs) hQ hQU
  refine ⟨B * D, mul_nonneg hB hD, ?_⟩
  intro J J' F F' p t ht
  let dc := b6O qH qA qS (F.connection t) (F'.connection t)
  let de := bP1 (aoG e) (aj6 e)
    qH qA qS (bhG e F s hs) (bhG e F' s hs) p t
  have hcc : Continuous dc := lON qH qA qS F F' ht
  have hec : ContinuousOn de (aoG e) :=
    fVp _ _ qH qA qS _ _ p ht
  have hc0 (x) : 0 ≤ dc x := fVA qH qA qS _ _ x
  have he0 (x) : 0 ≤ de x := flS _ _ qH qA qS _ _ p t x
  have hci : IntegrableOn (fun x => dc (amH e s x)) Q :=
    ContinuousOn.integrableOn_compact hQ (hcc.comp_continuousOn (hT.continuousOn.mono hQU))
  have hei : IntegrableOn de Q := ContinuousOn.integrableOn_compact hQ (hec.mono hQU)
  have aqO : Integrable (fun x => aSU e x ^ 2 * de x) :=
    lNL _ _ qH qA qS
      (c2D e).1.continuous (bXN e).1
      (cBY e) _ _ p ht
  have hlast := lPJ hQ.measurableSet aqO he0 bu5
  change (∫ x in amH e s '' Q, dc x) ≤
    (B * D) * ∫ x, aSU e x ^ 2 * de x
  calc
    _ ≤ B * ∫ x in Q, dc (amH e s x) :=
      apo dc hcc.continuousOn (fun x _ => hc0 x)
    _ ≤ B * ∫ x in Q, D * de x := mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hci (hei.const_mul D) hQ.measurableSet
        (fun x hx => (acM F F' p t x hx).2)) hB
    _ = (B * D) * ∫ x in Q, de x := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlast (mul_nonneg hB hD)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale B : ℝ} {U : Set C.carrier}
theorem wEX
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 B) U) (hU : IsOpen U) (hB : 0 < B)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U) :
    ∃ G : bY 3 (⟨f.target, f.open_target⟩ : Opens C.carrier) (Ico 0 B),
      ∀ (p : (⟨f.target, f.open_target⟩ : Opens C.carrier)) (s : ℝ) (hs : s ∈ Ico 0 B),
        ∀ x ∈ f.source, ∀ v w : E,
          (G.metric s).c7 (atK f p) x v w =
            e.abL s hs (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
              (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  obtain ⟨H0, hcoeff⟩ := wKM P ab5 e hU hB f hmap
  let H := jOK f H0
  have htime : origin < origin + B / scale := by linarith [div_pos hB e.iO]
  let I : mO := {
    domain := Ico origin (origin + B / scale)
    ordConnected := ordConnected_Ico
    nontrivial := (Ico_infinite htime).nontrivial }
  obtain ⟨R⟩ := P.a4h (⟨f.target, f.open_target⟩ : Opens C.carrier)
    I H scale e.iO origin
  have hsub : Ico (0 : ℝ) B ⊆ (alD scale e.iO origin I).domain := by
    intro s hs
    apply (a4i scale e.iO origin I s).mpr
    change origin ≤ origin + s / scale ∧ origin + s / scale < origin + B / scale
    exact ⟨le_add_of_nonneg_right (div_nonneg hs.1 e.iO.le),
      by linarith [(div_lt_div_iff_of_pos_right e.iO).mpr hs.2]⟩
  let G := Poincare.Geometry.bY.ad8.asr R.flow hsub ordConnected_Ico
    (Ico_infinite hB).nontrivial
  refine ⟨G, ?_⟩
  intro p s hs x hx v w
  have htarget := wKY f H0 (origin + s / scale)
    (fun y => brf e f 0 ⟨le_rfl, hB⟩ (origin + s / scale, y))
    (hcoeff (origin + s / scale)) p hx
  rw [wKZ e f 0 ⟨le_rfl, hB⟩ s hs x] at htarget
  have abK : (G.metric s).c7 (atK f p) x v w =
      scale * (H.metric (origin + s / scale)).c7 (atK f p) x v w := by
    exact R.ahN s (atK f p x)
      (mfderiv (𝓡 3) (𝓡 3) (atK f p) x v)
      (mfderiv (𝓡 3) (𝓡 3) (atK f p) x w)
  rw [abK, htarget]
  exact gFd e hU f.open_source f.contMDiffOn
    (fun _ hy => hmap (f.map_source hy)) s hs hx v w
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
theorem wLE (D : aZ3 Q R)
    {x : E} (hx : x ∈ ball 0 R) :
    fderiv ℝ D.aMl x =
      (mfderiv (𝓡 3) (𝓡 3) Q.inverse (D.map x)).comp (mfderiv (𝓡 3) (𝓡 3) D.map x) := by
  have hf := (D.smooth.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hi := (Q.yF.contMDiffAt
    (Q.toPartialDiffeomorph.open_target.mem_nhds (D.map_mem x hx))).mdifferentiableAt (by simp)
  have hd := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) x hi hf
  rw [mfderiv_eq_fderiv] at hd
  exact hd
end aZ3
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ) {R : ℝ}
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) R)
theorem wLF
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) {K : Set E} (hK : Qo K)
    (hKR : K ⊆ ball 0 (R / 2)) :
    ∀ᶠ n in atTop, ∀ x ∈ K, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (D n).map x) := by
  have hder := pqu
    g₀ S g tip scale eta Q D jh L hL hK hKR
  filter_upwards [hder.wGZ] with n hn
  intro x hx
  have hxR : x ∈ ball (0 : E) R :=
    (ball_subset_ball (by linarith [(D 0).radius_pos])) (hKR hx)
  have jU := ((D n).fUT.contDiffAt
    (isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
  have hcomp := fderiv_comp x
    ((fUU g₀ L).differentiable (by simp) _) jU
  rw [(D n).wLE hxR] at hcomp
  let A : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) (D n).map x
  have hinj : Function.Injective A := by
    intro v w hvw
    apply (hn x hx).1
    rw [hcomp]
    change fderiv ℝ (bPW g₀ L) ((D n).aMl x)
        (mfderiv (𝓡 3) (𝓡 3) (Q n).inverse ((D n).map x) (A v)) =
      fderiv ℝ (bPW g₀ L) ((D n).aMl x)
        (mfderiv (𝓡 3) (𝓡 3) (Q n).inverse ((D n).map x) (A w))
    rw [hvw]
  change Function.Bijective A
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) rfl).mp hinj⟩
theorem wJH
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) {r : ℝ} (hr : 0 < r) (hrR : r < R / 2) :
    ∀ᶠ n in atTop, ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) E (S n).carrier ∞,
      (e : E → (S n).carrier) = (D n).map ∧
      e.source = ball 0 r ∧ e.target = (D n).map '' ball 0 r := by
  have hKR : closedBall (0 : E) r ⊆ ball 0 (R / 2) := closedBall_subset_ball hrR
  have hinj := wJv g₀ S g tip scale eta Q D jh L hL
    (isCompact_closedBall 0 r) (convex_closedBall 0 r) hKR
  have hD := wLF
    g₀ S g tip scale eta Q D jh L hL (isCompact_closedBall 0 r) hKR
  filter_upwards [hinj, hD] with n hn hd
  have hrR' : r ≤ R := by linarith
  exact ⟨Poincare.eTJ (D n).map (ball 0 r) isOpen_ball
    ((D n).smooth.mono (ball_subset_ball hrR')) (hn.mono ball_subset_closedBall)
    (fun x hx => hd x (ball_subset_closedBall hx)), rfl, rfl, rfl⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M] [Qc E M]
  [Qf (𝓡 3) ∞ M] [T2Space M]
theorem wHS
    {sigma : aZ → E} (oO : Qr (𝓡 2) (𝓡 3) ∞ sigma)
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qh (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : aZ} (hx : sigma x ∈ U) {k : ℝ}
    (hJ : (x, aax (g.c7 f) (sigma x)) ∈
      dpQ sigma k)
    (u v : Qe (𝓡 2) x)
    (acN : 0 < g.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
      (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u) *
      g.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v)
        (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v) -
      (g.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
        (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v)) ^ 2) :
    k < D.oH (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
      (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v) := by
  obtain ⟨z, hxz, hJ⟩ := hJ
  let L := mfderiv (𝓡 3) (𝓡 3) f (sigma x)
  have hcomp := mfderiv_comp x ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)) ((oO x).mdifferentiableAt (by simp))
  have hspan (w : Qe (𝓡 2) x) :
      mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x w ∈ Submodule.span ℝ
        ({L (cbT sigma z x (b 0)),
          L (cbT sigma z x (b 1))} :
            Set (Qe (𝓡 3) (f (sigma x)))) := by
    obtain ⟨a, c, hw⟩ := Submodule.mem_span_pair.mp
      (wHT oO z hxz w)
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, c, ?_⟩
    rw [hcomp]
    change a • L (cbT sigma z x (b 0)) +
      c • L (cbT sigma z x (b 1)) =
        L (mfderiv (𝓡 2) (𝓡 3) sigma x w)
    simpa only [map_add, map_smul] using congrArg L hw
  have h := ppO g D hU hf hinv hx k
    (cbT sigma z x (b 0))
    (cbT sigma z x (b 1)) hJ
  exact wHP D (f (sigma x)) h.1 h.2
    (hspan u) (hspan v) acN
theorem wHU
    {sigma : aZ → E} (oO : Qr (𝓡 2) (𝓡 3) ∞ sigma)
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qh (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {Q : ℝ} (hQ : 0 < Q) {x : aZ} (hx : sigma x ∈ U) {k : ℝ}
    (hJ : (x, aax ((aEY g Q hQ).c7 f) (sigma x)) ∈
      dpQ sigma k)
    (u v : Qe (𝓡 2) x)
    (acN : 0 < g.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
      (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u) *
      g.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v)
        (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v) -
      (g.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
        (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v)) ^ 2) :
    k * Q < D.oH (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
      (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v) := by
  let gQ := aEY g Q hQ
  let DQ := byK g D Q hQ
  have wHV : 0 < gQ.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
      (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u) *
      gQ.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v)
        (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v) -
      (gQ.inner (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
        (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v)) ^ 2 := by
    simp only [gQ, dpM]
    nlinarith only [mul_pos (sq_pos_of_pos hQ) acN]
  have h := wHS oO gQ DQ hU hf hinv hx hJ
    u v wHV
  have jg := M13.dkO g gQ
    (Diffeomorph.refl (𝓡 3) M ∞) Q hQ (c2z hQ)
    D DQ (f (sigma x)) (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x u)
      (mfderiv (𝓡 2) (𝓡 3) (f ∘ sigma) x v)
  simp only [Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at jg
  rw [jg] at h
  exact (lt_div_iff₀ hQ).mp h
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ContinuousMap
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
def ppS
    {M : Type*} [Qb M] [Qc E M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {X : Type*} [Qb X] (f : C(X, M))
    (hmem : ∀ x, f x ∈ N.carrier) : C(X, aZ) :=
  ⟨fun x => (N.dD (f x)).1, continuous_iff_continuousAt.mpr
    (fun x => (dEf N (hmem x)).continuousAt.fst.comp
      f.continuous.continuousAt)⟩
theorem wH9 {k : ℝ} (hk : 0 < k) :
    ∃ oB : ℝ, 0 < oB ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
        [IsManifold (𝓡 3) ∞ M] [T2Space M]
        {g : RiemannianMetric 3 M} (N : d9 g), N.epsilon ≤ oB →
      ∀ (g0 : k5) (R : ℝ), 0 < R →
      ∀ (sphere : C(aZ, g0.metric.ball 0 R))
        (transport : C(g0.metric.ball 0 R, M)),
      (∀ x, transport x ∈ N.carrier) →
      ContMDiff (𝓡 2) (𝓡 3) ∞ (transport.comp sphere) →
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (transport.comp sphere) z)) →
      (∀ z, ∀ u v : TangentSpace (𝓡 2) z,
        let f := transport.comp sphere
        let Df := mfderiv (𝓡 2) (𝓡 3) f z
        let h := aZW N
        0 < h.inner (f z) (Df u) (Df u) * h.inner (f z) (Df v) (Df v) -
          (h.inner (f z) (Df u) (Df v)) ^ 2 →
          k < (cnj N).oH (f z) (Df u) (Df v)) →
      False := by
  obtain ⟨oB, aQs, j8⟩ := wHZ hk
  refine ⟨oB, aQs, ?_⟩
  intro M _ _ _ _ g N cQ g0 R hR sphere transport hmem hf ajq jG
  have hlocal := j8 N cQ (transport.comp sphere) hf
    (fun z => hmem (sphere z)) ajq jG
  apply wH5 g0 hR sphere
    (ppS N transport hmem)
  simpa only [ppS, ppQ,
    ContinuousMap.coe_mk, ContinuousMap.coe_comp, Function.comp_def] using hlocal
theorem wIa
    {M : Type*} [Qb M] [Qc E M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) (x : M)
    (u v : Qe (𝓡 3) x) :
    (0 < (aZW N).inner x u u * (aZW N).inner x v v -
      ((aZW N).inner x u v) ^ 2) ↔
    0 < g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := by
  simp only [aZW, dpM]
  rw [show (N.connection.aF N.center * g.inner x u u) *
      (N.connection.aF N.center * g.inner x v v) -
      (N.connection.aF N.center * g.inner x u v) ^ 2 =
      (N.connection.aF N.center) ^ 2 *
        (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) by ring]
  exact mul_pos_iff_of_pos_left (sq_pos_of_pos N.aiy)
theorem wIb
    {M : Type*} [Qb M] [Qc E M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {k Q : ℝ} (hk : 0 ≤ k) (hQ : N.connection.aF N.center ≤ Q)
    {x : M} {u v : Qe (𝓡 3) x}
    (jG : k < N.connection.oH x u v) :
    k / Q < (cnj N).oH x u v := by
  rw [wHY]
  exact (div_le_div_of_nonneg_left hk N.aiy hQ).trans_lt
    ((div_lt_div_iff_of_pos_right N.aiy).mpr jG)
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
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
noncomputable local instance ae9j : Qd
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9k : Ql ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9l : Qd
    (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9m : Ql ℝ
    (afh 3) := Prod.normedSpace
theorem ah5.lLQ {length : ℝ} {center : cZ}
    (N : ah5 length center) (z : aZ)
    (v : Qe (𝓡 2) z) :
    mfderiv (𝓡 2) (𝓡 3) (ah5.azv N) z v =
      mfderiv IC (𝓡 3) N.coordinate (z, 0) (v, 0) := by
  have hz : (z, (0 : ℝ)) ∈ univ ×ˢ Ioo (-length) length :=
    ⟨mem_univ z, neg_neg_of_pos N.length_pos, N.length_pos⟩
  have hN := (N.av5.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).mdifferentiableAt (by simp)
  have hinc : Qg (𝓡 2) IC (fun q : aZ => (q, (0 : ℝ))) z :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : mfderiv (𝓡 2) IC (fun q : aZ => (q, (0 : ℝ))) z =
      (ContinuousLinearMap.id ℝ E2).prod (0 : E2 →L[ℝ] ℝ) := by
    convert! mfderiv_prodMk (mdifferentiableAt_id (I := 𝓡 2) (x := z))
      (mdifferentiableAt_const (I := 𝓡 2) (c := (0 : ℝ))) using 1
    simp [TangentSpace]
  simp only [TangentSpace] at v ⊢
  change mfderiv (𝓡 2) (𝓡 3) (N.coordinate ∘ fun q => (q, (0 : ℝ))) z v = _
  rw [mfderiv_comp z hN hinc, hd]
  rfl
theorem ah5.wIc {length : ℝ} {center : cZ}
    (N : ah5 length center) (z : aZ) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 3) (ah5.azv N) z) := by
  have hz : (z, (0 : ℝ)) ∈ univ ×ˢ Ioo (-length) length :=
    ⟨mem_univ z, neg_neg_of_pos N.length_pos, N.length_pos⟩
  have hd := (jOi N).isLocalDiffeomorphAt IC (𝓡 3) ∞ hz
  have hinv : (mfderiv IC (𝓡 3) N.coordinate (z, 0)).IsInvertible :=
    ⟨hd.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  intro u v h
  rw [ah5.lLQ, ah5.lLQ] at h
  exact congrArg Prod.fst (hinv.injective h)
theorem ah5.ppT
    {length : ℝ} {center : cZ}
    (N : ah5 length center) (z : aZ) (v : E2) :
    cbT (ah5.azv N) z z v =
      mfderiv IC (𝓡 3) N.coordinate (z, 0) (v, 0) := by
  simp only [TangentSpace]
  change cbT (fun z => N.coordinate (z, 0)) z z v = _
  rw [ppR (ah5.gEX N) z
    (mem_chart_source E2 z),
    M36.gEU]
  exact ah5.lLQ N z v
theorem ppU
    {length : ℝ} {center : cZ}
    (N : ah5 length center) (z : aZ) (v : E) :
    mfderiv (𝓡 3) (𝓡 3) (dpP N z 0) 0 v =
      mfderiv IC (𝓡 3) N.coordinate (z, 0)
        (aDs v, ahr v) := by
  have hz : (z, (0 : ℝ)) ∈ univ ×ˢ Ioo (-length) length :=
    ⟨mem_univ z, neg_neg_of_pos N.length_pos, N.length_pos⟩
  have hN := (N.av5.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).mdifferentiableAt (by simp)
  have hL := (dcx z 0 0).mdifferentiableAt (by simp)
  have hNc : Qg IC (𝓡 3) N.coordinate (aw9 z 0 0) := by
    rwa [dTs]
  change mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ aw9 z 0) 0 v = _
  rw [mfderiv_comp 0 hNc hL]
  change mfderiv IC (𝓡 3) N.coordinate (aw9 z 0 0)
    (mfderiv (𝓡 3) IC (aw9 z 0) 0 v) = _
  rw [cJh, dTs, map_zero,
    ← aVm z, M36.gEU]
  rfl
theorem wId
    {length : ℝ} {center : cZ}
    (N : ah5 length center) (z : aZ)
    (g : RiemannianMetric 3 E) (D : aO g) {k : ℝ}
    (aby : aax (g.c7 (dpP N z 0)) 0 ∈
      cS1 k (e 0) (e 1)) :
    (z, aax g.jd (ah5.azv N z)) ∈
      dpQ (ah5.azv N) k := by
  let f := dpP N z 0
  have hzero : (0 : E) ∈ f.source := by
    rw [lLO]
    simp only [map_zero, add_zero, mem_Ioo]
    exact ⟨neg_neg_of_pos N.length_pos, N.length_pos⟩
  have h := ppO g D f.open_source f.contMDiffOn
    (fun x hx => ⟨(f.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩)
    hzero k (e 0) (e 1) aby
  have gBl : mfderiv (𝓡 3) (𝓡 3) f 0 (e 0) =
      cbT (ah5.azv N) z z (b 0) := by
    rw [ppU,
      ah5.ppT]
    congr 1
    exact b1T 0
  have jOj : mfderiv (𝓡 3) (𝓡 3) f 0 (e 1) =
      cbT (ah5.azv N) z z (b 1) := by
    rw [ppU,
      ah5.ppT]
    congr 1
    exact b1T 1
  dsimp only at h
  rw [gBl, jOj, wIe] at h
  refine ⟨z, mem_chart_source E2 z, g.akx _, h.1, ?_⟩
  rw [dBT D]
  exact (lt_div_iff₀ h.1).mp h.2
theorem iqV {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (F : bY 3 E J) :
    Qu (fun p : ℝ × E => aax
      (F.metric p.1).jd p.2) (J ×ˢ univ) := by
  let B : ℝ × E → aaT 3 := fun p => (F.metric p.1).jd p.2
  have hid (g : RiemannianMetric 3 E) : g.c7 id = g.jd := by
    ext y v w
    simp only [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  have h0 : Qj ℝ ∞ B (J ×ˢ univ) := by
    simpa only [hid] using bdY F isOpen_univ
      (contMDiff_id.contMDiffOn (s := univ))
  have h1 := fTF h0 hJ isOpen_univ
  have h2 := fTF h1 hJ isOpen_univ
  exact h0.continuousOn.prodMk (h1.continuousOn.prodMk h2.continuousOn)
theorem jNQ {g0 : k5}
    (S : agj g0) {theta : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) :
    ∃ length : ℝ, ∃ center : cZ,
      ∃ N : ah5 length center,
      ∃ delta : ℝ, 0 < delta ∧
      ∀ t ∈ Icc (0 : ℝ) theta, ∀ z : aZ, ∀ J : afh 3,
        ‖J - aax (S.flow.metric t).jd
          (ah5.azv N z)‖ ≤ delta →
          (z, J) ∈ dpQ (ah5.azv N) (1 / 4) := by
  obtain ⟨epsilon, _hepsilon, center, N, aby⟩ :=
    wHO S (C := 1) zero_lt_one aWv lX
  have hsub : Icc (0 : ℝ) theta ⊆ Ico (0 : ℝ) S.flow.base.lifetime := by
    rw [S.aNY]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt lX⟩
  have hc : Qu (fun p : ℝ × aZ =>
      aax (S.flow.metric p.1).jd
        (ah5.azv N p.2)) (Icc (0 : ℝ) theta ×ˢ univ) :=
    (iqV
    (uniqueDiffOn_Ico 0 S.flow.base.lifetime) S.flow.base.flow).comp
      (continuous_fst.prodMk
        ((ah5.azv N).continuous.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hsub hp.1, mem_univ _⟩)
  obtain ⟨delta, hdelta, aas⟩ := wH8
    (ah5.gEX N) (1 / 4) isCompact_Icc
    (fun t z => aax (S.flow.metric t).jd
      (ah5.azv N z)) hc
    (fun t ht z => wId N z
      (S.flow.metric t) (S.flow.connection t) (aby t ht z).2)
  exact ⟨epsilon⁻¹, center, N, delta, hdelta, aas⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace Poincare.Analysis.Calculus
theorem kSO
    {E F G : Type*} [Qd E] [Ql ℝ E]
    [Qd F] [Ql ℝ F]
    [Qd G] [Ql ℝ G]
    (L : E →L[ℝ] F) {f : F → G} {x : E}
    (hf : Qx ℝ ∞ f (L x)) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (f ∘ L) x‖ ≤
      ‖iteratedFDeriv ℝ m f (L x)‖ * ‖L‖ ^ m := by
  rw [dyJ L hf]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ m f (L x)).norm_compContinuousLinearMap_le (fun _ : Fin m => L)
theorem tj5
    {E F G : Type*} [Qd E] [Ql ℝ E]
    [Qd F] [Ql ℝ F]
    [Qd G] [Ql ℝ G]
    {f : E → F →L[ℝ] G} {g : E → F} {x : E}
    (hf : Qx ℝ ∞ f x) (hg : Qx ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => f y (g y)) x‖ ≤
      ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l f x‖ * ‖iteratedFDeriv ℝ (m - l) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := norm_iteratedFDerivWithin_clm_apply
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
theorem tj6
    {E H : Type*} [Qd E] [Ql ℝ E]
    [Qd H] [InnerProductSpace ℝ H]
    {f g : E → H} {x : E}
    (hf : Qx ℝ ∞ f x) (hg : Qx ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => inner ℝ (f y) (g y)) x‖ ≤
      ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l f x‖ * ‖iteratedFDeriv ℝ (m - l) g x‖ := by
  have h := fGD (innerSL ℝ) hf hg m
  exact h.trans (mul_le_of_le_one_left
    (Finset.sum_nonneg fun _ _ => by positivity) (norm_innerSL_le (𝕜 := ℝ)))
end Poincare.Analysis.Calculus
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel Poincare.Analysis.Calculus
variable {n d : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qk M] [Qq M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
theorem tj7
    (D : aO g) (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qi E M)
    (he₁ : Qh (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (ckT : Qh (𝓡 n) (𝓡 n) ∞ e₁.symm e₁.target)
    (he₂ : Qh (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    (eKg : Qh (𝓡 n) (𝓡 n) ∞ e₂.symm e₂.target)
    {V₁ V₂ : Set E} (hV₁ : IsOpen V₁) (hc₁ : Qo (closure V₁))
    (hs₁ : closure V₁ ⊆ e₁.source)
    (hV₂ : IsOpen V₂) (hc₂ : Qo (closure V₂)) (hs₂ : closure V₂ ⊆ e₂.source)
    {K : Set F} (hK : Qo K) (hX : X '' K ⊆ V₁) (hY : Y '' K ⊆ V₂)
    {a : ℝ} (ha : 0 < a) (hT : ∀ z ∈ K, 3 * a ≤ T z) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set M} (S : Poincare.Manifold.auB n Ω),
      e₁ '' V₁ ⊆ Ω → e₂ '' V₂ ⊆ Ω → ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (eKf D S T X Y e₁ e₂) z‖ ≤ C := by
  obtain ⟨A, hA, hAb⟩ := n8i
    D e₁ he₁ ckT hV₁ hc₁ hs₁ (hK.image X.continuous) hX 0 m ha
  obtain ⟨B, hB, hBb⟩ := n8i
    D e₂ he₂ eKg hV₂ hc₂ hs₂ (hK.image Y.continuous) hY 0 m ha
  let Q (j : ℕ) : ℝ := ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
    ((l.factorial / a ^ l) * ‖T‖ ^ l) * (B * ‖Y‖ ^ (j - l))
  let C : ℝ := ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
    (A * ‖X‖ ^ l) * Q (m - l)
  have hQ (j : ℕ) : 0 ≤ Q j := Finset.sum_nonneg (fun _ _ => by positivity)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨C + 1, by positivity, ?_⟩
  intro Ω S hΩ₁ hΩ₂ z hz
  let H := Lp ℝ 2 (g.e6.restrict Ω)
  let R₁ : E → H := fun w => aOk (av1 D S 0 a ha) (e₁ w)
  let R₂ : E → H := fun w => aOk (av1 D S 0 a ha) (e₂ w)
  let P : ℝ → H →L[ℝ] H := a2F D Ω
    (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure 0
  have hxV := hX (mem_image_of_mem X hz)
  have hyV := hY (mem_image_of_mem Y hz)
  have hxs := hs₁ (subset_closure hxV)
  have hys := hs₂ (subset_closure hyV)
  have hxΩ := hΩ₁ (mem_image_of_mem e₁ hxV)
  have hyΩ := hΩ₂ (mem_image_of_mem e₂ hyV)
  have hRx : Qx ℝ ∞ R₁ (X z) := contMDiffAt_iff_contDiffAt.mp
    (((jmL D S 0 a ha).contMDiffAt
      (S.isOpen.mem_nhds hxΩ)).comp (X z) (he₁.contMDiffAt (e₁.open_source.mem_nhds hxs)))
  have hRy : Qx ℝ ∞ R₂ (Y z) := contMDiffAt_iff_contDiffAt.mp
    (((jmL D S 0 a ha).contMDiffAt
      (S.isOpen.mem_nhds hyΩ)).comp (Y z) (he₂.contMDiffAt (e₂.open_source.mem_nhds hys)))
  have ht : a ≤ T z - 2 * a := by linarith [hT z hz]
  have hPt : Qx ℝ ∞ P (T z - 2 * a) :=
    (kSP D S 0).contDiffAt
      (isOpen_Ioi.mem_nhds (ha.trans_le ht))
  have hPs : Qx ℝ ∞ (fun t => P (t - 2 * a)) (T z) :=
    hPt.comp (T z) (contDiffAt_id.sub contDiffAt_const)
  have hPc : Qx ℝ ∞ (fun w => P (T w - 2 * a)) z :=
    hPs.comp z T.contDiff.contDiffAt
  have tj8 := hRx.comp z X.contDiff.contDiffAt
  have n8j := hRy.comp z Y.contDiff.contDiffAt
  have hxb (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (R₁ ∘ X) z‖ ≤ A * ‖X‖ ^ j :=
    (kSO X hRx j).trans
      (mul_le_mul_of_nonneg_right
        (hAb S hΩ₁ le_rfl j hj (X z) (mem_image_of_mem X hz)) (by positivity))
  have hyb (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (R₂ ∘ Y) z‖ ≤ B * ‖Y‖ ^ j :=
    (kSO Y hRy j).trans
      (mul_le_mul_of_nonneg_right
        (hBb S hΩ₂ le_rfl j hj (Y z) (mem_image_of_mem Y hz)) (by positivity))
  have hpb (j : ℕ) :
      ‖iteratedFDeriv ℝ j (fun w => P (T w - 2 * a)) z‖ ≤
        (j.factorial / a ^ j) * ‖T‖ ^ j := by
    have hh := kSO T hPs j
    rw [iteratedFDeriv_comp_sub] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Nat.zero_add] using tj9 D S j 0 ha ht
  have hqb (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun w => P (T w - 2 * a) (R₂ (Y w))) z‖ ≤ Q j := by
    apply (tj5 hPc n8j j).trans
    apply Finset.sum_le_sum
    intro l hl
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hpb l) (by positivity))
      (hyb (j - l) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
  have heq : eKf D S T X Y e₁ e₂ =ᶠ[𝓝 z]
      (fun w => inner ℝ (R₁ (X w)) (P (T w - 2 * a) (R₂ (Y w)))) := by
    have htz : 2 * a < T z := by linarith [hT z hz]
    filter_upwards [(isOpen_lt continuous_const T.continuous).mem_nhds htz] with w hw
    exact tka D S ha hw _ _
  rw [(heq.iteratedFDeriv ℝ m).self_of_nhds]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one : C ≤ C + 1)
  apply (tj6 tj8 (hPc.clm_apply n8j) m).trans
  apply Finset.sum_le_sum
  intro l hl
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (hxb l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))) (by positivity))
    (hqb (m - l) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
theorem tkb
    (D : aO g) (_hc : mC g) {k : ℝ} (_hk : 0 ≤ k)
    (_hRic : ∀ x (v : Qe (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qi E M)
    (he₁ : Qh (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (ckT : Qh (𝓡 n) (𝓡 n) ∞ e₁.symm e₁.target)
    (he₂ : Qh (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    (eKg : Qh (𝓡 n) (𝓡 n) ∞ e₂.symm e₂.target) :
    ax4
      (c8F T X Y e₁ e₂)
      (fun q => eKf D (S q) T X Y e₁ e₂) := by
  intro K hK hKD m
  by_cases hne : K.Nonempty
  · have kSQ : K ⊆ c8F T X Y e₁ e₂ := hKD
    have hKX : X '' K ⊆ e₁.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (kSQ hz).2.1
    have hKY : Y '' K ⊆ e₂.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (kSQ hz).2.2
    obtain ⟨W₁, hW₁, tkd, tke⟩ :=
      exists_isOpen_superset_and_isCompact_closure (hK.image X.continuous)
    obtain ⟨V₁, hV₁, tkf, hA6⟩ :=
      (hK.image X.continuous).exists_isOpen_closure_subset
        ((e₁.open_source.inter hW₁).mem_nhdsSet.mpr
          (fun x hx => ⟨hKX hx, tkd hx⟩))
    obtain ⟨W₂, hW₂, tkg, tkh⟩ :=
      exists_isOpen_superset_and_isCompact_closure (hK.image Y.continuous)
    obtain ⟨V₂, hV₂, tki, kSR⟩ :=
      (hK.image Y.continuous).exists_isOpen_closure_subset
        ((e₂.open_source.inter hW₂).mem_nhdsSet.mpr
          (fun x hx => ⟨hKY hx, tkg hx⟩))
    have hc₁ : Qo (closure V₁) :=
      tke.of_isClosed_subset isClosed_closure
        (fun x hx => subset_closure (hA6 hx).2)
    have hc₂ : Qo (closure V₂) :=
      tkh.of_isClosed_subset isClosed_closure
        (fun x hx => subset_closure (kSR hx).2)
    have dyK : Qu T K := T.continuous.continuousOn
    obtain ⟨z₀, hz₀, hA7⟩ := hK.exists_isMinOn hne dyK
    have hmin : 0 < T z₀ := (kSQ hz₀).1
    let a : ℝ := T z₀ / 3
    have ha : 0 < a := by dsimp [a]; positivity
    have hTa : ∀ z ∈ K, 3 * a ≤ T z := by
      intro z hz
      rw [show 3 * a = T z₀ by dsimp [a]; ring]
      exact hA7 hz
    obtain ⟨C, _hC, hbound⟩ := tj7
      D T X Y e₁ e₂ he₁ ckT he₂ eKg hV₁ hc₁
        (fun x hx => (hA6 hx).1) hV₂ hc₂ (fun x hx => (kSR hx).1)
      hK tkf tki ha hTa m
    obtain ⟨q₁, hq₁⟩ := ((hc₁.image_of_continuousOn
      (e₁.continuousOn.mono fun z hz => (hA6 hz).1))).elim_directed_cover
      Ω (fun q => (S q).isOpen) (by rw [hcover]; exact subset_univ _)
      amW.directed_le
    obtain ⟨q₂, hq₂⟩ := ((hc₂.image_of_continuousOn
      (e₂.continuousOn.mono fun z hz => (kSR hz).1))).elim_directed_cover
      Ω (fun q => (S q).isOpen) (by rw [hcover]; exact subset_univ _)
      amW.directed_le
    refine ⟨C + 1, ?_⟩
    filter_upwards [eventually_ge_atTop (max q₁ q₂)] with q hq z hz
    have tkj : q₁ ≤ q := (le_max_left _ _).trans hq
    have tkk : q₂ ≤ q := (le_max_right _ _).trans hq
    have hΩ₁ : e₁ '' V₁ ⊆ Ω q :=
      (image_mono subset_closure).trans (hq₁.trans (amW tkj))
    have hΩ₂ : e₂ '' V₂ ⊆ Ω q :=
      (image_mono subset_closure).trans (hq₂.trans (amW tkk))
    exact (hbound (S q) hΩ₁ hΩ₂ z hz).trans (le_add_of_nonneg_right zero_le_one)
  · refine ⟨0, Eventually.of_forall ?_⟩
    intro q x hx
    exact (False.elim (hne ⟨x, hx⟩))
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.Elliptic.aXR
namespace PoincareMT.aO.Dirichlet
open Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qk M] [Qq M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tiD
    (D : aO g)
    (e : Qi E M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {V K : Set E} (hV : IsOpen V) (hVc : Qo (closure V))
    (hVs : closure V ⊆ e.source) (hK : Qo K) (hKV : K ⊆ V)
    (f : M → ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set M} (S : Poincare.Manifold.auB n Ω),
      e '' V ⊆ Ω → ∀ (φ : aep D Ω), (φ : M → ℝ) = f →
      ∀ {t : ℝ} (ht : 0 < t), ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun z => av1 D S 0 t ht
          (toDomainL2 D Ω (φ : aeI D Ω)) (e z) - f (e z)) x‖ ≤ C * t := by
  obtain ⟨P, hP, hKP, hPV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  have hPc : Qo (closure P) :=
    hVc.of_isClosed_subset isClosed_closure (hPV.trans subset_closure)
  have hPs : closure P ⊆ e.source := hPV.trans (subset_closure.trans hVs)
  obtain ⟨q, A, hA, hbound⟩ := jhu
    hV hP hPc hPV hK hKP (cfd g e)
    (dyG g e)
    (fun i j => (n7N e he hei i j).mono
      (subset_closure.trans hVs))
    (fun x hx => n7O e he hei (hVs (subset_closure hx)))
    (fun i => (n7P e he hei i).mono
      (subset_closure.trans hVs)) m
  obtain ⟨B, hB, jU⟩ :=
    g.tiF e he hei hP hPc hPs
  let T := ∑ j ∈ Finset.range (q + 1),
    (eLpNorm ((D.laplacian)^[j + 1] f) 2 g.e6).toReal
  have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => ENNReal.toReal_nonneg)
  refine ⟨A * B * (T + 1), mul_pos (mul_pos hA hB) (by positivity), ?_⟩
  intro Ω S hVΩ φ hφ t ht x hx
  subst f
  let u := fun y => av1 D S 0 t ht
    (toDomainL2 D Ω (φ : aeI D Ω)) y - φ y
  have hu : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Ω :=
    (fbT D S 0 t ht _).sub φ.smooth.contMDiffOn
  have huc : Qj ℝ ∞ (u ∘ e) V :=
    contMDiffOn_iff_contDiffOn.mp
      (hu.comp (he.mono (subset_closure.trans hVs)) (fun z hz => hVΩ ⟨z, hz, rfl⟩))
  have hPΩ : e '' P ⊆ Ω := (image_mono (subset_closure.trans hPV)).trans hVΩ
  have hnorm (j : ℕ) :
      (eLpNorm ((a3V (cfd g e)
        (dyG g e))^[j] (u ∘ e)) 2 (volume.restrict P)).toReal ≤
      B * (t * (eLpNorm ((D.laplacian)^[j + 1] (φ : M → ℝ)) 2 g.e6).toReal) := by
    have heq := n7Q D e he hei
      S.isOpen hu hP (subset_closure.trans hPs) hPΩ j
    have hae : ((a3V (cfd g e)
        (dyG g e))^[j] (u ∘ e)) =ᵐ[volume.restrict P]
        (fun z => ((D.laplacian)^[j] u) (e z)) := by
      filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
      exact heq hz
    rw [eLpNorm_congr_ae hae]
    obtain ⟨hmem, hnorm⟩ := tiG D S φ j ht
    exact ((jU Ω hPΩ _ hmem).2).trans
      (mul_le_mul_of_nonneg_left hnorm hB.le)
  apply (hbound huc x hx).trans
  calc
    _ ≤ A * ∑ j ∈ Finset.range (q + 1),
        B * (t * (eLpNorm ((D.laplacian)^[j + 1] (φ : M → ℝ)) 2 g.e6).toReal) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hnorm j)) hA.le
    _ = A * B * T * t := by
      simp only [T, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ A * B * (T + 1) * t := by gcongr; exact le_add_of_nonneg_right zero_le_one
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
namespace PoincareMT.q6
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem sRr :
    ∃ (χ : ℕ → aW → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ j, Qv ℝ ∞ (χ j) ∧ χ j =ᶠ[𝓝 0] 0 ∧
        (∀ z, 0 ≤ χ j z ∧ χ j z ≤ 1) ∧
        ∀ z ≠ 0, ‖fderiv ℝ (χ j) z‖ ≤ C / ‖z‖) ∧
      ∀ z ≠ 0, ∀ᶠ j in atTop, χ j z = 1 ∧ fderiv ℝ (χ j) z = 0 := by
  let b : ContDiffBump (0 : aW) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : Qv ℝ ∞ b := b.contDiff
  obtain ⟨A, hA⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  let B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBd (z : aW) : ‖fderiv ℝ b z‖ ≤ B := (hA z).trans (le_max_left _ _)
  let χ := fun (j : ℕ) (z : aW) => 1 - b (((j : ℝ) + 1) • z)
  have hd (j : ℕ) (z : aW) : fderiv ℝ (χ j) z =
      (-((j : ℝ) + 1)) • fderiv ℝ b (((j : ℝ) + 1) • z) := by
    have hh := (hasFDerivAt_const (1 : ℝ) z).sub
      (((hb.differentiable (by simp)) _).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul ((j : ℝ) + 1)))
    convert! hh.fderiv using 1
    ext v
    simp only [zero_sub, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, neg_mul, Pi.smul_apply, id_eq]
  refine ⟨χ, 2 * B, by positivity, fun j => ?_, fun z hz => ?_⟩
  · have hj : 0 < (j : ℝ) + 1 := by positivity
    have hsmooth : Qv ℝ ∞ (fun z : aW => ((j : ℝ) + 1) • z) :=
      (((j : ℝ) + 1) • ContinuousLinearMap.id ℝ aW).contDiff
    refine ⟨contDiff_const.sub (hb.comp hsmooth), ?_,
      (fun z => ⟨sub_nonneg.mpr b.le_one, sub_le_self _ b.nonneg⟩), ?_⟩
    · have hs : Tendsto (fun z : aW => ((j : ℝ) + 1) • z) (𝓝 0) (𝓝 0) := by
        simpa only [smul_zero] using
          hsmooth.continuous.tendsto (0 : aW)
      filter_upwards [b.eventuallyEq_one.comp_tendsto hs] with z hz
      change b (((j : ℝ) + 1) • z) = 1 at hz
      change 1 - b (((j : ℝ) + 1) • z) = 0
      rw [hz, sub_self]
    · intro z hz
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      by_cases hs : ‖((j : ℝ) + 1) • z‖ ≤ 2
      · have hs' : ((j : ℝ) + 1) * ‖z‖ ≤ 2 := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hj] using hs
        rw [hd, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hj]
        calc
          _ ≤ ((j : ℝ) + 1) * B := mul_le_mul_of_nonneg_left (hBd _) hj.le
          _ ≤ 2 * B / ‖z‖ := (le_div_iff₀ hn).mpr (by nlinarith only [hs', hB])
      · have hout : ((j : ℝ) + 1) • z ∉ tsupport (b : aW → ℝ) := by
          simpa only [b.tsupport_eq, mem_closedBall_zero_iff] using hs
        rw [hd, fderiv_of_notMem_tsupport (𝕜 := ℝ) hout, smul_zero, norm_zero]
        positivity
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (2 / ‖z‖))] with j hj
    have hs : 2 < ‖((j : ℝ) + 1) • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (j : ℝ) + 1)]
      have hh := (div_lt_iff₀ hn).mp hj
      nlinarith only [hh, hn]
    have hout : ((j : ℝ) + 1) • z ∉ tsupport (b : aW → ℝ) := by
      simpa only [b.tsupport_eq, mem_closedBall_zero_iff, not_le] using hs
    constructor
    · dsimp only [χ]
      rw [image_eq_zero_of_notMem_tsupport hout, sub_zero]
    · rw [hd, fderiv_of_notMem_tsupport (𝕜 := ℝ) hout, smul_zero]
private theorem nVE
    {E : Type*} [Qd E] [Ql ℝ E]
    {F : Fin 2 → aW → E →L[ℝ] ℝ} {b : aW → E →L[ℝ] ℝ} {r : ℝ}
    (hF : ∀ i, IntegrableOn (F i) (Metric.ball (0 : aW) r))
    (hb : IntegrableOn b (Metric.ball (0 : aW) r))
    (hFr : ∀ i, IntegrableOn (fun z => ‖F i z‖ / ‖z‖) (Metric.ball (0 : aW) r))
    (heq : ∀ η : aW → E, Qv ℝ ∞ η → Qn η →
      tsupport η ⊆ Metric.ball (0 : aW) r \ {0} →
      (∫ z in Metric.ball (0 : aW) r, b z (η z) +
        ∑ i : Fin 2, F i z (fderiv ℝ η z (EuclideanSpace.basisFun (Fin 2) ℝ i))) = 0)
    {η : aW → E} (hη : Qv ℝ ∞ η) (hηc : Qn η)
    (hηs : tsupport η ⊆ Metric.ball (0 : aW) r) :
    IntegrableOn (fun z => b z (η z) +
      ∑ i : Fin 2, F i z (fderiv ℝ η z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
        (Metric.ball (0 : aW) r) ∧
    (∫ z in Metric.ball (0 : aW) r, b z (η z) +
      ∑ i : Fin 2, F i z (fderiv ℝ η z (EuclideanSpace.basisFun (Fin 2) ℝ i))) = 0 := by
  obtain ⟨χ, C, hC, hχ, d3R⟩ := sRr
  obtain ⟨A, hA⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨D, hD⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hηc.fderiv (𝕜 := ℝ))
  have hA0 : 0 ≤ A := (norm_nonneg (η 0)).trans (hA 0)
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ η 0)).trans (hD 0)
  let v := fun (j : ℕ) (z : aW) => χ j z • η z
  have hv (j) : Qv ℝ ∞ (v j) := (hχ j).1.smul hη
  have hvc (j) : Qn (v j) := hηc.smul_left
  have hvs (j) : tsupport (v j) ⊆ Metric.ball (0 : aW) r \ {0} := by
    intro z hz
    refine ⟨hηs (tsupport_smul_subset_right (χ j) η hz), ?_⟩
    intro hz0
    have he : v j =ᶠ[𝓝 (0 : aW)] 0 := by
      filter_upwards [(hχ j).2.1] with y hy
      simp only [v, hy, Pi.zero_apply, zero_smul]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) (mem_singleton_iff.mp hz0 ▸ hz)
  have hd (j) (z : aW) (i : Fin 2) :
      fderiv ℝ (v j) z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        χ j z • fderiv ℝ η z (EuclideanSpace.basisFun (Fin 2) ℝ i) +
        fderiv ℝ (χ j) z (EuclideanSpace.basisFun (Fin 2) ℝ i) • η z := by
    rw [show v j = fun y => χ j y • η y from rfl,
      fderiv_fun_smul ((hχ j).1.differentiable (by simp) z) (hη.differentiable (by simp) z)]
    rfl
  have hval (j) (z : aW) : ‖v j z‖ ≤ A := by
    have hc : ‖χ j z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg ((hχ j).2.2.1 z).1]
      exact ((hχ j).2.2.1 z).2
    exact (norm_smul _ _).le.trans
      ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa using hA z))
  have hder (j) {z : aW} (hz : z ≠ 0) (i : Fin 2) :
      ‖fderiv ℝ (v j) z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ D + A * C / ‖z‖ := by
    have hc : ‖χ j z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg ((hχ j).2.2.1 z).1]
      exact ((hχ j).2.2.1 z).2
    have hdc : ‖fderiv ℝ (χ j) z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ C / ‖z‖ := by
      exact ((fderiv ℝ (χ j) z).le_opNorm _).trans
        (by simpa only [OrthonormalBasis.norm_eq_one, mul_one] using (hχ j).2.2.2 z hz)
    have hdη : ‖fderiv ℝ η z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ D := by
      exact ((fderiv ℝ η z).le_opNorm _).trans
        (by simpa only [OrthonormalBasis.norm_eq_one, mul_one] using hD z)
    rw [hd]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    have h1 := mul_le_mul hc hdη (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 1)
    have h2 := mul_le_mul hdc (hA z) (norm_nonneg _) (div_nonneg hC (norm_nonneg _))
    exact (add_le_add h1 h2).trans_eq (by ring)
  let L := fun (w : aW → E) (z : aW) => b z (w z) +
    ∑ i : Fin 2, F i z (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i))
  let H := fun z => A * ‖b z‖ + ∑ i : Fin 2,
    (D * ‖F i z‖ + (A * C) * (‖F i z‖ / ‖z‖))
  have hi : IntegrableOn H (Metric.ball (0 : aW) r) :=
    (hb.norm.const_mul A).add (integrable_finsetSum _ (fun i _ =>
      ((hF i).norm.const_mul D).add ((hFr i).const_mul (A * C))))
  have hm {w : aW → E} (hw : Qv ℝ ∞ w) :
      AEStronglyMeasurable (L w) (volume.restrict (Metric.ball (0 : aW) r)) := by
    have heval : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) := by fun_prop
    apply (heval.comp_aestronglyMeasurable
      (hb.aestronglyMeasurable.prodMk hw.continuous.aestronglyMeasurable)).add
    have hdw (i : Fin 2) : AEStronglyMeasurable
        (fun z => fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (volume.restrict (Metric.ball (0 : aW) r)) :=
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    simp only [Fin.sum_univ_two]
    exact (heval.comp_aestronglyMeasurable
      ((hF 0).aestronglyMeasurable.prodMk (hdw 0))).add
      (heval.comp_aestronglyMeasurable ((hF 1).aestronglyMeasurable.prodMk (hdw 1)))
  have hbound (j) {z : aW} (hz : z ≠ 0) : ‖L (v j) z‖ ≤ H z := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact ((b z).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (hval j z) (norm_nonneg _)).trans_eq (mul_comm _ _))
    · apply (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      exact ((F i z).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (hder j hz i) (norm_nonneg _)).trans_eq (by ring))
  have hlim {z : aW} (hz : z ≠ 0) :
      Tendsto (fun j => L (v j) z) atTop (𝓝 (L η z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [d3R z hz] with j hj
    simp only [L, v, hj.1, one_smul, hd, hj.2, zero_apply, zero_smul, add_zero]
  have hlim' : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : aW) r),
      Tendsto (fun j => L (v j) z) atTop (𝓝 (L η z)) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : aW))] with z hz
    exact hlim hz
  have aWT (j) : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : aW) r),
      ‖L (v j) z‖ ≤ H z := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : aW))] with z hz
    exact hbound j hz
  have ht := tendsto_integral_of_dominated_convergence H (fun j => hm (hv j)) hi aWT hlim'
  have hli : IntegrableOn (L η) (Metric.ball (0 : aW) r) := by
    apply hi.mono' (hm hη)
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : aW))] with z hz
    exact le_of_tendsto (hlim hz).norm (Eventually.of_forall (fun j => hbound j hz))
  refine ⟨hli, ?_⟩
  exact tendsto_nhds_unique ht (by
    simp only [L, heq (v _) (hv _) (hvc _) (hvs _)]
    exact tendsto_const_nhds)
private theorem nVF {a r : ℝ} (ha : -2 < a) :
    IntegrableOn (fun z : aW => ‖z‖ ^ a) (Metric.ball (0 : aW) r) := by
  have hm : Measurable (fun z : aW => ‖z‖ ^ a) := by fun_prop
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := -a) (by simp)
    (by simpa using neg_lt_neg ha) ?_ hm.aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      neg_neg, one_mul, le_refl])
private theorem sRs {E : Type*}
    [Qd E] [Ql ℝ E] {V : aW → E} {B κ r : ℝ}
    (hV : AEStronglyMeasurable V volume) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hbound : ∀ z ∈ Metric.ball (0 : aW) r \ {0},
      ‖V z‖ ^ 2 ≤ B * ‖z‖ ^ (κ - 2)) :
    IntegrableOn (fun z => ‖V z‖ / ‖z‖) (Metric.ball (0 : aW) r) := by
  have hi := (nVF (r := r)
    (a := (κ - 2) / 2 - 1) (by linarith only [hκ])).const_mul (B ^ (1 / 2 : ℝ))
  apply hi.mono'
    ((hV.norm.aemeasurable.div measurable_norm.aemeasurable).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne (0 : aW))] with z hz hne
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hh := Real.rpow_le_rpow (sq_nonneg ‖V z‖) (hbound z ⟨hz, hne⟩)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  have he : (‖V z‖ ^ 2) ^ (1 / 2 : ℝ) = ‖V z‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [he, Real.mul_rpow hB (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _)] at hh
  dsimp only [Pi.div_apply]
  rw [norm_div, norm_norm, norm_norm]
  apply (div_le_div_of_nonneg_right hh hn.le).trans_eq
  rw [Real.rpow_sub hn, Real.rpow_one,
    show (κ - 2) * (1 / 2 : ℝ) = (κ - 2) / 2 by ring]
  ring
private theorem sRt {f h : aW → ℝ} {r : ℝ} (i : Fin 2)
    (hf : Qu f (Metric.closedBall (0 : aW) r))
    (hs : Qj ℝ ∞ f (Metric.ball (0 : aW) r \ {0}))
    (hi : IntegrableOn h (Metric.ball (0 : aW) r))
    (hd : ∀ z ∈ Metric.ball (0 : aW) r \ {0},
      h z = fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) :
    Poincare.Analysis.Sobolev.Weak.aaK i h f
      (Metric.ball (0 : aW) r) := by
  classical
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : aW) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hfm : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : aW) r)) :=
    (hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : aW) r).bddAbove_image hf.norm
  have hfa : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : aW) r), ‖f z‖ ≤ A := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hA (mem_image_of_mem _ (Metric.ball_subset_closedBall hz))
  have hfi : IntegrableOn f (Metric.ball (0 : aW) r) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hfm A hfa)
  have hfr : IntegrableOn (fun z => ‖f z‖ / ‖z‖) (Metric.ball (0 : aW) r) := by
    apply ((nVF (r := r) (a := -1) (by norm_num)).const_mul A).mono'
      ((hfm.norm.aemeasurable.div measurable_norm.aemeasurable).aestronglyMeasurable)
    filter_upwards [hfa] with z hz
    dsimp only [Pi.div_apply]
    rw [norm_div, norm_norm, norm_norm, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hz (norm_nonneg _)
  let b := fun z => h z • ContinuousLinearMap.id ℝ ℝ
  let F := fun (j : Fin 2) z => (if j = i then f z else 0) • ContinuousLinearMap.id ℝ ℝ
  have hb : IntegrableOn b (Metric.ball (0 : aW) r) := hi.smul_const _
  have hF (j : Fin 2) : IntegrableOn (F j) (Metric.ball (0 : aW) r) := by
    dsimp only [IntegrableOn, F]
    by_cases hj : j = i
    · simp only [if_pos hj]
      exact hfi.smul_const (ContinuousLinearMap.id ℝ ℝ)
    · simp only [if_neg hj, zero_smul]
      exact integrable_zero aW (ℝ →L[ℝ] ℝ)
        (volume.restrict (Metric.ball (0 : aW) r))
  have hFr (j : Fin 2) : IntegrableOn (fun z => ‖F j z‖ / ‖z‖)
      (Metric.ball (0 : aW) r) := by
    by_cases hj : j = i
    · simpa only [F, if_pos hj, norm_smul, ContinuousLinearMap.norm_id, mul_one] using hfr
    · simp only [F, if_neg hj, zero_smul, norm_zero, zero_div]
      exact integrable_zero _ _ _
  have hL (w : aW → ℝ) (z : aW) : b z (w z) +
      ∑ j : Fin 2, F j z (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
        h z * w z + f z * fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    fin_cases i <;> simp [F, b, Fin.sum_univ_two]
  have heq (w : aW → ℝ) (hw : Qv ℝ ∞ w) (hwc : Qn w)
      (hws : tsupport w ⊆ Metric.ball (0 : aW) r \ {0}) :
      (∫ z in Metric.ball (0 : aW) r, b z (w z) +
        ∑ j : Fin 2, F j z (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ j))) = 0 := by
    let q := fun z => f z * w z
    have hqs : Function.support q ⊆ tsupport w := by
      intro z hz
      apply subset_tsupport
      intro hzero
      exact hz (by simp only [q, hzero, mul_zero])
    have hqt : tsupport q ⊆ tsupport w := closure_minimal hqs (isClosed_tsupport w)
    have hq : Qv ℝ ∞ q := jh7 (isClosed_tsupport w)
      (Metric.isOpen_ball.sdiff isClosed_singleton) hws (hs.mul hw.contDiffOn) hqs
    have hqc : Qn q := hwc.mul_left
    have hder (z : aW) : fderiv ℝ q z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        h z * w z + f z * fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      by_cases hz : z ∈ tsupport w
      · have hfs := hs.contDiffAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds (hws hz))
        rw [hd z (hws hz), show q = fun y => f y * w y from rfl,
          fderiv_fun_mul (hfs.differentiableAt (by simp)) (hw.differentiable (by simp) z)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      · rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hz (hqt h)),
          image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
        simp only [zero_apply, mul_zero, add_zero]
    simp_rw [hL, ← hder]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hz ((hws (hqt h)).1)), zero_apply])]
    exact jh8 hq hqc _
  intro w hw hwc hws
  obtain ⟨_, hz⟩ := nVE hF hb hFr heq hw hwc hws
  simp_rw [hL] at hz
  have hg : IntegrableOn (fun z => h z * w z) (Metric.ball (0 : aW) r) := by
    dsimp only [IntegrableOn]
    simpa only [smul_eq_mul] using
      hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hw.continuous hwc
  have hg' : IntegrableOn
      (fun z => f z * fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (Metric.ball (0 : aW) r) := by
    dsimp only [IntegrableOn]
    simpa only [smul_eq_mul] using
      hfi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hwc.fderiv_apply ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i))
  rw [integral_add hg hg'] at hz
  simp only [EuclideanSpace.basisFun_apply] at hz
  linarith only [hz]
local instance aeYo : Qd
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYp : Ql ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeYq : Qd
    (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYr : Ql ℝ
    (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1600000 in
private theorem sRu (g : RiemannianMetric n M) (p : M)
    {u : aW → EuclideanSpace ℝ (Fin n)} {r q B κ : ℝ}
    (hu : ContinuousOn u (Metric.closedBall (0 : aW) r))
    (hrange : MapsTo u (Metric.closedBall (0 : aW) r) (extChartAt (𝓡 n) p).target)
    (hq : 2 < q) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hV : ∀ i : Fin 2, MemLp
      (fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : aW) r)))
    (hpow : ∀ z ∈ Metric.ball (0 : aW) r \ {0}, ∀ i : Fin 2,
      ‖fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 ≤ B * ‖z‖ ^ (κ - 2)) :
    let G := g.c7 (extChartAt (𝓡 n) p).symm
    let V := fun i z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)
    let F := fun i z => (2 : ℝ) • G (u z) (V i z)
    let b := fun z => ∑ i : Fin 2, ((fderiv ℝ G (u z)).flip (V i z)).flip (V i z)
    (∀ i, IntegrableOn (F i) (Metric.ball (0 : aW) r)) ∧
      IntegrableOn b (Metric.ball (0 : aW) r) ∧
      ∀ i, IntegrableOn (fun z => ‖F i z‖ / ‖z‖) (Metric.ball (0 : aW) r) := by
  let E := EuclideanSpace ℝ (Fin n)
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  let V := fun i z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let F := fun i z => (2 : ℝ) • G (u z) (V i z)
  let b := fun z => ∑ i : Fin 2, ((fderiv ℝ G (u z)).flip (V i z)).flip (V i z)
  let μ := volume.restrict (Metric.ball (0 : aW) r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hGc : ContinuousOn (fun z => G (u z)) (Metric.closedBall (0 : aW) r) :=
    (g.apf p).continuousOn.comp hu hrange
  have hDc : ContinuousOn (fun z => fderiv ℝ G (u z))
      (Metric.closedBall (0 : aW) r) :=
    ((g.apf p).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target p) (by simp)).comp hu hrange
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : aW) r).bddAbove_image hGc.norm
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : aW) r).bddAbove_image hDc.norm
  let C := max A (max D 0)
  have hC : 0 ≤ C := (le_max_right D 0).trans (le_max_right A _)
  have hc (z : aW) (hz : z ∈ Metric.ball (0 : aW) r) :
      ‖G (u z)‖ ≤ C ∧ ‖fderiv ℝ G (u z)‖ ≤ C := by
    have hz' := Metric.ball_subset_closedBall hz
    exact ⟨(hA (mem_image_of_mem _ hz')).trans (le_max_left _ _),
      (hD (mem_image_of_mem _ hz')).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hGm : AEStronglyMeasurable (fun z => G (u z)) μ :=
    (hGc.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hDm : AEStronglyMeasurable (fun z => fderiv ℝ G (u z)) μ :=
    (hDc.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hVm (i : Fin 2) : AEStronglyMeasurable (V i) volume :=
    (measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable
  have hV2 (i : Fin 2) : MemLp (V i) 2 μ := (hV i).mono_exponent
    (by simpa using ENNReal.ofReal_le_ofReal hq.le)
  have hVi (i : Fin 2) : Integrable (V i) μ := (hV2 i).integrable (by norm_num)
  have hVs (i : Fin 2) : Integrable (fun z => ‖V i z‖ ^ 2) μ :=
    (hV2 i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hVr (i : Fin 2) : Integrable (fun z => ‖V i z‖ / ‖z‖) μ :=
    sRs (hVm i) hB hκ (fun z hz => hpow z hz i)
  have hFm (i : Fin 2) : AEStronglyMeasurable (F i) μ := by
    have hh : AEStronglyMeasurable (fun z => G (u z) (V i z)) μ :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        hGm (hV2 i).aestronglyMeasurable
    exact hh.const_smul (2 : ℝ)
  have nVG (i : Fin 2) {z : aW} (hz : z ∈ Metric.ball (0 : aW) r) :
      ‖F i z‖ ≤ (2 * C) * ‖V i z‖ := by
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left ((G (u z)).le_opNorm _) (by norm_num)).trans
      (by nlinarith [mul_le_mul_of_nonneg_right (hc z hz).1 (norm_nonneg (V i z))])
  have hbi (i : Fin 2) : AEStronglyMeasurable
      (fun z => ((fderiv ℝ G (u z)).flip (V i z)).flip (V i z)) μ := by
    have h0 : AEStronglyMeasurable (fun z => (fderiv ℝ G (u z)).flip) μ :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable hDm
    have h1 : AEStronglyMeasurable (fun z => (fderiv ℝ G (u z)).flip (V i z)) μ :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        h0 (hV2 i).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z => ((fderiv ℝ G (u z)).flip (V i z)).flip) μ :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_aestronglyMeasurable h1
    exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      h2 (hV2 i).aestronglyMeasurable
  have hbm : AEStronglyMeasurable b μ := by
    dsimp only [b]
    simp only [Fin.sum_univ_two]
    exact (hbi 0).add (hbi 1)
  have sRv {z : aW} (hz : z ∈ Metric.ball (0 : aW) r) :
      ‖b z‖ ≤ ∑ i : Fin 2, C * ‖V i z‖ ^ 2 := by
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    calc
      _ ≤ ‖((fderiv ℝ G (u z)).flip (V i z)).flip‖ * ‖V i z‖ :=
        (((fderiv ℝ G (u z)).flip (V i z)).flip).le_opNorm _
      _ = ‖(fderiv ℝ G (u z)).flip (V i z)‖ * ‖V i z‖ := by
        rw [ContinuousLinearMap.opNorm_flip]
      _ ≤ (‖(fderiv ℝ G (u z)).flip‖ * ‖V i z‖) * ‖V i z‖ :=
        mul_le_mul_of_nonneg_right (((fderiv ℝ G (u z)).flip).le_opNorm _) (norm_nonneg _)
      _ ≤ C * ‖V i z‖ ^ 2 := by
        rw [ContinuousLinearMap.opNorm_flip]
        nlinarith [mul_le_mul_of_nonneg_right (hc z hz).2 (sq_nonneg ‖V i z‖)]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · apply ((hVi i).norm.const_mul (2 * C)).mono' (hFm i)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact nVG i hz
  · have hsum : Integrable (fun z => ∑ i : Fin 2, C * ‖V i z‖ ^ 2) μ :=
      integrable_finsetSum _ (fun i _ => (hVs i).const_mul C)
    apply hsum.mono' hbm
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact sRv hz
  · apply ((hVr i).const_mul (2 * C)).mono'
      (((hFm i).norm.aemeasurable.div measurable_norm.aemeasurable).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    dsimp only [Pi.div_apply]
    rw [norm_div, norm_norm, norm_norm]
    exact (div_le_div_of_nonneg_right (nVG i hz) (norm_nonneg _)).trans_eq (by ring)
open abq ah8 aRH
set_option maxHeartbeats 1600000 in
private theorem sRw (g : RiemannianMetric n M) (p : M)
    {u : aW → EuclideanSpace ℝ (Fin n)} {r q B κ : ℝ}
    (hu : ContinuousOn u (Metric.closedBall (0 : aW) r))
    (hus : ContDiffOn ℝ ∞ u (Metric.ball (0 : aW) r \ {0}))
    (hrange : MapsTo u (Metric.closedBall (0 : aW) r) (extChartAt (𝓡 n) p).target)
    (hq : 2 < q) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hV : ∀ i : Fin 2, MemLp
      (fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : aW) r)))
    (hpow : ∀ z ∈ Metric.ball (0 : aW) r \ {0}, ∀ i : Fin 2,
      ‖fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 ≤ B * ‖z‖ ^ (κ - 2))
    (ai3 : ∀ z ∈ Metric.ball (0 : aW) r \ {0},
      let Γ := aaZ (g.c7 (extChartAt (𝓡 n) p).symm)
      ∑ i : Fin 2, aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0)
    {η : aW → EuclideanSpace ℝ (Fin n)}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball (0 : aW) r) :
    let V := fun i z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)
    IntegrableOn (a6l g p 1 u V η) (Metric.ball (0 : aW) r) ∧
      (∫ z in Metric.ball (0 : aW) r, a6l g p 1 u V η z) = 0 := by
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  let Γ := aaZ G
  let V := fun i z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let F := fun i z => (2 : ℝ) • G (u z) (V i z)
  let b := fun z => ∑ i : Fin 2, ((fderiv ℝ G (u z)).flip (V i z)).flip (V i z)
  let O := Metric.ball (0 : aW) r \ {0}
  have hO : IsOpen O := Metric.isOpen_ball.sdiff isClosed_singleton
  have ht (z : aW) (hz : z ∈ O) : u z ∈ (extChartAt (𝓡 n) p).target :=
    hrange (Metric.ball_subset_closedBall hz.1)
  have hG (z : aW) (hz : z ∈ O) : ContDiffAt ℝ ∞ G (u z) :=
    (g.apf p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds (ht z hz))
  have hΓ (z : aW) (hz : z ∈ O) : ContDiffAt ℝ ∞ Γ (u z) :=
    aOg (hG z hz) (g.aDh p (ht z hz))
  have lV (z : aW) (hz : z ∈ O) : cOJ G Γ (u z) :=
    cYl g p (ht z hz)
  have hL (w : aW → EuclideanSpace ℝ (Fin n)) (z : aW) :
      a6l g p 1 u V w z = b z (w z) +
        ∑ i : Fin 2, F i z (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    simp only [a6l, sub_self, Real.rpow_zero, one_mul]
    change (∑ i : Fin 2, fderiv ℝ G (u z) (w z) (V i z) (V i z)) +
      2 * ∑ i : Fin 2, G (u z) (V i z)
        (fderiv ℝ w z (EuclideanSpace.single i 1)) = _
    simp only [b, F, Fin.sum_univ_two, add_apply, ContinuousLinearMap.flip_apply,
      smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    ring
  obtain ⟨hFi, hbi, sRx⟩ := sRu g p hu hrange hq hB hκ hV hpow
  have heq (w : aW → EuclideanSpace ℝ (Fin n))
      (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ O) :
      (∫ z in Metric.ball (0 : aW) r, b z (w z) +
        ∑ i : Fin 2, F i z (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i))) = 0 := by
    let P := fun z => ∑ i : Fin 2, G (u z)
      (aco Γ u w (EuclideanSpace.basisFun (Fin 2) ℝ i) z) (V i z)
    have hi := kMj (μ := volume)
      (EuclideanSpace.basisFun (Fin 2) ℝ) hO hus hw.contDiffOn hG hΓ lV hwc hws
    have hzero (z : aW) : G (u z) (w z)
        (∑ i : Fin 2, aco Γ u (V i) (EuclideanSpace.basisFun (Fin 2) ℝ i) z) = 0 := by
      by_cases hz : z ∈ O
      · rw [ai3 z hz]
        exact map_zero _
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hws h)), map_zero, zero_apply]
    have hPi : (∫ z, P z) = 0 := by
      have hh := hi.2.2
      change (∫ z, P z) = -(∫ z, G (u z) (w z)
        (∑ i : Fin 2, aco Γ u (V i) (EuclideanSpace.basisFun (Fin 2) ℝ i) z)) at hh
      simpa only [hzero, integral_zero, neg_zero] using hh
    have hpoint (z : aW) : b z (w z) +
        ∑ i : Fin 2, F i z (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 2 * P z := by
      by_cases hz : z ∈ O
      · have hterm (i : Fin 2) : fderiv ℝ G (u z) (w z) (V i z) (V i z) +
            2 * G (u z) (V i z) (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            2 * G (u z) (aco Γ u w (EuclideanSpace.basisFun (Fin 2) ℝ i) z)
              (V i z) := by
          rw [lV z hz (w z) (V i z) (V i z)]
          have hsym (a c : EuclideanSpace ℝ (Fin n)) : G (u z) a c = G (u z) c a := g.symm _ _ _
          have kMz := c7E g p (u z) (w z) (V i z)
          dsimp only [bp4]
          rw [kMz, hsym (V i z) (Γ (u z) (V i z) (w z)),
            hsym (V i z) (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 2) ℝ i))]
          simp only [map_add, add_apply]
          dsimp only [Γ, G, V]
          ring
        have h0 := hterm 0
        have h1 := hterm 1
        simp only [b, F, P, Fin.sum_univ_two, add_apply, ContinuousLinearMap.flip_apply,
          smul_apply, smul_eq_mul]
        linarith only [h0, h1]
      · have hwz := image_eq_zero_of_notMem_tsupport (fun h => hz (hws h))
        have hwd := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hz (hws h))
        simp only [b, F, P, hwz, hwd, bp4, zero_apply, map_zero,
          add_zero, Finset.sum_const_zero, mul_zero]
    simp_rw [hpoint]
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      have hnot : z ∉ tsupport w := fun h => hz (hws h).1
      simp only [P, bp4, image_eq_zero_of_notMem_tsupport hnot,
        fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot, zero_apply, map_zero, add_zero,
        Finset.sum_const_zero]), hPi, mul_zero]
  obtain ⟨hi, hz⟩ := nVE hFi hbi sRx heq hη hηc hηs
  exact ⟨hi.congr_fun (fun z _ => (hL η z).symm) measurableSet_ball,
    (setIntegral_congr_fun measurableSet_ball (fun z _ => hL η z)).trans hz⟩
set_option maxHeartbeats 1600000 in
theorem sK6 [CompactSpace M] [T2Space M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) {φ : aW → M}
    (hφ : ContMDiffOn (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0}))
    (ai3 : ∀ b : M, ∀ z ∈ Metric.ball (0 : aW) 1 \ {0},
      φ z ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0)
    (hfinite : IntegrableOn (agl g φ) (Metric.ball (0 : aW) 1 \ {0})) :
    ∃ (p : M) (r q : ℝ), 0 < r ∧ r < 1 ∧ 2 < q ∧
      let ψ := Function.update φ 0 p
      let u := extChartAt (𝓡 n) p ∘ ψ
      let V := fun i z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)
      ContinuousOn ψ (Metric.ball (0 : aW) 1) ∧
      MapsTo ψ (Metric.closedBall (0 : aW) r) (extChartAt (𝓡 n) p).source ∧
      ContinuousOn u (Metric.closedBall (0 : aW) r) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : aW) r)) ∧
      (∀ i : Fin 2, MemLp (V i) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : aW) r))) ∧
      (∀ (i : Fin 2) (a : Fin n),
        Poincare.Analysis.Sobolev.Weak.aaK i
          (fun z => V i z a) (fun z => u z a) (Metric.ball (0 : aW) r)) ∧
      ∀ η : aW → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ Metric.ball (0 : aW) r →
        IntegrableOn (a6l g p 1 u V η) (Metric.ball (0 : aW) r) ∧
          (∫ z in Metric.ball (0 : aW) r, a6l g p 1 u V η z) = 0 := by
  classical
  obtain ⟨p, r, q, B, κ, hr, hr1, hq, hB, hκ, hp, hmap, huc, hum, hVm, hpow⟩ :=
    sRp D hφ ai3 hfinite
  let ψ := Function.update φ 0 p
  let u := extChartAt (𝓡 n) p ∘ ψ
  let V := fun i z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have he {z : aW} (hz : z ≠ 0) : ψ =ᶠ[𝓝 z] φ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    exact Function.update_of_ne hy p φ
  have hup {z : aW} (hz : z ∈ Metric.ball (0 : aW) r \ {0}) :
      ContDiffAt ℝ ∞ u z := by
    have hs := (hφ.contMDiffAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
      ⟨Metric.ball_subset_ball hr1.le hz.1, hz.2⟩)).congr_of_eventuallyEq (he hz.2)
    have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (ψ z) :=
      contMDiffAt_extChartAt' (by
        simpa only [extChartAt_source] using (hmap (Metric.ball_subset_closedBall hz.1)))
    exact contMDiffAt_iff_contDiffAt.mp (hc.comp z hs)
  have hus : ContDiffOn ℝ ∞ u (Metric.ball (0 : aW) r \ {0}) :=
    fun _ hz => (hup hz).contDiffWithinAt
  have htarget : MapsTo u (Metric.closedBall (0 : aW) r)
      (extChartAt (𝓡 n) p).target := fun _ hz => (extChartAt (𝓡 n) p).map_source (hmap hz)
  have hτ : ∀ z ∈ Metric.ball (0 : aW) r \ {0},
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) p).symm)
      ∑ i : Fin 2, ah8.aco Γ u (V i)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0 := by
    intro z hz
    let w := extChartAt (𝓡 n) p ∘ φ
    have hw : u =ᶠ[𝓝 z] w := (he hz.2).mono (fun y hy => congrArg (extChartAt (𝓡 n) p) hy)
    have hw' (i : Fin 2) : V i =ᶠ[𝓝 z]
        (fun y => fderiv ℝ w y (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      (hw.fderiv (𝕜 := ℝ)).mono (fun y hy =>
        congrArg (fun L : aW →L[ℝ] EuclideanSpace ℝ (Fin n) =>
          L (EuclideanSpace.basisFun (Fin 2) ℝ i)) hy)
    have hh := ai3 p z ⟨Metric.ball_subset_ball hr1.le hz.1, hz.2⟩
      (by rw [← (he hz.2).eq_of_nhds]; exact hmap (Metric.ball_subset_closedBall hz.1))
    dsimp only
    simp only [ah8.bp4, (hw' _).fderiv_eq,
      (hw' _).eq_of_nhds, hw.fderiv_eq, hw.eq_of_nhds]
    exact hh
  refine ⟨p, r, q, hr, hr1, hq, hp, hmap, huc, hum, hVm, ?_, ?_⟩
  · intro i a
    let μ := volume.restrict (Metric.ball (0 : aW) r)
    let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj a
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hi : Integrable (V i) μ := (hVm i).integrable
      (by simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ q by linarith only [hq]))
    apply sRt i (f := fun z => π (u z)) (h := fun z => π (V i z))
      (π.continuous.comp_continuousOn huc)
      (fun z hz => (π.contDiff.contDiffAt.comp z (hup hz)).contDiffWithinAt)
      (π.integrable_comp hi)
    intro z hz
    have hd := π.hasFDerivAt.comp z
      ((hup hz).differentiableAt (by simp)).hasFDerivAt
    change V i z a = fderiv ℝ (π ∘ u) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    rw [hd.fderiv]
    rfl
  · intro η hη hηc hηs
    exact sRw g p huc hus htarget hq hB.le hκ hVm hpow hτ hη hηc hηs
end PoincareMT.q6
end
end
section
open Set Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def aKE {E : Type*} [Qd E] [Ql ℝ E]
    (e : M → E) : Prop :=
  ∀ p : M, ∃ b : M, p ∈ (extChartAt (𝓡 n) b).source ∧
    ∃ L : E →L[ℝ] Qa ℝ (Fin n),
      (fun q => L (e q)) =ᶠ[𝓝 p] (extChartAt (𝓡 n) b)
theorem fEa [CompactSpace M] [T2Space M] :
    ∃ (d : ℕ) (e : M → Qa ℝ (Fin d)),
      Qr (𝓡 n) (𝓡 d) ∞ e ∧ IsClosedEmbedding e ∧ aKE (n := n) e := by
  obtain ⟨ι, f, -⟩ := SmoothBumpCovering.exists_isSubordinate
    (𝓡 n) isClosed_univ (fun (x : M) _ => univ_mem)
  let := f.fintype
  let F := ι → Qa ℝ (Fin n) × ℝ
  let d := Module.finrank ℝ F
  let A : F ≃L[ℝ] Qa ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let w : M → F := fun x i => (f i x • extChartAt (𝓡 n) (f.c i) x, f i x)
  have hw : Qr (𝓡 n) 𝓘(ℝ, F) ∞ w := contMDiff_pi_space.mpr fun i =>
    ((f i).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f i).contMDiff
  have hwi : Function.Injective w := by
    intro x y hxy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrFun hxy (f.ind x (mem_univ x)))
    rw [f.apply_ind x (mem_univ x)] at h₂
    rw [← h₂, f.apply_ind x (mem_univ x), one_smul, one_smul] at h₁
    exact (extChartAt (𝓡 n) (f.c _)).injOn
      (f.mem_extChartAt_ind_source x (mem_univ x))
      (f.mem_extChartAt_source_of_eq_one h₂.symm) h₁
  let e := A ∘ w
  have he : Qr (𝓡 n) (𝓡 d) ∞ e :=
    A.toDiffeomorph.contMDiff.comp hw
  have hei : IsClosedEmbedding e := he.continuous.isClosedEmbedding
    (A.injective.comp hwi)
  refine ⟨d, e, he, hei, fun p => ?_⟩
  let i := f.ind p (mem_univ p)
  let L : Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin n) :=
    ((ContinuousLinearMap.fst ℝ (Qa ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.proj i)).comp A.symm.toContinuousLinearMap
  refine ⟨f.c i, f.mem_extChartAt_ind_source p (mem_univ p), L, ?_⟩
  filter_upwards [f.eventuallyEq_one p (mem_univ p)] with q hq
  simp only [L, e, Function.comp_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, A.symm_apply_apply, ContinuousLinearMap.coe_fst', w]
  change f i q • (extChartAt (𝓡 n) (f.c i)) q = _
  rw [show f i q = 1 from hq, one_smul]
theorem sM1
    {E : Type*} [Qd E] [Ql ℝ E]
    {e : M → E} (he : aKE (n := n) e) {f : aW → M}
    (hf : Qy f) (hc : Qv ℝ 1 (e ∘ f)) :
    Qr (𝓡 2) (𝓡 n) 1 f := by
  intro z
  obtain ⟨b, hb, L, hL⟩ := he (f z)
  let c := extChartAt (𝓡 n) b
  have hLz : L (e (f z)) = c (f z) := hL.self_of_nhds
  have hi : Qw (𝓡 n) (𝓡 n) 1 c.symm (L (e (f z))) := by
    rw [hLz]
    exact ((contMDiffOn_extChartAt_symm (n := ∞) b _ (c.map_source hb)).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (c.map_source hb))).of_le (by simp)
  have hj : Qw (𝓡 2) (𝓡 n) 1 (fun x => L (e (f x))) z :=
    (L.contDiff.comp hc).contMDiff.contMDiffAt
  apply (hi.comp z hj).congr_of_eventuallyEq
  filter_upwards [hL.comp_tendsto hf.continuousAt,
    hf.continuousAt ((isOpen_extChartAt_source b).mem_nhds hb)] with x hx hxs
  change L (e (f x)) = c (f x) at hx
  change f x = c.symm (L (e (f x)))
  rw [hx, c.left_inv hxs]
theorem sM2 [CompactSpace M] [T2Space M]
    {d : ℕ} (e : M → Qa ℝ (Fin d))
    (he : Qr (𝓡 n) (𝓡 d) ∞ e) (hei : IsClosedEmbedding e)
    (yA : aKE (n := n) e)
    (f : ℕ → aW → M) (hf : ∀ j, Qr (𝓡 2) (𝓡 n) ∞ (f j))
    (bVS : Equicontinuous (fun j z => ((e ∘ f j) z, fderiv ℝ (e ∘ f j) z)))
    (hbound : ∀ z, ∃ C : ℝ, ∀ j, ‖((e ∘ f j) z, fderiv ℝ (e ∘ f j) z)‖ ≤ C) :
    ∃ (v : C(aW, M)) (k : ℕ → ℕ),
      Qr (𝓡 2) (𝓡 n) 1 v ∧ StrictMono k ∧
      Tendsto (fun j => (⟨f (k j), (hf (k j)).continuous⟩ : C(aW, M)))
        atTop (𝓝 v) ∧
      TendstoLocallyUniformly (fun j => e ∘ f (k j)) (e ∘ v) atTop ∧
      TendstoLocallyUniformly (fun j => fderiv ℝ (e ∘ f (k j)))
        (fderiv ℝ (e ∘ v)) atTop := by
  obtain ⟨u, k, hu, hk, hlim, hderiv⟩ := sM3
    (fun j => e ∘ f j)
    (fun j => (contMDiff_iff_contDiff.mp (he.comp (hf j))).of_le (by simp)) bVS hbound
  have hrange (z) : u z ∈ range e := hei.isClosed_range.mem_of_tendsto
    (hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))
    (Eventually.of_forall fun j => mem_range_self (f (k j) z))
  let v : aW → M := fun z => hei.isEmbedding.toHomeomorph.symm ⟨u z, hrange z⟩
  have hev : e ∘ v = u := by
    funext z
    exact congrArg Subtype.val (hei.isEmbedding.toHomeomorph.apply_symm_apply ⟨u z, hrange z⟩)
  have hv : Qy v := hei.isEmbedding.continuous_iff.mpr (hev ▸ hu.continuous)
  have hvc : Qr (𝓡 2) (𝓡 n) 1 v :=
    sM1 yA hv (hev ▸ hu)
  refine ⟨⟨v, hv⟩, k, hvc, hk, ?_, ?_, ?_⟩
  · apply (ContinuousMap.isEmbedding_postcomp
      (⟨e, he.continuous⟩ : C(M, Qa ℝ (Fin d))) hei.isEmbedding).tendsto_nhds_iff.mpr
    apply ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
    change TendstoLocallyUniformly (fun j => e ∘ f (k j)) (e ∘ v) atTop
    rwa [hev]
  · simpa only [ContinuousMap.coe_mk, hev] using hlim
  · simpa only [ContinuousMap.coe_mk, hev] using hderiv
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Elliptic.Iteration
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
def aJ5 {E : Type*} [Qd E]
    (H : Fin 2 → Fin 2 → Plane → E) (S : Set Plane) : ℝ :=
  ∫ x in S, ∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2
theorem g8S {E : Type*} [Qd E]
    {H : Fin 2 → Fin 2 → Plane → E} {S T : Set Plane} (hTS : T ⊆ S)
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict S)) :
    aJ5 H T ≤ aJ5 H S := by
  apply integral_mono_measure (Measure.restrict_mono hTS le_rfl)
  · exact Eventually.of_forall fun x => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  · exact integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => (hH i j).norm.integrable_sq))
theorem nTn {E : Type*} [Qd E]
    {H K : Fin 2 → Fin 2 → Plane → E} {S : Set Plane}
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict S))
    (hK : ∀ i j, MemLp (K i j) 2 (volume.restrict S)) :
    aJ5 (fun i j x => H i j x + K i j x) S ≤
      2 * aJ5 H S + 2 * aJ5 K S := by
  have hiH := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => (hH i j).norm.integrable_sq))
  have hiK := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => (hK i j).norm.integrable_sq))
  have sKg := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => ((hH i j).add (hK i j)).norm.integrable_sq))
  have hpoint (x : Plane) :
      (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x + K i j x‖ ^ 2) ≤
        2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2) +
          2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖K i j x‖ ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hn := norm_add_le (H i j x) (K i j x)
    have hn0 := norm_nonneg (H i j x + K i j x)
    nlinarith [sq_nonneg (‖H i j x‖ - ‖K i j x‖)]
  have hi := integral_mono sKg ((hiH.const_mul 2).add (hiK.const_mul 2)) hpoint
  simpa only [Pi.add_apply, aJ5, integral_add (hiH.const_mul 2) (hiK.const_mul 2),
    integral_const_mul] using hi
theorem sKh {E : Type*} [Qd E]
    {H K : Fin 2 → Fin 2 → Plane → E} {S : Set Plane}
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict S))
    (hK : ∀ i j, MemLp (K i j) 2 (volume.restrict S)) :
    aJ5 (fun i j x => H i j x - K i j x) S ≤
      2 * aJ5 H S + 2 * aJ5 K S := by
  simpa only [sub_eq_add_neg, aJ5, Pi.neg_apply, norm_neg] using
    nTn hH (fun i j => (hK i j).neg)
private theorem gmG {O : Set Plane} {v w p q : Plane → ℝ} (i : Fin 2)
    (hv : MemLp v 2 (volume.restrict O)) (hw : MemLp w 2 (volume.restrict O))
    (hp : MemLp p 2 (volume.restrict O)) (hq : MemLp q 2 (volume.restrict O))
    (hvp : aaK i p v O) (hwq : aaK i q w O) :
    aaK i (fun x => p x - q x) (fun x => v x - w x) O := by
  intro φ hφ hc hs
  have bgL : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict O
  have cOC : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict O) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).restrict O
  simp_rw [sub_mul]
  have enG := integral_sub (hv.integrable_mul cOC) (hw.integrable_mul cOC)
  have jhq := integral_sub (hp.integrable_mul bgL) (hq.integrable_mul bgL)
  simp only [Pi.mul_apply] at enG jhq
  rw [enG, jhq, hvp φ hφ hc hs, hwq φ hφ hc hs]
  ring
theorem sKi :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧
      ∀ (F : Lp ℝ 2 (RiemannianMetric.aFI 2).e6)
        {u : Plane → ℝ} {p : Fin 2 → Plane → ℝ} {H : Fin 2 → Fin 2 → Plane → ℝ},
      MemLp u 2 (volume.restrict (Metric.ball 0 1)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 1))) →
      (∀ i, aaK i (p i) u (Metric.ball 0 1)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 (1 / 2)))) →
      (∀ i j, aaK j (H i j) (p i) (Metric.ball 0 (1 / 2))) →
      bBZ (Metric.ball 0 1) p F →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
        aJ5 H (Metric.ball 0 r) ≤
          A * r ^ 2 * aJ5 H (Metric.ball 0 (1 / 2)) + B * ‖F‖ ^ 2 := by
  obtain ⟨CP, hCP, sKj⟩ := sKk
  obtain ⟨CH, hCH, c7H⟩ := sKl
  refine ⟨4 * CH, (CH + 2) * CP, by positivity, by positivity, ?_⟩
  intro F u p H hu hp hw hH hwH heq r hr hr1
  obtain ⟨w, q, K, hwm, hqm, hqw, hweq, hKm, hKw, hKb⟩ := sKj F
  have h12 : Metric.ball (0 : Plane) 1 ⊆ Metric.ball 0 2 :=
    Metric.ball_subset_ball (by norm_num)
  have kF : Metric.ball (0 : Plane) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hrs : Metric.ball (0 : Plane) r ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by linarith)
  have nTo := hwm.restrict (Metric.ball (0 : Plane) 1)
  have gmH (i) := (hqm i).mono_measure (Measure.restrict_mono h12 le_rfl)
  have sKm (i) := (hqw i).restrict Metric.isOpen_ball h12
  let v : Plane → ℝ := fun x => u x - w x
  let P : Fin 2 → Plane → ℝ := fun i x => p i x - q i x
  let J : Fin 2 → Fin 2 → Plane → ℝ := fun i j x => H i j x - K i j x
  have hv : MemLp v 2 (volume.restrict (Metric.ball 0 1)) := hu.sub nTo
  have hP (i) : MemLp (P i) 2 (volume.restrict (Metric.ball 0 1)) := (hp i).sub (gmH i)
  have hvP (i) : aaK i (P i) v (Metric.ball 0 1) :=
    gmG i hu nTo (hp i) (gmH i) (hw i) (sKm i)
  have hJ (i j) : MemLp (J i j) 2 (volume.restrict (Metric.ball 0 (1 / 2))) :=
    (hH i j).sub (hKm i j)
  have hPJ (i j) : aaK j (J i j) (P i) (Metric.ball 0 (1 / 2)) :=
    gmG j ((hp i).mono_measure (Measure.restrict_mono kF le_rfl))
      ((gmH i).mono_measure (Measure.restrict_mono kF le_rfl))
      (hH i j) (hKm i j) (hwH i j) (hKw i j)
  have cYi : bBZ (Metric.ball 0 1) P (fun _ => 0) := by
    intro φ hφ hφc hφO
    have aMk := integrable_finsetSum Finset.univ (fun i _ =>
      enH ((hp i).locallyIntegrable (by norm_num)) hφ hφc i)
    have aEo := integrable_finsetSum Finset.univ (fun i _ =>
      enH ((gmH i).locallyIntegrable (by norm_num)) hφ hφc i)
    simp only [P, sub_mul, Finset.sum_sub_distrib]
    rw [integral_sub aMk aEo, heq φ hφ hφc hφO]
    change (∫ x in Metric.ball 0 1, F x * φ x) -
      (∫ x in Metric.ball 0 1, ∑ i : Fin 2, q i x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in Metric.ball 0 1, 0 * φ x
    rw [hweq φ hφ hφc hφO, sub_self]
    simp
  have avF := c7H hv hP hvP hJ hPJ cYi r hr hr1
  have kLb : aJ5 J (Metric.ball 0 r) ≤
      CH * r ^ 2 * aJ5 J (Metric.ball 0 (1 / 2)) := by
    simpa only [aJ5, Real.norm_eq_abs, sq_abs] using avF
  have bKL : aJ5 K (Metric.ball 0 (1 / 2)) ≤ CP * ‖F‖ ^ 2 := by
    have hswap : (fun x => ∑ k : Fin 2, ∑ i : Fin 2, K i k x ^ 2) =
        fun x => ∑ i : Fin 2, ∑ k : Fin 2, K i k x ^ 2 :=
      funext fun _ => Finset.sum_comm
    rw [hswap] at hKb
    simpa only [aJ5, Real.norm_eq_abs, sq_abs] using hKb
  have c7I := sKh hH hKm
  change aJ5 J _ ≤ _ at c7I
  have e94 : (fun i j x => J i j x + K i j x) = H := by
    funext i j x
    exact sub_add_cancel _ _
  have hsum := nTn
    (fun i j => (hJ i j).mono_measure (Measure.restrict_mono hrs le_rfl))
    (fun i j => (hKm i j).mono_measure (Measure.restrict_mono hrs le_rfl))
  rw [e94] at hsum
  have e95 := g8S hrs hKm
  have xg : 4 * CH * r ^ 2 + 2 ≤ CH + 2 := by
    have hrr : 4 * r ^ 2 ≤ 1 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hrr hCH.le
    nlinarith
  have hKn0 : 0 ≤ aJ5 K (Metric.ball 0 (1 / 2)) := by
    unfold aJ5
    positivity
  calc
    _ ≤ 2 * aJ5 J (Metric.ball 0 r) + 2 * aJ5 K (Metric.ball 0 r) := hsum
    _ ≤ 2 * (CH * r ^ 2 *
        (2 * aJ5 H (Metric.ball 0 (1 / 2)) +
          2 * aJ5 K (Metric.ball 0 (1 / 2)))) +
        2 * aJ5 K (Metric.ball 0 (1 / 2)) := by
      gcongr
      exact kLb.trans (mul_le_mul_of_nonneg_left c7I (by positivity))
    _ = 4 * CH * r ^ 2 * aJ5 H (Metric.ball 0 (1 / 2)) +
        (4 * CH * r ^ 2 + 2) * aJ5 K (Metric.ball 0 (1 / 2)) := by ring
    _ ≤ 4 * CH * r ^ 2 * aJ5 H (Metric.ball 0 (1 / 2)) +
        (CH + 2) * (CP * ‖F‖ ^ 2) := by
      gcongr
    _ = _ := by ring
end PoincareMT.q6
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [MetricSpace M] [T3Space M] [Qp M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem sDE
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hpos : ∀ x : M, ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v)
    (p : M) (c : ℝ) (hempty : interior (aDP p c) = ∅) :
    (aDP p c).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨curve, hzero, hlast, ow, oM, acW⟩ :=
    g.cGa hcomplete x y
      (by rw [← hdist]; exact hd)
  rw [← hdist x y] at hlast ow oM acW
  have hmem : MapsTo curve (Icc 0 (dist x y)) (aDP p c) := by
    apply glH
      (fun ray acX _ => g.e9q
        D hcomplete hsec hdist acX ow)
    · simpa only [hzero] using hx
    · simpa only [hlast] using hy
  obtain ⟨r, hr, δ, hδ, aUd⟩ :=
    g.sEr D hcomplete hsec hdist
      (curve (dist x y / 2)) (hpos _) p
  let ε := min (r / 2) (dist x y / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεr : ε ≤ r := (min_le_left _ _).trans (by linarith)
  have hεd : ε ≤ dist x y / 4 := min_le_right _ _
  have hsub : Icc (dist x y / 2 - ε) (dist x y / 2 + ε) ⊆ Icc 0 (dist x y) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmid : dist x y / 2 ∈ Icc (0 : ℝ) (dist x y) := by
    constructor <;> linarith
  have iJ : ∀ t ∈ Icc (dist x y / 2 - ε) (dist x y / 2 + ε),
      (g.edist (curve t) (curve (dist x y / 2))).toReal ≤ r := by
    intro t ht
    rw [acW t (hsub ht) _ hmid, ENNReal.toReal_ofReal (abs_nonneg _)]
    apply le_trans _ hεr
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hunit : ∀ t ∈ Icc (dist x y / 2 - ε) (dist x y / 2 + ε),
      g.inner (curve t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1) = 1 := by
    intro t ht
    have hs := congrArg (fun z : ℝ => z ^ 2) (oM t (hsub ht))
    rw [cV, Real.sq_sqrt] at hs
    · simpa only [one_pow] using hs
    · by_cases hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1 = 0
      · simp [hz]
      · exact (g.pos _ _ hz).le
  have hab : dist x y / 2 - ε < dist x y / 2 + ε := by linarith
  have hinterior := sEs
    hab hδ
    (hmem (hsub ⟨le_rfl, hab.le⟩)) (hmem (hsub ⟨hab.le, le_rfl⟩))
    (fun ray acX aUc => aUd acX aUc (fun t ht => ow t (hsub ht)) iJ hunit)
  rw [hempty] at hinterior
  exact hinterior
end PoincareMT.RiemannianMetric
end
end
section
open Set Classical
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qf (𝓡 2) ∞ S]
  {F : Qi Plane S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
private theorem tfo (v : Fin (B.interface.count + 1) × Bool) :
    m8.symm (B.cut v.1, if v.2 then B.interface.height v.1 else 0) ∈
      B.coordinates.source := by
  obtain ⟨i, hi⟩ : ∃ i : Fin B.interface.count, v.1 = i.castSucc ∨ v.1 = i.succ := by
    by_cases h : (v.1 : ℕ) < B.interface.count
    · exact ⟨⟨v.1, h⟩, Or.inl (Fin.ext rfl)⟩
    · refine ⟨B.agp, Or.inr (Fin.ext ?_)⟩
      have hn := B.interface.count_pos
      have hv := v.1.isLt
      simp only [agp, Fin.val_succ]
      omega
  have ht : B.cut v.1 ∈ Icc (B.cut i.castSucc) (B.cut i.succ) := by
    rcases hi with hi | hi
    · rw [hi]
      exact left_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le
    · rw [hi]
      exact right_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le
  have hh : B.aur i (B.cut v.1) = B.interface.height v.1 := by
    rcases hi with hi | hi
    · rw [hi]
      exact (B.a1s i).1
    · rw [hi]
      exact (B.a1s i).2
  apply (B.pair i).a2C
  change (m8 (m8.symm
      (B.cut v.1, if v.2 then B.interface.height v.1 else 0))).1 ∈
      Icc (B.cut i.castSucc) (B.cut i.succ) ∧ _
  rw [m8.apply_symm_apply]
  refine ⟨ht, ?_⟩
  have hpos := (B.interface.cGQ v.1).1
  change 0 ≤ (if v.2 then B.interface.height v.1 else 0) ∧
    (if v.2 then B.interface.height v.1 else 0) ≤ B.aur i (B.cut v.1)
  rw [hh]
  cases v.2 <;> simp [hpos.le]
theorem jmo (v : Fin (B.interface.count + 1) × Bool) :
    m8 (B.coordinates.symm (B.vertex v)) =
      (B.cut v.1, if v.2 then B.interface.height v.1 else 0) := by
  rw [vertex, B.coordinates.left_inv (B.tfo v),
    m8.apply_symm_apply]
theorem kRX
    (p : Fin B.interface.count × Bool) (v : Fin (B.interface.count + 1) × Bool) :
    B.vertex v ∈ (B.face p).carrier ↔
      ∃ k : Fin 3, B.adI p (B.aa5 p k) = B.vertex v := by
  constructor
  · rcases p with ⟨i, s⟩
    rcases v with ⟨k, t⟩
    intro hv
    have hp := ((B.pair i).c8D hv).1
    rw [B.jmo] at hp
    have hleft : i.castSucc ≤ k := B.aof.le_iff_le.mp hp.1
    have hright : k ≤ i.succ := B.aof.le_iff_le.mp hp.2
    have hk : k = i.castSucc ∨ k = i.succ := by
      apply or_iff_not_imp_left.mpr
      intro hne
      apply Fin.ext
      have aCY : k.val ≠ i.val := fun h => hne (Fin.ext h)
      change i.val ≤ k.val at hleft
      change k.val ≤ i.val + 1 at hright
      simp only [Fin.val_succ]
      omega
    rcases hk with rfl | rfl
    · cases s <;> cases t
      · exact ⟨0, by simp [B.b9s, cyU]⟩
      · have hx : (m8
            (B.coordinates.symm (B.vertex (i.castSucc, true)))).1 = B.cut i.castSucc := by
          rw [B.jmo]
        have he := (B.pair i).fGr hv hx
        have he' : B.vertex (i.castSucc, true) = B.vertex (i.castSucc, false) := he
        have hfalse := congrArg Prod.snd (B.vertex_injective he')
        exact Bool.noConfusion hfalse
      · exact ⟨0, by simp [B.b9s, cyU]⟩
      · exact ⟨1, by simp [B.b9s, cyU]⟩
    · cases s <;> cases t
      · exact ⟨1, by simp [B.b9s, cyU]⟩
      · exact ⟨2, by simp [B.b9s, cyU]⟩
      · have hx : (m8
            (B.coordinates.symm (B.vertex (i.succ, false)))).1 = B.cut i.succ := by
          rw [B.jmo]
        have he := (B.pair i).fbN hv hx
        have he' : B.vertex (i.succ, false) = B.vertex (i.succ, true) := by
          simpa [vertex, (B.a1s i).2] using he
        have hfalse := congrArg Prod.snd (B.vertex_injective he')
        exact Bool.noConfusion hfalse
      · exact ⟨2, by simp [B.b9s, cyU]⟩
  · rintro ⟨k, hk⟩
    rw [B.aLP]
    exact ⟨B.aa5 p k, subset_convexHull ℝ _ (mem_range_self k), hk⟩
theorem dNO
    (g : RiemannianMetric 2 S) (p : Fin B.interface.count × Bool)
    (lines : List (Plane →ᵃ[ℝ] ℝ)) {q : S} (hq : q ∉ (B.face p).carrier) :
    afF g (B.adI p)
      ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines) q = 0 := by
  let M := (vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines
  change afF g (B.adI p) M q = 0
  unfold afF
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro k _
  have hne : B.adI p (acE M t k) ≠ q := by
    intro heq
    apply hq
    rw [B.aLP]
    refine ⟨acE M t k, ?_, heq⟩
    have hm := aMZ M t
      (subset_convexHull ℝ _ (mem_range_self k))
    simpa only [M, vE.bxH, vE.bH4] using hm
  simp only [if_neg hne]
theorem tfp
    (g : RiemannianMetric 2 S)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (p : Fin B.interface.count × Bool) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (v : Fin (B.interface.count + 1) × Bool) :
    afF g (B.adI p)
      ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines)
      (B.vertex v) =
      ∑ k : Fin 3, if B.adI p (B.aa5 p k) = B.vertex v
        then au8 g (B.adI p) (B.aa5 p) k else 0 := by
  by_cases hv : B.vertex v ∈ (B.face p).carrier
  · obtain ⟨k, hk⟩ := (B.kRX p v).mp hv
    have hpres := hq5 g (B.adI p)
      (B.aa5 p) lines (B.ce5 hF p)
      (B.ckO hFi p) (B.bdy p) k
    rw [hk] at hpres
    rw [hpres]
    have heq (l : Fin 3) : B.adI p (B.aa5 p l) = B.vertex v ↔ l = k := by
      constructor
      · intro hl
        apply (B.aa5 p).ind.injective
        exact (B.adI p).injOn
          (B.bdy p (subset_convexHull ℝ _ (mem_range_self l)))
          (B.bdy p (subset_convexHull ℝ _ (mem_range_self k)))
          (hl.trans hk.symm)
      · rintro rfl
        exact hk
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [B.dNO g p lines hv]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hne : B.adI p (B.aa5 p k) ≠ B.vertex v :=
      fun hk => hv ((B.kRX p v).mpr ⟨k, hk⟩)
    simp only [if_neg hne]
theorem gpN
    (g : RiemannianMetric 2 S)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (v : Fin (B.interface.count + 1) × Bool) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.vertex v)) =
      ∑ p : Fin B.interface.count × Bool, ∑ k : Fin 3,
        if B.adI p (B.aa5 p k) = B.vertex v
        then au8 g (B.adI p) (B.aa5 p) k else 0 := by
  apply Finset.sum_congr rfl
  intro p _
  exact B.tfp g hF hFi p (lines p) v
theorem te6
    (g : RiemannianMetric 2 S)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.vertex (i.succ, false))) = Real.pi := by
  rw [B.gpN g hF hFi lines]
  exact B.teF g hF hFi i j hij
theorem kRY
    (g : RiemannianMetric 2 S)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.vertex (i.succ, true))) +
      g.agT (B.vertex (i.succ, true)) (B.b4Y i) (B.dk3 i) +
      g.agT (B.vertex (i.succ, true)) (B.b4Y i) (B.dyy j) =
      2 * Real.pi := by
  rw [B.gpN g hF hFi lines]
  exact B.teu g hF hFi i j hij
end PoincareMT.Topology.Surface.ajc
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qf (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
noncomputable def akN (i : Bool) : S :=
  B.coordinates (i, true) (afS B.iO 1)
noncomputable def akO (i : Bool) : S :=
  B.coordinates (true, i) (afS B.iO 2)
private theorem n4F (i : Bool × Bool) (k : Fin 3) (t : ℝ) :
    ((B.face i).boundary k).map (1 - t) =
      B.coordinates i (AffineMap.lineMap (afS B.iO (k.succAbove 1))
        (afS B.iO (k.succAbove 0)) t) := by
  rw [B.amf]
  change B.coordinates i (adz _ _ (1 - t)) = _
  rw [← AffineMap.lineMap_apply_one_sub]
  congr 1
  simp only [adz, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
private theorem n4G {i j : Bool × Bool} (k : Fin 3)
    (h : EqOn ((B.face i).boundary k).map ((B.face j).boundary k).map (Icc (0 : ℝ) 1)) :
    anp (B.coordinates i) (afS B.iO)
        (k.succAbove 1) (k.succAbove 0) =
      anp (B.coordinates j) (afS B.iO)
        (k.succAbove 1) (k.succAbove 0) := by
  rw [kQr _ _ (B.bLd i)
    (B.aVt i),
    kQr _ _ (B.bLd j)
      (B.aVt j)]
  apply congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 2) => L 1)
  apply mfderivWithin_congr_of_mem
  · intro t ht
    rw [← B.n4F, ← B.n4F]
    exact h ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simp
theorem dNK (i : Bool) (j : Bool) :
    B.coordinates (i, j) (afS B.iO 1) = B.akN i := by
  have h := B.hp7 (i := (i, j)) (j := (i, true)) rfl
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
  rw [B.amf, B.amf] at h
  simpa [adz, akN, Fin.succAbove, Fin.lt_def] using h
theorem dNL (i : Bool) (j : Bool) :
    B.coordinates (j, i) (afS B.iO 2) = B.akO i := by
  have h := B.hp9 (i := (j, i)) (j := (true, i)) rfl
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
  rw [B.amf, B.amf] at h
  simpa [adz, akO] using h
theorem jk8 (i : Bool) (j : Bool) :
    anp (B.coordinates (i, j)) (afS B.iO) 1 0 =
      anp (B.coordinates (i, true)) (afS B.iO) 1 0 :=
  B.n4G 2 (B.hp7 rfl)
theorem jk9 (i : Bool) (j : Bool) :
    anp (B.coordinates (j, i)) (afS B.iO) 2 0 =
      anp (B.coordinates (true, i)) (afS B.iO) 2 0 :=
  B.n4G 1 (B.hp9 rfl)
noncomputable def cyS (i : Bool) : Qe (𝓡 2) (B.akN i) :=
  -anp (B.coordinates (i, true)) (afS B.iO) 1 0
noncomputable def cyT (i : Bool) : Qe (𝓡 2) (B.akO i) :=
  -anp (B.coordinates (true, i)) (afS B.iO) 2 0
noncomputable def crB (i j : Bool) : Qe (𝓡 2) (B.akN i) :=
  anp (B.coordinates (i, j)) (afS B.iO) 1 2
noncomputable def crC (i j : Bool) : Qe (𝓡 2) (B.akO i) :=
  anp (B.coordinates (j, i)) (afS B.iO) 2 1
theorem taU (g : RiemannianMetric 2 S) (i j : Bool) :
    au8 g (B.coordinates (i, j)) (afS B.iO) 1 +
      g.agT (B.akN i) (B.cyS i) (B.crB i j) =
        Real.pi := by
  unfold au8 cyS crB
  change g.agT (B.coordinates (i, j) (afS B.iO 1))
      (anp (B.coordinates (i, j)) (afS B.iO) 1 0)
      (anp (B.coordinates (i, j)) (afS B.iO) 1 2) + _ = _
  dsimp only [TangentSpace]
  rw [B.dNK, B.jk8,
    g.cPh]
  ring
theorem taV (g : RiemannianMetric 2 S) (i j : Bool) :
    au8 g (B.coordinates (j, i)) (afS B.iO) 2 +
      g.agT (B.akO i) (B.cyT i) (B.crC i j) =
        Real.pi := by
  unfold au8 cyT crC
  change g.agT (B.coordinates (j, i) (afS B.iO 2))
      (anp (B.coordinates (j, i)) (afS B.iO) 2 0)
      (anp (B.coordinates (j, i)) (afS B.iO) 2 1) + _ = _
  dsimp only [TangentSpace]
  rw [B.dNL, B.jk9,
    g.cPh]
  ring
theorem taW (g : RiemannianMetric 2 S) (i : Bool) :
    (∑ j : Bool, au8 g (B.coordinates (i, j))
      (afS B.iO) 1) +
    (∑ j : Bool, g.agT (B.akN i)
      (B.cyS i) (B.crB i j)) = 2 * Real.pi := by
  rw [← Finset.sum_add_distrib]
  simp_rw [B.taU]
  simp [two_mul]
theorem taX (g : RiemannianMetric 2 S) (i : Bool) :
    (∑ j : Bool, au8 g (B.coordinates (j, i))
      (afS B.iO) 2) +
    (∑ j : Bool, g.agT (B.akO i)
      (B.cyT i) (B.crC i j)) = 2 * Real.pi := by
  rw [← Finset.sum_add_distrib]
  simp_rw [B.taV]
  simp [two_mul]
theorem taY (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, afF g (B.coordinates (i, j))
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines j)) (B.akN i)) +
    (∑ j : Bool, g.agT (B.akN i)
      (B.cyS i) (B.crB i j)) = 2 * Real.pi := by
  have h (j : Bool) := hq5 g (B.coordinates (i, j))
    (afS B.iO) (lines j) (B.bLd (i, j))
    (B.cYR (i, j)) (B.aVt (i, j)) 1
  simp only [B.dNK] at h
  simp_rw [h]
  exact B.taW g i
theorem taZ (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, afF g (B.coordinates (j, i))
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines j)) (B.akO i)) +
    (∑ j : Bool, g.agT (B.akO i)
      (B.cyT i) (B.crC i j)) = 2 * Real.pi := by
  have h (j : Bool) := hq5 g (B.coordinates (j, i))
    (afS B.iO) (lines j) (B.bLd (j, i))
    (B.cYR (j, i)) (B.aVt (j, i)) 2
  simp only [B.dNL] at h
  simp_rw [h]
  exact B.taX g i
end PoincareMT.Topology.Surface.aeO.aqm
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem kRw
    (b c : AffineBasis (Fin 3) ℝ Plane) (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (kH : b.coord 2 (c 2) < 0) {q : Plane}
    (hq : q ∈ openSegment ℝ (b 0) (b 1)) :
    q ∈ interior (convexHull ℝ (range b) ∪ convexHull ℝ (range c)) := by
  rw [openSegment_eq_image_lineMap] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  let q := AffineMap.lineMap (b 0) (b 1) s
  have hb0 : 0 < b.coord 0 q := by
    norm_num [q, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      AffineBasis.coord_apply, Fin.ext_iff]
    linarith [hs.2]
  have hb1 : 0 < b.coord 1 q := by
    simpa [q, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      AffineBasis.coord_apply, Fin.ext_iff] using hs.1
  have hc0 : 0 < c.coord 0 q := by
    norm_num [q, h0, h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      AffineBasis.coord_apply, Fin.ext_iff]
    linarith [hs.2]
  have hc1 : 0 < c.coord 1 q := by
    simpa [q, h0, h1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      AffineBasis.coord_apply, Fin.ext_iff] using hs.1
  have tcD : ∀ᶠ z in 𝓝 q, 0 < b.coord 0 z :=
    (continuous_barycentric_coord b 0).continuousAt.eventually (Ioi_mem_nhds hb0)
  have tcE : ∀ᶠ z in 𝓝 q, 0 < b.coord 1 z :=
    (continuous_barycentric_coord b 1).continuousAt.eventually (Ioi_mem_nhds hb1)
  have tcF : ∀ᶠ z in 𝓝 q, 0 < c.coord 0 z :=
    (continuous_barycentric_coord c 0).continuousAt.eventually (Ioi_mem_nhds hc0)
  have tcG : ∀ᶠ z in 𝓝 q, 0 < c.coord 1 z :=
    (continuous_barycentric_coord c 1).continuousAt.eventually (Ioi_mem_nhds hc1)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [tcD, tcE, tcF, tcG] with z tcH tcI kRx tcJ
  by_cases hz2 : 0 ≤ b.coord 2 z
  · left
    rw [b.convexHull_eq_nonneg_coord]
    intro i
    fin_cases i
    · exact tcH.le
    · exact tcI.le
    · exact hz2
  · right
    rw [c.convexHull_eq_nonneg_coord]
    have jl7 := congrArg (fun l : Plane →ᵃ[ℝ] ℝ => l z)
      (kRy b c h0 h1)
    change b.coord 2 z = b.coord 2 (c 2) * c.coord 2 z at jl7
    have tcK : 0 ≤ c.coord 2 z := by nlinarith
    intro i
    fin_cases i
    · exact kRx.le
    · exact tcJ.le
    · exact tcK
theorem tcL (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (u : M.Triangle) (htu : t ≠ u)
    (hqu : q ∈ convexHull ℝ (range (acE M u))) :
    q ∈ interior M.tobzA.support := by
  obtain ⟨a, hat, d, hdt, had, _, acW, aXV⟩ :=
    n5R M f t hq
  obtain ⟨hau, hdu⟩ := (aXV u).mp hqu
  obtain ⟨b, hb0, hb1, jl8⟩ := cYZ M t hat hdt had
  obtain ⟨c, hc0, hc1, dyv⟩ := cYZ M u hau hdu had
  have h0 := hb0.trans hc0.symm
  have h1 := hb1.trans hc1.symm
  have hdisj : Disjoint (interior (convexHull ℝ (range b)))
      (interior (convexHull ℝ (range c))) := by
    rw [jl8, dyv]
    exact fGf M t u htu had hat hdt hau hdu
  have hint := kRw b c h0 h1
    (fGc b c h0 h1 hdisj)
    (by simpa only [hb0, hb1] using acW)
  apply interior_mono (union_subset ?_ ?_) hint
  · rw [jl8]
    exact aMZ M t
  · rw [dyv]
    exact aMZ M u
theorem tcM (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (cy0 : q ∉ interior M.tobzA.support) :
    (Finset.univ.filter fun u : M.Triangle =>
      q ∈ convexHull ℝ (range (acE M u))).card = 1 := by
  have heq : (Finset.univ.filter fun u : M.Triangle =>
      q ∈ convexHull ℝ (range (acE M u))) = {t} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hqu
      by_contra hut
      exact cy0
        (tcL M f t hq u
          (fun h => hut h.symm) hqu)
    · intro heq
      subst u
      exact ((finite_range _).isClosed_convexHull ℝ).frontier_subset
        (eJX M f t hq).1
  rw [heq, Finset.card_singleton]
theorem tcN (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (cy0 : q ∉ interior M.tobzA.support) :
    (Finset.univ.filter fun u : M.Triangle => q ∈ bmd M f u).card = 1 := by
  simp only [n5O M f t hq]
  exact tcM M f t hq cy0
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qf (𝓡 2) ∞ S]
theorem n5S
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (cy0 : q ∉ interior M.tobzA.support)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source) :
    afF g F (M.aQn f) (F q) = Real.pi := by
  rw [n5T g F M f t hq hF hFi hM,
    tcN M f t hq cy0]
  norm_num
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
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qf (𝓡 2) ∞ S]
theorem tb4
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (ayv : ∀ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 →
      M.position v ∈ interior M.tobzA.support →
      afF g F M (F (M.position v)) = 2 * Real.pi)
    (u : (M.aQn f).Triangle) (x : (M.aQn f).Vertex)
    (hx : x ∈ u.1)
    (aga : (M.aQn f).position x ∈
      interior (M.aQn f).tobzA.support) :
    afF g F (M.aQn f)
      (F ((M.aQn f).position x)) = 2 * Real.pi := by
  rw [M.eoR f] at aga
  obtain ⟨t, ⟨v, hv, hpos⟩ | j8⟩ := kRh M f u x hx
  · rw [hpos] at aga ⊢
    rw [jlZ g F M f hF hFi hM t v hv]
    exact ayv t v hv aga
  · exact n5u g F M f t j8 aga hF hFi hM
theorem n5n
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (ayv : ∀ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 →
      M.position v ∈ interior M.tobzA.support →
      afF g F M (F (M.position v)) = 2 * Real.pi)
    (u : (M.ac7 lines).Triangle) (x : (M.ac7 lines).Vertex)
    (hx : x ∈ u.1)
    (aga : (M.ac7 lines).position x ∈
      interior (M.ac7 lines).tobzA.support) :
    afF g F (M.ac7 lines)
      (F ((M.ac7 lines).position x)) = 2 * Real.pi := by
  induction lines generalizing M with
  | nil => exact ayv u x hx aga
  | cons f fs ih =>
    apply ih (M.aQn f) (by simpa only [M.eoR f] using hM)
      (tb4 g F M f hF hFi hM ayv) u x hx aga
theorem gpv
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (b : AffineBasis (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (u : ((vE.single b b.ind).ac7 lines).Triangle)
    (x : ((vE.single b b.ind).ac7 lines).Vertex)
    (hx : x ∈ u.1)
    (aga : ((vE.single b b.ind).ac7 lines).position x ∈
      interior ((vE.single b b.ind).ac7 lines).tobzA.support) :
    afF g F ((vE.single b b.ind).ac7 lines)
      (F (((vE.single b b.ind).ac7 lines).position x)) =
        2 * Real.pi := by
  apply n5n g F
    (vE.single b b.ind) lines hF hFi
    (by simpa only [vE.bH4] using hb) ?_ u x hx aga
  intro t v hv hvint
  rw [vE.bH4, b.interior_convexHull] at hvint
  change ∀ i : Fin 3, 0 < b.coord i (b v) at hvint
  have h0 := hvint 0
  have h1 := hvint 1
  fin_cases v
  · norm_num [AffineBasis.coord_apply, Fin.ext_iff] at h1
  · norm_num [AffineBasis.coord_apply, Fin.ext_iff] at h0
  · norm_num [AffineBasis.coord_apply, Fin.ext_iff] at h0
end PoincareMT.Topology.Surface
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem zPw
    (B L H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hball : H '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1)
    {U D : Set E3} (hU : IsOpen U) (hfix : EqOn H id U)
    (hDU : D ⊆ U) (hDB : D ⊆ B '' sphere (0 : E3) 1) :
    ∃ X : Set E3, D ⊆ closure X ∧
      X ⊆ (B '' closedBall (0 : E3) 1)ᶜ ∧ X ⊆ (L '' closedBall (0 : E3) 1)ᶜ := by
  refine ⟨U ∩ (B '' closedBall (0 : E3) 1)ᶜ, ?_, inter_subset_right, ?_⟩
  · intro y hy
    apply hU.inter_closure ⟨hDU hy, ?_⟩
    have hf : y ∈ frontier (B.toHomeomorph '' closedBall (0 : E3) 1) := by
      rw [← B.toHomeomorph.image_frontier, frontier_closedBall _ one_ne_zero]
      exact hDB hy
    rw [← frontier_compl] at hf
    exact frontier_subset_closure hf
  · rintro y ⟨hyU, hyB⟩ hyL
    rw [← hball] at hyL
    obtain ⟨x, hx, he⟩ := hyL
    have hxy : x = y := H.injective (he.trans (hfix hyU).symm)
    exact hyB (hxy ▸ hx)
theorem zPx
    (B L H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hball : H '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1)
    (g : E2 → E3) (hg : Qv Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hB : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hL : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    {U : Set E3} (hU : IsOpen U) (hfix : EqOn H id U)
    (hgU : g '' closedBall (0 : E2) r ⊆ U)
    {C : Set E3} (hC : IsClosed C)
    (hBC : (B '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1)
    (hLC : (L '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1) :
    ∃ K W : Set E3, Qo K ∧ K ⊆ Cᶜ ∧ IsOpen W ∧
      C ∪ (g '' closedBall (0 : E2) 1) ⊆ W ∧
      ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, G y = y) ∧ (∀ y ∈ W, G y = y) ∧
        G '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 ∧
        G '' ((B '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1)) =
          (L '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) := by
  obtain ⟨X, hDX, hXB, hXL⟩ := zPw
    B L H hball hU hfix hgU hB
  exact Saddle.af4.zNt
    B L g hg hgi hgd hr hB hL hDX hXB hXL hC hBC hLC
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
private instance : Std.Symm (fun (D E : adw v g B) =>
    Disjoint (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) where
  symm _ _ h := h.symm
theorem mw1 (D : adw v g B) :
    D.chart '' closedBall 0 1 \ D.chart '' ball 0 1 = D.chart '' sphere (0 : E2) 1 := by
  have hc : IsClosed (D.chart '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (D.chart.continuousOn.mono D.source)).isClosed
  rw [D.chart.cbD D.source rfl, ← hc.frontier_eq,
    ← D.chart.bF5 D.source rfl]
theorem cvZ (D : adw v g B) :
    IsConnected (D.chart '' sphere (0 : E2) 1) :=
  (isConnected_sphere (E := E2) (by rw [← Module.finrank_eq_rank]; norm_num)
    0 zero_le_one).image D.chart
    (D.chart.continuousOn.mono (sphere_subset_closedBall.trans D.source))
variable (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (hC : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
include hpair hC
theorem dr8 (D : adw v g B) (hD : D ∈ L) :
    C ∩ (D.chart '' closedBall 0 1) = D.chart '' sphere (0 : E2) 1 := by
  rw [← D.mw1]
  ext p
  constructor
  · rintro ⟨hpC, hpD⟩
    refine ⟨hpD, ?_⟩
    rw [hC] at hpC
    exact fun hpo => hpC (mem_iUnion_of_mem D (mem_iUnion_of_mem hD hpo))
  · rintro ⟨hpD, hpo⟩
    refine ⟨?_, hpD⟩
    rw [hC]
    rintro hp
    simp only [mem_iUnion] at hp
    obtain ⟨E, hE, hpE⟩ := hp
    by_cases heq : D = E
    · subst E
      exact hpo hpE
    · exact Set.disjoint_left.mp (hpair.forall hD hE heq) hpD
        (image_mono ball_subset_closedBall hpE)
theorem eZh : frontier C = ⋃ D ∈ L, D.chart '' sphere (0 : E2) 1 := by
  classical
  have hfinite : {D : adw v g B | D ∈ L}.Finite := by
    simpa only [List.coe_toFinset] using L.toFinset.finite_toSet
  have hopen : IsOpen (⋃ D ∈ L, D.chart '' ball 0 1) :=
    isOpen_iUnion (fun D => isOpen_iUnion (fun _ =>
      D.chart.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans D.source)))
  have hclosure : closure (⋃ D ∈ L, D.chart '' ball 0 1) =
      ⋃ D ∈ L, D.chart '' closedBall 0 1 := by
    have heq := hfinite.closure_biUnion (fun D => D.chart '' ball 0 1)
    simp only [mem_ofPred_eq] at heq
    rw [heq]
    congr 2
    ext D
    rw [bBe.cnm zero_lt_one D.chart D.source]
  rw [hC, frontier_compl, hopen.frontier_eq, hclosure]
  ext p
  constructor
  · rintro ⟨hp, aSL⟩
    simp only [mem_iUnion] at hp
    obtain ⟨D, hD, hpD⟩ := hp
    apply mem_iUnion_of_mem D
    apply mem_iUnion_of_mem hD
    apply (dr8 L hpair hC D hD).subset
    exact ⟨hC ▸ aSL, hpD⟩
  · intro hp
    simp only [mem_iUnion] at hp
    obtain ⟨D, hD, hpD⟩ := hp
    have qz0 := (dr8 L hpair hC D hD).superset hpD
    refine ⟨mem_iUnion_of_mem D (mem_iUnion_of_mem hD qz0.2), ?_⟩
    simpa only [hC, mem_compl_iff] using qz0.1
omit hpair hC in
theorem cv4 (D : adw v g B) :
    ∀ p ∈ D.chart '' sphere (0 : E2) 1, inner Real v (g p) = D.center := by
  rintro p ⟨x, hx, rfl⟩
  rw [D.bGJ x (sphere_subset_closedBall hx)]
  exact D.dWK x hx
omit hpair in
theorem zVM :
    range g = g '' C ∪ ⋃ D ∈ L, D.parametrization '' closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hp : p ∈ C
    · exact Or.inl (mem_image_of_mem _ hp)
    · right
      rw [hC, mem_compl_iff, not_not] at hp
      simp only [mem_iUnion] at hp
      obtain ⟨D, hD, x, hx, rfl⟩ := hp
      apply mem_iUnion_of_mem D
      apply mem_iUnion_of_mem hD
      exact ⟨x, ball_subset_closedBall hx, (D.bGJ x
        (ball_subset_closedBall hx)).symm⟩
  · rintro (⟨p, _, rfl⟩ | hp)
    · exact mem_range_self _
    · simp only [mem_iUnion] at hp
      obtain ⟨D, _, x, hx, rfl⟩ := hp
      exact ⟨D.chart x, D.bGJ x hx⟩
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ama
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private def iJD : E2 ≃L[Real] E2 :=
  let C : E2 ≃L[Real] Real × Real := (EuclideanSpace.equiv (Fin 2) Real).trans
    (LinearEquiv.finTwoArrow Real Real).toContinuousLinearEquiv
  (C.trans (ContinuousLinearEquiv.prodComm Real Real Real)).trans C.symm
private theorem zWq (x : E2) : iJD x 0 = x 1 := rfl
private theorem zWr (x : E2) : iJD x 1 = x 0 := rfl
variable {f : S2 → E3} (M : ama f)
theorem zVD
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0})) :
    (∀ p ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p ≠ 0) ∨
    (∃ p ∈ P.core, IsLocalMin (fun q => inner Real (M.v : E3) (g q)) p) ∨
    (∃ p ∈ P.core, IsLocalMax (fun q => inner Real (M.v : E3) (g q)) p) ∨
    ∃ p ∈ interior P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) p = 0 ∧
      (∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p) ∧
      ∃ e : Qi E2 S2,
        0 ∈ e.source ∧ e 0 = p ∧
        Qh (𝓡 2) (𝓡 2) ∞ e e.source ∧
        Qh (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        e.target ⊆ interior P.core ∧
        ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
          inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2 := by
  by_cases hreg : ∀ p ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p ≠ 0
  · exact Or.inl hreg
  push Not at hreg
  obtain ⟨p, hp, hc⟩ := hreg
  have hpi := P.iJA hP hp hc
  have huniq : ∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p :=
    fun q hq hqc => M.f39 hg P ⟨hq, hqc⟩ ⟨hp, hc⟩
  obtain ⟨e, σ, hσ, he0, hep, he, hei, het, zF⟩ :=
    M.j8K P hP hp hc
  have hpt : p ∈ e.target := hep ▸ e.map_source he0
  rcases hσ 0 with h0 | h0 <;> rcases hσ 1 with h1 | h1
  · refine Or.inr (Or.inr (Or.inl ⟨p, hp, ?_⟩))
    show ∀ᶠ q in 𝓝 p, inner Real (M.v : E3) (g q) ≤ inner Real (M.v : E3) (g p)
    filter_upwards [e.open_target.mem_nhds hpt] with q hq
    have hh := zF (e.symm q) (e.map_target hq)
    rw [e.right_inv hq, Fin.sum_univ_two, h0, h1] at hh
    nlinarith [sq_nonneg ((e.symm q) 0), sq_nonneg ((e.symm q) 1)]
  · refine Or.inr (Or.inr (Or.inr ⟨p, hpi, hc, huniq,
      e, he0, hep, he, hei, het, ?_⟩))
    intro x hx
    rw [zF x hx, Fin.sum_univ_two, h0, h1]
    ring
  · let C := iJD
    let d := C.toHomeomorph.toOpenPartialHomeomorph.trans e
    have hd0 : (0 : E2) ∈ d.source := ⟨mem_univ _, by simpa using he0⟩
    have hdp : d 0 = p := by change e (C 0) = p; simpa using hep
    have hd : Qh (𝓡 2) (𝓡 2) ∞ d d.source :=
      he.comp C.contDiff.contMDiff.contMDiffOn (fun x hx => hx.2)
    have hdi : Qh (𝓡 2) (𝓡 2) ∞ d.symm d.target :=
      C.symm.contDiff.contMDiff.comp_contMDiffOn (hei.mono (fun x hx => hx.1))
    have hdt : d.target ⊆ interior P.core := fun x hx => het hx.1
    refine Or.inr (Or.inr (Or.inr ⟨p, hpi, hc, huniq,
      d, hd0, hdp, hd, hdi, hdt, ?_⟩))
    intro x hx
    change inner Real (M.v : E3) (g (e (C x))) = _
    rw [zF (C x) hx.2, Fin.sum_univ_two, h0, h1]
    change inner Real (M.v : E3) (g p) +
      (1 * iJD x 0 ^ 2 + -1 * iJD x 1 ^ 2) = _
    rw [zWq, zWr]
    ring
  · refine Or.inr (Or.inl ⟨p, hp, ?_⟩)
    show ∀ᶠ q in 𝓝 p, inner Real (M.v : E3) (g p) ≤ inner Real (M.v : E3) (g q)
    filter_upwards [e.open_target.mem_nhds hpt] with q hq
    have hh := zF (e.symm q) (e.map_target hq)
    rw [e.right_inv hq, Fin.sum_univ_two, h0, h1] at hh
    nlinarith [sq_nonneg ((e.symm q) 0), sq_nonneg ((e.symm q) 1)]
end Poincare.Manifold.kG.ama
end
end
